import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s37316 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105585) (lf 7231862348601457147924) (lf 57349)) (node (lf 1286173) (lf 1376419) (lf 990906273405468732) (lf 1286173)) (node (lf 68723570860077) (lf 100065759117336) (lf 68723570860077) (lf 68723570860077)) (node (lf 876645) (lf 138552693194836) (lf 876645) (lf 876645))) (node (node (lf 13745036271621) (lf 3178801) (lf 747687702123823140) (lf 13745036271621)) (node (lf 352291) (lf 927848738104918074) (lf 352291) (lf 352291)) (node (lf 15638077577) (lf 8264979100320919928860) (lf 15638077577) (lf 15638077577)) (node (lf 16175145189) (lf 891802892548751396) (lf 16175145189) (lf 16175145189))) (node (node (lf 11745239183) (lf 3375457) (lf 882796790993616934) (lf 11745239183)) (node (lf 8633913991695749628042) (lf 9297843639466133225488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953375891) (lf 1117024660258488432) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663492304) (lf 16375447647) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 702645114753925252) (lf 837759150552727568) (lf 891820483057057840) (lf 702645114753925252)) (node (lf 4094107699) (lf 131951059927056) (lf 4094107699) (lf 4094107699)) (node (lf 67626206978075) (lf 131953073193006) (lf 67626206978075) (lf 67626206978075)) (node (lf 8389615675) (lf 666609713886167052) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1335431) (lf 3293449) (lf 801722100888240148) (lf 1335431)) (node (lf 88521223348365) (lf 837764092583575587) (lf 8560226106682844512324) (lf 88521223348365)) (node (lf 581699) (lf 7896134288639582126104) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 8265096221399022469198) (lf 1990891) (lf 1990891))) (node (node (lf 11342585993) (lf 3440955) (lf 90167201628196) (lf 11342585993)) (node (lf 1368103) (lf 16107462768) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 8855446047466539712540) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250187) (lf 114355585286192) (lf 16846250187) (lf 16846250187))) (node (node (lf 44533509398541) (lf 3178861) (lf 882798990016774186) (lf 44533509398541)) (node (lf 59927477755949) (lf 837761899331797008) (lf 59927477755949) (lf 59927477755949)) (node (lf 16443416787) (lf 8264961094718503436332) (lf 16443416787) (lf 16443416787)) (node (lf 139104664576213) (lf 8117233999950018412552) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282175639) (lf 774708756306296856) (lf 111057922768944) (lf 12282175639)) (node (lf 93694038668630720082395158) (lf 9150593946049359642640) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 9150593962542034059310) (lf 1810525) (lf 1810525)) (node (lf 70926889492541) (lf 747674507178983436) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 2483200005) (lf 3490073) (lf 891794094777925652) (lf 2483200005)) (node (lf 778267) (lf 1080971124496269356) (lf 1098993771087544390) (lf 778267)) (node (lf 1630279) (lf 954855490448949276) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 9150593986731289870426) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3162443) (lf 134151424933924) (lf 13624270987)) (node (lf 8486322024707295297670) (lf 1008923977362178134) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125265038) (lf 11678318638) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449731119) (lf 108858027065404) (lf 7449731119) (lf 7449731119))) (node (node (lf 936836693155217544) (lf 3449251) (lf 7453367404769078444074) (lf 936836693155217544)) (node (lf 91277957943850287122169870) (lf 7895981161854204739600) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206549) (lf 136350985551916) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880279) (lf 801715503818473480) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428896601853558792) (lf 1116999920173121560) (lf 16375447600) (lf 10330428896601853558792)) (node (lf 1107986125593821334) (lf 9297861658262689251352) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510733455517) (lf 8855392018564662329398) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056879) (lf 936825693676109836) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1543577607) (lf 3326245) (lf 1098989369685524500) (lf 1543577607)) (node (lf 6509830173) (lf 1135002774548742190) (lf 134155183423580) (lf 6509830173)) (node (lf 15637995717) (lf 7822203199355556839452) (lf 15637995717) (lf 15637995717)) (node (lf 16577781927) (lf 74774039224328) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743109) (lf 3195219) (lf 1044925280752042020) (lf 95117487743109)) (node (lf 1044936279962452104) (lf 1117024662070427760) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15101206673) (lf 16107503728) (lf 15101206673) (lf 15101206673)) (node (lf 70926084186161) (lf 1044946171204460618) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14161240211) (lf 3506559) (lf 909828284765110320) (lf 14161240211)) (node (lf 11216124826914795126800) (lf 8043600150440423374864) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1843415) (lf 9298167914032467279916) (lf 1843415) (lf 1843415)) (node (lf 136905775554745) (lf 990866690986704904) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269787) (lf 963877533110681628) (lf 8560226100085774745656) (lf 1269787)) (node (lf 33539064487979) (lf 7895981166252251250712) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 9150566947541339553850) (lf 778319) (lf 778319)) (node (lf 1153058960071049438) (lf 8560172032700990390284) (lf 1153058960071049438) (lf 1153058960071049438))))) (node (node (node (node (lf 548869) (lf 3195139) (lf 738671709997269012) (lf 548869)) (node (lf 51129237020685) (lf 116561320149076) (lf 134154512121916) (lf 51129237020685)) (node (lf 8389107741) (lf 102264782405656) (lf 8389107741) (lf 8389107741)) (node (lf 942187) (lf 136353804124246) (lf 942187) (lf 942187))) (node (node (lf 1188963496839159812) (lf 3326257) (lf 7674611236765148987428) (lf 1188963496839159812)) (node (lf 1400995) (lf 1008913531397734458) (lf 1400995) (lf 1400995)) (node (lf 12175328519692063694914) (lf 117658213859356) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136905372803241) (lf 882796792805621798) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11745222791) (lf 3490145) (lf 91266713354278) (lf 11745222791)) (node (lf 26941055131661) (lf 6715317483540607893520) (lf 26941055131661) (lf 26941055131661)) (node (lf 8929188018558074372242) (lf 6862972516317008347180) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7718199347) (lf 630578718649188360) (lf 7718199347) (lf 7718199347))) (node (node (lf 954848892909928580) (lf 927848735286345744) (lf 990899676335603760) (lf 954848892909928580)) (node (lf 4094058517) (lf 8265069165716397735952) (lf 4094058517) (lf 4094058517)) (node (lf 121510733439179) (lf 8265069182209072152622) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 8117234002149041668108) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597579) (lf 3244301) (lf 891794094777827348) (lf 1597579)) (node (lf 720662262378037388) (lf 11543085091) (lf 1098993770953326660) (lf 720662262378037388)) (node (lf 1630403) (lf 8265096191712208519192) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 8265123242996786741326) (lf 1597603) (lf 1597603))) (node (node (lf 1006739467) (lf 3547567) (lf 801730900873592868) (lf 1006739467)) (node (lf 10847144912192639614982) (lf 963883583041880142) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100949364644900102929465358) (lf 9298275991627431346204) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930667) (lf 127558314950704) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 82209907429036952849072140) (lf 3342701) (lf 93465736511530) (lf 82209907429036952849072140)) (node (lf 59926403915789) (lf 963862688898400272) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330785941) (lf 102266124582956) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982863588) (lf 738665108900970504) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12282159239) (lf 878304192119652376) (lf 1044949469739221040) (lf 12282159239)) (node (lf 101717107957927) (lf 9298275985030361579536) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 9298276001523035996206) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025499227422780) (lf 765688905688498188) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 10000343173) (lf 3440925) (lf 81371108704276) (lf 10000343173)) (node (lf 86441664369572614215221262) (lf 1135001675037114412) (lf 1098992671844335690) (lf 86441664369572614215221262)) (node (lf 12027664488512300269574) (lf 6715389547731715719196) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 9298276037806919712880) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3342667) (lf 891802893421166628) (lf 1155085)) (node (lf 101716168335497) (lf 1008926174237950042) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750412305) (lf 1080959579355742254) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194287) (lf 936856481008582724) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570207763) (lf 3219847) (lf 936842188229836842) (lf 5570207763)) (node (lf 131403384971407) (lf 9297933711458680799248) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426781003847) (lf 9298086849239174463532) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 891787497708060680) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893333) (lf 774708756574732316) (lf 134152364458034) (lf 10268893333)) (node (lf 66524279136281) (lf 11275534360) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218653) (lf 8855446061760190873654) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007711) (lf 134149814222860) (lf 1007711) (lf 1007711)))) (node (node (node (lf 9597689991) (lf 3309863) (lf 936830093601931284) (lf 9597689991)) (node (lf 10805813401) (lf 927848737836482614) (lf 10805813401) (lf 10805813401)) (node (lf 14027382921) (lf 9297942725255005323292) (lf 14027382921) (lf 14027382921)) (node (lf 66528037642343) (lf 747678908379611156) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 702640716170477700) (lf 3359063) (lf 765703203366191142) (lf 702640716170477700)) (node (lf 58827831894059) (lf 1135043458626453624) (lf 58827831894059) (lf 58827831894059)) (node (lf 63227757764691) (lf 1080977171541786702) (lf 63227757764691) (lf 63227757764691)) (node (lf 111225898279995991999184976) (lf 990906273606893648) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1677893651) (lf 117660831105059) (lf 1044936275599491120) (lf 1677893651)) (node (lf 3959873587) (lf 9297978747454954586128) (lf 3959873587) (lf 3959873587)) (node (lf 1761433) (lf 100067235512366) (lf 1761433) (lf 1761433)) (node (lf 17249018101) (lf 8117450172732132589576) (lf 17249018101) (lf 17249018101))) (node (node (lf 3959644179) (lf 1008913529384468508) (lf 1044936275868319800) (lf 3959644179)) (node (lf 94905178124558541550665754) (lf 9297933715856727310360) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 9298276008120105762874) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 8560199054298754662412) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 7231871355800711905300) (lf 77978150488493595035746308)) (node (lf 85837127537679366701088780) (lf 123158389915744) (lf 127550597431356) (lf 85837127537679366701088780)) (node (lf 516143) (lf 113259898847256) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 138553095848026) (lf 1925349) (lf 1925349))) (node (node (lf 92919001325703) (lf 3359031) (lf 90163980402724) (lf 92919001325703)) (node (lf 95119098552453) (lf 1135009371618508858) (lf 95119098552453) (lf 95119098552453)) (node (lf 129207314800843) (lf 136349911810076) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 1044926379995160614) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 3228003) (lf 891803992932794406) (lf 1187857)) (node (lf 59926403964965) (lf 7822122127965194256400) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995625029) (lf 8264925065921484406828) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662515) (lf 8559919828922833928200) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910023) (lf 1080971122617221136) (lf 909835981346619440) (lf 1677910023)) (node (lf 3825508373) (lf 9298113855443775946768) (lf 3825508373) (lf 3825508373)) (node (lf 121510733373595) (lf 8855392014166615818286) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315707) (lf 738667307924226060) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1089541) (lf 3440913) (lf 1044916484390125588) (lf 1089541)) (node (lf 990878240020267148) (lf 927848737165393964) (lf 1044942872938086468) (lf 990878240020267148)) (node (lf 1459221260487139394) (lf 8855446045267516456984) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047258181) (lf 9150666037728258162766) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885902347) (lf 3260741) (lf 1098979475154468900) (lf 2885902347)) (node (lf 100616656707719) (lf 1080977171206242382) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912858300559) (lf 11544100908) (lf 114912858300559) (lf 114912858300559)) (node (lf 110016824881924623630630956) (lf 936846585403932722) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 114908697059469) (lf 3457393) (lf 828755793951522858) (lf 114908697059469)) (node (lf 95119165653132) (lf 1116985076229275664) (lf 95119165653132) (lf 95119165653132)) (node (lf 14832804037) (lf 8855274919476792344620) (lf 14832804037) (lf 14832804037)) (node (lf 1135043461982748884) (lf 738665112927502344) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1253401) (lf 13087473688) (lf 1044950569250865200) (lf 1253401)) (node (lf 135802102669479) (lf 6715317487938654404632) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555767837) (lf 116560447045686) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719069) (lf 8560054939110678544396) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11074117765) (lf 3408159) (lf 882786898073387028) (lf 11074117765)) (node (lf 1826977) (lf 878301994572759086) (lf 1098993771758633040) (lf 1826977)) (node (lf 15503843527) (lf 7822194192156302082076) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 765686709819359240) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887652990688889487364) (lf 3457359) (lf 8560226089090658467876) (lf 9887652990688889487364)) (node (lf 128105521160357) (lf 1117012567442522202) (lf 128105521160357) (lf 128105521160357)) (node (lf 1513262256791076880) (lf 954865386858905658) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16040911023) (lf 909835982755938374) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570453523) (lf 3441021) (lf 882803388063301680) (lf 5570453523)) (node (lf 130853629149326) (lf 7822203192758487072784) (lf 130853629149326) (lf 130853629149326)) (node (lf 16577650899) (lf 9298113870836938735660) (lf 16577650899) (lf 16577650899)) (node (lf 70926621024313) (lf 1044909887320358920) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10805780629) (lf 819744752848519196) (lf 1098992670233722930) (lf 10805780629)) (node (lf 16711622839) (lf 1116985076766146584) (lf 16711622839) (lf 16711622839)) (node (lf 9298167940976811344028) (lf 9298239977124063477814) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105595) (lf 882782497342455820) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208351879) (lf 3244331) (lf 1098993767732101140) (lf 11208351879)) (node (lf 10805780625) (lf 1008906383028650038) (lf 10805780625) (lf 10805780625)) (node (lf 1712325) (lf 7822239228152575868956) (lf 1712325) (lf 1712325)) (node (lf 1621361843598311524) (lf 882786897200971796) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 774704907479523460) (lf 3490135) (lf 891803990382477350) (lf 774704907479523460)) (node (lf 96218878664843) (lf 6420151563962208682000) (lf 96218878664843) (lf 96218878664843)) (node (lf 102158438020455122562727954) (lf 1080980470076670036) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 111225898279995991730552880) (lf 134154377887807) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5704458261) (lf 878287698908119056) (lf 108856349261872) (lf 5704458261)) (node (lf 133603213631667) (lf 8264979093723850162192) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745049) (lf 9150404811357684154414) (lf 1745049) (lf 1745049)) (node (lf 16712114361) (lf 1098992667415150600) (lf 16712114361) (lf 16712114361))) (node (node (lf 10537361547) (lf 1134996726765027356) (lf 990899676335603772) (lf 10537361547)) (node (lf 137451504287914) (lf 7600842268271616311320) (lf 137451504287914) (lf 137451504287914)) (node (lf 12987084341976450695200) (lf 131955220676686) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050873) (lf 1098992667683586060) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 765693304540315668) (lf 1335429)) (node (lf 85837127663781805736230924) (lf 138551552704636) (lf 8560181070686570725444) (lf 85837127663781805736230924)) (node (lf 2097312) (lf 123155503644696) (lf 2097312) (lf 2097312)) (node (lf 1925351) (lf 136355548954736) (lf 1925351) (lf 1925351))) (node (node (lf 92919001325701) (lf 3506487) (lf 936838887815643172) (lf 92919001325701)) (node (lf 1026915284316102818) (lf 14362894422) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1053955576127045770) (lf 8265096193911231774748) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255266859) (lf 101159298072624) (lf 8255266859) (lf 8255266859))) (node (node (lf 44531361898505) (lf 3211625) (lf 1044926380263669798) (lf 44531361898505)) (node (lf 33538393350181) (lf 9150287701274697891856) (lf 33538393350181) (lf 33538393350181)) (node (lf 1531274456545771540) (lf 100067101294636) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16846315699) (lf 6567707497755597504520) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838659603) (lf 1135014318145765392) (lf 108858899480624) (lf 5838659603)) (node (lf 1499191) (lf 8265123208911926280208) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 8855401021365870575662) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9298289549712696230074) (lf 7674584201973245181964) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4630585349) (lf 3326229) (lf 801722104780570644) (lf 4630585349)) (node (lf 270351) (lf 1008900885470511148) (lf 8560226107782356140102) (lf 270351)) (node (lf 11953940565910645915652) (lf 9298275989428408090648) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778560549) (lf 9298167936022699835476) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403029131) (lf 3211591) (lf 936838887815741476) (lf 10403029131)) (node (lf 6715398561535624495238) (lf 963886881576763476) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405532684431) (lf 1008900885806055468) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788193594314358828) (lf 882806688410271800) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 720655664502898824) (lf 3252619) (lf 990885382684377130) (lf 720655664502898824)) (node (lf 26941189349415) (lf 6862963493724590800912) (lf 26941189349415) (lf 26941189349415)) (node (lf 14295802005) (lf 116559775957036) (lf 14295802005) (lf 14295802005)) (node (lf 7986667575) (lf 765686706665242632) (lf 7986667575) (lf 7986667575))) (node (node (lf 31338296188937) (lf 981891931351760920) (lf 120953527566384) (lf 31338296188937)) (node (lf 828762948696850582) (lf 8043483061248158040088) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123709890978005) (lf 136351656640566) (lf 123709890978005) (lf 123709890978005)) (node (lf 140754468946140) (lf 76969840869388) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 1098987170662236180) (lf 13221798021)) (node (lf 999887088542466190) (lf 963877534318641198) (lf 1099005866386718800) (lf 999887088542466190)) (node (lf 127008023109831) (lf 9297933718055750565916) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257831) (lf 936823495659749384) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720907) (lf 3211601) (lf 1098993768805842980) (lf 86321394720907)) (node (lf 1044936279962468516) (lf 1117015865977405536) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16174948559) (lf 14228455508) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946281) (lf 1044943972181205062) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161191059) (lf 3383707) (lf 134152364376112) (lf 14161191059)) (node (lf 62125695688721) (lf 100065222246416) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798001593970114710) (lf 8855419034664868462636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988264484920) (lf 1098976174740488200) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10805780617) (lf 10940022812) (lf 134152364851250) (lf 10805780617)) (node (lf 16711622825) (lf 6862963498122637312024) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 131953878499386) (lf 1826911) (lf 1826911)) (node (lf 2056439) (lf 1044912086343712780) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13356032135) (lf 3440943) (lf 1044916484659019796) (lf 13356032135)) (node (lf 15100813457) (lf 1116999922186387510) (lf 15100813457) (lf 15100813457)) (node (lf 1613961) (lf 8855256896282189807644) (lf 1613961) (lf 1613961)) (node (lf 16175145191) (lf 81371108990996) (lf 16175145191) (lf 16175145191))) (node (node (lf 5301739535) (lf 3440987) (lf 91266713255974) (lf 5301739535)) (node (lf 6862972516324592599178) (lf 7895891089861657165840) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605361361107) (lf 1135024765116842070) (lf 133605361361107) (lf 133605361361107)) (node (lf 140753663541480) (lf 134154512228434) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 117108525670547) (lf 878296495001272336) (lf 120952453562416) (lf 117108525670547)) (node (lf 1089973376620322978) (lf 116557896908816) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1117015867253227672) (lf 113261375242286) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712016057) (lf 1044909887589253128) (lf 16712016057) (lf 16712016057))) (node (node (lf 14698111123) (lf 95668787241006) (lf 990900775847247932) (lf 14698111123)) (node (lf 4094124077) (lf 8855220865286147522584) (lf 4094124077) (lf 4094124077)) (node (lf 17248821469) (lf 119860995244116) (lf 17248821469) (lf 17248821469)) (node (lf 17249018097) (lf 1099005861823315980) (lf 17249018097) (lf 17249018097)))))) (node (node (node (node (node (lf 90117) (lf 2105569) (lf 7674584206371291693076) (lf 90117)) (node (lf 33537051025421) (lf 1376323) (lf 1044949469739221052) (lf 33537051025421)) (node (lf 68723570860061) (lf 8264961083723387158552) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 119861129461846) (lf 942181) (lf 942181))) (node (node (lf 9739988966106397196292) (lf 3211569) (lf 747687705345048612) (lf 9739988966106397196292)) (node (lf 417827) (lf 954870335869190202) (lf 417827) (lf 417827)) (node (lf 1908873) (lf 9150422815860589019164) (lf 1908873) (lf 1908873)) (node (lf 132506789388457) (lf 936838888822538276) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13892722831) (lf 3408225) (lf 891803990382575654) (lf 13892722831)) (node (lf 1417261) (lf 756690508969115664) (lf 1417261) (lf 1417261)) (node (lf 133605361344659) (lf 1135039058768003184) (lf 133605361344659) (lf 133605361344659)) (node (lf 1990771) (lf 5460866824533992112136) (lf 1990771) (lf 1990771))) (node (node (lf 7822122132367603810436) (lf 878304191582781456) (lf 909834881834975280) (lf 7822122132367603810436)) (node (lf 3825623077) (lf 136349106503696) (lf 3825623077) (lf 3825623077)) (node (lf 67626072629275) (lf 136351119769646) (lf 67626072629275) (lf 67626072629275)) (node (lf 8255332411) (lf 666609714691473420) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1597575) (lf 3326217) (lf 828743699055116308) (lf 1597575)) (node (lf 121506840682645) (lf 837764099630121004) (lf 936856481880997956) (lf 121506840682645)) (node (lf 614467) (lf 8265069170114444247064) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 8043744299713359953998) (lf 1925315) (lf 1925315))) (node (node (lf 11342651529) (lf 3506491) (lf 134151424835620) (lf 11342651529)) (node (lf 30239724199943) (lf 16107724912) (lf 30239724199943) (lf 30239724199943)) (node (lf 61028331806795) (lf 9298167905236374257692) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846250155) (lf 115454224359472) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398537) (lf 3195245) (lf 891806189405732906) (lf 44533509398537)) (node (lf 59926672416781) (lf 11275468816) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916693) (lf 8855256905078282829868) (lf 14295916693) (lf 14295916693)) (node (lf 139104933028069) (lf 8559955857719852957704) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429659287) (lf 878296495538143256) (lf 134153975185456) (lf 14429659287)) (node (lf 93696104730989123407855654) (lf 9298167898639304491024) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555817045) (lf 9298167915131978907694) (lf 53332555817045) (lf 53332555817045)) (node (lf 68726792364093) (lf 747674507984289804) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4630683653) (lf 3244315) (lf 909808493555843092) (lf 4630683653)) (node (lf 188431) (lf 1116987276527599660) (lf 1098999268645765190) (lf 188431)) (node (lf 56630687948871) (lf 963862689703706652) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443547813) (lf 9150666047623862812768) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476885643) (lf 3195211) (lf 8560172045895129923620) (lf 11476885643)) (node (lf 101716168335525) (lf 1080981571400237142) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092016033906830) (lf 927837192024866862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 114355585286204) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 3506553) (lf 882798992701292586) (lf 1204243)) (node (lf 91277957943850287122137102) (lf 8043555114444149587984) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704470204565) (lf 138550008840236) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 828737101985349640) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428900450345598984) (lf 1134996726496591896) (lf 1098979476093993010) (lf 10330428900450345598984)) (node (lf 1515577) (lf 774711505085366296) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 8265105215404137693238) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 990868890009862156) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 7748569341049868779540) (lf 2617319431)) (node (lf 2214797329) (lf 837769597188259894) (lf 134155988729960) (lf 2214797329)) (node (lf 13356277897) (lf 8264925057125391384604) (lf 13356277897) (lf 13356277897)) (node (lf 15503777959) (lf 134149546172424) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293082253) (lf 3277139) (lf 1099005863433928740) (lf 95118293082253)) (node (lf 1400875) (lf 1135039058432458864) (lf 1400875) (lf 1400875)) (node (lf 1080987069898670224) (lf 16644374648) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129722499121) (lf 111057922941002) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161436819) (lf 3539327) (lf 936849882931986480) (lf 14161436819)) (node (lf 1369155862660497424) (lf 8264961079325340647440) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16711950551) (lf 9150666019036560490540) (lf 16711950551) (lf 16711950551)) (node (lf 16712130793) (lf 1044909887320457224) (lf 16712130793) (lf 16712130793))) (node (node (lf 1946378259) (lf 981891931620196380) (lf 936849884811231288) (lf 1946378259)) (node (lf 67623924883483) (lf 8043555118842196099096) (lf 67623924883483) (lf 67623924883483)) (node (lf 1843423) (lf 8855446063959214129210) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 882782500026875916) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 90119) (lf 3219847) (lf 1098968478964285460) (lf 90119)) (node (lf 51131384569877) (lf 117660831776854) (lf 1044956066809086012) (lf 51131384569877)) (node (lf 68723570745373) (lf 8264979098121896673304) (lf 68723570745373) (lf 68723570745373)) (node (lf 876579) (lf 138552827412566) (lf 876579) (lf 876579))) (node (node (lf 84122371432583) (lf 3375413) (lf 765702103854563364) (lf 84122371432583)) (node (lf 1466531) (lf 1080966176089964602) (lf 1466531) (lf 1466531)) (node (lf 12175256455500754599946) (lf 119857237147676) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175145129) (lf 891803992060379174) (lf 16175145129) (lf 16175145129))) (node (node (lf 13892706439) (lf 3514795) (lf 8560172046994641551398) (lf 13892706439)) (node (lf 59926672416811) (lf 6862891436130552741904) (lf 59926672416811) (lf 59926672416811)) (node (lf 8929206032956583854226) (lf 95669054717996) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577896691) (lf 7231754255613330292744) (lf 16577896691) (lf 16577896691))) (node (node (lf 954848893111279748) (lf 963877532305375248) (lf 1044942872669356080) (lf 954848893111279748)) (node (lf 3422855189) (lf 8855364976076177129488) (lf 3422855189) (lf 3422855189)) (node (lf 138003542139091) (lf 9150512897748741242926) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 666609717912698892) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1335443) (lf 3293453) (lf 936830091722620948) (lf 1335443)) (node (lf 8117288054694580748428) (lf 11544059948) (lf 8560280149878373056580) (lf 8117288054694580748428)) (node (lf 1663171) (lf 8265105198911463276568) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 8855446074954330406990) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1812045835) (lf 3178821) (lf 1098976176619536420) (lf 1812045835)) (node (lf 100617059377319) (lf 981897981551394894) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929432590) (lf 783720904437121068) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722712109) (lf 7248273456) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 82209907429036952849072136) (lf 3285391) (lf 134151827488810) (lf 82209907429036952849072136)) (node (lf 59927477723149) (lf 981877087407915024) (lf 59927477723149) (lf 59927477723149)) (node (lf 134704470319301) (lf 7822257251347178405932) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135043461982863572) (lf 738665109706276872) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14429642887) (lf 10200834072) (lf 114356457701424) (lf 14429642887)) (node (lf 101717107957911) (lf 756690509505986584) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398294557) (lf 102266795671606) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672121417788) (lf 6789167508031340363788) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074084997) (lf 3490077) (lf 134150351192084) (lf 11074084997)) (node (lf 1319067) (lf 1135001672419401772) (lf 1098993771355979850) (lf 1319067)) (node (lf 12027736546106338197510) (lf 6862963500321660567580) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449944167) (lf 666607518017028104) (lf 7449944167) (lf 7449944167))) (node (node (lf 15944059559941) (lf 3359055) (lf 1098987171735978020) (lf 15944059559941)) (node (lf 128105521160359) (lf 1008926176385433690) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843434513) (lf 1135002774884286510) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943823) (lf 1044942872669577284) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422740499) (lf 3375485) (lf 1098999266766716970) (lf 3422740499)) (node (lf 131403384938639) (lf 6715398548333900709904) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672278) (lf 8265096202707324796972) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9150697582724241866934) (lf 909801896485978120) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893321) (lf 878296495806578716) (lf 1098986073163857970) (lf 10268893321)) (node (lf 8120639513) (lf 963862689435271192) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 9150593966940080570422) (lf 139103053717661) (lf 139103053717661)) (node (lf 974943) (lf 1098976175008923660) (lf 974943) (lf 974943)))) (node (node (node (lf 10134560903) (lf 3326247) (lf 1098992668220456980) (lf 10134560903)) (node (lf 10805813393) (lf 954870335600754742) (lf 10805813393) (lf 10805813393)) (node (lf 1908935) (lf 6863008536317934354460) (lf 1908935) (lf 1908935)) (node (lf 66528037642341) (lf 765693306889125908) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 774698310208405636) (lf 3408215) (lf 828753594659766310) (lf 774698310208405636)) (node (lf 90068884478223274941366282) (lf 5756068777307456864272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020456222141603906) (lf 963886879764824148) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111225898279995991999184944) (lf 1044949469739343952) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1946361877) (lf 734170311808974864) (lf 101162317971504) (lf 1946361877)) (node (lf 7717969971) (lf 102264245534736) (lf 7717969971) (lf 7717969971)) (node (lf 1843413) (lf 7822239238048180518958) (lf 1843413) (lf 1843413)) (node (lf 141303956283577) (lf 1098986070345285640) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107389979) (lf 1080953531236483100) (lf 134152767504440) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 6715398552731947221016) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 116562057658446) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 8117504218126684389388) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 747678909252026388) (lf 1106053)) (node (lf 85837127663781805736280084) (lf 131952670957680) (lf 16375447612) (lf 85837127663781805736280084)) (node (lf 1507488) (lf 116558433779736) (lf 1507488) (lf 1507488)) (node (lf 1990885) (lf 131956428636256) (lf 1990885) (lf 1990885))) (node (node (lf 11342520455) (lf 3408183) (lf 882795691481890852) (lf 11342520455)) (node (lf 125905692598437) (lf 1135014320964337722) (lf 125905692598437) (lf 125905692598437)) (node (lf 120410416439435) (lf 138548935098396) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255283307) (lf 882798991828877354) (lf 8255283307) (lf 8255283307))) (node (node (lf 9346855575561) (lf 3309923) (lf 8117504232420335550502) (lf 9346855575561)) (node (lf 33538124898317) (lf 8043483056850111528976) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995624981) (lf 9150368781461153497132) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 630578721870413832) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691192343) (lf 1116982327450206224) (lf 936857579513495600) (lf 3691192343)) (node (lf 4093943829) (lf 8265105194513416765456) (lf 4093943829) (lf 4093943829)) (node (lf 138003407855819) (lf 9150539919346505515054) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 738667308729532428) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 872488965) (lf 3457297) (lf 81371108605972) (lf 872488965)) (node (lf 990879889489035404) (lf 963877534184423468) (lf 1099005865581412420) (lf 990879889489035404)) (node (lf 1459212463387459588) (lf 9150593950447406153752) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7047258149) (lf 9298239990318203011150) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033385995) (lf 3293509) (lf 882795691481989156) (lf 5033385995)) (node (lf 127005875314855) (lf 1080977173353726030) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717255) (lf 927836092513239084) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429734148749317144620) (lf 990889780932476978) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 88520417976457) (lf 3482023) (lf 882798990016872490) (lf 88520417976457)) (node (lf 11611226252) (lf 1134999474738790416) (lf 11611226252) (lf 11611226252)) (node (lf 16443482325) (lf 9150422824656682041388) (lf 16443482325) (lf 16443482325)) (node (lf 8121147479) (lf 1098968478158979080) (lf 8121147479) (lf 8121147479))) (node (node (lf 13745439023113) (lf 927848735823216664) (lf 115455969345584) (lf 13745439023113)) (node (lf 100617327796375) (lf 6862891440528599253016) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 117659958689846) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975708) (lf 765688909715030028) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13221601413) (lf 3440927) (lf 1098986071150592020) (lf 13221601413)) (node (lf 1269911) (lf 837765199141748782) (lf 990906274479308880) (lf 1269911)) (node (lf 13893165191) (lf 8264916049926136627228) (lf 13893165191) (lf 13893165191)) (node (lf 6912794663) (lf 74773166424072) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887652997286160605194) (lf 3490127) (lf 936838889694953508) (lf 9887652997286160605194)) (node (lf 128104447385737) (lf 1135026965952036954) (lf 128104447385737) (lf 128104447385737)) (node (lf 1513271052884099088) (lf 963872586113663034) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040714415) (lf 936857580520210502) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 3506557) (lf 936846584397054000) (lf 10134659219)) (node (lf 130853629116558) (lf 8264925050528321617936) (lf 130853629116558) (lf 130853629116558)) (node (lf 14430134423) (lf 8265105209906579554348) (lf 14430134423) (lf 14430134423)) (node (lf 1693423836756623464) (lf 74774038839304) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 101715094446217) (lf 878301993364799516) (lf 1098993769745367090) (lf 101715094446217)) (node (lf 101717107875993) (lf 1134999475275661336) (lf 101717107875993) (lf 101717107875993)) (node (lf 1135030266232520860) (lf 116560715481146) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 891789696731414540) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355835527) (lf 3309867) (lf 8560280123490093989908) (lf 13355835527)) (node (lf 1319065) (lf 1008913531129298998) (lf 1319065) (lf 1319065)) (node (lf 15638077637) (lf 7896026204447548293148) (lf 15638077637) (lf 15638077637)) (node (lf 1621361844068098150) (lf 891794096455729172) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1171471) (lf 3539287) (lf 936839987327270950) (lf 1171471)) (node (lf 129204361732267) (lf 6715299469142098378768) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020456222074355730) (lf 1117009267095699540) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111225898279994892218925104) (lf 1044950569250971730) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5704491029) (lf 92369916657680) (lf 111055640952880) (lf 5704491029)) (node (lf 133602945163411) (lf 8855274904083629555728) (lf 133602945163411) (lf 133602945163411)) (node (lf 2040033) (lf 9297978763947629002798) (lf 2040033) (lf 2040033)) (node (lf 17249018089) (lf 8117513223126915891208) (lf 17249018089) (lf 17249018089))) (node (node (lf 12550643867) (lf 1135014318951071772) (lf 1044942872669356092) (lf 12550643867)) (node (lf 137451504287898) (lf 7822203197156533583896) (lf 137451504287898) (lf 137451504287898)) (node (lf 106390194929471084095471648) (lf 136353267253326) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050865) (lf 1098993767195230220) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 7231889370199221420052) (lf 1597573)) (node (lf 86322065875085) (lf 783720904101576748) (lf 1098987173883461700) (lf 86322065875085)) (node (lf 17181376672) (lf 131951596797976) (lf 17181376672) (lf 17181376672)) (node (lf 1990887) (lf 138554572243056) (lf 1990887) (lf 1990887))) (node (node (lf 11342520453) (lf 3522871) (lf 945846087204601892) (lf 11342520453)) (node (lf 8412490009117514285188) (lf 14631329882) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1053962173196812426) (lf 8855392004271011168284) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7181262891) (lf 107756703440944) (lf 7181262891) (lf 7181262891))) (node (node (lf 18143082815497) (lf 3228009) (lf 134151559544870) (lf 18143082815497)) (node (lf 26941055082509) (lf 9297861653864642740240) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531274456545656852) (lf 7600878308063751618604) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 16309182643) (lf 666607515668217864) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 878287699444989976) (lf 134153706717232) (lf 5838921751)) (node (lf 31339772796967) (lf 8855419019271705673744) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 9150548926545760272430) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 8560027917512914272268) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3375385) (lf 1098976175545794580) (lf 1409392645)) (node (lf 778273) (lf 1008900880973979692) (lf 936857581392625734) (lf 778273)) (node (lf 15369674949) (lf 774711505353801756) (lf 15369674949) (lf 15369674949)) (node (lf 16443580645) (lf 8265123247394833252438) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 3227975) (lf 945846087204700196) (lf 11476770955)) (node (lf 8486322024707362447522) (lf 1008922877850550356) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092566125297862) (lf 1080958479844114476) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 891813887665029176) (lf 1957999) (lf 1957999))) (node (node (lf 7674566190327676371080) (lf 3375481) (lf 1044928579018129450) (lf 7674566190327676371080)) (node (lf 26941189349391) (lf 94567664025616) (lf 26941189349391) (lf 26941189349391)) (node (lf 16443416725) (lf 117659287601196) (lf 16443416725) (lf 16443416725)) (node (lf 16712130791) (lf 765686707470549000) (lf 16712130791) (lf 16712130791))) (node (node (lf 84626873552489231146975240) (lf 1008913529116033048) (lf 134155183292464) (lf 84626873552489231146975240)) (node (lf 1107986675685277862) (lf 8264843990133075312664) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 139103322218715) (lf 138550679928886) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105000128732) (lf 882782497342357516) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 7231862348606289805445) (lf 3195173) (lf 7674755343157132083220) (lf 7231862348606289805445)) (node (lf 1318945) (lf 981891932828155950) (lf 134154378117200) (lf 1318945)) (node (lf 8486466157489704943750) (lf 6715398554930970476572) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 945830694914506760) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743115) (lf 3244369) (lf 8560280132286187012132) (lf 95117487743115)) (node (lf 1044928033423917192) (lf 1135030262339436640) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027448465) (lf 14362673238) (lf 14027448465) (lf 14027448465)) (node (lf 70926084186217) (lf 108858899685446) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12013723795) (lf 3408255) (lf 101159096746032) (lf 12013723795)) (node (lf 62125695672337) (lf 7600878292670588829712) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101255893) (lf 9150566939844758159404) (lf 15101255893) (lf 15101255893)) (node (lf 13872528070710259417144) (lf 882780298319200264) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12416458905) (lf 13087506460) (lf 882806686598266936) (lf 12416458905)) (node (lf 16711622809) (lf 94568200896536) (lf 16711622809) (lf 16711622809)) (node (lf 794719) (lf 136351925076026) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 76973062193164) (lf 2056431) (lf 2056431)))) (node (node (node (lf 7305658333200028598407) (lf 3457327) (lf 1099005862360186900) (lf 7305658333200028598407)) (node (lf 1843361) (lf 1135007172595253302) (lf 1843361) (lf 1843361)) (node (lf 15637979273) (lf 9297978754052024352796) (lf 15637979273) (lf 15637979273)) (node (lf 132506789404841) (lf 134150351478804) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5301985295) (lf 3490139) (lf 134151559053350) (lf 5301985295)) (node (lf 8633913991695816810658) (lf 8264825971336519286800) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 120410819158163) (lf 1080987067146436704) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507124957392) (lf 1044956066809110620) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 86321931657349) (lf 783715955024183312) (lf 127550328635440) (lf 86321931657349)) (node (lf 1089971177395601554) (lf 117657408552976) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1794139) (lf 117659421818926) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 1099005861554880520) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627467) (lf 107214598897718) (lf 108858899480636) (lf 12550627467)) (node (lf 4094124061) (lf 9150368770466037219352) (lf 4094124061) (lf 4094124061)) (node (lf 123709890896033) (lf 123159530176596) (lf 123709890896033) (lf 123709890896033)) (node (lf 17249018081) (lf 134149814714380) (lf 17249018081) (lf 17249018081)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 8117306064141126238228) (lf 155653)) (node (lf 33537319477261) (lf 1597608) (lf 114356457701436) (lf 33537319477261)) (node (lf 4094009373) (lf 8855256894083166552088) (lf 4094009373) (lf 4094009373)) (node (lf 876647) (lf 123159664394326) (lf 876647) (lf 876647))) (node (node (lf 1188959098322862084) (lf 3244337) (lf 765702099828031524) (lf 1188959098322862084)) (node (lf 1351843) (lf 963877535123947578) (lf 1351843) (lf 1351843)) (node (lf 1044949476048404616) (lf 113260167282716) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15638241449) (lf 1044925280483532836) (lf 15638241449) (lf 15638241449))) (node (node (lf 11745222795) (lf 3440993) (lf 936839987327369254) (lf 11745222795)) (node (lf 26941055131685) (lf 6346382602065745772560) (lf 26941055131685) (lf 26941055131685)) (node (lf 8929206034056162730178) (lf 1135043456814514296) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986896947) (lf 6051162634893771505672) (lf 7986896947) (lf 7986896947))) (node (node (lf 954848893111279762) (lf 13087408144) (lf 936856480001851440) (lf 954848893111279762)) (node (lf 3825623061) (lf 138548129792016) (lf 3825623061) (lf 3825623061)) (node (lf 104576584825608357357961242) (lf 138550143057966) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 7231790286609372577804) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1204363) (lf 3178765) (lf 81367887380500) (lf 1204363)) (node (lf 121506840682637) (lf 837764093187670060) (lf 1098992671441682500) (lf 121506840682637)) (node (lf 680003) (lf 8855364980474223640600) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 8265105228598277226574) (lf 1990851) (lf 1990851))) (node (node (lf 6198790635083801870468) (lf 3522875) (lf 801730897652367396) (lf 6198790635083801870468)) (node (lf 56628540203047) (lf 16644595832) (lf 56628540203047) (lf 56628540203047)) (node (lf 61028197556295) (lf 9150666010240467468316) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 115455096930352) (lf 15772246187) (lf 15772246187))) (node (node (lf 82209907356971112272592904) (lf 3244397) (lf 936842186350526506) (lf 82209907356971112272592904)) (node (lf 33538124849165) (lf 927833891879370768) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510330785989) (lf 9150404810258172526636) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664461525) (lf 666607518889443336) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159251) (lf 819738698689306648) (lf 945870276460675120) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 9150666003643397701648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 9150666020136072118318) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227553884) (lf 8560036924712169029644) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 4630814725) (lf 3375389) (lf 936830091722719252) (lf 4630814725)) (node (lf 778263) (lf 1116999921515298860) (lf 8117504252211544850506) (lf 778263)) (node (lf 47834057990151) (lf 1008898685977493532) (lf 47834057990151) (lf 47834057990151)) (node (lf 15369543845) (lf 9298240000213807661152) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624369291) (lf 3244363) (lf 882795694166409252) (lf 13624369291)) (node (lf 92919941079177) (lf 1117010368419266646) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 954858789789138990) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 120952655151164) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111379) (lf 3539321) (lf 8117504234619358806058) (lf 1812111379)) (node (lf 96218744414351) (lf 8264916043329066860560) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002017000365523092) (lf 8265069181109560524844) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 74770817613832) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428900450345582600) (lf 1135014318682636312) (lf 936846584397135922) (lf 10330428900450345582600)) (node (lf 3825655833) (lf 783718704340123672) (lf 3825655833) (lf 3825655833)) (node (lf 139103322218709) (lf 8855401025763917086774) (lf 139103322218709) (lf 139103322218709)) (node (lf 1007735) (lf 1044912086343614476) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 8117504222524730900500) (lf 4764803079)) (node (lf 6509830169) (lf 878304194132918326) (lf 6509830169) (lf 6509830169)) (node (lf 1712327) (lf 8855220867485170778140) (lf 1712327) (lf 1712327)) (node (lf 9076870068535266164902) (lf 76972189679628) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049477) (lf 3391829) (lf 134151425327140) (lf 95118293049477)) (node (lf 32438747504683) (lf 1135039060579942512) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 16912810108) (lf 1728595) (lf 1728595)) (node (lf 70926084153393) (lf 134153975357514) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7748434236364146507923) (lf 107214597963811) (lf 945857082320945200) (lf 7748434236364146507923)) (node (lf 1369155862660481040) (lf 8855256889685120040976) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 15101255833) (lf 9298239971626505338924) (lf 15101255833) (lf 15101255833)) (node (lf 136905775456441) (lf 74774038937608) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3959660571) (lf 1008892084880695324) (lf 1098992670636376120) (lf 3959660571)) (node (lf 94902964506261946789871642) (lf 8264916047727113371672) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827035) (lf 9298167921729048674362) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 8560181039900245147660) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 155655) (lf 3227907) (lf 747678905225494548) (lf 155655)) (node (lf 51131384569869) (lf 119859855032410) (lf 120953527566396) (lf 51131384569869)) (node (lf 516155) (lf 8855274908481676066840) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 123159932829786) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92918464454791) (lf 3391797) (lf 801730896981262372) (lf 92918464454791)) (node (lf 1351717) (lf 1080971125435793466) (lf 1351717) (lf 1351717)) (node (lf 12175328513094792527882) (lf 123155772080156) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712016041) (lf 936839988334166054) (lf 16712016041) (lf 16712016041))) (node (node (lf 13892968591) (lf 3539297) (lf 7674737338654227218470) (lf 13892968591)) (node (lf 33538124898341) (lf 85771570872336) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929206034056095482002) (lf 7822203208151649861676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 7305541231908302716936) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 1008913528579162128) (lf 107759387836464) (lf 1237015)) (node (lf 4094107685) (lf 9150512881256066826256) (lf 4094107685) (lf 4094107685)) (node (lf 121510733439131) (lf 9298086850338686091310) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980598971) (lf 1098959682334261260) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597587) (lf 3326221) (lf 945837291111579668) (lf 1597587)) (node (lf 990879889489084564) (lf 11543273516) (lf 990899677409542212) (lf 990879889489084564)) (node (lf 1728707) (lf 8265123213309972791320) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 9150593980134220103758) (lf 1876069) (lf 1876069))) (node (node (lf 2885787659) (lf 3195205) (lf 828752495416639524) (lf 2885787659)) (node (lf 96218610196615) (lf 1008919579315667022) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912858300615) (lf 819749701456150572) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930605) (lf 16375341104) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907429036952849055752) (lf 3408241) (lf 801734196187250730) (lf 82209907429036952849055752)) (node (lf 95119232770189) (lf 1008898685172187152) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 7896044227642150830124) (lf 117112149942421) (lf 117112149942421)) (node (lf 1117027414004498644) (lf 7231862342004387381256) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14429905047) (lf 10939990040) (lf 134154377887792) (lf 14429905047)) (node (lf 135802102669491) (lf 6346382606463792283672) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 8264979114614571089974) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025498287898684) (lf 765688906493804556) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 13221568645) (lf 3522845) (lf 7305793440084505690132) (lf 13221568645)) (node (lf 1319063) (lf 1135014320024813612) (lf 1098999268914200650) (lf 1319063)) (node (lf 12027736550504384708614) (lf 94568469331996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 738665112055087112) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957921293) (lf 3408207) (lf 909817291930681380) (lf 24740957921293)) (node (lf 128104447402121) (lf 1080983768276009050) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192721) (lf 12215189558) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943791) (lf 107759388057668) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422773267) (lf 3391869) (lf 1044928579286925354) (lf 3422773267)) (node (lf 96218677297294) (lf 6862972500923845558288) (lf 96218677297294) (lf 96218677297294)) (node (lf 12618104422856248573974) (lf 8855392013067104190508) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 936823494652854280) (lf 2039929) (lf 2039929))) (node (node (lf 12416393367) (lf 783715955829489692) (lf 1098987172675502130) (lf 12416393367)) (node (lf 12416639145) (lf 1008898685709058072) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232520916) (lf 9298167919530025418806) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 909407) (lf 828739301277106188) (lf 909407) (lf 909407)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 8117513229723985657876) (lf 11208302727)) (node (lf 1319069) (lf 963877534855512118) (lf 1319069) (lf 1319069)) (node (lf 1630345) (lf 100066027552796) (lf 1630345) (lf 1630345)) (node (lf 13282196226605860044900) (lf 81368088707092) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 774704907479523466) (lf 3424599) (lf 91263492030502) (lf 774704907479523466)) (node (lf 90068884532266470469812234) (lf 756688309945827344) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102157552558725185994768402) (lf 981901278274338900) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111225344864161882050265136) (lf 114356457701439) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 46731190542357) (lf 878285499884830736) (lf 134152767078448) (lf 46731190542357)) (node (lf 63225878437907) (lf 7822257235954015617040) (lf 63225878437907) (lf 63225878437907)) (node (lf 16711950549) (lf 8264961095818015064110) (lf 16711950549) (lf 16711950549)) (node (lf 16712114409) (lf 8117504215927661133832) (lf 16712114409) (lf 16712114409))) (node (node (lf 85232590957988797898440714) (lf 1080971123422527516) (lf 891820483057057852) (lf 85232590957988797898440714)) (node (lf 102816351084699) (lf 6862972505321892069400) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695248) (lf 117661569302606) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658034785) (lf 8560226075896518934540) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 1098969578475929620) (lf 1138821)) (node (lf 85837127663781805736280076) (lf 131954482937968) (lf 7453376426261984362564) (lf 85837127663781805736280076)) (node (lf 2097336) (lf 117657945423896) (lf 2097336) (lf 2097336)) (node (lf 1876163) (lf 136354475212896) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432581) (lf 3424567) (lf 891802890870849572) (lf 84122371432581)) (node (lf 125905424130181) (lf 13826023502) (lf 125905424130181) (lf 125905424130181)) (node (lf 1053962173398212802) (lf 7896134290838605381660) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742795) (lf 945849386612178986) (lf 7315742795) (lf 7315742795))) (node (node (lf 26939175854093) (lf 3342691) (lf 8560226090190170095654) (lf 26939175854093)) (node (lf 59927477723179) (lf 8264843985735028801552) (lf 59927477723179) (lf 59927477723179)) (node (lf 46734814781461) (lf 9297942734051098345516) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 6051198663690790535176) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838675991) (lf 1116999919636250640) (lf 990900775847247920) (lf 5838675991)) (node (lf 1387141674337452052) (lf 8855401004873196158992) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 120410684874907) (lf 9298113871936450363438) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 7231862344203410636812) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409359877) (lf 3522833) (lf 134150351093780) (lf 1409359877)) (node (lf 270363) (lf 981891932693938220) (lf 134153572810820) (lf 270363)) (node (lf 1459221259480481796) (lf 9298167903037351002136) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315693637) (lf 8265123246295321624660) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033517067) (lf 3342661) (lf 891802890870947876) (lf 5033517067)) (node (lf 100617059360903) (lf 1117005970372755534) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 954857690277511212) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314407980) (lf 134152364482610) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 114908697043081) (lf 3506545) (lf 891806189405831210) (lf 114908697043081)) (node (lf 11611177100) (lf 6420241635954756255760) (lf 11611177100) (lf 11611177100)) (node (lf 14832803989) (lf 9297996777246626889772) (lf 14832803989) (lf 14832803989)) (node (lf 8121147447) (lf 747672308155727880) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619751945) (lf 963859940656201752) (lf 134154512121904) (lf 18143619751945)) (node (lf 135801968418983) (lf 85772107743256) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556701) (lf 123157516910646) (lf 68725718556701) (lf 68725718556701)) (node (lf 140754468946164) (lf 801717702841729036) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 11074183301) (lf 3490079) (lf 7748524305053594992660) (lf 11074183301)) (node (lf 1269903) (lf 13087653934) (lf 1098999269316853840) (lf 1269903)) (node (lf 15503909063) (lf 8855211860285916020764) (lf 15503909063) (lf 15503909063)) (node (lf 16040927463) (lf 882780300131205128) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887652997285959254020) (lf 3539279) (lf 1098992669294198820) (lf 9887652997285959254020)) (node (lf 128105521160329) (lf 1080987066810892384) (lf 128105521160329) (lf 128105521160329)) (node (lf 1513271053890756624) (lf 1008908582387449914) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8855513644349823500462) (lf 945864779774967878) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 3539325) (lf 1044932977064558640) (lf 10403094675)) (node (lf 26941189365777) (lf 9150368766067990708240) (lf 26941189365777) (lf 26941189365777)) (node (lf 16577650887) (lf 9150548925446248644652) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259417144) (lf 134149545787400) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268876937) (lf 837759151358033948) (lf 1098999267303587890) (lf 10268876937)) (node (lf 136901614297257) (lf 6420241640352802766872) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135028616763703452) (lf 119859250413626) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105583) (lf 909804095509331980) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208417415) (lf 3326251) (lf 990873289130475540) (lf 11208417415)) (node (lf 15100813465) (lf 1080963977066709046) (lf 15100813465) (lf 15100813465)) (node (lf 14027366537) (lf 8043600157037493141532) (lf 14027366537) (lf 14027366537)) (node (lf 1621361844068098148) (lf 936830092729516052) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1140973575) (lf 3359067) (lf 990883183661023270) (lf 1140973575)) (node (lf 102815948431499) (lf 83572547584016) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410953392339) (lf 1008923975550238806) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192074449) (lf 115455969452114) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 83418980732527781374738436) (lf 107213659176976) (lf 114354578489392) (lf 83418980732527781374738436)) (node (lf 133603213598867) (lf 9297996761853464100880) (lf 133603213598867) (lf 133603213598867)) (node (lf 1843353) (lf 8264979110216524578862) (lf 1843353) (lf 1843353)) (node (lf 141303956185273) (lf 1098993766926794760) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698127515) (lf 94569275613228) (lf 107759387836476) (lf 14698127515)) (node (lf 137451504222362) (lf 8043564126041450856472) (lf 137451504222362) (lf 137451504222362)) (node (lf 12987084341976450596896) (lf 138552290541646) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249050849) (lf 990868891083964428) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 765693307761541140) (lf 1138823)) (node (lf 121506572230805) (lf 819749701120606252) (lf 1098989372906750020) (lf 121506572230805)) (node (lf 1597507) (lf 136349643374616) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 138555109113976) (lf 1892547) (lf 1892547))) (node (node (lf 92919001391241) (lf 3359035) (lf 990882084149395492) (lf 92919001391241)) (node (lf 1026913085091496068) (lf 15033720928) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8634058124478159274122) (lf 9150539909450900865052) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 107758515421232) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175837705) (lf 3309929) (lf 828755793683021866) (lf 26939175837705)) (node (lf 59926672416805) (lf 774711504548495376) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832804051) (lf 7822239236948668891180) (lf 14832804051) (lf 14832804051)) (node (lf 9224480056519836713138) (lf 7231790284410349322248) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893331) (lf 92369177567256) (lf 990902974870536240) (lf 10268893331)) (node (lf 31339772698647) (lf 9298140877041540218896) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029609626) (lf 9150566940944269787182) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732019293) (lf 738667311950757900) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 2483134469) (lf 3408153) (lf 1098979474080727060) (lf 2483134469)) (node (lf 221207) (lf 1008913530458210348) (lf 1098992671575900230) (lf 221207)) (node (lf 14295801989) (lf 783718704608559132) (lf 14295801989) (lf 14295801989)) (node (lf 15638241477) (lf 9150566962934502342742) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3293511) (lf 1044925280483246116) (lf 13624254603)) (node (lf 8486285992611741450374) (lf 1080980471888609364) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8191291231262545068174) (lf 1116987276863143980) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211023) (lf 936849883938816056) (lf 7584211023) (lf 7584211023))) (node (node (lf 936836693155233932) (lf 3408249) (lf 93465736609834) (lf 936836693155233932)) (node (lf 26941189316623) (lf 7600833256674315042832) (lf 26941189316623) (lf 26941189316623)) (node (lf 134705007206597) (lf 123156845821996) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130775) (lf 8560054936911655288840) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330320810210796666888) (lf 1080953530968047640) (lf 127550597431344) (lf 10330320810210796666888)) (node (lf 1107986675685277846) (lf 8855139800492854706200) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123709890977949) (lf 8265069186607118663734) (lf 123709890977949) (lf 123709890977949)) (node (lf 140754468896988) (lf 891789696731316236) (lf 140754468896988) (lf 140754468896988)))) (node (node (node (lf 1105927) (lf 3227941) (lf 7748542319452104507412) (lf 1105927)) (node (lf 2214830105) (lf 1008901984982138926) (lf 1098999269451071570) (lf 2214830105)) (node (lf 14027382981) (lf 95667980976156) (lf 14027382981) (lf 14027382981)) (node (lf 16040911015) (lf 990866691188293640) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049483) (lf 3342673) (lf 990882085223497764) (lf 95118293049483)) (node (lf 8560118005452542083208) (lf 1135030264486920288) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 132506252353743) (lf 14631108698) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695761) (lf 134153706922054) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161207443) (lf 3441023) (lf 882806686598234160) (lf 14161207443)) (node (lf 1369121227842879504) (lf 7822239221555506102288) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1761493) (lf 8855446056262632734764) (lf 1761493) (lf 1761493)) (node (lf 1693423836756508728) (lf 891787497708158984) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 12416393353) (lf 927848736091652124) (lf 101162318004280) (lf 12416393353)) (node (lf 1116994424628641944) (lf 7600833261072361553944) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 778331) (lf 138550948364346) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 134149814321164) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1122313) (lf 3506479) (lf 134150351585300) (lf 1122313)) (node (lf 303139) (lf 1135014320695902262) (lf 303139) (lf 303139)) (node (lf 1908945) (lf 102265050841116) (lf 1908945) (lf 1908945)) (node (lf 15638257833) (lf 90164181729316) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731956875) (lf 3277149) (lf 801731997163995174) (lf 9731956875)) (node (lf 8633859947400709554314) (lf 8855121781696298680336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133604958691475) (lf 1117015864165466208) (lf 133604958691475) (lf 133604958691475)) (node (lf 140753663541456) (lf 134155183292479) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 117108525703317) (lf 819744752043212816) (lf 7248248880) (lf 117108525703317)) (node (lf 1089973376418857106) (lf 119856431841296) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398278219) (lf 119858445107246) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 134149546278920) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 107214867333178) (lf 111057922768956) (lf 14698111115)) (node (lf 8389107771) (lf 9297942723055982067736) (lf 8389107771) (lf 8389107771)) (node (lf 9445746397716005126304) (lf 131955623329876) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105593) (lf 738671705970737172) (lf 2105593) (lf 2105593)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 8560027921910960783380) (lf 286725)) (node (lf 33537050976269) (lf 113262785265742) (lf 134154377887804) (lf 33537050976269)) (node (lf 8389107757) (lf 9297978751853001097240) (lf 8389107757) (lf 8389107757)) (node (lf 942183) (lf 131955757547606) (lf 942183) (lf 942183))) (node (node (lf 1188963496369373188) (lf 3309873) (lf 765702100633337892) (lf 1188963496369373188)) (node (lf 1368227) (lf 981891933633462330) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 116558702215196) (lf 1663051) (lf 1663051)) (node (lf 16712081641) (lf 134151425220644) (lf 16712081641) (lf 16712081641))) (node (node (lf 13892706443) (lf 3473761) (lf 990883183661121574) (lf 13892706443)) (node (lf 33538393350187) (lf 6420169578360718196752) (lf 33538393350187) (lf 33538393350187)) (node (lf 8043744303020015894674) (lf 6715398563727063498796) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255332403) (lf 630578717843881992) (lf 8255332403) (lf 8255332403))) (node (node (lf 954846693886673028) (lf 927831143100301328) (lf 945863679390810160) (lf 954846693886673028)) (node (lf 4094058533) (lf 7822347307946563190800) (lf 4094058533) (lf 4094058533)) (node (lf 104576584825608357357895706) (lf 7822347324439237607470) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 7674512144379207122956) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1335435) (lf 3195149) (lf 882786895388868628) (lf 1335435)) (node (lf 121506572181645) (lf 878304193461829676) (lf 8117513256112264724548) (lf 121506572181645)) (node (lf 1614019) (lf 9298086838244058185752) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 9150548944137946316878) (lf 1990819) (lf 1990819))) (node (node (lf 1138699) (lf 3350935) (lf 7674647265562168016932) (lf 1138699)) (node (lf 10847144907794593103878) (lf 16913031292) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 43435743043599) (lf 9298239962830412316700) (lf 43435743043599) (lf 43435743043599)) (node (lf 1126030764498567338) (lf 120952655151152) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 82209907429028706310520840) (lf 3309933) (lf 990885382684278826) (lf 82209907429028706310520840)) (node (lf 59927477723173) (lf 954855489643642896) (lf 59927477723173) (lf 59927477723173)) (node (lf 134705007206611) (lf 9297978762848117375020) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298276040563618513108) (lf 1098959682065825800) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429642899) (lf 878301993096364056) (lf 990906273405468720) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 9298239956233342550032) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 9298239972726016966702) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227553852) (lf 747674511205515276) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 9463472261) (lf 3391773) (lf 1044916484390223892) (lf 9463472261)) (node (lf 778255) (lf 1135001672419213347) (lf 8560226109981379395658) (lf 778255)) (node (lf 12027736550504854511682) (lf 1080956280015552540) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1099005867796758692) (lf 9298276029010826690656) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 13624500363) (lf 3293515) (lf 1098986072224333860) (lf 13624500363)) (node (lf 128104447402149) (lf 1135024766928781398) (lf 128104447402149) (lf 128104447402149)) (node (lf 62128917192783) (lf 1008901985317683246) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 891820484734795844) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 3187075) (lf 8560226092389193351210) (lf 3422724115)) (node (lf 131403384971431) (lf 9150359758868735950864) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 9150512896649229615148) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 882780298319101960) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462613) (lf 107213659275292) (lf 97863783120946) (lf 101715094462613)) (node (lf 8120639543) (lf 837761899868667928) (lf 8120639543) (lf 8120639543)) (node (lf 123709890928797) (lf 8265123229802647207990) (lf 123709890928797) (lf 123709890928797)) (node (lf 1007727) (lf 76973062094860) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4765048839) (lf 3227943) (lf 8560226080294565445652) (lf 4765048839)) (node (lf 6509830161) (lf 13087719478) (lf 6509830161) (lf 6509830161)) (node (lf 15638077639) (lf 9150368772665060474908) (lf 15638077639) (lf 15638077639)) (node (lf 1908841) (lf 134149814607884) (lf 1908841) (lf 1908841))) (node (node (lf 6346382602072256233604) (lf 3424597) (lf 765703200144965670) (lf 6346382602072256233604)) (node (lf 32438747488267) (lf 1135043456478969976) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033618231379) (lf 1008919577503727694) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129454063665) (lf 945870277333106768) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 1597475) (lf 990893079265738800) (lf 1220629)) (node (lf 1466419) (lf 9150404794865009737744) (lf 1466419) (lf 1466419)) (node (lf 2040023) (lf 9298276000423524368428) (lf 2040023) (lf 2040023)) (node (lf 16712130745) (lf 134149545885704) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107144219) (lf 1008892084880957468) (lf 1098999267706241080) (lf 6107144219)) (node (lf 94905178124558541550665770) (lf 9150359763266782461976) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827031) (lf 9150666026733141884986) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 891789699281633292) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 747678906030800916) (lf 155659)) (node (lf 85835946946058649289785356) (lf 123156577935456) (lf 134155183292476) (lf 85835946946058649289785356)) (node (lf 516151) (lf 9297996766251510611992) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 131956025983066) (lf 1892581) (lf 1892581))) (node (node (lf 9731907719) (lf 3424565) (lf 828752495148138532) (lf 9731907719)) (node (lf 10773348923200854310916) (lf 1116999922454822970) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175328519691862294538) (lf 131951865233436) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9150666052579048063144) (lf 945847187588923430) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7600842263877932630150) (lf 3162467) (lf 8117459196424061763622) (lf 7600842263877932630150)) (node (lf 24741897609229) (lf 7600761199080276983824) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 7895990184446622285868) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 8117197971152999383048) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677910035) (lf 1080953530431176720) (lf 134153572483120) (lf 1677910035)) (node (lf 4094107669) (lf 8855391997673941401616) (lf 4094107669) (lf 4094107669)) (node (lf 138003542139083) (lf 8265096203806836424750) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 6272631652368769122316) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 7158066364012550996100) (lf 3375377) (lf 990873288056373268) (lf 7158066364012550996100)) (node (lf 990879889489084556) (lf 13087637548) (lf 1098999268511547460) (lf 990879889489084556)) (node (lf 1613893) (lf 9298140881439586730008) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 9298167932724164952142) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033271307) (lf 3227973) (lf 828752498637864996) (lf 5033271307)) (node (lf 127005338443943) (lf 1080977167783411747) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405666967755) (lf 837764099965665324) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594314408036) (lf 882803389875388466) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 79724190736521) (lf 3441009) (lf 1098976177022189610) (lf 79724190736521)) (node (lf 11611226276) (lf 1080956279210246160) (lf 11611226276) (lf 11611226276)) (node (lf 134704470319253) (lf 8264979109117012951084) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135041812513980628) (lf 8560027915313891016712) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7896026202252887867526) (lf 10201096216) (lf 990907372917112880) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 6420169582758764707864) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057749) (lf 113261912113206) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245789) (lf 7674611223571009454092) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 10000375941) (lf 3359007) (lf 8560172037099036901396) (lf 10000375941)) (node (lf 1319055) (lf 819750800632234030) (lf 134153975464010) (lf 1319055)) (node (lf 14430101703) (lf 7600833263271384809500) (lf 14430101703) (lf 14430101703)) (node (lf 7047274567) (lf 747672311309844488) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887580933094851559428) (lf 3440975) (lf 8117504231320823922724) (lf 9887580933094851559428)) (node (lf 101716168319113) (lf 1080983770423492698) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513271053890756686) (lf 12483625018) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16040911055) (lf 134153572704324) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570256915) (lf 3416479) (lf 97860561813552) (lf 5570256915)) (node (lf 130853629149350) (lf 95667175669776) (lf 130853629149350) (lf 130853629149350)) (node (lf 14430134471) (lf 9150539918246993887276) (lf 14430134471) (lf 14430134471)) (node (lf 66528440295481) (lf 990866690986606600) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 101715631349909) (lf 878297595318222876) (lf 1098989371698790450) (lf 101715631349909)) (node (lf 12416639129) (lf 1080956279747117080) (lf 12416639129) (lf 12416639129)) (node (lf 1008927827197329564) (lf 9150666024534118629430) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 115457138689183988937637950) (lf 828739304498331660) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355786375) (lf 3195179) (lf 945837292856688660) (lf 13355786375)) (node (lf 15100813469) (lf 981891933365026870) (lf 15100813469) (lf 15100813469)) (node (lf 15637995657) (lf 7600878299267658596380) (lf 15637995657) (lf 15637995657)) (node (lf 1621357445551800420) (lf 81370236190740) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 774704907278172292) (lf 3473751) (lf 882796790993518630) (lf 774704907278172292)) (node (lf 102816082665643) (lf 6346364587667236257808) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438002440724053245970) (lf 1008922876038611028) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 111225898279995991998988336) (lf 114356457824336) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1677893637) (lf 734172510832263184) (lf 107756703416368) (lf 1677893637)) (node (lf 102816619585683) (lf 8043618164838932889616) (lf 102816619585683) (lf 102816619585683)) (node (lf 2040021) (lf 8855256906177794457646) (lf 2040021) (lf 2040021)) (node (lf 136905641238713) (lf 936823496532164616) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537361555) (lf 1116999920441557020) (lf 936856480001851452) (lf 10537361555)) (node (lf 102816283967642) (lf 95667712540696) (lf 102816283967642) (lf 102816283967642)) (node (lf 12986944728738600452128) (lf 123159127523406) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8657969249) (lf 936825695555420172) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 765693303735009300) (lf 1204357)) (node (lf 85837127663780156267462668) (lf 136352529449080) (lf 8117459212916736180292) (lf 85837127663780156267462668)) (node (lf 17181376672) (lf 119856968712216) (lf 17181376672) (lf 17181376672)) (node (lf 1876131) (lf 138553498501216) (lf 1876131) (lf 1876131))) (node (node (lf 92918464454789) (lf 3473719) (lf 909817289648767012) (lf 92918464454789)) (node (lf 774711505958748292) (lf 14228676692) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 981897982089117834) (lf 8265069172313467502620) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742763) (lf 134151827873834) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175854089) (lf 3178857) (lf 936839989206581286) (lf 26939175854089)) (node (lf 59926403964941) (lf 8855139796094808195088) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995510293) (lf 6863008545114027376684) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315731) (lf 666607514862911496) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691175955) (lf 1134996725959720976) (lf 1044943972181000240) (lf 3691175955)) (node (lf 1387141674337337364) (lf 9298122862643030704144) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 9224371956933029675210) (lf 8265105211006091182126) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 7305649320498383061004) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 7674647256766074994708) (lf 2483101701)) (node (lf 270359) (lf 1008900880973791267) (lf 8117504250012521594950) (lf 270359)) (node (lf 11953940565910645915652) (lf 9150666008041444212760) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693605) (lf 8855446078252865290324) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 3162439) (lf 909817289648865316) (lf 9597722763)) (node (lf 127005875364007) (lf 1135020368882270286) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532717199) (lf 963864889532268588) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788191944845590572) (lf 134152364744754) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 114909770817677) (lf 3539313) (lf 909820588183748650) (lf 114909770817677)) (node (lf 1433647) (lf 6715389541134645952528) (lf 1433647) (lf 1433647)) (node (lf 16443416773) (lf 113261241024556) (lf 16443416773) (lf 16443416773)) (node (lf 7986896951) (lf 747672308961034248) (lf 7986896951) (lf 7986896951))) (node (node (lf 31337759285257) (lf 963877532842246168) (lf 1044956066809086000) (lf 31337759285257)) (node (lf 135801968320663) (lf 7600761203478323494936) (lf 135801968320663) (lf 135801968320663)) (node (lf 12839366271999406669852) (lf 131953610063926) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153060609606975708) (lf 828739301008605196) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13221666949) (lf 3522847) (lf 891794097328144404) (lf 13221666949)) (node (lf 1237135) (lf 927837191689322542) (lf 1044949470007853136) (lf 1237135)) (node (lf 14430036103) (lf 9150359765465805717532) (lf 14430036103) (lf 14430036103)) (node (lf 16577798375) (lf 891787499385962504) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887652997286160605188) (lf 3178833) (lf 945846088949710884) (lf 9887652997286160605188)) (node (lf 828755251310133384) (lf 1080987068958376032) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15101206735) (lf 13825802318) (lf 15101206735) (lf 15101206735)) (node (lf 1974385) (lf 990900776048754758) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 3359103) (lf 97863783039024) (lf 12013707411)) (node (lf 62125695688749) (lf 9297942718657935556624) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804116164807) (lf 9298122878036193493036) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693423836756623416) (lf 801715507710803976) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 12416393365) (lf 878304192388087836) (lf 1099005864373452850) (lf 12416393365)) (node (lf 12416524441) (lf 6715389545532692463640) (lf 12416524441) (lf 12416524441)) (node (lf 1135030266232471708) (lf 123157785346106) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105567) (lf 936825693676208140) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355901063) (lf 3359023) (lf 1098999265290321940) (lf 13355901063)) (node (lf 1319057) (lf 1080971125167358006) (lf 1319057) (lf 1319057)) (node (lf 1908933) (lf 8264961085922410414108) (lf 1908933) (lf 1908933)) (node (lf 136905372803303) (lf 1044916484390510612) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3154255887) (lf 3391835) (lf 1044926379994775590) (lf 3154255887)) (node (lf 129205167038635) (lf 7600743184681767469072) (lf 129205167038635) (lf 129205167038635)) (node (lf 118211795902611) (lf 1080981569588297814) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011731804368) (lf 134154512121919) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 86321931657363) (lf 774708755769425936) (lf 115454224334896) (lf 86321931657363)) (node (lf 837769598262853778) (lf 113259361976336) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2039961) (lf 9150422825756193669166) (lf 2039961) (lf 2039961)) (node (lf 17249018041) (lf 1098999264485015560) (lf 17249018041) (lf 17249018041))) (node (node (lf 12550627475) (lf 107213927809068) (lf 134153572483132) (lf 12550627475)) (node (lf 1126002723126591642) (lf 8264925054926368129048) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305041) (lf 117661971955796) (lf 15101305041) (lf 15101305041)) (node (lf 2105597) (lf 1044912086612508684) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1204359) (lf 3260681) (lf 1098971777499217940) (lf 1204359)) (node (lf 121506572230797) (lf 878301994438541356) (lf 8117504248913009967172) (lf 121506572230797)) (node (lf 565315) (lf 138548666662936) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 7896161339924160348238) (lf 1892515) (lf 1892515))) (node (node (lf 10268844169) (lf 3391803) (lf 1044925280483147812) (lf 10268844169)) (node (lf 1026915284114751620) (lf 15033983072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 9298113862040845713436) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 122608700391472) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 3342697) (lf 93462515286058) (lf 44531361882121)) (node (lf 33538393350157) (lf 783718703803252752) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295916741) (lf 7896026213243641315372) (lf 14295916741) (lf 14295916741)) (node (lf 139104933028083) (lf 7674512142180183867400) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268893319) (lf 107213659242520) (lf 1044946171204288560) (lf 10268893319)) (node (lf 65424767508519) (lf 8855446040869469945872) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956382669815962) (lf 8855446057362144362542) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019261) (lf 1098968478427414540) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 4630618117) (lf 3424537) (lf 882786895388966932) (lf 4630618117)) (node (lf 221199) (lf 1080958479508570156) (lf 8117513257211776352326) (lf 221199)) (node (lf 1026937276495052932) (lf 11275567132) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241445) (lf 9298167937122211463254) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3342663) (lf 90167201726500) (lf 11476787339)) (node (lf 8486322021408760414342) (lf 981902379597906006) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125297806) (lf 1135001675372658732) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584210991) (lf 107758515421244) (lf 7584210991) (lf 7584210991))) (node (node (lf 936836693155233928) (lf 3424633) (lf 134151827587114) (lf 936836693155233928)) (node (lf 61026184060967) (lf 7822194185559232315408) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510330671253) (lf 131952938975276) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 765686710691774472) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428900450345598996) (lf 1080971123154092056) (lf 134155988697136) (lf 10330428900450345598996)) (node (lf 1107986675685179542) (lf 9150287705672744402968) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 139103053766869) (lf 8855364996966898057270) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056887) (lf 909804095509233676) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 909808495837659156) (lf 1006706695)) (node (lf 2214830097) (lf 1008913530592428078) (lf 1099005867192025180) (lf 2214830097)) (node (lf 1630405) (lf 7600842270470639566876) (lf 1630405) (lf 1630405)) (node (lf 16577781959) (lf 1044909887320743944) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720901) (lf 3162451) (lf 1098999266364063780) (lf 86321394720901)) (node (lf 1044936279962468488) (lf 1117024659922944112) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16175079633) (lf 15033761888) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695729) (lf 936859779543466058) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013756563) (lf 3473791) (lf 891813885987192880) (lf 12013756563)) (node (lf 1369155862660497452) (lf 7896026197850478526480) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14430150809) (lf 9150593961442522431532) (lf 14430150809) (lf 14430150809)) (node (lf 16712130805) (lf 936823494652952584) (lf 16712130805) (lf 16712130805))) (node (node (lf 6789122479188201341064) (lf 954870333855924252) (lf 134152767111224) (lf 6789122479188201341064)) (node (lf 1531963) (lf 7822194189957278826520) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 8265105217603160948794) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 8117450174931155845132) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13745036271623) (lf 3522863) (lf 747687701318516772) (lf 13745036271623)) (node (lf 319523) (lf 13087752250) (lf 319523) (lf 319523)) (node (lf 1712265) (lf 7822257242551085383708) (lf 1712265) (lf 1712265)) (node (lf 136905372803301) (lf 882795693293994020) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9731956871) (lf 3318163) (lf 1098976176753754150) (lf 9731956871)) (node (lf 8633913990596238000266) (lf 9150269686876188377104) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605361377491) (lf 1135030262674980960) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731804368) (lf 134155988697183) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 117108525670533) (lf 878301992559493136) (lf 16375054384) (lf 117108525670533)) (node (lf 8929061901273685835922) (lf 123154966773776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278171) (lf 123156980039726) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615707) (lf 6051198665889813790732) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698373275) (lf 1376291) (lf 134153975185468) (lf 14698373275)) (node (lf 33539064438813) (lf 6863008534118911098904) (lf 33539064438813) (lf 33539064438813)) (node (lf 843877) (lf 136353669906516) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 738671706776043540) (lf 17248952545) (lf 17248952545)))))))
set_option maxRecDepth 524288 in
private def p37316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x186c3cc48778cc64a52438c173042520ce40192de8e6f1fdc3dc4197899a099c3f785db0d7e104407b83df1202241c4ac8933109e21dc4ab883312624cac1a1812902561bbc37882e30ca2018c05680330d2e18bc176887310e223fc49c88111222219c008860d0552065c39b82490f9e07843be83f4a65f200c996c27b08314cae35f841106b203dc1a0492d929a253c4965329820204f2993c7f708314c962ed87ef099a17ca991c27708311ef607180dd0f7a01c40175321883e18d421a531f815a4b1213cc27925f11d963b287750fc14c7605a82eaa63734f43568e16a6330a1402a829ca62f040c09d5315a18e18dc91a531382c614321d2c40f0749020e01c843501064c4640d88aca61f18fc078530d807210d2985c42900e6043422d4373805e06941b983bca6130144078530783ea07c424b53058bce069c981c02f03de09625bbc4cd098e2dda980c95910ed4bfe2ed85f304224bf64818847929e211a3c3c7890f0e18aa97dc27725f3040409f429b8d3a1b52078c285053503b6076801501e10af614382bca5ef02f424c5295850e4a5297ac7fd07a2106a979c6a109321254013878f0c554bc631d876f0d1d4bbe11f8128a5db10a413b813f00e6040c22d414184ee050225fc5e9021a12fa975c0bd09354ba63c784f90b3524264858908a5cf09dc09f52e5809e046401752e38f0a07ac1f452e18d861f8296fc27b08354b7638d816306f54b6e080873b84ee04e2119c70b0c561cec39642318462092c11952d98ca6019c22652d7851e4b5604292d390b6206e4a4881aa5a31b2437e52cf826a03a2966c78d0fc14b2e492885ca58b00cc08f80d0a587201c45552c18d2a1aca95ec697062e1aca95dc0e70436088412c52b9886a1adc95bc8af124b24e449252b58e9206b41de48c19182251c45552b39182251c42c52ad8c4a184c21f52a58e321e5c1be4837925620da941c8c1128e2092937c8411216250a8a0c53b03093aa636386fc9d3f093c12683530fba0efa471c6c906a5231e20781930e6a0e9c3ad889112b224ea437c78b0b35062e31f8298830b062c00b81848ee71dcc18e831b1e251dce78283231e611d8e05d80e68e031d8c3b987e08d7310ac43746b58d72180435a46fb8df61f5438048b98d2a1ada437c6a5018e1262435d1dd05864422432c6050cdd04660aa815304b1001e08c8117000e219423891aa90c74b14431486580724632003c11701ee046407c811101e64aec00392c3257112fe36984be902717a436984c28f7b086c11080dd04b2054c40947bb8f761f443de4813850e03a4017821b044249ba405c28b2505001e01a80071016238c238902a8013002400192bc901700e401a9027050a00e4018886b06060cb474f9121118e21bc405886511724b1c94690ef1026460410d822101ba10a403c825902a600ba435c031253e00e43219140902f17a425f452d862a231a003c035000e205c29680078072462c8c292a5000e4ad240bd03108e640aa29fc81710d514b63228427050a00e401a8031116e10fc95992ad000e14fc21384730a5a3aa487b821b044203740bc825900ea00ba003c009000e000432982a7089621a445ec8ff11794ab695b92aca28300c407580bb017a45048b792c122414aee08c92bb006e00cc7cc8037006600e42388f94a593251c46048b78c8a4a7a403c807116d4b1e00380010ca20a9a962c947122d4abe21392aea58700dc238909890db251c43652aba57e230a463c00700061a5c1754813807200c4003800325560c0c196918d22421a5c17588731026231c0748009000602f42469182a58300240038003062a0bac4398813118e123490e51418d2e1a548a052bb822e00cc01a92bb1f02238e3228427006214e421f480f901e238a946c00900022466327844a8a87202c48c453fa3524b04879452d884e11cc074843f20623aa48de80b9017a14fc2968543233e46dc8d885990f4615f46be8e11251a1ef2952c039254a0a14018918b21de4b06163829ca57f202c45c52bd8d2a123295dc03900663eea95cc039006e424a95bc47308c2464a95ac46723014ab6956918aa56745bc8ba847322f54ac64a48864a55f19042a1843ea55b465c22e91a8a55700c407852a99026231a953c865129221ba952c63f0c8a462a951c94710c54a8649c8870a53f0a1414f529d920e4a6e4998832834f069c0d5802e834b06a40d2802ea533179408180ff005e13ec2cd85990d4212620cec19f033a00ba94bc78b03ea166a94ac079057d4a4e1368418a52322744ac894aa51f055c1bd408d811a025c017528d8faa1cc617883508e571cc4309872aa5174a247d4832922514a2618e831b060a3eca943cf9121420c5c842528586460c2489e51e98dce1b8c8f4528382ae1c441bd528183e207d424d527f849e0954117428f84fa0a3a93ac2870c360dc416050b1a16249d48608383239149f63e882f507e942c68588381071a42aa93dd16d071a428a93cca9b09ce2a6293bc7d103e60fca8ffc42d085647fc904920f0afa2a6a93ad1df216342c41c391c2a4e749cc37186dd22f549ce8be86e7242149c6038926f80ea0962936c2c3066949ae029843ea4d3013c0c44f03a4d23c0c01980371efd3c0e9348f15007a3c0a934c03500760104782526786560c8418a8fa8a4cb0c5419083272109) (ReplayFast.packedGroup 6 0x4b863f492df8b664e9296bc9310ddd4aee452890ca573058c38d837ca533004c00f81889f670a1c9be47bd809e1ef24b1c0fd2531258602792ba92bf4cfc15e495d883e4ae2475c73311d5256e13092fe8107107c0414959806e4b5a4a7c31f1f6517c63f685f0918f0f24463494d8bba4e5a4a4c03926811e263c492e0928f0c9c9b1494188224d6221cc41f087124e620f930c92671a6c98e4919862e4c7a485c8010df923fe3ff92de91f7108448c48a988564bca1a0c41106810bb614082ec85d70a0417545f38bb617ca223c421088d1136210844c874f103c1d342a984fe0aa2153c27f054d0d0e2088342891b108c24643a3881e0e8a1d0c40f07410f9e20683e6886b107c21a4431883e10c2277c42509dd112621084488897108422544eb884a13aa279c42509e513b621284ec8b0f17742c344a98bc212a2427c8a9109d229645488a4913722a444d487f915221fa41ac8a91069092648582489097242c42548d39216234a453c90b11f5210648588408023229c0084889914e2222430c8a710c120b6453882c9047229c411481191fe2042415c8ff105524c6499893091a324cc468487b926621ea473c94111cd223e4a0888e91db2504476492b929e253247bc94f11ed23964a788e4913f253c44f488d929e223242bc95910ad20564ac881491eb256447a48e992b223a2465c959119522764ac889c9123256444848fd925623f20f6c93903d9236e49c88da918b24e4462488592722212414c939105123664a488d891072524441460d928e1832402c9471009237e4a388de8f9f257c3e7495792c61f3a48ac95b0f9d244e4b087ce921f25743e7485792ae1f3a306c90f0c19215648a860c90a7244c306424990aa0922427c8570491210e4298248902b213c12441ed908607b2008c815002120464088010901b2034008480990120042402c80500214f3613085db0be6240c4a7894d0f021ea21f2c40d07c90fa620683e887d710341f545858bba16122a5c5df0a9515362ef854c89571784255448b8846122a247c423091d1226211848889e3109427853a58bb617c22f6c5db0bd917be2ed85eea73f0b149cf486f8bca21ba9bac2c526e94dae143936aa4d7109c9355373884e4dca9bdc28926f54dc62169370a6630a149985333850a4cca992c26726494ca613b9328a60f10ac98353138e364c4a975c42b25d54a9614592a4a5c71034971418b850a062a97bc42b25ed4b6621092d8a55b014c95652e98bca4ba294bc5c3252d0a76142829c852f0a1414b4299850a0a62261c5e909850be614482f885fb0a2417e42fb85120bea947c42b24d5165e2f28596887f109c21f449d8856127224bc42b092d12562158494a5030a2c94744bd8bd212f225dc5e9097513062f484c08a0b10b428242bf850e0afa15dc28705750b0614382c085ff0a2417f437785160dda1bdc28b06f51436216850c8a0f10b428342b9850e0ae22acc5e70ab10dfe145837e86f30a2c1bc437d85160df2180c2890601116e214845a893310ac24c449b8856126a285c42d0a15167e2f2859e8b3717942cd45998bca16622cec5e50b3917f621592808bc7178c2fe537988524e929b4c42d26d14d4e14493528c5318a49bc53cb8c864c6299bc285266d4f261369326a5bb0a2c96e52af80ae4aba9e3c63b0e514f162388140a78704fc03882bca78306fc9dfc905107f250441f485190a209229dec043086d20e641c8436a77714ec39553b98c761a3c9dbc61b0e514ed644c88f1921623c244ac94111294ece36486f8a7630bbc1f753af84e204fa9d6c1f304514eae1038f12a75314d40c253a784e610621a5c7e1069609629d2c0790cc6116a9d1c109020a00ba21bc41f086d4e868179179040e3f0a93ec1fb24f914262168508a73f0a14025936b0c1e03c29cec1e5042523ae3f685df272e139c47a88f712b2253c48088eb0be208dc2a5539b8fda16c49c6939984c22434109884d915221329cbc1eb0f0a139c2c2539584e2077a9c9c78d07e14bbe97782108beb176c2fa53918d8a1b0c315538f920a24fe4a0893ea71b176c13085b10be14e2e07182309e473d8c78882071e454e2632c868e922319144885387a0ee48bc28a925c8a131c6c284538583e2037411453838fe61ed29c0d04b241214548fb537fa31e40d428a91b48a13058c284537d8fe64b849b3862aa6f710ac352862aa6f3187401182bea6ef092c12981dea6eb012c03680a490eb229c43a537380b210fa9b8c1590a154dbe00d802301494db600f80a4a6d701b415f53698bca179c28253678cc219743f0536584d2077a9b1c32106563e429b0c42d02b214229afc78d07e54b863f992e0882f1fdc20b535d885a14229adc91d104323fc410521ba43648742509224a6b303dc1a153578f1a0fd29aac1f3045d4d4e35280c705fd4d463f287a8a69f09b4209429f850a190c14f534da69a3ecc7d6830b1fb53ece93383071f654d367d48fb9062a3f1a942c31f25094d2e3188670a6931b44366862a8867107c2195347850202b41765345878a4d0e1e38c1ca68318c421b533f850a0b0c1de82c0a67b01540c0533b9c1e386c2d28e12a67300fc21cc635087122ce47f88b2a66f191402c829ca66b190c394533380a20a5a998c051053d4a56299872a907322d445388389223016407847998c32)) (q (ReplayFast.packedGroup 6 0x9eca4755478e8e0f02aa2c7e90b4a17caa3bc267099251daaa1c73903360e9aaa0c2772a5f0f64a97553f86a654f63ea9292aa7716cc10a5539832a1ccc2a548a1912a2282a9bd32f19f554d69978cdeaa67227c48a553184ee104aa97c7fd083554b613b952b8786104a44dc5f52a3e226c48655298faa1062a93c01301dd4b9605d828925c9549605d80ee8eab1cd41e48754aa4716b42d58e38aa4311f417053e1a7c24e92a86c3c92a19547e1e481930e6a0e9aa8ed51d06520c8c84f551d9f8a0c747cd551ba1c246f418d8ff6a6374c6c70955198a4e167aa8bc6ad0f5954560d68558aa2716945e055118e661d5aa87c193032a347aa86c1932a0905760b0815d04b1542e60f85b31769542696d847f2651541e0c981951b6554163f6942984ca50a2a81c013003a03ba47fc3cd11fd54060f98258a9ff16f42f14e3183e60fd21d9d27507652e365c68e43174a13247184b8d971a13342658e2c971b2e842638b8ca9fb1b4c08684c0a9f742447dc830f223d52f60cd94bca937526c21a54f7a9ee2e0aa7cc1f326bd53de70a84cd1c3153d6388872ca9e750dca78d29d02514d060cd8739049222641d24849808e039a0ddc5db032a4d042fa411783ca103412f8117041e045408e8843107e06ea08bc849108a20fc40a81170375537ea6f81f906ed53be03182a8a9831b4ca6054dfa5ba537c1bc54eda7a60434369935329d7119426154e9842608f40dd54e782d6097410954e586b21bbaa71c841113125564aa8218a95f52bc10954e19c2a16cc64852a586fa4a9438d859aa9bf1c642cd54dd8fb24a941de54db895253664688906a9af0da497154d58b5e0994a674f67a2fe3f7408e8f66a997066ca6554d382ae0ddaa68c35b1979533e9d294cda6fa1ea2a65c5df081a1ce41b483a51136255a6c5c0f901ee362aa64c353055a0ad41ee54c7a7460d4aa62c42d08561662a61c369229d53060868352a97f0b9499554bd8e720e92a5dc01f030152e60b99076907b20f410754b78fce097c35680cd1069235642788d4a96b07e412c54b384aa205a6f0c7810efe3782a52c3cd08361f4c3ea94a4a963213410a54af9096228aa56c6bf054225029cbc83f10854b5e0eb81848f8f1ab41ad84cd0fd24c949cb89070f8e4b5aa54c04f0ec54f3602780e68b0f16cc9e643eb87d652a42c354ab881a227440a83e9031a0d9c1de54a9914e228aa53c2550b39511e25584a90c9e511c24754a585560d4c12b83bea94707a41f454a185de4f4e08693d2a93f034441688b4a93b0bb4031881110e5526e33894998a8622b2a4bc07d0542525633382dea927028409f549182f215e23ffc26f0ffd523e40185e28f2b1e5417b83f4a63f012498f802ea91b074c024948ba63e0292a44c255027d4efe130816d277e4e32a43c0fd027952160ff83f2a9071844310872ca903190c14c547f852e0a6400a861105f951ae17a946aa8fb23b4482547b82da084247bc8f7120551e61e78832a8ef03e409454758c861cb29f6c7f527d951ce3f992d0a8e31a2c36386fea8671c849c85431a8660bbc20c824b049e50c2a37c24f083151b647489010be951ae1b7802ea8d32004991546785de4d5aa17c1e5285d07c60f781f1005d50be201942ea8cb09dc993546383ea08ba1d9c3b306f551860f781790459517e2fa93bfa77e0712a27c6bf01ee24044839301253624c4995944f025151763e987d90f71516e41689288e831d043f054598f220fcca2bc7150fc15156136945390021062a28c6c10681513e18b86eea89b015494f544b8a86216aa24c7d506a5511e9548852a88b1a8c18054438f2a0fd2a20c2e3066550fe07b86bf106950f617793fb04aa4d5aa1dc7f328731a2c9d954378b661fa42f954358fee4e9aa19c2ef0fa21f541fa825527f5065e1ac8196a8634fec3ed83f4a85f1e041f547ff8ffe178a37fc8010dfd50b60bd8177005d50ae401940ea85317d49df81c2a72f1fbc9cb9324a84f150c491542580fa0a8416d5423869a0d4c36682fe906320fc418542183ca0854a0fc847120617baa0ec861116920be980882ea80b027413894052837095c0ef4097812e03840a05419834a0efaa0bc0fb095550562d993d8a8271e5c2cf54118d161bfaa07c27307ae106aa06c0a125f54f6613084cd06b6033499293d9120e08fc94d8128a817038406d802ea813167c2ce84f50bad501e39c819b0a99501604e940384e204e29eec6bd27b9500600b837aa7ff013c07453fd81fe04fa9fdc2ef06a109e6050827892ab212441f81be90a3211c428484d909a25529fcc0a102814fde34586faa7eb040c09f4faf86523eba9f9c1eb0f0a0faa9f8c06d05794fbe32c82bca7db09bc2e485e2a7d707d42ce53e984aa04ea9f1d2cb0d6d4f6613093e28f834f6437746f3889e12f2376c6f30f821bb29f3c10106a14f96025829ca7c74c949f0d2fd04294f7e484887ca7bb03e425453db80964d6241ec84710794f669eb85f48b0b079c3bf84e70b094f5e4848934a7ab1b241a853d38da60d429e8c6c10685203e40788b0a79f1dfc2c253978f564df6495890290eb4c9494e812a90ab21d442a536380aa4d6631f829ca6832054480533f84da106a98fc06900d6096249bc249122520d609486ef106a24da98ec0e7261b007405252ff8d8e1bfa979c04b052d) (q (ReplayFast.packedGroup 6 0x1a5c17556eb8b12126ab74d42305f15b9e08c8188adcb195432b87e0adbb1704b6e56e38e6a0e92b70c2ef2c955b7e05d80b706a153662f994d909555b7627a96d8adb7009400b8137044a03a2987c2d3261d5b660fa859aadaf1f743ed871d272101ce0398258adab0ac41df56d384d603fc12c56d18ca20a9ab67d1cd07164162b66d1d7071641eab65d45706f917a62f4810304b1545614384290cc61e1a64ec5212a2926de2d393a4936b26d44db862a977f2efc0b88c9cad930da41ca56c78d9618aaa78c35901ee1334a789324ad8b03e426586bd09555b0e062859109355b0605d82fead7f1f543ed87b2a96b1794a5a56478ffa591aa02c269280a027406f80d9033a077ab5cc1e72d715af61308212ad77099c2649544ad73098410a56b78fda5442b5ac4a11be151b63f6826528da54e2b59c5a5183d57c60a495f0ad631c44b0556af8e221ca2b56c5330b9d5aae2bb872cad535444474893aad4b190cb5256a78c860144b52c2c305395a8e32195f8ad4322f442f55ad806a56b2b4fc15703115a76320926aa59f011c05d92cead370b0c99b5699915e2494357569785c20afa9b5c2c926d55a569518818ad2702ec17e5691904622fab19c5112c655a3e1d48378aba718ccae953698a424da2b46d49926950d8619c8360ad1700940c0568987520ae2b43c15703014dce3229372ad0b1284b3756838f361742b40c65100c60a9ab3fc73510ad235646a84a8acfb4b244558434a7af00fc06a882d116a10d2377d3d70ddd59ee388967982ae0df2b3bc64300964a7ab3ac7532ce724fc4875657acae0212b38c7112bf159be0338653089559b613287ed274a4e3c3ad566ba7824e92b34c6950afa1222b33c20d18b1599606386a50939598e388837cacc300740734839829220e40ba565f8a661ed2b2ec4c71835596e49f875aacb3190c9984c2f80ae14e40c34bb99772596461685b3185d59662d385ad1869514607d9450853f015414f565790522072b2ac7ef099a4c94b29d3d70de15946414880caa671e14a9994d6ac9f1f5c1288418ac9b055c99e53698e1e4da2283c1590a0d4c4e2169312abf719bcafd80848f5b1fa43d6564b8f2e07fc1fa55e78d2a18d4af35649a71e4e92b23c27307b6106ab22c4d90981590e2ed85af0be2544e9c7875697732ee4a898bbaa59b1fcc9665641886258fea4c866eab8b0574ae253e984964fa293ac3a924ea0deab1ec067054d58ee32c9614ac732454b1bc89f07d158d63c58596ac6715f46fc56318c660a3ab17c4710df558b617e8619057958ae352849aac5318bcaec9627a8960a3ab12c11f01ad588e05780d0829f10940a780ab815620120edc1db039a0962b10c5cd03ea175ab0fc5cd0bae58760fa859eac3702bc34a848cac33193c032844aa557193c95556178d2e0c5c9a3561587520afab09c78d0f69584632894eeac1f193c338560da5620a3ab05c3a906f558263a49514ac0f00f401b8f0aac0b0bd40fd83ee86c30a9c1b08867910a219ab01c04f0312580601280eea5634ac442d53718b124dc2affc02501d557f60a8870909e157ee1ac82a6abbf2084aef55f98ee21cb2afbc7710e5557d629a92d6abe718443108726abe315f4278453f8a7e22d2af7d2a3054d57b634b86b2abd7007407555e9802e009407455e7886e4adc35955e580c6571aaf1c33906b9578619c835eabbf018c04355dd86520a3aaedd2cb0d654aae03292aaabb3193c36e866eabaf193cae955d5810a4d6c33748f3909e23cca9c55d38dce19ba955c4a108950026250800925564a32ae8c9170cdd573e327866e971712845c555cda5561232ae5c70f26b957263108300ab8f00e421b931101095716290935cab8722f442955c1807222d445688230a86021c1e4934aab7f00ccad948ef912a210a468c8d111dd56f62fb84e2ab77054440255b9832a5444adbd26f037d56d60328086ab67047404255b18c421ca2ad7c013003e061aad6c065036e021aad5c37906ee186cad4c01f0581569e05d8300ab4b0cbc07555a3815a0342ad0c5430cdd567e30c82c0ab3b217c4598938ab371a940638300ab331b7c3375597a89619baacac69b0919564e1619318ab234d7400b843ea5a74b4c147558f8cc601e4160558d803a03a2ac5c0af10be20ac06a5589895a1ae2ac3c64f088d56162c492eaab0702bc06a557f8c8255faac0c70f0e4d55fe29e926aaafb058c38d837e8d632494358557b8c5e1b7c35955798e220de2abbc0ad01a9257631a895caaeb18ec3965269844e49a2ab9c0bb05f155c6327956f80ca1132ab6c64f269555ae2a7936089df1c240a884eeaad305640c355678c8214dc026c04d087d4ed639c819b2a864ed42a655658e1e4dc2ab1c04b2ac3190c14e54e58d7e5392aafc40d0f02215aaaec04508625076a0e828eaab70a24143834eaab32004a0754578e32515a1d1c73506d20f1c1d147ab8f021eaa398c02f27461cc2aabc7210e4a4d22157c35106a60bcc157862aaaab1f4c3ee86f8a99b16943bf87e904c250dc20494cca9b7099c07c94db0be9554e1398412aaa3018c01c8087262210caaa7c733032a1fb413281bf107620fc42088e9120a250c2a685f50eb611042628667090955360ff87970b35533e3f494ceaa9703f407f802e812b0254045802eaa9307943c083e8a91f) (ReplayFast.packedGroup 6 0x1f5420c929304ee03b47cd973908fe3cba370c6e11ff244647cf40d781ae17d28f7c7350eb5035e48287352cb5034e06b800301a5446634290e29f3f0c8465d83210faa1b8c87190d508324a4c13b80ed09023e7cb9c8f329ff31b8485e8ff922325c7a68ac0391a2944663ea8419252609dc0764ff99a7e1b8c684c47d21711b863ed87d50f6a184c308863f22321b84191832106163f6489d80bb1a125b0268ac0850eab4c4449c46e18fb61f543da91ef2e1e1b8437191190faa34541ec83d7265e10641e68d6717d2358412d8d270eaa3dee9c785f49a2b4464167863f1ef647bc3ea8419252609dc0768ff9023a34528f7d119059e18fc3ea8f6308324a4c13b8b3b023a03b47ec51198c7e4464191832126663f6288cd72d0c7e1f5420c8277052e4ccc0258fd92e723d8a14ac86b22320a5469851198c76190c870429590d647bcae882950d0a4382684c7db0faa106494983cd049609dc073940107e50a563ed87d50f6a18fc14a8d09063e0c1c7fb914d08324a4c13b87629a1318fc1678f79052a0b0c3ea8419252609dc68487631fee04745a48d1588122c12684c24f049644643ed834d229a0fd419c8d0907fa3452ae8c7db0faa1ed443591ef2e3a21acae891eead1f241c49886e8aba31f6c3ea87b52e5947be908863f217d34c63ea841490d71f544358414994f0d1c36a486b8cce1844ae8886b0dbe329c190830b1a625c7c84380bb05fa1b4c1a386b905b642dcb9e96ef21725ad485a511b820209ac09f4d31aba221ac65386450c860b0c167829522360c84191862d2e4a34c4ba091eea2370c2c19083230c22446c31697252d823cecb8390e6a23744ccb608fd09a630c2c19083230c5a5c94b94972723ed329e36f8d3e90d7574433386111a6221ac32190bf2e3e0c1c84580bb05fa0d1c16d8047014203aa435cd312ba2199c30a86110fb61f7c3ea87b510d642fcb8f8647060e014c84596c101765c4407580ef05b604bc046813303e654040ad83f290d70f0c31687d50c8a0b0c16782952d1e446cba0886b063e329c7d38fe31e260d6c1ab973ea23719143ea911b194e1b9c1ad835724463dbcb9f9116ad1f0b3c1618645078618443ea911b063e0c1c653835b06ae5a3cb608fa71fc65cfc789568fa1d2450cb9f8f3ea2371914b9550a986725cfa698d5d10cce446c69890a905b65a3c23f90d2ad1f1b9c69f55c5817603aa854c6130c22183c3ed970307520dec00f81f705820d1c1fa4d31a23642fc33387d51a621b9c86990a908fe0b6a854d0bf0c261844ae2908b2d1e42a41f08d28ac07089cb014d31ae1a34c2b88c7db00a65c44b99572188e2191a88dc643059e3df4322864305865cc4b87911b2e4248d2ba2c24b04aa04e2ba1d32f09c55d0630986110fb61f7cb9980bb05fa03bc075834903e604dc1f9950107565cd60ad837aae670fd471881fb01dd5cc6167864507865cae316886aaba35cccae8570d87f65c32ae8d7352e56434c85f86110c5a1f6c3ea8cb12e3e0c1c84597050176420c17e8651066e5cc43da8641218a5cf479896812e7e4a8c1ad95d0ae7f00e403196812d2a0212b98d72b2e6242fab9ec1352e77011c0755739823a2c72b9bc26b04515cd63738ce0ae575cacb99c6df19c15cbe25792f6ae571f6c3ea86430f6a5cbcb9597318faa5c7665387d525265c72b97c7db0faa190c3da972b2e5b1f5465f8409252630eab95c64324255c9e37386110c5a5c1cb938f3b066e5a4ab94c6e70c22440479b90e702465bd405d88b505fa222419b8362ae4f19443378917123a4a8c45992c708695c967e88fa32e0e3c22653c407080a4a4c653486ba3ea21acb838f64ae4758fc21a570f8fb61f5432187b52e1d5c1e3289706ae1f5c3c6b2572180c600e4b7a88ab116a4a8c411968106b20212b8fd71f06420c7c7ce571f9f260c8c85f57058c22183cb82571d86b6106413b8b3308162c0ab8dc5f70ba15c661038c3aae2f015414b571584d604e2b89c24b08315c461a39692ae1f1024b86d29318a95c2e42b970992761d5ab83c0392dea57ee03188ab116a22b495188230a8657ea8f7c62d2172481432282c3059e47bc8828f5f0ca224e4a4c9598ae0b0d1c15e801d05f95c0e3ed83f107e60d1c06182fcab8b0d1c17d47bd850e1ef24b1c25512c54da69b495c48e63556c39842afa6920aba9a0c5df2681517e132945e837709940dd54c982125322a1fc359287d513e1ad944e86e718941b956438fca590ab12c0332c4956663179598ab3b18d4ace54db8992536a1d9c0750765546ea8e951aaa2f1f9ca8b553b84c254eaa6ac7e929a952e62da94b88b0f0ff42c35701adee25ca4dbc261136d53c613394f0ad73169cb5c55dd807a5772af8c5132be14ef631893bcabb318bcaec56ff8c6a22e2a91c5a72a45505620594148b0b16ac2c245f18bb617c2b7ec7ed118d5bee31c96faaddb0c5cb7656d583525b5264ec7491939591601b9630ac0f1b1cb22556b808a581aaa4c4032a915596291956aa9ff09bca7f543784c250da99cc41f2671252620f894892670a0449953db85a64f6a987c04b261d4a5e29795648bcb179494b56fb808a10d2b7cc24b04aa04f2b7bc35513e95bd63188938ade71b7c65d56f199ae132466f56ef8c2e1854307804700de03bc075845b026604bc98256ed815a)))) (q (q (ReplayFast.packedGroup 6 0xb241e683d92e823e7c3a786e50dc61b7c88a8fed2bba216440392c92cde586c91c84b3248d1d3e26284d72eaa0d64577950d16891b9631686e5007a0a3c42c88070e9e048459d474f893e445cb37846d24751b967fb86e71fdd1a6624f8685051a184c316860f05c20b6c1e183cd07b20a8416097411f3e004c00f84530fd60dec372843b0d32061c45f8f0310c20a3a372c735090a131426b8757128624ec4848891074e547c11b85f517c91a66320843b030e0e54b6696192d9d045634286110c5a183c36a83371e7a045437186df0d320b241a388330dca577442c886d2dda138c8a346e589c63fb234cc62d0d3200f4aee885910be4a8c45986e508d211d4959910b283a4862372c62d222a507491c8463086a488234cc62d1fda3e9423484751fca3f84958941c822b3cf4308860f0daa0cdc34287d5051a18b435d8f6f05b220cc20d834704b65e5c01e828f10b2217442d886d110a150c1ae8121022a138c92b91e11dde3bb48a486e5015a24cc17586050d3219c43a789131212234c2fa84a91a893dbe19b86850c5a0b247b7803d051e2174442835d02423de423497989f634f243954f798c5a0a3c42f88b310b24a8c19b9257222e5df491d846324453dbe3168ff71f4e1b9c7f7846908ea3f9c7f1960d2ef93cf6308860f0daa0cdc342828d0c5a0b6c1a38f6f0dbe5c9c42c885d10da221479e8fb10d2e3fa27b7c6110c1e1b5419b862d2f1a3de4147885d110a0d74ba18f6eaf37547c68d52238c5a10d49114f3d866e0d1c1ae96ed023a3cf2bccc28f10b24a8cbcc979b08fe495abcdd77d08fe445abccc47f24755e5e7fb86e708fe3fba7f0c28f2bba01147f05727851e577401b8f109fd35bb449982eb2e4e3fa2bc6c037007a3c4abaacbd52a1a3442b94c73503260512b82c7db0faa1ee2959c0452565488e91186e7246158f6358885c9ef31b9cbaa8f78ac1b0114b06541d8ca658f2959d41d2df51dce2638cb8838b1f5499181c4872b3c9c1c58f58846b1f549914219a566123a10bc217046a08620e2c2952f160e520e0c1c5046e07021cac3952a2e32ea1cad7290c8218ecba48337051a0e5418e928906360d6ca8d8fe32e0a1b9c7d38fef2e7e11fc3b94395aa7a5ca4ba486d30faa32ccbc68415163a5e1c1e18394af2b15d465c54e982e64e6a657c25f0b6650dcbc989051206047441f884729d1161e11e8212872b03e412f87db0faa1aec3ee932f083232e4125824d04e61fbc5e1816b072a32fc3dc87230e4a168465e8cb5264a5364adc8905088232dc473855909ca14621cac4090b0e50dc657890507e6223c1b38394ae531f5420a83c32e921b4c3ed87d5265e106494987b504b609cca8b8b1d19765e3465c8bc3187632fc3f7816b08125ca4bc9551786320c7418d8fdaa6fb16cca1b937d2a2d5e4e2d9943725fa0862bc8c16b15d95e3e0b5904aaf1b2c742658cb2af171f54bc4d29301d95e1e581835b18755d2658f974919755e163f48586a6174de4985834ca9334d2ca4c8430af075e041ad977eaf035e041e583c715e55e065b383c515fd2cc6598835b1a015dfebbf83cb078e3012bbfcdcf078a30dabb8c35b164d47a65978b2523c7131c59651e1a3d2478c36f91e0aedf5dbcbb8577d80ce5b42664c0bd01d52c7e664835b06ae2c7abbdd0d306463e62bbcc2cf25e55dde6fe86ad1c014c4603c82bc81134c44044574b80ea5d2abbac6ad19c95dce0318d14aee3422c1848f9cae3b0414b8e48638ca25a04431866eaedf0c8c1858f8eaedb434c1859088aed706540c98dc4aed30994406c7352c8507b61918f8c828b1f9407c85e104c61d5c4a1893b1082234c124955f10ae06fc0e184a9028a02cc3bf816b02de01fc0f6880c99932cbc1aa8cc8aecf09942f78905107e06fc0b58ca52ecb5d7c63c5763994238dca5c8e44aebf099439a94cb8fda544c2fa525b8f02532a92cd2590dbe496a833d75f20cd5d861b496e2aebf1b9c3719078a0cf41a436f9066aebb05c483d86df20f95d6e3f28756aeb31cd40c9893680d701b403583c0aeaf1fb413285f4acc3004cb30575582462ceaba9c8d312855d460c99428ae9f4adc21c52a7a54e0a9aba6c869117a4b62433c2a710ce0d72ba5c3af057d5d2658e835919554346ba486e321a15d2687086e721a5434636f90d0ae8f2bbc1ac8bd4ae83341c1ac8b36ae730194ae3573188e204fab96c84111a612ac11c81beae5700d47965729823a517ab93c0a709315c9644288aeae3b02ec1a6571982d65c469e085f4a9a353445a3570f8e6a1d5ab86c1bf047a083ab83c6510cdd5c0e08c8180addf172c07656b584ae04e2b33d35b0109596e13b841aaba31b4c27150db82d6553a7cfcb4706b2344a7b7cfef023a3dba4aac4db027d21ae0b5825d12a91b862b78cb4852b1f5443582950dc21052797c1ad05560efa370c7d50dc218ec32190bd06423cbc20c929304e631542048d650e4a35340c28173200d3cbe37086430c7642f419087d51e5e3e7c1ec83d708324a4c13b80ed1f36436c94a8725030a401c1038bad223305c462850dba17a1f6c3ea87b92cce436a7fcc4af0d713e7e3708f2f0c76190c85e83210faa32fc392946508324a4c13980ed030a3e6cb8c90069e5f18ec32190bd0f361e8c86d8f2f07b24a52797c6430c7642f437190d10642) (q (ReplayFast.packedGroup 6 0x17d4482893f2a22347a74fc3cd294a0aac74f475d8ace1d743ee8cb11e5e1f54a078be71abe34943f7855d03265e5c6a791192526315a3aec6d3196250343a6875ca81b1314a4a8d45099650345a25495898a131c266940d16791d763f58cb10fba3cbc3ea940f0da61aeca8f875d17ca3514690979903261cd4a4a855d1a9552560b887572e5a250a9e1c3672785346e44d950d292e47ba3aed51f0fd632c43ee8f2f0faa503c36983370d76157468d8bdd17ae2f7c3ae890111965b141ae8aef1102596c95183c32fd1346e3ea855d264632c43f582650bea24044658905127e547c3ee8f2f0da65e341508d1b2a1a01f4b8483c9292a47bab84cd1b07865d7a68dcb372d8a346aa8fc7eb19621f7479785470faa503c19b92b12fe62f9469097990e6a547c4489708afe7151c19b92b10aba1fac3ee8cb11e5e151c3ea940f0da60cdc35d978d0222596c1ae83c31102201c95197f32feb2f74bf48bd6afe7226c13297c51a3a24140b8893f0eb255c4a2f578d8fba32c479787d5082a1faca0783c32f1a2f5c5ef87352a261d72bc6c7eb11362cdc68e93bf2f195fc64d089a30c554f065218a450c5528f651c8a3d0c553cbe1e68f2ea23309940b693c12719445e1b883f28f7f44645ef817317591d768a39117271a09942d78bad27922fa23acc75d0f7e1d62bf7c59703fa1262be8c779082925e64bc89770c555db6be8976cafdb07d428557eb821e0962bf4c7ed0e6a1d5c4a1893b1212234c44885f5047208dc255941d074d5f9ebd18904afcb027c0a057e18fda5f8208ac7d5274e0452bf1c5af1a855f862f687c5920a240c49f892b0eae1f149a857bfaf7e2ceabefc0bf05f95f760b58c572ebe3122bedce1d2ebe36eabecc59f04a61562bebc17118815f4618e97d0afab368c6d4975f1ae55f4e3d4884d04255f468a4830521a55f3e2ae9378af9b1e041f357cba5da1212be4c55d19b55ec6243859eaf57360cbaf8d68aedf14742cf53c387e634ba06bc26101ad35e69f893c2822b0454a348d78a5134a24bb74f9f8b864faa6bcc1152f561a0cbe181152f563e7c6bc8b83265e5ec2be3c16b2b6f56dc3ab57b19af22bd46bc97ab0faa5bb45bf83cb2ebe2d62bd7c3c3079a1d5c39a8af29af35ec41aa81152f5e1b24363932f1afe13246bc57afaf620d5408a97af2f731b245f757af822a5154bd797b106aa045436480ed2f72033462e57b9822a1b24bdc932f18c55ee60b597b91afd5ebebd883552f560454be394552f96098c1aa86830d920334bd397c92f5e360abe5c6c91f3e319abd3c16b2f4d5f263648f9f1b515f1e08a94552f625eac1aa81150d921f541e5975f2f165bb462d578b87961fb4bc557c58fda17d2bd8c1152f561a0cbd897c3898a1beabe0d45501d95efe2648d36af6f2244bdb57b197b60454a2a97b0af6f22741d0833907cd5ec6bd581150d065ec47cf8c572f6e5ed46294f9f8d063e7c1ec86430df611fc17057b78faa0f2cbaf96ed18915ec608a97b10d065edabdec7d52dd95eee41d81beaf73137ca4793a91f0d5ede69e97b589be1beabd8c1150d061f54bc997b11a865ebc6a0541f847a507c10857b3a78217babd8c3cb2ebe10541e68d18af2705ac13184092f2604740de53bf8b62098c1e587ed12b604749df57af8e463e7a4adc16b07961fb44ad9710af5b06b41e041bd82d61024a1b85b3120a240c41f8847037a08f4b5e57ab822a1b246588b2306aa3302bd4c59f0a3a175abd3c4092f255e96665835516655bc62f596f09fc3027c7f057a3927e5c3abd0c7d5274d5e7e270948eaf3b2f0c1ad8aecaf37066c2a55423ae3a508a64dc16b02e2326a88cc16b22315e666af83c91a415e5e1e1841498f31fb4baf8c792f171014bc55425a84a54327f4c2650faa1aec9498fe8af1b4a4c624578b84ca17d4481884702d65c44a2f823d2efb04741075533881e54caba0c7ef0d763fa458c974116cd5d560c99710a7334e642f94fe98fde5d7c5848b5b0bea3fa40b584051202240cb88945f1196211c121823d032a12ac10780331e655d060c99718ae4f5d24b76c3cd08295a3eb478d5c964b2c941ad8cb2ad9b2cb41ad8cb8a9a309941318b2c96632cc4a684c998fda3402638cc992ebe31c2b48cd1d2ebe352a871d6cd21c53cce03295712d2202121cac3951e655b3e3d387c50ead5a3e5cf83551b3d59ce0b581be9f3f1f543ee83d90ef52d567cf835706b62d52b06d74106ae0d6c5a55397a72e0d6c1ac8d10a72f2d4c1ab8b44a5635d34a0e526f8efe59ca92bc841128647ba5dfc1b102d62efa923d29b024948ee13585e8a4730d9c9af5223898e3fa61328fe892b708f44ad522183265b8a404c81b101148662ce859703f24d728f3c5a10f6d47863f6889a907b064c0b5883c9137099444d51478fde17d288bc7ef0bd9432eb6790ca907b097441e81bea22b0194885d6672b9d3fb608c81ae9fd31fbcb4785f4822b185c11a81149fcf17d44828901112a232c255979b1a8d3f8608184db275d3e9622786d49ef34e5c0df4f6f82be096279ec86d268d3bb63d191e6852b07fc0fb850a838b00dcb22806525a9045614a978b2a2e071414a978b022a34fa442c7ed0387070c93787568e9f245c372d2a328391a660d683be822b545c3ea8115082a1f54a0786d30d3201f424f86850c5a) (ReplayFast.packedGroup 6 0xd6c4bf898919e225b24b5c289050e0d34127898708360f0c4b5498795be0d6c4c9496b92d62ac44c78a75277e26f24b5c35b130e25f44b58cf1898e5d7a598c23516612cce2d0854496630454364805f16621f54144828728de0d32598d34912f325d41ad8a1491d35e1c623488f966234023d6cd0306b62cca2c0c2650fd216bc9d2890312562414447840702e21eb418e8396874b5dc4678405f874a11141d2857700be51a42c046e18fd259aa02fc3a500be15cc65c405f97860e9402f86e10faa1054656819304ca0f0c0b881bf1076224447483c30b0225e43138625074a04543b88567196e1ce4a5e8d5b0a95017e02f858112f21b141d287d50fba0f446a287110d0e1dea2c0d6a10b020e94aa08cbaad430e9402f87d5028a5d22b48c287050a0b5a9e1c68b05c1445e13384c90be90e96bd083a49117064cb6483692f6e222a7d9c3391a15358e30d86210da9357634597b492f327dc4bc484d842621349a843a5a65e0e92582c1930e6a56da4bcc6c50d86017c08a8979160a4e426adc4e506ce5b5a6a4d30901e2012c0a04c4f8fb61f7c3ee93911f660a241458c4e9a8b0ef41dd81a905790e9611a83a49a371fa40b5972c98af095c09f4c55832a3de2627d7470781312613297c5271e31222c1d6452d4255c21d2c7d5074a32f45a384150faa0f0c1e6929317ce34940c98d5f0b02358c3638d470992176c13386c300be5f7462b8bad1a661f5420c824b0b052eb61fd81168b07315c5f38d5f2fba34940c987db07e60fd496e82fd018e167c6ad85a72f650e963ea8583168a32e420a87d525260f34690873517ca0f0c2c08d5d0d8e35142f0805f1a2203dc208826318a605ac5f281930fb61f5420c824b2f76224440a8bad0749160e3ea8583082931263f68d1a8b071f54949858317b52c16b7b8a1a8b070f0c2c0858318aa30ec58286c7079a313c9df8c488b0709941e187ed0b0605acaa18d49222e0f349e18265274a2414481883f108e07040df823d0326084408e8b36a787160408a93c31a7d445e1e1805f2e920f7436286c302d6099408a87db28a6092c9e18587274a0fec4828903107e211c0e081bf047a084408e8b39222e25e29e1c7db0faa16843db8721145e28ac9c84d498786160465f8b491aca0f343638d271a924efe264975e8b071f5494987d50b061052691c5b52fa52f7e23285588b075e641e683c30b02160c6b18b4717ce353c6af8c571a4a1b1c133816b0b62064c6a384c92f65160ebcc83cd0786017c3ed8583168a34445f28c531a42098c07b841102d65c640c987c3037e20ec44888152dc607845d6c1e52785160e1e187ed0b062eb46288c4904ca525a2c1c7ed0786160c5ef8bd72fce4e322c1c3c30fda160469186c72f7e5a449df85829a473534691819322315e6602f8bc3197a32e4ba486c718765efc65a93bf16395e363f282612a8521c60f283fb10e159ae13281710b5e59aaba3c25307ed538e0df94e32dc5590e1329642a4af09940c987eb2ebe05ac3739257037d5cb62d98586ae4f013c0c057199a96314c6aa8d20a92f064ca4b5709850e0a2c1dd56c78d3e5a4ab06d38f0eb1550e20495428b0f09749d28905120620fc4238587037d550e2d987c58f8a4e92a86c26502d6084c11e97b2a95f557c3c08403294b252c3d45397836217ac2bc52d58caa1a3a958d54908060794a574581846a1602686c03725aa59125aac3cd2cb51606686856f1a1a017c3ea86d72e92503cba386bb16aa1facb639397294a176c132950d2a861ccc0ca92b12c1a103c1e4951f17c6243c37384cd120a231c8f78b35274a250c19e85a1049207842c092e916855b1e2b58d0caa87343c1ac8b40a94b017c5aa87d50dae5d24a079747022a4e5ca52951f2dda5832a8fc3c92ebd529626384cd294a2cf2a87c6cf2d8d54362ae8d0d80be1f5436b9749028a3432a52c6cf0d9625e2686d32f00be1f5436b9749281e5d1c02f8b551a1a4e5c3f58265256258340c983c9292f1cd45f052b180be1f5436b97269a1b34341ac8b3e80bf017c3648d3e874f250c49d88d3112212ac95883a6a92b0f0c419540d803600a4077530384f654ba7f3c4f92db134ee2ad8d3a9e5f06749814d5583261cd412e8be084f3138413c405fa65e017a5f1c93f2a212f860b895b697bb064c13283c52e312bbe027818290cf1f6c3ea87b48ebb0a2c216871b0c55160e5a3975f166d017e3ea8cb1028a017a222c7d5028b0f6420a405f8eba1b4c658940d1d3e1f54a07805f17ca35146908d531abe5e64a87814526462d120a2c7d5281e2f9435d82630fd61cd42078a37147605146b093c918a605acadc405f8eba1b4c658940d1d3e1f54a0783370d76176c3f7805f1aaa2f9c6a38d25032a099420787390bea241448088ed112a215c2a5854d09ca11142218583168e219cb2d83c32a85160e2ed87db0d7603e4a6d8815090e160c0f0859f1ab5017e3f7875d0da632c4a068e9f0faa503c19b86bb15de0444b2d835d0786220444392a310425fd4132950f28525c4401a808500be01940318fe695df1fbc3ae86d31962503474f87d5281e3cbc2ed87db0d762f745eb8aef17c2103c0cd873504ce03e42fa94db120a240424388ed10ae20542a5858303c213942cf8be29e5f1d743698cb1281a1f5420a8cb11d3e0f0cbaf87ef04ca))) (q (ReplayFast.packedGroup 6 0x79c124420f83da1604406884d2792017c1aa8115161a0f2c3f683550fb61f54108816b080a161c10785a112fa25fc5ae94330f6d213636286c300be0d5408a87db0faa0f2c3f693c9082a0f34581897312ea08440b584050c562c9c2c3872123cd20362c0805f03da0d544c3811728ca2032421c10301422552107c7ed0e6a083a406d68f0fda4f2458b825d2e921f54b76896c8b0307b42c0880d28d2210a1cbc77f0b5a079c426420f82d609743ab95b7128624f411e884b111a083c18d83969087017c1aa8b7e901b16044c381170faa4c8cb474581822e261c0f6880d12f61b0c36386c528d216023e2c7ed0f8916063f682650bb6017c1aa81150fb61f5435d8843082a0f0c52b83cd0b022c6c4cb899916ea2da431583f90e6a064ca998be1173a26245c845818fda09942ed83550822101c2c08a5b0f8a1fb42ed85a10b4a2be439a97a3121e1e045b68981130629745b74af992fa25fc5ae8b6114bb3f9c3154a5b96162c243c087351649295e13283552f4a101c2c08b0312e62c9c4ba8b210c561e044c494cf0b4a2caa421c7ed04ca176c1aa84110faa1aec949896f16362c0c4b88b0f0c560f2c2c080fb14ae2c44584873503265e8c482890f10864e943bf81e10b424ba4589497b8faa4c8c02f83550faa4a4c58b480d83da1f54991805f06aa261c3ea880d2f2e017c1aa8115042225ea52bc7d50fba0f341b8841b049a0ef24bdc7ed04ca1f54202816b2a86161c5c88997133216842d39391173a5c4c974480d8fda09945d383cb2a8507b60f68987022e04544068d9f14ba297c36186c70d8a18ac1e58d890bc225ec6b6819314ae4f24631816b00be10143ed87d5019a2eb46ba841904964d7c1fa837505fa02ec00a81811f0525ee08b880d0faa25ea52bd46516a525eeb768cc6901b07b49e4811718ba0f2c598811703da2be4a32805f022a084436387ed0fb610140b585870b42169c52d8b5b16524e4452b880d12f52d6e6b58b51277e361a598c117130e2be43f682652efe1eb46b74a5b885a10ac2cb8a5a96531b1c36187db1afa4ba427c97ee95f31f54b768cc0901b1324bc541ed8faa4c8c0f683c31a6107b64c381170faa07b44068af916522cc49498c6296631f545989293160d2cc636387d525262cc2442c1930e6a0994baf812311092cc662d93bf18bd2ca69498c64964b5e8c4874af9901a2be46bf8b252f1a2d5a592c6c72f1a363426497d495f3367cbc68da6901b20343ea92930faa5bb461e480d84ba20346d187e502d656e42ae8d96901b09743ea96ed0fda550c66541ed930e045c02f87d515f207b45928b2925262c1c6348c5b18c6099c4064b29a8aa3182592cd9f1b4e3644bb48d6e83db2c941088da303da35b2592cd8f2f1a365257cc1170faa2be4b76929318792be608b8201164a05b40c2872b15f20f3481e4af980be045414c8af8964b09746c78d950fda550a108c7ed04212bde34f82fa930f045c3ea932300be0d6c1ab8b4e842309942d8898702da4e3488c831f120608f4423821095ab0654399823787962f8208bc7d52646045c11b86c915aa4cbc6184ad5822e08dc02f835b265e2bea08bc2370d92045c56a932f1c852b563ea932300be0d6c08b8237265e2e8208bd53d0faa4c8c08b41ed8fca355208bcaf7046e2c9474f81ed265e0f2c36486d300be04543ed87d515ae328456a8e2b173e37249a4816b080a17840c981171bc61064125935f0e221ed20f6caf7046e1b24594856b022a017c64d81850e562be483e933103d92ca63648e12964b2bdc11b86c92a6d2be60c2872b20160c7483e4af78faa4c8c3ea92930d92017c57b8e9f2f0608dc99787eb00be0d6c5b18b1504ba1eb257bc237265e5b32558c30b210d2656942934c93231fbc5ee4987a23208f44c349898b823f9a11bc7d5264608da4c3c16d273525b65b2896b87921eb60b58b04874b0f2462442379a6225ac2f585db0d921b4c02f87d507861eb411b83a5171a2e946e78c3703264a4c652840502d6045c6578de71c921064125935f0e22219a1d2c2370d922e0411b87ad07861b2436983a5180a3094447c7350fda544c88b43a584ce0f0c36486d300be0e9426481231b7e0e9e39a819311090e961e186c92ebe099cbe28905127e31e49e48dd10b023704b5b855d1b8908de3d685eb0d921b4c02f87d506b608dc5c68aff16ce1fbc5ee9293163108de3f7805f06b61eb41d283c30da6223c57b84c707861f5411b8af917c624142fa825b083108de57987350da62bdc1e183370d76151cbd78943121217d411c8237074d223e1ad86d30faa223c4b684c716b6495c9498b0e92db09943f7835b0da65f14baf890516be24fc399875b0dbe3fa2447c55d04ca1fbc1ad86d3111e131c5c3949716b5223e132835b0da65f14baf890516ba24fc2c0875916d21b7c9e497408f5b3a7c1d2c6c9078625b45e7805f0da61b241e1896d19d2223c3d683a50aba2cbc3f6911719ee2f8c48247ad911e1fb42c081710f5a4f2462384050b62161a4b6c05f0d92223c3f686d306b62c94bce84c704ca5f14482893f12da0e942ae9511165125b644782652f8a240c42385810f5a4f24bc384050b6254324b5cb31046a1b24369805f022a1f5474f896b2692261c69883c312d9261e570835b132925b64b68a77132226fc9df8ab292db) (q (ReplayFast.packedGroup 6 0xcbc4b992cf05b532861218e14981f0b841d782da96d30e4c83547ad96d232846e4816b03261eb40df87c310762eb44488de3247248825b4c7eb06b2318c3d68d6c969724ecbad4b0984862c245a5932f1c252d2e99783591afd2c2611a8243265e2dfa52dc25d113705ac652424381ae373cbe187d5082a045c121832d0fb61f5420c824b07ea08d42f58dcf050a4a4c06b86fb0caa0f341e1889b281e362c13387ed0bea241449f80c914b6550cbad873518d9296ebed8c0f2a16365c5e04243879a0f0c44d82670faa503c9498dcf0d8e362c3f680d7019208d42fa89072536090c03e8fe89137373c06b97c30faa10543ea81172526373c6c585eb01ae08d43ed889b050a0cb437d84190caa096c12583f501921f54949940f079a0f0c3f686bb1c9217d44828901120620fc44e884716961044baf8a5b161210245b4489b879a1f54a078d8b01ae032411a8e490faa4a4c3ed826511362c24bd3895b16d216843dc4de78e6a5d6a5f8c2672f89090e1338125048603e407b8bf08cab0a4432a8de69b9f1f54a0787d51b9e1052121c7ed0bea54144838243248d373e1e183cd1c563dbc6e78e2b07860f347b78d8b1fcf099c3f685f5120a24fc7f3970f18093fa667b8b309fcf099c3f685f5120a24fc1ac970f17d53dbe6c58f6f024613341d3c267074e36da7b7d75f2f560d646db4e2b9b1608d47158af49c931f549498aeb04c21fb42fa8905127e5eba715c3cd07861f549498d559aaa2e0244dc7ed284a226a6c5c7d5281e362a63ccc79005d379e361972f0fb61f54148829327061ee4074939101723dba6c5cc1d0faa4a4c6f387d51c56362cbcb8e489b17045c06b86c71be6362c36182650bd6032411a87db0faa1bec39b8867082a1064b9785a1079a092c67b8d4512e617bc483929b024a01f416d8291052603a401493911edf2034387859f0b9d39266f38e2b0d8e37cc3ea96ed1c9137ce2648df29c93032464882652f4e5f6a715cde71b8b17ac11a87d5082a0f34a7b85eb1b8a38626f3c2351705035e3ea80d708293706af497269b2f0feca104b1b82c6142a06bc68b01ad1d6e3f494d88dab168439b4655805203a206bc7d525260f5c1e6847708d61a1423e82d10786195411a8dc10eb64cbc23b846b08fa195433381170faa0cbc20c8b1b01761a7cad3825b0496093c2bc86d5171212f496e937b0e220dd440697270a8a16846cb8c3101ae373e2668c1a9b2f373c62fcd9706b2317a6cbcd9718c5373e3f6960d27491d6e11a865505a211f4342846b08ee0f341eb8dc107864cbc23b846b08fa045c3ad8b1b8faa1f7419784190176092c1268b8925ba15623adc1170eb615e252dc7ed0bb62d3452d8b1a8eb7195433387d5065e106405d869f2b4e096c125824f0daa2e2425e92dd26f61c441ba880d2e4e15142d08c370fda1d6c9d24dc187864cbc3ea8419049a1f7408b832f0176092c5c492dd0ab215e46e08aff022e1f54197841901761a7cad3824b049e1b545c484bd25ba4dec38883752e4e15142d094f71b8a390cbb597669b8b0d646d08c67132235c26e0caff16322e945b3932f174236fe3f794f717b91d6e9c7875a969b09740b5970c96972c1c5a68b4b16ae367e1b495489b2f35b41078da29b1b36841ac8e42986f2e8c57d8b63041e2c5206bc7ed01ae099c2fa8905127e47bc602835917d5035e3f68aeb01ae2bca57fcc3717f60d6457f4d7da5a6021a3adc75b23de2d7e3998b5e98632fdc618835915f5356e19784190176092c5c44d5596b2495c5864d458032009c0744d3188a601ea681c41b049a0efa680c6e72df933de009958c99e32e845d485b31631332e3ed87dd2fb132be34186fa994b0da4958458198ee37342c08dc6911705ac3c0888a98f31f7c0ad8f6e98bf3284722820f1b91160612e858098af030c5b04c49a9c23872623c159030530960c983a08b0f05ac2c34be38cb6116a5d3d2050dbe480a58bc7db0faa1ed458b872c89f713ec2cf4b9d8e220dea5c8c103097913ee2ce84fb0bad2e263ed83f316c12e1e327959896df01944ac4b6d87965e325b0c69f06012d7613580e302712d6e12696b49623183c5884b3192e60b6a595c389238520363ed87d510190dceb6a83729653093462b4b27806a579a592c2930c8d2c86144828506612c5e3ed87d50b7e1ee2589c33307e60c02578c15715e12c4630886d4961f1cd46e14af195e2552a585c5ad1c192be639296be95ef18d468a4af18c4a0dea4b9c7db0fbe1f544b94a5d8d3a126252bc7112669266605c80b704b1261eb788b2293074f2407641178faa4e9c08b497d8d3e0bf24bdc4850ad2116a4bac0c304b125ce9b382c092db1ccca574955843603ba487c24b2911045e11a8116911b00940c1458182d60e5a0f6c7e90b0d045e0f6805f022e0d5457a4117822e07b42c0484d8fb61f543da94530e22092c9af458195e2017c1ad97b917f107b60f6805f0b0221323d5d2910f5521360f681171b05203639087b48b030d545c142118b625eca107c16b04ba1f9458241eda65e1604a32880d0d8e1b0c2c0805f03da0d5408b820f1712178407d805f06aa2cb49e48b15080a05ac20887db0faa105420c83cd04962d8c1088af716e20b941b4901929a644b2108cb6303260f2c12e83f526be0bf4063836725ba167c9108b991132) (ReplayFast.packedGroup 6 0x371681a8517231d24ce6de914890ab040409c465d8cba0aea34dc69b10aa24ca377c7ef0ddd370eb0485789b7f147c21f4ca78cba329a6decdbd06223eba6decf99062e42226d6d28706224a2a108c26102da08426cbc3170656421a3b9c7731965363666f84c719ad362613297b2816b02d4aca4d558a223dd2678c277082d32be6fe8dfb098e37aa652c19d2729328601c95e6992f18d431890e098f318cc31b8639246131de32e82bc98eb148c6234c738a2a4362637c6dd1ea5318e00b960098bf3d4c79483111e7130e68d58311224930de36592eb17210a6e259829a811324e401c808898630a2c63c4c2b80ca018c8884c2780ca018c8784c0786524f8a58dc71b16352fde0208f1c977318d498a4bb780ca018c8864ba5aef60c747f7831b2ef52d4e5d28b52976344841889092975342541889122974b4994894830d21412e6688f831722f92e4e189926722512d4e88f917d0622424258cc5a71bf12c5e0b6825d162b0f245824b0f9fb644f418790be95f7006401380ee94e3079c2d396bc922b1ccc58748cf8c724aca16ec287050a0b723e0c7ef0f811bbe37785ee919b0974a3d4897849a095c09d42ef85de0cba447d437257650ba27dc1f909f521ae32d8fa4909b14c49b947df8e6a0f1ca6547ad8fda3decb5b45818d3a12bc24a40d78faa503c06b43a78fbe1a7c1808c57017e09621cbd6e3047a0fa20f6c5af299d035e3ea9293074e07b408b80d706660e5c99787db0e6e2c8436386c50d861ae42c08b610f5a00a42e7880d0c5516063ea8419049610541e6932f109a16049af802d06f5160659086c50d861f6c1cb93830b0218aa3d6c11701ae1f6c1cb938306662c5c62b870f0b3d16063ea87db0f72203438894850b9d07b699781ec89ff064c5d644ab8ad606121cbc293066907b61d386c701ae08d43ed87d503da0e5c6198afb1776308c61a8bf7112e097c20485e1082213fc20a841904960fcc2c083c3095516062628121195e5abc7ee44ff986a2eec20487db0faa1aec3ee8c0b03ca1e0427f8c03079a106ca55824b049a252c1de9351257216842cd8bb889ff1e043f2873506d2245444f9548895710442f084090fca1f6c3ea86bb082a10641e6824b049a300c39a84ab185613fc96e83f3181607943c083692c7113fe35d87dd0ab211043ab9753282d12ae60187db0d7612ac1f9925b181512ae60187db0d760d9c96e94bd268222640f388d3185a5ec4254439783da32341d384ff072e04840f684ab01ae05ac2048f8322823f7227fc3a703da0e5c2558e150faa13fc631841110d513fe3ea97970faa5bb41d381ed072e12ac36388971c2a1f9408b82630f5a05acadc84090d8a1b0c10785811b8613fc5a988cf119a20fc4238b4d023a070227fca7114e613d427f81850e5618ac83582930d065c823d6c7d5041e5bb46de44ab8d8e391c6518e2f0bc25ef40b583cb04c61f6c3ea8dcd03262eb46f2841904960fcc1b394e2872f07b41d386c7046a1f6c5d08ba3162a1f941e5816b081209741cb95b917322e4cbde8b630f5a07fcb2586b9281107b61d381ed0956223c60e87d50d8e2c645db97970faa1fa488b8905127e5d6c39a96ed17612c663ea97972f19223e25587d5074e1b1c61c8c272f2e1f5444796ed180d12ae11a8af483db0e9c363826503da2c643f68ba5095613241e59543190912ae3f687d5074e1b1c35d8b6d079622145d480f929b6121cb7686bb04ca5f1448088cb095611043f68905127e0f2ca888c730fb61f543ee8419049609342ac92dd07e631ac1fe87c50b4216942ce8c7497531f54b768c6e974b07b41d386c7174a13246fa4ba596321f541e58415079a5f6a58cc1ed074e1b1c70e8df32f2632420f6c23503da2e1458687d52f2e1fb4132954283db1f5411a8b19175233c4204816b2f2e07b25a9c6bb095612a4220848719952c2603382a8874f1f5494983a695ff0ea417043a78faa5bb41d349e78fca4b7a445c3cb1a3520ee0b5819307920da40f28bad24421f24b1b88928f5b2e8c5b88b1511162d4a3d5c7ab285d0e9e99787d52f2e2bfc41d8235074e30c43ea84190496098c3d68c5e874f2bfc41d89e7074e3f9a4f3c83b15fe0e9c13397c5120a20fc3ed975f2f560d64bb2816b2f1a07040df8dd1023a1cdc2d0941e907708d43ea97811612279c6188b1508320974125883a93cf2c2411a978113cd2d9e2278558961308d4584483b96c6064c58a816b186e06fc41d889124420d9c1b4935f16e12bfe11a8aff161237146c64b0995fe2e945d08b671b7e2c621d3c123099a0e9c60d49e79aaa2bd206bc0d70faa503a06bc7d52526035a44bc0f901ee3622121c87b112d035e99780d7048630624f2c04701d1035e997824301ae3232435c3cb0d8e325c4f289e70d7610541e6972918ed035e08b823501ae1f54584804710d52c26167841490d703a432ac0bb065d035e3ea82352bd25c9c20a83cd1612035c08b823504861b1c36192f70caa32843ed80c90faa2dfc67b897305b60cb420c824b07ea329443587db0b4216746cb855d2a4638326cbce3b0b5a38fa652c16b0796177c0ca8bad1b5a083c6f2486b82d609743ed886b194a50242ae85d30e5641da652cdc31bbe329471f486b82d60f2c2ef8195175a21ac6c5c4091bc9195667b8d450faa1bec20a8655079a))))) (q (q (q (ReplayFast.packedGroup 6 0x155c22c85db1bf612e42ec84c509ea166c129941f0fc215542604c2d87a24cfa60ad4250c5612442ce45578ac212e66fb84598aae11642ee85df098a12e4a7f8e028973116461685570aea155c25c84590f9608ec12287c30bbe30546e6c16d292a56da616c5df19112b260ff94130a122b222abc5db0bbe155a5f0c1ff15931e5c1f94a9d9dea145476644b98bbe12e42ed855788b2381225cc4590bbe15cc704445988b212e42b085dd0bb6159c72044b9898a176c3e18245047617743e5800308b2158422781c30ad2143c00187cb0bba08ec12287c30bb630b45f0874d2c121c3c39641c38c8218ec242856900fa070c61644598ac212e42628459127a155c25d849108561d1439e87490bb2000c38581030bb615a45648a9d0c552b2600187cb047609143e185db098a190431d86f7090a53dc03e8db5282e30622abc7d90aae52ba49ec2570bb213143f0844f0ab2164c25d44b98fba116412b84b90ab21404001870f085a042c08385610d961b3c00185db098a179654e862b005e190431d84850136337a22cc0030f961f2411d82450f86176c2628459159215842b48567089e12f4b0384c1085612442498a9d183238542f2870f0c56190431d848500fa070e1e581c28bcb2a743ee842b2c1237342ac8db50b42164412681a707922c143ab816702da24f4646892b0bca385c3d2931b01ca08a2a61c24d0451505e1e481c29593131437994d90a1e000c3e585dd047609143e185db098a10ac2b085690ace113ca618ac91c8230b42608b1b2a1e190431d848500fa505c0e144598d9e116426054d980061f2c2ee823b048a1f0c2ed870f298715842b48567089e30b4720960917c3371c1e48be0a96707e401754af84aa12d42cf531784d64c5aa55c4bb097a529e3ea946ea92f12ec25e87dd2913095c2ac54858bbe176c702547d8f16167aa3dc4bb097a1f6ca5354338b2e16643ed94b2a82707fca0954258f1e1e4c315542182061302a0fc7dd09661562a0bc3c307924ad46e353f18bb637ea446c01511194f8eacc8e9ca6e3014c05e80e89d0f176c7438df6891700fcb3e848a9dff158422d4edd91b2230a767c157030d3a5e18180ec9d0f15846fd4df78bbe37dc2ef85db0ad63812245c5e10bba122a731c52926e1237605e802e8c7b201c22444d1816e02f440b40038006134431e8efe8007134477f88d7100e3b9476e800308be3b3a46dc08510462372268ce971cc617842ed8e871176236c9f184d09d0f3a5c73180031d9e17842ef8e869d2f000c7678e9708f63bfa74bce9711ae201c0018ecf1dca118c76e4ee58bc2177cac34e978c7a120c77f463d8bb617847724003800639ec02193f10bc2177c2ed88ab115a201c46c84cf0c7a3bfc23584831d2d4ace45f88232b59122e057848aa51b010c28a8433250f203c780c5dd0bbe05242764e8788c23a1a772c4cf0c7b1b9c756400380063b3c02b85e10bb63c04772843f0c7a3bfc36e84cf11ae201c2ef847908be398cab88edc9df3201cab84ee5800614e47674e979cc63a1e76e8e6780ca11226d6c8612c89000e75680031d0e18e42f085db2df636b445688d909a20d6c9594dad8bc2176c94340038bc217742ef85db050a0154a0b8e671b5a3bfc318941f1cc63ab437384cf11ae236440392c911be22b421a8003000a4a342458edd1dca10a403780bd005e05640ab8ef91d6e1c242794dada82e399c7568dad261e507c7314dad8bc2176c181832d1d2e3c0434b86e30c6a1acc6d684cea82f3ab4090803f282d507e01c93e3282f17842ed84d111b222b49f8d3211e014f8e0918eac83d321b405882ed03d220129e8c7f708294efe00f82b106ed4e6e34a848ea6f718e4147534180660212988c65100c622acae092a329dd22de02c88b6a5bf451ca3e854ca5a74f9430793f08d370a0434d52cfab36205a95dc27710854ac638f87232a1d4a46063962aa517005caff5271a4e20b02944d45706f11c4e38b87130fc104160828350a50f5bec92384cea50b220c413526784ba097c57a52658fca1e04a17925ba5221ea226ac4d5248f236c457470b8e1a1c2c3f0523984be102c0668214a463190c39752218efe16a43d2520387e605943cb87910a0903ee07d93d0a3cf1a2c37f51af8ffa596a8a4c7ef04ce13342fa45038a06167a32fc65f0fc144664019292a223556c01793a300da0d4a886c5a9241d442e2d484e724b943c60d081dea11346148d38517205537166e291ba9fd3145c8c34fe78b524e1a7d7d189235e14548174fa58d4212527cfc3fb29853e663ed87d10df13dd633c86810f0d3dbe13984169e73569c1974e49a4e645d2723c7db0fa21bf233fc67f0cee1e1a71fc0650dbe18bc8854e2fac425cdc2eb4e2b8412083481243b382b60eca475c5a311d50c3e944830e994f1a7c6534c978c72325a6fac3c9244137ce31b95dc93131e3c4c44de58f163e7a34cc7490d31377e33193109b9f1a74b9748d58bc223526ded2b7086136b646c89229b2f120c37d4b0f9b2e2c3a187d2871b5a4a2c1878fc6926736f44998fef061e434a69bc13506692b3e69b8d3d098e34fa55ecac3159e139c55e4d979b9e365a6e8c69d0929373e1958315064e3e3a6cbcd971f260c447d64d978652365a6e6c7db0fba1564129859a8ee71dcc65d4c7398e6402a6c6cd8d19c1) (ReplayFast.packedGroup 6 0x52de312802d0c2a006c5178aa713b60d6c3fb80cd253e0deca078fb51f220e2c0c08f8095775e9455d8a2f152a276c1ad80f909961af4a5b4abb8fce1b5c74f97a5286229fc54a89db14ce10340f287810bc203e426586bd04be5ec455d97aeaf6300b40118029003650ac98189b12eb22a92bd7c40309c6480255dd43115755eb6bd685ad0b662b2abd6c9e90b4a278a55dce9f157627a44eb89d30b4a52544f189ef298a092ca974abb8b5a16cc5658a8914e65314a4a824b2a5e2b624efc9df0b6a16cc55d49df93be16bc4f457ab82e6348a2dec5bd2f314fc62138429090a15dc9f8412b84ce04acbd3d29b120e4522bd2c6d3085210ac08684c2af43094c126822caf3b1b1c25d579983ea5312417d477105e5142409c10d10255e5e93b9292af170f4420a52f587a21cfc1de824d25e919de307861b0cee474a971c1e504c21fb44db89051202240c49f889d108e4b8c10983852a2152963bf85850fca23d4a52578784da08b2bbdc2692a015dc62da8c8ca3cb479486a838d240d5daea9d900b071242aabb4c7e10b261c4a3d5c4030f55491e92384d28e271c4c2854b2d965a33eabb3cd2f292a3482bb2c0c509395d4e66c8ce5297230fa596cb2d06b2331aba3c5af19c95d064cc97eaae7b2f141ac8aecae5f5a8420c555d8c725572b94c7d308352ef664d817317795c863e8871cae3307c41358259027a03640d24c97a982297464b55b18c2256c2861cce9099233ea721c24f0faa0d4264bc6b9069d31e607483348e4731e464b90c50c5e430a38fc71f0e4618aa6f1c4cd2f0937267218dc91c8a52546f1570f878a35c2b86d4c10d712e9e9398ba6adfb10643e883f4adef1cf43a483dcac271fdcb0956f185fa0be4b6ec6a307e55b5618180ea85d70c2c17556cd807e10d2175c3390d2e5b4400582eaad93134c24f86b8ad7b0b3cab156b589f6174ab50c24f06a55a56b6f80eaad1f010c21a568d820603f424c567d807e59ae31886512e45597636480d68cab195419a565b865a5a4a234c4690df52e4e080835291a309842d385f289531ccc0ca84cb0d7a03e425488d10a951bae3d2892d0dd5253e9a6894f1725251e4a383192e3d251e4a390a1064a3f1ab29c05f0df158e63a497acac6f45641c59034ac575a34b7a541fa83e431ab03c44f2c03136ca1055ffa3823f2418b912aabbb09cc87848a187fa0da4a6b88a12979380e0198e02ab831a842c7849aab2b4a449e98496ab1b03042588496ab0f164410e85ceaa93127cb0c55438b12142aa9dd53b07160e4c8e4553ba0960e1c81d48ef832623bc6fa553787ae554a10ac1e5080608523a0c6110c421cba2f3c589252d0fa62f3874087cf50bc0f2888f11461314425813d019254ea1d0c369120a240444a889d07d20f9c11e82e307420a841a755338a1e06146e2453d8a7a53be320843e847309ac116412d80ca194c042969529dd049e09382390259548e2078193109d239660c965d1821146e9d2851b11ca240aa89c4051f7105163fe8144aa1b200420a5505899250daa7fc78d0e6d538e3fe9322a9b31ff420c54b380c652c631895c6a95f1ff4949549f8c1e186c39747c7880e1f1aa4ac3fd072d30b63fe8c2c92eb0be405f8974a9270d6435f87ef22921334b29458b8fde4524266944e8a0b162c282547b8796338a4d8c9b1135a00ba7f6cfed04b150ce3ec8558a83f472c1c59052a4c718d43189262a82f1864308868ea7e3187430a868ea7c3187c30b868ea54f07c411451d3a7221be2720c11d01a138f601d820701a938d631b95db1be538ae34b86b69c4f38ac7c0820b1f71387e6438e010b6637ea704c281015a2012701c11d1c7d37dea4f89389b9b02ecb9e4c95a07614548e94c2180a603a25a5d2a705d5253631996452896583a1cbc3c706d21cd43c083971695224640086f8872f224444e839691bb16cc13094ce8ff716a44a645e5849a106a2ecc26b01c608ba2dcc2772925154613093e0800717842dc80030bba15442ef85611c4516e62dc84c5291e15422dcc55100061f2c2f0823b048a1f0c2ef85b90b7a15842b98575192a387c6108dcd1c4d07f60fe94b28abf011c46e4557818212622a8c00308b317842ed8dee838752c43d44003800611643b485d9038615443e887cb047609143e185df0bb638142ab8df708b21f5426285df0bb61764702855f0a9e130408581c30976124c248850100062a7c2a8860f0bc9157e2ed85d9098a1f0c122823b0f96000c22c87d30fa21f540e187690bbe38142ab85690971155e2af96dd0aad12e625c857883871fec3a6855108b2000c3e585dd047609143e185df0bb613142ec8e3b089e15740e18df78fee1c9a3fdc4591bee17742ef85db1c761fec71e4df78ac2116400185dd0bb61da4720455188b2200c2a8493d8796083a2a8c5db0aa2177426284590fa61f54001870f0bbe12e471d45518bb2116426287d10faa000c38785510b36095426085df0bb6113c70245d9900611622abcc8d183238541e597c68aa3177c2ed85511c0a17e422c455188b2000c38787d50fa6131425cc44f2912130225bd4650bad11662ab8459000612dc29993f0896f17742ab85db096e12e422c855d1c6912de25c84c5096e50cc2a7947a896f12e42ec8255096e24f43ec85510b35176625c84c50bb21f6c22784c08bb3)) (q (ReplayFast.packedGroup 6 0x2a7c3e38aa691372614bd2932f28aa27744f489c7099255644cd951f13de212e1ec950c84a31ff420a41c38376070c092421392662a7c5bb8aa28387070c1098251269d21161d882be84a3094474f83cf133d09464d383d713f5084e4e98e9f138d070e0e182131d3e4f244e34213a792274a0e1c9850c4a18540e182130e9a1ca444d82511d3e274c50f840728aa45fc1ad8a7684a327ec3f283cb04c61684214842d2c12271c4fb8a0b080e2b543e28a090b8e2842109c2131d3e274c53c821584da54ba109c9c7142e30b44fd41c3a8625e942d0898503863a7c4fe8625005a50c41be97a50b4226140e192f51d3e285c3128615005a50c41be97a50b4226140e192f50e52006c74f829d03624dbc214842d2c12226c1e585a107fa1e043f2935112a224fc109951113c1084e8608f67044e54ea0e1c9d314fa29941369119252651541fe841314e61ff4bde83c32fc229e20ddc125130a1684bd28429085a097c0dd82152862070c128889b114a29a453285e101f20ff40b5840d03ca1e041098845109620544a9818d032a4d445368a790e7a1562452c625005a0df412f97a5085210b4b048e9f25ea285c50389fd14160f2c2f080f9081a07940b58c54913729f474f8a1884a3070c10a9431130a5e94016862507320dfc0d8820104a22adc54985e1175909461288a7e90a3064c207885129cd094612f85a11135070e10a9431130a5e940e180f9156e2a044d99647114a525455a41c3842a50c44c285a104a222944d38e9f26de26a40f289c508061e0412f82010c4a00b430a801b06fa060414e92f513821ca43f2839503860474471d63721452296312802d06fa299c451c273079e0684b9483bc84a35e944519431085610b412881e103ce079454389a90b3e1f449d348a38bb6177c2f08aad136615945544251a862097cbd28251121a251445296471146066c50688e32c8e4cbc201839715b2541455a48a3928a103c12488991146262c506ca93151e268e1e38de69317367c57483c72ec122964d989c5265e54144dd4251881e0e64a18825f2f4a189401186150c461874214842d114a213c0c6819b04a20afc471898b135226d4a17855905c61f741a7498bac8e15a454294951589238e4e28569158d0946471825113164cbc4dd498b885210b4a15940f13162b02471c429085a2714563898b281d094612889b313521324bc24251885210b4aac940f2f7a1f4c2ac9785150908564c2825f2f4a189430a86230c3a10a42168215146229342f080f904a23a7c50f840f265e28f42649437120224344719523102a268c0c6819b281e28cc4c5c7d30ab1238e215842d03ce079451a9413144d09464fb8215930a5e9499782511422168450380cd04be1324215842d1432102ca1b8903108e0854b5c89fd28262832128d43904a118a64dc9413135109464c280cd040200a400d80e715460d6c7e386ad154d06ee10081250052006c99781bb01ce238c4c58a11130a0804014801b01ce238c128898b0b421014314498b8c4a00b430a80290c46006c74f837b253e5c4c17f830e91c72614997825127a20f0c3fb97a50c4a1854311861d1462290451e84cb13ee3a7c1ec940f143e4f04baf97f08c534f6450a4251aa1a1fdc312802d0052188c1288e9f06f65c4c4c542518fee1064364824f04a25ecc47187e1076218a20ddc7f704021854014801b27a2106412781bb11c64ecc165829d18f106ee0dd8124a8df10a42168193032a4f565399609158106eea1a9431265e26142d097a504be00b40118029003610a42168aa3152a2a7c53f89b10fde131c2f080f9264a10340f281bb121a2a64a919277ac12299a4c5c2ff28de4f524bfc97f2c12262a8f7c7ed0bd90496092898495771ff4bc5497987864f42092cabb279204923ebc7d715b21fbc57047d78fd61fb456b457da92a269a092d7a52f3215f474f826d2a5e4d3cbdb8427085a189430a87290a8a51541eb802d06f6106493b97590fae1f543f1932f12f20f0cb5d97d52fb20cd4064821b09c62a7c0b380230aba04940798fec824b299cbd284270852099cbde85f5120a241c49f929b024a01f4242866723de5d5460e57d9865a564c93f8352afab0cbcac9834ead7718540148623003610a4216929f05fe0d4412b85592d762d4c1ad8ad714ee2b8444289bead7728d45138a1f114228ca4bcc26d2a5e189430e855d0e9515f6a2a97992f4a10a4216857d252650c499787e30fa61ff45038a15143228344fe8a11142e178407c86bd2d761dfc20681eb04ce24044848913102a1ccc0c68559141515f6bcc842b085a285450c8a0d13ee25e435691a1236615f48dc57d38796553abe2c26d082d5d665728a93156e2b4c57489c514fa1af43f5840d03d6178407c878504c65d62bdbd799005a109c00d842d265e2a5c9e497b7140a54dc0c39387153e2a9c2d28a9a957700a400d80e915755ede31286150e5d2b76bdb8adcaf8729944d48a8f041e2a4abdec4c9099a2acabddc9d32c122782bdcc7d108315ede2d38ad2af6700a431187db0f1a0bfc1a857b1885610b4b1a56a18d7a1f0255dcabb140952de0668fb895772aec5519439900250e255dce9f157652dc55393d10fee1cdc93684190fb65a825d6c36913e600b400d89c50302064c0b583c5175a4082bd7c36911dd5c4e3fb971326bd) (q (ReplayFast.packedGroup 6 0x167cb108596883b10742c5819692e310a4215842d20ba418c2509054841f083c55249698fee503a4b2c2652e21083e2ae820f153121561399452841f15c4107469b87f6169c97146298fda26da30ec26b01c62152107c20f133d15fe23e86fc841f083c9e4820f0fee519430e869b02d625c4314816b0afe51b426284cd099227744f6457f824a05ac4e780f7082206541e585df12ca5ec44f196b712862424124857f0be125960b5879b138d1a6ea32861d032a0f2c2ef81bf1082250c99796b728ca18744b289f7131a275c7bc81e103ce1a6a4b2c7f70c534cb44f4461d84ba098c4b8420f841e2a9a2c5c2670b15083e2b8820e8b8f0f3caa94443885610b442b955f0efe2782107ca270822189430a86230c3a262c10789c1134e1f94bad893b088626ec2ad89b50bbe171c42b955f0c51171e35f86c1137e06ec4d94443934e5d6c4a1890912761f9420884290856176cbc6899b148a26e43bf85a510ae17b435d86c1098a281a107c9cb1316289c31286150e52143c2138429085a083c55287e50b8e09944f78a45088615140b38a0d2b7216949d29243245e241441f893f03821d643e2c8f71291110e136945304ca1f9419b8303083a10a421685a10a6a1f149d283fd120a24fcbd196b7088625fc4b4960912ca29dc0cb8a64888709b4014862301c64eb422149ef8fca00b4213801b085a060450a85452eb61684b2445c7841e171c2b589e88b8f289c55287e51316104452289ef0d7e171c11d856b146a2b2c937975a93df09b4a29856b15ad171e55287e51316189430a872913de171c54f49ef884e10b42a281670ad628d4a3795b6841f189430a8729003600b410081811316102468d816b041e27ec81e816b04ba0f741cc89ee93f715ac56c49ef8fca56e44fd420f8812346c0b5825d207a0f344f787e5041e56e4539855b14d927be9978ad8931710ac21683c3145e2704419934f15b227bc3f48265081216cc0b593a51206211c5388a31131528be1e183cb106626ec9a7899b081223743c086298efe18a2513c12514a9269e31286150c461874214842d0e661cd44da9609134d272e517861500364a7c4e586250e5200a4311812505fa44fc860830522fd272e0148623024a0bf4204840707fa272c5138e310fa24a4a4eec3e713b929162e0979894830f0c51ec801267d28d6214842d0e661cd49ea40fb854203ea519c5df0bba2afa4ebc0f901ee275a314c42b085a18a2518c4032739282e214842d14d25824554497f885210b44bf4969883a25a45428ac3032e282a50fd4131525285e1e1934e8afb1fb4214842d0eae5adc39a857c941710a42168a512c1229624fdc429085a282cb0489fa942b10a421687330e6a5eea508c1f32f0d2836214842d2b722c1455f960914dd282646e94cf04ca266a503c4bb136527f635d84ba84eb09d430a801b1006106c1eb829c93ef10444f9c12514bd278656594131511275e55697a514bd271e4ed85cb154d26a6a0985ce933f00b40118029003626c24c5ca8f28262b42460c4a12d9a2304b0d495383e60fba279c5df0bba13ca4a8d4130ba9251601b86372bb60a3a499c2c7057d23de77c88aa914b18d449c488b8d7e1af452a97a515291d5631a83170d664adc49c46ef8eaa021a34dc4dd159516163298b088afb29f4b048ac6842710a4215821289bb10ac216947c88870c0419943e7885210acbce43a184ce133437742358b6609843f4858511ee4e92109c4db172106ee214842b0d8e137425d4125824a06ec10997a5005a006c214842d04ee0e84a188235030251a4997841908261ff41e183e713ba27bc4cd89ed13d2131c44d82652c121eb44f043e784ee10643ea93e705c6189430a87fd0e521f8c99794692862110c1f3978f1375110e20483fb15250f9ea1883e715262a3c44589a887cf098431286150e5209dc08097a5084e10b40f283e7156e2ba44e28ae5098e110c0b58b332731110e31286150e5250c4214842d08862a4c54189a90fca05cc1e5825d2b725f0cb048a8488871894016943106fa110c34d857d13891a6e0f2825d02d640ec1b48a6b14fa1e043f297aa888707942068625005a50c41be97a5066e185400d8429085610b4b048e9f053a432c22183cb04ba05ac8308e7b0d362adc56384a718a91a6e0b5825d079607943c087e52f5656e455c4443884e507c21490cb0606189430a8623083a1874215842d138a26cc60989b50b6a05cc64a8c730886499483890610e1218e434d489b93ae27cca4a89d2846b189401683a128620df408080230c3a228ca9b82bf046a0d4a3e3d7ad15ba27ca1d0d40d2a11084ea328124838716ecbd841bb824a185400d81bb1d3e0a740e180e30669070e0dd8e9f04d6040401180290c461874a9f953d27ce0bfcbcb9615082506ee312802d0052188c30e837b03765e5c17f953d27cd06ee080932316ba4d3c3ea936b06a5049609281bb0386226c4ed8399130a1684bd2842b085a44641099431269e4f2494983c30fa21f543fe961d07422864a9b975887435e941d094950f8e54dc4fe43a195c22b645478de1264a0ff41d047c7a92a26a45468a811512132cbaf421384da18941cc802d06f6084c4fb93c92a5e293452294952f2e289a109c61500364a7c88c97a50052188c3e394f905fe138c07582128f8f44644c285a11546) (ReplayFast.packedGroup 6 0xb4011802900362a7c20e89b1131a15a454c826f0106261413385f104262412041c1bb2792020a109caa50e66083c0e18a9f083a26343f68a970c4a185421688e7127e1cb49048757071e1462041c023003600b401489b1013e0444552856915321ccc137820f03862a7c20e898d0fda10b4215812514fe504c213842913b6173c314923f244e3dcc4828065010624fc3188752838715840dd821327da09bc0e18a950aea276c1078a97005a008c014801b1362060c0b68970838706ec109841d27da276c0f3826f1532070c5198aa5005a008c014801b085210acbd28b91097a29544c280f30822097c2ba89b1032a23ca109c21304df083c1f38a96842706ec3fa812514fe1e3410989db0b921ee2109c5f7041e2a5c20e85ab040200b40118029003610b42ba89b1030605b483641bb954e06ec13785a9083906ee13a84e70c4a1854107872703762a9420684a30bf2084c22184a50fca1784214842d0f52252c3eb885689473bf42fb8ef0888710a492185f72479103655287e50946084c2f08125085610b454489f7146a504c565877f0f52252c22186c113e509d62518a9f0c4a18541078727081a00b4419854b04ea075c1bd976a8a97189430a820f0e4e06ec137802d084e006c216854b0bee48949288515030e41aa2a5c26f0c4a18541078727005a109c00d842d030e4e1a206c54b085210b4b04826f0c4a18541078727005a109c00d9479081a061c2fb93868a97128c54f44e78efe1072251caa5037609bc25185af23de241449f81250c4a00b4215842d09ce0dec4d18a65282629bca66979713a5139e2f58429085a58242e389b8894709bc0dd8125154a10ac2168a9328262b4c2d191ef120a24fc2be83cb138a54dc50c42138c462a7c1098aa6883b0494215842d14fe504c54d4213954a06ec13785af23de139cbd284a3024a13641098a7f12ce2954551841d1309139e311826f03760494552842b085a2adc5408aad0fca504c2ed85af23de2aac4828901120624243bf88ed127e23d449592210f8e282c39984e70a9608f49e747c78fca103c39a875312265d6c36c83c32a1a2aca311c9a7094710a4215842d081a525c54a440d84de06ec3128615041e1c9c216925107cf226c93c426f841e2a5a0ddc20f152e06ec47581bb1012189430a820f0e4e10341f3842d04de49721f3c125041e10ac21687c713be287a137c4c5101206ec31186250c2a083c393826f094210340928aa5005a109c00d842b085a14449c3818307ce2a04a0984a287cf10a4213842d270e075421597a507ce12ec9f880d7237510363128615041e1c9c0168427003610b44458511081a4e1a445c02d003610b492e8517081a41c2137c429085a23e20ddc8090c4613143128615041e1c9c214842b085a06ec445826f0bc61f5425d8a95094223e692085112485222e54f81bb154e5e6431184c50c4a18541078727154a10a4215842d0b5e490c92e84a109460f9c5c89497157a13344c244a38946139c55541bb913606ea251cab7155a282c55485d50ad226ca0ddc623000613143128615041e1c9c5528429085610b455385cd15361f943bf81bb09ce2a64b0494970aca299c54a899f081e1cd41e484a32e1506ee00184c5154a10a4215842d24823bdc2508a950376525c2ba8aa31532267c44588f12a712026092842b085a202426286250c2a083c3938427085210ac216921b24522a6c2738a95292e2a62475c125041e10ac216895114fd188e3128615041e1c9c213842b243a0494215842d1012189430a820f0e4e10b4215924b0c462a6c27389b48c47189430a820f0e4e10ac216924b0a22173431145d58e6a175244dc125085610b4404d41314fd188e215924c8bf310ac92485f7249916f63c6938289bb4f242e7440d8aea060a0f6d34f2a6203a2092caa5136e1f943c086250c2a083c26e8727081a10a4216812503da16f454b8a9b0bba25fcb048a990e66442c3fd88f9114e17dc2fc893f1116244c3a98aa30d76199c37b43e184c62c520f6c1ed13b504964db878103da13741ef8aa5041e1894016812513d2277c1be83fd1136228c5044125953e2024bcc86250c2a083c26e872707be2a9401680290c4610a42168a9715362634475812515320c04b04914b06fe47541f091fe901326dc26e8aa5041e10a4215842d152e2a7c2e6961d0fb226ecb04899b101126ee215842d041e13742e6961d005a25fc4dc81a1079e53724dcc20f0af125fe55289b7292a299a404c02d004600a400d8429085a58242ac8a67034626c42eac3c92c8507b610086250c2a083c26e8727154a00b4213801b085a25fc40485d5136e1e042018a9b152e07b47f394a50306159454c49b789ba2a9a4bfcaa70b6a2a5a404d32f101125b62ef896c9013080426e820f085210b42eb897f298a1f643e882530ab2083c9d3857883db083c54f8aa7152e09840f647b79012021a26ec7b709ba092c99349b58ac22a624d3c4d715291ede99787b691171fac214842d1116244c3ebc7330e6a49dc54c47b78fae28143f9820f0c4a1854214842d28aa55642e784190e5a09343db94330af126362d18a968faf1f5c2068aa5041e10a42169465152e2a7c551888b1536261447585db0b461e14992898d1531266e39a8a66931b5824480967f14cd262eb2e889108fa242a4bfc42b085a)))) (q (q (ReplayFast.packedGroup 6 0x27a62949360812b05dc04a4675ae9a1612295c70f0a564d72339c6750bfe19ca32fc65b0cbd13f627e871102c9006e00d97188e3f006c38f4677803619da4f3c01b298d157e00d855e93c7006c60a49e1803650924efc01b23a507f600d81fc93bb006c95349db803644420f8c01b03e119fe00d867e93b3006ca0c49d780364ac24eac01b1ee9274e00d8ca493a3006c61849cf803651aa4e6c01b2a1d272e00d8c4e9393006ca0249c780365b5a4e2c01b2aad1cc600d87309387006caa542af80360aba4e0c01b285926fe00d92e4937b006c9a449bb80364c7a4dcc01b281526de00d93908f7b006c3de49b580364c12119c01b04651e1e00d8786834b006c0d2419d803606724b1c01b12c5069e00d81a6811b006c046402f803600ba315c01b0c5526ce1fe94d69363006cb6f8f2f1091041635c95951ba20412460c6351181269e05d8b8886e7189c1b949a3808a4dea282c7170a09268640092d0933f0f3caee4503858a4b4a0fcc1f90a05266e0018e74932f000c750499380063b224c7c0031cb126360018eea930b000c774498180063a324bfc0031d6125de0018ebc92e3000c741496f80063bba4b3c0031dbd256e0018ee692a7000c769495180360cdc2f293a291f30f2c63848eb8fca5b3a41dc3fb1075226e1e5925691170f1cbd141bd84c206f241ec3c510792146132895a907330dca1043738e860dca404c28b15e11b062048d1a8c4b1af4911461788164df2200c3072bc50ffe387936887f309744f343c9821634c219dd3d326150c4e61c9098861b0ce489e40e78206205a015c02b2792039a109c1dd014906ee3fa932c81cf4cbc360828b051200ac9c980e7144606ec1e48369143a23e44fa41bb85160a24015939307f1039e0dd821300560a14013801906760c34189946501ce3e4219dcafb0c4906ee10981bb060e0c1420041bb8bca084c19d828b051200ac9c98a23139228e40f282610bb606eca32897683770a2c144802b2726288c2f28411050a0a1c08883592e0228fc47c95370376287430b89a0842700ac1ff9465042628aa30bd7af14850ffe1ff830305160a2401593930bca009c00c880901ce260447583551f510ffe14482850c2e0ffc843830310722bec3d448398512185c1ff911e9013519401546178c2e0c0c145828900564e4c1fc85e528d227ac1ab8289223d185e18180270032039c4ec83ff0c4917e62d694e688031794142828705124244843833921010f262f2828b050e0a24896914f067243f21cbc0031d8509be34582da80570e5c36089f504de0e5c015946914250e5e01594690d8209dc145828911f2550420c87d107e20e5c1e4802b28d21b04571826f14910f261e4826f15410f265219495144509be2f28285051209ba1cbc5e5050a0a2453a8a1d04df0d5c5a9402b8bca0a2c1448a0111f20f24015826f14ea0e5c4a98a630d822874356840105ca44f21cbc3c90056280447c828505120cbc4e88285004e0a2400c80e7143a102c587426f91f2515444589d110722872015c02b0c4e0a2c142861721620944394402b94020f5c1ec86170c4e1ca4145802b050a0a2400c826f2ed606044a9832f101109be50083c907ae0f6430b86270e5209bc2f2839706b245fa1cbc28b00560a2400c889b13260e5c4c085f912a60602137c95104de263a41cc40b107109be2f280f705160a244a889bd15be098ca4a8a8b04de254c1f78acd13d607842ee85ad081221424a8c28b00560a1400c945503025dac2fc43c9940223e44cb8a7b12a20f5c1e48ae328aa222c4f88a49080a20e24a8c1450c4e0a2c14286170e5242c247cc28b050e0f341dd43c99386051457383c9265e2b6c266975e91eb0794bd548f384da518a475c9d5019a26022fac7e90be9226e145828907fa10244c0895312dd222e4009293042520e6181802700325154073862487f30fe4511840513a90fe61fc83fb1391202640483fd080e288a404ca4907f22a422f2c5e5050e0a24aad94a706991f5e92990cf062245123e3cab1217d189614282890c4a1ea47c98309210d1ea6182831b1f591896142828929f5188e2b896aa8bcb17943608a1a8bcb179452786250c46294c145828505120da4852912d060a453a2f2c5e5079a27e22f2c28b050e0eee1dd83b90fa61792312c62314a60fec1fe862514c11b061428289065d18969e489cc8c470a2c144861587de092cbdc83f08bf30a2c14285c9aa764302137c1ff04dd0f6e1ed872a812b006c138817b285a552c06c813a8117006c13885c901160254a0594868b93006c0a093af01fe502a04ec01b013a32922e3c6d314b915f61f983ef0a971a8cb4944e78ebe1da43f044a3844e02f49ff436180ca194c1b0444386160d82216c6052d3110ae32886330ce110a631c8631213d109e2668b3a883b010c41c440d849e095411643f7807225721f3ce27274109d67eb920104124112137c28b05121e5c1fb42139a8a2c82107c59f0b321e2c2eb41c38fde25920ddc3d90d120b62092c7f92765020e9fd82552761006e00d8145140900b619682e080531fa49d2401b8052276c04181bb29f2006c0d881c3041e18940168429085a370c1bd4083824a29fa014c20f003606c40148265154a1fb40e18429085a2a5c0b685792c122c54533402983862a7a011c0390ddd006e0e18aa5041e) (q (ReplayFast.packedGroup 6 0x5c7c023830318aa0c1c1908c95ab8a422a62ac0932e3e0c0c85f830b2b8a421a60ad0b7094242d256fc6312e45280650c90b68f53018c32880390c621ea23b2c6312c7e5b32049c09308fa024c3b2809b05960b5418e83190606325450c91fd240a3d948848037024632923b2c09b0126545c18e830506320c0c89e96c72d26186430886a30eca1a3ca348d4481270c74182831901360c0c0498a01079a545c23f82db227a5a4c05d86190c420be41608013003e0decbcb80ee94030c7418283190606545c89e96c72d26224430886212e9209dca3284190ffa1ca490947a990c619bc1aa966681270c7418c809b15be0f3404982db2b1e3d949029211140247ea049c7a90606026c56f83d9022e00ac02380a10592024c60a8a1901761d8c23682f9005e5e5c13681f10976056c55a4c15808e0c1418c83032eda44ec8738cc90ca244dc62a95d28f53026c56f83cd06360c6418187a91fae3f6450c8fd5182a0b6c784958f14023f4a60ac2c91f46194460a95d295bf0c7418c83032a2e346c6a281111652243c13b899904b203fc64a962d1eca48149089109006e18cc32880632cce2b7a6a2c3032f822c7a68dc31d06320c0c2368d1b026651a409784190faa130464a8a1923fa48148fd84a124e633a2698c4a119d1346e0238303163e514ca2a82732639339e2b3845a827b09dc09e4ca580c6021440c8823100e22d4b4291fb08c25bec8fa4c95863a0c1418c913c99170ea4ac74c7980c61944aea4c55922e247440388b32d0a44d423196fb2265305648b891d100e22ccb428fd308c65bec7e841d9808e57120e5c1cb03b2096204dd53101351f1e23591fa81371f1c60a8303186e315404d82e10d0a1a349e8971f2d26188439490c08137315461b87c70606026c9a787632e3d315660a8303063a0c6c9a780ed1fb51f1e62a8c150f8d31c623b90b298ab3054182831d22793056a988c14989f28341604c39933203aa60ac31f060e0c6460a8f8f06064d3c0764c15aa620c0c4a380bb06420c6460a934f279a0e3c8044c37aa1a2c7a60acc1506320c848574c3183e20962616c157005d3056856831d23b92eb63d1917e97532ea47ce862f1f352ea631986371fed2e961c8909896672e945994b8983fa166a599d0991f820c948ba4b198fa61f7437e4b0f82b606ba584c61906012a4e5d491988c1305941fa837889e32a4c304869109e215ec24e42198d2a0862189d76d06252a7e54f837a960b27842ce4afb872640d2578d08f071e3ff2574c38d0706453a0fdc1fb15cf07dc0174ae5836e0222571caa52a0504ee4e1813a95c3093ca0d46898ff21a249d94adf8cce49cc3374add80ea01c412c46cb84aa4c1c2fe86cb09811c6e0b1871b2c152b6e196965895b314a42834a6b807229aa56ad0bf0716471c1d48ad495af0fb412c4ad5859207749098ad38ee20f72568c6512bf52b36012818695972a9c10d82588a8315049344ac7a0ee41c42889052958b030c12c48dd8f02100c46e4ac384da4eb2560c6e31a7d2afe24c84970d42166a55ec137137d01ceb278072948b593c522465fac9e197a273d64f09cd2ae6b2792889363593c4d84ab7ac9e5c0a55ad64f2e812aceb2797688e27593c3894ab1ac9e5dea00dd64f00352ab6b278fec8e03593c38041dbac9e076a4bad64f12e92aaeb2796ca9333593c4cc470bac9e1c2a554d64f24e12a9eb2796e6954b593cb694aa3ac9e5b92550d64f25992a7eb2794569537593ca8049bfac9e26fa0aed64f02b926eeb2789ba9533593ca464a97ac9e51621a5d64f06952586b2789608f13593c3c447bdac9e1ef23b2d64f0ec90466b2781188fc3593c3f04259ac9e096254ad64f04365c0a46dc4a100ca236c26949458dc62512549c00f000a0342548cfa3058a3c22547c53926e512363048607091a002c2254a8d8dba4af2545d2cb25812a262668ce6950f15041138184950b216c2a195ce9507184c3474a81865a5a4c308933094ff0cb49994a7d8c361cb253dc6df088529d61cc8a7494f30ca44674a77859658ea53ac1b10e9a0f72539c5330e5d29c600994ba94df1db4a7a49338c7e0b1c98c46598cb224ca4a2c31d128929b6024818094d7047c6fb4a6999f2553c5e94a67a6225bd2532c9072536289a531cb77228d29865c285a516f916a667285a519b9168e2d18e0d1c2e16a46fd45a394c216bc2d18e1094c338042d28df894bf06544b24a59ad66305a52ac26507961eb2529ca51192616946454a518b4e16cc7084a4f949e16c458c4a4f9916168c6434a4d802657aa524c7f30df91ce639c979a948b011ca4549f78c7e27da521c645289928fe31d876f2d5d1e5e0ff87972c960fcc50c8a39a5ba504a51ac0cd29e528ce36384d9282128be41295768bf3079c2fc4a2784ce04a2511c16b1f01287e4849148943b064c0ca86749437211c91c407380ee01ca50cc0c70d4a0bf250ac49b0d421ee2509c26926ee08a2506d64f26cd042e085802e91eb1e0447a4a0b84d2094c1148a0981b2037c0ce4a0781ca03740d342958e1e0a549af4875899a099c43a4a058996478a500c633006e27ee03281232cce575a4fcc31d119d27de168931893eb1b7c36e917493e7570c22549f1829213c24f7c78b0f69255605c895493db4bdca0949eb8efe169442b890100511dee3ee87d50ef5) (ReplayFast.packedGroup 6 0x1b9685990bd08ca0d5485a45ff86361c8c181847b01da0c6407381d9001211bc1a295c5006217fc1908f31218a438423290c91e6601942a395c70a2e145486e90e521ae08941ff45ffa17e42f436f8b8088df00249e997428637076480483211ffd0c6623d800906060c6402980eb2dbe045408b856f087d0c66181847b01da039c0ec800906360c848698f3102460c6459182cb269d0c6679890c500720c6218dc30308f611bc0764319a18a434c798812321c24344391848513f60c7433180790636127c4bd854f0aba159c2b0831921ad11be0ec80e71e560c0c004847b217e0c2c843834512c23ffc01a90b90dc60cdc8599321116a222485c86e51e55039e23d80090606039c2ff81351b2d039e0738321060e11ec02381d9060611bc09a8c9488df11ec023800900560c0c237971d0eea04040479423005e07dc424477588f60024237971d0ee92126015942306a61f6c08a83f306ea26f2237c0e7064211ec02381d9001200ac181806d117a0404099846d29fa11bc05d802f21a643240ae8849219a128446b848321a1235ea3284071c6522f623d804706065714237c0e706420c1c0ec908a81cf0764237847b026a039a246c04315bd11be6cb847b03b242fc18590870176011c004802b0606123445e81010266023ca118353005e07dc3ed846e917b0764073847a8eeb011cb6a448d83b2123424190bc891b11ec023802b03b242fc1859087017601b40178009068a42e437183030c5e1dd4088813302ba11b485d94fd216a10943278849216e305434a8aaf09a6235c40392c9091a1832424c0bb0d4a4d4c4f6849c8eeb11ec01581d9217e0c2c84380bb00da00241a38345060621243ba82c9269d1dd60238303136117fe36496df2e7511ee0ec971e86c7021468a88190bfe57ba18ed2472de90c6e1508b2f172a0b8415583c3276a2d9218ccb8f173e2cbc57e8b8d0a2a0aac13287ed162a2d92182d5490d710b3645a888906c50766004802b06060c64182831d06363f6c89e877503b2040446d8353022a0b344de446f93a20fca166c10106a61f6c05d96e9059a47d4239847b121e0fcc3889212859b4424a608111066e18e416697731ec90b3609a846f240a47eca0e8869117a5a1416647c780ca3452166c6b923f907663ba831d06320c1489e831b1fb6002418182cd08fa481450091090c7207647b2806302463452166c47d005602ec1a28347059a3d9490287c7140331548fa47c7824618e468a80650f8d0b3602382cd00da21244d8c9b101491dd618e831900120cdc181921111b644243ba810106a6045c3a68a012546245c2154a01ad0250747b2846d23f51dd618e831911b644240049211060a44f418d8fdb066e0c0c62a91f50eea3d944dfc7a906b65cfa46dca01063a0c64182913d00120c6c7ed8303068a236c4df4ad5809e2af246dc1370176236c06f8ad5157b2af44aa8adc95ab41249098391071647748e383a90e220de41bd815b1535236e0778c63009e236a4dfd2fb068a01b409989bf20922b541c891dc936309a44d84a01863a0c64181831b1fb60c1489e8009068a03b4945896111b7412446d921292c302ec4b0822100ea26fa46dc39107164774b5891c68eeb1dd4181831d06320c1489e831b1b9a3f6a3bac319063a48449028305227a002418d8fdb0606571402991f50dce0c7418c8337008a5bec56f88b50c9e22248fd846d1eca1b96091836286ab193c56f409b86ea18aa049c7f72e5d00261aa946906aa2804004809301360c0c13b84190eea5c7c46d83070642422cb498621282e0b2c37248db81265c7c04d800906aa09dc20c8775022228041818f2b217e0c2c8438a192d2602ec17c90b70c42505c16583cd2102018c46d847315ee42ca46dcf2b0222243c85c857d0dc64a0457b8fff216600d423088db21691b9623e8f312106018c86986e508ee43121aac00901260d543458d452e3d0d5618180091402024c04d8b1f05961a34b8f8355060e0c84798908b21065a4c031862118aa43143728c7188fa434a372c1230dc9315602995c48dcb00e40428823116a4394219850f2ae90d560048b1f01360b2c50080931e56420485f806318aa42e42398467216642d44528af711560d543724c5582462bdc6384a0189060022073c303217e0c2c0ec90868013024cb8f809b060631540048ca5060e0c8484596c72d2602ec17c86191122039c09b8a0119c20d5c6604ca580123154049971f01360c0c85e90bf0dbe0c2c84396c72d2602ec17c86191122039c09b8ce114030b6c1e6876385822aa40f9950281cf0c0cb4986210c3202ec17c8b1f05b60f341608013003e1d8cb05979680133154049971f01360c0c37d8a01121e002418383212116434c50c96c72d2602ec17c80e70c3215f465282db265e3632652c3a915520b04135952680133154500890f0126434437d971f01360c0c85f80090616421c05d82f90afa322c5c5c2db19c1280604990d10df6026c1818b1f05b60f641e681172b1e0024183832121163cc486990c91432048c86684bb171500260498303217a3cac85f90b9216a048c1858e3f210e00245004c5588fe024cb8f83030df6434462a80a1026611b420c87d52842329418383212116434c8648a191a624332652c46d0126434437d8303217e42e41859087143230546744c558126))) (q (ReplayFast.packedGroup 6 0x245d84c03a92a300a6a2cc1f181252546004d318c6218bc8c64d1b93865c52684c0092bfd0c5e004911d22d60c5c7db4d0180863ff2046c133011933a63a183bc994b1d0c1e04b9f973e0f2cb874b9f973e2fea64dcaa325e1325604793fc98e318fc9844c558fda1f94722408d825e04640464c378c722ee48724217a5fa085a60acad512ab013c4aa4b958fb22e525dec15d0a192e7e1e38bea972b1a9c3a14b8f834e09625c6c7f30df12d965c88d8c81df2664077446f803a11ba5abc3cd05c12c7e385872d0c1e1d2a404c05510112c1ead4837a95fb147c9b94abd849e2af256ac1370262096255ed7df0c322aa2557cbc902d630fa18dc0df06352a462eb85d30a3a504a422c2970532004c42249d198c65c9a447cc3f111e333a4dfc119137526c628b8ac687d30fa43a2862a88ab1154332499580a257124b0c5212d451d1e0ae935c8e871d1c3a1862a922307f42ce476b8d421f823b0c7610ed61f823d4c74b0fc11a360ae871c88df00940d7435b9a0247821abcc9b177a304a191c7670eee1f8218cc0bf021d0c2e1348228860f498cae341158392074412c400980120c0c08a891126664bcc0c58318822f104c20a824f2891045608b934f00120c0c16882cf116e0c641818009116e0b3c168835b00a24cc43088115060e0c2cb494321921e08e218fd7452e6d0c2e5c995c4861312142a78578822f0d6c00483032a6e0c2c31f82d10d161a34a988413082a045c125824d049e1f4c3e88353077e4cc494f8015002e0c7cbc18308863f5ba417e83f3061b18841bd430baa6e0d6c185830d063e54342098415049a1f4c3fe83bf2f0611ba18fc303001222dc167831986b60c7c4df89610f520c8c908835723e90c36004830301424b6ca9882772e8a0f3420c81390fa203f44ca82f905fa0fcc308862128024a7a185c303061a03b2183c35b060e26c418c89d106ae44ec1859210861b00241ad830302220284aa08117116e4cc45c986112d260c1c4d88319061a2742183c307064243a48a68f3f06ae450a500c47d02810c667b2830b1e750c36031831915ee0c324e8d133061647d24dfcf6506463c223d4cfd906ae3f421b1c3631fad0c7e190831f1e263fdc7d38fe306af26fc1ab87a89363439c185910892c33e8c191910891d302ec2be82f8891b1944246435b80120c0c1ad82c70315102e01587f313aa1ed21adc8e906b6102c0048303132a0a5c14c801500aa184456182fe91d30d6c004866185864d3a2ffc7d107e50d8e090811d1ebd0d6e205836300120c0c1ad8661163e30dc4ca88910bfe00744be466186b6102c1b1866111b71b2444846618606198447448458c1e0afa330c40500120c0c14c86431fba0c8c909447b8cc221121adc40b06c6002418182c3058a22dc23789b12a1a4f44aa98413082a09343e987fd06b611ec1918f65023a5e044e8921288f7102c0048363054211ec46d435b86b62584bbf89d194ae0ef24d8c40b00120b0c237836305565434aa984150ffa5e0a23dc47b0011258618f83211ff5236e7ec8fdb15223f5c36f877582462e02372c56f26e511ee7ec8fdb15223f4436f803915be193c2328fd288df11bc190831f1f9d0c261848307063e3eaa205c00906064ccc00482c3269e0d8c74b435b86b60d5c583840b16ad0d8e00483030dca0d8a237cfcd064647721b1c30308de11ec1b182770eea04e407e80ff2c5a2652184cfcd061244c246bc5d30bae2784bb748bd8aba153c424c20f0b9d1dd60048303058a4bca372c63f058e11f46a445ff85860af4b16860f002a4a7a23dc00906064ccc1b1c363001111be237847f0606002423792db005604dc1b1805102024c243078611022a5b7c9f380ef05fe0c6c03a8a9a88df0024237850300120c0c23d8363122111ee004846f090a0d8c6ef446f820204f4080800900560c0c028846f058a4e7c0998d490c220454b6f89db27ce0694b6081f704b111be0048303116e0c0c242866308de4f9c19d8567022d11be88d830300120144a924363858654c218dc2bf03e20b360d2825883b3093c11640e7844a087c12c400980120c0c23d97c128d20026073847b00120c0c166971d03b2014c07580ef020211ba0ecc009059a039c0ec833706c63cac8599081137e0c6c68490bc86c7002416680e703b20cdc19090c51e62420c4df90e118e20c6e09183198072018c1b142cd81ce11ec0ec800906060c640888101059a014c3728f2b217e0c2c84380bb01de09ac09f85ff08e6117418d90bd216a00d471f46e588f6014c004810101ce076418183070642422c05d80ef08df09acb9842cd80120c6408880e703b20cdc2378f2b217e42cc37282cd11491b9631a81d901ce3cac37186df1a2a42e485e806508ce42d22ffc13715a911be0ec832101ce3cc423d83072116002418c810102220c0c2ff826b01be04fc55e846f063517fe0ec832101ce3cc423d8307211602ec00483190202044418180ef009e0c6c97d813708df11f4862872321c200e423290c91e6601942a395c70a2a43941ff90d686330c64238831908f6002418185ff08fa11ba2ffc04f01d65714b6f93d3022e15cc271446f8e460c0c23d831901ce076418d85ff06b611bcae280310dca0c8479890c521c21194864864f00ca573c48b891d100e22cc2258437093e145c27185f721b9) (q (ReplayFast.packedGroup 6 0x4f94197401b805601bc7bc812f011e04d499980470036318c896513782b600ba89ac1a708da1562896c06f008e00bc05d912ca2631b748b5512d96a632c222ac4550f0d3de67bc806e958f04640c349b1a70e26c45635111a8f62f22884cbcd17562f1cbc28bd2a1d30024aae50e7a8da337a869c69d092940b6813851120594326b7586212a85056e0af815b04b101be23f806e96671a7424d41bd87260e2c8a7413da12255748b7406f88f201bc09e80fd222206f489690c880df2ccc03793db21cd01be864804b014a01a49f286111f1e2ccc23681bd1b2e126403784c10faa4a4c557906719c143268738b32a107193c3b24b33a19254c4864813d01fa4ca4b7c811121a646140de8b33050a012c97993e52212420a599cfc1007e4264599882d116a5bea599cfc116660cd4ad18a19224943267c790d3230a3f0401f81bd235618d421a88ab100e11b48c990c927ca4dd430890f32cde127c24c50c9a1a642648c28fc114f246aa5e7d73d179d3b2686492329ac709dc2f44a6d8fee3b22037c04914da01bc052476b9ac61c2a34ec69d0ed5434e87490d32223040c09e50d3a65e434a536cfd7009229b405280692a7a1302874d32f037a43a409e80fd222244b69f28611093144460de8d970d720c3c1988acea1d3365c845cb772115417682e8dc49153297445441c182d6070282ec58926fd2d9682e8043007e3e020decb651b2e06f403e90e9106646bc6f8cbc928f637c2874d32f07862d9487451098c224422885d0fd18354426199932306021f441f994e306de0f7287ece131c361b046474b65a65e365c2368b65037928163b89294837b01f450290fd078620cc66f8bc9269e4f4461f81bd19c943f699790fca207157462150fd940a43a66cb807d1be3337c5e48ce10fde517ca148171032a5f2466c4b7796ee2e042648df0a1cf0cd47fb4a05a65e365c23694ab1409435e3a68670a1a7365c7f6442b885643463199626974b2e948154d03897a12eca7e824f04ae0e9a39fc7fd0e7e340a3b0c6a30d3e1d82866caf51836133460c50a5a14a28627c2c0451f09432683d851724bd43169008feb040e419264bcc97210d430e5f09290a1832f84b8997970ba522a645487e0a177297424c84970f261d8285bc7d3082942ce1f695c906fd3f661798fd8a15f4f4c9a98812a0ab011482a50a5a9fa1ae23a2c03f0e893e1601e80411f09422e5bf8def0996384a797c1f31e5d109e69f84271a7941c6838959aa10f4a445f0959aa107270c09e50818fba1f6c38e89cca0e32f84b32506d928e32c2541c61b15052a266fd8b79099a37f2502d1e9218647a45028a88a0c72734260505d9f7600ec8135055807e3e427fbc00919613fb66708b23099a337a7f3cc8f190a131c6464fe38f3228327eec5d71b893f6615b862a93b31d0c4ec4fd7802e4db26cbc47f1b2d36f634a8dbc9fab350c69e8c4d2f0a34a2681c3d11a052a4e0048a92951b18bc54648f587fa23d220ec5150839277601589dc9fa70024af04abd868a2af214ac5270529282e0158a0a93cf556c4f34fd18012594a5a9c00916a53f3e004957a855f00ac157435d80120d721b2c00906c90d7e004835e986b015461a4c558fd631524cac32d13293f3613092e09f5b1fb49c649a389964f723c7c009134507e63c781f89f571624292861109360094309850a9f5300ac31546eb8fce1baa6fbc0391bed1d5634b875491df103c47741e9850207a27d3c1f7240538d61948e34939f0a2c4e74fa38a42560202fc00900bd261e4c38cde9f1f00549864f7fa12646341948fba9ef3011caf580a49eeb02ecad3802f013707dc04d4f739bf637ac2648b788ebb55f417b875c911f223c66f4eef8e223bba7b3c3bd2e120692674c02b13820c2a1dccce9050e0ee26a2c59f0b3a14942eb4c35acf2184c14e49b18a2626c49144c3385ee0cba4ecd70913b1302e6a28c1c980730cc6058c031869026e015809b07e9223e4478ce49b47588ca2d92c09aeb00ac4e1444380c619442214c299e262a44a224bbb977630d4a5c8c2893df1eec4f785ce9adb368c6b68da1292a35d27afc725136d026e17b809b07e53cfeac782da8cff00ac33f876f27053cc66488e1d2f0a376a797c0c306010d868bc91f91ec2441c1b091389def17ac77b4f13af52174a77ec1a70a9e01ea77bce1f0b5e16c46494e2f9c5e4e2a1f4c3e90fc119de3fc86769de3059c4714eef8e1e0592062c0c5092d3bae56e82bc9dd31a043154ee781b2037c0174edf84ca1eb276ec7ed2c1a4e32769c70b2ae93b263c587e09b7b18d46de86b2912f077c50488968b1f163c2e64ec3ac72377cb044ebdafc634e237bc7d10fb61bda527c1fd0b3116ae5278e0d1bf616ac6464eb1987e16c466c4ea19792338c66f954f19b51d160218f7e88ab1d1422a4e9780561c7c3da4e8dae2e4e5226ac4d52d993a0e022966a9ceb18cc73a4e7b8a6e1caa73ac03722291c9e307861b0e4d396692393209c8b18e4bb944d38942134c76e80b4976300245d84e33a13245d419391aa9c4f1a8c17d4e1180ca018c8814df9805600ba6f3d15b211e0c9c8b54de185320a5c308801509312e667db916b0656456a4a7c94f00122e649a64bb19762463262fc00918bd37460048fc5065646f26e6d6eb26fd251e004894721223ee4194917c9763) (ReplayFast.packedGroup 6 0x8c41f3917f19062ecc640427584ea4312286c22d03de07d42864f0f82460484787539f82a61562857cfe917c242ba575c26515d54a066098d4b1a3a47846a750f18fee5bb21a4c3492fbd0f4e1e990f09ed759e494081a115610fa63e983e88e873dac70f42b38e8618ac4e6867d0566114433248ef81ee23ba9cec47708f20b8279fd39d22d935566aa8f7685e30bc479f4f099e12477a553c055154d4e7681a838f22fd4e6623f9520a72b056c1bb4b0b9616385a9c9c8951be91b3e22886cf09754e461a393ee857321dc40982b8a40f12ec25e807112e5153639981952d52153213ad20704e94e367a7811f1f852c1628381f516094e2e1568730a70f1cc4160538382f21ef22c1cf4d2132464c2c191a8a6fb005c9bdd60b0c3658521d3c3a709854de699785d69143339466e8cdb199a228466753778c6252625dfc10b098123e60b588f9177d4dbe8c5955d213d4db628a909a972f2e5c651536983fa4a729b3c2f112a14d568c588cf213d157e085855f09794d0e01595e90abd4bfe0ee801a81430284635c09f00352ece5cb83fd1766547c63552cd8c2a0fd43c8837a9e17048c0908f0aa473088491c5271869a529c1a7436386c649c251cca3906f1340eacd8d02a40f082c1068f8683b3130436581d8a27b004c9ac50dbae1a566a81bd13d07260e1c81b4de9823a2c8a63dc3cd17832aa416d4b979782547c63d4b01af1a2e5c86d8b0092a325441a64d8ba5fe481a641cde919520ff46414c8199020fec6c54f3f855a00ba6eed343205d2e8e150835a974326c466c4b719bba4b32532c3cd1e7d17b653285ec91d70ff44754b6397422e8c5b1949516e13fae6eb94951c2d3db68d38feb023a3db2598c3cd16614d4600a829ca69b1fb43ab5349a6fe4b7447153439e4204747c44ad195a22522099c13309093fa69e992911025144e7d785131fd14cb601c80431e29346eba28d1b2e6d44de1448345055a0bc489b532981ba0394017531f875256aa846c389037a423298ed7271b82054c0aa8ad4a6331dac396530dab8e3caa854d019207e411c78d90a9201d0c8e1918578960b4d84283861b16094c2eac78484a613233c8c05307a146233c8c7530583ae3b3a97fd1d1071241aa978d099119e4612972c2ab05b5482ea7584e28a7f14fcb0851f185820f5415e513984aa093c114510785b60f545544d1b82f205fc68d4f61a2f2441c7b091f1227242a490552e392a20d42970d09d119e4622969c9c32805400e61f840919c919761c490028573377c15c865d00e2130a966cc9307fa31f2259c4b30909377620483fb1bb9042e083810aa5972abc75052bd80e2130290fd21f2aba433a92ec7d50cc9401e1039006a1bf5b0c92e430b8bae58840eb830a843b088c10e8258a1ab0e4c8294acd802a2b3238cd4d325021c6471850c7834a0f0222ac7db08a93f8e7f182bc993f437c86a90c698ff31fc1fe8c9ea573007cb0a4f6b987e16d46724d559aaa3daa86cc26921b14ade0fa8598a1b308c49aa9678a1ab144486c4b1b96365b8495c4c8199460ff464043e98fb21f741f44b69a40e2da486a49c193824d92958c221187148f691e86b2a49b49341e283cb1a494a9e6a083cb17b54a764f0859e8ddf00e403186eea513337cba38cd8a4f7007452e527996fe0334646527789b24bfa51ac2671469488e77b97711c2d47a608e91589ef71fb47bd87538fda1d4a784d04b070a472254bca97244647a21b1c3630242048c78452719f7245d408f8f44958b5d3c35a40bf817e2b128f4ca9723d149be2aa874aa4cb26dc37e525d89620962776ceed23d5495e61f80cd164549461338028a49b2f5c1e38be6a4973e0408f902a992f031c64b52498c5e491e19c88629b5b36b4ae75241844e4ffa91fc0c1093548f695b84349f4b38c4b258fa4961f5efc69e4ad7961e2b5a91cc179043601cc017442d886a10b456f4aeb84ce098457552298e421c9431552278bde4a74661ca2728ee03dc6614dad9b5a247a912c99901d1488e17b862aa443333c61f8ce52f0a337a90ec05126b1476eb1e828ea15b476c46790aca437321c0668b78a4134d0c600520582b60dea5ccc0091731480e0158a08a3ff32f41e38cac88af115c03d51fda4f645fa551caa30c5547e631a9772a3d3510c315474b8fc2197c3a551e3801246348b7832b1f7547767a98f2906523c1a577c11915dd474e56e93ee8f831afc3e051c782025f7a0afc15f07e947160ad837c9bcf00246f3514daeea33828a5d54d25ba2f826f4c3fb081237a28a1c9cd097544fe29985d6a0133e741039008977b174c5de85448d631e8c358513da38a0e2c8224c7398e6431a263c4c72d4144ee0b98171176944c6863838723951726bb585c8a25b1b4c5f14fd784a6530a099c4bf26f10296898916880df07f42cf401b814a006c037813329b137c636e91b8814b006c03780471be202927c7c6dd206537c63fe929319ed2e5628b909c811f1f745ca401b80360f74a98808e826b183c9db408f80360f7403780471f1e01ae9a780e8803701bc023807d003611b40359469026a023c099812f01b600ac4dc81a5296a20e49978d8d1be101ae00d806f008e02940158f8f034a3f5c0358cf69ef3557481349dba2ea0e4c84c406b80d2011c136929315361f4c3ea806b13b60df431086130602)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d68bb917922de58cc8b942998aee15d414c88a316b63a34836429984e204e40808299114651fc2b489470b690a660eb88a304e204e4ba2857118b222dc14b82992902005c30886130ad24d74b46820f0b9e2e8262cc8a30ad20c3c2dac2710272040ca3483cf0ee516be2da85b10b5e3162668c7bb13623472451c2710272040407f80fd02822d6cba2847d07ae077c9cc82df00aa5134616860f11462aa2629d69311d218849024c37986e4c5234dcceb19a233cc6778c410d3633b22dacd610b6a314a3ebc20f1b1a173c2d587d6996f183c21f4b1f963e1f823b9ccb9187632f465b877323fe09843d64f398c1e25ea754cef71a7929f63078a7c8f534a543b5872d0f5e183c58887a89d430fa42ac4c5f8fa61f64b2f945c9767498c919862f246929ee5d98b2714f6571ca588635242129ee79b8f631e763d943288a7a964f2c9c8fa4bb99e8a43b40318bb288874044221904e96bf2d7c8c74bb3a2de3d14a58917a97630fb49ca4b5f9eaa52c48df4b27a3e63d6c880844322652a4e5d88c5f2e722a4a592d2431eee01949178f772aba571c5dc90dc963b165c52940c58b2203123cbd6130f2e174a580c28525a52a8601592d293ab0b6c14392d2938f363492a4793aa9a4d4c17f87930b2d030e12c815b01851d7690297df02bd197681b90a70cba42e23aad20120ca0e4c86746bb937204e2340c73516bd13e61d68aa085f70bec015853509f21fcc3d989d51f3113e627c868b0df61a0417d847f09b213e434585230a6a15ac2b886d71002515444893f127663f449d18dc112fa1aea340c4f90d160bec340815709b2148c29a856b0ade15c4181945511224fc499e965d25c11aee7a791b923123f0c3aa91268d03136427c868b05f6148c29a856b0ae21a0440093f11fa246ea340c68b05f6148c0158b25284913e617d85230a6a15ac2b785710aba143c27c802b10021bec37e8681138e0f7401588010dfa1bec34089b706e2055c00d8ea92526514c12592a50d7513e62b8856f05f615ac2ae847f02ce0f0c75042fb85f61c7427c46f793aa1bda38ec867121513e6400929309f20bec2b785710df61a2c4008ea9090615ac2ae850f0d77294c2e986bb243a261c0768303243d1aee1e18f6d160113e601582fb0df61a042b785710d1620047238b190fc226dc2b583c309f226242a286bb031603b44a38d43189a34f4bc68d408d771bec34583dd163200ac34088011c8e1f844db871d06e21b0c4d086bb243a3ce235dc6fb0d1620047548e4716321f8435d86b914ba0cc400a93588d771bec340867924290bee40082fb08fa3e643da42fb90021d74bc4880108fa4ecc3ae8fd108ca15bc2b8855d09b2137c26286d70d760f3417d8ac30f2e294c2e98fc3236e4654841918885f7131426f875d08fa20049d988910d860bec9498a91929e3f5235dd0e70a8a1aec5618a910ba61ae4b2546bb90024a4c40093b311221b0c17d86bb1f32514c4a7824b163a3c4a46bc05105391d76a2a847d08fe15bc2b8830309be1b5c287802b10023e6444893b310ce1b14965965d0eba373c67b8b3105260a4446b891114a640bc7a791b923122c9c8ce475d879a224436288671f322ecca298333066a3fe412582930a8a1d741f94bb3912259741e688671f3213145d98ff9a8a60ccc1258ff91e254b2e23f856f0ae2157426f83c325952c065808b8295d7499c5758c8ca84b271c448522784ce489a58ec487197a2c746598cb90fda536aa0fc8011d51439e2728bc919b6439c67144298852424c319918aa837350469e8bdb2a3e3462a0cd32f0af150360768225187140861c39020a8170aaca605131a26247da940c9b12501501661395c6a8075d9c6af5401a5164f320ded025037a42429fed3fd17b54ac6076804f25614ff66a08d1923c234f29f8c8010832515412593a314a646d655f85989aa328e42e64d4f8a2246d2695cf47023e3eea68ecd1d1a9e3544a4a8d2a83a7074c00d53ed97b634f46a18d191a82175469c450d8a1a15129eec5710615485601588d7a8a6515412588d68843107c2109214950b2a141474e258bb6177c2f08e24a7ab2b3424c4ff18b662e127b8cf711fe204748d653cfae4a10da9e6c04f030d4f06238845f09794e3684c9175072640aa9a1c5710aee1caa92ed16f204a145c8bc4dd58fa649723bfc7810efe3752903c7e50f492b463188ad094a729445298c8c95cf0fbcb028ae694c329845bf4b01961a2c045bf4f87823a3e1a7b6cf6d1e1f3c3c9c650b3830e55a49cf4319868a0c627d2c45120c5030606090629eff00247bf4ae395c62932568c03915a128d60048a34961733dc9a14a5194a22c2a55ec813240d1a7e35c8fa48187030c859467784aa2af230fc61f0ced0d2634f8348985b0a2c616431b84d60c6a5ddc18517753dd61448f749c5f038c7174efd80263bf258fc7d3163d22f62b088bc93d717744f549f3884227ca221c6df08852b2e0278aca952b092c54a4a15817a285274bc7f11d2d349e01c8ade98a300246098d4d18a2353c6a5889b1a3932a693f8ac704612fa66938be8960b2c143099360972f10142038b9719514c2e98582da88a7114c5df4e43882a390c20953b7819a3eda9dac1f1045d349e6b38d272a3e35829d1c0152d154e860bf8179005d057e1bd815f06f1431622784849767) (ReplayFast.packedGroup 6 0x2dc40b74309a8ca09dc20c87d1121e0fd45b8416f8a1e022ca34811106120d848ba917d21da3d148bd902524e62394221816f18f10d865d381110a62117c4b18a5306c10c265dc8ba721522c9c1b2804324c64f3a0fbc27728ca4cbc0fb4307a31e46fc87d94b31ea907de18384710262038c0fb8b70860f11c4138c50f0222119453d8e111e6e019c7ae41f7ac96036c07185d30a8a05744dc8efd177a4c4c38b83f083df027c02882c3050a022c13b952f079a4cbc20c87d10faa2e4c0f7890f165204fc4e181f7116e4a7c30886130eba0c220fbc90f04ee10643e89465265e0444071832d26e6175c3cb83f516e23d820f7c27708321f545c987d128ca4cbc0288285022213149b981f7253e1844309965b0eba18541388307047207c40f781f500ba142c4d88cd100122d7a183c61528ca4cbc0458111060e37145dc8b971a390c1e0459469001231442d787a884e3022cb1085d715aa03640d3857883ef4dcc2629465265e0a1408880e3065a175c3cb81f71b8a46dc8c48f4f21ea34c4af241f782224cbca3280e30bae1e5c7b0827708321f44064808b0f52304c44b83f503ee26e402e88f904e20c1c790489798fe320c4288c808f53022ca348ec924c21b7c1ab90768f2f175c04594691dee387c5dd97632eba54ca3a3d1c5078113de27b97ca86130c240b2473b8aa61d1a1f7cbad2381027e9e2809e852f59941f7409f813e143c0a082c302221e5c04f873b0a8a1eec1428d1b0a1e050426297450586002413b83cd265e106409c92dd0fa211941f9829712c60a447ea473b813e143c0a082c302221cec3cbd18f24c611945af919b280a019c79a473b828217dc04f82851a36131416180090e76017c5c983cd28ca1e5c7ea473b828217dc04f82851a362d6cba28291066609dca3284190e7617a43e889c30d725ad234ec33900ce2d2a221c62f237d0a5e0888a531eee1ea4931829684e309c478e42dd8ca20aa214bd5c700ca018c8874271a036110c828409fae8a5cdc04f417b8d3a5a3204fc14109c2119404f9541011615e40a084c516b65d1413b83cd25b6519420c81390bae1f4c3e8855925ba0fcc3aa894f1a3a2fa42d7920f07fa1024625409faa82050426d83330d720a4414982c308ca1384ba28285011615e4a32873b2646175c4e187d11baa083c04d85ab013b2dc490740958eda0a5a045c09528d2022c2bb809d27c1022e16e809f011605ec06c80df0ae209c450489c1112e274a04ec2dd013e022c0bd80d901be15c4138802b1412270404e889781fe2b2a16ed4690aee02541eb9417011605ec0718c7103ae15d42b8847d013e09c409f92f91fc25f7c5a98acf052e2da20bdc17b2fc90a5e541957482f711f404ac09f012905de4878bc082770b0c9994095811615c41388297012a05ec0bb8141240604ea14bc08b0ae209c404a829724060b7204ac271012a022c50581de827735d456540958276025444b93af0116038c06f857128d204040818575114625ec21f861112e925ee081810101fe51a44bd861912eb5f7c6c683131961228e08180ff0116038c2b893731e72352244bc13b02810b760988aca8277075c09d429781165c54ba280fd01fe33a209dc8a30262022c07180df012a15c40e681db156207bc14b83cf27920ddc1ed85c8812b022c13883d712ea0b7444b817b02ee025409d819f154a038c4aa4897811609c444b497587ae022cb4882e1139201540bb897513aa067c7734975811605dc0bd8975182a275658089d492eb022c0718aa091470c7c045477384aa315c9674755afbe5b744ba469b8c6e301c6f944fb974e392225bd6392a8e116a14cc02b17c22c2494e408baaa654dc2b48575013e0a642b89469096e11c401594650ee64b9c99185d71fc2243c04587d10d3613ec2d589c68d3703f4b468abf0c221884ac844b783ae54dc2bb8575013e0a642b8827128d21a6c01584b71146505c0a092e7264648740708fe1192a5a343e889110ea9228e2ba85692a6e1a6c25b946903ae027c2b8848502824b9c97693231fc2183c30c861b0fa2235cb4692190eab16ac6c68754896f15d42b884b68d370a6434d832f039a0cd456a813103ae09c41e787731762172234dc77309b60a640eb95370ad215dc2ba857104e2228c09888d7065a184430992f70e8e0f3ca329323240a175c3e883f11362165c34d48a383ae54dc2ba857128ca0c2cba947a98f5246221a6c2c3065a0d323ebd18924561b7c91647a99ed2485c7ef922b1c0648b215cd29105711dce2b8946507b51636057939a841f14041074299813e0a622a8d02522ee14548b742bfa6da424a14cc5772a620a6413881cd057e014407742bfaa6e0f3c15f83c30ae251a465e8cb5187632ec65687eb0e6a1d5c4a189091f5a5e5215fc271057e0734a9b829901de014c2a88575001209c409f810301fe15c4a348d8d12f629f48d645518532318c138813f020603f448792f92a6e15c4a348a83282e15d42b4935d2fbe12643eb42bfaa6e0a649998575057e0f3ca3495370ad23f843b942bf8aea002414c81cd15aa09c41e794692a6e04c40eb85712a06318c07780530ad23f842a882bf26f629f447145518012078406485511146173cb10858d03fe1fdc9bf94230f51228e4518eb119bd15466778cf318823ac43f684050aa1228e6e283ff1f5d)) (q (ReplayFast.packedGroup 6 0x131456a841928ca49fc3f187d10ffa0fcc1ee91091d8630fc52f86c119f105de2e2822f0056270c0ac80fd076603fc616810104ae09dc045812f08321f4c3fe83dd1d860f046ef93ef02ee18220bcc3b32f3e09dc0bc94d919f905e6507808b00360ecc117827707861d341ee818102f24f2476795af030e2b34395979703e2046466a85d9020232e417c8cc700120b948954181a8d233ec3f5808b179a059c13b8181156e5a1c622815902023b0c12e95b919e91876045801b027d1826045979f0af113de27b87ef193113de67d87eb19f90ece04582770766022c11784f704ee0f4429a8ecf030e04640808ec32831171604585b5803605022d7c5232ad11516015808b003609dc0bc83b3a9b20f72117c04f00aa0cd4117804f00aa41b2117c22f0092022caa0914100ed08be02493c902fe08bc166d5410e5601da117c04f00920154a348335279209dc09c80f32e8a2d6c2f48141098a4b6c0188167078607bc9e48277011651a4088932f045e4a4c4a383b30b421f8c5e18cbb197e32ac659945f04ca297c31286bf1e661d6a0bcc17902fe09dc04589c302722a5406c82cc8a53450429d8fb089ef14a4ab442ed8d2e0bb226dcf850e8912de329869c88632c4498c43f184ee02849fa43b3866a251c65c43958df21b0c30f8f991d2d0de6a348b2285ab4b8c16041d385aa074a184c2c903a50bc601e828e853700dc6be4299ab1e4af4160406980d2043a11cc4c3215e421a0fbcbdf0af107be8a68cb081bf550403b409b810a4d6cb0740978fa65c8203bc09700ee280204bc0770282026c03b8097011607bc0c2826b09c2037c02a929f2ad25c54308968d1952519420c87d12c3d07be04d84c500ee025c01584e104ee0f34a32841925b604e4ba28b5b1a361f4406f88090eaa0fcc54840df80ee13841e6809b098a022c4a382db05424ff2061c6a305f902762e287ba813701dcba2809701160cd4936833300aa0a4c04d8185159a55a4767826b045e187464b8299013a51942e6409d84d65d142fb822e81372c840458d1b267a59342709465066605640458b211a364e8c64b974504ee106496d87d105320fccb5a8a530139023e3f083b1189d01de0f780771652243c165809713ee00ac027808b28d2044404d89d115c609ac06c8227223630b477393a10bd21eec474857d02b22afc5a98685087e30dc0478d1d265e355464f8acf08d62edc4ac408f811e0f0204dc1ef00ee243c04b89f701160c0c0719727030a0564287932f28ca4aec04d407783de0b2c04b89f70056013c0458111098a04c409b931d08e62a5412c811901c603640d281a7030e3b9c03b850f00ba4cbca3284192a7e1f4406f8c53186e2a4cb9981f7018507be0f7802b012e013c045823913a2255413580d9044e2ca488d813f15c617a44e18c2d274205643aa857d157e46d414d82c314864a7c242860f1dfe12dc17880090b6a470418a912a85e31eeca3482f1159e07da14dc3cd053632dc98542f18f7613ec6a68d59221a359211cc1ef012e022c06d80e32e4e06140bb823905860cb499792bb28ca056448781112bea2a3c8da8a5306123d8211cc2db0cc60a6a0f7c02b012e013c0458111098a04c409b931d152a096408c80e301b206940d381871dce01dc287805d15ba4cbca3284192a7e0b6c3e88c5314864a7cb99862d14f607dc0048f55280a463a0bbc5390909030e898955d2619026e04593a3022257d423b846b236a294c5924097812e28041e680970186026c997867d05960b44a348111257611dc61b817700122d4c8d686b921f64d248c78caf0aba10c497688ab2336501440396851e9505dea348acf16d1026e04b82d1065e038433e86850056030c13b83cd08324b9c97d8c950fa2270c7ba809b0c420de42e440c388fa025e06180970281037e9ca920503e61e4462983f4813f23a40f99572812f025c07180df04d6030c04f890f223608e41e6930b05b60a1c09f89c31652243c0bb86770832183c30d87d103de182214dc90f04ee4bec63d4097a8ca030c04f829b012e09dc1e6841925f64b9c16d890f0fa256ac33b83f4812f0a6c14580c3013e025c16d890f16520ea438d8277265e106497d92e70bd21f44ad589c3065e30cc35c89ed2d6a294c1e1808b28d22da492f82f122150d8648f830791120d92178c6e71be10abe3078613160d0a6e04f85c8835f196c14d407780ee06ba138c6dd18f107be292843e82df38743568e18818711941e68277013e0b6c08880c303de5d1478192db027219dc187816f2dfa4c7a0b7c16f11c507be06183cd04ee027c16d81ef026217249ca92050c361d8a0f7c27708321f543e89465265e030c1e6952f013e0b6c15693e708e204c41508287098a022c2e4871b272a056c56b8ee709b6157435c87972c3e07bc5cb920e8187027c19a83cd04ee027c16d813101c20cbc20c87d30fa211c432382710b924e541d980c284e30a1c89b82f10d1a0aba0f7c545250105be1ca90e32196071471f90e4813f027c02882c3050a07bc13b952f079a4cbca3284190fa21f545c9816f116e4a7c30786110c26596c3ae861504e2243c594813f138613dc0b242718a1e0444262827103ee002418341f781162fa41fe8bd91a5e345ca8f8d3282df09dc20c87d128ca4cbc02882850606038c19681f7121e2ca409f83f50bd2) (q (ReplayFast.packedGroup 6 0x221c01589bf1b820cb402780dd252606943e987d1078238c461a49bf865a221c46b860f265e4d8c9e588830056013c4b18227043608849c1929327922b7477595690fa22e249e9908b265e138c8d6925524b24cea4b1c8871b8124ce01c89d2910f075caa94883aa1a075ca2a8dc090c71f4c3ec87dd12c520ae11385352bd249a2414c53503051e0e77691de87d7567c18041eb83d60faa1b6c78306da528a070d0c7078203845ad41f3849609540f98aa68c3b040430e478f84d200ac9d6938501ca06722d4c5a919bd1c6625d8349097919b606f82e08c7307ec9ab44a982d65f5a233c265098d118e3e983ad153d10064cc80bb07561c621ddc7810fd2169492d93f2873b15846464365811607440e4922484071c64b2640d181160614071833280d3583cae796192ae212a4ada400181a242ac1b290ff073a474410191d70ca200047ac8037080100068ec80d12156119c01e8fcb008240ec02291cb00020eec015836521fe080c8eb86510c660e748e886dd0cde245c40392a3258e0cdc23191cd2d0a112c8e7849f017a4dc403486cb044226fa233c36521fe080c8eb865101a242ac1ce840123a10eee05083ba880345641dec00921a2574a1ddc0d1215604441b290ff0406475c7ac806313a234321cfc009024625621ced15901a242ac1ce88590f1e11c48e5439d873a473c1cf91d906ca43fc43692a3283a4734ac4912f05d6119c8eb439f86ca43fc19c912f14120e768ec839d23ae1b7c1b290ff0ca203448558637073e472cacb80d121560024b228a00873f18dc0048a8b0f1d0e761ce84811eb10e7606890ab08e6472c3c7885f116622948ec4365a2b2080c8eb840123b2034485591590406475c0048365239a0cfc7ac839d23a258a4020903b061242c21cec39d01a242ac10191d722b200241b291cd067e28021b2c39d06ca456422e91d10246118c7ac439d81a242ac8ac89f923950d9606890ab22b20d948e589f923b10d961b284791eb10d9606890ab22b2080c8eb8009038a27521aec0652681080e8ac84831eb2080c06890ab001218e423e846b23a247340918b6e867f18cc6d6433d8c66019414d420590564b12101c47723950346068886323864564004841304a21054aa9824d0fa60ef492640d190c6470c0688fcb065a4564897820323ae487416390ff06720944aa98e4307762e7a101c863238645648ec86df2a1a104c12884152aa609343e983bd2efd0346068835d1eb2080c16290ff22b204848e893db23ae081423a91ca840b456401f84012cd5080e9ed91d7266e4f948ec91cb0c5a00fc21a88ad0a86456423686df2b9e4732068c35d1eb24f6c8eb83032392218c8e18eb71d6a034441482c506ca456487f8881110e222432892a31056247c49482a705520cf419f839d073e476431786df1f9e034c336869304060812414c35d1eb2218c3a8d55300350d969ed91d722b20d94200c6df23b103468ac800100160d747ac93db23ae0c0c8ec86df01a24a141b24205840a1d4449b435d80660c0c43191c306ba47648ac811d0802472c31a89d323ae20a487f893315ca40ea414c35d23b245641818401239604748fc4401a2b2047401991c9266e10048eb82c721fe220c40e88292c46282664b91ce9107018cadf4401823a1b7c1b288871056034c1038a8f20750d760198303239244bc8f495a3104e206c441835d23964cdc8ac840106ca43fc16391d70dce474422e934100ca47321aec303225e00cc8f495a3105a22d4413888323925bd48eb915908020d7487f8337058e44f49f74a0188ea3d62138c11f04e12746004915890c727447ac91d9140227dc8eb862f1412472cb4d88b722b243fc36f865100c6218cacc8339123a44bc410832d2b7e3f2a504d1d9140227dc8eb89d11eb200e45044a01a39227447ac91d91402014450791d70c5e282c8e5969b116e456487f832d0dbe491c8974a0f85a24d62505d1d913a23d6481d80351413274c8ac4a01a07627447ac91d91f960cac1038a09239618d449c88b5105a2802504d03b23923f2c10391d926e614c48ea82310f761e8c6494a01a3d2034a4f6c6352479275622f91cc93a71b7c31780091a4e181491e49d1859e4bfa4e4c2c925fd035605692a110522494b0b80d5080638aa4e0c2cf01bd26f600496f2936345fc57d90a292f751a4be04975808600fc7c649638fc2139ca41823292ab1c2ca3a48e9965640f2471d3df26551bce08586f2914700ac68d4897937a2d82404c7111ed63b3a3d4c86717191e5e1a2832e8f235834bab47638aba520a0ecc1d925ed1d763d887af0e162a8a3add0d523ed1d56031829a8e8f4d8c3a2c2d12a191c5e31b91da8d3b463c6a791ba8d1b054c56a4685807a562c178465b807a00dc783422f811608bc55b4625859a05e230fc7d5267d1826309860f2572582a2ecc6dd247916d696e954d29bd1516a3482fa87672a6c3a342e5844e2bba0c0c08b27f216d20bcc02b045e09dc045801b08321ff40c082e501fa03fc08089c3185a05640bc42e584ee04e406c821b171d060613b84190ffa022c00d802b045e06044e18139044e1514304418184ee10643fe932f011652420bccec307b905de045822f04ee05dc08c81870a8a2ada0bbc02b02f217ac1d9822f02ce09dc1e1808b04aa095c07e80ff0202270c616815902ee) (ReplayFast.packedGroup 6 0x29ee8be82071f8d29a69d58f649397108c3888a3f173a598c3d887af0fc2272c64d4a65a46a107c7fd924f015e59440694a59a1864d4a526d455187d29161bc8b2e948715142714a0b8dbe57b4a13959894131b7408f8da294033dc408f81231f9123beb7a88b5104622ac951865100c65a04b0893772aa223bc04249ed93da082c1038ff493db3f6c104920c845309b4114409b80ca026a4f5cdcd1b89278e0198e4093ab11f482249bd8dc627b2466c6fb19c1225e167801a9053380c81247b9a04a0c5480b423d847a240c42388cc86871afc1a147879e8645748af916911ee5bd2292c7870f7110fe7d58525087e005400b90c88f0b2b3ca348b0e8d3f055cb4f81872cf21a7c0858f6a8d1b03a432a80ec80d700940354365809e089c1b2882902aa1a34af44365844e013c1b2461d8c3a35e20f5c78503d518e628b93bc884b00ac31c43c1884a0f0210cc6370431136e144889688c718d496044538c62573a010c02108a5108e3ee8462863310bc26d407180e20c62210c42308410c6e88382e0850f0a1c18d48f982e223e2216c62f085925d653282e08abf011c2af4963809e48e24a8c02b152d22263f489ea88a7004c229488380564ed2415d32f21811a0e1448fd88cf71a0c33d8a968f8f099401447b3881e1f9439a87ce8eeb3e6401587f30f661c844ef4745a4ae32c2060c49b0182125239dc0a10cd91a6e298948e8b5b4e8c61644d39ea2047c8d444618c36183cafc434fab0a1624310958d0a165b6c0ae40f181e20d3c235907a869f41f4230905301e211b42698f2681e316b482c907d08c2414c83580f109060d3c83d900b0dba220a078c69b20fa41ac0788f27206a1b8c3ba469ba0b2044434d84610142121234dd07d08c2414c31a84830f8e3c9a2d6c47f1e4e1184829907d08fa134c83d452d8796008a269c93320690cfe318833e8943002c68a446188ee1182234d2e913c5118623084791e4d08660578df304321a5419486850b5a1a6a230d03508d2048c2304469a0f641f423486df0c5e0d84ae7446988be4162230c47120d503c62348f2720fa40d40788f8d08c241ec37d8e0320b224cc39d4461a0fa40d400480f11f1a11a4793811d08ee414c31a833f9a2a002c6fb40f1a06a00242348f2728d21b5c19f900b01e24184296874508e641ac091846120b25e7425084d3167a0cb480f44618a5a11843a246b1807227b2296d03520fa11a4793907b2c5e14b2078c33f2016014481a800920fa51a436b80bd01e241ec37d862f132a03a480f904b0d2e1d14322928f08ba136482c84972b9e170448d86b120ed1d1683e80f120f611a479390350a5b24cc82940f1867e402c31f805108ee1d14078907d20a611a479386d70a590cfe415905308ee40d400484691e4e1b5c83d86fb067e117482c482ba06a27e483e4469890611a482c882b111111a6241846891130d3c8059053090641ec36b8883a06a20c6022863300122a1214dc065006e0a6c1478959129a0cfc13188590fd656e477c452d8c6a0c0c01c923d0d2e407c196900b13f240d21afc6330dba219471a434fa06a120c83d852d00be0d3c83e889113790d3e81a852d00be0024162901506be407c1a78fb286bf120c83d82c5202a14b481a800920fa18bc36f9707123e246c44489252582418450c833706bd14b6296847920a520ae23a86fa8a5b40d4004848320f618c483e86df105625d4196904b203e14b4af6482ba06a120c83d907d0dbe18c40048435247a22b430295a08a5b248443692a30a5a0bac19b850320291cee22e90528553194403180372c62216495182a910b6150c42f88210c664d2c04297070eaa1fac1f044d19996587426187d9291112e608f977280eb33dc038807501cd100600a80bd26d10fbe387873a82fb05f407642fb834e3a820bec535044251840be83ef0a7614e42ae856b0ade100417d8a3c88032934110821b2562095c556804f01d6025c0b38401075e0f3452292930faa12e2200d33f0faa134484591e487df013c664882b01da119423e856b016e14ec29c852307de4cfc51e87d524150fbe11080b7012e00ac17d84010c8e0fbc271482b809e03aa25cc7bb0786279cba4812919fe29a468243efa102130a1e0c2832b7504a61f791ba812f265404b812903924ac2101c2cf269d04a61018221012e4ccc25c8215265e10643e9882b0aba080c11080972666013c094821b0782096423780ea9057013c5668ac72b5e15e4087844f216512e633092708783025c12b92b0840703b404bc04f078254dc41585af009e0f0409481452a6e14a404b4129aa6e0f349a793a32c9a04a204bc32d078254dc101809682530f3485b8f66812f0cb430a84b907820514a9b932f0526220c015804f0192059c6e0821b044203749a7895128c248e49499383078627dc1e68dd50fc61f443ea809712c618ac3538abf02162efc12c84c5031a1eec4ea8a611412300c6b68a0104c603dc0948831037d28264b28a58940335b41ac8dc893ab1eec8dd89d51ada37241ac8b6293ab362460544b987820514a9b932f065a013c0c293cd2ad256bc10d8221269e4a4c0a982c30fa61f549388ab503ee12e24e9c2270f75258e01589e10b3e128c2cd49518442089c027938328c22542446c53511190f0644383c112c627469a794af07b926fe266951e8783)))) (q (q (ReplayFast.packedGroup 6 0xdae37d908a86c3566c1d3435f8ad214221a4c70f12c10ce60eb85ae86230884acd90db068a04643de429d8586182414e42f5939e0ac417a430782ae150217cd69f21b23b3a121d4fd14321c62109c35f289637ca036c06d207e0d24109904500da11ca109d02520921b7c317806d207e084c78d812308be41041b095d6842701b423c903e80db0c1c82484751e360be430c90470486411436e806d1f06084c162902502422912109c213209101b6824806d04270ef47ff406d88ea3c6c17c806d060e0b1410984751e360be4162850314fe390a121c47508fe3c6a0cdc65300ce011413f8635083e5bec74189cb119e22ac3558311100e4a8c30688fb089a50742c29451078e0dac0cd82432dc50bae43692a305d50be681284751e36403c30c904705f211b482042f9a0921b7c004806705f2114c19c891712364064403892511f6118c24f86b92085186623a84831e3511d6824902508ea24cc823447593aa412401c8475204a26f434a90430d2e40640918635127222b446c86e32d9111d60049024877b27e48124307a04a0c1c81f83bd1ffe27e482443bd860e40fc8248475208e40941de89331e350ef61de808b00362704a984475a9c6028478d863f08e90ef632194e3077a411c0508f1b08eb51a422d900f00c6028478d8307207e044457b904888b70b1c9c443bd860e40fc824845b077a3c6a22dd6bd2a610ef64999024860f0c1c1a4c477208d0c1e22d8475208a01f40a0902520921b741838fff128a00dc30283bc860f0d24824862f0606044419690192bda0c1c4944475a09218bc1a483030c321174820864f08ea3e0c19690251416406223ac45d208211d478d8829209118661a4830302223ffc69b8f1b038a1174820447388e240fa1a4c34908b7028478d4349a04a11cc81f845b208a412449983488afb0b440c54473a04a002422d904528d241242398d3f0dbe411a22dd02528d241240048ac0869311f482342f98e9e114a0efc09103bd0bde1e5951085eb0bdc17a89d885af486c69c42cb8c72203caf8420f8caa279419a4165849e059402880e1050a270c12b82551dde1dc4993933482cb014450780e1050a270c07f812f020604c412b82550116037c999829d266e038c30786112d1a0b2c2428eff08b6153c2ae820f0ace22f40b285ab07ba1eec1b78b7124010b2e06f80ff020651a42428eff1b190386127841301a60a1402889c302ae04bc09880fd049e037cb8b829d0c1e187404594e326460f743e980e0827746a432791928187093c18180c3059604ec20942cb81860c0cb2c8303018604bc99993310c7e270416f40c3860604bc08080fd28d22d4c1a491c70186186438082cb05ae037c17c9465147d0be61818b53020203f417c82550af90b2e08082550c32093c8e982cb082518661818b53238e18640808009025e04c407e824f04aa1abc84c90a1213e1b74b788a690c3a2bfc33b4a69825e51a45c546af801218cc09786af1ea60c9c7a246338c6e18cc8de46af86062d4c8e38619001204bc0808131049e29a453b86af00ca018c8cc90f912ea1872357c13100122d4c5348a77235600dc08880850d5e206253bc009025e04c41939175064e00dc18191c70c32002408080fd049e095408886dd18f239d4b78917121da187464582e094d300248de832722f51abe403803706062d4c8e386210c221a440808a1900120444042881d1046249445a891f14d21abc8d092ab08be4662357c0370606471c31086110d22040407f812f01fa044436e8c790ce61abc3a6800906061e6c394866d2c5a43ea534d6fb231a1b7435786730f361d34394918e8e031c04a0b47e999ca400c61f932f10aa200420a8cdf17922abc1e187e92e59299636495d093db304c0b98baa93c71cd49a649cb8c62526a4d0c70f2ac9206e2a795ca88f7206c23d872126e5209eb2e8890903714dcb514659821612f22e2cfc7023e46aa106c9ed20923e2c106907488f71dc473d42138096084a096c5332ce1034e0eb80838ee214a2018d3db00623df401893db025a283c00b863f1eca034c299838901063d5a069c76f29ea0e247ab4031941e005c168863f08f600c44e58083acc653fc51f403185a248740c58a0f0026005c23d937b08d6020c181803118563fec8e0811d2cae034a23dc47b01060b4490e85c514f63f1c08f8a848b8b1de4168921d08fa171432c93b90d074f2458646598b8a20049498b0c88f70b4490e8ffb0ef2283c009863f0cb211ec9f7465988d630ac168921d031604b40418a0f00624cdc1998303238204740008283028e325c532447ba7120d7623e89a0825b4f6c4fb8f2505a248747c5808303160c0c819811d01a6209c235881b06ba415a041c2d1243a27dc9ed8a691e4a3e2c041811d2065020e4fb8a6905a248747c59049041a41d49ed8f25141e00c4041901308d61de482b812d07320f7407894350a660f6a041c9f714d2020c2359056810727dc5348a8b203a0b440c5863f141e004c32c93ef0d064e4453b8083207211ec9ed8f25243a3e2c824903304020c0c018844100ca2a4435c905f015e278c41283c101e21c3c8374a9190264a445368b7095170b4490e9441031529ee23e8a8294d329a4168921d13da29ec23e85c515065e44997943527b92a1623e91aa950704740918fee94d30b4490e93db14d1) (q (ReplayFast.packedGroup 6 0x1d3a17bc26514c6240444e878304ca298c48088cb120a24fc3f7951f16b236ac6d78dbb2d8a0ff417b867522091e0e6dc8ddb1c3a0da41fe97cc8127024c4e2886686b71b5c09080771d3e051433f83c328620a841ad87831b72376c1b48c25143e22623d3c26d01ca26d23c1c1210dae19fc16182a100ee3a7c0a2932f08e60f0ca18975723c224144818dab107e24fc423892b0f221b7c19a80c90e9e31b49e488eb1b751d3e1fd8b4c86b72d641ad8b8288e71fbc03b8b7729ee133437394c108e62d62380d5310cfd1b4613c80770012017c69f8bdb1a3234f46a08ba3172519fe9a7867e8d9b109ca0d467f9066048403b8e9f08ea19fca1893d1082a1ff460586e30da2048403b8e9f106619fca1884150ffa11d49e88c0b0dc64d143668b7729ee5304150835b21f91b8e6da8b7f191a385441d8dd68da32d646db8dab1b76378c63646cd82420e94798467f9066048403b8e9f08ea002469f8bdb084e346469e8991189919ee1348c308adb00949b344ffa716279a23ad537024311d409082172a623fb403b81211c860b8c7fb9431269e4f444478475824220ca1cac2772a525322090c12100ee00246588395286a0f3ca188ce5199a5254667439587864cbc0048cb100ee50c400d839516460404a328b5d25f6131491043958242337c0048cb100ee50c4667821719c21fac8a48905120624fc4958395279233943c083fd0eb21b7c3d3439599be085c67091491206211c482883f1792099461f8aaf03ca0fecbbe81c0842f200403b86c90df20496400807708fa4b42090cce3024a04843438ce3072a085c7fb4121824233921cacce3024a1de48d7412599c604842b9812501162f2400d8077020200246588b5d187e0974672946919be16cc1ca86d30ade363466c943702da240c4238a31089b50c4667439599ca022c00d8077020200246588b5d187e337c2d9946919c21f9c9f393fb05c6333c44786e30f55049603b8ff719ca049410bcb2300ee3384b2394af28621f9c5e48c3f199e098c6f188f519be15b466c4121824201dc67194652792591c7fb943d265e4f4455d83c316462f2461f8ccf19be2abc66685db09fd048667180770da21b343ed8e9680ef01dc400821702424f442268ce30cfe0e52226c21702424f441e1932f19be01dc2268701100251a43f684750df21becb8284c502d61684a2f8de910a111d610b812127a20f0c9978cdf00ee1134380802b28d2199c23a88670d8a1b1c36192290f223b747b94121842e048467244758cce085c3808077265e4f445248cdf078613143c8444d88ea085e03b884b131601da090c077005621544008009089a1d3c0908bdb28aa2ed442580d728221314a669785182e302444881ff0cf504863a78077109601dc0909455089a1d3c40080d7192250441e584c50f22199c413412180ee11343a7878302d616cc20497931f9a048410b4783a8d251545868b6d10962e0a3a7c07728aa1e6c3f4470180ee21545e44475949a01da226c475089a15cc66f4475889a337c03b94550f362154a34911119c61f9423a8af5161a499c0b5861d2b72156c5bd4475889a338c03b885519be51543f291110f3630fc5e48aaf04be1874adc8474889b01dc4258077089a515464688550f36187470a87e528d22bac3808c18889b01dc400930301ae1132231d495127a31f203bc07708c62e04670874f1c364cbc7098783191e52bc9a78e192a6e0f0c1e68c1b110a36da3c1c783028a38623c1cb6d2a6e306a3a7c46300ee3384997943527a24f240a28e1315d6306c1e68c8f1c3205ac6db85d58fda2c52231c463198217546c2932f286a4f449e481451afe2fbc1e68c5d1b06226c6b445d588c601dc5a78cc10baa3174a579119269e360c6bf83cd04ce13343ef8d688bab4cbca9b81451afe2fbc5b68d8288c701dc1ac84110d7e2c8c2318b0d028a2e0ca9b8af5265e2dfc5b6889b170a43c45ac446380ee4f24a579119269e2e145c1953716fe0f3457a826516b2175439a949516f222245b58b7d0b82452a03bc00908c601dc6268ff7042a194e13b808b001254c499783cd2836210c3c2407780ee194c3a7820381c6228c10183348e9f194c23180a104ee4cbc3a784c527ea3f9a3a7d5411922022c5da9531265e0f346468719aa3e31b2329c46300ee022c00d8653114630fa231c08b08c62f24a32871919ca337c5b694e319c51c662b5807688eb156c66d446388c64cbca32808b183e550460e8c192a5a5e32231d4652a8209dc2318e1d265e3854a9586c088c70974a32807708ea386c3f2816b16da0f2cadc84631c2511d603b856b0fd6097423a870182d60f2cadc855d1c0911d6a32827716da226c23a8dba8d5f2f6c12e8d41254e05ac5b695b91a7634f231cc08b2a82187203bc63900ee1aac7fb8c3f28ca44649a781791c5d1aaeaa086ab27921cac357934f13820cd2357d3c900124d3caa0808b079a4cbc9f640778116002431c86532a821aac9e480e301b22f6c5158d431a724a9c395817101e2580c04680770f051aaeaa0808b176a321ca3281850e5619de0b880f08ca73fdc0718c3e8c73022ca3294e30c3b08040c285030c331cac0784503840205ac89d8c1288eb0f3420944738542231a0c0c4c50301118e2ad8e0688a71a2caaa444d89be50421decd311a290e9e7dd820722dd) (ReplayFast.packedGroup 6 0x15491881f329ea0f5417a93568ac7582471d449d88e617842ee85df0bb612747148e230ac6520a355c8092d3d18f6005863c8cbb08242db88fd116210ca240c68308e6120432e86ab1ce21abc36486cd089e00ac7638ecd08fe15742b3847d1caa13cc76588bf10462184ad685b51d7239fc32183491fae520c1198b668d9b11642b086ae8d9339c42b085db191a081c75f46af8cba177c2ed8e050bc2177c26b8dec8d5711c432e468fa506560a32ec481132611cc29b86411336000c9b98971072225dc3b894f50cb91206239868f0d0611942398481255e3b1a240c47309021a3e957899289031aac34786af09023952357c68f0066019425588bf104656cc74e46ab8d1e3b2c7728807122e193c9f18ecc8d1f4abc23944f39dca12ac72f41518e12054427946898ab64ef2341c0771cc919fe07481c7039e266233ac47f0b4d199623f8e4c8ca739dc04b8e848c5311f42d345e588fa3b2a081c10325cd13d62f085db1c4a13d471045b5865259122d3c077132d15b623f8e548ab74b0c7724525807e4c82255c5e10bbe399a23ac6df106111ce03b8eac886318ec3b6868e875f022c00d826b027d0e7e032839e872b166425891b486c3204c1b0409180560264048867a820333140a283af020221545f94101875e04046c7827b28a504069cb81b1075e20042398d9302022d442b08d8f198a1a2c5198d8709920e54413843088e70f0ca8683ae8863458c238847d08ca15e423f915d22d2457c2a387c51e850ebe6c88cc5075e54dc5f943af82022d446628d93265e363c266839527a24d3c6ca8b6d18c10e561e6951f1ad504fe0a080c3027d0a1e0178501171105762818c8682030404a71815d050e02841ca82cd2a610e56050946919e21fdc06f8ed3257610c2143d46502ba0a1ca71872b0e750a1e08094e3198a028495d953128d20b344e087f70c864c620aeccc5020309dc080828729b2057215ac1ef20650a1e0458ac70092013c09c415d8116304c2f28287014254c413b810102724be4a32808b059a0f741ca89b902ba13842328dc2850f11cca32872b0202022c0509531059a0f74143953f09510a1e13b810102720b34999808b075e0ea415a82b713320a1c3df80091de111cea32861888c75174332852487cb1efc13c43a582d601b21d1d46913050da6310906286b73e6c80390bc85ef5174b8284bb14da2cca14dc76d0c761c9ca86868e82ef006c0bb831e84f33ff481490311e2e18cc14d4217880a05cc03640bf817e0c02087d5af021e2b1a101c38901e1070e004909f064e46f2046c08d18d5024e3fb932301250496132825d191904862ae8db281270f641eb83cd0786024c0908b591b7236dc60081c31b6a4f240768c6d019a15ac09241c3899a5d5c4828903107e211c9e48c6d019a10145a64121a7920f5c0908af507b2306c1e6809300ee2ed407680cd080a04942b58c19099a4f647e085a10b4e138c60b85b50b162fbcb8994ec824b0f5c03b81850a063e02090c3cd07ae0f6404983c300ee064c0908b832792324407680cd02d63e040c2856b192205ac70c8e1529ee070a090c125079a0f5c1ec809302422e041018e130fda222c48293a50b42085c9e48c8e842f03342028629107a383c0f081e50b6a4d7c6ec420382422e041e683d707b2024c03b93c901da080c066816b09563e02090c1250241080e0928121191d0496131825d0d0504863f5873503260f341eb83d9012608dc09093c901da15ac1eb8077190e486c0c28a22824304943f5873503260f341eb83d901260f0c9e48121099a5f1c5864125879a0f5c1ec80932a3e048603b93c901da323493c9512812734fc68c8bdb1a822cec0c987350fd6098c11b8d390ad61b3203bc0090242024c03b81251a32085c69f847517b6080c0c983d92792350462687350fd6097444d82371a7a15ac69c42038012024c5ed8203042e34fc092812104f2313494988030ca634f4239941a84f3080c0498009042e34fc6a187e70d5e1872101c07707b20482092c077079a048203bc125024201dc3448700824b024c23a805f024201dc092867f17260aac3684125812600246a081250012024c23a8bdb00be048403b8e9f10661bfc68c8d3d098a0e920e0ce151fd636d208ec0150ad9024e09080771d3e50c423a809328d25194aa08c0b0382080c08e8e1b1c3a36ec44d82791c2d0476aa0946504061874605811d1b56118c6ed411daa8204746dc8a5b265e538208ec16b04ba0f2c3f28b6d292a04746da420398da324463e94951925070604981210402080c07186aa823b56e42ad8db2812701dc09094311d3e54dc0a2932f023a30646008c09183a302c9e48bb507f60794a748c1327a20da4015809305420b0c1d1832f11260b8c44f83e4823b01dca188121028a04740e0932f2a6e3a7c37182f706b62e046ec8db71c3220ec647435b824250ec03b42f7824201dc74f82f71b7236ec5b68c6c85ef4d1417b8ddb1c3a32446248a5a85ef048403b951f21fa131436491e68383048403b8e9f28aa4f246ec8db71c32525470d411da65e04840a2807728623a7c08e8e151b6a375c37194952792385a08ec1210dae19fc1e1932f028a01dca188e9f04ca1fbc239835b24e2530417184e314c62414481883f108e0bdc9e4811d2a3e2f74648411d96b236ac63681c1023a))) (q (ReplayFast.packedGroup 6 0x206a016c02d08be11944c9402d82860034239846512e22634016899b048a256c290854f0a120e2c4bf402d828611944c6800d12e2031423981d71342000c543895b0a222612006c14300fa00b409b800d12ee0e5c1c7899a805b04dc06284730a76025c14f93cb005a0342006c137000a00342328e731d820e3c75d4143800a19d472b8465131d04de23980c500a25af4b528adb0286397c72981371c9e394473088810dbe3f4a0a1c143047603142398adb00a25a941a482411d2209147474241800a090476c8465131909061228ea504823a52122c515250e2522120c631085e2b4492386df1539050e062847315b60144b5281430482091474e8e931d9a1b7c9244241800a3a2c744845d130108ee062847315b60144b528241001a08ec73b8e691cde39ac73c86310dbe491a120c47301a6266a11dc005001a39cc22e8e7082873b2c238898c826f031423980512d4a2b6c7278e531ca20bac730400d818a013c2398097053e022c09b813101c62ada001c631007210dc4568543116223f445a88611156237c06280c908e6000c3e685dd0476091c3e185df0bb643a4b228ea509da13ac00681430c0e571cb9385410cde080441a85b7064e3b1211bc04f02b24ffc3de80ea800b001411b8ea50b4e3bd423f8e5b0956201c48b8b8708fa3bca11bc245046e169c33a8e5509563b3440389171d3a2e1c2f24237848211cc290870f046e18c43278ee5100e245c23990d70e5908de23985210b4e031411b88bb100e231445596fb051611f474286531cee01440459568851711cc29085e10bba010cb4784330c02145c244847d018a0a2c77042418b4e11cc316863b0c86090440388ab2df624e4332428b869e3bea122c0c508e6014c0a8c53729dd0016002847308e214dcab3828b131e230c95f84aa800b001423981511ce214ec122415182a23c0447092bf000a0be2120c47f09e5054600284730a1e09141208ebf02a23abc388847307260e3c73f96a31d710546002815111c24afc17cc2f913250916002899309ca11040628365048a054447092bf05f312ac2b6424582ce11cc2ee85df0bb63abc40581572cf65824122954d0aea38ea145c473018a55fc4c286410bc24a3c4b7966912cd091606293cd04830314239969d1ce1001600285110a2a143c272824504820542122c44105f2091414584ab100e193c48b8e792b3239ba145c0c508e617842ee85df009e0c1c1b28eb30516202c0ab967b0d565824aa6810b1c450c1e062847312fe0c1c4c24245818a091402783d506ca089cb4f897e87ab11cc77d8eb30c7629ba17cc3d505f2031402381d508fe3b3c4bf43d5818a263c72583651cb90be623f899a800b00144558807046d00162ee85df048213b427580050c0610da120c8e1257e08de7728237095613cc23e898e846f11fc241898c818b169c11b85f705f21a0c240803f0bba176c1ea82410cba169c06284651ce5090606285a70482100c23e8e7688071a0c240803f0bba176c32e42f989020be428b83d588063b5c31482411df509163148e76848312043188683007e156c21a423787aa11cc3e5823b048a1f0c2ef85db0482381422485271d0e15a42b38c19046e3852224c5db0bbe38142f08def089e15a460c96091b6a11cc3e185330ace37ec58b8e148483176c1208c8c87ab090434185db00ee323417c82091d4d0be603b80c51cdd090606282310bba176c70684590b4e13642d0820109021a0c3e687c90bbe176c2e182411c0a01dc7098e17089e0be477186eb0c62122a17cc683090200fc2f085df0c6a4c84356848b11564f5c31e8ed08483170c2e084590b4e13642d08201018a1a0c240803f0bc2177c2ed84ad0b12090431a9321263622ac181880727ae002c2248e73251a3b52120c0c5090210bc00187cd0f921f0c2ed8e791db62a743448e371c721ba449687a4818b11cc12082f909ae03141ea8de50e1e4d842b4818487ab11cc120870f05f24d842b3872a84830be426b849d018a059c2d384730bc2176ca428def1bf609041ea87af0b3e09542328ccb09850f560b380c5093a135c2ed82f91bf609042f08def290a169c2eb846509a10906a0985db1bae1f24120823b0f8658d495b8e1707aa323226bc5dd0bb6383424ec5a70bc2177c26b85611bd903162d380c509ae031417c85e10bbe12740c285651bd9127623982f9018a4f242ba874127a903162f085db1bde521406285a708e617742ed84af096212b424e84f5252e58246e344f5a90a059c23987cb047609143e185db1b6a582495a85930b2a139c08a83c31c2a56dc60c449d8b4e12c42578473093a4a5c2c9859502ce11cc11d87c30bb6139c08a8e15162a306224ec5a7095a52140b3823b0f86176c24e85590e7a385458a8569183112762ed8167290a08ec3e181a318322c542b38e14880711942d343d58806348a062c5a708e6177c2ed828b10161c44b3d82f907aa179c34f8015018a12b426b96091c09031606284990d72510a1eac4730b4e202cb3d82f905ea00541ea871126c24a5c24e87cb0bc208ec12287c30bb6159c2b485611c5a308c11b84f4893b11cc40587110b4e59ec17c82f5002a0f549b0874902ae12bc2b38ab30fee1caa1eac5dd0bbe176caa6849d095a135c2b142f98a7611ca17ac71105f107ceb3d871110160a2c32193cb053e) (q (ReplayFast.packedGroup 6 0x36342e99254805f014c0a8847708be00ac0b0932f00ea035c322847105862bf44ca929f06061eec01793712bd203a467b8a4f0cb2029c529823b246e49148a291a724a6012c889402f80a6035c03a864502c24a7c9b982c3151e00ac22f80dd005a5e8403d802f04da518206bc0d70a72014c0ed80e908ee058403a815104da5e8420682db005608b454d81f1277e172206bc05303b603ac07480d708ee058403a932f24d6183c308821505b600ac197840d2f420b942bc867b15620ab4ad3421585b6086c11081d7158e0cbc2bc83450635076e06b847702c202e405d80b703b611bc197826d01d9035e23b816100ea4cbc06b8b57017a02ec05c8025003a151c23b82db0056014c0a8845f0aba49ac23886f30c1e08ec16083130b065b7c02f87db2d7e0374a0485ab24a9035e2ae805308ee058403a932f02a2117c93584710ace183c3088b5701ae03ac07482db157a00ac19780710f4e0ab4797826d1551035e37d80eb060603a49e4854705b600ac975849929fa085414c80d7025218a42c14215856258242c9828680eb4cbc0b0802b00a611dc22f884d0a6211c493592ad05b6183c3088075042a0b5407480eb005e069c9e48225043e0cbc07385cd05e20d1428084d10582122484342d58a8e0b6c03a802b004a02ec05e865904760c4c2c18655281a017c60782d4842b085401280b9017a02dc9ae884901ce076c21f421585b601d40749241044a08548f882c107a615e210ac0e901d60cbc10f82db068a076c10a857888df266421fcc0f08dd0bc661c82590f2e2ad20b0d33700a6054423b847102c2075c2ba86fb1fda2da20b0d3370bbe0584172c777252504260158999187200bc197807b0212569a0b0c2f124d6184c99b85df05ca11c4029815108ee117c997929304da15e43e9855902c255a437d93c9005608b42e6843f0c7a2da20b0c1612fd90bc699b85df08e200ac029815108be14e42989455252609b43ea9461177e0bc45b442e5a66e177c17285390a625e82172d3370bbe073412b824d08e200ac029815108ee117c935860f0c261becba5865305ca12f405e84f5034a5cd225ec257097a4cbc8458b688ca7073412b824d158e5e8231ed08b097619643ed961d02c61722316c9872f3a3fb2314cb850c07386c2668e168c030e4c07840cf823e033a2f3d54d2b361dcc2cc45e5865208122f0c3b52409177e029868c8bbb4bac2e08989139a076225bd4fd1a05012e34a84b6808f011c02583348bb718dc19486848b8b174c7cc8d44848f21fc12345c3ab9a58622dbc077204513e627c97128b4f26c4abc81bc8b3f00fc01c80451e0915b63fe97d085e31a6c8454205823e18dc178895910be002c10244c989be15e220bc7af0f621f820bfc26b28c200ac773823102fe220a1f8c5330a89097612e83cb2ce50e763458b8d15f21dd2092c4d9283d03ee61f932f07e251a407d8c890ada54dc5da839d0e66323409294cb25763f9a1f8c0fb191215b4a9b8bb5073a1ccc586826307e2323c400868b082e31b447f8c8d299628cc11d4417961a0fc4647868b100215b4a9b8bb514663574646823b2a3d0fc62b69537176a098c07d8c89073a1ccc9978c8d099a532a1cec56d073a0f2c5da439daa6e30fa07dc56d0ac232343f6839d161a0fc44008c3f2a6e2ed45198c850992445c48093010e3201dc1e68e9f0d3203ec62e43f187e215a45da43f1991e30fc2b68561191a0e7458684cd2eae2404980871900ee0f3474f8699295a317213dc27b0126105a1cec39d28d215847f384c507e10e762b08c8d073a30fc0458bb50ada2d5438c439d81162ed42b680770ac232341ce9469191e1fac050874d0faa1fdcb038c850d7a1bc461f86672a3e0f2c63683cd16ae4ad452b916c873b022c5da856d126a2424bab839c8adb15b41288c908adb32441ec8c3e8397016c0e581848acb015491893c90311158e2cd886f293e27822add3c70c761fcc932454190961504a8644a9895227b22a0d4690ff21a1c37c856f09be1dc4a2a84f310ce175cba9452780ee4b82006c0b7001a2b3227ec4fd0e51144e3f089e1166513d605e8c972b4913ce027867f1b8113b601b8bf689d7039402d44d795061712091d24b02463e1a255c9e114c25b645868ff116fd127600491dc89170c0c5a99331129d1226012836f0601072e08a81cb00b5120629b872c88e7233c850445d8a7615e222cc02b136d1126a7780172b9510ce7fe9033064e01b2201d15721420e2c819400380061eca1eac00311dd0e5e001893686d7000ca91434f800659d2183c0032abd0926001824885f3000c40a42eb8006213a145c0030f9d091e0018956848b000c48942418006215a09dd163205604ec7a69193256655ba11dc4c506d5073e0e78d012125073e0228041204d05960eb8164837b06f484690211ff900b693f802d0819071e6168f6682cb07541704105a7a604120a1c4651fd104de34587a8825f102c3d440e18a2640b47d740c5825e0b6c0b282de805b038404b400d838e073c565400582fa5002001c629000a00b44a9800308e23b1a001c00d000a00b47408ed912a6050c0628137047639cc027836503ae3b5c19c80030a223b5211dc00d000a00b474083931d8104de002802d1d760034002802d1d020e34760402d801a00b4232897112ee0e341cb40d18a42) (ReplayFast.packedGroup 6 0x66238801881af488c70f40198dca04b423b802f08be11e42b785670ae6035c9f483af2c022e4498b87dd0faa1dec32081510892005400c8b3313ae44fc2b143afa8d255046c640d781ae15cc096939d1fd90e2e5ac8db5099a36da1c2c3e701f50dd603b82e587ce0b9213ac23104e901ae03b805700d64dca1b9c6412ce10da60508b0a8697233c8c5434588fe015a19dd0a32382463c53c8fc8867358648c54323a2d63d0c8ae916106431a541fb431b80aa013c19a42d5aa3e341a0fdc04f051207ec982979683f74a640c2969f03f617fc9d342c78cf23ba215ec4af0a250ac60158658855b167cab58f2d00663e52135c08b030a09ac563403b9f0a3e5401d9000850f01dc7a1428581f60614281806c84eb09d407d414f829e2352138d2d708fe3772121c6410901082e3b0871e83e71f546ad41c3a66659644e041898c36184c15e8ca482cb00240e1917a82c700ac37b873682ab13140354153897619640ab9080827701dc8bd412d80ee015a041c303214a0c3a03cc64f0dba2b7a02bc20b02c64e3409680830a3a40ac02b815300f2458c14385090a9e464c2a38f4d036e00d40aa88190276201c16392d921e501e69c6805702a60b448d4807915fa04b2041c12d04162bf410580832056015c0a98f4d230a422403c91a9058e0b448799163036e5542041c05702a606240b1816505c2020c8d64163825a148c06891ac8267015419c40d182b21c3c2b2405782c640ac0f980d100ae04b429181590266458c8d6852b0ad2285c0c1413382c604cc81540d1826603420f9c1632056062623b812d0a4606248d6416393b604b48d685210e1e0d2432193370e5a1db4068412d82c6143c0a991ad0a6e082c03c91a90eda04b40f9846b0aba15ac2b88f4d0a7640ac8b181b7234a052401a8bd1179a2f2c0aa8733103e3dec41b826102e907ce0a98f4d02c646b429d902b025a458c0db850f0a6e082c03c91a9230a0b1c0f9412d82c6054c8d68537041601e48d482d10259082e0b191ad0a764e320b1c163235907ceaa890f2825b034c815864311ae0ac4096416382c640ac957818981a603443b680d301dd03460a991a900f203420b1c1630eda55d438882d482c7059c0a991a902c601e49c641638c824dcc0b39099174a0e2c8b1967122a505561568f4c82a705540ee801b059e054a0aad16302aa40ac14380d1235a090cab1415583aa46b429d8083269e06120a9c4791c664bc2068d16321320e348ba4079a30a3d34068894900f222bc49281532056461431891ad02aa14cc8ba91a7041604b4b2c8adb23560c0c89287a31c5505568d686432ce20b520a9c0d100f204ce06991ac81a3199c242918501a240ac8d680550a1e0a149e589a10c8607cc0c38863234a034c012801f02aa054c7b3851105be563c8d38133279254543d893a903a20d2a099ca730e561c342b3912d09cd03463338485230a14548d691a5069203448b18163050d01e68b1807904e240aa03cc667090a458c7a6918512924c44879866300f222ac46f828500aa46b414f89a10c8614ec8d281f310c6454c27795fd0a8e15ec0c3802502a6257c19d813305e6126a0c3c53b0312061c189d3c926850bc629f8948825b04b40b382e5846203ea096c643025a0b568a9838922e90ac67e0820722e90ab6ada9192853301940114287870a454a121c2cf028a090a138c38f22e9090e8d693d114ad08ee0509374843f075c1914215890a04ccac741db832e45220ecc38f01e10586019862f04e103be9e8872a81b70114996404180860104b95406b80d6035e23b86fa80d714c428f853708be15ac029802b211610f421d94fd00d612dc2f39291097619648a18375210101ae035802f066501ae22f80530ad6422c0178243129e109a029c02f08f20502025c231005f11e401788330096014c017884d269e177a029c47708e21bec238804b005600bc23b806b26e2035c170805281af117c36580bd151e19149b98afd157e1774206836880a7012c03593712792117c23886cb00a605447f69255251216a428f85390b361f6c35080d680d7012c015802f00a603bc0b080db0a3e36fc309806b12224fac67b406b80a601ac28540db8b2e117c238804b0c5a014c0a892550b524f2406d416181de11c4025802b005e11dc029845f05c20b7c3228afd0b2e058484593c122862af405b837282c300bc23b82e100a6054416f847124aa1eec3308a5281df1f44017841481b700ac0298cf7149e1eec2d440d783b24dc2025c02f00a611c4594804b151e213419080d701b607b206bc05304ee03ba025d46508ee014c0a8866d28d2012c03b81ef2381012e23b805302a219b4238804b28d2035c081c1031b19035e071847700a6054433684710096035c21d92890bae495206bc47700a60544336890f0096117c9358dbf0a62035c03ac5a924a9012e419802fa65e014c0a8802f01be4cdc025853100ea175c11380eb80ee26c203ad465005d012e017946508e201d4025805302a200bc06f845f1652243c06b851f28d21d0c6b189c681af166c2cc87db017a508455f40758096014c0a8802f01be038c06c81f500ee11c459483af24761e148da91a70a3e4a22025d32f08e200bca32845f005e20e4029815101be51a46c6804b01c601dc0f791aa8097117c017883900a6054406f94690b52))))) (q (q (q (ReplayFast.packedGroup 6 0xdc4589418988ee01ee2be81d90312515403b946901da01ec2a293790511062603b847d0e3a11dc0c441d98606251c5a981d906ba5a4a0ecc47d0d86242a0c4c7f3279201eca34802b0d161dbc90e847d16321bf4968855b0f121c4442a841903e60f741269661031101ee03d87f30afe034c0ec863b0ede08f4a7a81bc83b31d1c5b2857d060600c43f993c90f3600ac31d833303b21bd438581df0cae18ac348895d01f60e9c81341dfa79200ac3c483ef07090766507801500561dbc52494730ab62d84388971280f71dbc395807b0e8e14cc172407b81a601ea0d4c57106bd069e0ab8887185d05fe14e801326f905ee97e8a3082f30764784410faeee34e2084c26d03ea23cc006822c81c72504a4e8340811b0dc461982c680eb4d742848fa680e700bc242400d844e221c006807500e602343ff85790ef201c2046c541099101ce039800d110e01d4a0c4073809e01d40158227043608843bb87710ece274c0398077011a270c0bd813102b2178c244408d80e601d4027826a80e70f642b9821b04421dc43bc8097011a00bc32380dd13a61d9c3bb804f00ea4c140068227110e0f0c08480730b5e2b1c0718be3236a339c087821f27621e62071c02b08a212d4840810d12a2126c0714109811a003444380750ef2086c1108a99005e121427180dd0ee2274c3b38777009e4c1411383c30b5e2b1cad78395021a038c0fd831e81c700ac7f190c711410236443800480eb02340be853928aa088411394610056086c06e89bb12c64e0c04b853b0a46013c2b5856f00ea0b6c20c847d0faa2efc06cd08b025901d6a2a8221044e5184015821b01ba26ec9949383110e013c1ee81a5079246d4521908b13a6089c03a408d8a7600ac113821b110e038c0bf80d9011a2b8c0d480df0ade0f72006c55d01a600ac00680d9011a037c0bc40718a821bea006c04f00e2088400684190fa6221c01581a70b5e2d9c087407180e2088402784190faa5a52038c0e3012e013c2ae9305065e157407180970056281c06e82270436088402781fb0832077c3e987d127d601c40ac854f046e142c4dd8621021101c62b380e3012e088410d802b140e096406e8887009e44d45b3855900e211acb1c82db07b9057ea88938f0be101ee0de8a3f136100b6189934f07ae01ec1e7826928a6221c2ba808b02be138c0fc8285005a44e425888d70ae2184c9e48d50850b4d3c1e7888704d212ec3c7939483f300044438077039b080c8bf415fa69e0f5c03d83cf110e09a42ba808b0ae2057c11893c90615057ea29832d11ae106430987d102be3fb46c5407ba69e077444384b708e213ac2328571039a0f3c1eb826928a615d4045802b09c607e412c84bb0cf607d42e4807b050a118415d41f9896e09a4a29808b0aea138c9a781dd110e11c42758571079e00ac206810b09624f249a185cd0b9207e451c44b7896e4d3c04582690aea514c1eb8fec89772a6c9ca44b7a792221c9a18b6889372c1495b44898b32168c8dd4457ab5a4d6cae740458072011479442898f760a2214bd765052d0a260948d42847b00ac11e420b8512082a200c4090bf10c4638a85e083bf0c449a941ab8356115a0cfc19f03bd0c6601c966a804f009c20041d983b223a215cc60f057100ee18c803a89030114276445b8c7e116a12bc52104ad008600f802081a314bc068446f878a0162224c76b0c55097e00480cd04be4bba21fcb3105c110ee3189640862b18c42ec40d5862a0352200c01d08010fbe31d875c845f09dc117439d9e1634aa18fc02b15cd0ae630d8fa484af095c1f7428ba5fe1d420b7c16f1a810a169e982b9298108fe51a9437047e286c481423d90ce1c847af4177a69e022c0718176842316c4108823d0bdd04de538831b0b59016609b8c1f00b2306c1428bdb0d5a01dc203917c850b04dc60f828b01f64cbc60c82852a62538c1e1978d18390a2e142813701c64d3c05088a30c4a0c7a142c28b265e306457a80590606306c4d589af28620a12145d32f00b2433460c8137183e3024bc280fb04da2f249a781372a5e0f34605428583b62fba09bd46500b204dc0dd90cc826f06ec57a81371792016403b8c192792015c07d84e3050a2fbc74f8a6524120a2c5ed809301da4eda145cbc91d3e30049e480fb0fee01dca508c0915723e7a142d3c901f62f2457a8059183604dc60e87eb00ee104435f8285264e4f4412583cd18021cd4145932b05c60ccc9ab95e918120ddc7cf428b90fa21ec484828b264a1df436a428595ea016460d858b17b504de0a28bc880b310ec40089ad28a6515412580fb00b20fec2028c0917b61e543c697130b7a1cdc3888137066a190c4db875d13bd04dea29824b0876515407d805907f630249ab82e3080a2f6ca188bef0b7a5c4c9978c192a1a51a457a8077019257a44178b9d18221b1c27c4059a8aa10ec3cd94690dae01dc21f830322fa1ad449388b300b20cd410790911b82177c7a2803700da45bc89d843880b301dc8be9469050a143c02c916f08724ce40218fb9012e01b202cd33700b20e7429e8136887f03ec57a807717b603b4a5b443b983e01dca86932f28aa306407d950b081245e42eb843b0ade307221dc3c32f190f9e03b83af88e2015a0a8c47700a711e402984710df601dc02b806b05c220cc7f6406b88e201aa029c47100a5) (q (ReplayFast.packedGroup 6 0x4b0402b849f02221b5cade41d98a6e0dca09fc533027e25520bfc2c302fd06467db915d007e06420e1d1b723123d3c01c919506aa46220c8d15f22d20d548ae418f8aee121400d93f7090a02842b9812d2116121400d8445090a006c260824f2a5d05de5b981eb173504e60c78191102104c69e893270666093c197835100a25a9443341218e6a091207fc05d025903f6050805d0281037e03b80591e8a06dc8ad40bf8ba6294c03b91788117125424b861126a10176a71827709c20284045805d2e8a04e407e80ff08264c9c20c83c30fa201640908335017e0fcc0ec8a570452037c07d8ce50d82337a090c12104ee4c9c20980a100ba2d6cba285e925b604e4a71847d09c21314045813101be0f344ba95b12836190cbef848a8243022c02c807704ee4c9c20980a100ba2d6cba285e929c611f423884e1098a51a408881c302ee04c40b7931b059a0f34a8f812082ef09dc20c87d1264e028402e813901fe03f45ad97450bd24b6c27083330d7202fc1f981d9045230a41ba40bf80ba0ccc13b93270826028496d8b5b29c6138426280bf2b62037c0bb9220838746347a991bd233201941de412194aa0482098c08b00b201dca348ce119be07bc2338cd680bb04c413b841300ba0034117405d80ee09dc209802b026211c4050808b022209c40ad81c316ba1aec02e827b155e037c1e68b9c84f740cc78b8af7204d070e098827704e2056c03b84190fa64c9c209808b28d2070c4d88b9d2d621c441e683ab056a0ecc557427180ee09dc2098271038606f2138c07704ee4c9c209813129c611f423884e101421314045811116ba03ec30e850f04d60cb430a922116e20b0c5dc426b80ee06f2134c09501bd016e18d805a84bb32e43568cfe847f01640b580fa8307060c623939f0af108ae0178334843718bc432871683cf51143f041e18d46139caf941d9863630b20ddc3d9079a0f5c5f441af81ee0d6443a41798ada18fc22d857d253e513420a8413022e005400b87d30fa2092c12683bf02f25bc418682fc82f30fd41bb817882c7171c0d7413f8f624a52020c0412001041e7d185792be60bea04ac1070eda0254a3281ba812b041c04a823f090611f43b6863b28ca09dc95d93f91652243c09f8c950f0a4eec394872b09fa189c4dc410782c64d0c3b68095020e058c0dd868b047e11f4235908b29fa086c31d867d0cce01640ec872b04da422ca7e821b082253dc3ac8943121224ec62a8fa3005614cc2ae853b043e09a450881950e66180c13180f704920784234822b0efe56c497589fd0481076602c8411037653dc3ac89431212422c7d1802b01f644fc575872b0aba087c13481950c0603dc1fc824903c2079c2348e0c837715ac39541638376041c04a868b047e1db433394f70eb2250c42093d107ae0f349e48059071603ec0c9825c820f25e41e18833268601643b680950d1608fc1e594f6812b09ac04a8cf104e20764135823f08fa058c3fb802b08d611f4218908b0572041c17b427183b211f4a4741d9812a0762135c09504e209aa0ecd50d03b109c62b5829a84d70254a868095047e54c47f6426996f62dfc1348733095659b2134cb8516fe29843e340958eda0234069823f03b20dd4218865703b21db431d92d508fa02549dc856b28ca29b43fb908b142a1b3a11fc07708fa015a06cc4e301b108de9e982c0844f221c9b242098ca2272a0cfc209204d06263cd8618830310241d2415d866a062204cc88704d2067c509809913b9030e0618cd902ba2de405094650599057666c80c3079a36c41ec8dff0e6a0f5c02c83c30222098c0ae945522322a24a658dfa82bb030c66c83d700b20f346d883d91bfe057499785d51bf5030e0618cd927a24d3c4198e0101ae175c07d8dfb2a1a37f431c8b79264a06044808101113a3a7ca188db11b3e374a0c0c6bf00ee459c9929655099a03dc480866707ce21d498087d714ce0d0a087c44f00e5030e66c810f1bfa089c26280c3265e51c47b9410f8186089c26286d71512043c07682d700ee523c2ba93a902ba3e02087c0c3044e1b5c54480770ae64f24087872b2381030e11384c51a7233640618181044f34e411b8dfd047e03ec1358dfb0c2e3804a3282371bfa34e411f80fb04d637ec30b8e01044e336403b80ed05ae024c7db426b8ae608dc66c827b047e03ec11b822719b2043c30e872b07ae47aa11fc23f046e34e49e4810f1c021cac2039212847f09b4a978cd8846f5154a34822701da0b5c66c8077265e55646fd80591f6e0f641e68dff2a3e36c2113ccd900ee0f0c11b8dfd28d21a2c0a88a3d00ae089c0768fc51f76119421d864f1f7908de11b953719b108de1e18d39046e2de411f8dff04d611bc6d8426b99b23a7c08085730b1637ea11fc3cb00b108de02c86d719b201dca3292bb1066043c6f584671bf5089ea348a4105ad08864009276843f381c5bd84cd1c09086e6bf8d81099a2d3a038c21b19c24cbc3b887790f5215bc3bc84a900e21d0c37d83790bae09c210dd45519c107ee3c083fd29a907e62d2925083eb16cc11f41df98de3d420ecc5330129030e06185b8811b215423e81d903120cbc32a833506ba00ac34583dd10021064485824b16c202344d341d986ba1a2c507863f243a005423e81890d0e1a2c42a8e4706660f7440084191216092c3618b6108b2) (ReplayFast.packedGroup 6 0x1f4500422f805a274210ec37701fe015a10dc6212b621432090c40f0241081626697a7144d04ae266812a83e712bc25940cd81f63504066827483cf1b4c4b9413188da11fca7e40dba0ce036c818411181d20144197410f882203dc175408d96ce15e2026c7790119012e2c48e6315b218842a996c32dd648fc10e811511190066320802f02aa11dc22f804d045e00645d4804b1f363f94788839f1f89012e957802f02aa11dc22f8641009a08bc00c810f1e0613140258111093a3c34b148f0482232ea40888f9713f63e42088c6dd0f36251cb22944b0435043e7ce8f8b07263f6a00cc64102aa013495780190222082c792810f040e03ea088c131003208bc22f8155255e047c088826f064a07141c99056826300641178477255e04ec83c839321c10066117864102aa013423b802f255e0064a8d810f01f60d6c1028f228033131402586dd0032047c097810280330064117864102aa0134957820b021e03ec1038f15070e53d478c4111ad3a4abc088900901f6043e26293c90095036e7c78056818b5c141ed404181b61204020408f898a043c1bb40478262011c0288adb27920c7c212404782621e3404a806f2792102c18f830d01da011c177832f03ce0b6c20c83f3210e09540f9808f0fea10ec06241f38f1a0fcc12982db065e1f74b828ca7052a2d9a0f3c06f02624f2407682ef063e079c63b8ce12e0a168461983030816011c1f4830d01920f0c4159327286a4cbc5ce825b06ea1cfc67184f703e60e941d1879110a21b7c17b943f187907ce04a83c310d63274254827883cf4f24186813129fe20ac20b83ad173904c6098844527920c34b31831f012a01bc3fb9327286a09340f383d9079a07cc0288a8105860a4c07480bd05561f743b1886b06921562155c2ab0fb21a9c1ca42ab87361f820f9c20f0caa0cbc1f582da83cf1124b7b8655065e07cc0f341318ad211149e4813115a64c9c127834d061a598c1f4826a826311149e4830d2cc601bc3a49639035a0aac15b84490ad24cbc3fb92f5264e04c432a824f05e60d1c1c28a6d018a565438981f7102d11260289560888b4f24076443b889e130a218c0bd217656c497b44279ef23ff220cd275263d1026239918c86ab17dc07f407380e6136426f835507e2175a154cf17201a0aa48184355881202e41aa85c501fd017602e96ee88170174346440980ba308210fc05d043d041e02e973a805700ac08343f9805611220a9c02b02a50af601582bc87df01742ef43e980ba13ca1f3c02b26510f6e0158462800b0174002420f80ba083a1e7c05d0e89030601580c082fb01740be409780ba025a1e4c05d24150efe02e8680856700ac15943b3805624421d5c05d084d0e9e015855e874b01745e743a380ba2cb2085c02b02150e6e0158454872b00ac1f4438b80ba495a1c2c02b24510de602e94a886ef0174845437580ba3fb21b9c05d19910d7e02e95c486bb0174251435580ba4dc20fec02b03f907c601581f086a30174945431f80ba33da18ec02b13990c4e02e94d0861b0174af4430b80ba53da119c02b0465069601581a4833b00ac0ce40e980ba03a2076c05d01d90bee02e8b2285ef017458142d780ba2cfa166c05d16910b1e02e8b44858301745a342bb80ba2cda15cc05d16710ad602e8b74853b017459a429780ba2d3a13ac05d170509a602e8aec841b01745bd41eb80ba2d0a0b6c05d1681042602e8af2820701745c040ff80ba138a07ec05d1675036602e8b84818b017406c40a18b82042202ed531014203fc13480fd03d6017497d83cd0b72563c06240ffa65e03fc050805d28d2040a0a8c0c7052d012e00c929502a2012c07d853701864dcc0178095255e083413a816d07b6016213ac275053a523c06b429da0e63e24109900480331dc400c404ba55e012a14dd5190b390a5e3c9929082eb010c0ba883711624ef421c91bc850b015413b427b815e560c1008695115622bc9648925091e5bfc2bd968284ef221c76740678736019c16e426f842611e47b2811f04de071422f91fa84df032411ec28d128d082e03b8f4480e31b5c038412fa7a204bc037802b012a236c137945528a64cbc1258f99171a0cd419987370d8e1b14361823d0c86082c31594f50e1e41c4424426f84de04bc04a88db00de2e344a38643253e00544be894e84df04bc3b8812f012a2154658932f079a1bec262941a80df09bc04a806e84df102c037c7a9074609ec9fb8b8d1b9e1b142298789279251a467b95e91f3235743f993b304ee00ac91485cf04de0a4c14889df0e1e01ba137d469041e1954197826f27860c04b588be084f751a406482770b421fcc9d992770df6131426f807719be489c59142778f765c1404a8b8c84e34284a4091c0845f05549b941eb814201740394177a13e41fc85090930dba59aa0a0c4e70a66163a088c111005e3e4a088c45f08ee11e4795813b216a42fc7019090811701dc4e4813b1e8a5bd445a88610b6a4244161808b060652048bf408b9e8a04ecb7a88b510c216d4848817f229e0b0c45789251156237c40385a1007e0324088848703d6022c02b84fb0df60d8c0a08a8d062a0c740bb8691093e0a5a045c08b093e12b4b0c917083d715ec2c491772bfa145403680d322fd04467a2813b2dea22d44578925105a22ac964803f0c5e45cc504961b2c46))) (q (ReplayFast.packedGroup 6 0xa3404a82e119c208f432d8a79006e37cc42d854310ba249442f882110b24b2429d80950c6e462c36c806923061a542ed82190b1a1adc10087d70af61e6cb8d4069812a462c8ae8e9b098a121c0348465230101a6403827d00ca55c4ada9619038a06540dc80f9029e01a203dc04d047a196c01b8637051a3c1c7e4809501a63f14170828f19c21b7402b84712b3a3eea024c04d0bee119407f9181093e11f419c4037803602c403990a1003600dc7a980492382034c03d4073803600dc7a9807303aa08ea039c0371ea611e400d80971f8e463401f90f903aa120c8de82090e9a14a48e0403780364704957803700364704321809b0e9a01ccac980bf01dd01ce05590f9003600dc04b8fc7237a463469880732ee502fe00d80b18a76470204dd1c1015646f404d918d006e5bd445685432ada466400d80971f8e0a7c181833f08ca135a04dc01b255e470201bc01b214202fc8b5809b006e43e406b8383034e455a04dc0b10136466422f89470811026e05f916b01564704850863300ca044c296918c806f01f405580bf05c202c48508633006e46f467181252332193c04d89cb09ae11c48c6412580fa02ac05f82e1157621da089d2af0035035e8c680b11f8e02ac85091bd00e6391205fc01b01a64702058c02f00ff006c02790a108120c0c033817d00f745ac13b8ae880cf00340278097060654945a9401b817e47040898d3100364634819968f116a208c45592a301ae107c03383c31ea600d47558125214201ec87c827f00c6082418c96112d0201cc04387eb07321cd419b80f71f8e06cc0da812f0eae2a044028943225202c4124407b80ce049485081131a62006c8c690332d1e22d4416882301ae3d4c01a817f05865a9c8ab82711f8e135c1418147060601ec043800b1c7a45f203dc8ab100e035c089918d083e40cc00d8f53006a01fc70488052252119403d414994ea584206bd0330292035c850414980ce40cc0a4817f22ae0e248be4149822634c400d918d1ea65dcc87c411380ce044c23d91c0825f05240a391b325ba455a089c067080607648e04067a06645ac1c7917c8037044c00d847900ce4284092c0d72065044e81981dd22d6470408983912141044e051956280cf46348198483237a34c416782c522d643e4236919900ce21a4459811280cf194402180670b0a455c1cc92dd2366145421b88ad0a860f1c9a54113a31a40cc02191c1012a46f4698843481af0e4c8be40bfa37a02ae04a91c080f702bc8d08305233101ce32881130236047c019806304fe3aac698918d083e272c49c966b00461fac45592a32c220a9c0c994e5125e24d444a82491bea053405540718ad2141a037c70b12aa0d1c918404d9b2e02fc03887f92a1a1de49d9877101ae01bc658804d01ae01cca3f8d0880e701344a3407180de543403d806f0df6035c658807109be337a038c0d719c60bec37d84c517e2200448393b304424a6c1559293071501be181950d025e2154a2a80fb00e21874037847100e501be28780772a1a01bc02686d70a8a0254bda819f024a36f40ae8fbf00663d2a092c04d024a3eea0aec50f00ee01bc06b86d72bce3d2c0ae8cde833f543404a97b51f3201bc17785212372165c528415d8a1e01dca86806f0dae2b1465085b305de4672092c54505de034c0cf918880e3215406b807080df0494037407382aa04b2037d50d28aa215435c8073009a0cc4037815d14ba4e8c62680d700ee01341e78a2317850576026815d112101ce06b86b900e6378205fc4772c5d01ce026833280df01bc026894e80df049435c404d809a11fc37d8483009b543402680d72a1a1bec23284df00de514ca2a824b11223e640398dcf0b3a400c05f41c3840600020cec22701ba03940ce40d7aa1a070c9fb825500de1a2c7cc80d712f60cb4028937328aa0c7c074825901720fd426f81fd07662dc405f40d79b2e09540e1806f27ee1a2c26f846528aa035c07683ef00e60c0c29341c39b2e0954017950d05de51541b5950d27ee0954037868b1f321b5c09284df08ca151429080fb03862944218859686d74fdc12a85411315095634588db27ee11c4092825506d61ae434595551002556444890d314ba0ccc00a82552a1a01dc94f86430a8a2b3482e80c286d7365c345889124f610fa12ad3f708ca04bc36b868b00ee365ca868d5d1f3251541b5836d049609542a2855d05de0ffc58e81c286db175c06b81c286d73c4c2ce8a53038507f62eb85d30a8a07f414d42ed859e4d5212cc0bd01d1060e12884150fa6060a0f4c2e111990796b6190df0aae096202dc4ff052210f402d413980b2020635f80f70822099c8a3812b0b161f04a4982051202243403f808126024cac4a08697015a04e4071c1e901c628ba09cc36b05f2584409c886881c703dc07141e380c60bb2071c1e503c6038a176c697015a00cc04387b710322074436860d01aa0db41764387852249f4074435b81e604aa1a6c3ab024a1e121a3d3c9064a1fc42b7857313dd0c963b8825085ef065c2f94075a6c201d20afc7ed02bd0bbe29883f08313143c0c44005910e0012175c00d07d1095e1268256857b10bc1de41db8b16076a15bc03907a90aae03b8cc2842309841084295857a22a213ad26f0fc1066e23a819a819f00cc067426f8c06036212dc0090865024e097809284a7) (q (ReplayFast.packedGroup 6 0x13498d4147809a0c2a09cc04d267504be0268c0c824b01345fc4117809a3662089c04d180904460268da48207013408140ff809a3192079c04d1add03be0268d8081cf013470340df809a369a049c0ef2792039c06f80ed012a251c658809305b1037e02685f701fe039ca6080ef2792037c20b8335065e0c34843842327a103be026835501de0c942998a7c81df190c9e487b101be1c2c7d484910bee5ab2073c0df082e317c07340e982220cca073c0df082e039c1d893d081cf013406f87b10f5e283419280e901fe12b49e480f31da6255458f80e714b2083c19a831f008e5a5a073c04d01d203fc25680df0f5e0c943d88b1f0ad2105c3858a0d290612c49e480f301de2554b6183112af22e74b6d9467128e11fc9e8807701cd03be077908681e70c943d88ed312aa1ebc506841716a60cbc9e894350786034c1d8936b00ee0f92077c3b5160d03a6192948301be105c3d896c30f5e28342dd85fb252212540f28add076e08da06fc04d095e037c2c040e7809a034c04a83c301fe12b413c85330f7d03163fb80c481bf16ec07f40dd8e460a3c42c92a32aba0b6c9b78f4721de1d540a4842a81b34c2484a40b9804e22da05ac479016a0a3417080b901b200bc7e240d988e2134c17d40b9809a02d414682e119c20ebc05bc6dd006d02d6059847100ae02d401b86dd08f207a205ad09f01674dcc0aa83ae815701dc054c0ab1361027601e90a2811701dc175800e80bb0bac4d84051a69e03b2021c04d1a7e34f468580fd145204e2018c077009a4f441e187bb00ba219c04e834727923f2406694352c261fdc3da8031189a34fc69e87eb00860fec69440438b42161c02c4031806e251c4a7832b116e15f4713916f01165cba007c9b1016a463c01891bf0c6203c4021841f1e7e00048bf817f06ce00dc87d827f001e009c028977906e63d548d18063114a0af401188ab04c605a40b8880501660ada007c037237e03c48c780430ca218c47e485250656081c3b28209115622bc9eb86d925460354005800f014e02bc05496d122560b748d183410d4a27ac43c939302e900c64d880b700623cfa05bc0b50c7e4f6c05b818b0606235c7e48f55231e03c429288b5105a45fc103847d2c4a015a05bc2d11e7d02d623b89b1237e03c423c88b71eaa009c01a847100ae094c01b84430dba445422f919a811f009c1974017811e013c00b80270fee02d443385c92c262aaa05ac08f004e013c3fb80170a665c14a7f8aab04d502c63c585bf0e6d023e9e4840b004f023c02880272ac20cb49e4831f084a01dc186809711ae184c1be8000804f4cbc0268051004e023c03b82932792096407480b7016a015c1bb80b1102d02d602680512792096407480b701fe0f24058c80d0639023e03b808e813701341e4408f81360cb402880b5011e0c340748b7101720e1cb7692cc811f013404b8027013602d4997808f005e0cb402880dd2a6e05140f692930cc209b402c83c3141e0f343f187d10faa1574058840d01de0f22058c097265e38c40e080510b82036405892eb2b62000206cc04d2a0e1314a14932f01fe11942d0850f0192130c07985330bda2ecc06c940501cd02d60478037005e026c013850f065a025c036911f22de010c21c88ab100e4b242b5804d00da03fc24f80b522e612b48b8966f21da0b0c162857101bd03be116821b0bf9039e01b87a3231214cc8c7408f80a2039c12c8057006e00bc19680970606023c036911f22de1a5c0218315022604ea073c057006e00bc04d8293004e143c1968051012e0c0c073830d01d202e4077806d22de45cc02195e709f6044e50780951e7d03be0268b71265e4b3430a944306ee0dc415940e781ce023e0268057006e00bc04d802700a24d3c1e18a0f059e15ac137808f043e1e842b8856f090a016418584410a99039e01b802f0136009c2878051012e0c0c036916f22e6010caf384fb141e0b4c0ce80de81c3013410e409b80ee026a06bc04d01fd026e224809b004e025c79f80d70ae2225a06bc097266e463c79f817f21f648748df88d70c26009c2878f5505e20e64117830d06f502c605e95c104b238c42e082252b1a4bac0ad80e70c4206941bf409b8892025c000c1cd0001009e03b809b01ae0d1c9e4932f0c8601443968a7d0e1e009c2e780970136190c06180d7068e1cb438780b0804f4f2401380e881af026c0289561028a1caa058d37301c1026e061809b00ee025c9b9917f26fe06a40e1409b8186025c33b805880f70134058807b012e01dc02b863f00aa283c2358095066615b422d809b269e20cc08b964d18ea0ddc84381528137013402a85710aea0a141bb8c97013502fe9a788332aa6060a058c04d00f602540bc409b856205640a9407b80ee025404d807b214502ae851803d23f9026e01b805708d611dc03482ad1e52424c7c89321116a20b448c9085066a015c7c89093006e425446090a5212d01ee002803d051a013c32a81ec807b01ec146847905d60c240e9846d006e00f41948f7f2a3a3ef40cd8fa0807b01ec23c82eb03a611b401b88cf1f76462c8c0803d2c520d1203dc2eb00d300dc146807b00d20cec23b91bf04260eba034c0d3009a0a3401b809505c233840348471013501a6026828d012a0b84670803700d2026e02b85e503bd01a601b806914f23d1a034c04d006e) (ReplayFast.packedGroup 6 0x545a98303265e013c50c809f2d2655ccb63854b07da078414d81390a6601d48bc404fa65e013a03ac4070089013e044800900ce030400a8b5301760c0c1af804f012a01d406185210a6605443c980e1028612fa044c0c1002a0222022c01501822d4c05d8303020e019c04a80bd00ce0114069934e817b005412d8009006e01e4018806701822d4c05d830300ea030c299856b0ade15740de95b105fe02f41c88de70032131450880e718c62d5c5ce40bd860600545a980c1017601e40188009006e01d4061856f00ce096cad882ff0a4214cc2b5802f02ca18bc8488af12126426c84e8405003210742628465142202f46248a55194501d603380c1005e005412d8b53001200dc03c80310606143c067807524ba0c9c5ca909280eb095c38780bb02c61844b4982ff2b0a01d42a78561090a204c06b40cf802a096c00480370aa20c9c15f40678182033c0228067269d039e03c80310606062c67186ad04ba2f4c76f8cf8818300544a3408996a60c0c05d810680f300544a38303088a00540048887268626c2022c0150606251c1bc8b52802b002400a8037012e04c200ac009001e0c0cb2c80950c864a7c00a88b700f200c4022800902c21ca47d192952b621c0c04485b722ba0c5c8b4916522ce0b2c3c982fd020a4582044c031060659640b0872b00120254a40967700160b0c262800902c200dc01883030ad6157402c816f01ae052452a815329825d5c132820d01ce513c6bd4079860622dc03c8303008a5964a409677001200dc0d88b990586047c8f186350046018c876832b1f4101e6181807901464bca03cc0e901820c0c2be8009001611940d8803708863d548c782992335011603c8009008901e600480370246067403c817908da047c0db8089071e3ee2044c009006e11b4195813b0c5e002401b811f08ca117c1b1808923c501e60048037033a048c0cf81a506563744783847908fe2d948f1807900ad06960cf80091f7204ec105864f08f211fc8f184fb0ec9067e004803700ca06dc0d2813b0c5e115c4fa8023033d06960db8065001200dc6e8862f08ae1b740118057033f11c48f1419d801201b41958f8082470584004803706064c3c235847716ca478c31a811f02f210d445a88232b5a048a0bcc0091f7a0cac8b8412382f211f42358123184e02120b0c3250012058401b407b890611f403d419b858621120b1c53304ae1c3c7d185672b96141403a802509b6139a098c0090606251c14f8fc900120c0c4a3829f0261047e004811e82c300247e4800902630cac8bf411f9e0e0cac10540e9860622da066c11f020502f684e81cf1ffa424c794909f212a145c47b8438806300c49e4823e80630c0c05e8031001216dc0668ffd071a01b2066c30301d20024b2c8f81064a00c42db93c900b20f2c06640e9806203060048f3e80630c0c01880c1019f002400740c1860600c40368009006e0cac12d87b915b63e02018d3c901a600c205ed3c9228200c601881848173078c1a140b382fe0a742668d108107020c01b8057008a062c36e909f23160594467408380160114170406f801620ca022c097001e009cb2c400b8032002c02280b31e8d0116022800b003201bc05c80272cb2463a037c03700ae1b740c582c3016643bc0b08fba808b002c00c80b32315002e00c803700ae18d4037800b017a020c1618045031502f6b2c91be8017015c01b83c30dba062c161800b2cb2025c05e8f35091a3c5a05ec31921f5002e02b86dd0c6a0304b7a8039063222d4456842d1f4220b42a1811f0ce6345426a800b2f1a033a037c0370c6a015c181802700de062c1618083017a030679a967d1e0d02f601c86b10c0a2b7a041cf511f8a12e487b406f806e18d402b86dd03be3f14269805f894229aa022c057006e1b74a4091be8033017c02b80370032424c84f86dd008a4c844568543085a2b7c339864d0c961f9473e803707861d5c49d82410f3e424202fc01900be233c01e9027072645ba02fc03700ae01bc36e8019007a010402f832703160b6c8b780370dba0f0c990842d15be22ac456879b0c0e193432588df0a86236433987e50eae003c4a1893b2bee242428785212f9e127c72c84cf04ce17c40fc879d048239b44f88ea280df00f481883930275017e242801980ae00647aa802f1f92015c08f805f213e02dc081405f80ae00dc10991be809b024c9e4809500be55fc1b484850f6203049e4805f0b7e0c941b480bd06ba4cbc3d7804d082e1c2c13a8555133e15e202fc095018216fc19294830f624f242c8932f01261ebc0cd849901d201bc02f84170e1608cc3208083025a12d41a68021089e0c3c3a58a1926a629641b78df90262072a041c08302c5017e026805f01060d3402b406fa6e601bcb3b81f281d30c943d887af01264cbc06085bf0336520c2c883350c8601bc396871101d1066e249815d025903a62e38077210e2c4c02b894f0699030694883250182520c2e5819b01d20cca0cdc0c10c224a4499780930916058e1a6812c81834cbc060872509b9030699780930f5e1ec426e8721070a197c0604105a5220412074c0bd01d10136026816283170134670416f809a05ba0c1c04d07f105fe0268d3e82fb01341ab4179809a116a0bac04d09ed05c602681ee82d30134472415d809a0dda0aac04d06e9054e0268c548293)))) (q (q (ReplayFast.packedGroup 6 0x8c02a801500f6190c29d93cb265e1d049dd9231030e08cc16f80d70ed2009400f81c703ce1c2a00cc02f0046025c00a80190022015c01b802102063c3c3d18362805f008c5478023012e005400c8009005e015c01b8d310042040c35a839d124e22cc041402f8056008c02a8465005e00e401d934f18e900ee011805502b2042c29180d1002200240e481d100e204542ca81ff06c201141444039a65e035a017c02b0046025c02a8015002200bc0338f550a760bd47a08381041500be011846500560154017919b0a7602fa017c0370032008c00a8097005611940088d31005e1b6436d84c500f6002401c8e9922ce3edc8ae916506461e1c28896f507ee121c2a488ab116a1a4c34b880711be20b4122911d2c32234c063849f134613c201cc0650032193c69880390a5a58aa01cc01900ca193c6988023012e00dc0048e9b1f76461c0198039122e247448d880710422494b0c956f010e021435b88b901f206540dc860b029d00e600c8d310056583c3a6918f0a763ec49dd8f6f228100be00486b5124e248c45985430106573c8c0402b802200ac069812880574cbc011813301a6004400a807b001611c434e83c303ae059c06180590ade15740158e171c3a553c705402b81a61eea011c0150056006403d800905c2062c0108057004611c423280d9119e193c7a39645129a0cf442c874d0362201c983802f2add008e03d802b05c23ca400c818b0042015c23884650852424c84a96f50c9e0194455962b0046201c3a681b12ade428c017c54710661172015c0d30139006600a807b00120064015909f08e20d2a015c07b0056034c8df402b80f645a4017828500564552017c07b0a7646fa015c07b005d006603d800b003202d4015402f870204ea015c0971f8a134c01b80570056462a00cc07b005d004603d80110bee00f2008c07b001200dc00c8015012e0044005805700720084317803b010622b44578543124a2194359403b8076014c7dd403b802a00ec0298f468077008406640398032025c0088057002a01ec00580371f8a134c0158053231500ae04b8fc5002a3d44004863500bd004629a801926e60a1404b8015006e01ec00480111ea2462c7e29155007218d4041803f1156467c403846501ae012c8cb849f095e46c4032844b237e0f043248643027e1d7c3b480a70529004629a801926e634c4142809700aa005401b84650022035cac384af096204540158f471f7601248b78033117603548908239210e00ec11181848057035c257849f26e634c400a8037010622ac457880700563d2432784470a8e3d542bc8093028100ae06b84af093e4dcc6988037007258648b88fbd01aa448c8cd80c70c86024c0a0802a802334c400c8097002a00dc29a8421002202bc04188ab00d2201c7a59619232102be8c18f471f76460434a80af0b8500462108d310a6a00641428097002a00dc00480bb1d36460c7a38fbb2302454434a8033015e193c03284a5094e0a0c05e88251242588cac192c10d6e046c10086db0f3617442bd858d11924aa40088853029a052c3838705072d02f614180650c9e201c30683c12ae21c0c8c3854713d102ee29a8019012e005401b8083115a01a42a18f4b2322193c03291a301a6458429686708107149449c8f0680d300dc34a8285012e005400488ab115e201c49296ff0f3600fc7838fb51f7a0a0c32795710c1a151c3818709246227a47f9403f916a20b401f827a803300dc03d8015003211c41b2846500d2425484f8f2921263e4403285251156201c47d849f01ad006600a807b0032015c0f48021005f427c034802f010502de6af8267058102b600582e0814b099c35e94db098e1a3c2c64017802e03b204fc8e32291023e35f84110fce1e0412394be8117592c50c8ac880c31edc030806525bd01460028ac2801b0e440364005800a003200dcc730c024e02006c445001a01dc0b8801a801b03b402883cd01160034bcb807713620d445ce408bacb2022a044c5332c2501363f685eb0a1e1d34100817304c216c40c280f10a3610bc044804d02d215e400a809521890136287872b02e608040c2818920ca41a400a804d1e3e085c190905a811317ac06b87ed02e616c4287874d04020614078872b04c2146c20f8fad1206211c483929b120a24fc03f8871098a0224473851909ca17ac04f808f014a3a7c10b8bc2814b502ca188bc6813f080409794ff009a26a2047c08f21e209a2047d0f1133a2f1c0ed8bc4811309840848bff0226269412f8bd705ee50c45f5407f878e278a03cc3590d7e21f449a89410de20a843338075802a0b7a037c94100c602b401980e280cf0054143404f9276252c3a986dd240d01160478332807b0054037403b86361b4c08694c102322b743984031801205fa010c6e7016d0056236847909060054010828b00620b24167800900ee036420482ed2bb2247c43080450076415401e9092808b1c8c004828f02ed00c603b88330516028c010801508da11fc23c8483006201641e5818f028d00c60528190804311fc096401588fe04b423684790906005441992ff139201dc010401580ee11b423c8483002a27240aa8021859e0024175807f01b2073c0bb962905d900560ae846d08fe005418f861f004100561d3934f06190026060830301da002401b80790062011435680670182) (q (ReplayFast.packedGroup 6 0xba00cc3370031001e02d800680970cdc0c14049823a001a023cb1b000d010ea60800680833a7c003403fa992001a01ec353000d0036006909e806f0bcc0034033801a3ff2018c00d1e5100ae006908e804b003484a4023866e0c0200fc10d000d004e39683470e5d0036008800d051a09aa006c00d003e1c441928242801b0034146801f012a1c8c0698711002600140d880770046182431140138026003400f828d012a005497292dd01a60f0c03b828d002a002405680250726119413c40258012154409e401f80220a34075401baaa60012009c28d00ee004c04a80a88027006c03b800d006e18dc146801f002600140d880110047002400a802307260aa4813402380120054105875521d9007e03b801f012a0a34054401f8022002400d8077001a0054146804113620374b44801f2d61006e0068015051a008c00982db012a02aa009c50f0e360ea415796710036055c13b80130831008e008802300120254aae875a80470a3400a80410012003416d872319160a3c42d955d0a86008c1c99027209a41445c3904e80470024146813b027a47d45c391ec801b0024008800d0b6e0e4c14690ac801b0e340064017812a27dc007400580b24cbc011801700b20014a9a8025269e011417194310056333c0fd80c28057028466e8ccf07fa0eea012c02501f5008e03b8022805350c40034017802e3392012c01719ca4cbc0c5815519be0bec4ff8a03286e07d46589785089a00a4667401780b24f2400b802502d600f2012d3c9002e03b41e7807700223e0200bc059068e51ec67193c9265e055400b802502d6440c997816b188a0c4c3d64025802e01641a3947b19c64cbc0ba93c9002201b401287bb2c2614c42ae805928f6338c997817502aa005401583fb188a297c621402b99a65f4c66a402580da4cbc18985332b7253fc2ae8c4307f6334a00bc01700b20d1ca3d932f27921fdc0c284a913de00941ee94192dee06b419a834903ee025406d818a802f01641a3947b19c64cbc0ba93c90fee055418980c9002e12a44f78025008e56e467a8c43042233aa011c15519be280c0114029832e001a002c0091961000e02c9647005e00c4017932f0006002469e4003805e000c003802900120f7c003802f00ee001407b8267099a4524102809f02561f044808697268e00cc98088732bbe0d0a002c0050ad20f5c2b882d702da02640458c4d046a07aa014c009148e292c0ed82cc8007001c35f8569005e01dc997841100061fbc014802b0012355c5238d6714960b3439980f704ce13348a48205013e04ac48082e70066090403083e303320be2015cd350b160ad2014c007265e00bc00187ef0d7e15a403b8411005200245108d2d144a0ae4699914901ee099c26682050e6624043e082410f3a00aa014c007001200fc051856907ae237462685711d7a1e043f786bf0052099c05b82bb008604841838909009e47ba014c227031a1fbc35f8077005224044869301060e010c07b8205013e06bc087828105d228b40374043877e0b0201fc0a307ae09cc0d083d3044e059c2b88009189a3aa47e6826102f5000e35f80a30ad20f5c00181a1044e15c40048c4d1d5235846af8d2f1aa61f9c4b640038ad2000c0048d2e800700fc02180031a42372c48a808e800703dc3c087e70d7e01dc20880091abe28dc51d8d53122a048400188f1114e234c43d857106864cac6a582a505460ba41a794070e720b9c3fd866b09d227cc265944680870024163403f80123582017c0592a6e00ba01cc4cd143e01e2017c059005a03ec997802f19be001c03b82fb0072062c35f830301ee133467285b3286e5e141d094f1035e240435480cb00c6021c98088191e7a0d0201cc18b0d7e0bec4a093df229100bea1a8058805703dc35f93252caa06bc480862f0cd24c0444e80b92655001e9978cc1028a35fc0158da1005e00ac0038da8805f00bc4b48cc0805f00ac01781110fde2fec01c8cc121e22f746b84039852e1334077402b800e00ac01f803917f900fe14b80070056037c26687ed19825d5c482803f079a222c6b9403f800e00ac9a78c69007705ac1e58024805700ac2f58cc100760f2c9e4803d02d600941e6800901660b5201ec009189900ee3fb8cc1281e00ec015c7ed052e3304022896927920b8c0158125175e0134266810101622fd44688901113a00f45f6808929fd00f61fd93f2805733049e490f1052e00ac07f89bf18b500ae66090f104ce05ac2ea8d68800f0a5c66082670056001c08884cd007a2fec9a783c3079a35c40c986e1020202846ce9545120a240444a889d136635dcbcb8367297a15746cd403d805a0024689400780ee00ac01e802d006233041eb802d0362099c266803f008645242638905120e23b494d89310dda02640648a27024e03d403e8007010e089c40c81a30012201c6838d0f2c32501a021c02d0d5a342a01fc8870342267c03e835b012100f601580ef099a0164a8f8cc1269e0f346b4403b80122f52015c0fb0b6633040159325282a378c48188470076344c6bb953717f610040c08d9d026e2f8201dcb6d00b200e6a9b8cc0805716cc133811116da049466085690146045c0af83c7005603ca017d3c918cd00ae008899e804b00442db4023831627fc17d8081198100665168042802301dc008802f02520064017879b0056) (ReplayFast.packedGroup 5 0x9400d400180121e6c0088013078601dc1ec83cd000200dc00a800700a6002c02184c50006099c2fa805b120a011c49f8051004601fcb5b800f005e1574afb40238076002413385f5120e4a6c480889d00b61f9c0168027004600a40c9975128ee26cc4b280350149000e01d80090fce006c00f801d00060f8201bc009002601dc1e683d907860044019800300b6011c02885a68007002400d804b02d600da000c00900260f341ec807700221e6c0018001003e0074025893d006f0144023401380120044009804100aa094401b804d00b70024bc686c100590156004801b003e0f142db816b009b4d3c023401380761f9c01c8009002500ee004804c804b0074018803b2f8a011a000c04d099a06c40004019839e0092000c00100310146000805080a700040cd404f800206ea026c00102fd012e000940280930004a40404780023132022c00117d100fe0008844807b00048ff403780024932018c0011ac100be0008d1e805b00045f34029800234ca013c0011a49008e0008d468043000465c401f8002348200ec0011abd006e0008be4802f000407e40139a7a00060008095002201dc007400d80e6457487586350ddd001e03b80168003004400a8001000e00c40d8827315c200bc20d87d50079001e00093d1001a0b8401382930522004c02282510826105439581352b62295c99a824b049a1f443ea83b907e63bbc0039387003a008a009c00100ee3cfa006c01b0003004c0068045009a52bc9e4872b00ee09b49c289b10002009c5619139004618848e24013809a0034a5793c90e564a4c3ea87d104da4464016803f0026009c11496210461004e022803727920cd42e480e507ce011c0f8815b045a007c97b961e801b01dc014804d00920f5c1e683d9005e4cbc0068293001e520c119872b14fa004c3fb932700961c3c126808c801b00cc006817d004223e2024c005005206c4017402980ee00a4026805307ae0f341ec85a7002a0b0c14982910092013c997932700aa092c126824f00263bbc6fc81ab0af1013e029804d07b2013a029c029009a016c99b80530ae60d1c06187711fb9014e029804d009d016e02d83d10b4d016e019804f286a12a2027c72b001d013603b804f286a013400a800505860f3414980550016119429980c480ab1fdcb09886715720002029d4350009013e03b804d004e15bc007929505c9013600a804f079a0cd411582db0ad615740269293279202843ea80452522085404d840d140a01dc02e404d8ae208ac28783030099013e2b88004809b01dc11f8426806301d40024025801a00c401295b51032201caa480d680070cdc001402f866e))) (q (ReplayFast.packedGroup 2 0x1ac01f800c800754dc000c00500b200ec00480030002001c266804f2792011c8a48905107e01dc02b8267079a0f0c008816b006606fc23280532052287480640078076002400183cd028a000400d8031003a007c13193c90fd625ac0234003807600240a2800100061fbc266803900824f4402240038012) (q (ReplayFast.packedGroup 1 0x3a000c03b0002000c0028077000e133402b847d03ba00440d8846508e20062003c00900060082002c0090022591c03b81b10ea2267c01e802b1e86) (ReplayFast.packedGroup 0 0x4cbc00480170006004403b80010092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37316 : (runProg 6 (evenMask 217) (s37316,get4 s37316 0) p37316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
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
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6377 := (m.poolC false [23, 40] [30] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h58 h88 h94 h96 h100 h102 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u90 := (R u26 Z1288 26)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s37316 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R u96 Z3299 96) 127),Z7043,(R u1 Z3 1)⟩,⟨Z671,(R (R (R Z4218 u20 20) u38 38) u102 102),(R Z7714 u94 94),Z671⟩,⟨Z1509,(R (R Z4982 u38 38) u102 102),Z1509,Z1509⟩,⟨(R u49 Z2510 49),(R (R Z5801 u38 38) u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z152,Z3545,(R Z7177 u94 94),Z152⟩,⟨(R u49 (R u1 Z830 1) 49),Z4484,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1863 100),Z5134,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 Z2685 100),Z6199,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u79 Z334 79),Z3758,(R Z7343 u94 94),(R u79 Z334 79)⟩,⟨Z1075,Z4750,Z1075,Z1075⟩,⟨Z2122,(R Z5310 u20 20),Z2122,Z2122⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z6711 u58 58) u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R Z506 u90 90),Z4002,(R Z7522 u88 88),(R Z506 u90 90)⟩,⟨(R u26 Z1289 26),(R (R Z4873 u38 38) u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2305,(R (R Z5478 u38 38) u102 102),Z2305,Z2305⟩,⟨(R u63 Z3128 63),(R Z6887 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3357,(R Z7082 u88 88),(R u65 Z26 65)⟩,⟨Z708,Z4265,Z7751,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5030,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2534 113),Z5819,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3593,(R (R Z7213 u88 88) u118 118),(R u100 Z186 100)⟩,⟨Z917,(R (R Z4610 u38 38) u102 102),Z917,Z917⟩,⟨Z1978,Z5187,Z1978,Z1978⟩,⟨(R u113 Z2743 113),(R Z6375 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z369,Z3810,(R Z7401 u88 88),Z369⟩,⟨Z1091,(R Z4772 u20 20),Z1091,Z1091⟩,⟨(R u108 Z2165 108),Z5348,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2997,Z6744,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z544 79),Z4058,(R (R Z7544 u88 88) u118 118),(R u79 Z544 79)⟩,⟨Z1362,Z4899,Z1362,Z1362⟩,⟨Z2348,Z5504,Z2348,Z2348⟩,⟨Z3192,(R Z6918 u88 88),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,(R Z7119 u94 94),(R u1 Z43 1)⟩,⟨(R u15 Z734 15),Z4304,(R Z7786 u58 58),(R u15 Z734 15)⟩,⟨Z1765,(R Z5066 u20 20),Z1765,Z1765⟩,⟨(R u113 Z2575 113),Z5864,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3661,(R (R Z7247 u58 58) u94 94),(R u65 Z233 65)⟩,⟨Z969,Z4680,Z969,Z969⟩,⟨Z2028,(R (R (R Z5213 u20 20) u38 38) u102 102),Z2028,Z2028⟩,⟨(R u63 Z2826 63),(R Z6499 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z405 u88 88),Z3861,Z7445,(R Z405 u88 88)⟩,⟨Z1153,Z4793,Z1153,Z1153⟩,⟨Z2181,(R (R Z5388 u38 38) u102 102),Z2181,Z2181⟩,⟨(R u127 Z3056 127),(R Z6793 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4116,(R (R (R Z7566 u58 58) u88 88) u118 118),(R Z589 u44 44)⟩,⟨(R Z1393 u95 95),Z4920,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2381,Z5635,Z2381,Z2381⟩,⟨(R u63 Z3234 63),(R Z6952 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,(R Z7151 u58 58),(R u1 Z90 1)⟩,⟨(R u15 Z762 15),Z4366,(R (R Z7851 u58 58) u118 118),(R u15 Z762 15)⟩,⟨(R u100 Z1847 100),Z5095,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2635 113),(R Z6023 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z285,Z3699,(R Z7290 u118 118),Z285⟩,⟨(R Z1022 u88 88),Z4724,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u100 Z2074 100),(R (R (R Z5282 u20 20) u38 38) u102 102),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2874,Z6619,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z450 65),Z3885,(R Z7504 u88 88),(R u65 Z450 65)⟩,⟨(R Z1205 u20 20),Z4833,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5414,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3101,(R Z6835 u94 94),Z3101,Z3101⟩⟩,⟨⟨Z618,Z4168,Z7670,Z618⟩,⟨Z1452,Z4946,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5700,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6998,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3319,(R Z7051 u118 118),(R u1 Z7 1)⟩,⟨Z689,(R Z4228 u20 20),(R (R Z7722 u58 58) u94 94),Z689⟩,⟨(R u26 Z1519 26),(R (R Z4993 u38 38) u102 102),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2518 49),(R (R Z5805 u38 38) u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3551,Z7195,(R (R Z167 u20 20) u36 36)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4500,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1892 u38 38),(R (R Z5159 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2691,Z6255,Z2691,Z2691⟩⟩,⟨⟨(R u79 Z343 79),Z3762,(R (R Z7351 u94 94) u118 118),(R u79 Z343 79)⟩,⟨Z1079,Z4755,Z1079,Z1079⟩,⟨Z2133,Z5315,Z2133,Z2133⟩,⟨(R u49 Z2932 49),(R Z6720 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z510 u90 90),Z4020,(R Z7527 u88 88),(R Z510 u90 90)⟩,⟨(R u26 Z1294 26),Z4879,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2326,Z5484,Z2326,Z2326⟩,⟨(R u127 Z3152 127),Z6897,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,(R Z7086 u88 88),(R u65 Z30 65)⟩,⟨(R Z718 u94 94),(R (R Z4277 u38 38) u102 102),(R Z7758 u58 58),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5038,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2539 113),Z5828,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3620,(R Z7225 u118 118),(R u1 Z195 1)⟩,⟨(R Z941 u20 20),Z4628,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2001,Z5192,Z2001,Z2001⟩,⟨Z2755,(R Z6392 u88 88),Z2755,Z2755⟩⟩,⟨⟨Z377,Z3817,(R (R Z7409 u88 88) u118 118),Z377⟩,⟨Z1095,(R Z4778 u20 20),Z1095,Z1095⟩,⟨Z2169,(R (R Z5354 u38 38) u102 102),Z2169,Z2169⟩,⟨(R Z3013 u90 90),(R Z6750 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4076,(R Z7549 u88 88),(R u79 Z555 79)⟩,⟨Z1369,Z4903,Z1369,Z1369⟩,⟨Z2354,Z5508,Z2354,Z2354⟩,⟨(R Z3200 u58 58),(R Z6932 u88 88),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3454,(R (R Z7126 u94 94) u118 118),(R u65 Z63 65)⟩,⟨(R u15 Z741 15),Z4310,(R Z7802 u58 58),(R u15 Z741 15)⟩,⟨(R Z1787 u36 36),Z5075,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2594,Z5872,Z2594,Z2594⟩⟩,⟨⟨Z247,Z3670,(R Z7263 u118 118),Z247⟩,⟨Z1004,Z4694,Z1004,Z1004⟩,⟨Z2039,(R Z5219 u20 20),Z2039,Z2039⟩,⟨(R u127 Z2841 127),Z6543,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3868,(R Z7472 u118 118),(R u1 Z415 1)⟩,⟨Z1171,Z4798,Z1171,Z1171⟩,⟨Z2203,Z5396,Z2203,Z2203⟩,⟨(R u127 Z3063 127),(R Z6797 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4126,(R (R Z7587 u58 58) u94 94),(R u108 Z595 108)⟩,⟨Z1404,(R (R (R Z4928 u20 20) u38 38) u102 102),Z1404,Z1404⟩,⟨Z2390,Z5647,Z2390,Z2390⟩,⟨(R u63 Z3239 63),(R (R Z6958 u58 58) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,(R Z7156 u118 118),(R u65 Z115 65)⟩,⟨(R u79 Z785 79),Z4440,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1851 100),Z5101,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2652,Z6107,Z2652,Z2652⟩⟩,⟨⟨(R Z295 u102 102),Z3716,(R Z7305 u118 118),(R Z295 u102 102)⟩,⟨Z1038,Z4732,Z1038,Z1038⟩,⟨Z2086,(R Z5289 u20 20),Z2086,Z2086⟩,⟨Z2880,Z6639,Z2880,Z2880⟩⟩,⟨⟨(R u26 Z462 26),Z3950,(R Z7509 u88 88),(R u26 Z462 26)⟩,⟨(R u26 Z1236 26),Z4837,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z5434 u38 38) u102 102),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u108 Z3109 108),Z6844,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z630 15),Z4176,(R Z7685 u118 118),(R u15 Z630 15)⟩,⟨Z1470,Z4951,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5707,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),Z7013,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,Z7058,(R u1 Z18 1)⟩,⟨Z693,(R Z4240 u20 20),(R (R Z7730 u94 94) u118 118),Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5021 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),(R (R Z5810 u38 38) u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z175,Z3572,(R (R Z7204 u88 88) u94 94),Z175⟩,⟨Z902,Z4510,Z902,Z902⟩,⟨Z1911,(R (R Z5163 u38 38) u102 102),Z1911,Z1911⟩,⟨Z2700,Z6283,Z2700,Z2700⟩⟩,⟨⟨Z353,Z3769,(R Z7368 u118 118),Z353⟩,⟨Z1083,Z4761,Z1083,Z1083⟩,⟨Z2141,Z5323,Z2141,Z2141⟩,⟨(R u113 Z2947 113),Z6728,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z517 15),Z4040,(R Z7531 u88 88),(R u15 Z517 15)⟩,⟨(R u26 Z1302 26),Z4888,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2330,Z5491,Z2330,Z2330⟩,⟨(R u127 Z3163 127),(R Z6903 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z35,Z3394,(R Z7092 u88 88),Z35⟩,⟨(R Z722 u94 94),Z4284,(R Z7766 u118 118),(R Z722 u94 94)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5051,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2544 49),Z5835,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3637,(R Z7237 u58 58),(R u1 Z211 1)⟩,⟨Z951,Z4638,Z951,Z951⟩,⟨Z2007,(R (R (R Z5199 u20 20) u38 38) u102 102),Z2007,Z2007⟩,⟨Z2775,Z6423,Z2775,Z2775⟩⟩,⟨⟨Z383,Z3829,(R Z7423 u94 94),Z383⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z4782 u20 20),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u108 Z2173 108),Z5360,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3017 u90 90),(R Z6762 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z565,(R (R Z4088 u38 38) u102 102),(R Z7554 u88 88),Z565⟩,⟨Z1376,Z4908,Z1376,Z1376⟩,⟨Z2361,(R (R Z5618 u38 38) u102 102),Z2361,Z2361⟩,⟨Z3215,Z6943,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3462,(R Z7135 u118 118),(R u65 Z67 65)⟩,⟨(R u79 Z746 79),Z4320,(R Z7822 u58 58),(R u79 Z746 79)⟩,⟨(R u100 Z1797 100),Z5081,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2598 49),Z5971,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3684,Z7275,(R Z270 u38 38)⟩,⟨Z1011,Z4704,Z1011,Z1011⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5251 u20 20),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2850 127),Z6571,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3876,(R Z7491 u88 88),(R u1 Z426 1)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4806,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 Z2218 108),Z5402,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3089,(R Z6803 u88 88),Z3089,Z3089⟩⟩,⟨⟨(R u108 Z604 108),Z4138,(R Z7617 u58 58),(R u108 Z604 108)⟩,⟨(R u96 Z1427 96),(R Z4935 u20 20),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2397,Z5651,Z2397,Z2397⟩,⟨(R u127 Z3248 127),(R Z6982 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,(R Z7162 u58 58),(R u65 Z126 65)⟩,⟨(R u79 Z789 79),Z4454,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5120,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6131,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R Z299 u102 102),Z3722,(R Z7311 u88 88),(R Z299 u102 102)⟩,⟨Z1052,Z4736,Z1052,Z1052⟩,⟨Z2108,(R Z5295 u20 20),Z2108,Z2108⟩,⟨Z2884,(R Z6649 u58 58),Z2884,Z2884⟩⟩,⟨⟨(R u26 Z475 26),Z3980,(R (R Z7513 u88 88) u94 94),(R u26 Z475 26)⟩,⟨Z1274,Z4845,Z1274,Z1274⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5441,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u108 Z3113 108),(R Z6868 u58 58),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4186,(R Z7693 u94 94),(R u79 Z646 79)⟩,⟨(R (R Z1495 u94 94) u95 95),Z4958,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2477 u44 44),(R (R Z5793 u38 38) u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3291 127),(R Z7021 u58 58),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R Z7071 u94 94),(R u65 Z22 65)⟩,⟨Z697,(R Z4252 u20 20),Z7738,Z697⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R (R Z5025 u38 38) u102 102),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2530 113),(R (R Z5814 u38 38) u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z181,Z3578,(R Z7208 u88 88),Z181⟩,⟨(R Z912 u90 90),(R (R Z4600 u38 38) u102 102),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R Z1920 u102 102),Z5174,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2718 49),(R Z6353 u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z360,Z3794,(R Z7395 u118 118),Z360⟩,⟨Z1087,Z4766,Z1087,Z1087⟩,⟨(R (R Z2159 u44 44) u58 58),(R (R Z5343 u38 38) u102 102),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u113 Z2956 113),Z6735,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z525 15),Z4048,(R (R Z7537 u88 88) u118 118),(R u15 Z525 15)⟩,⟨Z1341,Z4894,Z1341,Z1341⟩,⟨Z2343,Z5496,Z2343,Z2343⟩,⟨Z3175,Z6910,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3420,(R Z7105 u118 118),(R u1 Z39 1)⟩,⟨(R u15 Z728 15),Z4298,Z7779,(R u15 Z728 15)⟩,⟨(R Z1737 u38 38),Z5056,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2551 49),Z5849,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3644,(R Z7241 u94 94),(R u65 Z225 65)⟩,⟨Z964,Z4652,Z964,Z964⟩,⟨Z2022,(R Z5204 u20 20),Z2022,Z2022⟩,⟨(R Z2779 u38 38),Z6455,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z400 u88 88),Z3854,(R Z7440 u94 94),(R Z400 u88 88)⟩,⟨Z1130,Z4787,Z1130,Z1130⟩,⟨(R u108 Z2177 108),(R (R Z5383 u38 38) u102 102),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3037 63),(R Z6779 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z582,Z4104,(R (R Z7562 u88 88) u118 118),Z582⟩,⟨(R Z1388 u95 95),Z4916,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2375,(R (R Z5623 u38 38) u102 102),Z2375,Z2375⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z6948 u88 88) u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,(R Z7144 u58 58),(R u65 Z71 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4348,(R Z7831 u58 58),(R (R u79 Z757 79) u95 95)⟩,⟨Z1808,Z5087,Z1808,Z1808⟩,⟨(R u113 Z2624 113),Z6003,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z275,Z3690,(R Z7282 u58 58),Z275⟩,⟨(R Z1018 u88 88),Z4716,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u100 Z2062 100),(R (R (R Z5278 u20 20) u38 38) u102 102),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2860,Z6591,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R (R Z7500 u58 58) u88 88),(R u65 Z441 65)⟩,⟨Z1192,(R (R Z4829 u38 38) u102 102),Z1192,Z1192⟩,⟨Z2241,Z5409,Z2241,Z2241⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z6817 u58 58),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4154 u38 38) u102 102),(R (R Z7632 u58 58) u118 118),(R u108 Z609 108)⟩,⟨(R u96 Z1438 96),Z4940,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2401,(R (R Z5677 u38 38) u102 102),Z2401,Z2401⟩,⟨(R u127 Z3253 127),(R Z6989 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3539,(R Z7170 u118 118),(R u65 Z130 65)⟩,⟨(R u79 Z793 79),Z4464,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5124,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u100 Z2679 100),(R Z6163 u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u15 Z309 15),Z3737,(R (R Z7318 u88 88) u118 118),(R u15 Z309 15)⟩,⟨Z1070,Z4745,Z1070,Z1070⟩,⟨Z2115,(R Z5302 u20 20),Z2115,Z2115⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6671 u58 58),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z492,Z3988,(R (R Z7518 u88 88) u94 94),Z492⟩,⟨(R Z1283 u90 90),(R (R Z4869 u38 38) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2291 108),(R (R Z5473 u38 38) u102 102),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u108 Z3117 108),(R Z6881 u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4194 u20 20),(R Z7701 u94 94),(R u79 Z657 79)⟩,⟨(R u26 Z1505 26),Z4963,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u108 Z2492 108),(R (R Z5797 u38 38) u102 102),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3295 127),(R Z7035 u58 58),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R u96 Z3300 96) 127),Z7046,(R u1 Z4 1)⟩,⟨Z679,(R (R (R Z4219 u20 20) u38 38) u102 102),(R Z7715 u94 94),Z679⟩,⟨Z1510,Z4987,Z1510,Z1510⟩,⟨(R u49 Z2511 49),(R (R Z5802 u38 38) u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R Z163 u36 36),Z3546,(R Z7186 u118 118),(R Z163 u36 36)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4488,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5136,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2686,Z6207,Z2686,Z2686⟩⟩,⟨⟨(R u79 Z335 79),Z3759,(R Z7344 u94 94),(R u79 Z335 79)⟩,⟨Z1076,(R Z4751 u20 20),Z1076,Z1076⟩,⟨Z2128,(R Z5311 u20 20),Z2128,Z2128⟩,⟨Z2912,Z6713,Z2912,Z2912⟩⟩,⟨⟨Z507,Z4004,(R Z7523 u88 88),Z507⟩,⟨(R u26 Z1290 26),(R (R Z4874 u38 38) u102 102),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2315,(R (R Z5479 u38 38) u102 102),Z2315,Z2315⟩,⟨(R u63 Z3137 63),(R Z6890 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3359,(R Z7083 u88 88),(R u65 Z27 65)⟩,⟨Z710,Z4266,(R Z7752 u118 118),Z710⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5032,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2535 113),Z5823,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3595,(R (R Z7214 u58 58) u88 88),(R u100 Z187 100)⟩,⟨Z934,(R (R Z4612 u38 38) u102 102),Z934,Z934⟩,⟨Z1980,Z5189,Z1980,Z1980⟩,⟨(R u113 Z2744 113),(R Z6377 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z372,Z3811,(R Z7402 u88 88),Z372⟩,⟨Z1092,(R (R (R Z4775 u20 20) u38 38) u102 102),Z1092,Z1092⟩,⟨(R u108 Z2166 108),Z5349,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3002,Z6745,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z545 79),Z4060,(R (R Z7545 u58 58) u88 88),(R u79 Z545 79)⟩,⟨Z1363,Z4900,Z1363,Z1363⟩,⟨Z2349,Z5505,Z2349,Z2349⟩,⟨Z3197,(R Z6921 u94 94),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3445,(R Z7120 u94 94),(R u1 Z44 1)⟩,⟨(R u15 Z735 15),Z4306,(R Z7793 u58 58),(R u15 Z735 15)⟩,⟨Z1782,(R Z5067 u20 20),Z1782,Z1782⟩,⟨(R u113 Z2576 113),Z5869,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3663,Z7254,(R u65 Z237 65)⟩,⟨Z998,Z4684,Z998,Z998⟩,⟨Z2029,(R Z5214 u20 20),Z2029,Z2029⟩,⟨(R u127 Z2834 127),(R Z6507 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z406,Z3863,(R Z7451 u118 118),Z406⟩,⟨Z1154,Z4794,Z1154,Z1154⟩,⟨Z2182,(R (R Z5389 u38 38) u102 102),Z2182,Z2182⟩,⟨(R u127 Z3057 127),(R Z6794 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4118,(R Z7577 u58 58),(R Z590 u44 44)⟩,⟨Z1394,(R Z4921 u20 20),Z1394,Z1394⟩,⟨Z2384,Z5639,Z2384,Z2384⟩,⟨(R u63 Z3235 63),(R Z6955 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,Z7152,(R u1 Z91 1)⟩,⟨(R u15 Z763 15),Z4422,(R (R Z7852 u58 58) u118 118),(R u15 Z763 15)⟩,⟨(R u100 Z1848 100),Z5098,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2636 113),(R Z6027 u58 58),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z287,Z3703,(R Z7291 u58 58),Z287⟩,⟨Z1023,Z4726,Z1023,Z1023⟩,⟨(R Z2080 u102 102),(R (R (R Z5283 u20 20) u38 38) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2875,(R Z6623 u118 118),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z452 65),Z3886,(R Z7505 u88 88),(R u65 Z452 65)⟩,⟨(R (R Z1207 u20 20) u32 32),Z4834,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u108 Z2274 108),Z5415,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3105 108),(R Z6836 u94 94),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z619 15),Z4172,(R Z7671 u118 118),(R u15 Z619 15)⟩,⟨Z1467,Z4947,Z1467,Z1467⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5702,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3264,(R Z6999 u118 118),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3320,(R Z7052 u58 58),(R u1 Z8 1)⟩,⟨Z690,(R Z4232 u20 20),(R Z7727 u94 94),Z690⟩,⟨Z1520,Z4998,Z1520,Z1520⟩,⟨(R u49 Z2520 49),(R (R Z5806 u38 38) u102 102),(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨Z172,Z3563,(R Z7200 u118 118),Z172⟩,⟨(R u113 (R u65 Z857 65) 113),Z4502,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1893 u38 38),(R (R Z5160 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u100 Z2692 100),Z6259,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u79 Z344 79),Z3763,Z7359,(R u79 Z344 79)⟩,⟨Z1080,Z4756,Z1080,Z1080⟩,⟨Z2134,(R (R Z5318 u38 38) u102 102),Z2134,Z2134⟩,⟨(R u113 Z2940 113),Z6721,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z511 u90 90),Z4028,(R Z7528 u88 88),(R Z511 u90 90)⟩,⟨(R u26 Z1296 26),Z4880,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2327,Z5486,Z2327,Z2327⟩,⟨(R u127 Z3153 127),(R Z6899 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,(R Z7088 u88 88),(R u65 Z31 65)⟩,⟨Z719,(R (R Z4278 u38 38) u102 102),Z7763,Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5043,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2540 113),Z5832,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3632,(R Z7226 u58 58),(R u1 Z199 1)⟩,⟨Z948,Z4632,Z948,Z948⟩,⟨Z2002,(R Z5193 u20 20),Z2002,Z2002⟩,⟨Z2757,(R (R Z6393 u88 88) u118 118),Z2757,Z2757⟩⟩,⟨⟨Z378,Z3823,(R (R Z7410 u58 58) u88 88),Z378⟩,⟨Z1096,(R Z4779 u20 20),Z1096,Z1096⟩,⟨Z2170,Z5356,Z2170,Z2170⟩,⟨(R Z3014 u90 90),(R Z6753 u94 94),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4085 u38 38) u102 102),(R (R Z7550 u88 88) u118 118),(R u79 Z556 79)⟩,⟨Z1370,(R Z4904 u20 20),Z1370,Z1370⟩,⟨Z2355,(R (R Z5589 u38 38) u102 102),Z2355,Z2355⟩,⟨Z3201,Z6934,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,(R (R Z7127 u58 58) u94 94),(R u65 Z64 65)⟩,⟨(R u79 Z742 79),Z4311,(R Z7807 u58 58),(R u79 Z742 79)⟩,⟨(R Z1788 u36 36),Z5076,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2595 49),Z5959,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z258,Z3680,(R Z7264 u58 58),Z258⟩,⟨Z1005,Z4696,Z1005,Z1005⟩,⟨Z2040,(R Z5221 u20 20),Z2040,Z2040⟩,⟨(R u127 Z2846 127),Z6559,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z420 1),Z3873,(R Z7485 u58 58),(R u1 Z420 1)⟩,⟨Z1174,Z4800,Z1174,Z1174⟩,⟨(R Z2212 u44 44),Z5399,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3068,(R Z6798 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u108 Z600 108),Z4128,(R Z7596 u58 58),(R u108 Z600 108)⟩,⟨(R u26 Z1410 26),(R Z4931 u20 20),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2393,Z5648,Z2393,Z2393⟩,⟨(R u63 Z3242 63),(R Z6970 u58 58),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,(R Z7157 u58 58),(R u65 Z116 65)⟩,⟨(R u79 Z786 79),Z4444,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5115,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2658,Z6111,Z2658,Z2658⟩⟩,⟨⟨(R Z296 u102 102),Z3718,(R Z7308 u88 88),(R Z296 u102 102)⟩,⟨Z1046,Z4733,Z1046,Z1046⟩,⟨Z2104,(R Z5292 u20 20),Z2104,Z2104⟩,⟨Z2881,Z6643,Z2881,Z2881⟩⟩,⟨⟨(R u26 Z471 26),Z3974,(R (R Z7510 u88 88) u118 118),(R u26 Z471 26)⟩,⟨(R u26 Z1239 26),(R (R Z4840 u38 38) u102 102),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5436,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3110,(R Z6847 u58 58),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z634 15),Z4178,(R (R Z7687 u58 58) u118 118),(R u15 Z634 15)⟩,⟨Z1471,Z4953,Z1471,Z1471⟩,⟨Z2454,(R (R Z5789 u38 38) u102 102),Z2454,Z2454⟩,⟨(R u63 Z3269 63),Z7018,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,(R Z7066 u118 118),(R u65 Z19 65)⟩,⟨Z694,(R Z4242 u20 20),(R (R (R Z7732 u58 58) u94 94) u118 118),Z694⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R (R Z5022 u38 38) u102 102),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2527 113),(R (R Z5811 u38 38) u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3574,(R Z7205 u88 88),(R u100 Z177 100)⟩,⟨Z903,Z4512,Z903,Z903⟩,⟨Z1912,(R (R Z5164 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u49 Z2705 49),Z6311,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z354,Z3773,Z7379,Z354⟩,⟨Z1084,Z4763,Z1084,Z1084⟩,⟨Z2143,Z5325,Z2143,Z2143⟩,⟨(R u113 Z2952 113),(R Z6729 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4042,(R Z7532 u88 88),(R u15 Z518 15)⟩,⟨(R u26 Z1305 26),Z4890,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2338,Z5492,Z2338,Z2338⟩,⟨(R u127 Z3164 127),(R Z6906 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,(R (R Z7093 u88 88) u118 118),(R u1 Z36 1)⟩,⟨(R Z723 u94 94),Z4292,(R Z7767 u58 58),(R Z723 u94 94)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5052,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2545 49),Z5836,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3639,(R Z7238 u94 94),(R u1 Z212 1)⟩,⟨Z952,Z4640,Z952,Z952⟩,⟨Z2015,(R Z5200 u20 20),Z2015,Z2015⟩,⟨(R Z2776 u38 38),Z6435,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z390,Z3830,(R Z7434 u94 94),Z390⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z4783 u20 20),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u108 Z2174 108),Z5361,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3024 63),(R Z6763 u58 58),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z567,Z4092,(R (R Z7555 u88 88) u118 118),Z567⟩,⟨Z1381,Z4909,Z1381,Z1381⟩,⟨Z2364,(R (R Z5619 u38 38) u102 102),Z2364,Z2364⟩,⟨(R Z3224 u118 118),(R Z6944 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3463,(R Z7136 u58 58),(R u65 Z68 65)⟩,⟨(R u79 Z747 79),Z4322,(R Z7828 u118 118),(R u79 Z747 79)⟩,⟨(R u100 Z1798 100),Z5084,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2610 49),(R Z5975 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3686,(R Z7276 u118 118),(R Z271 u38 38)⟩,⟨Z1012,Z4708,Z1012,Z1012⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5252 u20 20),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2852 127),Z6575,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3878,(R Z7494 u88 88),(R u65 Z434 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4809,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 Z2219 108),Z5404,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R Z3092 u44 44) u58 58),(R (R Z6804 u88 88) u118 118),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨Z605,Z4140,(R Z7622 u58 58),Z605⟩,⟨Z1428,(R Z4936 u20 20),Z1428,Z1428⟩,⟨(R Z2398 u102 102),(R (R Z5673 u38 38) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3249 127),(R Z6983 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,Z7167,(R u65 Z127 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4456,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u100 Z1856 100),Z5121,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6135,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨Z300,Z3724,(R Z7313 u88 88),Z300⟩,⟨Z1053,Z4738,Z1053,Z1053⟩,⟨Z2109,(R Z5296 u20 20),Z2109,Z2109⟩,⟨Z2885,Z6663,Z2885,Z2885⟩⟩,⟨⟨(R u26 Z478 26),(R Z3982 u20 20),(R (R Z7514 u88 88) u94 94),(R u26 Z478 26)⟩,⟨Z1277,Z4846,Z1277,Z1277⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5442,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u108 Z3114 108),Z6870,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4188,(R Z7694 u94 94),(R u79 Z647 79)⟩,⟨(R (R Z1496 u94 94) u95 95),Z4959,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2478,(R (R Z5794 u38 38) u102 102),Z2478,Z2478⟩,⟨(R u127 Z3292 127),(R Z7026 u58 58),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,Z7072,(R u65 Z23 65)⟩,⟨Z702,Z4254,(R Z7740 u58 58),Z702⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R Z5026 u38 38) u102 102),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2531 113),(R (R Z5815 u38 38) u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3579,(R Z7209 u88 88),(R u100 Z183 100)⟩,⟨Z913,(R (R Z4604 u38 38) u102 102),Z913,Z913⟩,⟨(R Z1922 u102 102),Z5175,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2719 49),(R Z6361 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z364,Z3795,(R (R Z7397 u58 58) u118 118),Z364⟩,⟨Z1088,Z4767,Z1088,Z1088⟩,⟨(R (R Z2162 u44 44) u58 58),Z5344,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u113 Z2958 113),(R Z6737 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4052,(R (R Z7538 u58 58) u88 88),(R u15 Z531 15)⟩,⟨Z1343,Z4895,Z1343,Z1343⟩,⟨Z2344,Z5497,Z2344,Z2344⟩,⟨Z3177,Z6914,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3432,(R Z7106 u58 58),(R u1 Z40 1)⟩,⟨(R u15 Z730 15),Z4299,(R Z7780 u118 118),(R u15 Z730 15)⟩,⟨(R u100 Z1752 100),(R Z5057 u20 20),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2569 113),Z5853,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3645,(R Z7242 u94 94),(R u65 Z226 65)⟩,⟨Z965,Z4660,Z965,Z965⟩,⟨Z2024,(R Z5205 u20 20),Z2024,Z2024⟩,⟨Z2806,Z6459,Z2806,Z2806⟩⟩,⟨⟨Z401,Z3858,(R Z7441 u94 94),Z401⟩,⟨Z1132,(R (R Z4790 u38 38) u102 102),Z1132,Z1132⟩,⟨(R u108 Z2178 108),(R (R Z5384 u38 38) u102 102),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3049 127),(R Z6782 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z586,Z4108,(R (R Z7563 u58 58) u88 88),Z586⟩,⟨(R Z1389 u95 95),Z4917,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2377,(R (R Z5624 u38 38) u102 102),Z2377,Z2377⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6949 u88 88),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨Z87,Z3489,Z7145,Z87⟩,⟨Z758,Z4352,(R (R Z7832 u58 58) u118 118),Z758⟩,⟨Z1817,Z5089,Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z6007,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z276,Z3691,Z7287,Z276⟩,⟨(R Z1019 u88 88),Z4718,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u100 Z2063 100),(R (R (R Z5279 u20 20) u38 38) u102 102),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2870,(R Z6595 u118 118),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z446 65),Z3882,(R (R Z7501 u88 88) u94 94),(R u65 Z446 65)⟩,⟨Z1198,Z4830,Z1198,Z1198⟩,⟨(R u108 Z2269 108),Z5410,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3096 u44 44),(R Z6829 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4156 u38 38) u102 102),(R Z7633 u94 94),(R u108 Z610 108)⟩,⟨(R u96 Z1439 96),(R (R Z4943 u38 38) u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5678 u38 38) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z6990 u94 94) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z139,Z3540,(R Z7171 u58 58),Z139⟩,⟨(R u96 (R u79 Z794 79) 96),Z4466,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u100 Z1860 100),Z5126,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2680,(R Z6167 u58 58),Z2680,Z2680⟩⟩,⟨⟨(R u15 Z320 15),Z3739,(R (R Z7319 u58 58) u88 88),(R u15 Z320 15)⟩,⟨Z1071,Z4747,Z1071,Z1071⟩,⟨Z2116,(R Z5307 u20 20),Z2116,Z2116⟩,⟨(R (R Z2908 u88 88) u118 118),Z6691,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z496,Z3990,(R (R Z7519 u88 88) u94 94),Z496⟩,⟨(R Z1285 u90 90),(R (R Z4870 u38 38) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2295,(R (R Z5475 u38 38) u102 102),Z2295,Z2295⟩,⟨Z3119,(R Z6882 u58 58),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z658 79),(R Z4204 u20 20),(R (R Z7703 u94 94) u118 118),(R u79 Z658 79)⟩,⟨(R u26 Z1506 26),Z4964,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2495,(R (R Z5798 u38 38) u102 102),Z2495,Z2495⟩,⟨(R u127 Z3296 127),(R (R Z7036 u58 58) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,Z7049,(R u1 Z5 1)⟩,⟨Z685,(R (R (R Z4220 u20 20) u38 38) u102 102),(R (R Z7716 u94 94) u118 118),Z685⟩,⟨(R u26 Z1517 26),Z4988,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2514 49),(R (R Z5803 u38 38) u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3547,(R Z7188 u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4492,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1867 100),(R (R Z5157 u38 38) u102 102),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2689 100),Z6223,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u79 Z340 79),Z3760,(R Z7346 u94 94),(R u79 Z340 79)⟩,⟨Z1077,Z4752,Z1077,Z1077⟩,⟨Z2130,(R Z5312 u20 20),Z2130,Z2130⟩,⟨(R u49 Z2927 49),Z6714,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z508 u90 90),(R (R Z4016 u38 38) u102 102),(R Z7524 u88 88),(R Z508 u90 90)⟩,⟨(R u26 Z1291 26),(R (R Z4875 u38 38) u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2318,(R (R Z5480 u38 38) u102 102),Z2318,Z2318⟩,⟨(R u63 Z3140 63),Z6891,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3372,(R (R Z7084 u88 88) u94 94),(R u65 Z28 65)⟩,⟨Z712,Z4267,(R Z7753 u58 58),Z712⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5033,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z5824,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z188,Z3596,(R Z7216 u94 94),Z188⟩,⟨Z935,(R (R Z4616 u38 38) u102 102),Z935,Z935⟩,⟨Z1989,Z5190,Z1989,Z1989⟩,⟨(R u113 Z2745 113),(R Z6379 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z375,Z3813,(R Z7404 u88 88),Z375⟩,⟨Z1093,(R Z4776 u20 20),Z1093,Z1093⟩,⟨Z2167,Z5350,Z2167,Z2167⟩,⟨Z3008,(R Z6746 u118 118),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z550 79),Z4069,(R Z7546 u88 88),(R u79 Z550 79)⟩,⟨Z1364,Z4901,Z1364,Z1364⟩,⟨Z2351,Z5506,Z2351,Z2351⟩,⟨(R Z3198 u58 58),Z6929,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3451,(R Z7121 u94 94),(R u1 Z45 1)⟩,⟨(R u15 Z737 15),Z4308,Z7799,(R u15 Z737 15)⟩,⟨Z1783,(R Z5069 u20 20),Z1783,Z1783⟩,⟨(R u113 Z2577 113),Z5870,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3665,(R Z7255 u118 118),(R u65 Z238 65)⟩,⟨Z999,Z4688,Z999,Z999⟩,⟨Z2030,(R Z5215 u20 20),Z2030,Z2030⟩,⟨(R u127 Z2837 127),(R Z6519 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3864,Z7470,(R u1 Z411 1)⟩,⟨Z1167,Z4795,Z1167,Z1167⟩,⟨Z2187,Z5393,Z2187,Z2187⟩,⟨(R u127 Z3061 127),(R (R Z6795 u88 88) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4120,(R Z7581 u94 94),(R Z591 u44 44)⟩,⟨(R u26 Z1397 26),(R Z4922 u20 20),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2386,Z5640,Z2386,Z2386⟩,⟨(R u63 Z3237 63),(R Z6956 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,Z7154,(R u1 Z92 1)⟩,⟨(R u15 Z765 15),Z4424,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5099,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2645,(R Z6047 u88 88),Z2645,Z2645⟩⟩,⟨⟨Z290,Z3708,(R (R Z7292 u58 58) u118 118),Z290⟩,⟨Z1025,Z4728,Z1025,Z1025⟩,⟨Z2083,(R (R (R Z5284 u20 20) u38 38) u102 102),Z2083,Z2083⟩,⟨Z2877,(R Z6627 u58 58),Z2877,Z2877⟩⟩,⟨⟨Z455,Z3922,(R Z7506 u88 88),Z455⟩,⟨(R (R Z1208 u20 20) u32 32),Z4835,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u108 Z2275 108),Z5416,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3106,(R (R Z6837 u94 94) u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z621 15),Z4173,(R Z7672 u58 58),(R u15 Z621 15)⟩,⟨Z1468,Z4948,Z1468,Z1468⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5704,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),Z7006,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3321,(R Z7054 u88 88),(R u1 Z9 1)⟩,⟨Z691,(R Z4236 u20 20),(R (R Z7728 u94 94) u118 118),Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4999,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),(R (R Z5807 u38 38) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z173,Z3564,(R Z7202 u88 88),Z173⟩,⟨Z864,Z4504,Z864,Z864⟩,⟨(R Z1894 u38 38),(R (R Z5161 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u100 Z2693 100),Z6267,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u79 Z346 79),Z3764,Z7363,(R u79 Z346 79)⟩,⟨Z1081,(R (R Z4759 u38 38) u102 102),Z1081,Z1081⟩,⟨Z2135,Z5320,Z2135,Z2135⟩,⟨(R u113 Z2943 113),Z6722,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z512,Z4036,(R (R Z7529 u88 88) u118 118),Z512⟩,⟨(R u26 Z1299 26),Z4881,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2328,Z5487,Z2328,Z2328⟩,⟨(R u127 Z3154 127),(R Z6900 u58 58),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,(R Z7089 u88 88),(R u65 Z32 65)⟩,⟨(R Z720 u94 94),(R (R Z4279 u38 38) u102 102),(R Z7764 u118 118),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5047,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,Z5833,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z200 1),Z3633,(R Z7227 u94 94),(R u1 Z200 1)⟩,⟨Z949,Z4636,Z949,Z949⟩,⟨Z2004,(R Z5195 u20 20),Z2004,Z2004⟩,⟨Z2768,(R (R Z6399 u58 58) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z379,Z3827,(R Z7412 u94 94),Z379⟩,⟨Z1108,(R Z4780 u20 20),Z1108,Z1108⟩,⟨Z2171,Z5357,Z2171,Z2171⟩,⟨(R Z3015 u90 90),Z6754,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4086 u38 38) u102 102),(R (R Z7551 u58 58) u88 88),(R u79 Z557 79)⟩,⟨Z1371,Z4905,Z1371,Z1371⟩,⟨Z2358,Z5594,Z2358,Z2358⟩,⟨(R Z3203 u58 58),(R Z6935 u94 94),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,Z7128,(R u65 Z65 65)⟩,⟨(R u79 Z743 79),Z4312,(R Z7814 u58 58),(R u79 Z743 79)⟩,⟨(R Z1789 u36 36),(R (R Z5079 u38 38) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2596 49),Z5963,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z261,Z3682,(R Z7270 u118 118),Z261⟩,⟨Z1006,Z4698,Z1006,Z1006⟩,⟨Z2050,(R (R (R Z5238 u20 20) u38 38) u102 102),Z2050,Z2050⟩,⟨(R u127 Z2847 127),(R Z6563 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3874,(R Z7486 u118 118),(R u1 Z423 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4801,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2214 u44 44),Z5400,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3071,(R Z6799 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z601 108),Z4130,(R Z7604 u58 58),(R u108 Z601 108)⟩,⟨(R u96 Z1425 96),(R Z4933 u20 20),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2395 u102 102),Z5649,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3244 63),(R Z6971 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,Z7159,(R u65 Z117 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4448,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5118 u38 38) u102 102),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R Z2669 u20 20),(R Z6113 u88 88),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R Z297 u102 102),Z3719,(R (R Z7309 u88 88) u94 94),(R Z297 u102 102)⟩,⟨Z1048,(R Z4734 u20 20),Z1048,Z1048⟩,⟨Z2105,(R Z5293 u20 20),Z2105,Z2105⟩,⟨Z2882,(R Z6645 u118 118),Z2882,Z2882⟩⟩,⟨⟨Z472,Z3976,(R (R Z7511 u58 58) u88 88),Z472⟩,⟨Z1254,Z4842,Z1254,Z1254⟩,⟨(R u108 Z2280 108),Z5439,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3111 108),Z6865,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z643,Z4180,(R Z7688 u94 94),Z643⟩,⟨Z1490,Z4954,Z1490,Z1490⟩,⟨(R Z2475 u44 44),(R (R Z5790 u38 38) u102 102),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3270 63),Z7019,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,(R Z7067 u58 58),(R u65 Z20 65)⟩,⟨Z695,(R Z4244 u20 20),Z7733,Z695⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R (R Z5023 u38 38) u102 102),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2528 113),(R (R Z5812 u38 38) u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z178,Z3575,(R Z7206 u88 88),Z178⟩,⟨Z906,(R (R Z4592 u38 38) u102 102),Z906,Z906⟩,⟨(R Z1918 u102 102),Z5166,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2706 49),Z6327,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z356,Z3774,Z7380,Z356⟩,⟨Z1085,Z4764,Z1085,Z1085⟩,⟨Z2145,Z5326,Z2145,Z2145⟩,⟨(R u113 Z2953 113),Z6731,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4044,(R Z7535 u88 88),(R u15 Z519 15)⟩,⟨(R (R u26 Z1311 26) u58 58),Z4891,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2339,Z5493,Z2339,Z2339⟩,⟨(R u127 Z3165 127),Z6907,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3399,(R (R Z7094 u58 58) u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z726 15),Z4296,(R (R Z7768 u58 58) u118 118),(R u15 Z726 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5053,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2547 49),Z5843,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3641,(R Z7239 u94 94),(R u1 Z213 1)⟩,⟨Z960,Z4644,Z960,Z960⟩,⟨Z2016,(R Z5201 u20 20),Z2016,Z2016⟩,⟨(R Z2777 u38 38),(R Z6445 u58 58),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z392,Z3831,(R Z7435 u94 94),Z392⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z4784,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u108 Z2175 108),Z5362,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3025 63),(R Z6765 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z576,Z4098,(R (R Z7556 u58 58) u88 88),Z576⟩,⟨Z1382,(R (R Z4912 u38 38) u102 102),Z1382,Z1382⟩,⟨Z2367,(R (R Z5621 u38 38) u102 102),Z2367,Z2367⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6946 u88 88),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,Z7139,(R u65 Z69 65)⟩,⟨(R u79 Z748 79),(R (R Z4336 u38 38) u102 102),(R Z7829 u58 58),(R u79 Z748 79)⟩,⟨(R u100 Z1799 100),Z5085,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2621 113),Z5991,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3688,(R Z7277 u58 58),(R Z272 u38 38)⟩,⟨Z1016,Z4710,Z1016,Z1016⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5254 u20 20),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2855,Z6579,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z437 65),Z3879,(R Z7498 u88 88),(R u65 Z437 65)⟩,⟨Z1185,Z4811,Z1185,Z1185⟩,⟨(R u108 Z2223 108),Z5406,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3093 u58 58),(R (R Z6805 u58 58) u88 88),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u108 Z606 108),Z4142,(R Z7629 u58 58),(R u108 Z606 108)⟩,⟨Z1429,Z4937,Z1429,Z1429⟩,⟨(R Z2399 u102 102),(R (R Z5675 u38 38) u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3250 127),(R Z6984 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3525,(R Z7168 u118 118),(R u65 Z128 65)⟩,⟨(R u79 Z791 79),Z4458,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u100 Z1857 100),Z5122,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6143,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u15 Z305 15),Z3733,(R Z7316 u88 88),(R u15 Z305 15)⟩,⟨Z1057,(R (R Z4742 u38 38) u102 102),Z1057,Z1057⟩,⟨Z2110,(R Z5299 u20 20),Z2110,Z2110⟩,⟨Z2891,(R Z6667 u118 118),Z2891,Z2891⟩⟩,⟨⟨Z481,(R Z3984 u20 20),(R (R Z7515 u88 88) u94 94),Z481⟩,⟨Z1280,Z4848,Z1280,Z1280⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5450,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3115,(R Z6873 u58 58),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z648 79),(R Z4190 u20 20),(R (R Z7695 u94 94) u118 118),(R u79 Z648 79)⟩,⟨(R (R Z1497 u94 94) u95 95),Z4961,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R Z2479 u44 44),(R (R Z5795 u38 38) u102 102),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3293 127),(R Z7032 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,(R Z7080 u118 118),(R u65 Z24 65)⟩,⟨Z704,Z4262,(R Z7747 u58 58),Z704⟩,⟨Z1659,(R (R Z5027 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2532 113),(R (R Z5816 u38 38) u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z184,Z3589,(R Z7211 u88 88),Z184⟩,⟨(R Z914 u90 90),(R (R Z4606 u38 38) u102 102),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1923,Z5176,Z1923,Z1923⟩,⟨(R u113 Z2738 113),(R Z6363 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z365,Z3799,(R Z7399 u88 88),Z365⟩,⟨Z1089,(R Z4768 u20 20),Z1089,Z1089⟩,⟨(R u108 Z2163 108),Z5345,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2961,Z6738,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z539 79),(R Z4053 u20 20),(R Z7542 u88 88),(R u79 Z539 79)⟩,⟨Z1349,Z4897,Z1349,Z1349⟩,⟨Z2345,Z5501,Z2345,Z2345⟩,⟨Z3185,(R Z6915 u118 118),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3433,(R Z7117 u58 58),(R u1 Z41 1)⟩,⟨(R u15 Z731 15),Z4300,(R Z7781 u58 58),(R u15 Z731 15)⟩,⟨(R u100 Z1753 100),(R Z5058 u20 20),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2570 113),Z5855,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3649,(R Z7245 u94 94),(R u65 Z227 65)⟩,⟨Z966,Z4664,Z966,Z966⟩,⟨Z2025,(R Z5206 u20 20),Z2025,Z2025⟩,⟨(R u63 Z2814 63),Z6467,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z403 u88 88),Z3859,(R (R Z7442 u94 94) u118 118),(R Z403 u88 88)⟩,⟨Z1135,Z4791,Z1135,Z1135⟩,⟨Z2179,(R (R Z5386 u38 38) u102 102),Z2179,Z2179⟩,⟨(R u127 Z3050 127),Z6790,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4110,(R (R Z7564 u88 88) u118 118),(R Z587 u44 44)⟩,⟨(R Z1390 u95 95),Z4918,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2378,Z5628,Z2378,Z2378⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6950 u88 88),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨Z88,Z3491,Z7146,Z88⟩,⟨(R u15 Z759 15),Z4354,(R Z7839 u58 58),(R u15 Z759 15)⟩,⟨(R u100 Z1845 100),(R (R Z5093 u38 38) u102 102),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2633 113),Z6015,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z281,Z3696,(R Z7288 u118 118),Z281⟩,⟨Z1020,Z4720,Z1020,Z1020⟩,⟨Z2064,(R (R (R Z5280 u20 20) u38 38) u102 102),Z2064,Z2064⟩,⟨Z2871,(R Z6599 u58 58),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z447 65),Z3883,(R Z7502 u88 88),(R u65 Z447 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z4831,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5412,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R (R Z3097 u44 44) u58 58),(R Z6830 u94 94),(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u108 Z611 108),Z4160,(R (R Z7641 u94 94) u118 118),(R u108 Z611 108)⟩,⟨(R Z1444 u90 90),Z4944,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5679 u38 38) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z6991 u58 58) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z141,Z3542,(R (R Z7172 u58 58) u118 118),Z141⟩,⟨(R u49 (R u1 Z821 1) 49),Z4468,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z5129 u38 38) u102 102),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u100 Z2683 100),(R Z6177 u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u79 Z328 79),Z3746,(R Z7321 u94 94),(R u79 Z328 79)⟩,⟨Z1072,Z4748,Z1072,Z1072⟩,⟨Z2119,(R Z5308 u20 20),Z2119,Z2119⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6697 u58 58),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z498,Z3998,(R (R (R Z7520 u88 88) u94 94) u118 118),Z498⟩,⟨(R Z1286 u90 90),(R (R Z4871 u38 38) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2300,(R (R Z5476 u38 38) u102 102),Z2300,Z2300⟩,⟨Z3124,(R (R Z6883 u58 58) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),(R Z4208 u20 20),(R (R Z7710 u94 94) u118 118),(R u79 Z659 79)⟩,⟨(R u26 Z1507 26),Z4965,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2504,(R (R Z5799 u38 38) u102 102),Z2504,Z2504⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7039 u88 88),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,Z7050,(R u1 Z6 1)⟩,⟨Z688,(R Z4224 u20 20),(R (R Z7717 u58 58) u94 94),Z688⟩,⟨(R u26 Z1518 26),Z4990,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2515 49),(R (R Z5804 u38 38) u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3550,(R Z7191 u94 94),(R (R Z165 u20 20) u36 36)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4496,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R (R Z5158 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u100 Z2690 100),(R Z6231 u58 58),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u79 Z341 79),Z3761,(R Z7349 u94 94),(R u79 Z341 79)⟩,⟨Z1078,Z4753,Z1078,Z1078⟩,⟨Z2131,Z5314,Z2131,Z2131⟩,⟨(R u49 Z2930 49),(R Z6717 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z509 u90 90),Z4018,(R Z7525 u88 88),(R Z509 u90 90)⟩,⟨(R u26 Z1293 26),Z4876,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2319,Z5481,Z2319,Z2319⟩,⟨(R u127 Z3151 127),Z6894,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3373,(R Z7085 u88 88),(R u65 Z29 65)⟩,⟨Z715,Z4268,Z7755,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5035,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),Z5826,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z194,Z3613,Z7220,Z194⟩,⟨(R Z940 u20 20),(R (R Z4620 u38 38) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1990,Z5191,Z1990,Z1990⟩,⟨(R Z2750 u118 118),(R Z6387 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z376,Z3816,(R Z7407 u88 88),Z376⟩,⟨Z1094,(R Z4777 u20 20),Z1094,Z1094⟩,⟨Z2168,Z5351,Z2168,Z2168⟩,⟨Z3012,(R Z6747 u58 58),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z551 79),Z4072,(R Z7548 u88 88),(R u79 Z551 79)⟩,⟨Z1366,Z4902,Z1366,Z1366⟩,⟨Z2352,Z5507,Z2352,Z2352⟩,⟨(R Z3199 u58 58),(R Z6930 u118 118),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,(R Z7125 u94 94),(R u65 Z62 65)⟩,⟨(R u15 Z739 15),Z4309,Z7800,(R u15 Z739 15)⟩,⟨(R Z1786 u36 36),(R Z5070 u20 20),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2593 u118 118),Z5871,(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3668,(R Z7256 u58 58),(R u65 Z239 65)⟩,⟨Z1000,Z4692,Z1000,Z1000⟩,⟨Z2038,(R Z5218 u20 20),Z2038,Z2038⟩,⟨(R u127 Z2840 127),Z6535,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3866,Z7471,(R u1 Z414 1)⟩,⟨Z1168,Z4797,Z1168,Z1168⟩,⟨Z2189,Z5395,Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R Z6796 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z594,(R Z4124 u20 20),(R (R Z7586 u94 94) u118 118),Z594⟩,⟨(R u26 Z1398 26),(R Z4925 u20 20),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2387,Z5643,Z2387,Z2387⟩,⟨(R u63 Z3238 63),(R (R Z6957 u88 88) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3501,Z7155,(R u1 Z104 1)⟩,⟨(R u15 Z767 15),(R (R Z4436 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1850 100),Z5100,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2647,(R Z6099 u58 58),Z2647,Z2647⟩⟩,⟨⟨Z294,Z3710,(R Z7296 u94 94),Z294⟩,⟨Z1037,Z4730,Z1037,Z1037⟩,⟨Z2084,(R Z5288 u20 20),Z2084,Z2084⟩,⟨Z2878,Z6631,Z2878,Z2878⟩⟩,⟨⟨Z459,(R (R Z3938 u38 38) u102 102),(R Z7508 u88 88),Z459⟩,⟨Z1235,Z4836,Z1235,Z1235⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5417,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u108 Z3107 108),(R (R Z6838 u58 58) u94 94),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4175,(R Z7684 u58 58),(R u15 Z622 15)⟩,⟨Z1469,Z4950,Z1469,Z1469⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5705,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7007 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3324,(R Z7057 u94 94),(R u1 Z12 1)⟩,⟨Z692,(R Z4238 u20 20),(R (R Z7729 u58 58) u94 94),Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5001,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),(R (R Z5808 u38 38) u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3566,(R Z7203 u88 88),(R u100 Z174 100)⟩,⟨(R Z887 u20 20),Z4508,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1896 u38 38),(R (R Z5162 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2695,Z6271,Z2695,Z2695⟩⟩,⟨⟨Z349,Z3765,Z7366,Z349⟩,⟨Z1082,Z4760,Z1082,Z1082⟩,⟨Z2136,Z5321,Z2136,Z2136⟩,⟨(R u113 Z2946 113),Z6727,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z513 15),Z4038,(R (R Z7530 u58 58) u88 88),(R u15 Z513 15)⟩,⟨(R u26 Z1300 26),Z4886,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2329,Z5490,Z2329,Z2329⟩,⟨(R u127 Z3162 127),Z6902,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3392,(R Z7091 u88 88),(R u65 Z34 65)⟩,⟨(R Z721 u94 94),(R (R Z4280 u38 38) u102 102),(R Z7765 u58 58),(R Z721 u94 94)⟩,⟨Z1712,Z5050,Z1712,Z1712⟩,⟨(R u49 Z2542 49),Z5834,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3635,(R Z7236 u118 118),(R u1 Z201 1)⟩,⟨Z950,Z4637,Z950,Z950⟩,⟨Z2006,(R Z5196 u20 20),Z2006,Z2006⟩,⟨(R Z2774 u38 38),Z6411,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z380,Z3828,(R Z7422 u58 58),Z380⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z4781 u20 20),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2172,Z5359,Z2172,Z2172⟩,⟨(R Z3016 u90 90),Z6761,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z562,(R (R Z4087 u38 38) u102 102),(R Z7553 u88 88),Z562⟩,⟨Z1375,Z4906,Z1375,Z1375⟩,⟨Z2360,(R (R Z5617 u38 38) u102 102),Z2360,Z2360⟩,⟨Z3209,Z6939,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3460,Z7134,(R u65 Z66 65)⟩,⟨(R u79 Z744 79),Z4318,(R (R Z7817 u58 58) u118 118),(R u79 Z744 79)⟩,⟨(R u100 Z1796 100),Z5080,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2597 49),Z5967,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3683,Z7274,(R Z269 u38 38)⟩,⟨Z1010,Z4700,Z1010,Z1010⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5249 u20 20) u38 38) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2849 127),(R Z6567 u58 58),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3875,(R (R Z7490 u88 88) u94 94),(R u1 Z424 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z4804 u38 38) u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 Z2217 108),Z5401,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3080,(R Z6802 u88 88),Z3080,Z3080⟩⟩,⟨⟨Z603,Z4132,(R Z7611 u58 58),Z603⟩,⟨(R u96 Z1426 96),(R Z4934 u20 20),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2396 u102 102),Z5650,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3247 63),(R Z6980 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,(R Z7161 u118 118),(R u65 Z118 65)⟩,⟨(R u79 Z788 79),Z4452,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1854 100),Z5119,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6115 u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R Z298 u102 102),Z3721,(R Z7310 u88 88),(R Z298 u102 102)⟩,⟨Z1051,Z4735,Z1051,Z1051⟩,⟨Z2107,(R Z5294 u20 20),Z2107,Z2107⟩,⟨Z2883,(R Z6647 u118 118),Z2883,Z2883⟩⟩,⟨⟨(R u26 Z473 26),Z3978,(R (R Z7512 u88 88) u94 94),(R u26 Z473 26)⟩,⟨Z1273,Z4844,Z1273,Z1273⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5440,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3112,(R Z6867 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z645 79),Z4184,(R Z7690 u94 94),(R u79 Z645 79)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z4957 u38 38) u102 102),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R Z2476 u44 44),(R (R Z5792 u38 38) u102 102),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3272 63),(R Z7020 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R Z7068 u88 88),(R u65 Z21 65)⟩,⟨Z696,(R Z4248 u20 20),Z7737,Z696⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z5024 u38 38) u102 102),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2529 113),(R (R Z5813 u38 38) u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z179,Z3577,(R Z7207 u88 88),Z179⟩,⟨(R Z911 u90 90),(R (R Z4596 u38 38) u102 102),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1919 u102 102),Z5168,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2707 49),(R Z6347 u58 58),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z359,Z3793,(R Z7381 u118 118),Z359⟩,⟨Z1086,Z4765,Z1086,Z1086⟩,⟨Z2154,Z5340,Z2154,Z2154⟩,⟨(R u113 Z2955 113),(R Z6734 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4046,(R Z7536 u88 88),(R u15 Z524 15)⟩,⟨(R (R u26 Z1314 26) u58 58),Z4893,(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨Z2342,Z5495,Z2342,Z2342⟩,⟨(R u127 Z3166 127),Z6908,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,Z7100,(R u1 Z38 1)⟩,⟨(R u15 Z727 15),Z4297,Z7778,(R u15 Z727 15)⟩,⟨(R Z1736 u36 36),Z5054,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2548 49),Z5847,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,(R Z7240 u94 94),(R u65 Z221 65)⟩,⟨Z961,Z4648,Z961,Z961⟩,⟨Z2019,(R Z5202 u20 20),Z2019,Z2019⟩,⟨(R Z2778 u38 38),(R Z6447 u58 58),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z394,Z3832,(R Z7436 u94 94),Z394⟩,⟨Z1129,Z4786,Z1129,Z1129⟩,⟨(R u108 Z2176 108),(R (R Z5382 u38 38) u102 102),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3031 63),(R Z6768 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z579,Z4100,(R Z7561 u88 88),Z579⟩,⟨Z1387,Z4913,Z1387,Z1387⟩,⟨(R Z2370 u38 38),(R (R Z5622 u38 38) u102 102),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3226 u94 94),(R Z6947 u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,(R Z7143 u118 118),(R u65 Z70 65)⟩,⟨(R u79 Z751 79),Z4338,(R Z7830 u118 118),(R u79 Z751 79)⟩,⟨(R u100 Z1800 100),Z5086,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2622 113),Z5995,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3689,(R Z7281 u118 118),(R Z273 u38 38)⟩,⟨(R Z1017 u88 88),Z4712,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u100 Z2061 100),(R (R (R Z5277 u20 20) u38 38) u102 102),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2859,Z6587,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R (R Z7499 u88 88) u118 118),(R u65 Z440 65)⟩,⟨Z1186,Z4812,Z1186,Z1186⟩,⟨Z2229,Z5407,Z2229,Z2229⟩,⟨(R (R Z3094 u44 44) u58 58),(R Z6816 u118 118),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u108 Z607 108),Z4144,(R Z7631 u58 58),(R u108 Z607 108)⟩,⟨(R u96 Z1437 96),Z4939,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R Z2400 u102 102),(R (R Z5676 u38 38) u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3251 127),(R Z6985 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3536,(R Z7169 u58 58),(R u65 Z129 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4460,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5123,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2678,Z6159,Z2678,Z2678⟩⟩,⟨⟨(R u15 Z308 15),Z3735,(R Z7317 u88 88),(R u15 Z308 15)⟩,⟨Z1058,Z4743,Z1058,Z1058⟩,⟨Z2113,(R Z5300 u20 20),Z2113,Z2113⟩,⟨(R Z2906 u118 118),(R Z6669 u58 58),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z486,Z3986,(R (R Z7516 u88 88) u94 94),Z486⟩,⟨(R Z1282 u90 90),(R (R Z4868 u38 38) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5452,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u108 Z3116 108),(R Z6880 u58 58),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4192 u20 20),(R (R Z7696 u58 58) u94 94),(R u79 Z656 79)⟩,⟨(R Z1499 u95 95),Z4962,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u108 Z2491 108),(R (R Z5796 u38 38) u102 102),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7034 u118 118),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3355,(R Z7081 u58 58),(R u65 Z25 65)⟩,⟨Z706,Z4264,Z7750,Z706⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5028 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2533 113),Z5817,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3591,(R Z7212 u88 88),(R u100 Z185 100)⟩,⟨(R Z915 u90 90),(R (R Z4608 u38 38) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1977,Z5177,Z1977,Z1977⟩,⟨(R u113 Z2739 113),(R Z6364 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z366,Z3800,(R (R Z7400 u88 88) u94 94),Z366⟩,⟨Z1090,(R Z4769 u20 20),Z1090,Z1090⟩,⟨(R u108 Z2164 108),Z5346,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2992,Z6741,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z543 79),(R Z4056 u20 20),(R Z7543 u88 88),(R u79 Z543 79)⟩,⟨Z1350,Z4898,Z1350,Z1350⟩,⟨Z2347,Z5503,Z2347,Z2347⟩,⟨Z3186,(R Z6916 u58 58),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3434,(R Z7118 u94 94),(R u1 Z42 1)⟩,⟨(R u15 Z732 15),Z4302,Z7783,(R u15 Z732 15)⟩,⟨(R Z1763 u102 102),(R (R (R Z5064 u20 20) u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2571 113),Z5859,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,(R (R Z7246 u94 94) u118 118),(R u65 Z232 65)⟩,⟨Z967,Z4676,Z967,Z967⟩,⟨Z2027,(R Z5207 u20 20),Z2027,Z2027⟩,⟨(R u63 Z2815 63),(R Z6495 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z404 u88 88),Z3860,(R (R Z7443 u58 58) u94 94),(R Z404 u88 88)⟩,⟨Z1136,Z4792,Z1136,Z1136⟩,⟨Z2180,(R (R Z5387 u38 38) u102 102),Z2180,Z2180⟩,⟨(R u127 Z3051 127),(R Z6791 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4112,(R (R Z7565 u58 58) u88 88),(R Z588 u44 44)⟩,⟨(R Z1392 u95 95),Z4919,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2380,Z5629,Z2380,Z2380⟩,⟨(R u63 Z3233 63),(R Z6951 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,(R Z7150 u118 118),(R u1 Z89 1)⟩,⟨(R u15 Z760 15),Z4356,(R Z7850 u58 58),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5094,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2634 113),Z6019,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z284,Z3697,(R Z7289 u58 58),Z284⟩,⟨(R Z1021 u88 88),Z4722,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u100 Z2073 100),(R (R (R Z5281 u20 20) u38 38) u102 102),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2872,Z6603,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z449 65),Z3884,(R Z7503 u88 88),(R u65 Z449 65)⟩,⟨(R (R Z1204 u20 20) u32 32),Z4832,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u108 Z2272 108),Z5413,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3100 108),(R Z6832 u94 94),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z612,Z4164,(R (R Z7642 u58 58) u94 94),Z612⟩,⟨Z1447,Z4945,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5694,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),Z6997,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z146,Z3543,(R Z7174 u88 88),Z146⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4480 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5131,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2684,Z6195,Z2684,Z2684⟩⟩,⟨⟨(R u79 Z331 79),Z3756,(R Z7331 u58 58),(R u79 Z331 79)⟩,⟨Z1074,Z4749,Z1074,Z1074⟩,⟨Z2121,(R Z5309 u20 20),Z2121,Z2121⟩,⟨(R Z2910 u88 88),(R Z6707 u58 58),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z503,Z4000,(R (R (R Z7521 u58 58) u88 88) u94 94),Z503⟩,⟨Z1287,(R (R Z4872 u38 38) u102 102),Z1287,Z1287⟩,⟨Z2302,(R (R Z5477 u38 38) u102 102),Z2302,Z2302⟩,⟨(R u63 Z3127 63),Z6884,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4217 u20 20) u38 38) u102 102),(R (R Z7711 u58 58) u94 94),(R u79 Z660 79)⟩,⟨Z1508,Z4979,Z1508,Z1508⟩,⟨(R u49 Z2509 49),(R (R Z5800 u38 38) u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3298 127),(R Z7042 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37316 ok37316)
