import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s33296 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309875) (lf 7748524331441874059332) (lf 90117)) (node (lf 10994736874783114616842) (lf 136352864600136) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 15638012041) (lf 120959097602084) (lf 15638012041) (lf 15638012041)) (node (lf 1080994218402152620) (lf 1062926485121630220) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 2885902347) (lf 3211625) (lf 2885902347) (lf 2885902347)) (node (lf 63225878454323) (lf 9150593961442522431532) (lf 63225878454323) (lf 63225878454323)) (node (lf 7852498965) (lf 945860937456959544) (lf 7852498965) (lf 7852498965)) (node (lf 139104933028069) (lf 107756703416340) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422724115) (lf 8265006115321614434320) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 136352327729216) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232520860) (lf 630578717038575624) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846250171) (lf 111055640952868) (lf 16846250171) (lf 16846250171))) (node (node (lf 990879889489084556) (lf 8265105201110486532124) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 532543) (lf 1004393985764278284) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 1098953083654209544) (lf 16577781959) (lf 16577781959)) (node (lf 17249050849) (lf 1044932977064640562) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483101701) (lf 3277117) (lf 8560280150977884684358) (lf 2483101701)) (node (lf 59926403964965) (lf 138553498501216) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322920488879339945998) (lf 1004410480183771174) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040714415) (lf 9002956940865608237068) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887652990688889487364) (lf 3375481) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 837769598330101906) (lf 8264961099116549947444) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 15101255881) (lf 127558314950716) (lf 15101255881) (lf 15101255881)) (node (lf 16712130791) (lf 990900775847247892) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 100066027552796) (lf 5838921751) (lf 5838921751)) (node (lf 12416639157) (lf 119860592590926) (lf 12416639157) (lf 12416639157)) (node (lf 1843421) (lf 891787497707831304) (lf 1843421) (lf 1843421)) (node (lf 139105067245805) (lf 1098987168514752548) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1269911) (lf 138550008840236) (lf 1269911) (lf 1269911)) (node (lf 17248559289) (lf 14965571604) (lf 17248559289) (lf 17248559289)) (node (lf 136905372803301) (lf 9003056017858387312648) (lf 136905372803301) (lf 136905372803301)) (node (lf 3350935) (lf 9003001997752602951730) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 8707908158857985982556) (lf 4764803079)) (node (lf 11142328850567594852390) (lf 8264952087519248678956) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16175079625) (lf 1004410480452206634) (lf 16175079625) (lf 16175079625)) (node (lf 17248952557) (lf 120952453365780) (lf 17248952557) (lf 17248952557))) (node (node (lf 3154255887) (lf 85771570872336) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286629) (lf 117659824472116) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510733439179) (lf 1099000917779185732) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872496543863466164280) (lf 1062977062656868372) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1515657) (lf 9297933718055750565916) (lf 1515657) (lf 1515657)) (node (lf 138001260109995) (lf 12818571300) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 1062924286098178056) (lf 1990891) (lf 1990891)) (node (lf 1007735) (lf 8117369124431514189862) (lf 1007735) (lf 1007735))) (node (node (lf 10805813393) (lf 131953475846196) (lf 10805813393) (lf 10805813393)) (node (lf 113812943986823) (lf 111063492804628) (lf 113812943986823) (lf 113812943986823)) (node (lf 8255266891) (lf 747674506507878412) (lf 8255266891) (lf 8255266891)) (node (lf 3326229) (lf 9002902921859335503928) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1188959098322862084) (lf 3359067) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12953444497) (lf 8043645201829859950636) (lf 12953444497) (lf 12953444497)) (node (lf 12470512453668972421138) (lf 1004410480989077554) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16443662515) (lf 97860561813524) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224988445433233416) (lf 123154966773776) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16376070325) (lf 105565599039546) (lf 16376070325) (lf 16376070325)) (node (lf 68725987057755) (lf 1044950575089516626) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956185273) (lf 1062942977795899428) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8043618171440365453450) (lf 9297996768450533867548) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 891817738707189768) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443613413) (lf 828737102253850632) (lf 16443613413) (lf 16443613413)) (node (lf 1958111) (lf 990885382684377130) (lf 1958111) (lf 1958111))) (node (node (lf 56628540203047) (lf 131953878499386) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 105014500835364) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930605) (lf 765688906493804556) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326247) (lf 1062958370958917692) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 8560199085085080240196) (lf 155659)) (node (lf 102815948431499) (lf 1785946) (lf 102815948431499) (lf 102815948431499)) (node (lf 1486246157188972619) (lf 129755190755364) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1957999) (lf 8117450174931155845132) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 3195245) (lf 11476770955) (lf 11476770955)) (node (lf 63225878437907) (lf 7379508373079091216430) (lf 63225878437907) (lf 63225878437907)) (node (lf 1761367) (lf 107764957872188) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863588) (lf 120952453562388) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570453523) (lf 119856431841296) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 9298167925027583557696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 7231754255613330292744) (lf 778327) (lf 778327)) (node (lf 68727732084845) (lf 129749620326436) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 120957017759884) (lf 98967589650476) (lf 120957017759884) (lf 120957017759884)) (node (lf 1581247) (lf 105012756185100) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 8707745983091911983112) (lf 1908841) (lf 1908841)) (node (lf 17248952545) (lf 8560172053591711318066) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 9003074066341757288518) (lf 4630618117)) (node (lf 33538124849165) (lf 6641611587432091074604) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197967) (lf 945860936248999974) (lf 13893197967) (lf 13893197967)) (node (lf 70926084186217) (lf 8707908114877520871436) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 95117487743115) (lf 3506553) (lf 95117487743115) (lf 95117487743115)) (node (lf 1089973376620322962) (lf 8264979113515059462196) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 2040023) (lf 891820491177246788) (lf 2040023) (lf 2040023)) (node (lf 16577880247) (lf 945866977925742612) (lf 16577880247) (lf 16577880247))) (node (node (lf 1761431) (lf 1277980) (lf 1761431) (lf 1761431)) (node (lf 16711622839) (lf 123159664394326) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 1044909887320129544) (lf 843877) (lf 843877)) (node (lf 141304224719069) (lf 1044950569250865188) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237135) (lf 109962840309806) (lf 1237135) (lf 1237135)) (node (lf 125907571875973) (lf 122606955347988) (lf 125907571875973) (lf 125907571875973)) (node (lf 1117024664621465828) (lf 765688905285664780) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293449) (lf 891813885987225656) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3293515) (lf 9597689991) (lf 9597689991)) (node (lf 11745452175) (lf 100067101294636) (lf 11745452175) (lf 11745452175)) (node (lf 131956429406408) (lf 945860936517435434) (lf 131956429406408) (lf 131956429406408)) (node (lf 2105585) (lf 801731996492808212) (lf 2105585) (lf 2105585))) (node (node (lf 9731956871) (lf 85771570872336) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864357) (lf 136351522422836) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733373595) (lf 1044943978019749958) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130805) (lf 801731996492808228) (lf 16712130805) (lf 16712130805))) (node (node (lf 6107144219) (lf 6862999529118679597084) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998078634) (lf 129755190755423) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852597349) (lf 765686707470549000) (lf 7852597349) (lf 7852597349)) (node (lf 2105595) (lf 1062940778772791334) (lf 2105595) (lf 2105595))) (node (node (lf 1581217) (lf 109963377180726) (lf 1581217) (lf 1581217)) (node (lf 118211393151111) (lf 120959097602068) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846266603) (lf 882782497342259212) (lf 16846266603) (lf 16846266603)) (node (lf 3359007) (lf 9003002001051137835064) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188989885118226436) (lf 3375457) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 16174817453) (lf 109962706092076) (lf 16174817453) (lf 16174817453)) (node (lf 119861130453138) (lf 990896933328093234) (lf 119861130453138) (lf 119861130453138)) (node (lf 16846315699) (lf 1044932977064558612) (lf 16846315699) (lf 16846315699))) (node (node (lf 79724190736521) (lf 94567664025616) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508519) (lf 109963645616186) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725718605853) (lf 1099000918718709842) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056315) (lf 891810587452260388) (lf 2056315) (lf 2056315))) (node (node (lf 18143888187405) (lf 8265006121918684200988) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738221912093) (lf 1004418174752014344) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892455) (lf 7748461248061741924360) (lf 1892455) (lf 1892455)) (node (lf 8658067577) (lf 8560172049193664806954) (lf 8658067577) (lf 8658067577))) (node (node (lf 127005875364007) (lf 1572928) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012103) (lf 122607492284452) (lf 15638012103) (lf 15638012103)) (node (lf 13429788193594314407980) (lf 8707628891700623392780) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3260715) (lf 1098989367538040892) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 9002956971651933814852) (lf 1204357)) (node (lf 837765199746654346) (lf 2064508) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 129207314800843) (lf 860280998456541222) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 8560181039900245147660) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476885643) (lf 3375473) (lf 11476885643) (lf 11476885643)) (node (lf 11289920815357093109778) (lf 9150422825756193669166) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12618104422856248573974) (lf 111063492804668) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135041812513980596) (lf 891820483057057812) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161240211) (lf 8265105194513416765456) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 119860189937736) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 8707493781512778776584) (lf 1827031) (lf 1827031)) (node (lf 70926889492541) (lf 990899676335603748) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 221199) (lf 109962706092076) (lf 221199) (lf 221199)) (node (lf 1581121) (lf 945860934504169484) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044900) (lf 9002902895471056437256) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162371) (lf 9002902918560800620594) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 8560280153176907939914) (lf 9463472261)) (node (lf 11611234445) (lf 95669054717996) (lf 11611234445) (lf 11611234445)) (node (lf 131405532717255) (lf 1044940128051331110) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200723048) (lf 93461307228180) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339638579221) (lf 7896071253637961613364) (lf 31339638579221) (lf 31339638579221)) (node (lf 136354475983048) (lf 945863686705791044) (lf 136354475983048) (lf 136354475983048)) (node (lf 9150697582724241866934) (lf 1098989367538040852) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 123155772080156) (lf 14429642887) (lf 14429642887)) (node (lf 16711688377) (lf 138553095848026) (lf 16711688377) (lf 16711688377)) (node (lf 942183) (lf 801715503818375176) (lf 942183) (lf 942183)) (node (lf 1153060609606975724) (lf 1062970465587003428) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8191210140627507527822) (lf 100067638165556) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 125357748953220) (lf 12818284564) (lf 125357748953220) (lf 125357748953220)) (node (lf 1117024664621449416) (lf 882782497342128140) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3244301) (lf 1098979471933276216) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 11208351879) (lf 11208351879)) (node (lf 16040452239) (lf 7379535393577343860780) (lf 16040452239) (lf 16040452239)) (node (lf 1080987069697294480) (lf 1044957720505810986) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7986896979) (lf 891803990382395412) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892706443) (lf 98965710602256) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299797) (lf 7379562420672666271798) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407790235) (lf 1099000917913403462) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130745) (lf 1062940778772611108) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537361547) (lf 8264952078723155656732) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026797) (lf 860278797419986952) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693637) (lf 8707628889501600137224) (lf 7315693637) (lf 7315693637)) (node (lf 2105535) (lf 8707755006783841157158) (lf 2105535) (lf 2105535))) (node (node (lf 15101075617) (lf 136351656640566) (lf 15101075617) (lf 15101075617)) (node (lf 1035941177416278150) (lf 127550328922132) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040943787) (lf 1044912086343516172) (lf 16040943787) (lf 16040943787)) (node (lf 3227941) (lf 891820483057057852) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13490004101) (lf 3490145) (lf 13490004101) (lf 13490004101)) (node (lf 131954281660588) (lf 113261241024556) (lf 131954281660588) (lf 131954281660588)) (node (lf 6241804357) (lf 1098983324385181746) (lf 6241804357) (lf 6241804357)) (node (lf 8389599349) (lf 882806686598234132) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731940489) (lf 7084360451406527102992) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407855638) (lf 109964048269376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369885) (lf 1062972122370768988) (lf 8389369885) (lf 8389369885)) (node (lf 8255135803) (lf 1098976173398310948) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237020685) (lf 8265042150715703230492) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810925) (lf 1098953083654234120) (lf 68723570810925) (lf 68723570810925)) (node (lf 7047274535) (lf 9002839845076273135624) (lf 7047274535) (lf 7047274535)) (node (lf 8658034801) (lf 8560235099588448108586) (lf 8658034801) (lf 8658034801))) (node (node (lf 126456052433063) (lf 131954281152576) (lf 126456052433063) (lf 126456052433063)) (node (lf 1646789) (lf 14965768228) (lf 1646789) (lf 1646789)) (node (lf 132507057873069) (lf 7231952416195958210572) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408175) (lf 1098993765584617532) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 80273610948740) (lf 3391803) (lf 9003056050843736145988) (lf 80273610948740)) (node (lf 1053944579064422538) (lf 138552827412566) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 128656686538890) (lf 1004403883113906214) (lf 128656686538890) (lf 128656686538890)) (node (lf 16040943823) (lf 9002920912068589207564) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 3506545) (lf 1155085) (lf 1155085)) (node (lf 102816485367955) (lf 8265069182209072152622) (lf 102816485367955) (lf 102816485367955)) (node (lf 16577650887) (lf 120959097602108) (lf 16577650887) (lf 16577650887)) (node (lf 8121147447) (lf 1062957271447273492) (lf 8121147447) (lf 8121147447))) (node (node (lf 3557007381) (lf 9298167898639304491024) (lf 3557007381) (lf 3557007381)) (node (lf 66524816023605) (lf 138551887888456) (lf 66524816023605) (lf 66524816023605)) (node (lf 1585320401457348640) (lf 801715503818244104) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 114852675792889672658419804) (lf 945864778902454308) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319063) (lf 119858310889516) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 1044957718492545036) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860028488) (lf 9002956938666584981512) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3227907) (lf 8560235103986494619698) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3293509) (lf 9003002015344788996178) (lf 1105927)) (node (lf 129753983303820) (lf 7379508371979579588652) (lf 129753983303820) (lf 129753983303820)) (node (lf 13893181585) (lf 860285396771553322) (lf 13893181585) (lf 13893181585)) (node (lf 16175194345) (lf 107756703219732) (lf 16175194345) (lf 16175194345))) (node (node (lf 774698310208405636) (lf 3408255) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325524299827) (lf 109963242962996) (lf 64325524299827) (lf 64325524299827)) (node (lf 50033349713947) (lf 1044942878508122180) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528306077753) (lf 1098993765584617492) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1515671) (lf 6641602571436743295004) (lf 1515671) (lf 1515671)) (node (lf 67624059232307) (lf 138555109113976) (lf 67624059232307) (lf 67624059232307)) (node (lf 1925349) (lf 891787497707962376) (lf 1925349) (lf 1925349)) (node (lf 1153060609204256988) (lf 1099008059235991588) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 4362346513) (lf 1474612) (lf 4362346513) (lf 4362346513)) (node (lf 47833655336967) (lf 108856349286420) (lf 47833655336967) (lf 47833655336967)) (node (lf 7315742795) (lf 990868890009632780) (lf 7315742795) (lf 7315742795)) (node (lf 3457297) (lf 8560172056890246201400) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3408215) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 9297996777246626889772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7718232147) (lf 860288695843356722) (lf 7718232147) (lf 7718232147)) (node (lf 7718199347) (lf 828755793682972692) (lf 7718199347) (lf 7718199347))) (node (node (lf 7600842263877932630150) (lf 109960827043856) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12349513906) (lf 136351656640566) (lf 12349513906) (lf 12349513906)) (node (lf 9224371956933029609626) (lf 1062960575552520266) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712114409) (lf 891806189405683748) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698111123) (lf 7379535384781250838556) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504349) (lf 860288693024784392) (lf 33539064504349) (lf 33539064504349)) (node (lf 6778560549) (lf 7748434226463977652232) (lf 6778560549) (lf 6778560549)) (node (lf 2056383) (lf 9002812842170206535722) (lf 2056383) (lf 2056383))) (node (node (lf 1315106070263537668) (lf 1523770) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 57729259987013) (lf 129749620613140) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 747674507984289804) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162407) (lf 1062957271447273532) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006739467) (lf 3260771) (lf 1006739467) (lf 1006739467)) (node (lf 131954281644176) (lf 131952938975276) (lf 131954281644176) (lf 131954281644176)) (node (lf 5570600981) (lf 882810542673657912) (lf 5570600981) (lf 5570600981)) (node (lf 112434676557187077582389300) (lf 990893079265738772) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1187977) (lf 9150404794865009737744) (lf 1187977) (lf 1187977)) (node (lf 135802102669491) (lf 117660629778496) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218653) (lf 1099005865245966440) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980598971) (lf 1044936275599491108) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736280076) (lf 123155772080156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 95509714830349899919687724) (lf 105012755857420) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15638257863) (lf 945830694041911304) (lf 15638257863) (lf 15638257863)) (node (lf 8657969217) (lf 828760191998033970) (lf 8657969217) (lf 8657969217))) (node (node (lf 1400875) (lf 113263120072776) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 122608834625572) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091565) (lf 882782497342455820) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162419) (lf 1062977062656868412) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155653) (lf 3326259) (lf 8117459212916736180292) (lf 155653)) (node (lf 10994736881380184383498) (lf 138551887888456) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 15638012041) (lf 122610311200804) (lf 15638012041) (lf 15638012041)) (node (lf 1135039063399415980) (lf 1098955282677465100) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 5033517067) (lf 3309929) (lf 5033517067) (lf 5033517067)) (node (lf 32439284424723) (lf 9298167914032467279916) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852302357) (lf 990896933730746424) (lf 7852302357) (lf 7852302357)) (node (lf 139104933028021) (lf 108856349261844) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5570207763) (lf 9150449830861283524624) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418967) (lf 138551351017536) (lf 135801968418967) (lf 135801968418967)) (node (lf 138553499295900) (lf 6272523563778688778248) (lf 138553499295900) (lf 138553499295900)) (node (lf 16846119099) (lf 115454224334884) (lf 16846119099) (lf 16846119099))) (node (node (lf 120957017759898) (lf 9150593952646429409308) (lf 120957017759898) (lf 120957017759898)) (node (lf 516155) (lf 860280996711710732) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 7748515291257270468616) (lf 16577781927) (lf 16577781927)) (node (lf 17249050817) (lf 1098976173398392882) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 9003002008747719229510) (lf 4630585349)) (node (lf 33538124898317) (lf 136355548954736) (lf 33538124898317) (lf 33538124898317)) (node (lf 12322920488879339913230) (lf 891817740720455718) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8855513644349823500462) (lf 8560280119092047478796) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887652997285959254020) (lf 3424633) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1089973376620331187) (lf 7084387492795500675124) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16711950551) (lf 129755190755388) (lf 16711950551) (lf 16711950551)) (node (lf 16712130775) (lf 1044943972181000212) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237139) (lf 102265050841116) (lf 1237139) (lf 1237139)) (node (lf 136901614297269) (lf 123159127523406) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101304993) (lf 909801896485748744) (lf 15101304993) (lf 15101304993)) (node (lf 139105067245789) (lf 945866977925742628) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269903) (lf 98967723868206) (lf 1269903) (lf 1269903)) (node (lf 1153027620231119008) (lf 105014500835348) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132506789388489) (lf 9003074032256896827400) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178761) (lf 9003056040948131495986) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764852231) (lf 3162443) (lf 9003056064037875679324) (lf 4764852231)) (node (lf 11142328850567594852366) (lf 9297969755648862617644) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101141137) (lf 891817740988891178) (lf 15101141137) (lf 15101141137)) (node (lf 1974509) (lf 127550328438804) (lf 1974509) (lf 1974509))) (node (node (lf 5301739535) (lf 6641530507245635469328) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286613) (lf 119858847760436) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003542139091) (lf 1004413780866187334) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710259417144) (lf 1099005860212703252) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 101165808402568) (lf 7084333436405832597532) (lf 101165808402568) (lf 101165808402568)) (node (lf 138001260109979) (lf 105014501302310) (lf 138001260109979) (lf 138001260109979)) (node (lf 133056612319460) (lf 1098953083654012936) (lf 133056612319460) (lf 133056612319460)) (node (lf 1007727) (lf 9002812839971183280166) (lf 1007727) (lf 1007727))) (node (node (lf 12953329821) (lf 138550545711156) (lf 12953329821) (lf 12953329821)) (node (lf 127008023060679) (lf 122609103093780) (lf 127008023060679) (lf 127008023060679)) (node (lf 8255266859) (lf 765688905285795852) (lf 8255266859) (lf 8255266859)) (node (lf 3375389) (lf 8117513249515194957880) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205138888510980100) (lf 3391835) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174817455) (lf 8265006130714777223212) (lf 16174817455) (lf 16174817455)) (node (lf 120410953375891) (lf 891817741525762098) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880275) (lf 882803388063301652) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971784716) (lf 136349106503696) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1499191) (lf 8043645209526441345082) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 1044957723190165586) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018041) (lf 828760191729549348) (lf 17249018041) (lf 17249018041))) (node (node (lf 1286173) (lf 7379562406379015110684) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 1004411577682149384) (lf 35738221977645) (lf 35738221977645)) (node (lf 15906676933) (lf 7231952413996934955016) (lf 15906676933) (lf 15906676933)) (node (lf 1958079) (lf 1044928579018129450) (lf 1958079) (lf 1958079))) (node (node (lf 1324114368627269638) (lf 136351925076026) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 13490512069) (lf 122606686879780) (lf 13490512069) (lf 13490512069)) (node (lf 13429788193594314408036) (lf 7231889365801174908940) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162411) (lf 1098987168514752572) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1161938600137375748) (lf 3473719) (lf 8117513256112264724548) (lf 1161938600137375748)) (node (lf 129205167038635) (lf 1835104) (lf 129205167038635) (lf 129205167038635)) (node (lf 1486246156383641610) (lf 129757338239012) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 7584211023) (lf 8560172032700990390284) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 3244397) (lf 13624254603) (lf 13624254603)) (node (lf 11289668611578937106450) (lf 8264952088618760306734) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 65426781003847) (lf 122608700391484) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040563618513076) (lf 127550328635412) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12013723795) (lf 123154966773776) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 9298276011418640646208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 7305541231908302716936) (lf 778319) (lf 778319)) (node (lf 68727732019261) (lf 134148203708452) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 270363) (lf 100067101294636) (lf 270363) (lf 270363)) (node (lf 1564859) (lf 882810539720867852) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 9002893888271801679880) (lf 66528037642343) (lf 66528037642343)) (node (lf 17248952513) (lf 9002893911361545863218) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 8560235117180634153034) (lf 2483200005)) (node (lf 59927477723173) (lf 6715398563727063498796) (lf 59927477723173) (lf 59927477723173)) (node (lf 16040714439) (lf 1004418176765280294) (lf 16040714439) (lf 16040714439)) (node (lf 13577380161132323242088) (lf 9003056020057410568204) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 95118293049483) (lf 3539321) (lf 95118293049483) (lf 95118293049483)) (node (lf 1482805) (lf 9297996781644673400884) (lf 1482805) (lf 1482805)) (node (lf 1843401) (lf 1004411581708681284) (lf 1843401) (lf 1843401)) (node (lf 16577781975) (lf 990902974870536212) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 113260167282716) (lf 12282159251) (lf 12282159251)) (node (lf 12953526453) (lf 136353804124246) (lf 12953526453) (lf 12953526453)) (node (lf 876645) (lf 1062924286098046984) (lf 876645) (lf 876645)) (node (lf 141304224653533) (lf 1062964968028782628) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1564823) (lf 1425454) (lf 1564823) (lf 1564823)) (node (lf 15302459589) (lf 105015306240020) (lf 15302459589) (lf 15302459589)) (node (lf 1080992019110461640) (lf 801717702841499660) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3326217) (lf 990893079265771576) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3342667) (lf 10134560903) (lf 10134560903)) (node (lf 16040452267) (lf 9150404810258172526636) (lf 16040452267) (lf 16040452267)) (node (lf 123159128375440) (lf 990896932791222314) (lf 123159128375440) (lf 123159128375440)) (node (lf 1990771) (lf 828753594659684372) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 8264843985735028801552) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864341) (lf 138550545711156) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407855819) (lf 1062958376529264710) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554745) (lf 91263491948580) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959644179) (lf 7084360458003596869660) (lf 3959644179) (lf 3959644179)) (node (lf 1126004372998078618) (lf 105012487421960) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258181) (lf 7231889363602151653384) (lf 7047258181) (lf 7047258181)) (node (lf 2105591) (lf 1098969576328626214) (lf 2105591) (lf 2105591))) (node (node (lf 1843361) (lf 1490998) (lf 1843361) (lf 1843361)) (node (lf 127007486173319) (lf 122610311200788) (lf 127007486173319) (lf 127007486173319)) (node (lf 15906726091) (lf 891789696731217932) (lf 15906726091) (lf 15906726091)) (node (lf 3490079) (lf 8707908139066776682552) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9731907719) (lf 3408225) (lf 9731907719) (lf 9731907719)) (node (lf 16174653585) (lf 8265042159511796252716) (lf 16174653585) (lf 16174653585)) (node (lf 133055269986450) (lf 1004423675128807474) (lf 133055269986450) (lf 133055269986450)) (node (lf 16309182643) (lf 1062947375842476052) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956877) (lf 8264916043329066860560) (lf 9731956877) (lf 9731956877)) (node (lf 30239992635415) (lf 123157785346106) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389402717) (lf 1044956072647655516) (lf 8389402717) (lf 8389402717)) (node (lf 8389615707) (lf 945853783786012708) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537319477269) (lf 9298023790048298139676) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311917) (lf 1004423672310235144) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449944167) (lf 8117396129536604045320) (lf 7449944167) (lf 7449944167)) (node (lf 8658067569) (lf 8707746001783609655338) (lf 8658067569) (lf 8658067569))) (node (node (lf 127005338427527) (lf 113262583201856) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490512009) (lf 105015708942372) (lf 13490512009) (lf 13490512009)) (node (lf 13429788191944845590572) (lf 9002776796880513089548) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3309867) (lf 990907372917112892) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138823) (lf 3277113) (lf 8560280149878373056580) (lf 1138823)) (node (lf 1053944579064430763) (lf 119860592590926) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120410416439435) (lf 860285396503117862) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 8707754992490189996044) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 3441009) (lf 13624369291) (lf 13624369291)) (node (lf 102816619602099) (lf 9298023799943902789678) (lf 102816619602099) (lf 102816619602099)) (node (lf 14430134471) (lf 122609103093820) (lf 14430134471) (lf 14430134471)) (node (lf 1135043461982748852) (lf 945863679390810132) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14161436819) (lf 8265123208911926280208) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 123158724870216) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827023) (lf 9002641686692668473352) (lf 1827023) (lf 1827023)) (node (lf 68727329366109) (lf 1044942872669356068) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 188431) (lf 1409068) (lf 188431) (lf 188431)) (node (lf 70922862567481) (lf 990896930777956364) (lf 70922862567481) (lf 70922862567481)) (node (lf 13282160193960349040712) (lf 9002920909869565952008) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3187075) (lf 7748542335944778924082) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 9003074068540780544074) (lf 13221568645)) (node (lf 15906218155) (lf 6715425585324827770924) (lf 15906218155) (lf 15906218155)) (node (lf 8781650092016033906830) (lf 1062954526560845862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200706664) (lf 97859890610196) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 95118293049477) (lf 3416479) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864371) (lf 8043645206227906461748) (lf 64325255864371) (lf 64325255864371)) (node (lf 1794139) (lf 1004418178778546244) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 990907372917112852) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 131951865233436) (lf 14429905047) (lf 14429905047)) (node (lf 1116998273120780468) (lf 136354475212896) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 942187) (lf 828737101985251336) (lf 942187) (lf 942187)) (node (lf 1153060609606975708) (lf 1098999263142838308) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 2214830097) (lf 102266661453876) (lf 2214830097) (lf 2214830097)) (node (lf 15302434948) (lf 14965768212) (lf 15302434948) (lf 15302434948)) (node (lf 1925227) (lf 891789696731086860) (lf 1925227) (lf 1925227)) (node (lf 3293453) (lf 7305793459875714990136) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 13355835527) (lf 13355835527)) (node (lf 96218744414351) (lf 102266124582956) (lf 96218744414351) (lf 96218744414351)) (node (lf 131956429357200) (lf 1062954526829281322) (lf 131956429357200) (lf 131956429357200)) (node (lf 7986896947) (lf 945847186716147732) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222791) (lf 100065222246416) (lf 11745222791) (lf 11745222791)) (node (lf 64324987297813) (lf 8265006136212335362102) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675210) (lf 1004423676739420234) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283625) (lf 828755793682972708) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550643867) (lf 9297969746852769595420) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 1004393985495842824) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693605) (lf 801715504489578504) (lf 7315693605) (lf 7315693605)) (node (lf 2056439) (lf 8707809049979369701414) (lf 2056439) (lf 2056439))) (node (node (lf 1315079681447600132) (lf 138550679928886) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1035945575462789254) (lf 127558314950676) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16846250187) (lf 1062926485121433612) (lf 16846250187) (lf 16846250187)) (node (lf 3260709) (lf 945863679390810172) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13490069641) (lf 3514795) (lf 13490069641) (lf 13490069641)) (node (lf 131953073684624) (lf 117659287601196) (lf 131953073684624) (lf 131953073684624)) (node (lf 7852499027) (lf 1099000916571226162) (lf 7852499027) (lf 7852499027)) (node (lf 68727597867061) (lf 891813885987192852) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731940489) (lf 8264952072126085890064) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 8265042170506912530496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 1099000919389798492) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599027) (lf 101159096746020) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569877) (lf 9150485866255372320796) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 1098983321566609416) (lf 68723570810909) (lf 68723570810909)) (node (lf 6912794663) (lf 882780298319200264) (lf 6912794663) (lf 6912794663)) (node (lf 8658034785) (lf 8707854088174666743850) (lf 8658034785) (lf 8658034785))) (node (node (lf 126455515504774) (lf 136352327729216) (lf 126455515504774) (lf 126455515504774)) (node (lf 15638012101) (lf 107764957872164) (lf 15638012101) (lf 15638012101)) (node (lf 139104127639725) (lf 8117396131735627300876) (lf 139104127639725) (lf 139104127639725)) (node (lf 3457327) (lf 1044956066809086012) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1089541) (lf 3522875) (lf 9003074065242245660740) (lf 1089541)) (node (lf 1417261) (lf 123159932829786) (lf 1417261) (lf 1417261)) (node (lf 128657491845258) (lf 105014501015590) (lf 128657491845258) (lf 128657491845258)) (node (lf 16040943791) (lf 8117513225325939146764) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944059559941) (lf 3539313) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213615283) (lf 6863008549512073887796) (lf 133603213615283) (lf 133603213615283)) (node (lf 14430036119) (lf 122610311200828) (lf 14430036119) (lf 14430036119)) (node (lf 7986896951) (lf 1098986069003108372) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182836931262867980292) (lf 94568469331996) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1405189058262908980) (lf 8265123239698251857992) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 12987084341976450695200) (lf 828737101985120264) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658288700) (lf 990900775847247908) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319055) (lf 123156845821996) (lf 1319055) (lf 1319055)) (node (lf 11806492703664705601568) (lf 1062954524816015372) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136905372803303) (lf 8560280116893024223240) (lf 136905372803303) (lf 136905372803303)) (node (lf 3285391) (lf 8707809056576439468082) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 8707908153360427843666) (lf 1006706695)) (node (lf 1433647) (lf 98967589650476) (lf 1433647) (lf 1433647)) (node (lf 16175079631) (lf 860288695306485802) (lf 16175079631) (lf 16175079631)) (node (lf 1974511) (lf 108856349065236) (lf 1974511) (lf 1974511))) (node (node (lf 774704907479523466) (lf 3473791) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 29140480991253) (lf 8043681235024925491252) (lf 29140480991253) (lf 29140480991253)) (node (lf 104575551798932480008470554) (lf 1044957722250641476) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 13872528070710259515496) (lf 1044956066809085972) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12416458889) (lf 6862963500321660567580) (lf 12416458889) (lf 12416458889)) (node (lf 94905178124558541550665754) (lf 9150666047623862812768) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 945830694041714696) (lf 1990885) (lf 1990885)) (node (lf 1056891) (lf 765703200144965670) (lf 1056891) (lf 1056891))) (node (node (lf 6509830161) (lf 113261777895476) (lf 6509830161) (lf 6509830161)) (node (lf 12027736546106405347334) (lf 108864469516308) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315742763) (lf 1044912086343385100) (lf 7315742763) (lf 7315742763)) (node (lf 3490065) (lf 8707746009480191049784) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953444525) (lf 7379562415175108132908) (lf 12953444525) (lf 12953444525)) (node (lf 5839151123) (lf 105015306321970) (lf 5839151123) (lf 5839151123)) (node (lf 16577896691) (lf 93462515236884) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 1179664) (lf 1187857) (lf 1187857)) (node (lf 134152768102578) (lf 8265105215404137693238) (lf 134152768102578) (lf 134152768102578)) (node (lf 9224371956382669815962) (lf 1098989372571549770) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238713) (lf 945849385739436068) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550627467) (lf 102265050841116) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 105012487749640) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906709733) (lf 8117369107938839773192) (lf 15906709733) (lf 15906709733)) (node (lf 2023663) (lf 828755793951522858) (lf 2023663) (lf 2023663))) (node (node (lf 10773348927599370608644) (lf 117660227125306) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 40136939708425) (lf 129757338238996) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 8707610877302113878028) (lf 1941613) (lf 1941613)) (node (lf 3211559) (lf 1098986069003108412) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1812045835) (lf 3309923) (lf 1812045835) (lf 1812045835)) (node (lf 1466419) (lf 136350985551916) (lf 1466419) (lf 1466419)) (node (lf 7852417045) (lf 891817741928415288) (lf 7852417045) (lf 7852417045)) (node (lf 139104933028083) (lf 1044936275599491092) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1319057) (lf 7084387473004291375120) (lf 1319057) (lf 1319057)) (node (lf 101717107859607) (lf 119859653066816) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553499295962) (lf 1099005867393450088) (lf 138553499295962) (lf 138553499295962)) (node (lf 16846315739) (lf 1062950674377408548) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230797) (lf 131951865233436) (lf 121506572230797) (lf 121506572230797)) (node (lf 95509714816837451367415836) (lf 122604941901836) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15638257831) (lf 990866690986704904) (lf 15638257831) (lf 15638257831)) (node (lf 8657838145) (lf 9002839868166017318962) (lf 8657838145) (lf 8657838145))) (node (node (lf 32438747504683) (lf 117661166649416) (lf 32438747504683) (lf 32438747504683)) (node (lf 128106595131529) (lf 111063492804644) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590573) (lf 945832893065166860) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195187) (lf 1099005860212703292) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 90119) (lf 3424565) (lf 8707755023276515573828) (lf 90119)) (node (lf 102816082665643) (lf 1687630) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 127556167467044) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598572) (lf 7305793435686459179020) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9597722763) (lf 3342697) (lf 9597722763) (lf 9597722763)) (node (lf 63225878470707) (lf 9298276000423524368428) (lf 63225878470707) (lf 63225878470707)) (node (lf 1531287651155066948) (lf 1044940129259290680) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 136905641205941) (lf 111055640952852) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5570224147) (lf 109960827043856) (lf 5570224147) (lf 5570224147)) (node (lf 135801968320663) (lf 8855446067257749012544) (lf 135801968320663) (lf 135801968320663)) (node (lf 794719) (lf 6789032397843495747592) (lf 794719) (lf 794719)) (node (lf 9298289549712696230074) (lf 120952453562404) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 990879889489084556) (lf 9298167905236374257692) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516151) (lf 860285394758287372) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 8117450172732132589576) (lf 15503777959) (lf 15503777959)) (node (lf 17249018097) (lf 7305793456577180106802) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 8707908146763358076998) (lf 1409392645)) (node (lf 59927477723179) (lf 138554572243056) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893198023) (lf 1004411579695415334) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 8707854071681992327180) (lf 1974385) (lf 1974385))) (node (node (lf 9887652997286160605188) (lf 3449251) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1089971177462849682) (lf 7379535397975390371892) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1843415) (lf 134153237332028) (lf 1843415) (lf 1843415)) (node (lf 16712130743) (lf 1062958370958917652) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237127) (lf 105563585773596) (lf 1237127) (lf 1237127)) (node (lf 12953526455) (lf 136353267253326) (lf 12953526455) (lf 12953526455)) (node (lf 2105569) (lf 945830694041583624) (lf 2105569) (lf 2105569)) (node (lf 139105067180253) (lf 1098989367538040868) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1564827) (lf 102266258800686) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 122606686879764) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 76968230027276) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211529) (lf 9003074055346641010738) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3195211) (lf 9003074078436385194076) (lf 4764917767)) (node (lf 11142328850567594819598) (lf 6863008545114027376684) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16174882961) (lf 1004411579963850794) (lf 16174882961) (lf 16174882961)) (node (lf 17248952553) (lf 129749620129812) (lf 17248952553) (lf 17248952553))) (node (node (lf 5301985295) (lf 6862891436130552741904) (lf 5301985295) (lf 5301985295)) (node (lf 64325524332597) (lf 123157382692916) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733439131) (lf 1004418178912763974) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710125199416) (lf 1099008059235991572) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1269787) (lf 7600842270470639566876) (lf 1269787) (lf 1269787)) (node (lf 138001260044443) (lf 107764958093380) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876069) (lf 7305658325498614562824) (lf 1876069) (lf 1876069)) (node (lf 974959) (lf 828753594928267302) (lf 974959) (lf 974959))) (node (node (lf 15100813469) (lf 102266795671606) (lf 15100813469) (lf 15100813469)) (node (lf 118210990497927) (lf 115461539381268) (lf 118210990497927) (lf 118210990497927)) (node (lf 7181262891) (lf 828739301008506892) (lf 7181262891) (lf 7181262891)) (node (lf 3391773) (lf 9002956965054864048184) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205138888510980100) (lf 3490139) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174669969) (lf 9150449846254446313516) (lf 16174669969) (lf 16174669969)) (node (lf 133605361344659) (lf 1004411580500721714) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880243) (lf 891810587452260372) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971784712) (lf 138548129792016) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339772796967) (lf 8265006138411358617658) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369947) (lf 1062964973599031378) (lf 8389369947) (lf 8389369947)) (node (lf 16712016057) (lf 97860561813540) (lf 16712016057) (lf 16712016057))) (node (node (lf 15944730714125) (lf 105563585773596) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221977629) (lf 909832137216704520) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443547845) (lf 7305739390291907379208) (lf 16443547845) (lf 16443547845)) (node (lf 9445859000902036996286) (lf 1062942977796046890) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1324114369164140550) (lf 138550948364346) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 110514274869385) (lf 105014769303588) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016824881924623630630956) (lf 7305676342096147333132) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3195179) (lf 945866977925742652) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 8560235113882099269700) (lf 1106053)) (node (lf 102816082649227) (lf 1966192) (lf 102816082649227) (lf 102816082649227)) (node (lf 1486246157188947978) (lf 134153237332004) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 7584210991) (lf 8707745985290935238668) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 3342701) (lf 11476787339) (lf 11476787339)) (node (lf 11289920815357227335731) (lf 6863008546213539004462) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 47834326425623) (lf 108864469516348) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982863540) (lf 129749620326420) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14161207443) (lf 136349106503696) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 113263120072776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 8117197971152999383048) (lf 1843423) (lf 1843423)) (node (lf 70926889558125) (lf 891820483057057828) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 270359) (lf 102266124582956) (lf 270359) (lf 270359)) (node (lf 1564855) (lf 1004411577950584844) (lf 1564855) (lf 1564855)) (node (lf 66528037642341) (lf 8117459179931387346952) (lf 66528037642341) (lf 66528037642341)) (node (lf 17248821441) (lf 8117459203021131530290) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 8707809069770579001418) (lf 4630683653)) (node (lf 59926403915789) (lf 6862972516317008347180) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893165199) (lf 990896932522786854) (lf 13893165199) (lf 13893165199)) (node (lf 1657386792662171752) (lf 9003074034455920082956) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 86321394720901) (lf 3187075) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538930286643) (lf 7379562419573154644020) (lf 33538930286643) (lf 33538930286643)) (node (lf 2040033) (lf 909834889686761540) (lf 2040033) (lf 2040033)) (node (lf 16577781943) (lf 1044946171204288532) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 117658213859356) (lf 14429642899) (lf 14429642899)) (node (lf 136902151184565) (lf 123159932829786) (lf 136902151184565) (lf 136902151184565)) (node (lf 942181) (lf 1098953083653881864) (lf 942181) (lf 942181)) (node (lf 139104664527069) (lf 1098993765584617508) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1826967) (lf 113261375242286) (lf 1826967) (lf 1826967)) (node (lf 13423386756) (lf 122607492284436) (lf 13423386756) (lf 13423386756)) (node (lf 1117020816129425608) (lf 828739301008375820) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178765) (lf 1044936275599523896) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 11208302727) (lf 11208302727)) (node (lf 11745419407) (lf 9297978762848117375020) (lf 11745419407) (lf 11745419407)) (node (lf 131955221397648) (lf 1004423674591936554) (lf 131955221397648) (lf 131955221397648)) (node (lf 7852679251) (lf 91263491948564) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 8855139796094808195088) (lf 13892722831) (lf 13892722831)) (node (lf 33538661720085) (lf 9298167918430513791028) (lf 33538661720085) (lf 33538661720085)) (node (lf 120410684874907) (lf 1062972120894373958) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130793) (lf 891803990382395428) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107389979) (lf 7379508363183486566428) (lf 6107389979) (lf 6107389979)) (node (lf 1126004372998013082) (lf 122604673466376) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047258149) (lf 7305676339897124077576) (lf 7047258149) (lf 7047258149)) (node (lf 2105583) (lf 7748515307749944885286) (lf 2105583) (lf 2105583))) (node (node (lf 12953329809) (lf 117659958689846) (lf 12953329809) (lf 12953329809)) (node (lf 1035945575865450695) (lf 127550328659988) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15906726059) (lf 945832893064970252) (lf 15906726059) (lf 15906726059)) (node (lf 3178789) (lf 9003056044246666379320) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13490004103) (lf 3440993) (lf 13490004103) (lf 13490004103)) (node (lf 16174817425) (lf 9150485875051465343020) (lf 16174817425) (lf 16174817425)) (node (lf 133055538421906) (lf 1044940128856637490) (lf 133055538421906) (lf 133055538421906)) (node (lf 2007157) (lf 1098976173398310932) (lf 2007157) (lf 2007157))) (node (node (lf 1187983) (lf 6715425569931664982032) (lf 1187983) (lf 1187983)) (node (lf 65424633258023) (lf 138550948364346) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321693) (lf 1044957723861254236) (lf 6510321693) (lf 6510321693)) (node (lf 8389615675) (lf 990889780730806308) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537319477261) (lf 109961632350236) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311901) (lf 1044940126038065160) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986815079) (lf 8560117987306438590472) (lf 7986815079) (lf 7986815079)) (node (lf 8658067553) (lf 8560181056392919564330) (lf 8658067553) (lf 8658067553))) (node (node (lf 127005875298439) (lf 117660629778496) (lf 127005875298439) (lf 127005875298439)) (node (lf 13490512009) (lf 122607894986788) (lf 13490512009) (lf 13490512009)) (node (lf 13429788193594314358828) (lf 9002812825677532119052) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3326251) (lf 1044950569250865212) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204359) (lf 3326265) (lf 9003002007648207601732) (lf 1204359)) (node (lf 1053937981860438154) (lf 123159127523406) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128657491869899) (lf 1004400584578973734) (lf 128657491869899) (lf 128657491869899)) (node (lf 16175194319) (lf 9002902897670079692812) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624500363) (lf 3457393) (lf 13624500363) (lf 13624500363)) (node (lf 100617462112403) (lf 8265042160611307880494) (lf 100617462112403) (lf 100617462112403)) (node (lf 16577650899) (lf 115461539381308) (lf 16577650899) (lf 16577650899)) (node (lf 2023543) (lf 990899676335603732) (lf 2023543) (lf 2023543))) (node (node (lf 945853788618670227) (lf 9298140877041540218896) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 66524279136309) (lf 131954818023496) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843297) (lf 74769206771720) (lf 1843297) (lf 1843297)) (node (lf 68727329366077) (lf 1062957271447273508) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86441664369572614215221262) (lf 113261241024556) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806208975238779568160) (lf 1004423672578670604) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196222757368004680) (lf 8117513223126915891208) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195139) (lf 9002920932959310135346) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 8560280157574954451026) (lf 13221601413)) (node (lf 130303739125901) (lf 6862999537914772619308) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101190345) (lf 1098983323579875366) (lf 15101190345) (lf 15101190345)) (node (lf 132507192107241) (lf 101158828146708) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6346382602072256233604) (lf 3359103) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538661834789) (lf 8265006135112823734324) (lf 33538661834789) (lf 33538661834789)) (node (lf 51133398278219) (lf 990899682979577924) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440393833) (lf 1044950569250865172) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416376969) (lf 136349911810076) (lf 12416376969) (lf 12416376969)) (node (lf 1531963) (lf 138553498501216) (lf 1531963) (lf 1531963)) (node (lf 1594336947366314084) (lf 74770817515528) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 1153060609606910172) (lf 1062977062656868388) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 4362346525) (lf 105565196386356) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 107764957872148) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 909804095509004300) (lf 7449976939) (lf 7449976939)) (node (lf 3326221) (lf 7748515317645549535288) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3424597) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 8043618180232095678508) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 1062972119015325738) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 1062940778772611092) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892706439) (lf 102264245534736) (lf 13892706439) (lf 13892706439)) (node (lf 93091568025198314593222676) (lf 9298023804341949300790) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8191345281055680184474) (lf 1044946177043005514) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018101) (lf 93462515236900) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698127515) (lf 7084369465202851627036) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311931) (lf 860280996443275272) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 7231925392399170682888) (lf 7852564549) (lf 7852564549)) (node (lf 2056431) (lf 9002956955159259398182) (lf 2056431) (lf 2056431))) (node (node (lf 1315106070263595045) (lf 105565599039546) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1035945575865442438) (lf 129749620350996) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16846250155) (lf 1098955282677268492) (lf 16846250155) (lf 16846250155)) (node (lf 3309861) (lf 990899676335603772) (lf 3309861) (lf 3309861)))) (node (node (node (lf 900799099506311300) (lf 3162467) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1080969475363537040) (lf 119858310889516) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 6241804309) (lf 105015708975160) (lf 6241804309) (lf 6241804309)) (node (lf 8121131061) (lf 909828284765110292) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805715085) (lf 7084369458605781860368) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 9150485886046581620800) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977949) (lf 1062977068226936936) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599019) (lf 882806686598234148) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 9298059818845317169180) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 1098953083654496264) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040927463) (lf 891787497708158984) (lf 16040927463) (lf 16040927463)) (node (lf 8658034753) (lf 9003001993354556440618) (lf 8658034753) (lf 8658034753))) (node (node (lf 126456052375686) (lf 138551351017536) (lf 126456052375686) (lf 126456052375686)) (node (lf 13490495625) (lf 122608700391460) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091621) (lf 8560117989505461846028) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506479) (lf 1062970465587003452) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 872488965) (lf 3178813) (lf 8117513257211776352326) (lf 872488965)) (node (lf 33538124898341) (lf 131956428636256) (lf 33538124898341) (lf 33538124898341)) (node (lf 1053962173398212746) (lf 122606687060006) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040911055) (lf 8560235083095773691916) (lf 16040911055) (lf 16040911055))) (node (node (lf 24740957921293) (lf 3277173) (lf 24740957921293) (lf 24740957921293)) (node (lf 133603213631667) (lf 7084369478396991160372) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116066455) (lf 127550328660028) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 909835981346619412) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 95667980976156) (lf 1237015) (lf 1237015)) (node (lf 1405189058732695604) (lf 9150593976835685220424) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 12987084341976450695200) (lf 74770817384456) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672121417788) (lf 1044943972181000228) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564833) (lf 131952938975276) (lf 1564833) (lf 1564833)) (node (lf 11806492703664705568800) (lf 1098983321835044876) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132506789404873) (lf 9003001974662858768392) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293443) (lf 9002956961756329164850) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 9003056058540317540434) (lf 1543577607)) (node (lf 25841409253391) (lf 7600869300864496861228) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101190289) (lf 105014769451050) (lf 15101190289) (lf 15101190289)) (node (lf 16175177961) (lf 111055640756244) (lf 16175177961) (lf 16175177961))) (node (node (lf 774704907479523460) (lf 3506559) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 64324987412517) (lf 8265042163909842763828) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608357357961242) (lf 1062957277017636932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950943288) (lf 1062970465587003412) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319049) (lf 7084324429206577840156) (lf 1319049) (lf 1319049)) (node (lf 94905178124558541550600218) (lf 105012756471820) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 990866690986508296) (lf 1925351) (lf 1925351)) (node (lf 1056887) (lf 8707628905994274553894) (lf 1056887) (lf 1056887))) (node (node (lf 6510092321) (lf 117659824472116) (lf 6510092321) (lf 6510092321)) (node (lf 12027736550504451858438) (lf 108858027065364) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7449960523) (lf 1062926485121302540) (lf 7449960523) (lf 7449960523)) (node (lf 3227925) (lf 9002893914660080746552) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3473751) (lf 1122313) (lf 1122313)) (node (lf 11745468561) (lf 105564659515436) (lf 11745468561) (lf 11745468561)) (node (lf 7718264915) (lf 122607492366386) (lf 7718264915) (lf 7718264915)) (node (lf 16846332147) (lf 1062942977795899412) (lf 16846332147) (lf 16846332147))) (node (node (lf 9346855575561) (lf 117657408552976) (lf 9346855575561) (lf 9346855575561)) (node (lf 134152768102578) (lf 9150593966940080570422) (lf 134152768102578) (lf 134152768102578)) (node (lf 1810525) (lf 990907379560972370) (lf 1810525) (lf 1810525)) (node (lf 16712114361) (lf 990885382684229668) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698111115) (lf 8043618171436002656284) (lf 14698111115) (lf 14698111115)) (node (lf 33539064438813) (lf 882810539452432392) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443580645) (lf 8560090965708674318344) (lf 16443580645) (lf 16443580645)) (node (lf 2023647) (lf 8707691958588081111082) (lf 2023647) (lf 2023647))) (node (node (lf 1368103) (lf 119859250413626) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 134153237331988) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930667) (lf 9002758782482003574796) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227943) (lf 990900775847247932) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2885787659) (lf 3342691) (lf 2885787659) (lf 2885787659)) (node (lf 32439284441139) (lf 138550008840236) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852499013) (lf 1004411580903374904) (lf 7852499013) (lf 7852499013)) (node (lf 136905641320629) (lf 1062950674377408532) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1204243) (lf 8043618164838932889616) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 123158187999296) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160135155868) (lf 1099008064269221996) (lf 123160135155868) (lf 123160135155868)) (node (lf 16846315707) (lf 1098979471933243428) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682637) (lf 136349911810076) (lf 121506840682637) (lf 121506840682637)) (node (lf 95509714830349899516968988) (lf 105012755988492) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16040911047) (lf 1044909887320457224) (lf 16040911047) (lf 16040911047)) (node (lf 17249050873) (lf 882803388063383602) (lf 17249050873) (lf 17249050873))) (node (node (lf 10994520702001000833034) (lf 123158724870216) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1908937) (lf 115461539381284) (lf 1908937) (lf 1908937)) (node (lf 1135039063399416036) (lf 990868890009960460) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3227955) (lf 1099008059235991612) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 155655) (lf 3359031) (lf 9002902928456405270596) (lf 155655)) (node (lf 129204361732267) (lf 1753174) (lf 129204361732267) (lf 129204361732267)) (node (lf 58829174300683) (lf 127558314950692) (lf 58829174300683) (lf 58829174300683)) (node (lf 1135039063399366828) (lf 7748515293456293724172) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10403029131) (lf 3178861) (lf 10403029131) (lf 10403029131)) (node (lf 63225610002451) (lf 7084360467899201519662) (lf 63225610002451) (lf 63225610002451)) (node (lf 1531274456344330260) (lf 1062954527768805432) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 139104664461493) (lf 115454224334868) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5570256915) (lf 8265042144118633463824) (lf 5570256915) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 9150593972437638709312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 630578718649188360) (lf 778331) (lf 778331)) (node (lf 2072701) (lf 127550328635428) (lf 2072701) (lf 2072701))) (node (node (lf 120956816408716) (lf 95669054717996) (lf 120956816408716) (lf 120956816408716)) (node (lf 516143) (lf 860288693293219852) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 8560172030501967134728) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249018049) (lf 7748515314347014651954) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 9003056051943247773766) (lf 2483134469)) (node (lf 59926403964941) (lf 138555109113976) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040714443) (lf 909832139229970470) (lf 16040714443) (lf 16040714443)) (node (lf 62129856946281) (lf 9003001976861882023948) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321394720907) (lf 3473785) (lf 86321394720907) (lf 86321394720907)) (node (lf 1089973376486105234) (lf 102266661453876) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1761481) (lf 134155384815676) (lf 1761481) (lf 1761481)) (node (lf 16577880279) (lf 1098987168514752532) (lf 16577880279) (lf 16577880279))) (node (node (lf 1499287) (lf 109961632350236) (lf 1499287) (lf 1499287)) (node (lf 136902151184567) (lf 119861129461846) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843361) (lf 990866690986377224) (lf 1843361) (lf 1843361)) (node (lf 141304224719085) (lf 990907372917112868) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826971) (lf 105564793733166) (lf 1826971) (lf 1826971)) (node (lf 1459221259681832964) (lf 105014769303572) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 9150666052579048063176) (lf 747674506507747340) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227913) (lf 882806686598266936) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3244363) (lf 9003074085033454960744) (lf 4765048839)) (node (lf 11745452199) (lf 7084369473998944649260) (lf 11745452199) (lf 11745452199)) (node (lf 16175079569) (lf 909832139498405930) (lf 16175079569) (lf 16175079569)) (node (lf 1974505) (lf 134148203511828) (lf 1974505) (lf 1974505))) (node (node (lf 9731956875) (lf 7084252365015470014480) (lf 9731956875) (lf 9731956875)) (node (lf 31339638464533) (lf 131953475846196) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003542139083) (lf 1004423676470984774) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554793) (lf 765703198936973348) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959660571) (lf 6715425576528734748700) (lf 3959660571) (lf 3959660571)) (node (lf 855786745484361882) (lf 120959097626716) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315726437) (lf 6789167505832317108232) (lf 7315726437) (lf 7315726437)) (node (lf 115457138689183988937637950) (lf 891803990382575654) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319057) (lf 105565330604086) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 122609640030228) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 76969840771084) (lf 16040960235) (lf 16040960235)) (node (lf 3490077) (lf 8560280143281303289912) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188989884648439812) (lf 3318163) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12953428113) (lf 9298023798844391161900) (lf 12953428113) (lf 12953428113)) (node (lf 133055538446547) (lf 945860937054306354) (lf 133055538446547) (lf 133055538446547)) (node (lf 16846315731) (lf 945853783786012692) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971768328) (lf 7084324422609508073488) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339772698647) (lf 9298023806540972556346) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241869853) (lf 1098993770618060882) (lf 6241869853) (lf 6241869853)) (node (lf 9445854497302812360888) (lf 882803388063301668) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537051025429) (lf 8043645193033766928412) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311925) (lf 945860934235734024) (lf 68723839311925) (lf 68723839311925)) (node (lf 1099008067021611204) (lf 7453313342881852227592) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2105473) (lf 7305793452179133595690) (lf 2105473) (lf 2105473))) (node (node (lf 100617059360903) (lf 109964048269376) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646791) (lf 105015306240036) (lf 1646791) (lf 1646791)) (node (lf 13429734148749317144620) (lf 8117333081340843999244) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3244331) (lf 1044946171204288572) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 8707809066472044118084) (lf 1138821)) (node (lf 129204361715851) (lf 2031736) (lf 129204361715851) (lf 129204361715851)) (node (lf 12175328519692063694858) (lf 134155384815652) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7449731119) (lf 9002893890470824935436) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 11289920813158069854226) (lf 7084387489496965791790) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12618104422856248672278) (lf 122608834625596) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1117027414004498612) (lf 134148203708436) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12013756563) (lf 138548129792016) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 117661166649416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 8559919828922833928200) (lf 1827035) (lf 1827035)) (node (lf 70926889558077) (lf 945863679390810148) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 270351) (lf 105564659515436) (lf 270351) (lf 270351)) (node (lf 1564847) (lf 909832137485139980) (lf 1564847) (lf 1564847)) (node (lf 66528037642313) (lf 8707754990291166740488) (lf 66528037642313) (lf 66528037642313)) (node (lf 9482761497348356702400) (lf 8560181060790966075442) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 9002956974950468698186) (lf 4630814725)) (node (lf 59927477723149) (lf 7084333445201925619756) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040714383) (lf 1004423674323501094) (lf 16040714383) (lf 16040714383)) (node (lf 1657395039200723052) (lf 91262015537172) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 95117487743109) (lf 3219847) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579237) (lf 105565196386356) (lf 31339638579237) (lf 31339638579237)) (node (lf 2040009) (lf 1004413780731969604) (lf 2040009) (lf 2040009)) (node (lf 16577650871) (lf 1062960569982205972) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 119857237147676) (lf 12282159239) (lf 12282159239)) (node (lf 16711622837) (lf 136354072559706) (lf 16711622837) (lf 16711622837)) (node (lf 876647) (lf 765686706262540296) (lf 876647) (lf 876647)) (node (lf 9445872513900345131228) (lf 1044956066809085988) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564815) (lf 138550143057966) (lf 1564815) (lf 1564815)) (node (lf 125357748953220) (lf 122607894986772) (lf 125357748953220) (lf 125357748953220)) (node (lf 1117024664621465800) (lf 76969840640012) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3195149) (lf 1062950674377441336) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 13355786375) (lf 13355786375)) (node (lf 16040452263) (lf 7084387488397454164012) (lf 16040452263) (lf 16040452263)) (node (lf 131956429406352) (lf 1044940128319766570) (lf 131956429406352) (lf 131956429406352)) (node (lf 7852679219) (lf 882796790993436692) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 94567664025616) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299813) (lf 102266795671606) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003407855771) (lf 1098987173548294214) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775456441) (lf 945847186716147748) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361555) (lf 98966515908636) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026805) (lf 105012487553032) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852630117) (lf 8560054936911655288840) (lf 7852630117) (lf 7852630117)) (node (lf 2105567) (lf 9002893904764476096550) (lf 2105567) (lf 2105567))) (node (node (lf 15100813457) (lf 123157516910646) (lf 15100813457) (lf 15100813457)) (node (lf 963883583378350214) (lf 127556167467028) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16040943819) (lf 990868890009763852) (lf 16040943819) (lf 16040943819)) (node (lf 3195173) (lf 9003074058645175894072) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9731907717) (lf 3473761) (lf 9731907717) (lf 9731907717)) (node (lf 105564794618000) (lf 9298059827641410191404) (lf 105564794618000) (lf 105564794618000)) (node (lf 1089990970954113170) (lf 1062954527366152242) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8389566579) (lf 101159096746004) (lf 8389566579) (lf 8389566579))) (node (node (lf 88520417976457) (lf 6862999522521609830416) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855654) (lf 9298167921729048674362) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057693) (lf 1062970471157170268) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255332411) (lf 1044932977064558628) (lf 8255332411) (lf 8255332411))) (node (node (lf 33537050976269) (lf 8043681221830785957916) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661785629) (lf 1062954524547579912) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047274567) (lf 8707691939896383438856) (lf 7047274567) (lf 7047274567)) (node (lf 8658067521) (lf 8707755008982864412714) (lf 8658067521) (lf 8658067521))) (node (node (lf 100067236438150) (lf 123158187999296) (lf 100067236438150) (lf 100067236438150)) (node (lf 128106595147913) (lf 12818284580) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091627) (lf 828739301277106188) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359023) (lf 1062964968028782652) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 8707908145663846449220) (lf 1204363)) (node (lf 1053944578930204810) (lf 123159664394326) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 119860593516682) (lf 860288695038050342) (lf 119860593516682) (lf 119860593516682)) (node (lf 16175194287) (lf 7748542315054057996300) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945179827) (lf 123156980039726) (lf 133602945179827) (lf 133602945179827)) (node (lf 14430134423) (lf 122609640030268) (lf 14430134423) (lf 14430134423)) (node (lf 8121147479) (lf 1044942872669356052) (lf 8121147479) (lf 8121147479))) (node (node (lf 3556941843) (lf 9150593946049359642640) (lf 3556941843) (lf 3556941843)) (node (lf 66524816023607) (lf 136352864600136) (lf 66524816023607) (lf 66524816023607)) (node (lf 1585337444088922204) (lf 765686706262409224) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 68726792364093) (lf 1098986069003108388) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319067) (lf 117659287601196) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705601592) (lf 1044940126306500620) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605860044872) (lf 8707809033486695284744) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3219847) (lf 8117513246216660074546) (lf 3219847) (lf 3219847)))) (node (node (node (lf 107761535877253) (lf 3227973) (lf 8707854110164899299410) (lf 107761535877253)) (node (lf 15906218125) (lf 7084360466799689891884) (lf 15906218125) (lf 15906218125)) (node (lf 16174932169) (lf 1099000915765919782) (lf 16174932169) (lf 16174932169)) (node (lf 16175194349) (lf 4026826772) (lf 16175194349) (lf 16175194349))) (node (node (lf 702640716170477700) (lf 3383707) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538661834773) (lf 9298023803242437673012) (lf 33538661834773) (lf 33538661834773)) (node (lf 67626072694859) (lf 1004423676336767044) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926621122665) (lf 1062964968028782612) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1237129) (lf 138548935098396) (lf 1237129) (lf 1237129)) (node (lf 33539064487979) (lf 138554572243056) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 882780298319003656) (lf 1892581) (lf 1892581)) (node (lf 1139548161054703836) (lf 1099005860212703268) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6509830173) (lf 109963242962996) (lf 6509830173) (lf 6509830173)) (node (lf 47834058006599) (lf 122608700391444) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255283307) (lf 945832893064839180) (lf 8255283307) (lf 8255283307)) (node (lf 3375377) (lf 8117450199120411656248) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355901063) (lf 3490133) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 8264979109117012951084) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107619411) (lf 1098983323848310826) (lf 6107619411) (lf 6107619411)) (node (lf 8255332403) (lf 1098969576328445972) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892968591) (lf 105562780467216) (lf 13892968591) (lf 13892968591)) (node (lf 134702591025331) (lf 123157516910646) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675162) (lf 1044957722653294666) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283577) (lf 882798990016725028) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12550627475) (lf 7084387479601361141788) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 860285394489851912) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852564517) (lf 7305712368694143107080) (lf 7852564517) (lf 7852564517)) (node (lf 2056415) (lf 9003074048749571244070) (lf 2056415) (lf 2056415))) (node (node (lf 1315106069726666756) (lf 109963645616186) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1646665) (lf 129755190755348) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 6789149493632830849036) (lf 15772246187) (lf 15772246187)) (node (lf 3326245) (lf 1044942872669356092) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1138699) (lf 3228003) (lf 1138699) (lf 1138699)) (node (lf 131954281660560) (lf 123156845821996) (lf 131954281660560) (lf 131954281660560)) (node (lf 7852417093) (lf 122607895019576) (lf 7852417093) (lf 7852417093)) (node (lf 8389566517) (lf 945857082320945172) (lf 8389566517) (lf 8389566517))) (node (node (lf 1187981) (lf 8264961079325340647440) (lf 1187981) (lf 1187981)) (node (lf 101717107957911) (lf 9298059838636526469184) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 1062977070374420584) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599003) (lf 945857082320945188) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280084) (lf 119857237147676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 95507501207548606221221916) (lf 1099000913752653832) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16577798375) (lf 909801896486076424) (lf 16577798375) (lf 16577798375)) (node (lf 8657969249) (lf 8707908131370195288106) (lf 8657969249) (lf 8657969249))) (node (node (lf 1035927981531652230) (lf 1638472) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15638012101) (lf 108864469516324) (lf 15638012101) (lf 15638012101)) (node (lf 132507057823917) (lf 8707691942095406694412) (lf 132507057823917) (lf 132507057823917)) (node (lf 3522863) (lf 1098999263142838332) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1409359877) (lf 3244349) (lf 8560235114981610897478) (lf 1409359877)) (node (lf 24741897609229) (lf 136354475212896) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 882810541465698342) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 8707809035685718540300) (lf 16040911023) (lf 16040911023))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 133603213598867) (lf 100067638165556) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798001593970114710) (lf 127556167467068) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 945864778902454292) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691175955) (lf 98966515908636) (lf 3691175955) (lf 3691175955)) (node (lf 106115288719541) (lf 9298167929425630068808) (lf 106115288719541) (lf 106115288719541)) (node (lf 1585337444088922144) (lf 882780298318872584) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 114852675792886373586534460) (lf 1062958370958917668) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826977) (lf 136350985551916) (lf 1826977) (lf 1826977)) (node (lf 12953526433) (lf 12818087956) (lf 12953526433) (lf 12953526433)) (node (lf 136904835915977) (lf 8707908112678497615880) (lf 136904835915977) (lf 136904835915977)) (node (lf 3318163) (lf 8560280139982768406578) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 9003074072938827055186) (lf 2617319431)) (node (lf 61026049810471) (lf 7896017206044386557996) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174932113) (lf 882810541734133802) (lf 16174932113) (lf 16174932113)) (node (lf 16175177961) (lf 115454224138260) (lf 16175177961) (lf 16175177961))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 9298059832039456702516) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825607806998102042) (lf 1098986074036666436) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872528070710259515448) (lf 1098999263142838292) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1515681) (lf 94568469331996) (lf 1515681) (lf 1515681)) (node (lf 102816351084699) (lf 12818571284) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 1044909887320260616) (lf 1990887) (lf 1990887)) (node (lf 1056879) (lf 801731997163995174) (lf 1056879) (lf 1056879))) (node (node (lf 1319069) (lf 123157382692916) (lf 1319069) (lf 1319069)) (node (lf 12027736550504854511622) (lf 122608834625556) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7449960491) (lf 1098955282677137420) (lf 7449960491) (lf 7449960491)) (node (lf 3293461) (lf 8560181064089500958776) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40133315338247) (lf 3490135) (lf 40133315338247) (lf 40133315338247)) (node (lf 16174669997) (lf 7896071249239915102252) (lf 16174669997) (lf 16174669997)) (node (lf 6107586579) (lf 882810542271004722) (lf 6107586579) (lf 6107586579)) (node (lf 16443662547) (lf 1098971775351734292) (lf 16443662547) (lf 16443662547))) (node (node (lf 18143082815497) (lf 119856431841296) (lf 18143082815497) (lf 18143082815497)) (node (lf 16376045746) (lf 7379562422871689527354) (lf 16376045746) (lf 16376045746)) (node (lf 6510321755) (lf 1004423677276291154) (lf 6510321755) (lf 6510321755)) (node (lf 17249018089) (lf 1044928579017981988) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698373275) (lf 8264979100320919928860) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860077) (lf 1004410478170505224) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638241477) (lf 9002812823478508863496) (lf 15638241477) (lf 15638241477)) (node (lf 2023615) (lf 882798990016872490) (lf 2023615) (lf 2023615))) (node (node (lf 30239724199943) (lf 123157785346106) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259970569) (lf 134155384815636) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722712109) (lf 6789167508031340363788) (lf 62129722712109) (lf 62129722712109)) (node (lf 3309863) (lf 1044943972181000252) (lf 3309863) (lf 3309863)))) (node (node (node (lf 5033271307) (lf 3178857) (lf 5033271307) (lf 5033271307)) (node (lf 63225610018867) (lf 8043744281021662281772) (lf 63225610018867) (lf 63225610018867)) (node (lf 6241689621) (lf 909832140437930040) (lf 6241689621) (lf 6241689621)) (node (lf 139104664576181) (lf 1098979471933243412) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1543675923) (lf 105562780467216) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 131954281152576) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232520860) (lf 630578715964833800) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846250203) (lf 107756703416356) (lf 16846250203) (lf 16846250203))) (node (node (lf 87971467575436) (lf 138548935098396) (lf 87971467575436) (lf 87971467575436)) (node (lf 1564735) (lf 860278797688422412) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 1062924286098374664) (lf 16040911015) (lf 16040911015)) (node (lf 17249050865) (lf 891810587452342322) (lf 17249050865) (lf 17249050865))) (node (node (lf 10994736881380318609451) (lf 131954818023496) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1646729) (lf 122609640030244) (lf 1646729) (lf 1646729)) (node (lf 9298240007368016167084) (lf 1044912086343712780) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3277107) (lf 7453376426261984362564) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p33296 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x160c2bd86e6a2f317bc2fa8542a2ef057484642578eca095c0d8517580b216141ea51738df21bcc154517181a6033c00c516f871a1a94093830a9e9b14143bd851a9ca70d4c8b54e4f9c9e394c2418f4c9c9f11ec23b8e4ea2db0da48b5c4ed22c9402e23d900aa2d3120c23d900ca2cf0574063c0c7036106363b9850922c6115c4308863116e22cc43488590a3606342475165837a45128b1c14d0de2115c25e407380e645860e38142a2bf1be41a44f11a2563c3c71c84751e21147e282851ea2bb00cc1d8515b8a22143425851598af616b28abc6130c22150a8aac38d024e0c1a8a9c86d1147229445151518a0a06dc276851aa29b02c40c34d0da29a34340b9817519fd3436693816f1a19453e2bd85a8a29b347468381711af540e6127863904e1405675f901508f240e28a5c74b0ea61cba8a3c66b228d45260a880ab02fd3d563bf85f90e613d3e72b8f5508f23d3a7f8cbdf19d211e46604fdb9d1e3fc423c8fdaa28f044c23551458a0a1dec28d90cd073512ee0a484570975450e2eb854286970e2c1a55141832e06840a147ed90461fb289fc19f035a050a89ed12f227706fc0d08182a27344c489a513785520064106815b069944d602681f4a267143c2888466a263160c2bf8764a25f06fc0a14feb88f23faa896c6f9069544ae8958e3f08e23902895c47f08f23c9a862c77f21890e8e3c183a2a25315bc0208595224f019c44187a990ce1ea2892c1270619448e2bc83d0a24315ec0f85077871207241d147efa0ee1fba88fc0c104890d361c5834ca23b0e2c37c834ca237175c04a8216a23313e422951178ed219cc38d51158a961652889c61f0c36150a888c07d040525b6482896d013a29a2887c76b0e3541ae2e2906b221544361c5865d0cc20d22885c083040520e643388388f7f219c3df51098c8a18e43b247c190461f02883cd951b3a11dc6c25105a20a120423a8d98a20b365423d8d9c94c714f429f870490ef14e429d87048fcf161453147dd823205da3e4c55b0af643723dcc7590eaa07ac12c41d187121e340e883a28d371e0c39a414583761ddc282860d070e030419a886910de22dc44b87c90fde22d43dc88952206091407180e50c5e18c40fc8571007e01f400e85bb0a8e080c3f587e710ce227c3ce88770fba002c29a81e5023e1a6c0ca8747028a1ba41a651038c1a0e1c060824287331dbc1cc51018a0a1ddc28e50ff8a9e1c542f550fd8aa616ec03e90a3040241cc3e650fba1ba1df43b246e18a2614441ea46cf8d9e1b843b250f9810608023fcc8ad0ff143de87b85570aa6406a87bcf150a9e3c5a87ac11308dd0bc61c282f0a1e7008c1d3806321e31e9441a50cb8702432a877c023074d43b602c90eb849e07ca874c2f514c5439e0458416a1cb05540a88416825b14440968019029e06c2871c82521c322dc3f750df91661f1286ec6f5017b1bcc2a140bb8176003c05e50db8116106286cc3890745435e2ae86db0b5143560c880e2a1a71bdc27b8734a1a3022c20d50cf89ee1cda866c82d10e321cc43850cb837a0e72864c6f1029a0cea863c38b0e0243163088764a187143c1c587030ec9430633581130549062632d85430d421a3a0c3c187032e062285fc54d03b142f62b98047077942ee0ab8018a173075c85bc065216b1f3c3d2c8af0f4942ce167822b03b542c60208066a15f190c22650ad8476036c13950ab8df21d92854c4411415429e44587d0a14b00e403350a3804e08b40ed50a18b72179a84ec0312139427e2dd82270bcd427607980b8a12f0e9c2f588371117227c44547e3a12e1f8a84dc6af02660c2a84cc0f900e9425e4568832a12b004c00780749087210c45687cca12714ec1d950918cd21c0c153508f8aae0b4c0ed48a1836e065428d87c9116e21a2369c6c70da61d921d7c035075d201e40388b71141423637b84d6a1170bec2f6c05503e917a62f6852b0bd142262dc85eaa10f175c04a8418a10b1c041a450838a86188c32e8764a10314bc2c9507f811241d612382148fb341d43ec507d8a2618842194739844a3b7239bc7370e921ce23ffc57b0ffd1f86093832102851e863d087e0a0f7091c13950798e8e18c445a9077916e224241ec8ad10851e4e3c9883ca0eb22b443f5073915a1f8a838c2251dfd41be2b183b2a0db0fc41d64881825206c240ac7a1102920fe2b783ba8f2f1e5c44047ff87fa16aa3cdc79b0ffd1fee3cb883e8fb71f6c45787faa0d7102c834c79f0fd5419e2f58843115a221a832c76b0c61418e2af83f3075d41862b283b29093191c2d5479f8f3e21223f2c7db115e1f9282fc7710d7d417645687d88ffb1ff482dc89f0fcd41664378607912e1ee2096c12d02620062301c6070a72180a82bc12f0256006282ac12502460062571c0c101c9298e02c81f487370e041cd4693811a092410c468d8d2614ec3464a6194c20c6418989d094c327cc18a89c694af29841b1834f14aa137c52b4a6195c60d5c53084df14c52b8e57284df15c5414e33082a4a0a306640d08184a09f05440aa841aa09b413c159d04d05663c2c1578f82a09f413c16282ad05823bc2159c2b305923b92826d04d209f413c15c82cf1dc5413e77e82b51ef541367798f79057a3ec2825d04b209a00740108da4a09b412c68a802719fd412e00f802500563402824c1bd0731) (ReplayFast.packedGroup 6 0x495c61a5259a4aa304c5f082b51835495e36e8332a4ab0e2c1c682a30cc22e8c61a82d317c1494e1c6838f24a301340f7524f8c1a18ba1c1c3830dda1f128ccc1b9233149368d581d68ccb19a4332471d8dda1c72925c5210895492601581d2a48f15941d746bb8d2e1aea210c0c5084149160339243a16a0762920c15f0e06135a035c151029e01bc0358018a2c7458c1ce433b828e1bb419d523f8d5a0c3a91ec77b247547960dd91e4a47706ec28f42f38d3a04841794875903221d291cd05700320a5418552378b1e287291ad11b09b60244919c15900311c7e2f0871ea46304cc24f522f8d2e1afa916c14f02fd0436088810d036148ae2198448a4530fd48fb5227821e44da912c4010b5d488e1958142a40f0e2c0a981b0a23f054c1a641fb8242481a0a6c1bd03f60d44378814d223e0cf4413c819104d480690083a6a1c7438c1215221837a447a90fc153225923e618988f88fbb052427387dc9123068c8bf834c8b631f1444845af8b5e14dc2d848bb83661eec3e388baa43b030c0d988b7916e486e82c80e2a43308141a6480d82421a740ca880d05e1485e01880b4a42348440ac82a0a42b00fc0f25211a18248441515213836e22da908c66909ad483e427886ea41b09f4864520b85e2203c43c520982a6060a903c69d05e146be33b81191d7d21368d7884c82ef13bc0bb414b82960cea902c7b51075480e00587eaa40316548ffc797106947f63ac8734a3f700d483751f9a092461a8fbc033075947d62c083d2a3e705540d851f182be0d2a8f7c5390a821a3a8f6c6f5042d47ae2ae868ea3d3218c43551e7864a07421cdc39b02f21f1c41651e58186038a8f1c129093d4786102911ca3bf053c0a88018a3bb12ac2264891912218ba8edc153223947662b2868ea3af1d2c3a98734a3ab028c2f591d38f6a22328e8c2190471473e3c091cd8df21cd28e5c76f06aa46628e4c6a70ec9108630784208ccb19943b251c78c1e090a8e2c59523871e5c3e751c1a09e10ca8dfc029014546f62ea8218a3771bdc2798734a373148439a519186da46428dbc0c101c546d63ad8258a3430db48d051b38b9a084a8d8c565076122062888880a35f216c24850f9a1f218ba8d6c035075946263bc9188a3571f5c41d51a9a1c21eda8d3c1a90285469610385d8a347415c18651a1836a13bc8a240af8e06136a054c0af015200628cfc69d024212428cec1270615466e06091998736458c0715189a312226c31747c390c21f0a8cbc04d03e546562bd81f2a327158c1d551918ede0e6a8c7c58507a546362a9918b845a428c319d0a70bd518b6319873f0c5946260da91678ef20e6a8b1c7bb105944a60de877b0736449641688710a3d447e3bd839a8feb21c43fa50fd824e0cca44dc82f113543e6862851ea1ab22fc03a44bd82921bac22b84bca18b21c444c50b98c1e0912847c57b226941ae436885b091d412643e886a95c7440482c80e4917f012402581b0917b156c2d448bba1aa05e245cc1950f9522de3b684ef230d22d668a847b1a8522ce089866b054d05161c581449163151c1d34257871e095a450c5051141063634b818c915f0e3489248ad87ba44a2452c021217112ee28384ba8a371dcc28d489f8a1e459a44ec50722c5225e37a90c4912b020c8354399870e447a1c0c381073121ce11690fc90cf171487c48658056423a1cec3810739090e1c38242906306e457142f3870a0bca122c38704890bbe1c282ee84830e1c120450b870241221cbc381072d0e561c083948843142c210482f906220ba40dc8311035203e418880e8fef20c43fb419590e6065242bc87310ad1f1e43987c690a321cc428482390e621923ddc8730f751f5e41187d68f6b208c3da47ab90461eaa401c8231005002e433800a8f67219c3d9488f912e2252427c897109d1fce44b87f290ab229442a4805914a201242dc8a510b521f645988b090c722cc4314819916620623e2c8b70f89218645b8860902f22dc40b487b911e2272410c88f1041204e4478812908f227c423481f913e207a3d8c89f0f61204645788108f3b22b43ce451d915a1472429c8ad10a51d1e45d874690f322fc3a3487591721d1a3e5c8bd0e8d1f1645a87468a6b21e429a479d90ea14d23ccc87d0a691e5643d8534832b1f2c0ca400b8f3a002a3c8c79900151c6e3ca800a8a3b1e440054177836e141428e886b11661f140a3817711621bb438d8869116e205c15f833aa167153c859433b87060cea19ec383067912fe28384be897b141c25e448f8a12123a248c5090921108e2858422a30f141428d45178a0a145a28cc5050a3145de28791769e9b06f47a6515f8716457a846c50f21190e8e1c483a2a25b0e2c896510b865641da874c58521d144060dd9100a1971dec86547b98b8a442a069c0d30f7143d633590f4a147154c85150c9870643228c2c0352125460e01a83b2a10b0e2c8424259871e0962219c5130865134e28784d286130e34184430d871a0c32187c38d061d0d261c58348868f0e2c1a3449f8a22127a183c38d060d0c2e1c6830a89b7143c26d44d78a1e135a26ac50f09a9136628784d8a2df0ca48b7509b871a426a831c03520c543b62c290eca30314fc345485f901a21cc42f4809914a20227a7c15302fd393e7278f4ea2ff09240468214a2fb05fc0aa84faa2f7)) (q (ReplayFast.packedGroup 6 0x8645ab8c39256208840eb52d1871a0e3c0f852cf87160e341c792cd85460a8429f92cb802a07da964c38b071a32fc93b8c5ea58f0e2c1c68c6324ee333a961d2c319524b161ee92baa58730a41ec83df159d4afe65c8c6d191b4a2c143cce108f22f3a140cc2907160e341c78c8d197233246028cf524a62db41ed8287172e43bc419883b0fae428c14081ef03e2004c29e856904321e742dd8c4e850f30a466483db008200bc1c6838f257e33540f8838b071e14f42b48287189e4b060448218a57f30a466483db008200bc9538c4f044230a4664838d071e07c495f88410fae076c15a8c9ea57f14f42b490db083e0eea95cc07d01414ade2908452991b323495b92b92577494c5ae52b9a572494c5b752b9a57200bc614925325762d843c983d9257b20cc1d352bb98520e341c781ef03e2494c01c80130a7a2d845b2841907b2107c41f52b9805e4af420285b925724aec14087990fae075a95ecc29071a0e3c2b4856f03ee01345b052b98eb20e2c3b1838d071e086c95c853d0bb207dc0098210a57700bc61481db0faa20e41d383d9159f494c5b0428187160e34140827f159d4ae61c5838f04360884109925316a94ade64692ada4a62d3a143c5bb07160e3404183a710661e7428e8289050e2b3a646cc29255a32a45fb802f07be0e9c41d87d7217e0ad464652ada55a2fcc01183dd00824ad695183a6a56714f40fb52b180464aaa956c3dd00820084956925f217e4abe15a8c88a55b4ab41ee90eea55b00842b783dd00820e3c1c4883b106a1eac3eb879700ca075c2c980db0436189413a52ab87ba4aa6020925ea54f0e2c1c792a58bae025410c52a390764a863d58066a53f497c0eb4c3180de0e341c78c310a6e07c294ec021057a42fa94cd1c30b254a5e00683b0a5271714205528d80220eca940c53d083149e625a8976986330c403752638a9a471485f525fa16a019a92cd0b503ad30d63fd871a9867107c06d8625089930c61c6838f076600340f74c2d80161f52614c38d071e161402c81f6983f0e341c791209837172c8684ba38aa6076c853908880df01bc5d14c13802602da5f0c38f0712190c11b80f704e921262ae884896a301fc3ea8b438f66028a3fbc425210d01be0378c35090611ec60f8c290fee1f343c9929318622d0c29d83f1075a48a40088b5124c611aa5bfc4c121a12d0e0378c350906307c19cc3f1075501be94b8be1005601bc1558339185a11fc60f85650fee1f543df811b02e2460c5bf4339a52e2f84015833900de0aac93c87f70f9a1f543fc87bf023630cc5a182d70dba306c609835306da0a44296864b253e1a22619d29700de0aac5f0802b0fee1f543df811b02c61a1c3884c278926308e02783d2968701bc5a187f70faa1ea45f0802b10be2d4461183aa982301fc0514b43983e11e4614928b05b11fde5f0806f055649e492443398672306a388c5210a050ce693c8ba3071606740d28389251a304c92c8b7f02fe05bc49e8957066e3044119928d18260e245d1819d034a49640bf838b16fe05bc4ab833706720e344aa828517c2497c618854d00de0aac93c802b03b61f4c410837d071e250c3e68b4306fe30cc61387110f3a15ac2b687f6a4b34a34609927924b24a0419b929ca51b4a2c614928d25314a761188c10a5332e8c0ce81a507122dfc0bf816f12494a369468c35174611e460f92958aca460a946c06f174619b494682dea4f349e460d525f97c20e3c1c492950436497c6088221250a30ca92fc21b17c249ec8d9925ea52b4a545f08559183e15141fbc3f707554a565f08ba3005601bc15581db0fa6208494a8c35253a4a6494f837d18354a7e5f0806f055600ac0ed87d11116306c0b98c2d0e5a30cc61385eaa53b1c1c94cd295186a15745f0806f05562e8c01581db0faa1efc94b929d183e046c8c19298a53b157423c8c290db24a6e32f8688a5332dfc5d1816f18354a5e081810118524a2c609529597464a4e2418c1f25230fdc947c55f07554a36945847b18514a2e1c5838d2513044c33582a8a50f172c2fe52858c7e09c2613c5bb184e3042941c88b0bc91ff693780a08007000400182030ffa0a4293ccbe1043608ac10e9278a5030e2c1c489d4a4ff08cc8d9527d871e0e2483547f784821fdc43c525987160e24527925924f70e2c1c79268a4f330cc60891b387160e3c8d952778cc20a8a93ac353155549ce03e80a2984f0e2c1c785b30b72086404a8c26a4e31c1c348526f8f621f42936c65f0e5a1a42611c3d700ce01041f08c22a4d7252c4a4835512a549a60448210a4cf179c932c52f0b21498e244849318460f742b78041077949861ec856f222949562bc83d280df2f8492a806ea4bf30cc1168b7e80df01bc1c68a9ea4b30cdc60843fb87f6497a60bc56510bf00cc1d9406f80de0c445f08c170d664964372814109522e8c6188b510056153445689bd0d3a0484179885f092101be60b81ab0ea206743af806f0dce12bc9308c1f24be050a930c06f186a120c5d1525f8abe4572835c64704ed01be92c8389182e06ac0ce8ba3028612a425684af136a26f44df869d024201bc83591b1183d41ae23f847920d63d32037c389136a1dec1c789a300ba01bc468883124bb416491d4c17a4b20e341c48ac90666305c92dc3171369495692a8c13071a0e2415782bd182e) (ReplayFast.packedGroup 6 0xe341c7838902d6059c5a08a8d151e2a44176930b8eea1afc984c8ab105e0e725a0cb4100de0e2c1c6823d138a278e037837f05d60654416838b071227544f193078eea0e72982c38b24f62f9419b898d044a4c143968c08a60b0e2c1c4930512c20dac4ab530587160e241b4837515cd4c0e5be8be706222fbc16c82ad00de0b941c5838d07122a6c54e833706a22f941188a32a5f72f9497a927d8a72472e2a0868899c3154493d92f5043616cc2f5494787160e341c48a9b153a0d4c4a34cdd80b600625b3c0c10372472a5aecb5d25162ff45b38bf2973b41740f14b6788f22e7a5aed28b16ba151456785590aae154c6588cbf197a19845da847525f632d25aecb5d19ba2d9c5ce927d251611e467053018b76179a97fc01301714bf629f853b0b594bde0088017016d4afe1b689d4973b49f45e74b6796ce03dc5bc4b6780de2e7406d8b5d005e4a2c16381d90faa1ea497b92bf08f203c45b352bfa5164afa5ced28b01ee2e445bc8b8708f64be45ce52fb8e5a1b6434452f987160e3433082d705454bde01f8060a5eb0e2c1c792c0a5db00fc0334cdd96ba00bc945838b071a33745e28b7908ee11c45ee8bc90cc20aa41518011002a0aac16b90bf0f9e1e5c67392ed1695339e0d5819d00ba050a66ecb5d19ce120c9458cdd257f11e45c8529d846249ea66ec02f00de42fc9458479253a004400a847f19ba4bd45b3803f07be4afa97ac7cf0f2e4bb6037857125da164c979c62525e303cc29083ff08a54bb61eb92eb81e601d2973c011002e4b8e07b80b699cf2d74945838b071a0aac16982a30cc211e46734b5d84f62d7415592c905a62ed25aed28b196209ec5ae92e325912d765c58b5d03aa086c93d92e696bb2e2c3ea87bf25da2d749458cb107160e349758cbf0cc22ed4154802b002e040c01880f10236058c05b52ef87160e3c2e692c0a5db01740d5819d25d632fc16b8142a5d74a2c974ccb125c711ec5da52e1871e0e2413b52d5845a075a968c1d5258b429c2f352bd87ba42c295dc5bb0b72313c9538cd4971f2e0c9538b8ea56b15bc2c952b3a16a492260fc65f08d52e8e38b8ba285030cdc61f406f80de307c14052ad8a820862951c6d90b4d4a761c5838d25160aa43308ce6a38b04040818be725162ff2664c07d00fe30fc9538cac9973008c9514c3180464ad23f1c7e3074d30a629e860496c31e4c95e428198620a04567cacf0a9a152c5f94acf997215646024281986201bc1409261255a2b3c9298c29199232e45b683db008200bc1c6838f071207bc0f892d3002614f42b48c6d16c2190c1384b6187160e3c10c8c4f0436076c64f87cd066e41cc3c987b90776335420f8418959f01bc61892ad159e0a049308b61257532a629e85fc96c301bc61891c50d6630a41c6838f24a607c42b48b61071e01bc1c681f10a6e494c6188c29195232fc5ae868307ba4aca8e2c6b318520e341c7925303e24b4c2b492c519522d7462f83dd238a4a72962cc2916c300bc0ec92d50f9e2d843cb92c387be445295dc06f18624ab4140926125864aec01781d90faa20e4962885d87be43ba427c84f10b94b1692992d0a57701bc61892c525760762962c06f185230c4654856f0f9e1e5c97092c50b254b863e7879700de30a46188ca90ade4b849628594a5c31f543d4806f185232a42c7925316ba008485852c380de30c461492c325c54ace0378c29186232a42b785db071a0e3c95987cd0faa1f3c83987a90f2e16542c986250ee217f4301853d0b96173410d81f7195a30fc01c804d10ce2d74306802125c20192959c38d071e07640ea802104362d74302804d25654b8e0378c31255a0a0493092e3110a1f5c0ec81d5005e086c8d992e7987e087464452e380de30c49568c2925c632a42b7859325d22d7401092e6a5d3494c03752e780de30c4956828124c232fc2b08625159e4b9433f872d19124b9c300821b03aa1f543d48c29216232a2973c759071606941c6838f0a7a172c2e681f7195a136461f8039002a0134041821d08da0aa45ae81d51962317c01087cd02121472972c5610d1215042fe52bb80424aea971c06f18624ab4140926125b54b8692787ef07314ab65f98c05255a30a45fb83d925c220ec3d5925321622d3a970c3a7255b008c95652df8ac21cb434452dd82c6140a96cc4c108cd2b3e140926118522b3c5f98c0517ee0f6496c92dd095e2ae296ec56117e62e7c23c868f0cbe2ff296ccc0d09062e7a96ac02f25aa0762968c48316954afe0159244959f0a0493092d9159e4afc1ed8041005e491295fc02f24c230a466483df257d2b3e61492dd25a22b3a96ed25316d94b4696892d8a5b700bc95f52d9985232a465c92bb00424b3e1ee92c780824912345c5410d15498615592cf24c22fcc9578c5ea4c3498415592cf17ce2e7c15b8beea4c30aac96c9261056a0aec5d85261a59e30a463892c718da4b6c017926103ad4b6e10d91b31872087462d52618ac21f3c3cb92610d661a3c346865f0e5a319c2388c68a5b30aac96782bd05a62eaa96bd1c30b214b563e7879724c14b4e1c5838d071e4b4c0f752d1805e0f6495fc1d90faa318e41c83a685030e2c1c6838f05024afc63192d125a70054154853f03e14b461c6838f03dd318e614838d071e317c6318be718de07bc968853d005e0e2c1c78013009a))) (q (q (ReplayFast.packedGroup 6 0x1fa4839879b0f9a0a4429681da85170a3414585330012080a3ccc017017112fe2ab864f03b20a3c3fc87cc873706d41cd416b81ee02ea040c16716ba02046448b8902d64a7461e416b9762120c6528479192a197c25f8ca3005e156462d82bb03b21f4444587d510721f3483987d700de0e3411085bb0bd61c1c41182d90dba1a2429c855d02d6327c64885710f721e6445885e7050a163c4e84823890632940178559057607643e9881300de1a3435986dd05d631d225fcbb1097e11e423f8483192a32645fe8ca48e17158434844bf976200bc2ac8c5b02020aec0ec87cd097e2d6c0a082d8897f4bbc61e806f007e14740418c910b9605ae23c847f192a2dfc64c408182ce2d740ce81a502d62e2c5c28b7902fe00bc2ac82b5020212fc0ed87cd0faa1f4c3e887d70ff21efc41c882111161c2c16c82df10460a44325808117361b742b092df0d122e4c383817306f502063fc81010522192c299828b20e62cf4037838b071e02045c18b8f21120e9c2f387070dba1a2429c855d04322e5c03b858f0a3a077c548482382020e341c78389066e2e0c5c7882f08f211fc5c88b930cbe1b7496f8b9b21120d544a1882312a920be19b8b8f170604041c6838f071205cc1b08353172642245cd872d15aa2a4c411c2850caf01bc1c5838f0cad1c2e08089470ca6208c19b870b1705208e1c589b28e1701bc1c5838f07120a141a98a870caf07840ef87990a3a16cc03b82188ca7040408d44bf843608741158b8323662e6a0b5c16716ba12fc0b58b5d18be0ad41c5929d0fd630fa175c2e5063505ae5da802b18be0ad45a282df05d6194c65e8553045607643e687d50fa61f4483987f90f7e222c0b580819042040419b8a9d0101194e080802b00de0e2c1c6838f25de30fc10e8337046e1c2c5228a2d195a077c04192030f710bae5da838b033a069438382eb197a4bbc3968c3f196a060c10e833702e608dc49d42eb80560ad45a28553045607643e687d30fa241cc3fc8821111602040b5d29d187d0206080806f06fe0cdc2dd81ff04060a441bc837b0516179411f823d0102194c32b877902d60bac45c44bf805e156441782ab05b20b7c0ec87d50fa220e444584bf1756208c546847908fe319c634865f0dba22546008688912b15742b08c6d18de16ec1d385e707be2a6a411c21b043a49ec61c44bf805e156415581d90fa2222c3e988210f9a1fe483987d7112a12fc10d821d24f62e9a25fc4bf253a2e9a25fc337097e07fc0fe853300120a4225fc33717c22f5c2dd84bf0406002414544bf80de078417682eb047a08fc19b8b3f06fe16ec10187990102195c25f85e506f20dec3bc81b5117112fe19b89e3097e0dda385c2370ac2172c30244bf8ede01bc0f082ed05d608f411f83370f722f0459f838b06fe16ec38b870b04061e645e487cb010219644118195178a12fc0dc84c112ba295405888fc93c70e2c1c492be912b00bc2ac82ab03b21f4444587d310421f543df87cd0ff241cc037838b020211e423f8a8d043a0cdc14587b9052214cc32581ff040608f404089e3112a279454ec2ab07160e2495f811a93c72a7436e89e30d112a7629c856119de33645bf8ce493c70c44155870706f605ac4f18b470e5a2d22546c47f08f200bc2ac82ab03b21f4444587d510722a3494e847f08f215646248c4b0cbe1b7454e86890e0e1cb462985eb0b6616e45bf8c46953b156401785390aba15845bf8c4f18a6311c2dc83a725a20f7c31292f116a92a3610d822b24f6314c6248c4b0ac2197c39686dd0d1120be1c68389105e2eac2418c71151a495c62c4a8d9756120c638847908fe31a41668559005e07643e887cf11161e5c546821d153a3006383872d18de2d062dd85ea953b0c44037868d0d661b64636857119ce164454dd2f316ad2a366388c670cbe30e4600927b25ea31bc10d85b30a721a4444ac7070bd520be2ac802f00de0e2c1c68389056a20bc44a810108f2120c23f8a8d05ca2a6c54e81d906a62a3e3ea87bf02352a366008559005e0e2c1c48b41151e08ac2dc81db0fa2222c54685eb146a315e1aa8a3698034bbc62b8c4918962ff62b0926c951f33f46438ce518a6197c36e8a8f25e92a362dc8a8c96832d0495392f519b631fc29c85410dba1a3a5a0cc57189230ec6258c470cbe2dfc36e8a8f8a721a3a546c5eb0e0e08c462b8c3b11571b7434648958ab200bc5d3927b25de4bd410d8bd70b6614e42a081db0fa2222c87f85eb24e22f72417c2b507161faa401c82f1155059e5ae8bf316fa4c0c5f58bef02ce2e7c016847909062ff4606865f0dba1a3c34681410a8a14e42ae85610e0e2d3c97a8c0518122f941ef82250b76425a3f5c3371365059e5cf82ab17de2fac5f3819d034a040401682df02ce058c0c1832f02361ef43f5888b103e1c1c3968c0919c22f9419b822506f51fae54787eb1812086c112927b17c91fae97d8a8f18121544016810100de0cdc2dd8a8d0d1214dc29c855d180a15c4401865917fa2dfc5fd80830f7222543f5841f1072002c1d38039008e0f5c1e88bf690070a444018798951f15843448a8d8cbe11e45fe41678cda00b45f78beb08f211fc5fe8c010cbe1b74982821b02ce2f9497792f5181216cc29e85390aa21a24383909707ae05042d68b4f07be30120b3c38b066e248c19b806f0716) (ReplayFast.packedGroup 6 0x10454688410f261eac43f80650b26036c2e040a58b7202943d687b5107a223454385e7083e189422dc5210891029603f811f0146036c0b1924b0a42140c20f87070fd1017e006800f0022006c01d847b020e14e42a28537014a017c8198419083e116c0eb87cd0f262a34212902880bf11ec02f845b84523ff202fc07f08f611d48228103003600340eb87cd0faa1f3c41e88530a3a1ea43d98797008240a41e883d30912116c20f807f00be027c290816309fa12cc2de8533081d116e20f807f00d2036c29084530c4a164c297840a814b00340078011003600ec23d81070a8a116c00d822d03ae1f4444587d50f661efc3e6883d020612e40524627859a046a2e0c62508a5029600d8fe9059a029225cc5b9150e2b5408f445b8036151411681d70fa2222c3ea87b30f521efc3e68793020611ec23a853b0a720044007841b0832143c20f8a8d08b6036c4118427199e408c29084c708a6189432487650972046c0b185030e0e17a225cc2ab05760b1c7c88fc105f20a9222dc10308f6006c22d811b02de208c7f1445f8bca18a431387ca88b704640308005013d041e8238f371c56251c083411f80fe0282083d0a30faa1efc081801b1ff602960b7811a807714e401d8ec11d86390c6948dbb128611cc11690a31d761f343ea87d1107a1ea43d9888b014a3ab420d8419098e12cc20f8dbb08e63aec41e80a51d5a214c3c9864d17a22f345e78bd30a8a208c213811f1d461894020806101ba037c32487650d2a01ec0838461091a17a42f381950e1a1c242da87ca820f116c1df852f0bcd01ee083807b0a39047e29084531046036c751804100c1029603f8a8708be028201dc03b1a5634546968cff045a19342398a911a4e428c3e687d50fa61f443e7883d0f6621ec4458797014a18942908449083e2a1c08f8d22814b1514052411f8f26151431288230a42114c69080db0ade1e742ee80a10cf200142c783ba820b04fc09c81b0814b17a42f3867124c900ee29d85390a8a14dc54d803b023e02947238eb1045a10640eb841f0f9a1e4c54684251d4d029629c85450a6e029471e8419083e208c71d83dd00822a349508840814b08b40eb87cd0faa1f443e787a90f66222c3cb810508e63aac42987930c9a148425b8e9d07a6122425c85bd09fa058c05245bd8966118400380608ad713ec0aa8502897311cc755852101b6114c312856b0bca14bc25c85908ad71c5474244b98ce217a225bc3dd00822a34032845f883e036c9254105845a075c3e787970fa621ec3ea87b30f9a214c3c984730c9a106c20c84b30a1e107c5468105000a001c01f846100de12241e98ea1098e109c29084b10d66117c2818163013e036c02f84530c4a166222fc6b30e0e1df433c876505921b447394105845a075c3e68793083e2a34259885308e61934082846109120f4c750822d03ae1f3c3cb87d111161f543d4852109621acc03080db08a618949334105845a075c3e68793083e2a3428787cf0f2e1f4444587d50f5211cc0828107084a3a8426484c7084e0184750852117722eec5de80db01ba037c22981950c4a19243b2869505de140c38385e50a5e16d42db85910d6e1f2a177c1bf02fd047e7228eaf152610643e6841f0f262a342128ea48077101403f879f1d8a39143268a930f9a1fe401d852f0b7a17042e28e5d023e39ac15e81090522147419a803f0432091c72a411f9d8a391454987cf0f2e1f4c43d87cd20ba11cc75e864d17b22f5422a827b08be0bbc01f89e30a3a0b8c08f82a505520d0419f82e109b60c4425b86b70d6a482a25bc8fd0cf10bbe762845f17b62f5c72a84b705de27442c88ea50c4a0f441e9849b085a148427d84530a0607048f942ef9caa09ec5ec8bd50d721adc35a86711cfa21e417a880f055207dc17782051d1a08a452644b79d8a1c1c33c86b9148a39f222fc2cf1d1900ee54987d3104221ec3ea87b30f9a20f42398ebd0c9a2f645ea807f0f3a15b42b5856f1d4a0f4420f840f0966117c25c84b70a3a00f401d852109f613f438381631d1a0b3c114837d0cf2027c0dc877511711e7e59e8e470c9a11cc7208b3f109620f43cf87b5110e16e403f87950ae238bc5a385eb01461c1c0b18710968f086c11390751c612cfe2dc807f150e103420f845708be0f4471d856f07ba010461a83bc967b16e403f822d03ae1f343ea87d1107a1ecc4458a8701422b5661985e6953714ec29c85450a6e36f46d28dbf153611cc3e687d30fa236e443d888b15aa4aac6d94ad5a0ba2b541e883d30912126c59e84251b692cf620f8853107a19342dc879d167a12cc207800908c12cf65bd842d0a4213ec27e87070bca18942c584530cf2070415582bd240e0a9c6d54ad5843608846d482150476091c6d38a9d8ae200fc0f14a9ba16636ba47ec70711f92a4e0eb82291d192a461678d1c951b15bc1ee804107752a1e03f85b9081529562dd82272221291617a81f4945b1be439849e38ae248524e8c56f07ba16524aec2cd1c0525561668d80928f0b347fd4943859e3a2a47ec52109f522c63a9874b112b1a1c398482f8d5e48c2411c5390a6e10941e880130831207e01781da8fd301fc2dc9067081514b60ed837b103e1f42145c20902b60d1a001c0030a5a07543e690730ff20a2a001c28d00061e6c3e981d28f7300ac19b81010406)) (q (ReplayFast.packedGroup 6 0x144c8ba8c1c977314442898c7d22ea30622e0c5110a2617025d5c02124bd2e9682e87a296f314442898b7896f7022410a4a9b8b9a08d483f49438a22144c2da4795807e49122dec4b516f616f43268bda8c9f1584347464d8a1a144c321864c8b7b067c25a8b7b0b7a250c4238bb68b7b2e845d2864f17be16f40cf86550a9a1e5441c8a9b176e2e5e01783a6953712d44238b7a8c9f12d45bd819f0c9e250c5cb8565176d193e0cf8ba10a9a2a6c2b28bb7005e193a5d4c50f0a26022c20e4ba58b7216ec5d28bc2972f0f5c4a183af176d2a6e5d084b516f6067c54d9183176d2a6e017854d0c9f0e9c41d87d7170208ac5d9464d81ee113a2dec5110a1e19343278bc721ea2eb225ac4b50b7a2a6a5c8c22302ea028a54dc4b5033e2e5c54d887f1752151c3df8bb70052250c5c883a69537067c5cb84b510fe2ea45e58a9b0f7e2eda54dc5bb044e151c01489431536425a5c8c5bb044e01f40148b90974f47fc88a4b9798162d1e5cb8b4717b52e6604c8238914b00fc452494392860f645df4b47974e12d443f8b971732009c0cf854d25aa16ec28685130faa1f443d9888b25722d1c2f34ba7896a2e9643f8ba8973308b410f8c54972f16f425a4b918a1a143c5c84b93907a2a1a5c8c83b106e1ed444580a30bd6214e0b18852971f036c1eb844a971b0f7c65c4b858b9a085a5c0c54d03ad2dfe07c844a96f315c42b78b2797c645d45fc4b21837a1dec1ce90cd1e992b5690283a6928f4a5c1e744b5928e12d24a1c5110a260f5c1ef83cf009e2d3225acad517962f0c25a894296230f7c033494397be2f2c23e8bb68cab144428985710ade2e948ba8bbe896b1444287851312862f1c25a83f10caa2efc5938b21076e2c4232ac5110a2619523fdc71b0ff62a32386c5110a261c325bac5110a2615c42b78c2122ea32aa5b8c5110a2630dc8ba8cd0969303e42284b4781b618942274b3f985e45d46634b3d8eee1464862862e95ab19445e58bc708e223f45db4a9b8e2e2eca549c54d004e076a40fc559103d293694a86288777011c2b983ba92bb00d48378a90908f143428983f101ee112a3abc791108e2a1a378c04f0dc1067e0cf86f11975067e0cf85db0eae1d3c286850f11fa29344ae4a918eae1d3c286850f149b1cc427d495d9286338c47e8cfb08e633b24a1c5110a1e11a48998011212523f62b2885f227e1b741f8915a910f14442898886901f14dc614419f99ee067c671865117a6250c67d419f833e2e6467b880f19f647ec4ae480f99ee203c676847517a5067e67b88fd101e33b40cf8cbb0ca211c46714887809e0f941e7419f901e15844438cd719da0264288819f034e143c1d9801117a60604234817124f2338a407c72d101d23f647e894719d9257623b8cba928f0264314c50d033e069c287862892871444287848308f632ec671906f002211a247eccfb09022f4a443c50f0a26221c8738b98916b0c9486c488790fe314403e85bd19ee16ec04c850d0a1e301c2a9822d004e08e444388b509fa1c1c67b816323a922d667b822d101e221e6508cf701321d5c3a7819f034e33b439a81850e2e05d44a0487f8a1e144c43dc0950bae107243ac661054d214e38384fe9083004c05a480f8a1a143c27d47bf8a1e144c20b8415001e14e41d947ad8a22143c87a479f818a471a386c3ed0b691bc63788bd28e13031430790e28de3120c23c8cfb0ca2338a35bc6f110ea483235ac779072d19e692c80688cab0f3c1e6800d0a6e0ec2328c65f226518a60bf84fc8c4f0b4c0ec45c1971a45d45c045bd8a1e144c2dbc5cb082916d602783ce896f29f453b84e114e91236381815f0699122e02c918e88c3141427586710a36454c35f445f8efe42aa207d1ff0b250efe086846a8773011c0f143a9843e35420b4c169057a0afc68a41699a320b4c69841658b9a1802083c5cb083101e610a805f8a7a07ca022c5d70835010e19c803b806a00cc00d8011001e003422a85450a7215942b183a90abe00ec23d8103020e017c6d19105116a2dd46898b7112aa08b485187cd0faa1f443c9883d0f7e1ecc44580790a6614c432884590caa148425c8d930832109420f8d91077e0114021811b02c605a40b28503032a1c1c22f4079a1461f3c3cb87d111161f543d987bf0f9a214c41e822d16e22dd408185210972364c20d8419084a12cc6c884610ade123424584890f3a12c42da85b70d66046c0b481650b2a16441dc86290a3a1f2c03c819480bf00340078011003600ec23a847b020e040c29c85450a6e017c7168dd51c4e02940eb87cd0faa1e4c42987a9096e38541e883d3083e12242de840f08c212cc20d8e190b721e742b88ddd0472091c0f9440f88f6151423a8e2703ae1f343c987d50f5212dc70a87d111161efc41e81030a66117441185211c32103c002895d023601840b180db0a06114c38386250bc916f622a847b0a8a11d47138dd5014a075c3e687930faa1ea425b8e150a6e0f4441e85bd0a66117432c8ded083e14e44118e19081e020c6f5821706820cfc26d89988b7b389c05281d70f9a1e4c3ea87a9096e38541e984890f7e214c08184610966148427e8e0302c6189a052c22b1c05017e006800f0022006c01d847508f6041c02f8f391e6602941178f0a814b14e42a280a51e4a106420f854510461484790856f07ba) (q (ReplayFast.packedGroup 6 0x134025830e9083003442047e598ee292c1898a6483c71f940f14ca1837a3192649c82910120bca647c4a5079907fe19a81fe98fb350c1ed8f20932b265463e899098931dc46244c87803e34da63ec3b7132d31de18a8319148d31a61db849098cf0f741ef90048a173d34866850a98cb1dec892850a98c70ffc2908450816b005c05a4c61821a11ba62ac6990d85314e1f7804f224531468a9851e9897054c1a54c498d3218ac3618c459146224a52cc83910b9095612a8622949f293c1b3834f14b1293e527835b14cd31064d08355131930e604480b8986f29f4529835514b92a1633b8675150930d617b810b054930ce0e0817e985f27d41af89d49857013c1e8440f881e0e9a614c9f506ea2492612c0130429291629d853705ea291400a82a89843053c08a4a9180422a4260ec55325a1306632883be8f730adc3dc480d8a12203260bc551212d1bc626f86f0972301f45c844618ed211823b5cacf24c11c7e3b5871e982b06e48cd4c0b89e246ba0bbc35b02ed301e929913896ff15d45bf4a4d821e2932400c1bb1001300601392d4897f00ac25f445f8716117a5fec55121112fe60e4922297c706e48db4be18376451225ec4e7097912ee27384ba8a37141428d4b978ab22e5a5e8c22717a12f6e0108b8086770d8419d4bd9836a46425eac23120fd142e3bd850a97a71e0c885485d8a9621725e8c07d0b7608025e6c4c108352f162a58bc3805e07625e0c55d0db2100c8ac4bbf8aea15dc3b24bbd8cc20b5c34742eb855e0baa178c69905e12ee6102848c89af055426b4ba980ae0f3a5bfc5c70ab6150a5bcc57d07a12dc602981b096c711f42418eba96a715c40f14b4996920af415d8ea6969339941698f90964f2c9c7d182d31cd12c9e15e82bb1d85000e0378c85189e31b410e833705ca000a548d25900c129360d381a512bb199415349478a2603340d848fd8b0a4372454c34f06a6254242bc5d7012a13dc20d48378c32150a400c0c1243644023dfc6610d111e6e04984c908351d3e04482168e1b070c86c46f1913a47a428c46e18ee648ba32ac2d3057e2fa2325c50d0a2603dc22845c185ae0a9229ac50d0a262dfa25fc2c703b1116622c8be9059a317222cc2bb056e2fc220ec2cd058e31da147d29512b9045e08b8459051e10741668c8b0ca211e464b441d851e1164015854d022e07dc20e84bf259e2d7a25fc6510056153423c83d9258e2da220ec459005615340ec84bf0d66107225fc7cf0f2e1534298850d0a2616542c883d70c4a2d2220ec50d0a22101e1ff84b0851f1164015854d022e07dc29885110a1e144c25f8c2119820b4c23d8cb321ea11a48998c6101fa005c00a853f0c96150420e8caf080e2d7c89a82e303e60a3c3cd8535048e171462044bf88b200ac2a6811703ee1444287848307b23fc461b90f508d244cc63980fd002a14fc32582bb097e0a3c17181f4880f153402081d90f9a1e4c28e879d080e2a3225fcc631001116608b845917ea12162418c0e88b311643288bfe88b3045c1fcc47917e9045e08b853b226615942e085631521045e42f81f70a22143c25f918307f2045c5b4847b11fa2dda08bd04b0f7e0e9408b8bff08f623f4607411780820f7426e85310a9a42c445687a30f561e943c988850f9e2a341de859303b21a5c3b882d3059a0b1c08b86bf0a3a22a442b848508b21e742038c92897f12fc47e85c18b8233cc23d8cde8b83120423a8ce8897f144428783f9a51a11a20fbc1f70a22144c59341f78e9e0fe45a980210a22144c0fb8b6308f611e423a8b71097e45d461083e30aca251a25fccab149a331a0fbc6550a22143c87a865108d244cc41b8b710022005429f82bd097e120c37082e3195630948c281f720de170411d8247199a21cc62246558206040432a8b630cd620da22ec2f506650fe63868c8f0e1a0fe429e8bf90de2170407980310a9a309402685310b1201d41eb83f5195611740178ccd04562d1e92683a694ff4a640ec46f187f214fc2c4854d0de111765d48cc3184a144428782370b7a41fc01582cd188a08742e2808303b61ee43e688370f3a1eb45b1845908ba29fa378cb470caa0b34015822902de2a3c0ed46558a22143c07e810308de2d8a313c02b0c4d0fe63788bf9177a20dc5bc8bb90de219543788bbf07f232aa5dfcbbd106e15343d68b630b1200bc0ec87cf0f2e2efc2e08479168d2efe2a685310a1a144c079844f089618941eb859287f32ef441b8b790b120fe25dec6f1184a01340d6875d04f6050418581f4977700c49754b798de22efa5bac2f5054a005452245318a6215bc2b88bc516e22de41678bba906f14442898bbc8cab0b0464745318ade15c42c4865502822d4c2de856f0ae22f145b88569106e2dd45e68c250caa14a429885110a1e007c5bc81d90f9a1fe45e0847b16c62f0c2344bcd8a22144c1f183cc978b20dc47e8b74906f15bc2b8874f090611e441b8b70978700540fa4bc185c60bd46328101051d2efe612804d148920de3288b628bc720dc44585e2977b31948ba8c1496c714442898c2b22ea33123a7c5890b79195689f8b630f5a15bc3868cc5177a19521fcc3f90e9e1d7460b86e722b52ef62b7857108f211ec5ba8c1716e12d8e0d6875d061615bc2b88569227e1c3489a8c2496a714442898b6322ea2d4a5ddcc8f0a22) (ReplayFast.packedGroup 6 0x1d8c3aa8761064204e40d880c9244e0b7a44fc7630eaa134c44f8106877f1d8c3b083bea5ab137c49741cd839a0e8a968c2231a5d49862bf9261049e073413852cfa0aa4582034c02100d242d685a81d2a58f155479b52bf9ce239fc23b8e76a357207c8d58b96a57312346c852ab85c20bd416f52a18a9a411a94ec5510a963cd280bc54d0aa6156480b52998afe07ca875c57f21d53f1694c848308f23f1294ccfbd08f63ed294bd2971a3e349423b8d2ca52f4a5c24184791b314a5e6c5847b1b054a3623c8f2c9e1f3c3c71c847b1e2d4a0e34185aca45f15d4804c55b0b5522962a688a49fff40241ee83df1ffe3e147488fd11e1a48bc7b35009a0120f6c810847f1d4540267eb8f131d2e40247c48f69245f17149174a91807e2a428f1d1e3096149e63aa874d0e62225433f9156828f0d4c0a3527193ce27f44938e5313ad49b64f7893106a6277a933c9e7194227f2932c9cf143e312450e5261849e09c40f8831f0745497e68182211a01496610f8f76875334441d48d409fb33c547b5821d1fb1330e87780231985044e08982d88c6708b431952578cd6044a929c02b1a3d49362a981d880d3008403452458aa243da921cd7f1ff23c247ec802310ba46ac85f52318d0e159a917c0830f71488e3aa874d0e62225490752158eaa1d3439a520f8cfe20da210c86921c21e7a1cdd20f0841051e0a3839aa41b050c09484b0a4171d543a6873105b219fc6c84f659bfe08b47834e019c023d9410f8f08a40b0d4c1b48a528d831dd4360839ca4070d7457051ff8ec61d848fcc10d08d147ce2c78630a3e33acc23b8e94a3ab1de41ce4adb8d2e2b6a862c559168d36ae3bc862e8c5b36ac862862ca24b44948654e1187b6384287cc77721f1471e3a6875b235f1a0c3734ce7843e339a8cdcd9105bd46468c8835506da257a8c8caef06a626126c8cd910551442e30f910b0cfe23e2885c7550e9a1cc444a867f222531463b98c510dc10b5608c82d4812f06840d4809720a923ee2e784270829231e3b187610ba20864885808d0361200e1ad8ae08d83200c36041e5808e0792462c8c5118e0d8447d518f8cfe0b7a755c7550e9a19fc3998eab09f946161ac835b12d544ce3ba91329533030c0608a9890171fcc4055159806202da462c35506da23128a2c803245d44fe2e385fc920739bc7bc82bb1de5147e0de851e91f3171c47ac5fb0a851c6643e87188227044c236472f89e61cba476c8ed11ea240a476c8f906320c5c47648f991f22b22822d045093d31a61498c690695420e2e89082a2730f2402d43c18782016a609c00d182544d61ec92b4a2671da4584511786b22b7a72ac1751ca91c76277871c9b231d8c3b0810b1b21445675d8f2f05763e7a757c7550e9a3aba063c7630ec24324063910b81224322879c96915ca0d8458450e7a1ce25fc878c35512b5439e6dc90e386a62bb2315c58f0ee218aa866c57d07a92c163b9877516090326064805aa193174410c50b78afa0f32855c537215525861a7836506ce2582855c5390c452b6e34c8adaa12f1a5c1c050938eaa1d3422d8732a0ff173c20c5075a0420f6c8095067810e02140d85049801a003c06c504580a60f426d3c697076e369c24850338ba20852802c09103613fc613d90c89f970a4c8968c6983420c2a211c3b7084631a27ddc00f04293d3600983d09143138c0a488a0996b06ec65a4ef9988a1b02625c29b18953af62ba85aa852f0c8414b450b89d6142a1c0c1b506da0e04401893c9d5f13e439a4ead8a7e15043114eab853647c249dc93b12720d4c51a493b86ca0d3c49d4ea586160c2409781f28e831da40db87409d43454c360474186e613bc3398741230d3a763aa874d0e6139ae2ba85a89cab148473c4e418b8e180241bc61d106d24f63b486710d7d1f6e1b9893c85231f6c1484e3d8cd6150a14bc2972339267678e83db1e251ade06186b68d8b163c4ce46c18d8a1cf43604e3b82aa11b2718c4eb14f91d06436886b114621f435f8741222d38be59c86751595213e06286b782421ada426c67715911c768fc871c8d6f0edc34e884c8847213c211450b86ce142a283c5070d6d38663b9851e9bd7005c00a80d89bbb04cc1874ccf964e2d241ee81689973048424746b7870a1ada511c77314452c9e5938ccf1bba3cda0b4c169197131262c78c488c5718ac62286c49bbb0afc1698eee909b21342114db989de0db42854db58f4a1c6a6d9c4d909a605642354dab8eee145a667cb271c852d265a48cce9b4f064c2114da387be0f747864da1a48601826c9c56f24c519e601086789b23043c0d84d23a0e64442689c15f02ae11b267dc02117b60f7402090b699ef04cc1864b9d973a1f32677cd9f202e0f6c8124b47805e2d1a676d2830fa10ee62b983b899cf009c95c926f03ad31de3728c7699c71b942d7416982d234b415d8d5e9087210c2064ce18056075a44ac7550e9a225238fc4ef2426412438f41778eda05da47ac8f5062a23c266dcf351a820f7c78a4cd79dea34cc1ef8ef899a33f2c6b783df1f75333e7908e3b057e3ba2666c04b093d331602c81f2998743c40344cc18bc2284265dc03f21e51f662b88a9d0fb2164a65cc1691a8532d634c8460996736446d083d91b1532be02b849b07a5319650e8c6513e132ae74b8b631d8531de36e85669497))))) (q (q (q (ReplayFast.packedGroup 6 0x8ec139532785a63802992c08b00314c8e00a846aa64316e42064065803a01925c6c03f17194c7e38a854f0bc94c7633d8681106d3da61c686a50ec9011604a80449ecf016498f45a18b42166c2a14da38d461b9a3ccc0110f31352e7b38f6907ba352a4ced31d1b46267298fc58507a14c7669f8d3707b234e298bc53d0a7216b2989c66505452136338884c8cc7199c33187648d4f1a9c3b28667093d201e403893ca61b15ec0fa53098cba196c3b2514583721dd48a2839ca5f706cc1ba809d02f14b6e86887010bae0d3285cc0c521711fc63bd87f0a5ab156c2d352b98ef21fc234fc6a10d3e150a47ac5f311e90cb63c3832d0e194a8e3c291790d3e19ec37351638372458a94ec329115d458e8b180e4a51b167c946523b8eee48ea370c77306324c24370528d8b4a4372941c3eb23111d163a28630a4cb119426d5259879a42dc922c5810ec948be2b183b0a44711c423e903ca3e7163c4e051b5a236096277cc58f1df247ca622d1b5061d1aee2c7860d188a1aea910c67709ca3fda3f7c60d048a1fbc8f9c77123e5214630587710b1e18c4449889910b62142907d16301c5482e0938142a40b00ac54781d89b4f404c23a900c90a321446d351cb8ac2472c2ff51c78cbe119a0e7c1cf203146e68dc8aad06d62afa8dcc36306e22bda8cdc6610551464629b853d0bfd3b7e76f82251e0d3116622863098af068c0c14a35946a315c5215189809e01d28b3c5d3082945762e485fea2670cac386512583920e8a484c6f7121120663ba87f1837a449219ec5a10b3643720c5c7f121c22064412833d0316459a384c70924410fbe2bc83ef0b551b3e2ad853d0b921b3c2d44c2d985a074a896c23302c93e1e08181011f0d15d62ba92a2a1e715ac6198502a127275c493835313cd420e49289f506c22752837d19121e5259e27684df12cd3ffe50d8a2109d224c275ec4ed25a9063626f818c9d57156494e4e3d8bb64912703c77322652c163b88b049c03008485f4c018aa6300214bc6a9052d312e37e8c4a99ef1abc67b4cc58b0a33126f0c7550e9a15d46e18de10e6133360278ccc9bc7188430a82709bc31a1c9414b7988562de26e1c635245d36461168ed29893225470049ff93fe08b41138ed693ff378c1108dc8925724a44ec835313d1225644d889491f32974902893e913f3cd492c8e28913708bc112822b1b85225644a8dc70442378244ac22d262518ae019906e8c13158c8ae43bf809a4a62034c0f900d10a2e2ac92da841311ec70341cfa07a11e476140c7818e4a3472340c788ee120c71f40698c7603dc8c480c704ba10f47568069041242ac133875b112a3af48e384a5115e14840e79051225d073e304828b2632073a145c92d124e2474495884f1241073e3aa874d0c121cd439985db0cda0a2c506862b039e27ca104c57f11f20822145c9e713fe073e0da828a80d3031c3aa874d2372176c07b80c7087a110c25290b70272462419081cf04ba42ac1d58ebd065e0c44756821b0556036c30485212126061c16b80ed04660efc44f88fb113634347ff80691e21226e6248926912b110c06342098eaa1d34398867f112a097494c876100aa08223b0c57f03e108263b187610e9a1d6c18688370afe420c11c4113938a0d4c49040c7a31203dc3aa874d018e226c3988735047219fc34185d104ba08240e380ed2606044a12ac9e714020c5c4e441138ec61d6c8f184b1022613144404209a312226c07b82390ba2031c91182550eb622bc1f880f7047203b40e38037259e0824905489b818e46242e385fb1136112430e82e118cb19fc2a1489b818e10e4170867f038e46242e387630eaa1d843a6875b046609740768623226222bc44d8d9105b1226e8a0834c8517226c8ea40c7818e0a2c911844885170cbc8c480c70892187498685fb0b8e0c4413380f70eb60c8414581870e5a0b7c71e91e28517176c1458eab106d0a2e3aa874d051613749078732851718249308c65244e4992063d18901ee1d543a6919b112a1cc411c867f05ae174412e92230a8609542be80f7038e04e406380c9051644b40ab93150031466e8c4825d046610e407680fb1d5a03dc1f892b91e9e061c396832123354ae68c485db07ae099c10d80f70556036c3b1860925721cb42538c191e2201a4686893125f624ca95cc32125713196632926d21f22c844f8531587e200da12ac57f04a94c168b289fca4c3279c59089fca3132f4c8c4926104e2188422d9214a4c34c140e691890eb6110c98a9261262e4c6e4579319941e27a418b89caa62f1d543a6931109ba1cd298ac3fd238d4c3e77d8df7043e3d72982c4430622462490a84dd261e4c12989c227045e3b52987c2612621497e987925ea62327a45908a0aa61f089c1168d2ea61b10ac224530597a609c2981c57d0856188a97dd22721f14bd64f3899125e70da44934c49924224d46248932a5df34141ef8df0a52727bc4e78317143d489e0de81b7124946265e992270eaa1d3472086870e6609c4687c62108b531968c48c649a17342c1ec8d0e9b570f7c1ed90269137226c6d5408381064a4a681c21d1a0545de8bb8106a5731d543a6873305be4ae427e52279c821a1c91382e0a5d711f42388d98a313462487c8930a31343e48c489eea44f390407b83f1006e10e41f3926101f642ac06586870a76) (ReplayFast.packedGroup 6 0x15045e54c03a24e164a5f9c6c909612f2e3cd81b0898f174c263841a976b10947b34b9d86964a925cac0f9256d2e2e331846c882f023c214841696d714fc29d85a696bb191c2d74823904610941d8800d001e4a041e84b47884a0f425a2c5650d212d0e20f8a8c967f13042364a4782be11b2517c2bd059e0b4c7304a2b94560aec1668f8294573a3c15a8e6c93ff3fdc2418fd493a31a9494e495789da2c824a1c787267922e629c85410d21221e0b7887fa4d625848c2895684fb09f47bc482b8a2247223a2c6650551063e29d85fc81cf09340f9405f848e017c5ea40e181c2063c07346c38ee220a441588a3111e1d14361486387ce10ca42fc6f90d35213e29b853f0d21211e0f881ef0a7a30923e5c7870e191de632186028e1f084404690048caf130c23345e79f8a4afa2e1c53d0a820a9c75245bf909a38ba1c9c54d03a90dfe3ad83bf06190de62e5841a86ef374c10e8de885db08bc6e242e998820dac1a88aec85cf152c9634285941e163c5064283804e076c937809e850314f429c85a8847f14f429c85a6847b1a94185418b852a0c1a0b6d1df02fd01ee4ff8f6b1e2a087c706400b99120a04155818b04362fcc0058c3f046608c465e8b8b214633243ea87b30f222ed2005c2810556062c10d8bf307160e34005833718be4a245ae8cb1004e2ed40b78103151e074a005c38b071a0a0c62f92891962002c97c8bb508f632fa005c38d07160a0c62f928919622fcc5ae802719920a04155818b043601bc5a2837f18f2074c3e687d50fa641cc3d9882103fa080c11f823d0b860a140ef82e905ce002c03d80fd0552198465f82ed02da06543e583930e1e0de2176c37b013e0ddc38781b911710a161c5838d13890a0e1418bf3050a009c040428585020aac0c5821b03a62fca141c7cd050641cc0c5821b22220202141c7cd0ff20a04155806f0a6616fc2e185bb051a0bb41c4838b13aa32f45a2837f0506190c4f042838ef216c2140cbf307160a0c1408c89056a26ca140c28317e60a045c58027255e0a12140c18b04620a02142c2830316086c5f9838b071e322419b8c3f254a08cc1188cad197a2e2c2dc8553214633248c587d506c22d0a141c38b071a317c964928925d1062e5f9838d109e211c0c582851992009c5da828318be4b24169885f14650a0e037838d0576179c519828304fa077c61645e7871a0e3c514827d14550a164278b8b16ba49ec1408c5e8317213c4318c5f03162e2c93d828083170aac5f9838f0712009c0c590a303b632f49428ace831733241c4838d050a291c1c78a2b0556213c5f9838b0f9a1f4441e888b0cae30fc88d91b3042632b465e85b30aa62a1c8c593210bce1e7c1aa86eb0315195e4318c5f109e0cdc644428590c6317c1558c89109e0a141418bf307160e3c1c48337187e46cc93d8213197a2e2c2d985532146009c8c587cd0fae0d5432b8a2e90c72ed41c682ab1316217e1c6838b251232c45f9806f16ba009c6648103071e074c3e6851d03be261a427c38b131a211e6448bf30456087465e91b3187d0a061408c888f5b10946294791804a05bc051475d8aa64b14600464d9492297418b8a7a8c1f15c42c944b5824e0e343b284b5115d14c6093838d0d5e33dc3b284b5861e0c8420ac34314990fee307884e822f022c84e40a19806028408b8847196d045e3268559022e218c5b541178ab200bc050864d022e067c29881d70f9e1e5c1fd85930c4a143428980f3089d0fee1eb83d91286331a08bc0a10a1a144c079840113a102860508b6b0a1e144c3ae8cb7022e334c20a853910bd045e0508b6b0eba32dc08b854d07f5045e5ca807f01422dac3ae8cb7110e331c013864d03ae1f5425a87ad0016011c08b83fb87f6067a25ac3fb09691d760508b6b172a14343ae85130f2233cc3288cdf08f212d462984030db2478a3c8c4831795028605085110a2600fc0208b3e81432e543c88cd310fe313403e80a08f232e5403f80a1968e32dc05087ad17950286013864d0a1a144c00587910faa1ec45ed80a101b6067c32383f308a12d1e326855910c7218c5a349d18c8e1142431c3d70a22144c1ef83db033e48cc663464d993608a41158b950c9a33c23d6c103020231ac3d68cde8fbb1f7473684771ccd1f7624184791f391f0e131844c83c701f43e1852b0a52078c10047c383ae13d43e6852f20e608023b3c54d17b6470c4e844f5973a075a0e2c155038a13d40c1473d89ce1f743e1889c8847047439e873f0ece27a43bc877b0eea4d345068a0b141e27dc2518a07088e10ec46d8a050186108a3b3c767141e1dc4506934b13ee1dcc50581ab035206640d0888110c51d9e3b38199066243629a5c767269a4d2c4f4534d8ef21dec8548a0ca69711045058773267a283a431ca070e7e12b450787710eea28344f48263087626ac502884f024e272a42cc86310b1187e1c7861f0ec948ce2bc83cc82bb0574919532580624c929a4c08f08314d1e1f1933aa68b15842fe4381862e0e029a1c65d0cbe135a99fc15f015e451c99f534182be4cfe381834aa67b0cc483b533b8aca0eaa99cc5650a854cde2ae8688a65b15849965335866209da999c1a309b502be0af80aea6631bec37f8542a65f091c662532d8b96150a613c6370ec90fb61f68c26a65714f430043e580660f948c4532990ce)) (q (ReplayFast.packedGroup 6 0xb045d94bc797da2e841618bf08cab00340fa45118af616aa287c63f11790af62878511057a43d432a8bc6a5ff163c49a515b87fa456a48ac4eb122933a62868a0b0a1e137c5044c7381e22cc601892ff00e925fe57d84e1160525de598897f09c225da598c4e309de2cc2370c6e114b9195667482d317fd0af632a8bdf17420af45d646558caa31cc15d8c0ea72f150429d8600a72b158c19c41f7807e01040fb535d801a4bfa910c23118711a76236865f0de61cca32cc30d061e0c841534491875a0eac006853707a10a4634e81fb1972124432c8291077132e634e8cb898d30c7c9108c6906161d249ae4c278c82309a33ec6850cfa150a9c9c48d05511c0e0af8703091a0d2c9c592fba18202ba60ac76f182922de04e88b697572eac5ed4ae381822b8a86fd0df25f546a60d9809d0f3e46a48db53918aba1a425b8c05716e14e3e04e9198a71b477c0c0538b812a175c10a538982a606b29c3cc1b0836174c39a5385837e45040bf5383887610f413c42bf9e160afc772538181aa00629bfc15509ee06b29bec8f5041622c42a1537b837e06840bf80a7015a4152571c1bb15c54de68c5827499bb446c12f92a48a6315ec2bc8cdc834f069c29853538aa62a422ccc6f70e61165e3ad874d0dcd14a62cc85290b2d4cf600f8066a48b15f4922485990b24d4a957c1a526791c760db871ca4cb06e41ce496187222582097c787025d15d62ae8574a37700bc957451f8ef6147a32bc6670cad0b9e2ac82e6984b0c94612418b8a9a12fa095c12b031505660ac926490470f84411471d8eda1c7238fc3750e3d306632f8c188f7308743dc480d870a20328c2c34f23090f0606a83c09c931e048dd4be3856a39223ddc82d0f762f8a13ec34f062609f29bbc0f704714dd6093830ea4e700a4939489d82aa06b242cc85911394dce37b8732a6db1b642d4536b8f164362937c61b04b148f6198832b0d1948863a9874b24de0d2a418c83124790d1e1a583470baa2dea8b1c24704e12c7e36486d50ec9178e29785e296372c7c4b884e9163537a62458de9115d3f0e23f84791f850dfe30b837e951f0b4c432802b151d315e3508586835f066c62b40cd819a10ec30a80d701aa144c21b842d0336068c0d791ad02fd2be60198074835f1e1419481ef035e066c0d186d10dca161c321916303062be427d51638da206bc63b90fa95f31b443b28c772661033625480cc8e031dec8b1450b86ce25fa066c6dd0e0210ec06b80cd06620cbc188826f1eaa142a380c6150f0a06bc289936b06521854323842d08764db406b80d503de1d4c2c387010de61b7427e91790e6d1c0628981af065e1e1430a843b26da21dc38093090d211c06198832f06222be44df870112962acc55b84bd15612be62808af920de2cb49108b3495f31c0457d8b0312ca12f457c470192c232822d0c6fd0e0216829b8c023182d4dbe1b08ab6a6db4db419786dd0a06302a480c1b7036a06cc480536d8c2a1e140d785130dee4dae3688764a6d3136c26a86f70a05142e4dc8a111416142c4f453678ab617f29b2d3651ae60f747eb536587b60f646be536381f209e27d9c33123153ace22b8eb29adb0f747d94d659aca0f646b64fbf87b60f7c7df53538d3a4d4a9b0c72d0c094d7e3c390d8a35f1df48d7535d8332436292fd25f0751204640887cea6b71d543994f6d87be3db2418d05910614d6633a831922893d5637c8f54a6af1a6418b86bea6ab1d4c3994db59b6a019a9a9c4571971366e6c28d8d07b2366a370c1bd0dc11aee3b886baa6a30a4c16c534f8f161c3238cc71910d54d3637c87328b8b01fc10f85c50405209e413833aa697099403a533d834e1d92974c64304f12f0e2ac8bc2a593054c1a35005820648124b0d00512c11146312841f08a1078e01381e2a58f00842a992c503ad4afe2a890eea55f15640eb41e58ae6079290dc7530e6147a606080e38376038a517c1bb2436461a25ec4ef036e1db425e91e9230d28ae5178a2aa39347240bf529d85fa07d2942c1bb167949d619581d0a4df065c86c526b894a1142919c4ad08a148760dd90f8a393054c154518b83860e8a893c09d2439340e6838d031a0144467f68ff308e23f5a7fad03508f23aea7e3cfc707be35aa39cc7391fea3d841108f048e73444439c8f30a22308741158f72a1d711d42388d1ea0fb0f74801430981ae41f20d6c1bf030504be19386a5071a0c2c18481ad025e43ac3b250698cce119a6dccdb9141541260df9206a00b0db443f496190fe258493a4fff89e225e27e2c5610c013de636a878e9ed73a3478482d31ff93aae75582cf14553aae7558e47057238ca755c2b705a23bc2733cebd1ffd132e3b284cb1715398639587250ec938be21281069c3337a41864e0d885a41226dcc9291b7228426f4c5810d5e308a6eec32519ed302e50889b9181624a2679c5c70b921d92678c4eb1421337e34285668d1714e43454cd38cbe11b2664d0171d563c542a38f12998f19ec3408542997f0dcc5734cbd8f0628b265bce43056e3bba3dfc7bf05b132c601683a6995b152c2b8840e9937235c18b88d2991327bc18b89ce98f3020c834886698d70eb401d83aa98bf173411a874e98a706ec70c4c4d824e17b2620c6af1bb92e9e1ef8ba710b930fe2609256984b07249054bcb821a13048fc8b3f092e) (q (ReplayFast.packedGroup 6 0x2c4c8b28af0a7af084c387854102521ac29eac9f727a72674633822d1a114f4610a8c2f8a720eaa174c21b05d230ba7a6c213042214f47a653cf8efe1cc29e6c8bf0ca20b7a4b5c36306de0dc44b553cb95e21fc458953c9a6c246727ddc4811b090ec67dd83b0a78f06740d58142a78b024410b53c38ab64f0286bc55b0c0138f636990d68aab15542ac8e3d1e714efe45f868ea73f022c219533d801e0ec2077c38b051e0af49cf40e98ea64efa035c0e901de00c403580a726794f065db85fea77f17649b053bd8362042c70953bb8ac21a2c2ff53b98cc611aa9dbc01f07a54ed645f868f0a6e1ac29d9cc0f03dd4ec60e08180a5974b2c15243818d320e029d7c4a70d614eb69b0828e9c230c8c33e86e69a1701440fa4d099a12342c1ef8e10a7570c848ce53a98a6a07d2705c1b703662382702c28f0a6a4d840fa4d099c0a382c1ee8d08a74f0bf41474f7588fe120c7ba53a588fe120c79953a388fe2fb29d0cbed09064052231c46309f54e7e37e8542905720ac3558542960f13bc4a74ad395a62c1a801c541042d40061ef83dd2002401c2399002974b2e9403346058a76181248ac4df12294e7666385969b7714f46c74cff9b7633fc1ef8db0a73711e42418e20a733198c7e4c10d08d53ef66d88dbf08ee36da748ce9108fe12047de4e919f6e120c7e44d2988fa39e268fcd1f1d2e34a41ed8ea29a3f347c1ef83d91a41347e68f83dd1d214d8635686a90a854cf682a81b0a667085c2a082a8a6271df4365861f198d3db62e9828e9b1f150435846d78d961b5c1474d898d620a3a08acbbf0229353e36886e3051d312e30d91131896085a24ec0570939353621290e499df002c5ad83df193d319e6778c671b120f646c74d4b9a96353c7b68d4c9a9f0f641ed8d4e817b02f4302418b83163eba7efc69f0dcd3f469b28fdf1fa14bbe9778df4a6131ac45bb52eda40e1d4c8d7434781120d1c108529d8b064a7292dd0fb0bfd49660ee806f0ca20c045db85428317062c7fc5245a6d213f2903c68323f31df439851f58ea61d2437351f182fa05ec0d851a788be430c27d4c2998520da41b58936a2bb189495a515b806a30e2898c56126c13f7e7ef83df1ae944260df88809f633ec41698e6e853f0a7c2a150fb8d3e143287ac727117d4356219844ea18f158c300440f8a96103a09dcf0707be34d209ac13b026a2d32833c13b026a06c2701c2d31c05412609b813d03610b2e1658f0a9fc32d3405c4f9d811602e207ad1df036103ae07a80eb03612b4e18a8ad28fcb1f945198a37062e2b221cdc39b123d189e2ab8626823f009c08f48438b72210a7b7c33f0471384e32882a48b5b22bc4e885770b59379616782b51f392a265448de51c26087c7b74de5844208b46f24f31899e4aba76cc345042d372e1a2821895771bdc0b045a18716168414740a180fe02821cdc9a31376270c1cd89be9513372c78f82271db125be76e8dcf044e3cc2270c4ef09c225ba0a6ca39155a2aec5448aa5029a2af224ec49d23e93da6049841a87370e6c9094e93937e32d44d84e6186a244a2679c19b234d33a61c681270361329e24692568197071c06581b0857f28ac15f8e36992f104437f93330865322e190912e98d30a4c6344c61841a123262ed17104b1309e123938a981f015402881b083173a347f08d7f180e1e943e7818b1e11301e02083dd26792ffe36e85370d1d2fd68aa8bf199ee451a5f6cbed17e23ae423e8e9297e311c42398e9a97db47c475f4be9812206c25b8c1c31e9d1f262ad87c922b907562a981d494c329844d8925b1591007e00f8b7097bf007c9224bcb803e309a58fc01f163d2efe00f9312976f007c67944cb803e132a5c5c01f17152e3e00f904896ef007c7304105803e0412387c01f0e1d1d1600f874496d3007c5e5461f803e187a25ac01f09692d7e00f91f88d4f007c353495d803e25725a6c01f20cd198e00f8662917f007c9844897803e49623fec01f21a91b3e00f86ce8ecb007c7b446d3803e2efa332c01f2211117e00f845e8ca3007c332464b803e481a086c01f021918a600f88be84af007c12b45bd803e225a29ac01f2261144e00f8c068a1b007c87d4485803e1b4a15ec01f218d0a3e00f87648363007c0d84283803e198c63041f7803e2dc41e840618c8e489200fc01f07fe01820cfc16f04520a0a050d0a3004e1ff2030c535003f18a400f8ce901420a3c5af8b4d090611e45bb865116d1007e3258ce901420a3c0cf81f7057a1434289801f0b7a121470087d50f52019c5c78060890b2fd423c8bff0ca21212325c3fd0c952ece3e7879725692eb61238238974314ec2d4464b8c8e192a3cac0210f2918a66748629014111661fe85ae883b14fc34743f9845a431215ecbad07f216f45d082bd083a116415582cd192e1b745db856508f2322a1fccba1057a107422c8be917fe16f436e8bbd0aca0fe25d6cba1083a116436d855d175a2ef45f44bad9742157420e86db08b20aac5db8bbd059a2eb25d0cba1181e329c1668bde97432e845f882d317652f1e01092ec97430b3c1688ba088ab1c5460b42bd88aa194415e4baf802e085a22ccbaf08b20ae415b82b5181e2fb42de86db22b5116613d845917652ede347866118b92ebe188841c803f007c01680231699007e5db801f16bd10765e3841d175e) (ReplayFast.packedGroup 6 0x106c00b853b08d914d60ee853492ab0b4c4aa475d845a1d7239ec3590e791b3e2e386cea7d329dc3f88a5ca6df0b341678e7e9c0f477c90b4b0b81b206c2105c1570415261619088ae92a326149b7836706da25423b6ce070eda2c2a9f3c9b927cb27a49d1c319141d404623a93a320214e8629e801303e54dbe55a837312d126164c28b0906ca2b32689c66b1a2622ca650ca0b194227a2105c20b06993b8677081b0a107043c0d8506fa10641ba14dc29b069146164938a0306da279a878c7850dcd439e4dc83671421420e8739082a1c7438c878495fa6323682454c95f11522ad41ac8ae4915322a41b28aa892bf25a4454895e939b1a5c4e650e3a1060db487150f1926e43c449246bd8e6e166427e429f8ed219cc35e420b84160a7c1a54cbfa6de2a8a5e4d185197d1d9e3b38d7a910f020464c8bc90716221a80ac33d279d402e04882189fbb40549d0900b17d92afe4a68aad06da2afa3b3cff31e0a1d9c7ee410d821a2e2a38cc76d0e32461a8a6d0f322994f8e1b389a09f8f455c1474e319f8e3eda415c82b051d28d65218e31146d25065278a348fb725043ed8a668e3b0d8438e53e18efe1cd29efc99d1a3e0b347e853dd94d61fc452d5151981e07ca2d1c5a30a8509ae26184fa829b09ac0a689929d431dcc33a8ea122a14f6e45f91ea9c630db449c4a83950638c459053d98df24f3a9ebc6f7051d2a063f88a80a5af4b5c976494186ce0d944a053d58db20b829e9c48308f63f4a1cbc775072d4ef653b912914b94c3e6628e18a5af4a8c35091aea3931844309867d0b2d46e60ee81f10a6b01bc29a51b3975246ca15ec53d0a821ac415e51b3998a48fc1e65057940627f427789269dbb087c6a44dcf9b9e088c76e4953845208746f3494b92d6252c1b58952987b086c8d98c3c9ec30d744a54f5d86a20da44ad4f5b8686043c154494986a20da44a44f4d9bde3bcc10f8f5a9e7b0d340ab8e13069137f67b08dfd043e3c1279dc38d20ae00640d8810f061d30f65f78b89043e30f2770c15d1ed1041e00b81069dbf11b44174ec7a3920b7a75ed2d7217d37de14993aa965b13b4275893689cf3af459684e712f1374e2768928828f27bc50f89df12621dd40a34db9917e1a22302c5410c090536321814c9b4700b46d246ab8d56161a6d0cdb913d136461c581b09aa3331c3984d2f9dbe08ac76f82211ec526f64de8d40963700846d04935926a248418b892489c32c6c27084ed12e911162228ed0899f133c110822b1e7526f64de8d5099773d6c77982211f5d31260178cac95bf2b7c69782251a692b7e110822b1a910dde6248377044608a477049f98a6e14fc34449bd843a35fa44fc55919751a9e26484fc899f3b1c1128eca888f3d7410e8fae888b3cf410e8f48887f17541094415958a0ea65908aae86471754147426d845237da132c22b045a37ba0a6c0f7029907de4f3912913f905364de82650c8e07dc3538447088a10fc07c80ed04da18ec07d87850eca086c19183a9189246e437c86f7029a0d5c1b18ade87531e143b2832324be1a941c68895113e0f745448f67099e068420a830e86470c8c8fa933b0752374a4dec1f70d4e1e1410d82650c761d942ea8213068245ba353c0f70d4d1c264f389fd1cc2275a353c1f7088e111421f8d910d4e03e413687092796226e4db89e706262722384d25f0c8e12a41d48491075a0eac6358a89002214ec1ee846b11351a9e6c88447088a10fc0fc826504da1a9c4db89e713fa27e44d483630e111a9e6c880f90c8e03ec31d80ed04ca07dc3c28445087e26f41c586a7020a0d146a746a7937a3d3410d86a727a64cec6d18ccf13613d361c5833f277926f610d8f4d267a4f4a4d8c9bd1362268c1fd89ba9b23111c222843f1b2209941368dd29ee3225444f4dd393ce27f47b89129043a088c1128dd29ee3279c4fe89f913521086210851e9b2307dc22384451b2203e4323826d07524cec19782e091373874794821f1ee10ea603d83a9113645865058ddfa25227a26c8c1f70f0a111421f821b04ca03e407686470c7603ec35393d3267a4cec1c582e105be0d046a746a79e9a0e2c2678345112e2c7c6a78da2899f007c9ed44b589fa166428141f781f6192431d80ed088a10fc0fb838d19d2133c7b381a71b2212d2267c445088e03b431d864901f607dc67484b1024e0e34357882f0d4e0a3c08884ce9b231d4c44b41f784da111c0fb8d910622282c507881913d1133e0d0849f099e11b26e2c9d9141639844f44d9181ee4c641d84a2793a627d418b8a2687530ea41ef889e87634c3c1d882271b210ec66e282211bbd07de1368447088a07dc1999161096107de07d86490c76191c07680f904ca03dc222843f043607dc9ea93d907624cf49ee93d70d614f761c5828f01de0d042b282dea7af4cf41c5888102b64f429eac21b27ae0e2c7a693d4a7af086c9eb93dd0a7a08540ad8104a7bb086c9eb93dd068a04129eec28f13ee4f4c24c83cca7af084c29e85d527ae0a3a0fbc43f088a03dc13280f901da191c31d864901f6086c0fb93d907624cf41c591610d6203bc147856506820b6a8b0c0f9025245820fbc21b27aa3d341c581f70a7a2f7c10a834500264f6e44083ce83ef0e2c1e681f7068a1264957533d8426084429c933c876314dc29e83b0a7b3150429d83b09627)))) (q (q (ReplayFast.packedGroup 6 0x3162779cfa71e8a35847d68ef30ae22f6c8e192c28fb309bc8b3823b1f4e35847d683df0fb1184630886132739459e8b3898927c6263a541d1f5279d299e5418a66a4cb3eb47d38d6107be519a56fc929013a236a4decadf137944e63c285a112b92afe2e790d0826304c455f50e796b62dcc38a8b6e9d2316ec4874df5810a4e7a38ec8e11182239438e88d4957f035489c427184e22afa6ebce911a5339c46948e7e864749ec191874e91d7375c6fa48e791ce1fc44754d6d9f7235b46b147bb8f7649926f8d0e713d1375e6828df1004651ac6eb408f811e06c2a35c57128d551be38e89ae86eb26241ba89c2a8db194445f82dca8d737d42078df0a2f343d43908bdf22f11f667d68fa70a961f62a32ca210fe227d28b3d46513ea0d8c4e15127940a236c5058929224e284261bd11f091a459a174c2e9186d51a63a98586a8cf3eb46b08fa71e8a008c65647d99f5a35843ec8f44a8cb0dc41b589b48bc70e9c2f1840ea8c709b49f44ed381de1d4c88f4cbb85163cac23c8e4486eb0dd448f426d84da3b4c65d54618346016aa2fc013098d517612f8cc4a8b74f9c50589e912520a4c72989d8a8b3146482c80e323ca03044d65457941627a44ab8928a34702cc05591a2a8ab282c4f489291412138c59052c5969a02da487c553258a076a331c66308cd2316462890ea8a7053460983d2a8a300341e949b793ce26dc18c8a0099db33b40eb544f9f4e43147794efb802a3beaa26c2a7057d0c7618e881103b1454629a91508b033d9c2c0544b82160a92113ce5b1b5e089c7464e9393863a4c4685449a6c207a44575447a2f209e2a22d36b28870724a20c3a30c0509f64c7898b131209f44c6543fa76a0a3aa1ec3df07f150ee633822b1fa150e61bb8992a6d707249b549498186252297ad2f503ed50de4a182788e7b26fc50b893113be286c705873c9937267c4c583151311238e64d88e2a86b15e49db54339a9608846335431841e09628dac6210612035c8da542f9e6206c2a16c6d30a85157e2af914e8b0333dc1e68ba90b020c325c6c1651c82096252cc54b17191f7e54e8a590fbd2e365c690ee908f188442353a1829a02ea423c0d704b1084e123884704de31a410993a10421325e64b82d8908f091c423542b851e2f7c3584efb802605846074ed3844a08ac7694b0581ee456a2e8c023005a346a223c5d10baa1212136c4471df509961328b0504da3beaa14c1a304b1509e08582a8a84b0cfc0b042ed84f20bb41375423891a447c27e42ed81da0962132cb0504ca0bb2a10c2631989507e8c58278a83b15849cb868ea837092c8195417871247561c7826ea1f3183487c517d8af216aa85dc78504f13ec67d88ef29f5f042c1534cc18c8e09e259dc48d21a12c166f78ef3045a3eba581ccc114192bde281917d030d2bb61a4834b041a42ea566d1d5073a2c1459d480390062c0a554caa906aa2b324bac34f06ce2bb2138c97515ee0dcc4b1426f84de05341384a5f98a2297a91bc2bb1ef93cee3528f3a9c5308a471451379eca3fe279dd113226d2c2691b8a1e92eb0d9c1b2897495cb505c1e9435b95ca0d6c584429b853605820adc15b1e753f4e23a8fd29e1f1fc45054aeb95fa2bac1aa8b34818f031c7874a7f8a9a15c453f54198aae411a1bbc89506ed50368a38bec928b18343058944a26f5034286450b8a162abc4a7836d1595056e00b815b03613a560859136857f3aac15f450b8a162c0c1b989648a170d942854e099cd23c1a6d8ce951c1205cc6d84e9582ea05bc74a541794c62f7aa0ac7270e424eb24b5c1a112d5504e2e5879aa823057426d5181859a207a074c75b01d1420e29b9180a0230a9c756895c8217042c8414fdd8c02180a5f6cfdd17da1204808540f8ebe1d4437345ff8ac22edc39085fea81b07a462b415b861e056c43a540b936a1fc44df4bcd957a1fc45564b3f979a150459f5409898a13f2798cf310219501e82986611b23043c0858d910545501656491f3136d0a1614289f69957173c20d4b638efa1b9a59bccab16c62cdaa01ccc709fd4f5e3c193d69edb3ab445f45cf8b9e3db2a00c5cf0ba6353a9ffc1c11e9d422e30f908b04ad4ff63b293a886d30dd41b48ab68daf17542e886d6a7771cb49dd4ca98a6e32a29c7c02f271d4fee2ea8ed8a6cf4e4c9b349f393e627c25b1ccab16c611fc82153f98efa3f7a9fbd39321ad4a06212928118554fd63be8732a75b0e349d65341a68201129f9c069227d4fc627b8186a55b0cfc95682a8a7df1ab48cb53eda13630fc41753938a7a14e42d54da38052368a9c7c027005636c2995c153201521ee43d92a4a5ff11242198fa9808a4d04952487ba68221ea6ddcdbb051d2e8629f8ba09f0306740bf4a25a5fe24ca4f0c933144a287438e89e096733ea47d683d91f4d27ce2c789f2966f406424090128c0315843938bb70c012bfe29b932a92fb2ce4580836d12f925ee4bd8b3706da2bfa0c7c541031d39a67c082cd056a39a27c0cf8105763a2a9abc2cf235525ae0cc817e8b431e142d0419f859a067a4a4c369271d1966093865883c7087c0f1493b929224ea3edc96b0fb525261b18948a69b1dd49ab4c978cc24e4a14dc6fd0535186630c8c968b8319842e040cb871e032a645c12719153d6e3c1934c8df719a47ad41598df605629f5c4c10a72) (ReplayFast.packedGroup 6 0x3bbc7738ba71a61259e4d9891f06a626d2492c0af0c8e1274541844b0b0202bc4e88647093a18443c29417177e4dac2568b1f0e4609f489e9161127626d41b78924893b12741348581015e12b46f891608e0b26cc4da89c3137e0d54894449d8c7602bc3238785093a112c2c089d1281e2efc256894311d5127632380af0f0a12742258581028e06fc25784a913a2250c45c9417117e2c7c34887051136459c29b8155276e3f42475d04d04fa26cc4da8e61137d12760578943095a279a225c647015e112c4758611093a3d52475c44b28ea02bc22584ad13f5073e0e791691d6a11dc74b444b8c8602bc323844b0c222a0c24ec6c908bd112e32380af0f0a250c25684af0b02051c4e8814d0896226c8b386151fa210b44f381bf0c9644ec24e91a68b0302bc323858104d212b496b947513cd1f666598dab200e0f7480c4581a6d6191c05791c90f0a2744a0b8fbf05c22c7c2c082d88d2b024476c45818baa0d045d78744891f503416e41478c86051a0d5d33109b5051e0a38647015e4dac0d5863b04361acc7798239095a12bc9e58cd7278e4e14247940b059a39c468d83df1cf5123e97682e105b2438c1a08b1e8357051c05784ad26d606aa0a3c647028e086c05786b304d23bcc25684af22824f1c9cf8231091e1844541911d163e49b484986f70e461fc44b38e30891f4c14871848d09fe399c7184147a74202bc32384ad095e05343c28cf3225e4dac22593cb0c2a51ec6b2849d0646469c89e40af828e51d405741ab84ca4fa20a3c0af037e482c0d58147231629842c041ab828e02bc89e81ab0e5a0b820d5c0af028e44f4897812909f212c40d5937f270a02640a6811d19161dfc21b92790b0213e426e918b05c2281c47192930e4606ec14785190d2a21b4437885b0c0e123c8f28457142516060578147227a44bc09484f909620f5c8c58580828f051c89e80ae89e333c450542099f7a4e6c1048e0e828f051c9c280ae828f4dac05781bf02f633cc9e3912f2416220409184f1028e2982278c0af225e048c9e381bf19e605ec440920b26d6191c31287d9028f1484324863b28da0b8416c82a913f21ac48d340af8c8e18940a384f1015e23ac13485f9136e2b4c10d870725de33442f4888d0fae25b24dbc0af07ae14846b688eb04d2148426e9319262125e624c849309fa1bdc95784da92db300466b48eb8c8623ac9b584f115a6191c278936b11d602bc1eb81470a4225b46338d091fa208bca39496d87ae05349258615282e1484a3b8753263502be278877f12f24dac057896d0bf209544db8cf7115e1ab445891d715ba14845f9496d8c8e051c9b580af029a25b45788a6925e62962095cf5d24062592057c64309e21dfc21b844126d625e40a38ad309fa29f437b812b14c245544578bf50eb608e484380af149a136a095c4f10efe051c4bc936b086e2b4c53e825f088213f42cc92790d0e4c641c688af0d5a04ac8a1823895a7475c98d4a7d8efe10dc22084fd0dee166453e8a6122aa22bc3548bf50d1e09bc29c8ad310ea004400a923528712b4e6308419015d29f621b8fbf210e4c64095c12b22822b4a500c03f0ae2300a4bcd36b0b0327a44fb87f1215113c6323858104d213c453e8a0108760f5c4f48a11125225e498c4a7d9ffe28062c089fb84d2279e4f48a0b1422468449444f18c8e160413489e71b4214847188a1109e224a24f3c58104d23684252844113f628045018927212e279a2c0c581132525e61b691b68b03053456f8647028e25e453e843b26d60f5c4758d090b024c6253ecdc526d629f26e2d36b11d64c649f39155052637124bcc9791fff11044fb4a7d94fa24fc53b91a114b925e67ff8992813b242c04e89789fff4dac97a8437029a449a45bc1bb116d2cd65968fff166923ae0a38647029a1894475495f95be264a475c99315be4bbc47541478c86257c9d0814724ca1dfc134814d0e6a475c4578a6105b24bdc8b952658c8e4e844af914104d21894118911d125649924afd47d274209a44af89a98396482c98c495f829a026432393a104d24504118825f28b626a431d8cf3182a257c2198fd121c6123496d495f92be33dc45786ad28a5516e9d0826928fa110498c945b22a951f6a3e8647274209a404c814d04be26a46b2947f094a072c21d8ba9028551fe9d082691b4130560a6844a9353279c8c28a0311b230544d4547da74209a42208da0a8f709bc31d8258a36f16047e84fbf84de18ec7df4147a28214840a680bb26d6137404c850304be08c488e8147244e14644378607236e24ac894547985c22982a3bc77f279e0a3c24c8bf2a36f269c8db88d695a71104253850309fa1dfc2cc86f7183e136a550cad315922ad418b8aa0a8eb4e7c9c254739ada1932208c41109f951c60e5920aa8d700b40118d1c95bb43743984ad395a60c4c18c8adca8cf415402d519fa6c222ba360c6750d8127b68cf89ec8703279c50089c914060e04493530593ce461482b9304a6b328ec53d88e914e64d6452e53e395e2241458b8b0f26b22ae28a1d1430ca221ea9cfc0b3015641548974be9811a2fa27dfccf304b137e651d8a7b0632297205ac011016935b667b84b094b337e46ec8dff14b2341a0b0c3d3276e004c0b04d659ada3efc6b2539d892a132a961cc671a9608844ce527b885206c27a2cbeb056a)) (q (ReplayFast.packedGroup 6 0x14d46d0844d01b6067c44b892b19dd067e1eb85af1fa234246a5899d1a3e01f40b7819f144a14ac2ac87b91f110c3e32d856106665054093830f049e09dc21e8eac820f03ec2b081070d1e197c5de8467043626e455d8f1088cf1cb49724107865603ec3178141128e0c84290852519a215845de8311094a4b9411b904b055619b4119821b0bb61c8433f915f11ea15a429a8da1089a041c12e8467030e424a4a3ccd109620cac190813f25ca158411b872d0cfe1c9c4a393f30892061c47a825d028e229e1e386aa8c5f12ac10444679e22444431792630d322732083c46708d6041c6d9462f9e2244440e9854d24c61f3c3cb85930ee21afc453888f0c5e183430589ac84130cac07d83110411251e119889b8e4219fc39388bd0ed714d447a4209846e4b94396818728ad04ce3cd927a81f7226c07d82090266096c12e8333075312b4229413387521484099472b8a061c962b582ee8267226c3b58133075208dc87982768267226c67180fb04120ea40a08233046e17cc0998ee70ed61cac3928ce309ba0c4419986d126062ddc957838b19de0bbc4548b2113d104ce1d4872b027e226c67180fb04120504119821b062204cc3b5c26708a504ce13b8bcd01b60afc45981330ed6318244dc0fb0412226c12d88a5895e0cca44dc4ab095e08dc0a080fb041200dc09c83330742099c1cf83a904660f9c2278af711364524177816d09ee0de40d183c10ec210ca44dc44f006e04e419981470782226c4dc46238ab645f207dc3a90a4203ec12e862308a504ce94b80c71c9e37c454840fb8c46338c10483a9028208cc11b83110a42114c13380fb02660ca4258413388b61484229838d02661abc4a3856b0be62ddc981882f11663b9c15f8bcc8c47188c12e825b028208cc11b813f027212ac01b83e7117a079c4b646238c460c9413b8cd10752082409f81390956129c4bc80db02820f5c10d8e4f039e4a5c45280c692f30e341198237116648fc187874b0eb61aa49dc88f5245a140a311c38d075208dc17e8521064a09dc87984390be61c943958b770a6a188a104c32b065e082245ecd3104ed08261d4823704121c4419081bf245a063c76342098412338c1d48141046e086c2fd85f30e563b8401b904b05be22f427c84f70962495c19081bf02720bbc53e9297018e393c0e7849f245a3b1c0b681a5007e37c42b883c915a608ec27a48bd84120ea43958ce3028208cc11b88bd1dce148422d84b1085610944bc4ee79a121f646a5899d1fa2347c29084530aae01f406d819e9dc30ea4395872503ba14d403788f525564f3412781f095271f9c87693ac84133b9c77083d70556050411982370436412c16f8321037e12ac17789b7245a3b1c3c781a50df64a5c1048ba115253b9e66883a90e561c9477083d70556050411b821b064206fc253817f20960b7c8a381a5252e2a4c1044ee187ae0ea445e87108f2b1e5472748bd85560ea40a08233046e086c2fd85f30e4a1cac7708277071e0c8482582df136e4a5c1048a930da622f2549c0c7039e37c454987950faa393c3d490a527513b86155821b01b6097403493ad027e412c16f8147136e4a5c727803f00c61e943e781d3018d3b66334911e95f72bf426f8afa9c6306c41a18fae9b631bdc8344cb39a1a32cc6d883df1d76383e0b78e229be30b9c2ab854d2031377e11b81869b8b0a845df82a3021610bc7564da1887a362e423827699ff05cc0ba8cfe996735ec7ea83df1fe5329e9118cb2875308cc1d48ca711662fb21d4c3a905be0afc6c584ab19c5362e59b84ad09565012659d00d08e6406223bd043202611dc81a4aefa5d6360c2398d8a955327ec13b44d7a122135a1b3c25904ed0d6e554835b06ce0d3c5774aa995522ad21d4c233046e061c5f68ca711660afc1d489ff958a13b44a743a984662fb465388b3057e08dc0c38cb3062227fc1d48da112a1329e1908ca705bd27fe4ff8e889b43368437193f509521d543ac86f70cc536866d089b71b570b7c1994da1864222cc15f89be9b234b4c6304d31908e113a659c32b196533c666281f127661d842c181a103463cc424f4cb38bb6099c12d8bf504660c9465948b39166495a66bd28d08a533461fe8ce299670afc653c9b717d922ce24688b298c307c49d986fb0a69300e246921097eb27044df88d113462f9e306921c975f495c5dc88b2974f2e9c1518ead177d2e9e1a68f3d03463ab4a254ad39d5a4f3214dc29b08dd2aee55d8ba715a52aee1668aba974f0aec8628f7c95a738dc8628e8095770ad48628e629507430415f4a7d8ea61d6c3af882a94b3172c7b44a139b220a924fdc8470fce0c224b6c38f089e25b418449b7994e4a224b6c5cb08523b8244dc389057e226c3998f5b0cd20a8a44dd0c109fa1c94246815d177e109c26d473d9e0a38dc0b88dc68c230a4c6fb875306911606093912e893b174c86d444b9e0a0b1c744414783e214d437c81dd00de07c40f793b30a6a004c00a8aba815f02bc3c28647093a18440a385f9254617d42f78c571fbe45e44a191d4828f02bc323849d150602bc4e885810896127433d82a30c8e12bc9b5814711361cf467789b9124b0ab41608be68e7b191c492814726d602bc4e88581093a1844225867b05461a0436484ad09521acc58f850d0dee15a4a3a814d0e7a377c4b382ad0582) (q (ReplayFast.packedGroup 6 0x2e9e7979043059e3fca4cac09128491bfe4ca8e2289a7490488d82170dfe134a4cacf2f20820284818447b8d8a265423d46c3943e27bc50e83970b1e1b0a5c6c9e50df62e9a3a0c741134119560a68aff0caa48ba584c7f1161123d61178dd086970afc1a588f4933f05342b18b8c8d8b267c3628990a03f158c8964a7183b24934a0c485194e629ec5348a7910a229c24f2c1b10216293a4f0c2bf280a26d223dd027203e11ec75149b59fce3fe478380a11bfd056e1c6815a89b7136ca30941086e326d48b289be86af0d5c1b889e492eb278448d4283850637ac237480392ea200a852c8ff1642242a7afc2211ebd425e398946915b942460dd9458a10b0b7c527823892ef2194853931e92970e244bb436986d2252a83bcaff0d621802819c38d05fa1802541ca8317d93b8633891449c273b847094fb1831e3ec419892e8a02728dc5908a40a00f0cac13c471d89ce1c727dfc08501b13ef64f08371126d3ed60c786029f63063ca0b864304e609e47d8896086df0dbc1ab892289db262448f89bf09da1c727d8c56107ce063c3018aff272e18049968309089e1284347831f0d6123e647c93bc88eb11d47da4fab8c2e4a6230fccc70d3e187a3b5c7270e4217cc2b093c9233e19843b54f7d895e1a327b0c1ed2471082e1058ab49e8b0a3c2c39330994f1cac0c348bd8d3e43c223bcca708ed063e0c7889b8c863f520c7c643031d1efe3df82e0831f12ac257818f0466258497291251135063e0c78561046612bc255868f0d1a17e4892872704ee0e3c45f824f1179063e32184af031d3cf697293450daa1b245db4b2f9666137c5974de59826379261bd087186d24964928f44949f024495648a787d64a02050c22d01410d8e1b18a4e84a70144129461d8c3a229a668c64719a138461c493d69bfb08dc0b540cf819e50c26f7c0b127fd0a460908290910f0e244434dcf816245326a8c32f27a932a63a593b498971a947084bf5989640ca5f3c08b270d2b9e3be8d508fcb1f944ab4aaf989a050a38ec71d1b9e37f252cc9b302ea05cc6d649ffa5a234d24f0c37306de26824c6c359131924e6521893909de29021b1c36306ae0dc457349b39cde3eac0b88dee92c325840c78603134b2f4c13c48f9825623e24bcc7990176476c1544977871e09d21aec91f13120d744d94961831e12ac25389b915fe4e5c30182bf0596113c09c82790f060c94358896092af28dc520895712711e560638795252d25861c48273073e188406b897892a70f9c184493b854a0a8c087911c91eb24ec5518f61146d0de63c084f326e5023e52c808f06f11c764a98dfc86ab01b40b642d195962abc1aa8aa685970b44162d007058a0b2c71b42c5858a0b0c72342d19f624dbc77e82d11c69063e7ea818f0bfb0ffca3a420b837623c20c7c9a5046623d4255871d0ac625840c785fd227e082c1d08f3d1f7a0afc2ed8bf484171c742b189610bfa17240c78ca9134a23d44dc904d04160fd4612496191ea3f54892471d93c2269411988f504b612ac2ed8a0b0e3a2fd4246850112ee258478249e181f6449447a49a59efa23d44d2874920ed26964ff88f5039243643a684ab046623d412d85db0e3a0d3424681a314b2218a38eca0b0e3a27845f389a493ff2f4c47ac4ab1f7e0b8447a89ff209a113c13b80d72026158c2818baf17d927fe2558fbf05c24f9ca0548f589563efc170827711ea41345d782e107e24f9c2f348f584ee12ac7df82e113fe17ec2f9940b137e26d4530916511ea4f2414e8966a06b2984a0548f58be617eca2488f4a03318842275013a27e4a1c4315007858e0b041648e8e95df2bbc883420b854a082c1514feb82160a827eacfd51fbf464c07d4fd589563efe7be84529e0b3a2478282d31fed3ef67de82a29e7b17241c590851e7a3ef61c682f9176d3df61f880fa9ed3013457c4f559eaa114a4b6c7e7061225b27aeca7d0865318647088df031a2352129c25303dd245648a8c609eab0f8486a4ef38a4a1e3a6f8c8c708652a462408a9085cf37c41738f170a923c4a773c497092a50ba770c38b054106ae0ae81aa9d8f013c1f58b789bcb4bdc9924c8f887a323a6abc3d91aad0ae66f28eeb05723cb26d0d2fb054534c6a338018967b1d0c59e4bf584b62fd265fc1c302d9318648c84e5122526964d28a0b28de247235fc7730d7d07f619b81fc979b008c0168d14979302ac059801896171c84393867f0ed52bde17a92cc95c33db43474aa5954a2ab41a9894c95a73fac7ea4abb981e0bec5854a9188fa3a02431c863089d29f60d1819b02fd27361c683cd2366225c5d483cf0a7e014c71849ad85ee0be44bcce31255e06c24b2c389071621fa4b0c92906e6284243fc96510fe25845e4496d998a07bc3b08051086525964b08cbf10fd25669168ec6928f03449c047b9976e4c0c147462f955e25941ac8ae08b6f0d3c4ac452b8e9a4d6a187c10b0e8908263a59354820f4dd419940fb81f61b74083419fa2ee16da083c0fb08ce15845de8141046e041c1eb85af033e1a3434785f304120c3c1c4825b21ea4c0c7e88d09133a061c68f82cd02de247a104c0fb0ac2067c347865f0cb61a342f9810707ae114c12e82670666505498191e2833f0cac07d8107041214942b08bbd028212949728467046e061c1eb85af04661c8433f915f11ea) (ReplayFast.packedGroup 6 0x4a41cd84d90a06123a26cc14d17a601a4176439b838e050c09491412416505c076814d0cba140c3aa826117da3f245af866709b21014541839a8eab180c1768a610eaa0d3447c465d838e050c0919141241603b449c826104b229843aa834d05420d2c7a6865c9273449413747879f923ab49dc42b381960b84159464f92860bb2159c0cb029a0acc9fb81c7241a050c0a685970c9e1e1c3be82ed23223132327c1c7241a47d42cb8143024a505c07693fd04b243b2159c1c7241a05344a18143024a048c8a0920b127247e41a6836905420acc1bb864e92731d548fa930d05d9107629b841c915b134465547e59ee2497c4568a888e3f1bdc6d94073838e01cc905914105ba048c88e82a88dc3447485b465da4160b2c3f24655a82648aa327c369148224e48b28a3689931a347b6868f0e4614dc8558d888197032c25684a5282e04e40e380ed0a4a041432780912836132419282610e1e08541a28dba8993505c07681050c9e024406585210a4a05342648b850c0644b41a285610e651326a0b80cb095612b40768521020a193c264814d19c6071c06d865505560c8419f82df267627dc14289b50dfe33fc4944655a82e032c25584ad01da1484082864f029a458c2648ce3038e0ccc779810723ae1a341b4814d01b62782327c0cb0a42149407684ad094a12ac21e9417038e0534327832b064a098486a865d0caa4e5c8c98fc917d9197625684a509561974893868c8cbb0ddc15f8a288c9f505c06585210a4a053425584ad094a071c32e93970c062bfc8c9864f064201a483b82ed06f21ccc0fa86f91df5193e30193970c9e44fa32ec0cb09561294256814d087a445a283c6c5166d0cfe048810b067e4cca065c0cb06560c44a2b44c9a23610fe0af804483cf042c19f874482b70ddc9f440cba82e04e40e3814d01960c94198826102b6079c9dd84c9087e0dda264d41701960e840a681e702b60cc434687231c7a071c1308325147a0c440768989020a141c21c933b096213f401b8131098a1324a0845078d1a1c8c8a18f6d0d1e42ac1478ca90932129c9ef86c5123629b47508a6a83cf056c0658261064a505c09c81c703ce10fe387870309f9079e076815b019610fc0f38501857e26e221fc261064a505c0e3837713120afc2808fea82b7032c1d082610662056c34686550e6a1be421f815b01960cc434683a104c2195439a865d064a24ec2834655829a5072283c68d22be053439a83770dee141c51d44ed857e0ddc4c4415b8196098419294170272071c0ad870f1eb60cc40a680ed020a2b2c15f891f138626244e089bf109a1c7a0adc0cb01da056c0f382bf09d9079e19281c7029a4e5c509415ba82e03b40828cd101960cc41928139029a0ddc0ad8439171a069e15f898882b70ddc39b86c513120afc5d38c031ccd032e09c826f019605340ad81a7065212bc68786dd282e0c446a786fb2299069e0ad826f0272032c0e380ed282e0ccc0f3868d0e521c8c35486550496024426d81a7117e12c434783f107ce14e401b80c915da085a354c24f274d19560e38c450216508c43a41e782b604e413780cb038e03b4a0b831103ce453426dc091067e400c7d741e7866603b413794170622079c22e824f05fa0afc4ab837716ee1c420f3c14d24de09644238c450f361d54689845b07e20f9c01b815d89b613f20adc13904de032c0e380ed029a195436e868d0666056c8b18ef3020e1aa432791d682b7195436e83330d1a19b413781390196071c0769417062205344cf83f107ce129c01b815b03ce0bf40ae860109ce0ddc370901282b70964064875b02b5267e32a86dd06661a34137813901963344188814d267600dc4cf845d03ce457c0ae8a5720660dda52bc6c512ae382452b9114933f211c2244655827209bc065941714ce1954125809127f6353a32aca67095e1b8c36884a9027209bc06581c701da505c32a8037133e093c7988bec933f429c06581c7019205745af8bec8cab299c2578329027209bc06580ed282e0c444cf824f0caa353c1bb86fb057e255a4cfc99f0e6e0ddc1b493bc94cf04e413780cb038e03b4188833314ce4534779c091132a344c2694a67829a0c44668813904de032c1998a6701da3bcc22e914d857e502a779cc451a262fb2533c26f07e212c48c9873706d23bcc53383770496458c0d34a678d8a299c4268ffa999f502c6679266a2871594346872915c144fe1bc873320d22fb2893c4a50fb61cd408286f50df2402c88bc37710a1435608590d4a20f0534137830908b543d64578b078e9643624b1d11712c52b2e19f8fea8fb71d448fe43698fb60da2562d2371dfd1b865398a770dc229ea51acacb160e2b121b4c369146943b60e3814d288209ba86ad44b1d5a384a85bca6111f30ec447c4fbd933a352c10f8d08996f39a465b8e088a0f141c53b4a499f7a0dd2283ca3114f224fc53d8a4914a629d430687770d320d642834501997a1c0c28050a983ce0322853c48b04b2211c85b5041a79649b43f889f2a063120c7fd502782163dbc43a4a3f8e2a319a51ec1f1028e420a519c1a50346042c2e04a29947228f451f8a3307f628a24cac38d19d2042c4ca4e239ee2497c1ee8a889ba32e3c0c181a5029e3ebc19082a88a9f152479a854f1e6d15262a685490a8e3ce25c6c1c7029a0c9413083a11719)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x108622e8119280902a6552896306ca16da039c0f70842176c03980a904ba099c255814d13d226ac5068a0b037a43e2210c0730152097421c8267095608e40fc89e9135628142108a0a8cbb24ac8b0464f93ca08e230fc6b1084517fe16c896689a30b944e243fb884e024a143c157047102a6039825d04ce02a40a684ad050d0f1e2198093812613449574287a2c2282c4948a0d135627a44f3892b244e0d9487c86f91372176c90340a98152071c07c920b050e10f403982672632515a143c14d00e6097422489f7094a06ae1fd89aa81971b8c36884331a9e024c45640a9829a02a42568449019601cc076810b01ee0974198832f0dba0ca437186d102720c440e3823903560a1c0d88763254e10ca143c239034a2b2c8a641ab829a11240e3842b02ae06c43ac873121e625944438a911949055e04892af0baa372a065c0ed01520cc419786dd065212b418881c7075614ec509914c815303dc0a680a9267616bc09c81c702ae032c14280ed0a4206c4675800b08fe2f3a065c0a900e60974133814d267603ec11c81c70962055c2d78139062203b467481b106661d8c1c592f9254e002c15592ff0196124c820828682af01cc133825d029a02a499d80fb0cda16bc0a08311038e036c0d181a502ae129421e85250a42306411c9087050a44441e382ab0dfe06ac8c2897b12fa33fc4a28ef883571cd42ea81aa878f06943468ae10e6a14e40d5c6f92015055e0a0807304ce09740a680a9267603ec18881c70962112401b82390122141c155832105ae3ea44b680cb035604c400c815720dd06ae7d482ab029a112425881a3267616bc06d923100d24bfc24c8493078e0f2421181ab09ce0a1437f4507847202440d18333083a141c6208fa9198a07cc219882f002a432432f8a468a0f06948134419961227ca065c14d0b5e036c06589b4815301cc08580730152050410d80ed020a01bc0a685af01b610640a6828488bb2894493441996da33d49a98c04815301cc08580a881974f2c06589f325721b0a085c14d1fbd02a6039825d0346071c0d28419021601cc0548321149e4dda054c507087a141c20c807304ce11740d181c7034a042c0a084b1026202a47b782a70a82155680582388a0f106403981a3038e06940858667034a053407b85251ede404220cc073029a3f7c2838419029a0504039825d04ce10f425882df0b5e0c441998c41198a20bc2aa9409166d15562d794051d56333a283c41900e60eb41d5825d04ce10f40068537096207cc6208daa883305342248521083216bc1428b36883305340d181c708921294290852500e6099c12e81a5075a0eac635800d002214dc3c381f305be16bc083914b08320a1459344198b5e50142df903c85cf0b9c20c80c680e703e403944d987e246b225ec41d03e5119e4268a85148501ce07b8072868f2dec1a3854114250d161a292ae88471ca439192ae88332c6c94b4345868a0c8a1b7c55521ed0d7623f8fd2841b0d741b7898d123504a619987e709b1032e50e89f122d624ca062c94d14722ab48b68abc80e7053406283fd00e612b42d74073818a0ff403980ed0196071c0a6814322824f1c9068129286a4a3c2248037259e02544a18de30865031606280cb03a208321fdca0513960fec503420d8196071c0a18123278e482c03980c50a42149425684ab094a0534137824b277204ac99d828526323ee47e18e7a82570b8416589b8818b0314065814d2886032c0e38073241603140a685cd218e03b4137912d272e00dc2b082e1259e284c10688ea818b505c06284a901da071c0958c19095e01cc0659141267600dc967809526d2139c27e89f7196624a2095c0c50196250c8fa82e1059647e41b48a3506e104767db8fc31cf1031603980cb018a09840e3920d07e200dc4c992cf041a04ac8b040c580e64e2c20c941701da032c0e3920b02864504906811d025210e460c93691416281449489cb1356108c50480c5070a228220cd41700e603b4065846704c2071c905920d07e200dc967820d05c23fac20c447b85b641344dc4467819624e428182e11815106616d904d20690e8e16c884e812f08bc69a4073829a01cc25584ad0b5e01cc04b84ab267612b421e84a5029a0e8c32e44138126106204bc0730a4212b4255843d094a03b40a6809723260e8e57f8c8f13ee3ef44284097a82e12b4255843d019612940e3814d01b6050c5d483a3012e141a1d1c1c702862ea40a683ab0a763f2423d8e2313ed025e71188f880e70534039809707fa067e36c85ae812f01cca0b80ed0196053404b83a3029a472c23381c7241a10e42538c19272e067c4c943a38ac2505c36a86c90bfe4f045db89430c3e09ba04bc09707e20f5c06d899319921d5213ecb2d14ed025e0a680730196071c9058143241a03b4a0b933b0c9e1acc094904b199200dc3f292cf012e199c2138413163e12f434186f9074609f2327c1290fce2ea4215864e897b26844cd891b132e12f44cc427da416501c13e419f833e1c7c38e48f985ce1d5692f8cc300f51346268841a8dc3250c1374667829a112232ec9f7091f264c92f807b07be3dc21cdccf7056727442584073a82e032c0e3920b02864504091812905660fc421c84af073631349d9853f04c211ac039850317d901ce0e3853f029a2bfc039914124161b821cdc1c70286) (ReplayFast.packedGroup 6 0x475c32388590fb607b431282830f861ef444585e90cda129421e91b32756292c63393e2850722fc14147c38f02149c1e5814d087611041a289331d5e09a427c913b0fb6475c0c181a30e6a061c059864702c64cec8ef885903da19b4252843d275646cc52593e31a3e26749ef802b0f8510f698c81ab087907b645f8faf061e1a1c16b90dd03da0c32141cee705051f0e08d810102063e1c23f8f96868b0f2c12f83cb0c2e11040a6843b0f860e3c31289330a4e1e0427c89570cda4cec4a2894d055607140c3913b0306475c34e8b4d1fc2068c1a2909d003609643238f67093e44bc188843d18ce352c4ce94331d2125662a98cec929b0f2c0a68441129a2cc44ab933b0cda185c21d87c31266149c3c084f90c8e060c8eb81a3068a09647b393e7094a10f49619358929b13e40c34945802200543cc938c90b324cc3c084f923990f2e27c83cb030d115e1d583ad0a6e514221ecaf1120a2c3c8a28b16886b429c18443cb928a10d449985270f0213e44a6895712b210f48698eaf016644ec0c1873523ae2f9c45f81a302a6053c8ef86f508660f2c1e480591846331c86e90690d0e157432c81431ba2115c1428cb688af2b2455c8ac3154e2b1c54f8ac108ae163c42c900d08fe3ad24acc93309f21f6a21ec4f9126648544a281c50f022f9c2938183034610cc8eb8345086a10f425290a6887b251421e827292af24cc27c8736929b10d48d6494589562514226494b98ba09ca4a2c4f901ee061a49cc03101e61ff208ac663022924ce32184f9030e03dc8ee84f9030e08dc29384f90306068c21a8187087a10ec4998aff0a564d7421984a507a524ce29384f90b96413c0c14601815a06c2295c75b0ec614ac30092149237009c5a8867c91f31b745de48eb80d24ba2463c06904e522b63a887590e652286181830e8ccf068c0a98666913726b450948878a7614dc5ba43a980d20ea2428c1c926bd213631e90d688933054224482780d209e23f2c1c90f1622d23c3c5cb1f891d563aa877714451d5650e8771143d1b3e367925a87d30fa42d7471fa51a47e238ec5bb04051c260148ad5237d1bfe6d48dbd0442369237ed38f1b451b8e51089df12621b164138bd881c3416407046ab8af20fa45a342f9851e0be45df467d804e075a32ac021253d187e38b85ea8c3b085c10a9171171d116e2908c1508b5155632384588a0f2fc44db45018c86252a03ac011002a01d2276c5f901f5132602480d8896b124c35544a18c86226c80344978c3a4cc223bc2fd03e1110e68189ff04523b7221ccaef200211da20cc64301f50f563f3896d273a127a1a3c9ed138d0bde607929c85cf2c0c4c942b99b5e380c6e341658ac60592143cfeb1426054c37e8347069909861e884a107a9056e17b84db036104c65408a64825314845f640ad892e3f22053ce9d212d01ce29084b480d71b64094406980d206941c7838900e60bbc058826e80d301a4039815b014e02b403592ce80d301a4098814d19c5056e07c815a838f16bc9c9855b1b864d9c34f8b7682b7053403481310b5e01cc372938482630ff40344129974247aa034c0f901ee01a2085c32503e103268268ab880d301a40648073029a042c9c2818705de250c137815302aa054437186d1065212b4653845b1956378c4fd8d4f0dea4f12085c07300d20bbc9c280c902161b7437186d104ba12b46538e9d050d01a60648073038e01a48a0920d0a424ec2034c0c904c201cc645815b05de05440c3852114fa0cac0e38f4f029a329c03482b902622e14094865482b701cc0e3833926761062098c07304c20cac15c80c9029a061c22d852109620c440e3815b006e084c098816c857301cc53e82ef030e0984064825d02160b9c15c44198a762562173c52100e6329c03484b1029a0b5c211823909324bfa15cc0730192042c12e81c7245a0bbc1308c8b2109099e20c93ca84c3032403981870a4212c40e3814d08b60ae4192826704c20e84678813102da10e422182e68873464c01b42e780e60bbc0a881530422071c0a68dc509d90ae603981870a42329c064814d08b612c4177815314fa0c440e380db06661abc17384c91bc610e4883842316ee124c0e7833918d614ec7f6902b20763ca470e8faf05720282264c33300e6061c2908ca7029a116c25882ef038e0974085850700e60bbc0c3852109620b9c357814d08b6054c0e3922d14fa3a742198cc50926196429d83ab029a0a140e74443a67600da21cc6c508321c22173c155029e413c6a685411dbd032625780c883d729cc5298a7b14ea063453b40c9819201cc0e3937b028503b612e8554819303dc1f884c90656110c03984a70a0209bc64582ab006e03b421c81c7029a036c1f38139020a055487291df16be00e40649163049e07ac0c38ca70cfa48c486e82e70bb23192280c073038e3d3c645814d01f609740c3922d04724dec1778dcf149e402c46382df231e14f430f44c9806e03b403984a70872071c0a686ff0e3a0c945b8826107423fac0c384c90a011c760768073038e09bc199812719d205440a7801907ce42a237fc03701da01cc2218311038e05346f7826701f60974199812719d20f9c11c816d2016032429c854105ea1a3c8a6467da72e2bfc98440cf98ae033c33e46c3860e4fbc8ce4667a78a0962319c5530c6630022dbcbdf07a5)) (q (ReplayFast.packedGroup 6 0x9747d183fd1f1600147a181a71eb23bc412e8fa30a1e357c01f81e30476087c09787d50a5e3e447c186430af24b542ad8ef1043e00bc3d98c710dbe1b349398b910f72058c7d090dd0e2114be77883db2189143e321812f0f9a41740028f43080203e40a092250c463e441dc823b10a209da12ec643025e1f543d480051e863bc411a8d5f01f20ffc12e811e846b0f7c5e341a7825e1f5441c82351f46069c7bd814110ba357a0d3c2331de20c440d38f8305b608a44c4425d88fe39b211ac5cd046621320d3c311209904be778812f1bda009c0d382bf03a5069e778812f12f637b2097c12f1f463bc48318f8b040246ea097c12f034e37b4100cf8301ee3bc4115821d1f4a3d64321810a834f2634097416584363bc40d38ded043e08b47ac8fa50c8605920d3c21b1de203dc8ad8f59044247ec7d2412f9de215346708e6c823f4adc7d0410b846a317c05d921f0c05019602083db00c903266f68ef1023e3e5204fc04d1775001609780051f46032412f809f19c611ea04fc50f019200147d1857b025e097c12e810b1f4a069c6af809f1bda3bc42a983d721de0802287c0c9000a3e8c2bd812f04be09740858fa5034e357c77880210aa6086c41d87d7057e076a0d3c12f000a3e8c064825f211e10048b785ae8217063c80440c9825e091c7ac8ef118e2093c0028fa30af603240858fa504420b7c0d34201a0c63e2a085c63f0ab61b3c287409f800a042c7d14005813e0014064c12f048e3d647788f8305b6413410e8988813f001477887c91abe04bc1238f590476086c12e8bdb0f9a41cc4338f95135a027c7d2818f05b6032204fc7c91abe04bc1238f590476086c7788bdb0f9a41cc4338f95135a15342ca40059de21f246af854d025e091c7ac823b013e086c12f825d17b63f543e68fa520e616ec43382011f2a00144d68654813f04bc1238f591de21f9477887c91abe027c2af8f90813f3bc43e48d5f025e091c7ac823b17b61f3483988671f2a26b404f8ded0a9a14bc7d285958b76080400286548a5f022c717409f9de21f246af80210a9a04bc1238f59049e08ec638899f043e19f43e687d50f9e41cc3d9879712fa219c1008fa51f2a14bc4d689910b2a164c35986250abe180c7c887e705fa2ddc7c18fa102ea027c06d8960935b0f7c1ee8f8b10463e423f2c21d1f051f260a0847a847b15345ed83dd176504be6628f91025e3e8c778823d0436157c6af91970a6e494429e8141279116ae1fa8af88abf15341ee82818082195211ec26f047a357c8cb92510a6e14f419293c8847b04bc7d18ef1198a3e4411e8bdb19f61f3c06d8280847b08f44c68dec85031e5c0978fa31de215346628f9104e60f748ae423d825e3e8c0348e6d057e05ac0b1823d1abe494413787e504e508f6778802b0a9a380490287d5000e1ea403383d707be46b47c5412f9de2042c6f6812f1f4a15ec0f8916f0c8e157c2d782811f160f5c5ea8f59044246ac8268069064a09da097c57b03e208dc31f850f0f9204bc137410b8af616ac0f891950216015411e85548b573bc42d58fa512fa41cc3e68c00821701a4835857b021525f611d824712f9267e03f807d1f2a309c7ac45ab8af618fc2ad85ab131a0f5c77890c507e63e2a4c6c97b1de125f65e88f5892f708a47c147b180fa416c3d8888b14aa028c1b08b4092cb157436c87c3266d258e6558017171525361478b1f23de0622431c86308a5251637a91a490b3468c828830c8e3f27543f889de8de302bc13b45a98b521b1e22391928b530f2c2d2c56506710fa688990c88797136453e87370472215c2988e9d03da01a41778f550efe097c0ab40ed837e2d7a058c0ed046e191c07680b107d24b840f683cb0d8e1df4229844f251a4c7414743cb8c8e03b405880b307d24b842ae80ab050216bc73585a9229e1f0c89d84010796060c0cd81c306cf08c41b345318e96486a1f4c0ed0e6e191c05880b302f605f4055905508b247e438f87590ffa1b940a140ed80d203b42ad86470aba3a742d283e90a621bc21aac1bf00e20d522d2c0ed0b4a191c0f687bd80d2114a378d0cf047201148c582770612167e0f6844e8a63191c9708239050207b43de90cf008a113c21983090d2632f413b444780d2063a105c1ed08a5070655a8aa304162acc3788ab081db191c0f681871266251407680f910b208e44a686db0b3d03b649981870c8e03b41fe81c681db4a4401b89450efa24cc4b58a7d0472258c0e08c331bde452491680ed0a62111c56e4963928a191c4b18239128a24cc2cf496383da1b6c4a6ccd723f1167e32381ed231609dc103824b21f6167c2294945830e24cc4b58a7d27e24a4432381ed0b52453c73585770af22ddc11c9225008a00dc219805b23be30cc2274933834a3e0242cc18f038d1f6e39487230d061b4c2d447c38e521c8c45f942c8f7b061c39487231c7913e601f86548797068c0a78530868b2aec9d9428387fe1ff20f6c4ad126613e439b828309f2149c0f68933030e44ec3ed8b4d213a44ba141c1ed068a09bc27c83cb029a07b4220933b068a10ec3c083890c76061c9ae8b310f7a10741e884a5064a0a0a3dec78122650a0e9ed8283087b4f7c4fb428393622ae20f6c70709f21e0429389330796053421d8441068a4cec10d90d31d5e09a40c181a3030e02cc8ef87352276) (q (ReplayFast.packedGroup 6 0x7fe0ff93951d890f2e157821f225a397a0ffc1ff1b7e3b0c723822d0a8e00745ed87cd0faa1f4441e87b311160f2c4508ea68797151c1ee864e83ff3b0c723854d079608dc76281ff075e0f5c1f0864f1d4d07fe1e582371d8a391c10d8bdb0f9a41cc1188e5f0b763a3c1b180350a6e04ac1fa92ab05be07c4522823b03fd0fd629d83f5110e4b8c00292c9057e1faa1fac077002e1c7419a8337054e00121e5ce47006a0abc07b8f9d22b64e547588e5f1d8a08845ed87cd20e64ca2157ce470c863b141e58e5f0b760abc696862504424b1a1e5c6431d8a0abc69686250c8e3b0c7238363265e3a9c426823c855f21ec0278ea7116218ac1578e4705ba3b0c43d804d1cae013c753856f007215343128ec5079636fc013875d045a13d42dd85b9047625021e5c2af10f605349ae42af87ea21ec0278ea7116218240a68e4705ba3b0c43d804f1d4e22c402580491d8a050473f826907960abc6df43cb98260f2c1708b8f1d1e0b2c16843f590f6013c75383f5116121ee43d8ea711620fd443d8ea70b5622c24a0ce5f27163ac247fc031250521ee1f5814d10f62be474d487b829a21ec6df803111fe0f5c8c448ff9c8e00bc16e8ec30c4a103c62485691cae0ffc9a5919690f7189443d8e470eba16ec2dc8e5f0fef1fdc75848c980624622458ce471d3600bc16e8ec30c4a0f642b7840e9137022c0188de520aa47c243dc6431d891f7e07b8dbe8c9f213414045ab806642622c8c34f04dd0f96165828a85bb100432383a924490abe116802717021f3483980f906220ffc09e81370b2216ac753918907ca3a6c1fc82af1c324c3c123823b17a2397a157c22d004e2e043e988130f9a41cc18887e71cae193c16e8005055e47cc175464f8132176c5ee864f04ee08ec5e88e5f049208141708fea8c9f096c706864e8b5704dc09e83ff045a009c5c087cd20ba02642ed85ab1d360f641fc45ab81f22f747b485ab1cae01241dc81e504760b8c172864f0009164607c83ff045a009c5c087cf0f2e1f4444587cd20ba154c188862504d21f7c753856f226a164474d86b31ed2395c0f282e328f11f7e12f8625026e04f407c83ff00ea2f748c4930f1c1a06c4850909f1d62397c2128a4f10f50d8e72b87df06c6226c6df8853034e3a6a44dc7df06c600845c087d111161f543d987cd107a153444d8ec5114250f474d48a187c2208c25c8eb09137395c3ef8853272a3a6a429c54d07be13e23efce570436214c6df822d043e3b1472f86430b9a431c74d83df0fbe42b444f48538436158c428cec5109b08ac74745638c86158a407c2291d1d158e30180f71bfa07b42298fb1283d0fde2b183f6892f125c415405583ba01bc609805100aa47c23f2d09b24b233da3eec65f01591f260d4830b1a151ee60e884528c37186c4a246ef87fa113236fc74b0ea61d6c4a646cf99f21c5467a46cd80d209da363d2bb19e91aae144870d269e1d344a54289a8f609e20a5c6ef0512052a31ac7630e9a1d6c31a93c28d4301a4226462f8e9e4f140bf43638abe3a9a1afc36306be2adc521835115550d7e383894106be0dac551462382a60e2c3fe80311e9d1726118824904dd034625684af02a60e2c034845308920344066810481a30e2c0a984af095a1124311904901a2172484e82ee8c47054c25784ad00d2114c31180af235a0bba311d12f024a12b4257844900d2114c30a81bf241607d43c286a1234e482230fd0f104f11816427917a8b9306fc0a9817f071612bc0349149016641543fe912e8b2b194444d457b8af608b41158dd88af73d241148dda8a5f06c41a688a1051d143e43a82ca88ef22c49b044178ea61d2c29a8476881b23444df89c11002268a1a7d36b04e509760b98b2084031b1c07d412f80d2232208fc62f023e256c1a7894e823f0d4c1b28aa682171bd48e840c980d223fa051d0a30faa1ecc3e6883d004e16e403f840d231a028c2598852816f1cb48988605101e171c05b92de817b091c118938a816f158458f85c9017901960039204800b042c7c58ef1000a3e942a9812f0faa1ecc3d480b701b603e407b8d5f1bda01941168f910192339c3fb8f58816f3bc40858f8b000a3e9405b8ded07f20f5c08f8f9107b23e8c0f1c647075216ba08fc12f0f9a20f405b8ded1de2042c7c5802f0faa1ecc3e8888b000a3e94116855307f20f5c25c8f950fee10947ac844d0c4a427a05bc0b7001a00c46af81e31f2a080408f41e39de2042c7c5802f000a3e942a9812f0faa20e41d383df07b63e8c3558f90823f04bc3ea883902163e2c77880051f4a154c05b8e6d0062357c3e8888b21424afc23f862507ae047a05bc10b1f163bc40028fa50aa604bc3e8888b0faa20e43e6883d24423d6411080b71f2a42845cb80830c4a0f5c0b2c41f089902de0028fa524423d642dd8ef10442042c7c58553025e1f444458c71011602dc7c1861f1f4205f43ee84c1082e2da2085c10b1bda05947c881a787c246b20b2c10b1bda418c7d181651de248a42af8d5e8217042c9148d5e82173bc40b2812f0f9a20f408580270faa1ecc3e8888b000a3e942a984b91f2a208c0d38f90800b00143158d5f0216464a0d3cef10abe4a447d1410b82ca3bc41f083f31f22157c7d140058c8600140d38ded01ee08dc6fe86030216255c229844f1f62211c9bc41a79f16) (ReplayFast.packedGroup 6 0x87401781d70f9a1fe400189e7191a002a001c2c1189e0c440378c6d00060b9419b853305190206188845502fe036c319808106220e341c4850102ce0b64530416786220e341c48a61031e0e2c1c6887f05c102060bf831101b618cc4f384550bb6002c1c5838d281e12bc040802902ce21fc359831105b20bac49289b889a3190c95b417f89a2279c04080990622002c0ce81a5071a0e24034817f11c64a2c1c5838d0712503c93b8683118a2ec423c8c9489a311542ed808102ce002c014809906220e341c484d105b223b435984ad0bfe0baa319c06f03ba0e3c1c486f08bff24941c5819d034a0e2416c817f115223bc4788e5311850bae0378bef18b62e0440882ea89a303e42684167813227940b34455a82e279c22a800b19ea15443638c9f04360e2c1c78081180a026411c8633254a1c5c66a8ceb123614841b980a288ab115410d800b07160e3c040809904724a942a585ff07be2174862883b17de2e7c5fd87b500fe1e422ffcb4f16b62d2c4298b6489a32d545ad8b57066e01bc1c5838d09a111560a0821b01020e3c1c5809904724a9422a8ca318ea2fbc6488bb109d20b1c367445588aa02041c5838d0bfe0aac93b89248bff0e2c1ff80f9071a17fc43fc66100ea0aa2429c16f123517fe0ce81a501320e2c0bf83890bfd1b3e64c852101451156040821b13ce002c1c5838f17324a9443f845519ea302467e8b6f19460f7c9ab4455801600a422a86cf10a633bc862485380de0b3c67c885316e51b3e005881f23561f44677888b0d9e33541ef8b648d9f01bc5fe86cf10a6439a22acc0517f62fbc6068b4f07be16e422a487f8016277c0a089e7059621fc95d8c0519f2327c4f6c715231921fe16589e7281e02643a887590e620b8443f8ac918ea1ae4652487f871606740d2838902fe0b8443f49e7871e0e24034906a93cb08a461e8ca2915b0e2c1c488ad10fe32624f0c06925c1277e67e848317ad2756290934707ce116c215842d13be2fcc258848b13aa1b5436e83a9015e469c8248389010202648b08389126624aa4efc5210796124c1f3845b085612644ea9245085a4d1c88482ef013202024eac4230ad5271639187290a69270e2b09157163d27062498c1e8447088c0f748cf919e3f624dac783073e091c0a349b39d0224be74484711d0d0636491892f125a063449849b1a682446a4d6c22f0b7201fc87f91d30f21267e1ef8cac931b26340b981711bfd26367078ff292fb4f4c7ed497b838605fa4b1c17302de389a260c4c111f6258a4adc0691f61229e07c9095114d255e0a08d1c929f04d484e494b8bb6089e1138225045e36a24a2c22b1c85250617d93b2919f233c1158f5e919f41c476b40979a02025c6a042458c1a0912458c53f052e07d2450c54321ba2edc39a43b3a7d60ecc0078011167d221e0fa885181ee0152426c63b08a5203e07b92208e8f1d6c3a344e98aa613a21d4c4af075110d606b84348ebf0f8c24842f78ebe0bda334c7590cd11bbe3c086ee8ab70fac2ad40e782463082028c05101cd1bf61d286fc9007065c51942f383ba01bc3bf8fc685230a4417947f7871e3a5214dc1110535178e2a385e28fd7432c56647df871a3cea3b4c565277d1d1e3af8ca88cd319a4718472f80d2233a168c80305a11bbe37b872e870b0e143b486990e8d08565f4821484eb074413a447388e634920fbcfd103ed0c9e52c89b31be605bc73c4223864e09ba0e6c1cd04dd059e1bb8c3d02ce088c5f246098a7e2ffa2b1c23122fd139627287730eea2bca272cb1d0ef62bd2071d25d01c51026134931887cb01a495b43cb87ce0d8e212845a83ff07fc72342af807e15441ef8c3083ff0f9469681ff1d360f2c7628551055e0f5c1f38ea7008230c2157c2af0fbe0abc06d83e51a5a07fc74d83cb1d8a15441fc8ce707b6397c75385630fed0abe1e58ec5055e07fc74d884d21890abe1b18eb103fe3a6c1f28d2d00460f2c76282af07be0f6c7618ea70af24adc75f840907962142204c5b90aa2075c3e687d1107a222c5fe8bed09ca124c204841f0799158e1e58ec50b7207fc74d8551045a01fc274867d0c66246c75f87cd0e0e058c290883d09fe12cc990436387ca34b40ff8e9b055e0d8c76189f707b63a9c21286ee86c70f2c76281ff1d360d8c1ef83f9218a36fc11080bd1cbd0f961ff85631b7e03cc0188e4705ba3b0c0ff8e9b0282462475383d907c9158e72381ff1d360f2c76285510ac63afc2748eb10ac60f2c7628e47045a0b7476183ff03fe3a6c86283d917da3a9c24984250b69158e1ff82af1729156e2128c2a879701a41e58dbf0a2308dc2b143cb8fd634b472381ff1d36156401782af101e156c89683cb1cbe075c3e68793107a0ff40ff8e9b055e1134288841f0c12395c75383db0775203e72387eb1a5a203c0ff8e9b1d8621ee1ef90c48fd70abc3f583ff041636fc43d8ea708a607fc74d82af15fe14841f68ebf08e23ae2105cdfd0416180a43dc1ff1d360b7476183d91c8e203c3f583ff13211fae16e8ec303fe3a6c72385590436063c11b82331b7e397c33e87cd107a1fac753884387b243123f5c2af0c12193e93585b48c13107c21280831d610fce254848a83ff07fc1f9928f03fd13d607c818e83ff07fc9148d2c89d301fc60088430b7208b448d84e90c650fd642587d71701)))) (q (q (ReplayFast.packedGroup 6 0x20c1568e8c85d738dc0408d1d004201dc740806901063a341758daf006a488472d8221170205fc8d642eb85d6189471b80831d1a30041f2817f8faa1ea471b80811a3a008403b8e8107c205fa175ce3701063a3413f8e850b720bac3ae8dae85d701dc26c8e80855b086c110915b1cb509fe0408d1d1c6e01dc740806901063a344118e83047a086c1168daf006a3e72040c07724523a0203bc2ad1a3a01dc02680831d1a38dc040822d044236bc02f8e5a8103020471b4121809a12bc5dd408181023a2c09088431d0508562a887e310cd04861568d1d00ee01a40418e8d0b0a33141f5855b25063d9c997823b1d0a00c420f8e5b129631e2040c2ad042a347203bce4d01063a3471b807705d63a0c1c48e8b008f15cc023802f0aa22e5c6248081218a0a2c41985df04421e4c82e879d107e0ef41dc81e50f3e0c5413f812110160bc21c4ce4d05d63a0c03b8e37055a34741c488330f260eec20f80690802191c9198b5c871300bc0418e8d069715441d342eb855a34741f580771c6e020c7468069231200c41fc8dae80ef0ab468e80771d1608561d281410aaa12b436c8d5112860b2c10a837080ef0f5c71b8e4d055a34740418e8d0aa215c41ec81411d0601dc72d85bb044246ec3e687d10f3a222c98085eb0c4a1c1c33783e503fe24bc1f68507074501de1568d1d07b23a0c1eb802f00d20bac31283e51d12193c001804f00d2020c746841f084a10b4742807709d20d2a175c00307b23a0c1568d1d009e16241eb802f00d2020c74682eb083e10942168e850b7201dc3ae834b87ea36bc10d803101120d2a03bc00301063a342dc8069150e102c6d78077006208c41a5ce0720910bae1568d1d1d8e01a40418e8d185616d425a82eb1d0a16e43ae88c91b5d0bae1e5892e855b0ab471b42af8046267a156c2ad1d16217441a879707be0a2c15580831d1a0bac1108e5b04360fe46d7802300d20abc726824717aa09cc31285e30a521c1c35986730d1607fa175c2ad10f63a2a161c00327b50ab60418e8d0aa20e9432383fd07ca3a2410a855d0db21ffc2d38e4d0af200fc74183db18610a365c987cc846b148432383fd08a5085654881fe8107020c68e8511046a061c6d7821501f2257a11ac2351cde020c4ab42358106347411a80f909a108d60418d1d07ae08d43158e80846b38dc2888daf042a4314145821f058a396c2e6913083fb000c4a74083810614446d7417fa57a3a0a041ce37003a07f474580830c86407c72d823502fd020e0fe8e8b1d020f7c02e82150c864314041821f113e396c726806920f508560fe8e8b043638dc10a8d1d17b61f5441c828d10ba3a02146c1fd1d1638dc10d82151a3a08dc6d7802717b608d63ea87a9257a3a0c1f09192842b18ac07c818f00ea38dc10d81fd1d16063c74084d11d1211f486289b303fe0f6432f846b09263a0a0fec3f70c7e000c74083fd08b21b640e381ff08fa3a220e6c1cd04e5020e71b808303fa3932041ce370436036c0418daf043e396c321907a8107347471b8b9710761f5c700821b01b620d43cb8833107a1564a358a9b046a103c95a85691d06000c54d8e5b0556086c05d8799051a107c0418e850b96306c10a8431091a19044ae82bf265a44c49a1428d80b20f442539174846b396c06d8625042a3a14041841f0c06167c05d421585563e7460d8011272e1e1c246944c83fb347442e883b0f5608d2052c0a503fa3c2c1168ffc83fb08a41178f38814b37540528e2c834b000c10a419d85820ab41618e3282cf2dfc2cb4103967608e2037c617203100ce03484af08a5002e001872d1e79000e146800b02ce0eb4001400b93c20674005819d13c2000c0198035003618944f3800300de190c5cd8cf516de2f5c67e8549007e189c3e687cf0f2e183c1ee8ccb1046336403f851d0202040c637928b19c906764f08625000600cc01a801b033a10ec0fe85530696075c3e8888b05d64c040d242eb801e059c001838b071e30bc10c41fd8bb6279c0b3800300de0e2c1c78b7d169e2e7c2a791c5007e07f442287af11120bac5f292a5267a2fec10d84b885d701f438d41fd93ce301403780030f2e183c1ee875f17ed06764f38003006600d400d816700de0e2c1c78449083e06745be8b4f173e30148e2803f03fa2fec952882317ca2fdc03e87fa833b27843128003006600d400d800f033a0d2c17587071266140a0d2c55303ae1f4444587d50f661f3441e89e702ce000c5c18c4f16aa12e40d2434b800600d4007838b071e086c116822104222e0a175c5530bb6279c001838b071e075c3e8888b0bca16cc36385b90b7608645aa81a5988e08f44118c42833b176c00181670022003c1c5838d071e0eac29c853b04320aa416f838d0ec61d440088e13000600d43ac819d034a0e240c0823906ee0d2c456893f171205c45d8428d82ce4cec00141fd80fe1d5a0bfc54d043e19f20b3c3f1000503ee34c86be8103152c900400b8c863022001c00300ba002c03486328017115432180fb282d000e22a927f13ce002c0019417083208dc10d927f17d632145ac8c3b18ea2e1c0178b810f9a41cc3c987f90c8603e40c780812516320423884d11905020603e8beb00de3164492833703fa17141018c7f0a660a3422681df083e109463d83d9107d000e4f38acf0016020464f8c4f180a) (ReplayFast.packedGroup 6 0x42744fb8993140e28141db8a888e2714040938b8f037e33a403484ab089a15c412f81c5094a149423484ad03da4f1429c927d075604a22b8c5210ae2061a2ffc68d025115c625591ad0ae201a42ff844d04d2054c04c81ed13d2236c4d589d916ce2842319c63b0e2517fe25591ad0ae2054429081c5037e01a4252852508d207b484e913d04de48f409445718a0206fc03484ab089a15e40828ce90ae202ba280c521035d11a62808633085e113430b91ff1bd611a222cc521095612940df8459034610b400f4459837e060c29284ab094a07b40a981550bfe0f3453184588bff12ac29284a503da054c0aa85ff085612b43dc859f094a06fc28084ab001a0eb45f647b9885606fc2558525094a07b40a981550bfe013c00683ad0a0212b429d88770bd6322c3468bec8f5f3674799855f20451e7e0dc920e8f231e348994787861205b23b7c03102f611521b5cb0d15e22c644828a6901861dbc1b591988ed310b402780f4803f007c1e74767861e0b7a308c1ed0d190a5e14b861126fa37da3b2c55b0ae51d8e2bd8dc08e27141c16c4587a3ae161c389475fa17e29c23acceb507ba3a7a239d10503fe11cc6934169964e05a42af8b488eaf380401092a88e8b190c22682330e8a362a3a8c08721391d1613487b8810f021404385788e3700c40bd817e8d631ac414744c18cda1cda001c003098104d600181348e2f000c4a0471380062282387c00313851c2e00190668de3000ca13452f800614ba370c0030fb91b7e00186de892f000c24b46d78006226a369c00317d1045600181148d9f000c4a640ed800603b2363c0030f851afe0018938868b000c1a240b7800602da354c00312c91a4600187da85f3000c17c45b7800616da0adc00302b51656001859487ab000c1ea428780060a1a065c0030195071e00181c68d17000ca1f41e78006079a19fc003067d136e00184da815b000c056466f80061aa2332c0031fd5198e0018f3c8ca3000c7a2408f8006023a327c0031dcd190600192c4861f000c1874133800604ca31ac003227118ce00186628c53000c55f416180060582313c00323e1187e0018fe08c1f000c3b44601800645422ffc00315c917ae001942a8bcb000c9dc45e380063eba2efc0031df5173e0018caa8b97000ca0045c780061b5a2e2c0031f9116f600185ce8b67000c9fe45a780063f72086c00302191686001882a8b3f000c6dc459780064f322bfc003276d15e600190488ae7000c9d4457180064eca2adc003181d03ae00180ea803f000c00f454980062f2a299c003163d14b60018bbe8997000c265452980062e2a082c00302091436001870e8a0f000c3a2450180062d7a270c00312b912d60018b4c890b000c45f44598006225a22ac0030ff9112e00188808863000c332441980063062207c0030ca10fde001862887a3000c2de43bf80061432096c00302590eee0018484851f000c14741b1800606c21dcc24f077d0ebe00193988747000c702438f91fa2a4a1c6c0030c010d06001877f0dee1b4a156c04f177509f697e9336842f08c403480bb042e1a3445c80d10e9d085e04480690176085c06886d50d921a145fa8322842f022413e927d042d09f60348089017200c401a935d017606fc90589f903ea02bc90492b7000601a404480bb037e02e40188cf3228222040348799183e022405c803500e202ec13e855d0f7d09f603483d7042609f40578fb484fb33240b182ab042602bc1738cbb1d323c54802900e831709ec33682de82cf06a4822410f80062fa410c40c59276457a05ac0b506521a940b38b630d0245bc33084af13a212a424587df0dc102d61c7916f04fa19849c8800304fa45bc062838f10ea00440878015002e19844a1835f095209ec09389d1065201a4257848b109e1c2c45c9339042e014482480f503163f4405a889514a224fc52d86c514dd0a764a1882684fb250c1c6416792860ab2062c0c512860ca435280690c3e27444a186a500d240e41d140c5a2de0a741c786910a6e0ebc0628943071e049c4e8916f00d209e48cb8785049a1d9409e8668818b0ebc2ae85650a7214dc0b3838f128603441b484ad13a245bc19486a500d21acc13c8785095e1d9486184a90682500c245827d1fa209b406284e108950ebe4a189d1049e09ba0b3d16f053a274419483af0afe059c2e385610a850ebe194838f22de0a741d783b9128601a485d876487731c2c8fa43af92861a9403486350747168413c438f928627441c781e904dd0e3e00184a90d4a209c25789d109164aac36c8785052e1a148ab84ad1896173c0288433089109f613e8766871b1a94194806904f2191c878438b930a4c621c4c7d9147e3f421bdc5831ec10bae001813522b10ab60348cc0850706cc0da80c884ff19fc343854281eb000c0df80f48407072c3f0417f800601a409e828282db4a946f84165895a1a22041c1bf02d9000619b82b50aa61c5c2dd837b103a208483987d3040600040ed4081859a00ac296407780ee3a0404092911d15020671b80771d0201a40418e8d010234741758e89055a36bc60084e90f9a05fc7428793104609fc741862502ca2a32156c2eb1d1238dc0408d1d0042020c746855300ee3a041568b810f9a1f440bf879311160ebc923853903fe1c4c8448e851046436c5a18e82855b38dc03b8e8100d2)) (q (ReplayFast.packedGroup 6 0x191c32486e7064618ec147801f235a02bc4578031177605fc02486fb05b222e41e3844881c71dd43cf40578ee6038a029c50705bd007e0a681a700a6004400b80150f324bdc8ef83eb07ce51740578769003d014e0d380570c861e1402983e716f21fec077856307aa1b7414783f300e6116c0bd817d085a1ac424d81b087e7014c1f38b790f0a069c1ea86dd095215d21eac3e70ff6069c1f980ae81df1e142b1859b22461b9431a9255195e02bc84d83d480af191c1f387fb0f0a014c2b18b79034e0cbc05791af0dce122c2c2942128ba1a1425180ef05d24582029c14d0f0a015c029804f1826189c256912f09b20f9c36e84a9109a15d62f28bec8ac71d4c35185b68a933444680822b1a0d14be54a87bb120d144e14793310b9d14160109252899f02cc01b4167893e10b40b344458892186427e442b9782100c0a0814d0db2157442492fd00ea09f43098577083a16b422f82a905b108fe36c8575047e2dac35444078112485a1f4c6f90692092c14743c9a36a09ca0adc2d702b6501a185c4cf08890bb66c290eb1b05094624c85ea842314d40f940ab8492084200cc66100321a1c05582a3054e053c00a80170a6e02c40df82ef19d2060c02887290e461e6445a81ed04a251d467b840684a30be412882770c2a0362107c35d00ed02ae0a991db00321a1c29c81bf05de158c6749406803302ac53e896b171e02c433082ed0efe02ac0c391570e460a3c5de81ed06060c2c15493ad003251d41ff839a8033462c53e81ed04de096410783c920c20064057806d07350f264b5912f00e20e6a185c011002a020a181c3010b0607d400a850681570c2c33082ed22ae1dfc058872302fa460c5de868f051e02ac18182950602189c25a80af009200c400c40ab82fa05ec3bf8765015e00c43b7922112f214bc12f80ab086e1322176c0b10cc20f24394872305da2ef4a3a918b25e206fc8a48a7d1e9e08e437883e904ee081c9d643c9830e0c2e058866106161a3a1e2c8f30f762a2a185c66105ae1412176c0b1177a507a0e6c42b07990486390872701a60a3c2a481210ac23902090c72101a615240f68069031e114a087c3c9078a1122069c72d01a6377c32180691349034e32d85610d1e02c634080b10e42034c2f7869f0a91034e3be868301621c8406986810d9d034e058872d0cf61a0488980691bbe09ca058c0d10efa19ec340868301a6462c058818712d61c8c53e8069037e0bbc9c285e302a21b24367830b07d2144c11c8288816302c409080d3231651d407b861c8163043c069918b0cf61a0405894750c3a05340e6911305d9187636c832304f102c608780d303da18740588323006518760788031213a1e6404286aa821f19ec34086830efa08c4934874f22261bd436740d38db61b2c3be90d300d220d408780b301560c8c11890550b9e4cd430d9313198e1c8c069861c821f20d40df80690d9625ac41f933507a2043c11c483f8d961df433d8681222620fa41ac6cb0cf61a043be8835053a455c41fc28f0e46061a41ac6db06460a72282c1bf23ae44ec0d79209227a12d437880312472013418643858a0a0e122d8c5050b6120ae2829078870714141c141958a0a065240ec50510f11f1628287c4902319fc343883690171a640dc930a8fc301343f081f08c3b06bc07a43139bf2262405a898f0626262a12bc2570c0116ce8fa85b286471b7434086430f0a053433d91571016460c19182690e461be434184ad095e1874057945d03ee44f405493df12cd18760189283177601342c3432390161c8c37c86f5029a1a0486e87530f0a19ec8ab8323102200c40439217035e02d42bc814f0d561874928481190161c8c89e93a084db09b49ee480b8d0219ec8ab85328e1f1c84387461d895e00c45dd909500ea012c069861d1081007e0df84a9003d1ffe2ca82be8ffb0f8c8d84769885a04121f5c0f307d600c482a9159038a1da422447fb81e623fa3fcc075183d1f8e01081d68fbf1b642aa47dd8456460205bc18f016d1f6e034884c8f87125414747b98c920a3a3c8c4ad0d191e1e383868c8e27190c33146d7846205aa363c0f31bca1b5c0e2842908911ac629084b1020a47d2284c22d17b50e36262838c876f190c1db45058a12141450384a5141517fe014834a8ae34c5c97e93370aba47ac6f086c68a0315749b644698c96178a22ccc7d1e2d0ede07b820b846e082a187c0cd19e5071629087130a0207b403481bf094a12ac29281c508d20c3c21d83b70f7211640e89471016614840bf8bbb0346013442c875b06cd116625683210bfd0ede29081870a0215c4187843b00d206fc2528525038a148422c84ad016602ac1db9055030606bc0a98787155115c618781c50a4a148422c84a5095a061c0e880b3076e25b489d81af0282016c07a450180d206fc25284ab0a4a071423484ad03da14043c885fe876f434429e83b68a034e0c18743b7a1a2363c314430f80d206fc25284ab0a4a07142348521095a07b422685010ae2098c30b825f076e1c4c3dc8b3126ba1f0c09c8333171e0c3c2cb82df0d1227e443b86b08f8702bc0fa89f902511ee62908186876f14841db871389b2061a1dbc0690a02049c2b884ab089a185c3898259037e33a40a88b8f0c86097c0e284a50a4a11a422c84ad03da0edc14788770b3e04a21dbc2fd28e2) (q (ReplayFast.packedGroup 6 0x3b0213ec6d9109209f466983410b5d0b2616486b91b250f1e39085628697061c68689288433096c10c8054864f3f5413c42cf80d24462165c06912c10a9e913890112d1047608e8fc308e90a960178bcc851b00b40158c86844f089c37f8e45043e397211fc02b2566019a088c1111c7508d61508ed90549040615587ff059502061d0878e801b0f8c8d6929107c608d40409347047e0eb4914800d0022006c1d58c6b0922464c29b85450a76387c81f8f2b1d6e40ec6cb83d305a64c9c24c87cd20ba14841468615104640b47f7807f045205bc0328c2d0c9204048d38f9b054e141c17192ab13c63d4a146c3e30f790a064118fe884eb0b3416781fe847f0f8c8c98235010208fc13a8e1f1d6e05c4289427587c631aa11fc23501020f8c6359036846b0f8c249845681030f8c8fb83e3075614dc1d6800d07a6124c248841f252231ac8d6934704ea020481e8e211b32142441187cd172640ba040d34707c646b463583ab0a6e0eb400683d3092609d4248841f046a02046fd882321460a347f24081a68e0f8c8d68c6b075614dc1d6800d07a6124c13a8491083e15141158715010236dc3f488231d5102069a383e3235a31ac1d58537075a00341e9849304ea412c85987d111161f543d987cd107a08ac008853b0a8a208c04085b9097208fc98f8e1b0c4a0f92040c7150456385c0b78081066a2a3c0808f93054e0aa419082e084eb37347968e3f1e06208c4d68f22847f00ac11582cd174508d616982cf1d0d08be1108e90840f177c0fa41c784f2081c13b40f7895211aa079c553045a246a023c0471ce203cc9ca8e7c81e738d407980471ce20f1c73d8547064e011c7389229004e08b468d8bdb05021f343ea87d1107a1ecc44584b91cea0ecc6358e7681e7011c9488e70808f0c9c0238e7d01e618f41fe81c681e739ec71a80471cfa09d468d80f31b5a217441d87d707c22f6a079c0470a2239f2023c0471a3617440798e7b07be0d2c41d87d71c6a0f545c040f3864e08bc6d680f70469011e193822f1b5a03cc01880471cf61004363809f0c8e48845ae844d128627445544047845e36b42c480f30bb60ffc023422f864e39bc11f8d1b045e100407c8647244a4e4c4a1827707de318c09b813d02660c221f7c7ad07de39d42ae85b9093508be11f8d1b1c6a39bc1178029064e39ec26583d707b239cc4538e7500fe16e41fa840b083e03e43ae862518c5132e71a8e6f045e431211fce351cde08bc11f887b1cf508fe193823f1cea132c1ed83cb1ce5132e71a805d099508fe71a86471cde08bc2a8807f0b72126c11f91ab0e120dcc9b8423f864e0f5c11f449b9c6a07fc16589ec87c338d4116849b1cf90a061eb83e105010c9e26b83270a27061c49444d789ae0ffc26c8e7109ae0f5c2898e7d099638d2289c2370c86180c26c8dfd0242375a26bc3b709ae144c73d8e3501ee13647388e7d008e346c1ef83d52189011e73d80312506027c73983d9008d144e36c8b5c89af136469444cb8aa2346c877883b0fae39bc11587e284eb132c26b80cd07fe03e43218453089a211c13a44d78996135c72c8e350a26087c4c945638e4e0a3a289c5111b59135e03482470b21132e27a80690c8608dc2298e6f1b5a071472a8928894713446eb449b843e033472c40479cfa392c73d80471c690fce2a987e287d7070c90443d5845639ba140c2811ce50f1e26c8dac86f70fc4635432d864e24a20d3c32d16c6069c298432d8c7e4052104c0b10e6d034e8eb80d304110c8e3918729051d0c3e2458d6484471d8c768822f1d95069e95185ef0bea14fc38793f88337081413c40ef8eea030c3cf40cd819a01a411980e1a24a4ba2066c2330ef1029e034912504f101560c7823880a32714427404b884e1122024c0e118a5007e257801f095a112200fc4af235a0124368863b003e1e14025862900a1012e321804b014e191c2b3801f0c7601243688141095e08c412f821b00aa1e14861865115ee189415f8ab918ce1f6468f8fd1133a352c2dd897680a30334219404b8dba012626c80a70c76007c3c2814d033610dc21d8df500a202bc5dd807522b2012402584a901de179431386c917d9066e053814d0336069a067c1c50175029e0a680bb038a12bc32180cf029a007c26c8c770da21b9436e80bb26ba1e14224884d061e0c242198223035e194405384fa861f1b443c285cb012607de2148104819f13640a6875126ba02bc7d5864703ee0c8c02a884f029a1d44057935d016a07d202ac647029a015405d81c5095e053402a832f239213640fb86c9003e02ec196826f019e084c34287850f3211246fa83090a26173c0f48c96819f472405780cf213907de0a6935d0f0a16cc3a880ae80ab13641978055034f02bc257805080ab01540a6819b87fe040e2249095038a456202ac2310c76191c197801f0c861e140a684371bea46b40288cdf015e315c8ac80751da6274431940518c8e192412f80510dce47d435291b880a346b4256814d0c76192400f864704be0c8c224805102061a9402a41038462192432181f103de25b429e8015020618ca02ac647029a18ec324801f04be0c8c22480510d0a37d4134935100aa10cc0d1819b0d7e0c3a02ac51306f600c405990e303ed014630288b900a207c40f984330d4a3a9400a80551826434426584d681df) (ReplayFast.packedGroup 6 0x3dc0288ecf16a608ec1a740f78cc2086c8df8dcd01ee08c476d40f78062128c795871d066a0aa41ff85910a42027c41782b280a30ee407b905310ea01448cb80b50602091c3468423223903de2518f2b04263c0c76d8225237e24fc38d8dcc80c30184251819f178a40ea030c81f0456067c5e28fec809f00b43e0811b01fa001c004848308fe1f5c3da83a508b2128c0278061018e207c1158fda80c3120c251804f0a960184851821f01ed03e6261843081ef120c251804f0442086c92b866b005a03e407b84c50222389c2038f7481ef451c24984a3009e05fc01881e30779018692b84b3228e124c33584830946013c1d2836f274a3c8461f8f25264220f44198cb107b23cdc07b80608a97495c241881f237e4e946ea84c5006205fa22cc02d08f2120c3d583a50a96350c796914709263c8422c90b08a971f5c5e143bda28e12242a88e151c560f642b78b61077914fe69d83df1e51133e01680671a7e34ec2a58c1f138212242678d388a0314046ab8d5c8a030f6c1ef8f8e899f15bc25fc3bd0f2620cc6584401873e16521bac375149225d21f6c64306ed0b7616e852c832313bc0c842e5a2ca1b8a148c393103e492474b406b8aba01ac348829085bb0a84200866480af030402b41e58baa1a52027cf3907fe013c2d583ff06de406c0a0813d03fe3f3c25f84790faa40fc41c81e505ba411c1ec902907da124c29f85b5085a17120f2d01b005e0dbc1d3404f809a3d5c0279029028248a47e781ff06de406c25f84790f9a40fc82e81e505c60b9400282e121810f362a992a084d709ac3e142918db227e42804227879a0f3c29f9322843f129c8a3410983f632e40848290831f063c139407b843e089c23f807a81b310dc06c4183838605540c1444f87a21be422f861315cd10be0608263130d0d46513892106da271a178c72309fd064e0e28afc82b3211c463411586560c440e293e9065601a40ac88d702b206fc08a8f4f0132054c190832f06560c440e28a0f13de1dcc6298057009221b405f885b1146112c4e38c5507ba0d1a0acc1bf022a482426e8321065e0c440e280691642238450781bf241213745908f4f013207144e781b9260e20a445188090eea4d3433682df04f60bc40c9879e822b0c440e2806902b204543f888e0822b056408a832106560c440dc9307104a205c41488a30fe207142178699269a19b438f8351127a28849bf82df1fe2286a217c7f1139d10363cc82a882b30cac4f44115865e0cac0e28b0106221fc4599405b8bc60cac13481c500d2045402d81af14fa113c26e809901ae103202dc5e30282176c1f884cf07ce04e4192832b037e452413481c500d2192c0d880f5029e055402d8159089e096c4b685b321a1056603480550432091c2d941158bc605042ed83f1099e0f9c09c8325065606fc08a85eb01ea0afc02d825b0c1207c208ac26900d2071422785e30282176c1f884cf0272129c192832b0b96068c0d78a7d128e10a421781151efa13ec15f81591b4104563c185b70462476c08a45eb8c9619922f1c5fd0bb5177e33086f08bb709a42ce45d18b361a322e5c26900d23f5403485c3831e0f822dbc78321a516ce29e81f1064a2c1c2e145af80d2113a10fc96f043e08841168de6869f0d3c13744b78d1a119c25b8ff68b5b1ebc82145a39fa226741608d648b3b07143de457d8c2e3172284c77b0ed90bde17b850887a70f4c7b24297852e37da1f4c78307d10c0e3a5830285d717e47ea40f181e20baa201c1a10e2d079e0d181e6812716f40494089801e02220cfc403033d07362be81cc81570234055459b82420062282c02f0a09164607c928289b717cc30d433f83460cfa0d4c1a309b502b60d480ac880305342004589a452160e1ae8ad28aef189c6e84575807e2eaa1b3c36704f1158e11287b08197068c065454987221faa284d08b0c010fee2de83fa89eb049c36141e7832e079a1d7c64f075d13b60d486e0867f065c19f44db832e136a056c1990159128e32180e1894603849b144a382825114070c141027a038486c878d09ea09a43de40e180d2050427a80e1094612b422985f10bee1422251c14109da18ac03484f501c2128a276c4ed27cd142632388bc89db03840a082e081c3190c27680e10cc513b602685610282152424c84ed0d920f1c38944ed809a158427685088a9314fc2a481f488e3158c75d8e9708e23ad22b1cda708fe3fd2276c721009a1c9c2b9862b0ac613b43b5456381f2013439087270ae614d42b08141224a511c2a4c5410cc24f22070c0f9028203841ff80f902821d12284c68d11621a22232c6f105bd11562528069238e307c23284c50b8a004467984ab08a9064645b92130322437c43542978d5a0a5a26bc89920c9132e3c18cbd23da1cc224dd21f029a00649ec438b87164f9a114c3f104511266889929884534cec09540978a92025c11682291afd022600b808918b911d618882c1056111ae5648af506ca25ca10fce25043e3dca22bc59d0b4510ae1f08276804b412c37e9229271e37240128e38883f486410294288803185c30a8dea87eb1b6499b417582ea24a21f7c7c510d10d3e034834e87cb421c2eb8132833f10ac0cf43e38daa1ca494d42b180ee240c16382b11dc90f8603481d126d6114a1ead13707a638a479a43d3845623d21a0c077128a))))) (q (q (q (ReplayFast.packedGroup 6 0x4c6413784c909ea15e47b7892b071b162403b43758882053403a40ff829a375c3fc811c807b00f407f851c86df263c40c899a82af100c0ab81b086d30cc40e8435f93ae280c3628926856f366c83a83df20f90ac62a68ebc833b0ac40ce8047059a0adc77140cd81b603321a7c55707990cf60348a8708a24282051c22d01450cde034862701750c9e4be807685e71d2c24a85e481f31794294849501f10bae84991e123090b0e59e8718857b0fec20942b386d2054c1af42af8bf648c2146c9e91416398438f4287871a11b213ec58f141d09ce2a3908112b1095e17a839f0742364211ec3971052228c9a642279f9a35c477e823d1f810886495807684130f743ab41db8a0a076a100c5d724dd06d601a80b88367346468b833700ed069e01090b5178d06960dd8a5f14c9047608e8046833f06e40da88cc83370a3471c4189a3ae0f420bfc60d0ee218c2021c0431ad10486313873680a7014c199411f863e119208dc33d0775044639d87430c6104360c483c681fb180c09080ba81ef124c11340e1966e1f6468f8483090241f43ec8fbb1a3d036e070806905d6190ca1b806901c2036c17584a10c8650744ad844d2326072c3c0827306f2188406b810d025103863bc86430401036e321806912b6114a067c8c111c213bc47240cb823e0dc2052c0a5016a032c8c5827901c251d2065c0b5014a3ecc19340b5814a446410440a58162190c39b81ed09ba029418880b504d24c42001c003086502d60df80b48007000c24f40b58c8e02c43be8643145a07b422480a5016a18ec00f80cf0b0a032c17740cf8a7a315c2168fb30c5e0a2205ac0b51f6609ba05ac77d0c8607b406780b1145a0f440df84490c76036c05a896d0bda04ca06dc0d7236a199c65781b0819f02c429840a58162069a035c19b108d00260d191c0800f003c003800904c609a41958331039204e403591ef034901ae1348643039201a430f8376801f09a44c94007865609a4131878b064a0cc40e4800f00d602944c482bf05ba001c06780db0bea1be42f786370b41033e15f82dd1e9e24fc38180cf08ce12dc4b181fe800f0294134806b03920cac3c583250662003c4c482bf05ba3d3c49f826302720c4400380fd01b603da07ec2bf0c6e103c49d80f7941e1d044cd40a5827201ac007832b064a0cc40e4831101ee190c05280db0b7d03de1318269039201a456483ed034a1b4c2e684cb1d2501ae1348009039201a409c861e801f09a403481c50176003c0e2832b04c60c94034806b0c860ddc21d81f911a2268c48f91a9137501ae13481c9038a01ac1ba864301b501ae0e2806915be0ae2007c1c5065609a4131878b064a0724188893f13120afc13d82dd0e061cbc4c5842f133206cc0a4880d094a265a004c14100120cc4192832b0f160044035803704d2003c31d8e130c1e0afa007c03704c6003c321898927a20dda035c51100d6129401a826904c60c9400880090f160cac198806916ba18ec70980f7057e48f48f78b7b01fa275421e40fda7c21bdc4c98a091416137c39c40f78132018e0318ac881b71e2c15f8cbd05b9033e34684ff057e1c0c16e406b84d201a40678009066212c2031c9bf11a2015c4d1400987ae098c134878b06560c941988069028200247d8935d0f32129c0f784d900c618e41618e130bca0dbc15f879480c701a4198832b04d205040048fb10176129c131832526ba07bc26c878b0392189421b8fbf050e04e400389931372233c18589bd055e32da004c95b04c609a43c583250662072425381392872001e28682bd0349001600387c1090600b43298009000a046c07e847908fe1f5c0cf806b00c6067c2518c1f138212240168bc3074a33247778ec91dd20f645b090bc80d7067c07e806b0cbe307c66980ad092a036c7768bc51f3d036e26184c5027a05042bc82570f9214dc1f1406b833e018e7cc8bc51dd5001e3e08483005a194c0048005023603f4003847908fe1f5c3d5806300d635645888f990db20ff42b8406b8f561f5c01687c10ca611fc23c811b000e03f40048483000a018c32f8c1f1382125406d806b07ea09f41e8845680c7356c7cb865f183e334c4e084951f1a0f6c7768e01178e3e7c7a083f50aba1b648a786f705e5013e16b88aa801300b43e0811b01fa013c3eb84790012018c07b89c1000e1eac06d821f04f903de5e1912a80c7013c330802d0f82046c07e8063183e334c24a84c301ee044403583f50aba0bca088c7ab0fae1f0423c802d0236001c07e804f0012018c4e080da81ef1eac3eb87c108f200b408d800701fa013c004806313820e9408880db874a2f0c4ce84ce80c70024027802d0f82046c07e800708f21f5c3d588150f4203dc2e0817f17861f9c330802d1a763bdc78c83db180e018c79480db00d60fd436c91210b36098c49a417f874a04445e1853f099d03de1d282e301ee04445e18d3b1d9e278c794411180d6157447c80ae81ef0b8c17a8bc31a763bdc033831b07ae0f7c35985711e5100263eb8bc3009e067c1d284a3199200b43e0811b01fa00244e08c1f0912001c23f80f71e363cbc2b783d9097d03de3e0802d023603f40278009183e125466984c3043e04f40a0845500c301a4028c453109a1ee2004c04f005a1f0408d80fd000e002423c847f0fae1ed43d087ed00c23c9c0a0819f1e52) (ReplayFast.packedGroup 6 0x190c90a87370c8e02e421d8441016e1a1c0a680ad0176097c609877f090a07bc25283cf0b0d02e6321814d015a4f8437b80bb04d20c44a2a40b78c86485439b814d015a02ec12f8c1325ee007c9f086f90efe12148eb80ab097a1962056c643242a1cdc00f831127c21bdc0c490d123ae02640a681ed0b3606bc056825f04d202dc083945d08664c4457d8b2f0fe21dd44858a990f3d02de0a086430e6e0aac3239215015a16a4664821b035e05340f68163003e0c44336877f0e0e18940df8321075e3c440ed87d30fa2208444585e924860df43f88ad71216202c59940ad800e190c9f086f903da0c4414693e88157001c19940a98a023e247c283dd1aa9028603488d9124e27f40c88990811f001c9b540878c86113c054407f962e12b44fe4075824e006489740738c8647bc9e74071862244f202fc06900be190c13b80db0b8501b632180db0855017e1198069049a093c02f8069088e42ba02fc4470c86036c02f830908a601b49438b0b05c101b606d85370ac20b6c03682ff0bd901b62928527011e06c424683030125017e22380db0b0a1f9c245805f0ac20b8202fc0db0c861f9429284528093036c034803d088e1d1201ec06901b6190ca218278805b00b426c8dc6805b0264006806907e24cec9ca802d0a42116c229884d18d61924781807307663d72016c099030e1cf4494400380da35f4016809900063eb406d8ff907a63c1c0248ff3007a3f5c1f9805f0fae3f4429083cb00963f9a036c00300e9012626e806c807b00b49148d7d003a02640018fad01b63fe464e807700923f9c03f85b91e0e0f4c2d28ffb05a62194050890f231a1f343ea80df01ba20f401e87b32642102c60881490c16065426b4049809201b603b802d013202aa024c3b306f63fb2016cdff005a13647eb402d805a000c7d68077090601247fd402d80063eb406d8ff91e0e34bc03b806d00ee120c7fd802d1ec611e47f689d500e20aac4598e6880e30e940018fad01b63fe411791ab0c4a4bc47e8404b8aa220ec425888d0bfe0f5c19e400381a63f5c038855100ee00b40348f07058e021c6ff80b907a6428c8d584830f9a1f543e883d708f23fec41e87b311163fb44ea84b90cbe148422d8fe725b202b40258453085212543248002810f02dc7f980771e0e0b1c0698fd7062201a4043848305163fec4ea8fd0810f4bc4043801922b102de03b80d308fe3f5a038cff901a63f5c03b806901d601c405b903080e301a43218fb5088e01c405c40eb8c8601a42298521041602e2069c311045102e603b80ab931a144a042c3d7176a3f42041c11900ed01d60a08fac80bf3c1c862805f051501c632180db00d202ec07e80d316c6258202fcd2f05560f4c783821b00ee32dc16382d303523eb47fd866100be30d4075405f84360b1c7d682d31ff60aac8ad8fd700be056c0cc833700db11fc7f9405f8cc245fc29c85c70d1d01762ad805e809301a4118915b1fae1e6405d847f08f23fcc7f68cd302fa1b7432f828709ee130c93e8891015500661ff81bf0032053403a805d0c460a84093837f029a01d402e806d00920064270878b27cd01b60df80190f0a034416e84e1024e0dfa02ec0b5004a012400c805d04d2298412f84f480bb006464d831304c613d2024c05d06aa053403a804900ba06fc7a78269003201ec0c384dd082a143c0ce405d809209a411481bf003201ec0a6864307fe02d4224876f055a1afc30a815300124f2c98b818905a22ce2024c14d009200c49ae80b9010a0172024c9930092190c01283b100da01c4124805da3be15e2024c64304ca01ec0a6805d146229dc47480c1029a23a4380936b14b90066041807900924d3c1ff80f50c9a01e403d80191ad903d603d80790092020c9a7836f0261020e1ff802480f30ffc05a4019809a4d3c024826f049a04dc07a803100f6061c321814d05b20b8400c872a8093012403c81bf0c86053412f809f0c46465c11c82ef0a7a402a03cc049009a097c8cb92510a6e14f49e4829500e22f24041404987fe05340df862300f60b8416c839b029a21fa012c07900f60e6c32380250092190c1bb936b043609bc1248129030215e2024c04900f201ec1cd4049843605340249095242d012610d936b0426053404c812900f601740968167033a007c55088ed00922b220b3c14d0f3208d2096c2130436053416c82e10cc204b43a9911f081904b600f82e105b2084c03d814d0c8600640df803113f226dc09b8087096233340b3812c85630d0469784792075084e10d8031029a30e20c0ca61067e0b6203cc04d1776086c0a683ed009a091c84a80788253086c639864304c9040e8f18463096102d63238025a45201ec0a68785109a009405a84fd0a061bdc29986430a620a3a05ac02500f6007c0a68643016a1c92012c4a900f61e1400f814d109a112432186b30c4a01d42f280ff08e22fb43648533020633240128f110252068c2198de918461bec2b48475056104a6505813d00ba15e40c084d501ae374c46d8a07141626ac5048831063a0b1c759410388520fec2bc40ff9bae307c08e407b894a1e249148441029a01ec094863b00ea179203dc43b088214842939229094a03fc09b84ad038a0744321814d06ea307c081825f18e6264c84a93e7263201ec109830709a609244ca4103983e190c0a68103212a)) (q (ReplayFast.packedGroup 6 0xacc0d641f38282061c00181ad02a601dc0038311001627dc1ef84d90c9218ec5268ac52815031688680c48093190c024882683af03d491381d703e5063e0c780a6846708cc42342778c861a843218447053a09dc32182ca84ef158422386430dbe169a0c7c0db03a1017e0f486cc8093017c02440a78c861ef4321818f088e190c06d80a6814302845014273805a3bfa11ec3170479098e88986cc84c30c8403a425397b6470c139421989f6434403484fc8107473c0f689291572020c4948ab906b22ba2109c24f0d9906ce11b8bd30036209c11886cd04321a1c33f801b046e2f4c366911302720934082815b0366189c35341b38d0e19fc00d8683041608dc5e986cd2226093425881410fbe0c840ad813f08320414413821b04620b5c10983d7252a06cc0aa865c83af06e403641b38fce066c06d8cc90622434429e81f500721c7c788865505da06cc23f81d6846f1a1c10587df0036036c0f68e490f02037c0b5823704c24a74147832311fa2f9c129831f04b607ba129c6cd0612094a130c1ed02d608c400d92750d9a211c129c4ab0d4108de0f680df0cfe1a1c24c8811219a1e042908235a42a161a117c66f0ae5066e15285050335075e6648f1108e211e40eb8d952562407210cc8470b5d084e37c8349243e1b5a108c2b51cc5082e252801b094e1ef2034c0b123dd018e034806283fb01a4297419f80d2067a035c06900d5033e03480ce814b01a405241f380d20a9a0e3c0690431070603481c6836b01a41e441a580d2166a02ac06900a90656034836a832301a43b7406f80d201ba0c7c0691f69062603490a4830301a41b3417980d207020b3c0690689056e034886282af01a448a414d80d219020a4c06918c10276034809c826b01a430f413180d24d72096c069108104a6034909481fb01a470540f580d22402075c0691211037e0348c1281bb01a446e40d980d2236a069c06911a5033603488d4817f01a448b40bb80d2244205cc069121902b603488e0814701a447b409580d22392036c06911950176034891880af01a446f4053966a438c1724051a2ea3d9c1e18260809727e40f9402f812a134c02240298c8601a40c7806c8017002c6b98029272a35fa014c02f00520d2a01dc06907e24ada014c00b1ae600bc6838d3520da0ce429080770aca00ec4aa8d79014602b2005cd35005e002c04b80cd0885002e017834b005e02e4001805d0fae341c01483a50a42002c6bf83f900960f5c05f8fd0801702e4001806901b6190c2688d6100160f5c1f38d81059235d2017c0d31afe01441188d490b76086c69a805709b235cc02983d700ee120c6c0802f2356305c155878680a7015c05c8003050a13646b9801b00a601dc23f87111af5014e0288269038a4582028cd3500ae01a402882ab017601dc16982bb1b0217446a9405180a2189406c80d31afe34d44fb80531a9226f4038c5bb1839014e05c807100d2456c6b9807708fe35ec4ea805281b3034c05c80031a6a153403483d700a2189400d83e71aea15bc06c8593110a1f5c5e183931ae6456c4de40d99a6a03646c082d300ed036615580570d19014626c8d7300ee0144029807709b235cc03480bb0f32036427b8cd308f235e206cc0d305ce35fa069c05700d2190c11b83b701a6258202bc07700ae1b7426c8d81090635ca02bc0571a69034e03480fc80af358405c805700a301446bd40b987fa02e49488d7281731f7c6c08647017102fe1b18d76817301a423e92b71af502b61d98d7681130aec03b40719aea13649b24063848e105c13b831f073e0e84129876102ad01762a68bdb0cfa341a02bc07700560b1c00190bf0faa20e42a684d91ae6015c4ea8fd1074d015e6b9807700a7120c6c0405180ee11fc26c8d728037191c0a6809900e21374029825f003610dc2208a0b2122236a00dc01b00e210ec22d401b80360534609801b00e213f402b8053029a1dfc321801f109a112400d92f704be01c437b859900a2084434384b113aa0bcc222849680af1dfc00f814d1776014c12f80570dee46b40288211015e02ac35784b080af014c0a68269003e097c04c805d00c64e8c4f7805711ad0176029814d04d2007c12f807109ba026402e8ac901122c843ba83c481132ad402b88f080bb014c0a68269003601c426e809900ba235c0a680990036007c029826900e2137412f805d13de015e5078057134d01765908931164224041b28395105a1f1c45d81790292244a029d3a1003701c40bd817d029a006c3b7801903fa0fdc09a825f01b21c2a00dc07103da137400d826928ea0c44988401b80ba001c137861700ba01c40a6879902fa190c24d877f003e006c0da9295011212d417d805280370174038817b00361724082401b80e205ec0a6805d04de185c00f80ad0c8e1e643bf864321a614a418881ed01320a242be8847017e006c22483d707ce02e433684a701a6239c09880e3034a064a069c6431992189446789bd0616280415840b98ace425a056c24d02090176038864303da05ec0be918b09b202bc02e801f28c601d45578a61138a0b82038c64327c2062437c80ad017207b400c918b00e251d43a794628173190c0a680bb017209a49f086f90cb902e632187370fbe02b403d814d017609a432193e10df21cdc2209247015e51744fb80b792563f42056c0b70642) (q (ReplayFast.packedGroup 6 0x148421d8441094a097c4e680e113ed018602884d9003e012c00d806113ee2cd428184b1056e124c5f6406180a205ac10d801f0096006c1f38b350a0616fc2d6405189b2005409c804b0012129c02881050c4e05540768bec80a3006c00a8139001210dc00384a700a2071409f84b5009601c483f849d0c920be40304071802a00240e2801b035e13ec09c8007003e0ccc26c813f096a012c0d183e7086e190c31d86490b92159c0748651049a059a028c1c5171e30dc0d7933f09f5012e00d801f0d19005600f804b269e012c2c0801502621364057863b0c92006c0fa853700a229842cf82e080a301442208437013227a43f88b33015a03bc5914051802a136405786470096006c04c807103a210ec028826f048e06543218d65258603ca038c04b269e005426c80af0c8e012c321826f048e01c44fb80f3016e4b0a079c0750c9902de26c80af016e012a038c01509b202bc13782470c8e012c0388d65016f16043f340718c8609b2025c16b002b136400a826904be006c057807113ee11049cf804b058a0b8459a850b06e1012e9cf80df009501c6057945d0c8e190c118821b0c4a352c633899d0b4601c200ac4d904be02bc05b86390c8a1f7c8ca8dd7002a03e42f340b7815e517410d801b0c8603cc2b380b681e702bca2e8d650436513c134825f003627e434681f126a2006c4fb844113d21fc457540b78c4a089c3df85be8087063c10d88ea806b231c047826e804f03ec6b18027272a35ba013cd3301f6358c01384d91a09009e01a8c010fa2009c6a38553016d00d607d8d63001600d4682810b008e05bc0798d67021e35ac1d98042821f13741a5403581f6358c01a880e821703ec8368d6281f703ec6b780a7021614846b5410b88fe011a07dc3a51ac6011c07d847f1ad503ee6b180fb090635c207dcd6301f635a423c804681f71f7c6b18551008e03ec658883b0fae34cc3ee800a81f70f5c6b28521092612c432b81cd0a6502de2b1800a81631e6c0999349036102966848175056d01ae03586cc813f08a4057407d807e00762dd807d003a019c6da87a30f4e41cc3ce856302961c7204ecd1f1a1214844948171056d021e8a980fa80df027453b404d895e00cc3be84ad014a01ba019c4ad009a00ca03cccb319fe083a026c67b0d02455c08d808f0c860134090868301621b2436e84af0a66117c1d580af11fa01e405b808280f319ec34091570a66013436e811b0d0602c404784af075602bc47e86f70d92048427382b7010e2c4a026c6dd00f2250c25683ff01621a0c08785330dee1be434086c9077e0f1c36e81210efa0a742548db1009a2744296819d02f2042c454838c809b013404f805f175a07ba090c9430cf61a04090915704c504863918532822b05148c3410f8cf61a04257883722ae1a82085c0b122520e444954103827609ca034c5bd0579016603488b880a3016402840e78eb60c0a06ac18f0d35032605990d2817f066427640bb8b6e02ce0f680a681471c84085406f814e1af2000c2250001017619081c5014e06fc03782df00ba126c00d877f24f248b4283405d865e0c84188805d0326283c4e380c9196a27d202ec05d014601cc253832f062207145908a0f142e3b8451040a380e60b7c10f84dd030e13645f6405d80e60b7c13d84a7065e0c8418881c500ba2c8426e889d02ad017605d80bf00ba028c56d880703f501be03982df065e0c840e288270d9a01bc53e82ef00aa061c12581e70102215c0ad406f8d9a0b7c09c832f038a029c0df80b3024215dc3c7806f081d02ce06b85ae81570f5c039c59d0013001c0e281bf00120ca40688785065e029416e86dd00c30afc382400980c201cc05981c50892043c0bd81bf00120644082894709b2006c30a8007062210b4324864701560b5c073826b096102ae05389f707125192039c1c5021e001c030817b089209bc06b810480c300240308115038a043c26e800706224982030c2ef02a20714053800912d629f40df8f4f08921854190823904be46f4995816d00c2150432482508013001c87e8009038a1124039810f085a189a039c96b14fa002408784dd000e0c440df80730a7611a44ea82bf01a901ce039810f09ba07140048a7d13aa02ac9b0896b000e0c440df80d5057e19a403040d5838a1052039c1bf14fa25ac2a084690012071408784dd000e0c444ea82bf082900260038333038a112430a810f01aa0bbc53e80090866174c039856a81ab049c0e28449021e001c31380d701aa040c5e4826e8207043c00d81c509621abc081410f800e07149c48187035a006c0a7810f04c2191c0f98bc904be27dc0fe804d198a13641688fd083fb06b40d7810f038a0ca43238187003607cc224814f0c2a2f240fe828d086507f60d681af038a191c0c3801b03e602cc224814f02a21094144410f830e007c0c3801b000e07140d68155066609e412f81fd032614244bf851710da228c42d87db0892053c5e481af27120c4432482870cda0a3c14583b5021e0d1a147caf501f62b4213cc1870036071413c41fd800e0ccc0d6814f030e026418881c50fe207f408a8bc908920a2c146c10f09610a2e0e281150fb6061c0d6814f179202cc0a881af037e002429e87e10513050469841fd89ca07f2143c1bf06421d9a13cc64703e7001c0f9811506224f2a0f9c00703e6) (ReplayFast.packedGroup 6 0x1342aa91e7054632dc25580608073074406d81ed02d601342aa84ab147600e41ea40c988720952059c1cb132900c60188137027a04d402d814c8127010404980250195024e3c180b30a623a74064809305dd032e05991d7242a02ec3c181c317ce024c0c240c981661e0c05d85310c51030e2b082770c421b3a05fc21b008102f658c85e1016101f603e8244815b27bc50b9145015902e613e80a4816f086c01a4005800a108205ac0050425017e002805e8077001401d4063800a018a058c005162902be0028f78815300140cf40a5800a283204fc00514f102060028080813b00140e0408f800a0602042c005075101ee002852a80f300140ad4075800a1d52038c00505cd01be002826680d7001422e4065800a1522030c005050900e600294048057001435040258a4200ac0128039224a00143de83ff28ea16bc035865c8073001401c81f70b5d012e00286cc804b001441380050b5e10a4212802b004a1ca4892839f009616544d881588097001416b81b51362457a01cc0050072065c0d083e50e5a16bc3cd802b0852080411c8034807300143cd81a10b5e10a431380388057001439487230a6a00ac0128485064600cc02581a5059e0b6417e93ae809700ac39487230a6a09fc2908039800a10442d7402b8e5200e4064802b004a1c8c19184dd009602f497380df2846138494e819d224a032a025c00500561ef43948033004a47bc3cd87230a6a1214191872d009601545d68b9d06024b2a025c72900661c8c8f7879b008244940e482f6808300144134039805600cc8f7879b04320bbc27e402b806647bc01283230e521c8c29a852301620c142f64025800a109c47d84f30b5d007e00287bc800326747e88d1f056e352c63380a902e6000200cd0dd0bb2150a007c0050b5d0026507814901b9001e0c48007142a03bc4f740078ee62c8451780c313d5001600284ad0055001600284410055001600c80070622001421d8060800b00640048929000a112408c8fff0032001c4f4800f0892007c00c800713d20024494800f089212944dc80251326080c12f81aa803f129439f877501722c5c5928b2b15921adc1018ad8800b006400389e9000a1dd450740058032001c4f486470622190c015843b088207140078929094a0a0c1ce882910aa007c7ff8005074a0eb41d5933b18d61244008853b0dde121c23784dd0eb211ca002c441001e0714323843b000a027407b852100f1007e00c800713d200ac0e28929003e01da015c019000e27a41888f0e804b28144a480d88033023c00c84af005627a4012803927ce01d44948a0b22da264c49489e9225246844958297142100e64f487f1007200ac4f48019086e009404f81dd164602b459980c303724c1c0718075104a01bc870825f21722a5a015c9e90032009401c809f03ba00ac3f880ad15ae06e425784a716662ca464993068057006425793188033006401c802508921f6c0158cf3086500ae01c809f13ee08a40028643198a191c12f932f091d009601c822903a214842938025023a050c05f8dd6804b12b44d440198c8e00ac1148041087600ac21b800f004a02bc025864900e20214032807b04be02d405280190a064fb402684b0814b001405240b5808210dc007802b000a4e1203dc64318ce00146848d65015e09bc61383130476352c1558873133901c6020843713ed01960158041086e0f82025c425008100ae020802b0095018678789e8805710a40028643020a00ac11c404b804a264a022c2731e0611e403b4041800a421c32180250472264a012c0050c8600941bb403987fe003a012d087086e086c88d804502be10a46138105001e027a00cd1b928be07ba007c141016a009403d8019001e00e41f089e927ce01048948a0a80834d44495400f803224a40a0802500f6011c020800f13d10106505825d225100e62048992805710fc66e4005800a00c4015812925c60014015801980120062015c3ff000900862cb811e800b191c002401b845e096200ad43b1339001600a80050012012c003801b13d224a400fc36d1421001622083d70096005400f83210556006c321862507ce008401c802b1a8234e468a8547256a221426c84f11a6e34f496e8004805711041f383d7003618942a68041005629fc85f87cf0f2e13c495a85931b1a35142b488868083153432186251a4234ac95a822b2386075201cc0210096190c6cf8d3f045613641eb90c51b0d008622083e707ae012c00a801f000e190c01c80211e3a010403084d918623c4a030ccc9252a153a010c2ab0036190c010806121621e943e7875f03a6076416b821b1852405c58292c905d1018675190250456154c11f806502c605cc2819020807311041f38015003e0cbc50783d700960c8415580070622190c31280610042153410490bf14fe1f543e787a90f2e019c2c980390ad215b40fa8f511ca208ac032825301ea0db423089ee80c3018426c819a80c311041f383d7002a007c190801b0c8618940308f1f0a8e280476680710a6e15a42c9888310724afc8c18f0c80e307d442884f11e3501863218625257a1eac44292b50a8a460c66440519e8e0824765404b802a012c00383111941012e00a801f06420cbc003801b0882071421d84a501be0f3c8d68fd10701007e0288015000e007c19984d9027e012c0b580610f12)))) (q (q (ReplayFast.packedGroup 6 0x294306821b07ae030400e84ef242601ec942880115c621a42ee809b007e019c87087a31a46090a00ec0a5018206dc3bb860d07ae0e1c4e9869903c2077c043886910de438440b87c50c0e223c121811123d20394927858d0039021e0528b352201015e0db80a50c1a021c05287770c1a0e1c04a80cf01a61a6428c886921c20e0c3e28241019a1bac0fc848d00ad01ae0528a0b0eee26ac306805b03920e1c192806b128631a486c8a0f0e9626140ee84a7012206dc0648095019e033406e851b0dda1a5c1f740c9814a18340434091814a1834048406b864a01aa048c12f010f0e643fa923a80eb12ac5059125064a0c44255804d00ea283c3c189ab014a183402d80a7070e021c09780d3036e1a64048851910da21a445187c50dd21cc4336905e812313742718090810f2f4c4dc9125064a0c440268a0f00b6021a03ec07d2205021e0528dd3139619d40439100807306f428a80a70d320c5c98580391641030e4dc82bf2182028a035d125184a01ac8cb8943210604aa035c1c921e90146001805100d502e650789e927461fc433a80ac812f093c345405f941e0294045809700020f5c5ae80b124ea017c05b85bf0d76129450c405fa4ea26e406180b900bd030e05c81c500020f5c058893f025e24dc93a825b137224740bf86730182224c35d87ef114624b40ee8ddd12421a6418a829e812f022c0e289290116025c4f4836d0002284204bc0b9012d02f64f4831913720c446448fcb24d902de4d0825b135d01e603c812a812f0f5c5ae8002812303ac06a408b87ae007a03cd19b018d010e5d6804a805f086c02080218086086c253808b011a0724257802106ee09941d0803506560c94124824b1372041408081e50d15008618880970042022c0e490d90e9a1d2410d80910a2a0ffc23d914119e6087c1a6802f00f10086188912500421c4204bc08b04361f7c046804307fe0f5c05b83d50476025a049c3a10801022e10d80350116024428a800e812312ac50540218162024401083ff06564e12010c0910126010c10d80b106ee02dc124824b1efa03240104091843602f4048808d1372024c021821b00e20d5c4558f6a817b02dc00a83ff0656030c0954093843602c40498001014102c610d80150069028601a8953001d022e00a801b0436211c88d8952802b086c02089f701961acc0218b5d01720f840a0801507aa13640454061865626e200ac0d101ae0c4400a80b101961acc10d804103a2449405e89fd00c2028431684dd2279005606b831101a20924065821b0082072406f84d9011a450400a874f089614f42bf40df8172010c1ea40b98d6602e204bc0430036025c82580170af6088a06bc0cb0d66006c10d804101ae37748f384b081af086c020824901ae041419581a913720afc034801e81af086c02082490392010c10d8265011a031c2ef812a802b010c00a40d1849215e40d081970436050400d80c7067e0c343a590d90081032e10d80411286283a064c08d16e100c616380768037006c018804306ed01a600087908063086c12380348037086c01880410656086c0188035049a01a4020824f0036032419880cb025a10740fa40cb838a01e2064c21b00620c9402040c785b206744dc4031817e01a401880c3843605ac0e1808d19e6309404885df05b1022e4de88cf07be34bc0018f77043a336a034c21b008200d4046824f049a008609583a1073e040401089b8807b0b7c4dc401b843600f46138041006a093c126806907420ddc045816b02624a7400d80c70b9d01a610d8035049a01040348c27043600f41bb811702d6023404881c305b2322c2ef406980d2030a063c4c70305030e10d8c27007a0dda034c0c3043604c40b5812b227606bc02083a1073e4a7403481b08187086c045816b02f6131c0be812b00820e8417b4091a3161f2c048408d82d60fac290808c8147031c13a8326811b02340b5815301460412046c16b02a60234095870d0e92085c1a640b3849200d2051c03501ae003a048c68d0255023637c87830002029c398816b0107069490f407ba42621ac43e8869102e13bc376836102ee0cec887818b1371017e1b9800280a30da400089b90d1a283c33a811903fd00e626e84c0805b101425d402b809a2544068835a805308ec01a4017953a00fc5d24013805a002c00181a700a10006290878103da013400980170e6e392439a91cf0dea1bcc01487df00be1a3c20e856500564b9c10592c101e221d40e584ab01060584000402b802e1cdc3c087350052473c009802b0071017e00b873700521e0439a91cf002600e411b802b814608e4048808d020900a60e880130095005e01480138072004c7248379088e17cc2fd802b0c4208cc585810c802702cc01c844700561884119804d16ba464c2fd85f300f607443c0838f0612106c009801702520e8c34e872121ba017c064811c816702cc02691d700f6074401c81ed0462091c1c5832c81671e048eb8039047218a425280b280f7036c8eb80390f0201ec11c820b0c5202ce2558435005501ee01c825b0f02036c39a86f30dea1cdc3ef91cf23ae01340f686930462091c03d8687046a036c39b87df239e01340f683e7044224a4030898c80f70ccc0598106807300d401c9275008100e63c080390df2473c06187328073010401c878100f6074406d8737090a) (ReplayFast.packedGroup 6 0x129c02d81ea801f001c155800d073e002c4b5801700321b74308800f0782004a00cca7d16e20aac15f83250cc9005e155818712f605445b8801b057e1b7445580590c2200940e380a0801b001c00584af094e071405c400b801600bc0038311094e12ac25780188017001c00b83d70622129c25584af001a19b40eb89e90096019411d882d001621c41b2851f00da260c8a28980801b001c00684d900470afc10f80a28033283c033825b127e266c4cb867501fa3142006c01907e200dc00382ab002e04e41928023043e028c027927710be0f9c0064023864a12bc25382ab07ae0afc03388ab0e8e08ec12d83e9041a002a00cc4a7095612bc05c8006801b0004012872302b9002e00482730016008c0064017800e0aac00b801900360afc1d0813f0dba1a3439183250dba051c253809680330aac05a88a505ea0bf415f83231ef9005e00382ab002e006c15f86dd000e0aac00b801b057e129c00c401b84ae0934127809280330c941cf8747247a18244da80c5242a384410340178012001c15588a505ea012c12684a7027e0fc415f84191e21001e4dc81410656001a009d315197d001e4dc832f000e01cc4dc832f000e0c4400b866d13d2283c0e284a70025005e4dc832f00ba001e00b89b906220c8402f8a0f004e012c11d80410032026411884d9108e066c003800d09ba2cd401c92150df2107a00cc23b0472412c10280390019005e00489b90622010403180b500960c841978139027e093402f8105175a136425a819b002e01740e28627036602bc1d78f10802f005c9e580010701005e507823b13d202fc25384ab002e075c032803910521fc419a885b1012285c08489ce802f00244dc82731e123b54008821505361334780401180120112006c0090006002c00b8eca8013003400480c6801b002400687df003600f2006c00d002226e4197805f13ee26e419589e9065e283c188800905be19b425384ab00271fc405640118022004c02040118436006c155800900d2004400c8e690abe007c1f38f7f059a399200dc00914550036004800d1372169416f400d810a00341f88074801b003400480a9043616940b4401380120cc4195805f137202540088559218a30c400d803f0025006615a80888027002400982cd17c5004e004809080230024054800b059a0ad468c400980121364009866100220062009c12b00124a4406d834f002600444dc80a904ea002c0018f6b00ee0ae4169822d1286017c27c855f1e9643a47f140138022004c330801980122d1401991d88027004409580db009601045d680db1372002494880a904ea01dc15c800b00063dac169822d1e9615d401d83dd1e0a3f8c27482808023002426c800900220104195804103a20fc4045401180220cac00881d100120fc400f4011809627a400880db05ae08e4102832f00ba017c009800104f60062009c04b0022036c11c82050436010c4f48311065e02a416b805d00be0c84025824b0492036c1558009252204140f380810e6e13740068b2124da004a00cc4ab06bd004600482e10cc21594008800102c9004600482e10aca1984025821b05564a4413d80a9014e08e45d6809d040a4e148cf82a900a6004402687fd00be283c01c8012801300243ef8cd102550056053898508ee014a004c031001200bc00a4009801200b40208019064a030c020894300ea0c941cf940724ee200c059911d1ef900b6018825b003226e4004802d0666430436e80a2805b0024018825b003226e4188832900be00b403493cb094e02e2016c9b900622ebc0514019801200641958040803302a400480db19920aac0ed87cd20ba00c412d82d706420cbc02e805f0032009e00084ab07010066018825b065e017c1908a0f05ae02a402e831104764f2c10f803517da0c9c031824d007204141a194228013009c004804105c2198401880a919e62fe40e48c250246049486c80790e92023401b87f68013009c00482e10cda00c412d89e9015201248a094751992006401684ab043e129c2578a0f00fe00e414c92191772478417880ff062e0d4201cc9e90226438c01c926c80ff02a40058077047a0d7433c8be1139d00b64f489c905d644a411e807e8033021402f400985260b8433082ab0062096c4f4827b015202940248291228251d410187d31026032c938821f094e12bc507805322160abc066811d0192475c84680bd130a00240c6923b03d2091c1a988690032276c4ee8861005903368858323004a136c23b405380a627a2065c2e307ae017c1cd86b309520c6c1874057895a017a01ace4f039e2a7494b4031806a012c018806900ae007a018c031009600d419280c2806b00c4195804a8063012c01a801d07c1009e05489b90062009c02382cd1f4e000c1ef944e8193160c03b40c18662017a03ac05f00e902a61ff809b803e12b403e408b8162022c4c84091812201da018c2c10061025604a82cd15890256108807681230aec79f4087872a1ad4054407d80be27da03dc25b135501d6058899080d700bc05840678096015e01a801d80b6086c25583d71356029403a8a0b0eee01ac00e812f126e24840dd8943141e015c4918b350229015e34c81bb0c1a03043bb83870dda0e0c1c2882b0b6220743db87f30b1a162c40d91e900fa039200ec4ab00ea01ac50589ab1286283c06c805b00ae)) (q (ReplayFast.packedGroup 4 0x24002400380260184001400799a20002001c01303a201ac00980070022003404281bb0026006c00180b7141e19c427580150585000e00180288037000c04f401980062a1200bc003127d005600180708013000c004401380060102008c0030e5d003e00189a0801b266c001c00d095a000c00f400d80fa000e1fe8003001a01ea001c4af088e000a006c23b0039002e1558f7c80130aac64d400797a626e2002c0091df9000e00483f1009600041ff800327ca26e467994752282031c095821f002200148f0910b000e023c07383231e21001e1ff80012282012c001947527ca031c10f8011000a478413d89b9095601545d6809d141e005401c4005a7ca26e44f490e326a224d41b68a2680070fc400480011dea011c0638479043e3bda000c1410002030400140018016000c00080b100b6264a000c0010016007a000c0030016001c0008a0306d20aac0288373124d000e00180ab00160c440e293ca8007001c188800300ae017c4f480090556040c3f8802a8007002c00382ab062200144f48003009a0032001c9e903ae0aac03780030d8211aa006c27100190016003800b05560004138800300ee12b4002400d8012021c41488051632415c590867705aa25c2005c3ff005e001c155800d0016003c26c80230dba22ac00080bb0106) (q (ReplayFast.packedGroup 1 0x744001c0a7000e004c042801f000a000c1ff8c250012011c007918b0232005a000c1e300010016053800701360214383801300060ffc0058c250032) (ReplayFast.packedGroup 0 0x4c000802101350006001800501b612ac00040058026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33296 : (runProg 6 (evenMask 217) (s33296,get4 s33296 0) p33296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 34] [30] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 51] [30] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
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
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h74 h76 h82 h84 h88 h94 h102 h104 h106 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4217 u20 20) u38 38) u84 84) u102 102)
  have u81 := (R (R (R (R Z4218 u20 20) u38 38) u84 84) u102 102)
  have u33 := (R (R (R (R Z4219 u20 20) u38 38) u84 84) u102 102)
  have u97 := (R (R (R (R Z4220 u20 20) u38 38) u84 84) u102 102)
  have u42 := (R (R (R (R (R Z5278 u20 20) u38 38) u84 84) u102 102) u106 106)
  have good : Claims4 f s33296 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3560,Z7735,(R u1 Z4 1)⟩,⟨(R Z1046 u17 17),(R (R Z5275 u20 20) u84 84),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u104 Z1863 104),(R Z6218 u82 82),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2802 u102 102),(R Z6990 u94 94),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u1 Z211 1),Z3794,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1242,Z5413,Z1242,Z1242⟩,⟨(R u42 Z2155 42),Z6470,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3002,(R (R Z7118 u74 74) u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z414 1),Z4855,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,(R (R Z5723 u38 38) u102 102),Z1382,Z1382⟩,⟨(R Z2398 u102 102),(R Z6714 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3165 127),(R (R Z7240 u82 82) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z719 u74 74),Z5179,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6040,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6838 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3293 127),(R Z7585 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3602,Z7791,(R u1 Z38 1)⟩,⟨Z1083,(R (R Z5309 u20 20) u84 84),Z1083,Z1083⟩,⟨(R Z2001 u40 40),Z6256,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2852 127),Z7026,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3858,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1282 u81 81),Z5517,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u108 Z2273 108),(R Z6524 u94 94),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3049 127),(R Z7141 u74 74),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5060 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1423 76),(R (R Z5791 u38 38) u102 102),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6739 u74 74),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3208,(R Z7264 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5207 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u88 Z1650 88),(R (R Z6104 u74 74) u82 82),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2684,Z6882,Z2684,Z2684⟩,⟨Z3328,Z7629,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,Z7849,(R u1 Z92 1)⟩,⟨(R Z1151 u24 24),Z5336,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 Z2073 104),Z6312,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u88 Z2900 88),(R (R Z7049 u74 74) u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4751 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1299,(R (R Z5553 u38 38) u102 102),Z1299,Z1299⟩,⟨Z2326,Z6568,Z2326,Z2326⟩,⟨(R Z3095 u44 44),(R Z7170 u74 74),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z5087,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1491,(R Z5887 u82 82),Z1491,Z1491⟩,⟨(R u113 Z2534 113),(R Z6762 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3237 63),Z7328,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5232 u20 20) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1798,(R Z6138 u74 74),Z1798,Z1798⟩,⟨(R u49 Z2717 49),(R Z6901 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3420,Z7659,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3733,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 Z1216 88),Z5368,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2109 u33 33),Z6412,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u113 Z2947 113),(R (R Z7096 u74 74) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4780 u20 20) u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R Z5654 u38 38) u102 102),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2351,Z6662,Z2351,Z2351⟩,⟨Z3115,(R Z7200 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z669,Z5137,Z669,Z669⟩,⟨Z1510,Z5994,Z1510,Z1510⟩,⟨(R u113 Z2572 113),(R Z6818 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3260 127),(R Z7440 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z935,(R (R Z5255 u20 20) u84 84),Z935,Z935⟩,⟨(R u104 Z1845 104),(R Z6170 u82 82),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2768,(R Z6935 u94 94),Z2768,Z2768⟩,⟨Z3506,(R Z7703 u94 94),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,Z7745,(R u1 Z12 1)⟩,⟨Z1057,(R (R (R (R Z5280 u20 20) u38 38) u84 84) u102 102),Z1057,Z1057⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6226 u82 82),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2806,Z6997,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z226 65),Z3811,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,Z5421,Z1254,Z1254⟩,⟨Z2189,(R Z6494 u94 94),Z2189,Z2189⟩,⟨(R Z3012 u106 106),(R (R Z7124 u74 74) u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4871 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,Z5749,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6721,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3182,(R (R Z7246 u82 82) u94 94),Z3182,Z3182⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z5194 u20 20) u84 84),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6058 u94 94),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,Z6846,Z2647,Z2647⟩,⟨(R u127 Z3298 127),Z7594,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,Z7796,(R u1 Z42 1)⟩,⟨Z1093,Z5313,Z1093,Z1093⟩,⟨(R u104 Z2007 104),Z6270,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2870,Z7034,Z2870,Z2870⟩⟩,⟨⟨Z276,Z3863,Z276,Z276⟩,⟨(R Z1287 u81 81),Z5528,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6534,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u127 Z3057 127),(R Z7146 u74 74),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R (R Z5064 u20 20) u38 38) u84 84) u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1430 76),(R (R Z5803 u38 38) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2509 49),(R Z6745 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3215,(R Z7280 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5212 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1754,(R Z6112 u74 74),Z1754,Z1754⟩,⟨(R Z2695 u84 84),(R Z6886 u74 74),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3357,(R Z7634 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1158 88),(R (R Z5343 u38 38) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6326,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7055 u74 74),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4759 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1303,(R (R Z5557 u38 38) u102 102),Z1303,Z1303⟩,⟨Z2330,Z6590,Z2330,Z2330⟩,⟨(R u108 Z3100 108),(R Z7175 u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z622 15),Z5103,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1495 u94 94),Z5947,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2543 49),(R Z6782 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3248 127),(R Z7351 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5237 u20 20) u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1809,(R Z6154 u74 74),Z1809,Z1809⟩,⟨(R u113 Z2731 113),(R Z6907 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3460,Z7684,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3758,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u88 Z1223 88),(R (R Z5373 u38 38) u102 102),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6434,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u113 Z2956 113),(R Z7104 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z380,(R (R Z4790 u38 38) u102 102),Z380,Z380⟩,⟨Z1350,(R (R Z5663 u38 38) u102 102),Z1350,Z1350⟩,⟨Z2358,Z6672,Z2358,Z2358⟩,⟨Z3124,(R Z7218 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z682,Z5144,Z682,Z682⟩,⟨Z1514,Z6008,Z1514,Z1514⟩,⟨Z2594,Z6823,Z2594,Z2594⟩,⟨(R u63 Z3265 63),Z7450,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z961,(R (R (R (R Z5259 u20 20) u38 38) u84 84) u102 102),Z961,Z961⟩,⟨(R u104 Z1850 104),(R Z6184 u82 82),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2777 u38 38),Z6944,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3522,(R Z7711 u94 94),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,Z7758,(R u65 Z21 65)⟩,⟨(R Z1070 u81 81),(R (R (R (R Z5284 u20 20) u38 38) u84 84) u102 102),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z1911,Z6234,Z1911,Z1911⟩,⟨(R u127 Z2834 127),Z7006,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3826,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1260 u17 17),Z5452,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2214 u44 44),(R Z6502 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3016 u106 106),(R Z7128 u74 74),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4890,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R (R Z5756 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6729,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3192,(R Z7253 u82 82),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5198 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1606,Z6078,Z1606,Z1606⟩,⟨(R Z2669 u20 20),Z6855,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3317,Z7604,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z7812,(R u65 Z62 65)⟩,⟨(R u88 Z1105 88),(R (R Z5318 u38 38) u102 102),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2015,Z6282,Z2015,Z2015⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7038 u74 74) u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z287,Z3874,Z287,Z287⟩,⟨Z1291,Z5536,Z1291,Z1291⟩,⟨(R u108 (R Z2289 u106 106) 108),Z6546,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3068,(R Z7151 u74 74),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5069 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u76 Z1439 76),(R (R Z5810 u38 38) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2515 49),(R Z6751 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3225 u94 94),(R Z7288 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5222 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R Z6126 u74 74) u94 94),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R Z2699 u84 84),(R Z6891 u74 74),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3375,(R Z7642 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1165 88),Z5353,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z2081 104),Z6340,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u49 Z2926 49),(R Z7059 u74 74),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4770 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1307,Z5598,Z1307,Z1307⟩,⟨Z2341,Z6600,Z2341,Z2341⟩,⟨(R u108 Z3107 108),(R Z7186 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z646 79),Z5111,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1502,Z5966,Z1502,Z1502⟩,⟨(R u49 Z2547 49),Z6791,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3252 127),Z7368,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5245 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1814 u97 97),(R Z6159 u74 74),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2739 113),(R Z6914 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3491,(R Z7688 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3762,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R Z5382 u38 38) u102 102),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u42 Z2141 42),Z6446,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u42 Z2977 42),(R Z7108 u74 74),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u88 Z391 88),Z4815,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1364,(R (R Z5708 u38 38) u102 102),Z1364,Z1364⟩,⟨(R u42 Z2367 42),Z6696,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3140 63),(R Z7226 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z689,Z5153,Z689,Z689⟩,⟨Z1518,Z6025,Z1518,Z1518⟩,⟨(R u49 Z2598 49),Z6828,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3269 63),Z7476,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R Z5265 u20 20) u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R Z6192 u82 82) u94 94),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2783,Z6972,Z2783,Z2783⟩,⟨Z3538,(R Z7722 u94 94),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3591,Z7767,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1075 u81 81),(R (R Z5302 u20 20) u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6248,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u127 Z2846 127),Z7015,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z247,Z3831,Z247,Z247⟩,⟨Z1267,Z5484,Z1267,Z1267⟩,⟨(R u108 Z2223 108),(R Z6518 u94 94),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3025 63),(R Z7135 u74 74),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u42 Z478 42),Z4900,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1407,(R (R Z5760 u38 38) u102 102),Z1407,Z1407⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6735 u74 74),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3198,(R Z7259 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5203 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1629,Z6092,Z1629,Z1629⟩,⟨(R Z2673 u20 20),Z6873,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3321,Z7620,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z7839,Z88⟩,⟨(R (R Z1127 u82 82) u94 94),Z5330,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u104 Z2063 104),Z6298,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u88 Z2892 88),(R (R Z7043 u74 74) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z296 u102 102),Z3882,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1295,(R (R Z5542 u38 38) u102 102),Z1295,Z1295⟩,⟨Z2313,Z6558,Z2313,Z2313⟩,⟨Z3086,(R Z7162 u74 74),Z3086,Z3086⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z5074,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1454,(R (R Z5816 u38 38) u102 102),Z1454,Z1454⟩,⟨(R u113 Z2526 113),(R Z6755 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3229 u94 94),(R Z7292 u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R (R Z5226 u20 20) u38 38) u84 84) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1774,(R Z6133 u74 74),Z1774,Z1774⟩,⟨(R u49 Z2706 49),(R Z6897 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3395,Z7649,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1181,Z5362,Z1181,Z1181⟩,⟨(R u42 Z2086 42),Z6402,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u49 Z2932 49),(R Z7070 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z349,(R (R Z4774 u20 20) u84 84),Z349,Z349⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R Z5623 u38 38) u102 102),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨Z2345,Z6622,Z2345,Z2345⟩,⟨(R u108 Z3111 108),(R Z7193 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z657 79),Z5128,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1506,Z5982,Z1506,Z1506⟩,⟨(R u49 Z2551 49),Z6812,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3256 127),Z7422,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z888 u17 17) u20 20),(R (R (R (R Z5249 u20 20) u38 38) u84 84) u102 102),(R (R Z888 u17 17) u20 20),(R (R Z888 u17 17) u20 20)⟩,⟨Z1821,(R Z6163 u74 74),Z1821,Z1821⟩,⟨Z2750,(R Z6921 u94 94),Z2750,Z2750⟩,⟨Z3498,(R Z7695 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3771,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R (R Z5387 u38 38) u102 102),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R u42 Z2145 42),Z6454,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2987,(R Z7114 u74 74),Z2987,Z2987⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4836,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1371,(R (R Z5719 u38 38) u102 102),Z1371,Z1371⟩,⟨Z2390,Z6706,Z2390,Z2390⟩,⟨(R u127 Z3154 127),(R Z7235 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z695,(R (R Z5161 u38 38) u102 102),Z695,Z695⟩,⟨Z1522,(R Z6030 u74 74),Z1522,Z1522⟩,⟨(R u113 Z2623 113),(R Z6833 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3273 63),(R Z7567 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z1023,(R (R Z5269 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u108 Z1859 108),(R Z6200 u82 82),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2794,(R Z6982 u94 94),Z2794,Z2794⟩,⟨Z3553,(R Z7730 u94 94),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3561,Z7737,(R u1 Z5 1)⟩,⟨(R Z1048 u17 17),(R (R Z5276 u20 20) u84 84),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u108 Z1864 108),(R Z6220 u82 82),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2803 u102 102),(R Z6991 u94 94),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3799,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1247,Z5414,Z1247,Z1247⟩,⟨(R u42 Z2156 42),Z6478,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3004,(R (R Z7119 u74 74) u94 94),Z3004,Z3004⟩⟩,⟨⟨(R u1 Z415 1),Z4857,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1383,(R (R Z5724 u38 38) u102 102),Z1383,Z1383⟩,⟨(R (R Z2400 u102 102) u106 106),Z6716,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3166 127),(R (R Z7242 u82 82) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z5188,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6042,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z6842,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3294 127),(R Z7587 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,Z7793,(R u1 Z39 1)⟩,⟨Z1084,(R (R Z5310 u20 20) u84 84),Z1084,Z1084⟩,⟨(R Z2002 u40 40),Z6258,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2855,Z7031,Z2855,Z2855⟩⟩,⟨⟨(R Z272 u38 38),Z3860,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1283 u81 81),Z5521,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u108 Z2274 108),(R Z6526 u94 94),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3050 127),(R Z7142 u74 74),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5061 u20 20) u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1424,(R (R Z5792 u38 38) u102 102),Z1424,Z1424⟩,⟨(R u104 Z2495 104),(R Z6740 u74 74),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3209,(R Z7266 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5208 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1655 u94 94),(R Z6106 u74 74),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2685,Z6883,Z2685,Z2685⟩,⟨Z3351,Z7631,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3661,Z7850,(R u1 Z101 1)⟩,⟨(R Z1153 u24 24),Z5339,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2074 104),Z6314,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z7050 u74 74) u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z309 15),Z4754,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1300,(R (R Z5554 u38 38) u102 102),Z1300,Z1300⟩,⟨Z2327,Z6572,Z2327,Z2327⟩,⟨(R Z3096 u44 44),(R Z7171 u74 74),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z5091,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1492,Z5891,Z1492,Z1492⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z6763 u82 82),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u63 Z3238 63),Z7331,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5234 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1799,(R Z6140 u74 74),Z1799,Z1799⟩,⟨(R u49 Z2718 49),(R Z6902 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3451,Z7674,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3735,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 Z1217 88),Z5369,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2122,Z6414,Z2122,Z2122⟩,⟨(R u113 Z2952 113),(R Z7097 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4782 u20 20) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1341,Z5658,Z1341,Z1341⟩,⟨Z2352,Z6664,Z2352,Z2352⟩,⟨(R u108 Z3116 108),(R Z7215 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z671,Z5138,Z671,Z671⟩,⟨Z1511,Z5996,Z1511,Z1511⟩,⟨(R u113 Z2573 113),Z6819,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3261 127),(R Z7441 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R Z5256 u20 20) u84 84),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u108 Z1846 108),(R Z6172 u82 82),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2774 u38 38),Z6936,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3517,(R Z7704 u94 94),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3577,Z7755,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1058,(R (R (R (R Z5281 u20 20) u38 38) u84 84) u102 102),Z1058,Z1058⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6228 u82 82),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u63 Z2814 63),Z6998,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1256 u17 17),Z5427,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2203,(R Z6496 u94 94),Z2203,Z2203⟩,⟨Z3013,(R (R Z7125 u74 74) u94 94),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4872 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,Z5752,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6722,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3186,(R (R Z7247 u82 82) u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5195 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6062,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2652,Z6847,Z2652,Z2652⟩,⟨(R u127 Z3299 127),Z7596,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,Z7805,(R u1 Z43 1)⟩,⟨Z1094,Z5314,Z1094,Z1094⟩,⟨(R u104 Z2009 104),Z6272,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2880 u40 40),Z7035,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z281,Z3864,Z281,Z281⟩,⟨Z1288,Z5531,Z1288,Z1288⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6536,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u127 Z3061 127),(R Z7148 u74 74),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5065 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1432 76),(R (R Z5805 u38 38) u102 102),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2510 49),(R Z6746 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3217,(R Z7281 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R (R Z5213 u20 20) u38 38) u84 84) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z1759 u97 97) u102 102) u106 106),(R Z6118 u74 74),(R (R (R Z1759 u97 97) u102 102) u106 106),(R (R (R Z1759 u97 97) u102 102) u106 106)⟩,⟨(R Z2696 u84 84),(R Z6888 u74 74),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3359,(R Z7639 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1159 88),Z5350,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6334,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2912,(R Z7056 u74 74),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),Z4764,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1304,(R (R Z5558 u38 38) u102 102),Z1304,Z1304⟩,⟨Z2338,Z6594,Z2338,Z2338⟩,⟨Z3101,(R (R Z7177 u82 82) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z630 15),Z5104,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1496 u94 94),(R Z5958 u74 74),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2544 49),Z6783,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3249 127),(R Z7352 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R (R (R Z5238 u20 20) u38 38) u84 84) u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1810,(R Z6156 u74 74),Z1810,Z1810⟩,⟨(R u113 Z2732 113),(R Z6908 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3465,Z7685,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3759,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 Z1224 88),Z5378,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6436,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u113 Z2958 113),(R Z7105 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4795,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1355,(R (R Z5676 u38 38) u102 102),Z1355,Z1355⟩,⟨(R u42 Z2360 42),Z6690,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3127 63),(R Z7221 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z683,Z5147,Z683,Z683⟩,⟨Z1515,Z6016,Z1515,Z1515⟩,⟨(R u49 Z2595 49),Z6825,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3266 63),Z7451,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z962,(R (R Z5260 u20 20) u84 84),Z962,Z962⟩,⟨(R u104 Z1851 104),(R Z6186 u82 82),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2778 u38 38),Z6945,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3524,(R Z7719 u94 94),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3585,Z7763,(R u65 Z24 65)⟩,⟨(R Z1071 u81 81),(R (R Z5287 u20 20) u84 84),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z1912,Z6242,Z1912,Z1912⟩,⟨(R u127 Z2837 127),Z7007,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3828,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1262,Z5463,Z1262,Z1262⟩,⟨(R u108 Z2217 108),(R Z6504 u94 94),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3017 u106 106),(R Z7131 u74 74),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4894,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,(R (R Z5757 u38 38) u102 102),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6730,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3194,(R Z7254 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R (R Z5199 u20 20) u38 38) u84 84) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1619,Z6086,Z1619,Z1619⟩,⟨(R Z2670 u20 20),Z6862,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3318,Z7606,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,Z7817,(R u65 Z65 65)⟩,⟨(R u88 Z1106 88),Z5327,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2029,Z6286,Z2029,Z2029⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7040 u74 74) u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z290,Z3875,Z290,Z290⟩,⟨Z1292,Z5537,Z1292,Z1292⟩,⟨Z2295,Z6548,Z2295,Z2295⟩,⟨Z3071,(R Z7159 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5070 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1442 u84 84),(R (R Z5812 u38 38) u102 102),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2518 49),(R Z6752 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3226 u94 94),(R Z7289 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5223 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R Z6128 u74 74) u94 94),(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z1763 u97 97) u102 102) u106 106)⟩,⟨Z2700,(R Z6892 u74 74),Z2700,Z2700⟩,⟨Z3378,Z7643,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,(R (R Z5354 u38 38) u102 102),Z1167,Z1167⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6342,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u49 Z2927 49),(R Z7062 u74 74),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4771 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1308,Z5604,Z1308,Z1308⟩,⟨Z2342,Z6616,Z2342,Z2342⟩,⟨Z3108,(R Z7190 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z647 79),Z5114,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,Z5968,Z1503,Z1503⟩,⟨(R u49 Z2548 49),(R Z6807 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3253 127),Z7386,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z885 u17 17) u20 20),(R (R Z5246 u20 20) u84 84),(R (R Z885 u17 17) u20 20),(R (R Z885 u17 17) u20 20)⟩,⟨(R Z1815 u97 97),(R Z6160 u74 74),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2743 113),(R Z6915 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3493,(R Z7691 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3763,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5384 u38 38) u102 102),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u42 Z2142 42),Z6448,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z2978,(R Z7109 u74 74),Z2978,Z2978⟩⟩,⟨⟨(R u104 Z392 104),Z4822,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1366,Z5713,Z1366,Z1366⟩,⟨Z2377,Z6700,Z2377,Z2377⟩,⟨(R u127 Z3151 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z690,Z5155,Z690,Z690⟩,⟨Z1519,Z6026,Z1519,Z1519⟩,⟨(R u49 Z2610 49),(R Z6829 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3270 63),Z7484,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R Z5266 u20 20) u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 Z1856 104),(R Z6194 u82 82),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2788,Z6978,Z2788,Z2788⟩,⟨Z3540,(R Z7727 u94 94),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3596,Z7768,Z35⟩,⟨Z1076,(R (R Z5303 u20 20) u84 84),Z1076,Z1076⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6250 u94 94),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u127 Z2847 127),Z7023,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z258,Z3832,Z258,Z258⟩,⟨Z1268,Z5509,Z1268,Z1268⟩,⟨(R u108 Z2224 108),(R Z6520 u94 94),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3031 63),(R Z7136 u74 74),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z5057 u20 20) u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5779,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R Z2477 u44 44),(R Z6736 u74 74),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3200,(R Z7261 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5204 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1630 u24 24),Z6094,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2678,Z6878,Z2678,Z2678⟩,⟨Z3324,Z7621,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,Z7840,(R u1 Z89 1)⟩,⟨Z1129,(R (R Z5331 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u104 Z2064 104),Z6302,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7044 u74 74) u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z297 u102 102),Z3884,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1296,Z5546,Z1296,Z1296⟩,⟨Z2317,Z6560,Z2317,Z2317⟩,⟨(R Z3092 u44 44),(R Z7167 u74 74),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u76 Z608 76),Z5076,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1470,Z5869,Z1470,Z1470⟩,⟨(R u113 Z2527 113),(R Z6758 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3232 63),(R Z7296 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5227 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1788 u33 33),(R Z6134 u74 74),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u49 Z2707 49),(R Z6898 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3397,Z7650,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z139,Z3719,Z139,Z139⟩,⟨(R u88 Z1210 88),Z5363,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u42 Z2087 42),(R Z6406 u94 94),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u113 Z2940 113),(R (R Z7071 u74 74) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z353,(R (R (R (R Z4775 u20 20) u38 38) u84 84) u102 102),Z353,Z353⟩,⟨(R (R Z1336 u82 82) u94 94),Z5639,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2347,Z6626,Z2347,Z2347⟩,⟨Z3112,(R Z7196 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5129 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1507,(R Z5986 u94 94),Z1507,Z1507⟩,⟨(R u113 Z2568 113),Z6814,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3257 127),(R Z7423 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z889 u17 17),(R (R Z5252 u20 20) u84 84),(R Z889 u17 17),(R Z889 u17 17)⟩,⟨Z1822,(R Z6164 u74 74),Z1822,Z1822⟩,⟨Z2753,Z6930,Z2753,Z2753⟩,⟨Z3500,(R Z7696 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3773,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1235,(R (R Z5388 u38 38) u102 102),Z1235,Z1235⟩,⟨(R u42 Z2146 42),Z6458,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z2992,(R Z7115 u74 74),Z2992,Z2992⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4838,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1375,(R (R Z5720 u38 38) u102 102),Z1375,Z1375⟩,⟨(R (R Z2395 u102 102) u106 106),Z6708,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3162 127),(R Z7236 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z706,(R (R Z5162 u38 38) u102 102),Z706,Z706⟩,⟨Z1525,(R Z6032 u74 74),Z1525,Z1525⟩,⟨(R u113 Z2624 113),(R Z6835 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3274 63),Z7577,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z1025,(R (R Z5271 u20 20) u84 84),Z1025,Z1025⟩,⟨Z1860,(R Z6202 u82 82),Z1860,Z1860⟩,⟨Z2797,(R Z6986 u94 94),Z2797,Z2797⟩,⟨Z3555,(R Z7731 u94 94),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,Z7739,(R u1 Z8 1)⟩,⟨Z1051,(R (R (R (R Z5277 u20 20) u38 38) u84 84) u102 102),Z1051,Z1051⟩,⟨Z1871,(R Z6222 u82 82),Z1871,Z1871⟩,⟨(R Z2804 u102 102),Z6992,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1248,Z5417,Z1248,Z1248⟩,⟨(R (R u42 Z2157 42) u44 44),Z6482,(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨Z3006,(R (R Z7120 u74 74) u94 94),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4859 u38 38) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1387,Z5747,Z1387,Z1387⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6719,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3175,(R (R Z7244 u82 82) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R Z721 u94 94),Z5189,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6050,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z6844,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3295 127),Z7588,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,Z7794,(R u1 Z40 1)⟩,⟨Z1085,(R (R Z5311 u20 20) u84 84),Z1085,Z1085⟩,⟨(R u104 Z2004 104),Z6260,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2859,Z7032,Z2859,Z2859⟩⟩,⟨⟨(R Z273 u38 38),Z3861,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1285 u81 81),Z5522,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6530 u94 94),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u127 Z3051 127),(R Z7143 u74 74),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5062 u20 20) u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1426 76),(R (R Z5794 u38 38) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6742 u74 74),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3211,(R Z7271 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5210 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,(R Z6108 u74 74),Z1712,Z1712⟩,⟨Z2687,(R (R Z6884 u74 74) u82 82),Z2687,Z2687⟩,⟨Z3352,Z7632,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3663,Z7851,(R u1 Z103 1)⟩,⟨(R Z1154 u24 24),Z5340,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2075 104),Z6316,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u88 Z2903 88),(R (R Z7051 u74 74) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z320 15),Z4756,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1301,(R (R Z5555 u38 38) u102 102),Z1301,Z1301⟩,⟨Z2328,Z6580,Z2328,Z2328⟩,⟨(R Z3097 u44 44),(R Z7172 u74 74),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z618,Z5094,Z618,Z618⟩,⟨Z1493,Z5915,Z1493,Z1493⟩,⟨Z2541,Z6770,Z2541,Z2541⟩,⟨(R u63 Z3241 63),(R Z7332 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5235 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1800,(R Z6146 u74 74),Z1800,Z1800⟩,⟨(R u49 Z2719 49),(R Z6905 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3452,Z7677,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3739,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1218 88),Z5371,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2128,Z6416,Z2128,Z2128⟩,⟨(R u113 Z2953 113),(R Z7098 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4783 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1343,Z5659,Z1343,Z1343⟩,⟨(R u42 Z2354 42),Z6666,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u108 Z3117 108),(R (R Z7216 u82 82) u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z676,(R (R Z5139 u38 38) u102 102),Z676,Z676⟩,⟨Z1512,Z5998,Z1512,Z1512⟩,⟨(R u113 Z2575 113),Z6820,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3263 127),(R Z7442 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R (R Z5257 u20 20) u84 84),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1848,(R Z6174 u82 82),Z1848,Z1848⟩,⟨Z2775,Z6937,Z2775,Z2775⟩,⟨Z3519,(R Z7706 u94 94),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,Z7756,(R u65 Z19 65)⟩,⟨Z1063,(R (R (R (R Z5282 u20 20) u38 38) u84 84) u102 102),Z1063,Z1063⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6230 u82 82),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u63 Z2815 63),Z6999,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3817,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1257 u17 17),Z5431,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2204,(R Z6498 u94 94),Z2204,Z2204⟩,⟨(R Z3014 u106 106),(R (R Z7126 u74 74) u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4874 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,(R (R Z5753 u38 38) u102 102),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6727,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3188,(R Z7248 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5196 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6068,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2658,Z6852,Z2658,Z2658⟩,⟨(R u127 Z3300 127),Z7601,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,Z7806,(R u1 Z44 1)⟩,⟨Z1095,Z5315,Z1095,Z1095⟩,⟨(R u104 Z2010 104),Z6278,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7036,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z284,Z3866,Z284,Z284⟩,⟨Z1289,Z5532,Z1289,Z1289⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6538,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3062 127),(R Z7149 u74 74),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5067 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1433,(R (R Z5807 u38 38) u102 102),Z1433,Z1433⟩,⟨(R u49 Z2511 49),(R Z6747 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3220,(R Z7282 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5214 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R Z1760 u97 97) u102 102) u106 106),(R Z6120 u74 74),(R (R (R Z1760 u97 97) u102 102) u106 106),(R (R (R Z1760 u97 97) u102 102) u106 106)⟩,⟨(R Z2697 u84 84),(R Z6889 u74 74),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3372,(R Z7640 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1161 88),Z5351,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6336,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u49 Z2920 49),(R (R Z7057 u74 74) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4765,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1305,Z5583,Z1305,Z1305⟩,⟨Z2339,Z6596,Z2339,Z2339⟩,⟨(R u108 Z3105 108),(R Z7179 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z634 15),Z5105,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1497 u94 94),(R Z5960 u74 74),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2545 49),Z6784,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3250 127),Z7356,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5241 u20 20) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1812 u97 97),(R Z6157 u74 74),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2733 113),(R Z6911 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3488,Z7686,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3760,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u88 Z1228 88),Z5380,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2134 u97 97) u106 106),Z6438,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z2965,(R Z7106 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4813,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1356,(R (R Z5679 u38 38) u102 102),Z1356,Z1356⟩,⟨(R u42 Z2361 42),Z6692,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3128 63),(R Z7223 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z685,(R (R Z5148 u38 38) u102 102),Z685,Z685⟩,⟨Z1516,Z6018,Z1516,Z1516⟩,⟨(R u49 Z2596 49),Z6826,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3267 63),Z7458,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z963,(R (R Z5262 u20 20) u84 84),Z963,Z963⟩,⟨(R u108 Z1853 108),(R Z6188 u82 82),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2779 u38 38),Z6970,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3525,(R Z7720 u94 94),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3587,Z7765,(R u65 Z25 65)⟩,⟨(R Z1072 u81 81),(R (R Z5288 u20 20) u84 84),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6244,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u127 Z2840 127),Z7008,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3829,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1264,Z5469,Z1264,Z1264⟩,⟨(R u108 Z2218 108),(R Z6510 u94 94),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3018,(R Z7133 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R Z455 u74 74),Z4897,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1398,(R (R Z5758 u38 38) u102 102),Z1398,Z1398⟩,⟨Z2454,(R (R Z6731 u74 74) u82 82),Z2454,Z2454⟩,⟨Z3195,(R Z7255 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5200 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1627 u24 24),Z6088,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2671 u20 20),Z6870,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3319,Z7611,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,Z7837,(R u65 Z68 65)⟩,⟨Z1112,Z5328,Z1112,Z1112⟩,⟨(R u104 Z2061 104),Z6290,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2886,(R (R Z7041 u74 74) u82 82),Z2886,Z2886⟩⟩,⟨⟨Z294,Z3880,Z294,Z294⟩,⟨Z1293,Z5538,Z1293,Z1293⟩,⟨Z2300,Z6554,Z2300,Z2300⟩,⟨Z3073,(R Z7160 u74 74),Z3073,Z3073⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5071 u20 20) u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1447,(R (R Z5813 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R (R Z6753 u82 82) u94 94),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R Z3227 u94 94),(R Z7290 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5224 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1765,(R Z6130 u74 74),Z1765,Z1765⟩,⟨(R u49 Z2701 49),(R Z6893 u74 74),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3380,Z7646,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1168,Z5358,Z1168,Z1168⟩,⟨Z2083,Z6344,Z2083,Z2083⟩,⟨(R u49 Z2929 49),(R Z7066 u74 74),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4772 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1314,Z5607,Z1314,Z1314⟩,⟨Z2343,Z6618,Z2343,Z2343⟩,⟨(R u108 Z3109 108),(R (R Z7191 u82 82) u94 94),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z648 79),Z5116,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1504,Z5970,Z1504,Z1504⟩,⟨(R u49 Z2549 49),Z6808,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3254 127),Z7387,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z886 u17 17) u20 20),(R (R Z5247 u20 20) u84 84),(R (R Z886 u17 17) u20 20),(R (R Z886 u17 17) u20 20)⟩,⟨(R Z1817 u97 97),(R Z6161 u74 74),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2744 113),(R Z6916 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3495,(R Z7693 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3765,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1232 88),(R (R Z5385 u38 38) u102 102),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u42 Z2143 42),(R Z6450 u94 94),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u42 Z2981 42),(R Z7110 u74 74),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u88 Z393 88),Z4827,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1369,Z5715,Z1369,Z1369⟩,⟨Z2378,Z6702,Z2378,Z2378⟩,⟨(R u127 Z3152 127),(R Z7228 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z691,Z5156,Z691,Z691⟩,⟨Z1520,Z6027,Z1520,Z1520⟩,⟨(R u113 Z2621 113),(R Z6830 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3271 63),Z7485,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R Z5267 u20 20) u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 Z1857 104),(R Z6196 u82 82),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2790,Z6979,Z2790,Z2790⟩,⟨Z3542,(R Z7728 u94 94),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3598,Z7783,(R u1 Z36 1)⟩,⟨Z1081,(R (R Z5307 u20 20) u84 84),Z1081,Z1081⟩,⟨(R Z1923 u97 97),(R Z6252 u94 94),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z2849 127),Z7024,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z261,Z3847,Z261,Z261⟩,⟨Z1274,Z5510,Z1274,Z1274⟩,⟨Z2235,(R Z6521 u94 94),Z2235,Z2235⟩,⟨(R u63 Z3037 63),(R Z7137 u74 74),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z512,(R (R Z5058 u20 20) u84 84),Z512,Z512⟩,⟨(R (R Z1420 u12 12) u20 20),Z5784,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R Z2478 u40 40),(R (R Z6737 u74 74) u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3201,(R Z7262 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5205 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1631 u24 24),Z6098,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2679,Z6880,Z2679,Z2679⟩,⟨Z3325,Z7622,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,Z7841,(R u1 Z90 1)⟩,⟨Z1141,Z5332,Z1141,Z1141⟩,⟨(R u104 Z2065 104),(R Z6306 u94 94),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 Z2897 104),(R (R Z7045 u74 74) u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z299 u102 102),Z3885,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1297,Z5547,Z1297,Z1297⟩,⟨Z2318,Z6562,Z2318,Z2318⟩,⟨Z3093,(R Z7168 u74 74),Z3093,Z3093⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z5077,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1471,Z5879,Z1471,Z1471⟩,⟨(R u113 Z2530 113),(R Z6760 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3233 63),Z7305,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5229 u20 20) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1789 u33 33),(R Z6135 u74 74),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2712 49),(R Z6899 u74 74),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3415,Z7651,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3721,Z141,Z141⟩,⟨(R u88 Z1211 88),(R (R Z5364 u38 38) u102 102),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u42 Z2089 42),(R Z6408 u94 94),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u113 Z2943 113),(R Z7080 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z354,(R (R Z4778 u20 20) u84 84),Z354,Z354⟩,⟨(R (R Z1337 u74 74) u94 94),Z5648,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2348,Z6658,Z2348,Z2348⟩,⟨(R u108 Z3113 108),(R Z7198 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z659 79),Z5133,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1508,Z5990,Z1508,Z1508⟩,⟨(R u113 Z2569 113),Z6815,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3258 127),Z7432,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z917,(R (R Z5253 u20 20) u84 84),Z917,Z917⟩,⟨Z1828,(R Z6166 u74 74),Z1828,Z1828⟩,⟨Z2755,Z6931,Z2755,Z2755⟩,⟨Z3501,(R Z7701 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3774,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1236,(R (R Z5389 u38 38) u102 102),Z1236,Z1236⟩,⟨(R u42 Z2153 42),Z6460,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z2995,(R Z7116 u74 74),Z2995,Z2995⟩⟩,⟨⟨Z406,Z4844,Z406,Z406⟩,⟨Z1376,(R (R Z5721 u38 38) u102 102),Z1376,Z1376⟩,⟨(R (R Z2396 u102 102) u106 106),Z6710,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3163 127),(R Z7237 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z712,(R (R Z5163 u38 38) u102 102),Z712,Z712⟩,⟨Z1526,(R Z6034 u82 82),Z1526,Z1526⟩,⟨(R u113 Z2632 113),(R Z6836 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3291 127),(R Z7578 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z1044 u17 17),(R (R Z5273 u20 20) u84 84),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z6210 u82 82),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R Z2800 u102 102),(R Z6988 u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3557,(R Z7732 u94 94),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3572,Z7740,(R u1 Z9 1)⟩,⟨Z1053,(R (R (R (R Z5279 u20 20) u38 38) u84 84) u102 102),Z1053,Z1053⟩,⟨Z1887,(R Z6224 u82 82),Z1887,Z1887⟩,⟨(R Z2805 u102 102),Z6995,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3810,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1251,Z5420,Z1251,Z1251⟩,⟨(R (R u42 Z2158 42) u44 44),Z6486,(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨Z3009,(R (R Z7122 u74 74) u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z424 1),Z4864,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1388,Z5748,Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6720 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3177,(R (R Z7245 u82 82) u94 94),Z3177,Z3177⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R (R Z5193 u20 20) u84 84),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6054,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,Z6845,Z2645,Z2645⟩,⟨(R u127 Z3297 127),Z7591,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,Z7795,(R u1 Z41 1)⟩,⟨Z1086,(R (R Z5312 u20 20) u84 84),Z1086,Z1086⟩,⟨(R u104 Z2006 104),Z6262,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2860,Z7033,Z2860,Z2860⟩⟩,⟨⟨Z275,Z3862,Z275,Z275⟩,⟨(R Z1286 u81 81),(R (R Z5523 u38 38) u102 102),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z6532 u94 94),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u127 Z3056 127),(R Z7144 u74 74),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5063 u20 20) u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1427,(R (R Z5802 u38 38) u102 102),Z1427,Z1427⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6744 u74 74),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3214,(R Z7279 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5211 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1735 u33 33) u38 38),(R Z6110 u74 74),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨Z2694,(R Z6885 u74 74),Z2694,Z2694⟩,⟨Z3353,(R Z7633 u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,Z7852,(R u1 Z104 1)⟩,⟨(R u88 Z1156 88),Z5341,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2076 104),Z6318,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z7052 u74 74) u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z328 79),Z4757,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1302,(R (R Z5556 u38 38) u102 102),Z1302,Z1302⟩,⟨Z2329,Z6588,Z2329,Z2329⟩,⟨Z3099,(R Z7173 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z621 15),Z5102,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1494 u94 94),Z5939,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2542 49),Z6781,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3247 63),(R Z7344 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5236 u20 20) u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1808,(R Z6148 u74 74),Z1808,Z1808⟩,⟨(R u113 Z2727 113),(R (R Z6906 u82 82) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3456,Z7682,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3756,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u88 Z1222 88),Z5372,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6426,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u113 Z2955 113),(R Z7101 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4788,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1349,Z5662,Z1349,Z1349⟩,⟨(R u42 Z2355 42),Z6670,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3119,(R Z7217 u82 82),Z3119,Z3119⟩⟩,⟨⟨Z677,Z5143,Z677,Z677⟩,⟨Z1513,Z6006,Z1513,Z1513⟩,⟨(R Z2593 u82 82),Z6821,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3264,Z7444,Z3264,Z3264⟩⟩,⟨⟨Z960,(R (R Z5258 u20 20) u84 84),Z960,Z960⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z6182 u82 82),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R Z2776 u38 38),Z6942,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3521,(R Z7709 u94 94),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,Z7757,(R u65 Z20 65)⟩,⟨Z1065,(R (R (R (R Z5283 u20 20) u38 38) u84 84) u102 102),Z1065,Z1065⟩,⟨(R Z1897 u33 33),(R Z6232 u82 82),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u63 Z2826 63),Z7000,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1259 u17 17),Z5443,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2212 u44 44),(R Z6500 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3015 u106 106),(R (R Z7127 u74 74) u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4875 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,(R (R Z5755 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6728,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3190,(R Z7251 u82 82),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5197 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6070,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2664,Z6854,Z2664,Z2664⟩,⟨Z3316,Z7602,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,Z7807,(R u1 Z45 1)⟩,⟨Z1096,Z5316,Z1096,Z1096⟩,⟨(R u104 Z2013 104),Z6280,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7037 u74 74) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z285,Z3868,Z285,Z285⟩,⟨Z1290,(R (R Z5533 u38 38) u102 102),Z1290,Z1290⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6540,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u127 Z3063 127),(R Z7150 u74 74),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5068 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u76 Z1436 76),(R (R Z5809 u38 38) u102 102),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u49 Z2514 49),(R Z6749 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3224,(R Z7287 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5221 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1761 u97 97) u102 102),(R Z6124 u74 74),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R Z2698 u84 84),(R (R Z6890 u74 74) u94 94),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3373,(R Z7641 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1162 88),Z5352,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6338,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u49 Z2921 49),(R Z7058 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4768 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1306,(R (R Z5589 u38 38) u102 102),Z1306,Z1306⟩,⟨Z2340,Z6598,Z2340,Z2340⟩,⟨Z3106,(R Z7182 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5106 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1501,(R Z5962 u82 82),Z1501,Z1501⟩,⟨(R u49 Z2546 49),Z6790,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3251 127),Z7361,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5243 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1813 u97 97),(R Z6158 u74 74),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2738 113),(R Z6913 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3489,Z7687,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3761,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5381,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R Z2135 u97 97),Z6442,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u42 Z2971 42),(R (R Z7107 u74 74) u94 94),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨Z390,Z4814,Z390,Z390⟩,⟨Z1363,Z5704,Z1363,Z1363⟩,⟨Z2364,Z6694,Z2364,Z2364⟩,⟨(R u63 Z3137 63),(R Z7224 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z688,Z5152,Z688,Z688⟩,⟨Z1517,Z6022,Z1517,Z1517⟩,⟨(R u49 Z2597 49),Z6827,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3268 63),Z7459,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R Z5264 u20 20) u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1854,(R (R Z6190 u82 82) u94 94),Z1854,Z1854⟩,⟨Z2781,(R Z6971 u94 94),Z2781,Z2781⟩,⟨Z3536,(R Z7721 u94 94),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,Z7766,(R u65 Z28 65)⟩,⟨(R Z1074 u81 81),(R (R Z5299 u20 20) u84 84),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6246,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u127 Z2841 127),Z7010,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z244,Z3830,Z244,Z244⟩,⟨Z1265,(R (R Z5477 u38 38) u102 102),Z1265,Z1265⟩,⟨(R u108 Z2219 108),(R Z6512 u94 94),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3024 63),(R Z7134 u74 74),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u42 Z469 42),Z4899,(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z1401,(R (R Z5759 u38 38) u102 102),Z1401,Z1401⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6733 u74 74),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3197,(R Z7256 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5202 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1628 u24 24),Z6090,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2672 u20 20),Z6872,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3320,Z7619,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3635,Z7838,(R (R Z87 u74 74) u82 82)⟩,⟨(R u88 Z1118 88),Z5329,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u104 Z2062 104),Z6292,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u88 Z2889 88),(R (R (R Z7042 u74 74) u82 82) u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z295 u102 102),Z3881,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1294,Z5541,Z1294,Z1294⟩,⟨Z2312,Z6556,Z2312,Z2312⟩,⟨Z3082,(R Z7161 u74 74),Z3082,Z3082⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z5072 u20 20) u84 84),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1452,(R (R Z5815 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u113 Z2525 113),(R Z6754 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3228 u94 94),(R Z7291 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5225 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1770,(R Z6132 u74 74),Z1770,Z1770⟩,⟨(R u49 Z2705 49),(R Z6895 u74 74),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3392,Z7648,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3713,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1174,Z5359,Z1174,Z1174⟩,⟨(R u42 Z2084 42),Z6346,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u49 Z2930 49),(R Z7067 u74 74),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4773 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1318,(R (R Z5621 u38 38) u102 102),Z1318,Z1318⟩,⟨Z2344,Z6620,Z2344,Z2344⟩,⟨Z3110,(R Z7192 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z656 79),Z5127,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1505,Z5978,Z1505,Z1505⟩,⟨(R u49 Z2550 49),Z6809,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3255 127),Z7397,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z887 u17 17) u20 20),(R (R Z5248 u20 20) u84 84),(R (R Z887 u17 17) u20 20),(R (R Z887 u17 17) u20 20)⟩,⟨Z1818,(R Z6162 u74 74),Z1818,Z1818⟩,⟨(R u113 Z2745 113),Z6920,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3496,(R Z7694 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z194,Z3769,Z194,Z194⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5386 u38 38) u102 102),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u42 Z2144 42),(R Z6452 u94 94),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u42 Z2984 42),(R Z7112 u74 74),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4834,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1370,Z5716,Z1370,Z1370⟩,⟨Z2384,Z6704,Z2384,Z2384⟩,⟨(R u127 Z3153 127),(R Z7232 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z694,(R (R Z5160 u38 38) u102 102),Z694,Z694⟩,⟨Z1521,Z6028,Z1521,Z1521⟩,⟨(R u113 Z2622 113),(R Z6831 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3272 63),Z7486,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z969 u81 81),(R (R (R (R Z5268 u20 20) u38 38) u84 84) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u108 Z1858 108),(R Z6198 u82 82),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2792,Z6980,Z2792,Z2792⟩,⟨Z3543,(R Z7729 u94 94),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3601,Z7784,(R u1 Z37 1)⟩,⟨Z1082,(R (R Z5308 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1977,Z6254,Z1977,Z1977⟩,⟨(R u127 Z2850 127),Z7025,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z268,Z3854,Z268,Z268⟩,⟨Z1280,(R (R Z5512 u38 38) u102 102),Z1280,Z1280⟩,⟨Z2241,(R Z6522 u94 94),Z2241,Z2241⟩,⟨(R u127 Z3045 127),(R Z7139 u74 74),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5059 u20 20) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1421,Z5785,Z1421,Z1421⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6738 u74 74),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3203,(R Z7263 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5206 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u88 Z1649 88),(R (R Z6102 u74 74) u82 82),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2681,Z6881,Z2681,Z2681⟩,⟨Z3326,Z7627,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,Z7842,(R u1 Z91 1)⟩,⟨Z1142,Z5334,Z1142,Z1142⟩,⟨(R u104 Z2066 104),Z6310,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u88 Z2898 88),(R (R Z7047 u74 74) u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨Z1298,Z5550,Z1298,Z1298⟩,⟨Z2321,Z6566,Z2321,Z2321⟩,⟨(R Z3094 u44 44),(R Z7169 u74 74),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z5079 u38 38) u102 102),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1490,(R Z5883 u74 74),Z1490,Z1490⟩,⟨(R u113 Z2531 113),(R Z6761 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3234 63),(R Z7321 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5231 u20 20) u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1791 u33 33),(R Z6136 u74 74),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 Z2713 49),(R Z6900 u74 74),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3418,Z7657,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z148,Z3722,Z148,Z148⟩,⟨(R u88 Z1212 88),Z5367,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u42 Z2090 42),Z6410,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u113 Z2946 113),(R Z7081 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z364,(R (R Z4779 u20 20) u84 84),Z364,Z364⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),Z5653,(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨(R u42 Z2349 42),Z6660,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u108 Z3114 108),(R Z7199 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z660 79),Z5134,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1509,Z5992,Z1509,Z1509⟩,⟨(R u113 Z2570 113),Z6817,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3259 127),(R Z7434 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z934,(R (R Z5254 u20 20) u84 84),Z934,Z934⟩,⟨Z1834,(R Z6168 u74 74),Z1834,Z1834⟩,⟨Z2757,Z6934,Z2757,Z2757⟩,⟨Z3505,(R Z7702 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3793,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1239,Z5403,Z1239,Z1239⟩,⟨(R u42 Z2154 42),Z6462,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z2998,(R Z7117 u74 74),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4850 u38 38) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1381,(R (R Z5722 u38 38) u102 102),Z1381,Z1381⟩,⟨(R Z2397 u106 106),(R Z6713 u74 74),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3164 127),(R (R Z7238 u82 82) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R Z5164 u38 38) u102 102),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1553,Z6038,Z1553,Z1553⟩,⟨(R u113 Z2633 113),(R Z6837 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3292 127),(R Z7579 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z1045 u17 17),(R (R Z5274 u20 20) u84 84),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z6212 u82 82),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2801,(R Z6989 u94 94),Z2801,Z2801⟩,⟨Z3559,Z7733,Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33296 ok33296)
