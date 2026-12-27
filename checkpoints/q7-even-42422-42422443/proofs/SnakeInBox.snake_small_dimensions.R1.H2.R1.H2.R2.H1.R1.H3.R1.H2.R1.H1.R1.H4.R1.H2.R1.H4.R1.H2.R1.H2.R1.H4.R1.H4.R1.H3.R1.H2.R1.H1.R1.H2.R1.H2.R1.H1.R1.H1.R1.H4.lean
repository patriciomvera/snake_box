import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s37173 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 1098987173548294214) (lf 57349)) (node (lf 778267) (lf 105558217064483) (lf 828755793951522858) (lf 778267)) (node (lf 97926681079912863791333380) (lf 136347764326424) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 9150566950839874437184) (lf 7852597349) (lf 7852597349))) (node (node (lf 40134926016521) (lf 3162467) (lf 936823494652854280) (lf 40134926016521)) (node (lf 8486322024707362447522) (lf 123156242071648) (lf 990893079265771576) (lf 8486322024707362447522)) (node (lf 12249052440094493458500) (lf 8265069172313467502620) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16577880275) (lf 9150566961834990714964) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854093) (lf 1116999919636250640) (lf 990868890009960460) (lf 26939175854093)) (node (lf 11215908654132681310224) (lf 837748700628860944) (lf 115462277578826) (lf 11215908654132681310224)) (node (lf 8043744303020015894674) (lf 963862687556223016) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727732084797) (lf 1044940126306500620) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 5838921751) (lf 927833893154439208) (lf 891813885987192868) (lf 5838921751)) (node (lf 16711688377) (lf 954855485616750616) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057755) (lf 9150449851752004452406) (lf 68725987057755) (lf 68725987057755)) (node (lf 3457297) (lf 6375833648) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597575) (lf 3424585) (lf 14966997074) (lf 1597575)) (node (lf 1564815) (lf 105564056027200) (lf 891813885987192880) (lf 1564815)) (node (lf 98530627489893313900199942) (lf 7084333436405832597532) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 113258019799112) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033271307) (lf 3449251) (lf 1044909887320457224) (lf 5033271307)) (node (lf 26940786647049) (lf 981863889643962384) (lf 127555697705016) (lf 26940786647049)) (node (lf 131405532684431) (lf 8264925063722461151272) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712114389) (lf 1564767) (lf 16712114389) (lf 16712114389))) (node (node (lf 114909770817677) (lf 13086818328) (lf 127552744914956) (lf 114909770817677)) (node (lf 133602945163411) (lf 954842291477479440) (lf 134155988795496) (lf 133602945163411)) (node (lf 121510330785989) (lf 7084387489496965791790) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007711) (lf 105014769303588) (lf 1007711) (lf 1007711))) (node (node (lf 1946378251) (lf 927837191689322542) (lf 13556596772) (lf 1946378251)) (node (lf 1126004372998078634) (lf 100060658843672) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725718556701) (lf 9150593966940080570422) (lf 68725718556701) (lf 68725718556701)) (node (lf 3522845) (lf 127550328922160) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 5460866824533992112136) (lf 4630683653)) (node (lf 15100813469) (lf 116559171977292) (lf 936856480001851440) (lf 15100813469)) (node (lf 44535120453641) (lf 837755297430192156) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355080093864) (lf 981897974504865868) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 42332338626571) (lf 3539327) (lf 8117513223126915891208) (lf 42332338626571)) (node (lf 1044936279962468488) (lf 6715371526736136437776) (lf 1044949469739221052) (lf 1044936279962468488)) (node (lf 53331750363153) (lf 837761897989619752) (lf 53331750363153) (lf 53331750363153)) (node (lf 2039929) (lf 936853734980976648) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 756694358065217564) (lf 8560172037099036901396) (lf 10403094675)) (node (lf 65424633258007) (lf 8265069165716397735952) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 954858784151896110) (lf 1761367) (lf 1761367)) (node (lf 1958111) (lf 115455096930340) (lf 1958111) (lf 1958111))) (node (node (lf 15944730714125) (lf 878307492667850806) (lf 11140464678) (lf 15944730714125)) (node (lf 1581247) (lf 963875879145439256) (lf 1581247) (lf 1581247)) (node (lf 778331) (lf 7896134307331279798330) (lf 778331) (lf 778331)) (node (lf 3162411) (lf 14966784056) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 828737101985251336) (lf 9597689991)) (node (lf 1315106069256880132) (lf 113262784905294) (lf 14764703792) (lf 1315106069256880132)) (node (lf 99740291233317385788735498) (lf 927827290380369948) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2105577) (lf 123153624596556) (lf 2105577) (lf 2105577))) (node (node (lf 1171471) (lf 878304191582781456) (lf 828739301008605196) (lf 1171471)) (node (lf 26941189316623) (lf 7895990169053459496976) (lf 9002947964452679057476) (lf 26941189316623)) (node (lf 50033618214931) (lf 954855485617045544) (lf 50033618214931) (lf 50033618214931)) (node (lf 9445854497302812360888) (lf 76972189581324) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182981044251920580612) (lf 981874339434151964) (lf 990883183660941348) (lf 10182981044251920580612)) (node (lf 35737953558569) (lf 783712100156669976) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357895706) (lf 927837189072076846) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 990883183862710310) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230797) (lf 864793387533336634) (lf 945847186716327974) (lf 121506572230797)) (node (lf 140750441922720) (lf 136347495530520) (lf 140750441922720) (lf 140750441922720)) (node (lf 1013431976714698912) (lf 963875879145537600) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359031) (lf 945863680263340100) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 90119) (lf 3178821) (lf 13556768842) (lf 90119)) (node (lf 86441664369572614215221262) (lf 927847087293972544) (lf 891806189405831210) (lf 86441664369572614215221262)) (node (lf 13222035588) (lf 7084306414808068325404) (lf 13222035588) (lf 13222035588)) (node (lf 7852564517) (lf 113254932774984) (lf 7852564517) (lf 7852564517))) (node (node (lf 79791760605869319544422404) (lf 3211625) (lf 97865662087176) (lf 79791760605869319544422404)) (node (lf 1384489) (lf 136352529088632) (lf 7674728341350577111096) (lf 1384489)) (node (lf 1695823) (lf 8265096193911231774748) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 9150593984532266614870) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361882121) (lf 107212048400400) (lf 8117450174931155845132) (lf 44531361882121)) (node (lf 1466419) (lf 837748703850086416) (lf 134153975529546) (lf 1466419)) (node (lf 1744981) (lf 9150593959243499175976) (lf 1744981) (lf 1744981)) (node (lf 14020102025499227619420) (lf 81370236092436) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429642887) (lf 1008898686447255592) (lf 107756703416356) (lf 14429642887)) (node (lf 33539064487979) (lf 837765192095219736) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294557) (lf 963870381587365942) (lf 51133398294557) (lf 51133398294557)) (node (lf 3277077) (lf 108864469516336) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3244363) (lf 1098993770618060882) (lf 1335443)) (node (lf 2214830105) (lf 13086851144) (lf 990893079265738800) (lf 2214830105)) (node (lf 127008023109831) (lf 7895990175650529263644) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 1117009263874179144) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 3219847) (lf 107761266884616) (lf 9597722763)) (node (lf 57727112224777) (lf 6198808649475800924176) (lf 936856480001851452) (lf 57727112224777)) (node (lf 8781650092566125265038) (lf 819747495990444072) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147447) (lf 630578720997998600) (lf 8121147447) (lf 8121147447))) (node (node (lf 936828446616682632) (lf 13086851096) (lf 747678905225494548) (lf 936828446616682632)) (node (lf 16443187379) (lf 1116971880478736400) (lf 16443187379) (lf 16443187379)) (node (lf 117112149942421) (lf 8264979110216524578862) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105595) (lf 105015306240036) (lf 2105595) (lf 2105595))) (node (node (lf 6107127819) (lf 981880387217866798) (lf 14093533220) (lf 6107127819)) (node (lf 35738222026781) (lf 100063880069144) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890978005) (lf 7600923351756606799930) (lf 123709890978005) (lf 123709890978005)) (node (lf 3473695) (lf 882810542271004722) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3195219) (lf 7231754255613330292744) (lf 13221568645)) (node (lf 1008911880453062800) (lf 123156241842252) (lf 1098986069003108400) (lf 1008911880453062800)) (node (lf 57729259970569) (lf 8043618171436002656284) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 963886874261880908) (lf 1957999) (lf 1957999))) (node (node (lf 42333143965709) (lf 107212047581200) (lf 666609713080860684) (lf 42333143965709)) (node (lf 10994520702000933650442) (lf 756683907336044560) (lf 16375513148) (lf 10994520702000933650442)) (node (lf 15101206735) (lf 7822284270745919422504) (lf 15101206735) (lf 15101206735)) (node (lf 113643749955258445950943288) (lf 1004418174752014344) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161207443) (lf 878297595318222876) (lf 8117504222524730900500) (lf 14161207443)) (node (lf 101717107957927) (lf 8043735258429244735504) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 1116988373153153070) (lf 118211661586583) (lf 118211661586583)) (node (lf 8658067577) (lf 1826852) (lf 8658067577) (lf 8658067577))) (node (node (lf 33537050976269) (lf 927848737836482614) (lf 801731997163995174) (lf 33537050976269)) (node (lf 1581121) (lf 105561438289944) (lf 1581121) (lf 1581121)) (node (lf 1827035) (lf 9150593969139103825978) (lf 1827035) (lf 1827035)) (node (lf 3359023) (lf 107764957872188) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 1044909887320260616) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 1008922877850550356) (lf 7674728338052042227762) (lf 88859811084653856798556166)) (node (lf 113263322349706) (lf 1008892084880998428) (lf 113263322349706) (lf 113263322349706)) (node (lf 140753462165712) (lf 9150539936938691559502) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 5301985295) (lf 107212047974416) (lf 9395634188) (lf 5301985295)) (node (lf 91277957943850287122137102) (lf 6863008529720864587792) (lf 134153572876356) (lf 91277957943850287122137102)) (node (lf 102158438020455122562727954) (lf 1116985074618302504) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153058410180968632) (lf 860285394758287372) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 117108525670547) (lf 1116982328255512604) (lf 11408850980) (lf 117108525670547)) (node (lf 66524279136297) (lf 85766739034136) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733373595) (lf 9150593962542034059310) (lf 121510733373595) (lf 121510733373595)) (node (lf 3285391) (lf 1004410480452206634) (lf 3285391) (lf 3285391))) (node (node (lf 121506572181645) (lf 102265520750650) (lf 108862791794726) (lf 121506572181645)) (node (lf 581699) (lf 1008919572671741976) (lf 581699) (lf 581699)) (node (lf 843877) (lf 105561438388288) (lf 843877) (lf 843877)) (node (lf 3359035) (lf 14966882372) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 945870283775557712) (lf 1106053)) (node (lf 1564833) (lf 963877535526600768) (lf 120957688315946) (lf 1564833)) (node (lf 47834058006599) (lf 7822176177757792567324) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274535) (lf 123151745384520) (lf 7047274535) (lf 7047274535))) (node (node (lf 79174032212100) (lf 3482023) (lf 7674674271766769500168) (lf 79174032212100)) (node (lf 57727112241189) (lf 819734300642705424) (lf 108863999754296) (lf 57727112241189)) (node (lf 100949364644900102929465358) (lf 981870488995971100) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867109) (lf 1117015861212676192) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 82209907356971112272592904) (lf 107214061027352) (lf 111060070252556) (lf 82209907356971112272592904)) (node (lf 11289920815357025861650) (lf 7822284257551779889168) (lf 127557308317776) (lf 11289920815357025861650)) (node (lf 64327135158341) (lf 7084369475098456277038) (lf 64327135158341) (lf 64327135158341)) (node (lf 14020088513050675216444) (lf 882810540257738772) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 84626873552489231146975240) (lf 837765199141748782) (lf 120952453562404) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665754) (lf 927837185984806936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767885) (lf 981884780365316150) (lf 53332555767885) (lf 53332555767885)) (node (lf 3424537) (lf 114355585286192) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3391821) (lf 15570821224) (lf 872488965)) (node (lf 2214797329) (lf 119859854393416) (lf 108856349261872) (lf 2214797329)) (node (lf 963883583311200390) (lf 783712105391308828) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13282196222757368004680) (lf 117656066375752) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11476787339) (lf 3441021) (lf 108860778528776) (lf 11476787339)) (node (lf 57728185999369) (lf 702640711539064848) (lf 936857579513495612) (lf 57728185999369)) (node (lf 53331750412365) (lf 9150404808059149271080) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130775) (lf 105012487651336) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 117658683621400) (lf 990873288056373268) (lf 1204243)) (node (lf 16376070322) (lf 963849490866470928) (lf 16376070322) (lf 16376070322)) (node (lf 134705007206549) (lf 864786791067549742) (lf 134705007206549) (lf 134705007206549)) (node (lf 2105535) (lf 107764957872164) (lf 2105535) (lf 2105535))) (node (node (lf 12550643867) (lf 1116999921649516590) (lf 765703199339659302) (lf 12550643867)) (node (lf 1423172670715281436) (lf 954865381221548056) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 123160135155924) (lf 102259682246714) (lf 123160135155924) (lf 123160135155924)) (node (lf 3195173) (lf 14966734898) (lf 3195173) (lf 3195173)))) (node (node (node (lf 882786900221427845) (lf 3342675) (lf 666607514057605128) (lf 882786900221427845)) (node (lf 417827) (lf 954876381639639118) (lf 936859778536783920) (lf 417827)) (node (lf 1663051) (lf 864776895462899740) (lf 1663051) (lf 1663051)) (node (lf 1958119) (lf 116556554731596) (lf 1958119) (lf 1958119))) (node (node (lf 9887797112474035109892) (lf 756683906732064784) (lf 828739301008506892) (lf 9887797112474035109892)) (node (lf 12550791339) (lf 8264898028930557345808) (lf 8560181070686570725444) (lf 12550791339)) (node (lf 123159329751184) (lf 92364077596712) (lf 123159329751184) (lf 123159329751184)) (node (lf 13872528070710125199416) (lf 14966390792) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 7748434236364146507923) (lf 864780749122306076) (lf 134150351650836) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 8265105194513416765456) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 963865983540887598) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8658034753) (lf 127556167467044) (lf 8658034753) (lf 8658034753))) (node (node (lf 85835946946058649289785356) (lf 1008906383028650038) (lf 7305739406784581795878) (lf 85835946946058649289785356)) (node (lf 70922862534705) (lf 117653516124184) (lf 70922862534705) (lf 70922862534705)) (node (lf 12987084341976450695248) (lf 954868679756546112) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3211569) (lf 120952655151164) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 8560036922513145774088) (lf 13356032135)) (node (lf 127005338443943) (lf 1008923977362178134) (lf 115460666966066) (lf 127005338443943)) (node (lf 44535388921869) (lf 954848888547278876) (lf 44535388921869) (lf 44535388921869)) (node (lf 7852679219) (lf 8265123242996786741326) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892722831) (lf 927848735286345744) (lf 7231952416195958210572) (lf 13892722831)) (node (lf 1071961176664260774) (lf 7822239221555506102288) (lf 114362497499206) (lf 1071961176664260774)) (node (lf 118211795902611) (lf 8265069178910537269288) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389615675) (lf 891817738975625228) (lf 8389615675) (lf 8389615675))) (node (node (lf 14295408773) (lf 819747502097350696) (lf 107756703318052) (lf 14295408773)) (node (lf 66524816023577) (lf 1116978477548142616) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675210) (lf 837769591349788726) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260681) (lf 12819185706) (lf 3260681) (lf 3260681))) (node (node (lf 990879889489084556) (lf 981891933633462330) (lf 127554489745446) (lf 990879889489084556)) (node (lf 1630403) (lf 1117009263874179096) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 9150512907644345892928) (lf 942187) (lf 942187)) (node (lf 3244349) (lf 936857586962661446) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1044949469739343952) (lf 1597573)) (node (lf 1564827) (lf 1008913531800387648) (lf 936846584397054000) (lf 1564827)) (node (lf 47833655336967) (lf 9150341751067296202780) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577798375) (lf 963883575726948424) (lf 16577798375) (lf 16577798375))) (node (node (lf 92368641532036) (lf 3342709) (lf 882780298319200264) (lf 92368641532036)) (node (lf 31338833174537) (lf 79169937670160) (lf 114361557975096) (lf 31338833174537)) (node (lf 114912858300559) (lf 7084333443002902364200) (lf 114912858300559) (lf 114912858300559)) (node (lf 13724936103172250566740) (lf 12818571312) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 114908697059469) (lf 107214866432024) (lf 8117504218126684389388) (lf 114908697059469)) (node (lf 12550824083) (lf 9150449830861283524624) (lf 127557442535506) (lf 12550824083)) (node (lf 51132995510293) (lf 8043600166933097791534) (lf 51132995510293) (lf 51132995510293)) (node (lf 1056879) (lf 945837291984273428) (lf 1056879) (lf 1056879))) (node (node (lf 10330428900450345598984) (lf 95662344003630) (lf 1044942872669356068) (lf 10330428900450345598984)) (node (lf 138001260109995) (lf 1116988373152940056) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555702301) (lf 9150512902146787754038) (lf 53332555702301) (lf 53332555702301)) (node (lf 3391773) (lf 778288) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3408207) (lf 16375513183) (lf 1409392645)) (node (lf 6509830161) (lf 10939760712) (lf 120952453562416) (lf 6509830161)) (node (lf 44535120453701) (lf 819740899189112860) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196222757233557544) (lf 123153624596552) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 13624500363) (lf 3383707) (lf 114358336749576) (lf 13624500363)) (node (lf 128105521160329) (lf 8264843985735028801552) (lf 13556596796) (lf 128105521160329)) (node (lf 53331750412305) (lf 837761894768394280) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577781975) (lf 882810539452432392) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 136350381572120) (lf 936830091722719252) (lf 5570207763)) (node (lf 1499191) (lf 79173159321616) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 9150449847353957941294) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056383) (lf 111063492804644) (lf 2056383) (lf 2056383))) (node (node (lf 12550627467) (lf 878304194132918326) (lf 91263492030502) (lf 12550627467)) (node (lf 532543) (lf 105557948629016) (lf 532543) (lf 532543)) (node (lf 121510666338460) (lf 963872580610654266) (lf 121510666338460) (lf 121510666338460)) (node (lf 3326245) (lf 909832140437930040) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617368583) (lf 3473751) (lf 81372987424776) (lf 2617368583)) (node (lf 1315073083908046852) (lf 1008919577168183374) (lf 990906273405468720) (lf 1315073083908046852)) (node (lf 58829979607051) (lf 8265006121918684200988) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040911023) (lf 1008926169741606988) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940485) (lf 878301992559493136) (lf 936825693676011532) (lf 9731940485)) (node (lf 1400973) (lf 7084333429808762830864) (lf 8117477227315245695044) (lf 1400973)) (node (lf 47834460741651) (lf 1008898681950765096) (lf 47834460741651) (lf 47834460741651)) (node (lf 141303956283577) (lf 1099000913752653832) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15944596496389) (lf 89620667269148) (lf 828753594659684388) (lf 15944596496389)) (node (lf 9076653869361651925142) (lf 9150593946049359642640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 95665833738286) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018049) (lf 1004418176765280294) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663780156267462668) (lf 100066497888310) (lf 882796790993616934) (lf 85837127663780156267462668)) (node (lf 96718788228421268288176160) (lf 113254932774936) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 12987084341976450596896) (lf 1116998268757803072) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3227955) (lf 1004413780731969604) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13745036271621) (lf 3473761) (lf 828737101985349640) (lf 13745036271621)) (node (lf 100617059360903) (lf 1008926176385433690) (lf 891813885987225656) (lf 100617059360903)) (node (lf 51132727140421) (lf 1116978477548535836) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577896691) (lf 1008919574550937678) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 981874338628845584) (lf 8560117989505461846028) (lf 13892706439)) (node (lf 35737416622121) (lf 9150404794865009737744) (lf 127556637229126) (lf 35737416622121)) (node (lf 133605361377491) (lf 8265096200508301541416) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315707) (lf 945860934504169484) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677910023) (lf 92369916067880) (lf 120952453464100) (lf 1677910023)) (node (lf 16711622839) (lf 837761893560287256) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 7822284278442500816950) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 1098983323848310826) (lf 3244301) (lf 3244301))) (node (node (lf 270359) (lf 102265521143866) (lf 936842186350526506) (lf 270359)) (node (lf 46734412161093) (lf 1008926169741606936) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 8265105220901695832128) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 13289119814) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 936859779543466058) (lf 90117)) (node (lf 188431) (lf 105564055633984) (lf 7231952432688632627242) (lf 188431)) (node (lf 97926681115941660810297348) (lf 6420223628153316507676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 9150593972437638709312) (lf 7047258181) (lf 7047258181))) (node (node (lf 40134926082057) (lf 3309923) (lf 9127198728) (lf 40134926082057)) (node (lf 8486285992611741450374) (lf 123153624596547) (lf 1044936275599523896) (lf 8486285992611741450374)) (node (lf 100344237589254090412032012) (lf 9150512887853136592924) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577880243) (lf 9150593983432754987092) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175854089) (lf 79173158985744) (lf 7453367388276404027404) (lf 26939175854089)) (node (lf 1369129474381430824) (lf 7600896307069098344464) (lf 8560235117180634153034) (lf 1369129474381430824)) (node (lf 8929188018558074372242) (lf 8265123222106065813544) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926889558077) (lf 1044912086343999500) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12282159251) (lf 954870334661230632) (lf 936849882931986468) (lf 12282159251)) (node (lf 16711622825) (lf 1008898681950502936) (lf 16711622825) (lf 16711622825)) (node (lf 53332555816989) (lf 864791192335286326) (lf 53332555816989) (lf 53332555816989)) (node (lf 3490065) (lf 107764957872176) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1204363) (lf 3457353) (lf 990907379560972370) (lf 1204363)) (node (lf 1826959) (lf 105561438314560) (lf 909828284765110320) (lf 1826959)) (node (lf 98531217785703672605851654) (lf 783712101901647900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 963886874261880904) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885804043) (lf 3506553) (lf 7305793433487435923464) (lf 2885804043)) (node (lf 57727649128485) (lf 1008885487810838544) (lf 134152767569976) (lf 57727649128485)) (node (lf 8781650092566125297862) (lf 9150368779262130241576) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136355885498580) (lf 120959097626716) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 114909770817673) (lf 5100560408) (lf 134149814779916) (lf 114909770817673)) (node (lf 133603213598867) (lf 963849490866438160) (lf 9003056064037875679324) (lf 133603213598867)) (node (lf 134705007206611) (lf 837765193034842158) (lf 134705007206611) (lf 134705007206611)) (node (lf 974959) (lf 12818186276) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 927848737299611694) (lf 990902974870536228) (lf 3959660571)) (node (lf 1126004372998078618) (lf 927841584031383576) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725718491165) (lf 1008906380411404342) (lf 68725718491165) (lf 68725718491165)) (node (lf 3359007) (lf 134153237332016) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3211601) (lf 630578717038575624) (lf 4630814725)) (node (lf 12953329809) (lf 116561319460940) (lf 13153894448) (lf 12953329809)) (node (lf 57729259986953) (lf 837755297698627612) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960491) (lf 1008919572671742028) (lf 7449960491) (lf 7449960491))) (node (node (lf 42333143932939) (lf 107215269134371) (lf 120955406614536) (lf 42333143932939)) (node (lf 1044936279962468488) (lf 6862945479326081286160) (lf 14093533244) (lf 1044936279962468488)) (node (lf 12396644407632502292552) (lf 864783492264230952) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 70926621122665) (lf 936823495659749384) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013707411) (lf 878294296783290396) (lf 108861583835156) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 9150512881256066826256) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248672278) (lf 963865983540854830) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1958079) (lf 122609640030244) (lf 1958079) (lf 1958079))) (node (node (lf 33537051025429) (lf 107214598111286) (lf 990883183661023270) (lf 33537051025429)) (node (lf 1564859) (lf 981890277923356696) (lf 1564859) (lf 1564859)) (node (lf 778327) (lf 8265096210403906191418) (lf 778327) (lf 778327)) (node (lf 3195179) (lf 990896933730746424) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10134560903) (lf 3440987) (lf 74770817515528) (lf 10134560903)) (node (lf 1368103) (lf 963886881576763476) (lf 15570108464) (lf 1368103)) (node (lf 120410416439435) (lf 954848888547246108) (lf 120410416439435) (lf 120410416439435)) (node (lf 1908945) (lf 136347764326476) (lf 1908945) (lf 1908945))) (node (node (lf 1140973575) (lf 864780748316999696) (lf 76969840869388) (lf 1140973575)) (node (lf 61026184060967) (lf 8264925050528321617936) (lf 115461874925636) (lf 61026184060967)) (node (lf 102158438020456222141603906) (lf 963862685006004264) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153058410315284664) (lf 122604942032908) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182981046450943836164) (lf 1008895937198424092) (lf 1044926379994693668) (lf 10182981046450943836164)) (node (lf 35737953558553) (lf 819740897712504856) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439179) (lf 8265105211006091182126) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 93464864096298) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 878307492936286266) (lf 990883183661121574) (lf 88521223348365)) (node (lf 1153027620231119008) (lf 8322121752) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1153045214564941984) (lf 981890277923455040) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424567) (lf 1004418178778546244) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3195205) (lf 14966931530) (lf 155655)) (node (lf 1319067) (lf 927848738507571264) (lf 945849385739583530) (lf 1319067)) (node (lf 116561454579844) (lf 756690504137375772) (lf 116561454579844) (lf 116561454579844)) (node (lf 6778560549) (lf 116553870311496) (lf 6778560549) (lf 6778560549))) (node (node (lf 92918464454791) (lf 3309929) (lf 828737102253850632) (lf 92918464454791)) (node (lf 26940786663461) (lf 702640708586242064) (lf 107764488110136) (lf 26940786663461)) (node (lf 44535523139655) (lf 954848891231698972) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224480056519836713138) (lf 1008923972597448790) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398541) (lf 89620666875928) (lf 7453376395475658784780) (lf 44533509398541)) (node (lf 11289668611578869858322) (lf 864770298124697616) (lf 8560280153176907939914) (lf 11289668611578869858322)) (node (lf 51132995625029) (lf 1008898683830009896) (lf 51132995625029) (lf 51132995625029)) (node (lf 14020102025499227619388) (lf 860280997248581652) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14429905047) (lf 1116985077504344104) (lf 111055640952868) (lf 14429905047)) (node (lf 33539064487963) (lf 864786790262095896) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725718605901) (lf 1008906378532159542) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293461) (lf 108858027065392) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3260747) (lf 14765514844) (lf 1597587)) (node (lf 2214830097) (lf 113262784528456) (lf 1044936275599491120) (lf 2214830097)) (node (lf 118211393151111) (lf 8043564128240474112028) (lf 118211393151111) (lf 118211393151111)) (node (lf 1908841) (lf 116556554731592) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3375485) (lf 8117450172732132589576) (lf 10403029131)) (node (lf 31339370061833) (lf 6715317483540607893520) (lf 13153894460) (lf 31339370061833)) (node (lf 8781650092016033906830) (lf 819747496258879528) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 860268901815189512) (lf 7986667575) (lf 7986667575))) (node (node (lf 936836693155233932) (lf 113260637044760) (lf 828743699055116308) (lf 936836693155233932)) (node (lf 16443138197) (lf 79173159288848) (lf 16443138197) (lf 16443138197)) (node (lf 134704470319253) (lf 9150422825756193669166) (lf 134704470319253) (lf 134704470319253)) (node (lf 2105591) (lf 122607492284452) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 1008901984982138926) (lf 14764703780) (lf 6107389979)) (node (lf 68723839311931) (lf 864793387331960856) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890977949) (lf 8265006138411358617658) (lf 123709890977949) (lf 123709890977949)) (node (lf 3490079) (lf 1004413779524010034) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3227987) (lf 7674476113383164837896) (lf 10000375941)) (node (lf 303139) (lf 123158389325900) (lf 936857579513495600) (lf 303139)) (node (lf 57729796874249) (lf 8264979100320919928860) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960527) (lf 981901273039798348) (lf 7449960527) (lf 7449960527))) (node (node (lf 9887580933094851559428) (lf 734172510832263184) (lf 7231790286609372577804) (lf 9887580933094851559428)) (node (lf 10994736881380318601250) (lf 7600815242275805528080) (lf 1044956066809086012) (lf 10994736881380318601250)) (node (lf 123709085573265) (lf 8265006128515753967656) (lf 123709085573265) (lf 123709085573265)) (node (lf 13872528070710259515448) (lf 9127321608) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013756563) (lf 819744752848519196) (lf 115458653700116) (lf 12013756563)) (node (lf 101717107957911) (lf 8265096187314162008080) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 95665833705518) (lf 135804116066455) (lf 135804116066455)) (node (lf 8658067553) (lf 120959097602084) (lf 8658067553) (lf 8658067553))) (node (node (lf 51129237020685) (lf 954870335600754742) (lf 8117369124431514189862) (lf 51129237020685)) (node (lf 35738222010417) (lf 5100863512) (lf 35738222010417) (lf 35738222010417)) (node (lf 1827031) (lf 1008908579434659898) (lf 1827031) (lf 1827031)) (node (lf 3457327) (lf 107758515421244) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355835527) (lf 3178845) (lf 6789149491433807593480) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 1117009268907638868) (lf 107764085456946) (lf 88859811120682653817520134)) (node (lf 119860392116362) (lf 1116978477548503068) (lf 119860392116362) (lf 119860392116362)) (node (lf 1990771) (lf 8043744299713359953998) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 89619861962768) (lf 990868890009862156) (lf 9731956875)) (node (lf 91277957943849737030778894) (lf 7084369458605781860368) (lf 8560280149878373056580) (lf 91277957943849737030778894)) (node (lf 102158438020456222074355730) (lf 92367298854952) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2056315) (lf 860288693293219852) (lf 2056315) (lf 2056315))) (node (node (lf 14295408787) (lf 89620667662364) (lf 97859890708516) (lf 14295408787)) (node (lf 66524279136281) (lf 85767007469592) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139035) (lf 1008901982364893230) (lf 138003542139035) (lf 138003542139035)) (node (lf 3293443) (lf 936853737262678058) (lf 3293443) (lf 3293443))) (node (node (lf 720662262378037388) (lf 927848738104918074) (lf 8117477210822571278374) (lf 720662262378037388)) (node (lf 614467) (lf 1117005965339246616) (lf 614467) (lf 614467)) (node (lf 876645) (lf 7896134310629814681664) (lf 876645) (lf 876645)) (node (lf 3391803) (lf 990899676537126980) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 13960208464) (lf 1138821)) (node (lf 1826977) (lf 981890282822516800) (lf 127554758180906) (lf 1826977)) (node (lf 56630151028807) (lf 7895963154052764991516) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449927751) (lf 136347495530568) (lf 7449927751) (lf 7449927751))) (node (node (lf 756683911430455428) (lf 3178869) (lf 101164197019656) (lf 756683911430455428)) (node (lf 31339370061863) (lf 837748699420622864) (lf 8560181064089500958776) (lf 31339370061863)) (node (lf 100949364644900102929432590) (lf 9150593952646429409308) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727597867093) (lf 105012756471820) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849072140) (lf 100066497314840) (lf 8117477196528920117260) (lf 82209907429036952849072140)) (node (lf 12550856883) (lf 7896071233846752313360) (lf 134154378182736) (lf 12550856883)) (node (lf 46734814781461) (lf 819750794525327406) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020102025498824769596) (lf 882786897200971796) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10330320810210796666888) (lf 864786796906020910) (lf 909834881834975268) (lf 10330320810210796666888)) (node (lf 94905178124558541550600218) (lf 954858784151683096) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057749) (lf 1008906378532192310) (lf 68725987057749) (lf 68725987057749)) (node (lf 3490073) (lf 115461539381296) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3440973) (lf 15570108511) (lf 1409359877)) (node (lf 4362346521) (lf 123156241842248) (lf 111055640952880) (lf 4362346521)) (node (lf 1035941177349128326) (lf 6863008536317934354460) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196222757368004648) (lf 1008926169741606984) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624270987) (lf 3506557) (lf 8560181037701221892104) (lf 13624270987)) (node (lf 101716168335497) (lf 702640711807500304) (lf 13288128572) (lf 101716168335497)) (node (lf 44535523155985) (lf 819747499480105000) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712130743) (lf 860285394489851912) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 117660831105048) (lf 1098959680723877908) (lf 1543675923)) (node (lf 134152768077972) (lf 981863889644388368) (lf 134152768077972) (lf 134152768077972)) (node (lf 134704470204565) (lf 7600923345159537033262) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056439) (lf 107758515421220) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 95668451377198) (lf 8117333095634495160358) (lf 14698127515)) (node (lf 1423205656064114716) (lf 1008908577555300376) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1008927827197329564) (lf 927843783054786618) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3227941) (lf 990896933328093234) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3424597) (lf 666607515668217864) (lf 1105927)) (node (lf 1368227) (lf 954876383787122766) (lf 13556596784) (lf 1368227)) (node (lf 50033081294923) (lf 7600923335263932383260) (lf 50033081294923) (lf 50033081294923)) (node (lf 1958095) (lf 981902372551442508) (lf 1958095) (lf 1958095))) (node (node (lf 9887797112474236461060) (lf 783715955024183312) (lf 76969840771084) (lf 9887797112474236461060)) (node (lf 11745452171) (lf 9150341744470226436112) (lf 7674755369545411149892) (lf 11745452171)) (node (lf 1728595) (lf 927833887450136616) (lf 1728595) (lf 1728595)) (node (lf 136905775554793) (lf 990866691188293640) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1220629) (lf 878307490923020316) (lf 8560280123490093989908) (lf 1220629)) (node (lf 135801968418983) (lf 8265123208911926280208) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 981880382318805038) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8657838145) (lf 134153237332004) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127537679366701088780) (lf 1008913531129298998) (lf 7674674288259443916838) (lf 85837127537679366701088780)) (node (lf 96716463925156082222497824) (lf 123151745351704) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 12986944728738600452128) (lf 963875879145504832) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244337) (lf 134153237332028) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 765686706665242632) (lf 7305658333200028598407)) (node (lf 100616656707719) (lf 1117010368419266646) (lf 120958225186866) (lf 100616656707719)) (node (lf 51132458688581) (lf 963856087936237596) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255332435) (lf 9150566958536455831630) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745222795) (lf 954852740864573456) (lf 7453313345080875483148) (lf 11745222795)) (node (lf 1071961176664260750) (lf 7896026197850478526480) (lf 8560226107782356140102) (lf 1071961176664260750)) (node (lf 133605361361107) (lf 9150512894450206359592) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255266907) (lf 891789698409218060) (lf 8255266907) (lf 8255266907))) (node (node (lf 954848892909928580) (lf 837761900606865448) (lf 111055640854564) (lf 954848892909928580)) (node (lf 66524279021593) (lf 85770228695064) (lf 66524279021593) (lf 66524279021593)) (node (lf 8191345281055680184474) (lf 864791188845625398) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293449) (lf 11409285162) (lf 3293449) (lf 3293449))) (node (node (lf 990878240020267148) (lf 1008908582051905594) (lf 801734195516145706) (lf 990878240020267148)) (node (lf 1663171) (lf 116556554731544) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 927847084676726848) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277117) (lf 936857580520210502) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 1098992671106433104) (lf 1138823)) (node (lf 1826971) (lf 1116998271643877440) (lf 11945787440) (lf 1826971)) (node (lf 56629748359175) (lf 756690507627036700) (lf 56629748359175) (lf 56629748359175)) (node (lf 15638257863) (lf 981897974504865864) (lf 15638257863) (lf 15638257863))) (node (node (lf 1138699) (lf 3252619) (lf 936823494652952584) (lf 1138699)) (node (lf 57728185999399) (lf 927820693310210064) (lf 8560226100085774745656) (lf 57728185999399)) (node (lf 131405532717255) (lf 783718698971414568) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905641320661) (lf 12818571324) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 114908697059465) (lf 105564055535640) (lf 8560226075896518934540) (lf 114908697059465)) (node (lf 16308986035) (lf 864770301614358544) (lf 134154512400466) (lf 16308986035)) (node (lf 64327672045589) (lf 8264961095818015064110) (lf 64327672045589) (lf 64327672045589)) (node (lf 1056863) (lf 12819005460) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345582600) (lf 107214061240366) (lf 1098986069003108388) (lf 10330428900450345582600)) (node (lf 138001260109979) (lf 95665833492504) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057693) (lf 8265105215404137693238) (lf 68725987057693) (lf 68725987057693)) (node (lf 3440925) (lf 1826864) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3440975) (lf 16376389748) (lf 2483134469)) (node (lf 6510092321) (lf 13087244360) (lf 127550328635440) (lf 6510092321)) (node (lf 57729259987013) (lf 8264961085922410414108) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016103) (lf 136347764326472) (lf 16712016103) (lf 16712016103))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 8117504215927661133832) (lf 7453250302387237781643)) (node (lf 101166412513416) (lf 9150287701274697891856) (lf 990902974870536252) (lf 101166412513416)) (node (lf 53331750395977) (lf 7822257249148155150376) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 1004410478170505224) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422773267) (lf 136352529055768) (lf 9932603412) (lf 3422773267)) (node (lf 31339772796967) (lf 7822347307946563190800) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098995421161226388) (lf 864786794288775214) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023663) (lf 122609103093796) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 864791188308672547) (lf 882796790993518630) (lf 14698111115)) (node (lf 516155) (lf 105558217064472) (lf 516155) (lf 516155)) (node (lf 123160135106716) (lf 1008908577555447866) (lf 123160135106716) (lf 123160135106716)) (node (lf 3162407) (lf 936853738202202168) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764852231) (lf 3490135) (lf 8117233999950018412552) (lf 4764852231)) (node (lf 1315106069458231330) (lf 1008919579315667022) (lf 1044949469739221040) (lf 1315106069458231330)) (node (lf 99739700883462732043010058) (lf 9150449837458353291292) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040714415) (lf 1117012562409111628) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537279629) (lf 837748699420712976) (lf 9395535884) (lf 10537279629)) (node (lf 1392780) (lf 783705504831881232) (lf 114362363281476) (lf 1392780)) (node (lf 63228026200147) (lf 1116985074618269736) (lf 63228026200147) (lf 63228026200147)) (node (lf 136905641238713) (lf 860268902083624972) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 46731190542357) (lf 927831143905607708) (lf 91263491948580) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 1008885489690476560) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961290) (lf 8043708253324154880046) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105569) (lf 12819152934) (lf 2105569) (lf 2105569))) (node (node (lf 85837127663781805736230924) (lf 107214598537270) (lf 891803990382575654) (lf 85837127663781805736230924)) (node (lf 96718788228421268019740704) (lf 116553870311448) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 141302345474257) (lf 105561438355520) (lf 141302345474257) (lf 141302345474257)) (node (lf 3277107) (lf 936856481008582724) (lf 3277107) (lf 3277107)))) (node (node (node (lf 40133852209157) (lf 3490145) (lf 74770817613832) (lf 40133852209157)) (node (lf 127005875364007) (lf 119857707188314) (lf 909828284765143096) (lf 127005875364007)) (node (lf 44535388872717) (lf 85770229088284) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846332147) (lf 1117005965608026190) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968591) (lf 1008895936393117712) (lf 882782497342455820) (lf 13892968591)) (node (lf 26941189333009) (lf 819734305340571664) (lf 7748569370736682729546) (lf 26941189333009)) (node (lf 120410953375891) (lf 9150539916047970631720) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846119099) (lf 12818939916) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691192343) (lf 107213658587176) (lf 127550328537124) (lf 3691192343)) (node (lf 106115288719529) (lf 864783491727163416) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810525) (lf 7896071254737473241142) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 97862910623792) (lf 3293453) (lf 3293453))) (node (node (lf 778273) (lf 107214866972730) (lf 11408900138) (lf 778273)) (node (lf 55531042086981) (lf 1117012562409111576) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990851) (lf 9150548936441364922432) (lf 1990851) (lf 1990851)) (node (lf 3375425) (lf 13288333382) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 1004418179181199434) (lf 155653)) (node (lf 778263) (lf 105558217089088) (lf 8117396148228301717546) (lf 778263)) (node (lf 97926681115943859833552900) (lf 6715371533333206204444) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 1008911877969543232) (lf 7047258149) (lf 7047258149))) (node (node (lf 79790579942186610048679940) (lf 3342691) (lf 990866690986606600) (lf 79790579942186610048679940)) (node (lf 8486322021408760414342) (lf 123158389555296) (lf 7305793459875714990136) (lf 8486322021408760414342)) (node (lf 12249052440094493458444) (lf 927827293467426844) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16846315731) (lf 1008922873085821012) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361898505) (lf 89619862355984) (lf 7674728317161321299980) (lf 44531361898505)) (node (lf 1369121227842846736) (lf 8264979093723850162192) (lf 120959835799626) (lf 1369121227842846736)) (node (lf 8929206032956583854226) (lf 9150566937645734903848) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 70926889361469) (lf 1098983321835044876) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14429642899) (lf 963862690173468712) (lf 12348489764) (lf 14429642899)) (node (lf 1116998273120780456) (lf 1116985074618007576) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 51133398294605) (lf 100060658991158) (lf 51133398294605) (lf 51133398294605)) (node (lf 3178773) (lf 107758515421232) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3162443) (lf 1004423677276291154) (lf 1335435)) (node (lf 8191210140627507527822) (lf 107215269625920) (lf 936849882931986480) (lf 8191210140627507527822)) (node (lf 98531217821732469624815622) (lf 783712102170083356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 981901273039798344) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033287691) (lf 3539321) (lf 7674728314962298044424) (lf 5033287691)) (node (lf 31338833158153) (lf 1116971880478343184) (lf 891820483057057852) (lf 31338833158153)) (node (lf 8191291231262545068174) (lf 783718702461075496) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023543) (lf 127556167467103) (lf 2023543) (lf 2023543))) (node (node (lf 720655664502898824) (lf 10939367448) (lf 8560280119092047478796) (lf 720655664502898824)) (node (lf 8929061901273685835922) (lf 981863889644355600) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785941) (lf 837765193303277614) (lf 121510330785941) (lf 121510330785941)) (node (lf 974943) (lf 6375735332) (lf 974943) (lf 974943))) (node (node (lf 6107144219) (lf 954858789453594670) (lf 13959299108) (lf 6107144219)) (node (lf 1126004372998013082) (lf 1008906378532012056) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 105180088500219139439820828) (lf 864793387868880954) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3408159) (lf 860288695843356722) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3244369) (lf 6789032397843495747592) (lf 9463472261)) (node (lf 15100813457) (lf 117660831105100) (lf 990899676335603760) (lf 15100813457)) (node (lf 57729796874309) (lf 7600896313666168111132) (lf 57729796874309) (lf 57729796874309)) (node (lf 8255266859) (lf 1117005965339246668) (lf 8255266859) (lf 8255266859))) (node (node (lf 15944059559941) (lf 13086818339) (lf 127552476479496) (lf 15944059559941)) (node (lf 127555698237576) (lf 7084306408210998558736) (lf 14764703804) (lf 127555698237576)) (node (lf 12396644407632502259728) (lf 864783492532666408) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 66528306077753) (lf 945860934235734024) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161191059) (lf 783715955829489692) (lf 111060607123476) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 927820696397660176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248573974) (lf 981880382318772270) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445859000902036996286) (lf 1564708) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569883) (lf 107214598144054) (lf 1044926379994775590) (lf 51131384569883)) (node (lf 1564855) (lf 1008911876090232856) (lf 1564855) (lf 1564855)) (node (lf 778319) (lf 8265105217603160948794) (lf 778319) (lf 778319)) (node (lf 3244331) (lf 1044940129259290680) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208302727) (lf 3473755) (lf 936823494652755976) (lf 11208302727)) (node (lf 30239724216359) (lf 981901280086278228) (lf 16375513136) (lf 30239724216359)) (node (lf 119860593516738) (lf 963856087936204828) (lf 119860593516738) (lf 119860593516738)) (node (lf 2105553) (lf 7896161339924160348238) (lf 2105553) (lf 2105553))) (node (node (lf 3154255887) (lf 878307490117713936) (lf 882782497342357516) (lf 3154255887)) (node (lf 25841409253391) (lf 9150368766067990708240) (lf 120959433146436) (lf 25841409253391)) (node (lf 102157552558725185994768402) (lf 981877083783921704) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1121531563521933496) (lf 860280996711710732) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10182981046451145187332) (lf 1008892084880957468) (lf 93461709930532) (lf 10182981046451145187332)) (node (lf 66524816023607) (lf 837755296490422296) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139091) (lf 9150548926545760272430) (lf 138003542139091) (lf 138003542139091)) (node (lf 3219847) (lf 882810541734133802) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682645) (lf 102265520717882) (lf 107763280150566) (lf 121506840682645)) (node (lf 1597507) (lf 963883575726948376) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005126304) (lf 1008911876090331200) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506487) (lf 13154902084) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 1004423676739420234) (lf 155659)) (node (lf 1319063) (lf 954868685058244672) (lf 107763548586026) (lf 1319063)) (node (lf 116561454579844) (lf 756690504405811228) (lf 116561454579844) (lf 116561454579844)) (node (lf 1892455) (lf 117653516157000) (lf 1892455) (lf 1892455))) (node (node (lf 92918464454789) (lf 3342697) (lf 7231952413996934955016) (lf 92918464454789)) (node (lf 31338833174565) (lf 756683904919994384) (lf 8560172056890246201400) (lf 31338833174565)) (node (lf 61028197556295) (lf 8265105201110486532124) (lf 61028197556295) (lf 61028197556295)) (node (lf 2007157) (lf 9150593986731289870426) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398537) (lf 107212852920344) (lf 108861046964236) (lf 44533509398537)) (node (lf 11289920815357227327522) (lf 864770298393133072) (lf 115462680232016) (lf 11289920815357227327522)) (node (lf 64327672045651) (lf 1116985074887098408) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852675792889672658288700) (lf 105013292957716) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 963870385950048390) (lf 92369916493864) (lf 114354578489380) (lf 963870385950048390)) (node (lf 33539064422427) (lf 95662343831576) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398229021) (lf 1116992771199664182) (lf 51133398229021) (lf 51133398229021)) (node (lf 3326229) (lf 111057050353712) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 14764728412) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 116561319460936) (lf 1098979471933243440) (lf 4362346525)) (node (lf 127007486173319) (lf 8264925057125391384604) (lf 127007486173319) (lf 127007486173319)) (node (lf 66527500738633) (lf 981902372551442504) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476770955) (lf 3391869) (lf 8560172030501967134728) (lf 11476770955)) (node (lf 57728186064937) (lf 6862891436130552741904) (lf 990899676335603772) (lf 57728186064937)) (node (lf 1712209) (lf 7896026211044618059816) (lf 1712209) (lf 1712209)) (node (lf 16712130803) (lf 105012487553032) (lf 16712130803) (lf 16712130803))) (node (node (lf 936836693155233928) (lf 113262784528408) (lf 882786895388868628) (lf 936836693155233928)) (node (lf 16443187349) (lf 927820693310636048) (lf 16443187349) (lf 16443187349)) (node (lf 134705007206597) (lf 837765196524503086) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105583) (lf 12818284580) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 1008913530592428078) (lf 15570108452) (lf 10537361555)) (node (lf 68723570860061) (lf 102259413696536) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733455517) (lf 9150449853951027707962) (lf 121510733455517) (lf 121510733455517)) (node (lf 3522847) (lf 12819251250) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3277139) (lf 76974940848136) (lf 13221601413)) (node (lf 319523) (lf 136352529055820) (lf 13288128560) (lf 319523)) (node (lf 12101424440460528091144) (lf 9150422815860589019164) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7449927759) (lf 1008922871206674508) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887797105876965343236) (lf 878287698908119056) (lf 7674512144379207122956) (lf 9887797105876965343236)) (node (lf 10994736874783047434250) (lf 7822176171160722800656) (lf 7674737355146901635140) (lf 10994736874783047434250)) (node (lf 14027448465) (lf 9150449844055423057960) (lf 14027448465) (lf 14027448465)) (node (lf 13872496543863466164280) (lf 12818907144) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14161240211) (lf 878301993364799516) (lf 120956211920916) (lf 14161240211)) (node (lf 135802102669491) (lf 9150539902853831098384) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553951430) (lf 927837185985052718) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658067521) (lf 120952655151140) (lf 8658067521) (lf 8658067521))) (node (node (lf 51131384569877) (lf 963877534855512118) (lf 828753594928267302) (lf 51131384569877)) (node (lf 35738221944865) (lf 113254932742168) (lf 35738221944865) (lf 35738221944865)) (node (lf 1827023) (lf 105558217130048) (lf 1827023) (lf 1827023)) (node (lf 3522863) (lf 1564732) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208417415) (lf 3293533) (lf 747672308961034248) (lf 11208417415)) (node (lf 100617059377319) (lf 116561319788628) (lf 108863597101106) (lf 100617059377319)) (node (lf 44535388921925) (lf 85770229055516) (lf 44535388921925) (lf 44535388921925)) (node (lf 8255348851) (lf 8265105228598277226574) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956871) (lf 107212048007184) (lf 97865930522636) (lf 9731956871)) (node (lf 96218744414351) (lf 819734301850910736) (lf 9003056050843736145988) (lf 96218744414351)) (node (lf 120410953392339) (lf 7822347321140702724136) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389615723) (lf 882810539720867852) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537312389) (lf 107212853706780) (lf 101158828245028) (lf 10537312389)) (node (lf 35737953443865) (lf 954848888546885656) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003407855819) (lf 1116988373421981742) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326211) (lf 936842187357421610) (lf 3326211) (lf 3326211))) (node (node (lf 8117288054694580748428) (lf 954865386523361338) (lf 114360350015526) (lf 8117288054694580748428)) (node (lf 680003) (lf 113258019799064) (lf 680003) (lf 680003)) (node (lf 942181) (lf 8043708263219759530048) (lf 942181) (lf 942181)) (node (lf 3506491) (lf 1044942878508122180) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 13959422032) (lf 1204357)) (node (lf 1269911) (lf 981891934036115520) (lf 97860561813552) (lf 1269911)) (node (lf 43435608825863) (lf 8043537106642709839900) (lf 43435608825863) (lf 43435608825863)) (node (lf 6912794663) (lf 8322121800) (lf 6912794663) (lf 6912794663))) (node (node (lf 92368171745412) (lf 3277173) (lf 8560117987306438590472) (lf 92368171745412)) (node (lf 26940786663433) (lf 864770297587499024) (lf 7674755362948341383224) (lf 26940786663433)) (node (lf 114912858300615) (lf 1008892086760243228) (lf 114912858300615) (lf 114912858300615)) (node (lf 13724918087124272316500) (lf 14965792804) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 82209907429036952849072136) (lf 107214597963800) (lf 8560199054298754662412) (lf 82209907429036952849072136)) (node (lf 12282388627) (lf 8043645186436697161744) (lf 8560280156475442823248) (lf 12282388627)) (node (lf 64327135158293) (lf 819750794793762862) (lf 64327135158293) (lf 64327135158293)) (node (lf 1056891) (lf 891817739512496148) (lf 1056891) (lf 1056891))) (node (node (lf 10330428900450345598996) (lf 878307492130979886) (lf 936856480001851428) (lf 10330428900450345598996)) (node (lf 94905178124557991190806554) (lf 981880382318559256) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555767837) (lf 1116992771199696950) (lf 53332555767837) (lf 53332555767837)) (node (lf 3522841) (lf 115455096930352) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 15571083368) (lf 2483101701)) (node (lf 6509830169) (lf 123158389325896) (lf 114354578489392) (lf 6509830169)) (node (lf 1035945575395639430) (lf 7084369465202851627036) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282128667113555558440) (lf 119855089664072) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476885643) (lf 3539325) (lf 7674755336560062316552) (lf 11476885643)) (node (lf 128105521160359) (lf 7600761199080276983824) (lf 1044943972181000252) (lf 128105521160359)) (node (lf 53331750412361) (lf 7084387486198430908456) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880279) (lf 860288693024784392) (lf 16577880279) (lf 16577880279))) (node (node (lf 1812111379) (lf 123156241842200) (lf 97866467393556) (lf 1812111379)) (node (lf 16376021140) (lf 1008885487811264528) (lf 16376021140) (lf 16376021140)) (node (lf 1098999269653364932) (lf 7822284274044454305838) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056431) (lf 122608700391460) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 107214061666350) (lf 801731996492890150) (lf 12550627475)) (node (lf 1423205656265465884) (lf 1116994970222805016) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1008927827197329564) (lf 1008908577555415098) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3260709) (lf 882810542673657912) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 7231790284410349322248) (lf 2617319431)) (node (lf 1400995) (lf 963883580894396494) (lf 990902974870536240) (lf 1400995)) (node (lf 58829174317131) (lf 7822284264148849655836) (lf 58829174317131) (lf 58829174317131)) (node (lf 1958063) (lf 1008923970718318668) (lf 1958063) (lf 1958063))) (node (node (lf 9731940491) (lf 878297594512916496) (lf 882782497342259212) (lf 9731940491)) (node (lf 12550758539) (lf 756683910557270032) (lf 7748542345840383574084) (lf 12550758539)) (node (lf 50033618231379) (lf 954855485617012776) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775554745) (lf 1044940126038065160) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15944596496403) (lf 89620667236380) (lf 9003056024455457079316) (lf 15944596496403)) (node (lf 7010591510958326464662) (lf 9150566924451595370512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1008901980485681198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105593) (lf 134155384815652) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736280084) (lf 1116992774085738550) (lf 101166210285606) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241712) (lf 136347495497752) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 12987084341976450695200) (lf 981890277923422272) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3309873) (lf 891820491177246788) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3408225) (lf 93467615510536) (lf 1122313)) (node (lf 127005875314855) (lf 117658683932758) (lf 127555295051826) (lf 127005875314855)) (node (lf 42336231399437) (lf 981870486714155036) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255332403) (lf 981897976786665550) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706443) (lf 954870333050617872) (lf 7674674273965792755724) (lf 13892706443)) (node (lf 1071961176664227982) (lf 8043600150440423374864) (lf 115462009143366) (lf 1071961176664227982)) (node (lf 120410819158163) (lf 927833890537193512) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255135803) (lf 909832137485139980) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 864783498371137576) (lf 114354578391076) (lf 1237015)) (node (lf 12953526455) (lf 783718697226534936) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675162) (lf 864791189114060854) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326217) (lf 990896932791222314) (lf 3326217) (lf 3326217))) (node (node (lf 990879889489035404) (lf 1008913531397734458) (lf 828755793683021866) (lf 990879889489035404)) (node (lf 1728707) (lf 1008923970718318616) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 8265096213702441074752) (lf 1990887) (lf 1990887)) (node (lf 3309885) (lf 945864786217418822) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 14094426194) (lf 1204359)) (node (lf 1237135) (lf 1116999922857476160) (lf 101159096746032) (lf 1237135)) (node (lf 47834057990151) (lf 6715398554930970476572) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 1008919572671742024) (lf 15638257831) (lf 15638257831))) (node (node (lf 1812045835) (lf 3375481) (lf 9127297032) (lf 1812045835)) (node (lf 57727112241161) (lf 954842291477086224) (lf 115461069619256) (lf 57727112241161)) (node (lf 113813078204559) (lf 783718699239850024) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114419) (lf 107764958093380) (lf 16712114419) (lf 16712114419))) (node (node (lf 88520417976457) (lf 107215269134360) (lf 115458116829196) (lf 88520417976457)) (node (lf 16308920467) (lf 79169938063376) (lf 127558113624156) (lf 16308920467)) (node (lf 64327135043605) (lf 9150404811357684154414) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007735) (lf 9932890132) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 95668450983982) (lf 13288128548) (lf 1269787)) (node (lf 138001260044443) (lf 864791188308672536) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718556749) (lf 963870384137617462) (lf 68725718556749) (lf 68725718556749)) (node (lf 3473693) (lf 120952655151152) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 1098999268176199772) (lf 4630618117)) (node (lf 10805813393) (lf 113260637044812) (lf 891820483057057840) (lf 10805813393)) (node (lf 40136939708425) (lf 9150404801462079504412) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257833) (lf 954876376337989708) (lf 15638257833) (lf 15638257833))) (node (node (lf 1155085) (lf 3473791) (lf 8560226073697495678984) (lf 1155085)) (node (lf 127555698237606) (lf 702640715028725776) (lf 13959299132) (lf 127555698237606)) (node (lf 44535388905489) (lf 8264979106917989695528) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577650871) (lf 891817738707189768) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 10939760664) (lf 107762072190996) (lf 5570453523)) (node (lf 30239992635415) (lf 7896134284241535614992) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 95662612480046) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023647) (lf 114355585286180) (lf 2023647) (lf 2023647))) (node (node (lf 14698373275) (lf 864791194952532022) (lf 909818389160394790) (lf 14698373275)) (node (lf 516151) (lf 927847081589604376) (lf 516151) (lf 516151)) (node (lf 1826911) (lf 1116994970222952506) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 12819300408) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764917767) (lf 3539287) (lf 747672307484622856) (lf 4764917767)) (node (lf 10773348921001831055364) (lf 1117005970372755534) (lf 14093533232) (lf 10773348921001831055364)) (node (lf 99740291179273090748661770) (lf 864776898684125212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1958121) (lf 119855089664076) (lf 1958121) (lf 1958121))) (node (node (lf 10537246853) (lf 837759150552727568) (lf 6789149493632830849036) (lf 10537246853)) (node (lf 1433647) (lf 783705505100316688) (lf 8117504248913009967172) (lf 1433647)) (node (lf 50033483997203) (lf 92367298822184) (lf 50033483997203) (lf 50033483997203)) (node (lf 141303956185273) (lf 666609717040283660) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182728842672787832836) (lf 927848736091652124) (lf 936839987327189028) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 1116971880747565072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104575551798932480008470554) (lf 8265069182209072152622) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105537) (lf 11140849702) (lf 2105537) (lf 2105537))) (node (node (lf 86322065875085) (lf 864793387331960867) (lf 909818389160493094) (lf 86322065875085)) (node (lf 106115624272032) (lf 119852807847960) (lf 106115624272032) (lf 106115624272032)) (node (lf 123709890896033) (lf 927847081589702720) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309875) (lf 1004417079266902084) (lf 3309875) (lf 3309875)))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 882780298319101960) (lf 22541666230281)) (node (lf 127005875298439) (lf 1117015863829921888) (lf 936849882932019256) (lf 127005875298439)) (node (lf 51132727140365) (lf 7896134290838605381660) (lf 51132727140365) (lf 51132727140365)) (node (lf 16443662547) (lf 8265105231896812109908) (lf 16443662547) (lf 16443662547))) (node (node (lf 7600842263877932630150) (lf 1008913528579162128) (lf 936825693676208140) (lf 7600842263877932630150)) (node (lf 35737416622097) (lf 7084387473004291375120) (lf 114362765934666) (lf 35737416622097)) (node (lf 133605092909203) (lf 954855488301465640) (lf 133605092909203) (lf 133605092909203)) (node (lf 138004951417018) (lf 9396019212) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 5838675991) (lf 92369916100648) (lf 11945787428) (lf 5838675991)) (node (lf 136901614297257) (lf 92363808899096) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555817045) (lf 8043645207327418089526) (lf 53332555817045) (lf 53332555817045)) (node (lf 3326221) (lf 105015708942384) (lf 3326221) (lf 3326221))) (node (node (lf 221207) (lf 105564055601216) (lf 801734196187250730) (lf 221207)) (node (lf 97926681115943860034904130) (lf 1117015860944044056) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990819) (lf 963875881695756352) (lf 1990819) (lf 1990819)) (node (lf 3408193) (lf 14966898758) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 13557555274) (lf 286725)) (node (lf 516111) (lf 107215269232704) (lf 882798990016872490) (lf 516111)) (node (lf 14228693186) (lf 6862945485923151052828) (lf 14228693186) (lf 14228693186)) (node (lf 7852564549) (lf 1116998269026631744) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760605864921497911300) (lf 3178857) (lf 1044909887320358920) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 136350381604984) (lf 7453367412465659838520) (lf 8486322024707295297670)) (node (lf 12249052440094493409292) (lf 8043735265026314502172) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16846315699) (lf 8265123247394833252438) (lf 16846315699) (lf 16846315699))) (node (node (lf 26939175837705) (lf 79173159247888) (lf 107761535320076) (lf 26939175837705)) (node (lf 1369129474381381648) (lf 9150422809263519252496) (lf 127556905664586) (lf 1369129474381381648)) (node (lf 8929206034056095482002) (lf 981877086065737768) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329235005) (lf 105013292859412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159239) (lf 981877088682983464) (lf 1044936275599491108) (lf 12282159239)) (node (lf 1531963) (lf 92367298560024) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 954863182198407222) (lf 68725718605909) (lf 68725718605909)) (node (lf 3227925) (lf 122608700391472) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3195211) (lf 1044950575089516626) (lf 1597579)) (node (lf 1318945) (lf 10939367496) (lf 12348489776) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 7600842270470639566876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 1008922871206674504) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 3187075) (lf 7748515291257270468616) (lf 5033517067)) (node (lf 57728185999397) (lf 79173158895632) (lf 909834881834975292) (lf 57728185999397)) (node (lf 8781650092566125297806) (lf 7084369471799921393704) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147479) (lf 860264503768612872) (lf 8121147479) (lf 8121147479))) (node (node (lf 7674566190327676371080) (lf 5100822552) (lf 9932406804) (lf 7674566190327676371080)) (node (lf 12416606357) (lf 1008885487811231760) (lf 12416606357) (lf 12416606357)) (node (lf 134704470319301) (lf 7600896323561772761134) (lf 134704470319301) (lf 134704470319301)) (node (lf 115457138689183988937637950) (lf 14965669924) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107127827) (lf 954870335063883822) (lf 990906273405468708) (lf 6107127827)) (node (lf 9224227823600260169882) (lf 1116992771199516696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105181121531399715726983196) (lf 864793388137316410) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3440927) (lf 105015306321970) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3162451) (lf 630578718649188360) (lf 10000343173)) (node (lf 15101075617) (lf 119857706909772) (lf 1044942872669356080) (lf 15101075617)) (node (lf 44535120437257) (lf 7896044218846057807900) (lf 44535120437257) (lf 44535120437257)) (node (lf 7181262891) (lf 113258019799116) (lf 7181262891) (lf 7181262891))) (node (node (lf 42332338626565) (lf 89619861536784) (lf 134149546344456) (lf 42332338626565)) (node (lf 1400875) (lf 756683907067609104) (lf 15570108476) (lf 1400875)) (node (lf 12396644407632368042000) (lf 7600923341861002149928) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13872528070710259515496) (lf 945830694914506760) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013723795) (lf 783712101566103580) (lf 114359142055956) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 7896161305839299887120) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 1008901980485648430) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105473) (lf 778276) (lf 2105473) (lf 2105473))) (node (node (lf 18143888187405) (lf 927841589735833654) (lf 1098969576328527910) (lf 18143888187405)) (node (lf 1564847) (lf 1116998268757737496) (lf 1564847) (lf 1564847)) (node (lf 1843423) (lf 8265123232001670463546) (lf 1843423) (lf 1843423)) (node (lf 3260715) (lf 1098983324787834936) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 9127100424) (lf 13355786375)) (node (lf 56628540203047) (lf 1008922875703066708) (lf 1098999263142838320) (lf 56628540203047)) (node (lf 981897982089117834) (lf 981870486714122268) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17248886993) (lf 8043735292514105196622) (lf 17248886993) (lf 17248886993))) (node (node (lf 5301739535) (lf 89619861930000) (lf 909804095509233676) (lf 5301739535)) (node (lf 61026049810471) (lf 783705508321542160) (lf 127556503011396) (lf 61026049810471)) (node (lf 102158438002440724053245970) (lf 1008898681950797864) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153058410315186360) (lf 105012756086796) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537312403) (lf 1008913529384468508) (lf 93462515236900) (lf 10537312403)) (node (lf 31339772715033) (lf 864776894657298456) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003542139083) (lf 8265123225404600696878) (lf 138003542139083) (lf 138003542139083)) (node (lf 3260675) (lf 882798991828877354) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682637) (lf 107214866546746) (lf 7674737338654227218470) (lf 121506840682637)) (node (lf 565315) (lf 981897974504865816) (lf 565315) (lf 565315)) (node (lf 1153045214564843680) (lf 1116998268757835840) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522871) (lf 13154115652) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 1098989372571549770) (lf 77978150488493595035746308)) (node (lf 1319055) (lf 954870336271843392) (lf 114360618450986) (lf 1319055)) (node (lf 1630279) (lf 7600815248872875294748) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 119852807848008) (lf 7047274567) (lf 7047274567))) (node (node (lf 756683911430455428) (lf 3285391) (lf 7305739390291907379208) (lf 756683911430455428)) (node (lf 22542605918217) (lf 783705503086870544) (lf 7674737348549831868472) (lf 22542605918217)) (node (lf 100948774286038799349235726) (lf 8265123215508996046876) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727329415253) (lf 1008926171620704346) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 82208726765350394861289480) (lf 95668450738200) (lf 7674755338759085572108) (lf 82208726765350394861289480)) (node (lf 11289920813158002606098) (lf 7600923328666862616592) (lf 120960238452816) (lf 11289920813158002606098)) (node (lf 51132995624981) (lf 6863008546213539004462) (lf 51132995624981) (lf 51132995624981)) (node (lf 14020102025499227422780) (lf 81370236190740) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 31337759285257) (lf 878301994572759086) (lf 491556) (lf 31337759285257)) (node (lf 32439015923739) (lf 95662612267032) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605853) (lf 100063880216630) (lf 68725718605853) (lf 68725718605853)) (node (lf 3375385) (lf 122609103093808) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3375437) (lf 14967079004) (lf 1089541)) (node (lf 6509830173) (lf 117660831105096) (lf 107756703416368) (lf 6509830173)) (node (lf 1035945575865442498) (lf 9150368772665060474908) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66527500509225) (lf 1008923970718318664) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624254603) (lf 3416479) (lf 7674737322161552801800) (lf 13624254603)) (node (lf 57727649128457) (lf 7084252365015470014480) (lf 1044942872669356092) (lf 57727649128457)) (node (lf 44535523156041) (lf 8264961092519480180776) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130791) (lf 860280996443275272) (lf 16712130791) (lf 16712130791))) (node (node (lf 936836693155217544) (lf 116561319460888) (lf 9932505108) (lf 936836693155217544)) (node (lf 12349489300) (lf 954842291477512208) (lf 12349489300) (lf 12349489300)) (node (lf 121510330671253) (lf 864786790799114286) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105567) (lf 6375833636) (lf 2105567) (lf 2105567))) (node (node (lf 10537361547) (lf 1116988376039227438) (lf 16375513124) (lf 10537361547)) (node (lf 68723839311901) (lf 102259682131992) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890928797) (lf 864793391358541882) (lf 123709890928797) (lf 123709890928797)) (node (lf 3178789) (lf 11946156082) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3293523) (lf 8117197971152999383048) (lf 13221666949)) (node (lf 352291) (lf 10939760716) (lf 1044943972181000240) (lf 352291)) (node (lf 12101532530700077023240) (lf 864776895194464284) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449731119) (lf 1117009263874179148) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887797112474236461066) (lf 756694357259911184) (lf 81373255860236) (lf 9887797112474236461066)) (node (lf 10994736881380117200906) (lf 8043537100045640073232) (lf 108864805060676) (lf 10994736881380117200906)) (node (lf 15101206673) (lf 864783495753891880) (lf 15101206673) (lf 15101206673)) (node (lf 13872528070710259417144) (lf 9127583752) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161436819) (lf 837759151358033948) (lf 127553281785876) (lf 14161436819)) (node (lf 101717107859607) (lf 8043744265628499492880) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 954858784151928878) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8658034785) (lf 122610311200804) (lf 8658034785) (lf 8658034785))) (node (node (lf 51131384569869) (lf 981884785264377910) (lf 7231952430489609371686) (lf 51131384569869)) (node (lf 70922862567473) (lf 116553870278680) (lf 70922862567473) (lf 70922862567473)) (node (lf 1843297) (lf 927847081589669952) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 778300) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355901063) (lf 3342685) (lf 91268592222216) (lf 13355901063)) (node (lf 96218610196615) (lf 1008923975214694486) (lf 114361155321906) (lf 96218610196615)) (node (lf 51132727140427) (lf 927827290380402716) (lf 51132727140427) (lf 51132727140427)) (node (lf 7852679251) (lf 963883578277150798) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745239183) (lf 927831143100301328) (lf 828739301277106188) (lf 11745239183)) (node (lf 855780147877691534) (lf 819734302119346192) (lf 111063962566726) (lf 855780147877691534)) (node (lf 133605092925651) (lf 8043708250025619996712) (lf 133605092925651) (lf 133605092925651)) (node (lf 8389615707) (lf 1004410478438940684) (lf 8389615707) (lf 8389615707))) (node (node (lf 14295474325) (lf 783718705078321192) (lf 4026925092) (lf 14295474325)) (node (lf 66524816023593) (lf 1008892084880637976) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003407855771) (lf 7084387493895012302902) (lf 138003407855771) (lf 138003407855771)) (node (lf 3211529) (lf 945860936517435434) (lf 3211529) (lf 3211529))) (node (node (lf 990879889489084564) (lf 954870335869190202) (lf 120957419880486) (lf 990879889489084564)) (node (lf 1614019) (lf 1008922871206674456) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 8265069192104676802624) (lf 876647) (lf 876647)) (node (lf 3522875) (lf 1044942872669577284) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 14966980688) (lf 1335429)) (node (lf 1269903) (lf 1008911880586788928) (lf 909824986230177840) (lf 1269903)) (node (lf 56630687899719) (lf 8264898035527627112476) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040927463) (lf 954876376337989704) (lf 16040927463) (lf 16040927463))) (node (node (lf 92368641532038) (lf 3309941) (lf 9002839845076273135624) (lf 92368641532038)) (node (lf 57727649128487) (lf 79169669234704) (lf 111063023042616) (lf 57727649128487)) (node (lf 131405666967755) (lf 1116978477817331740) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724936101522781798484) (lf 14965792816) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 79724190736521) (lf 102265520603160) (lf 114358605185036) (lf 79724190736521)) (node (lf 16308953267) (lf 8265006115321614434320) (lf 120960372670546) (lf 16308953267)) (node (lf 64327672045637) (lf 7600878309163263246382) (lf 64327672045637) (lf 64327672045637)) (node (lf 1056887) (lf 909808494965243924) (lf 1056887) (lf 1056887))) (node (node (lf 10330428896601853558792) (lf 95668450951214) (lf 13153894436) (lf 10330428896601853558792)) (node (lf 102816351084699) (lf 1008901980485435416) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057741) (lf 100063880249398) (lf 68725987057741) (lf 68725987057741)) (node (lf 3375389) (lf 1564720) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 16376127604) (lf 4630585349)) (node (lf 4362346513) (lf 136352529055816) (lf 491568) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 819740898920677404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751456828358694338600) (lf 1117015860944044104) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624369291) (lf 3359103) (lf 111059801817096) (lf 13624369291)) (node (lf 128104447402121) (lf 7895909104260166680592) (lf 936859778536783932) (lf 128104447402121)) (node (lf 44535523123217) (lf 837761894499958824) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880247) (lf 105012487749640) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 123158389325848) (lf 101165002326036) (lf 3422724115)) (node (lf 16376070292) (lf 1116971880478769168) (lf 16376070292) (lf 16376070292)) (node (lf 990909030104334484) (lf 8265006131814288850990) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056415) (lf 108864469516324) (lf 2056415) (lf 2056415))) (node (node (lf 14698111123) (lf 837769597188259894) (lf 828753594659766310) (lf 14698111123)) (node (lf 1564735) (lf 102262903357464) (lf 1564735) (lf 1564735)) (node (lf 123160135155868) (lf 102262903472186) (lf 123160135155868) (lf 123160135155868)) (node (lf 3309861) (lf 882806688410271800) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 7748299118475156291592) (lf 4764803079)) (node (lf 1466531) (lf 963883583041880142) (lf 13959299120) (lf 1466531)) (node (lf 58829979623499) (lf 7896071240443822080028) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911055) (lf 1117010363385823308) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246859) (lf 819744752043212816) (lf 909804095509135372) (lf 10537246859)) (node (lf 837765199679471754) (lf 6862972500923845558288) (lf 111063828348996) (lf 837765199679471754)) (node (lf 63227757764691) (lf 963862685005971496) (lf 63227757764691) (lf 63227757764691)) (node (lf 136905775456441) (lf 1098983321566609416) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46730922074131) (lf 107212853280796) (lf 91262686642212) (lf 46730922074131)) (node (lf 9076653869361651925158) (lf 981863891926204432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1116988373153185838) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 882796792805621798) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736280076) (lf 1116999922186387510) (lf 8560118003799113007142) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 8322088984) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106390194929471084095471648) (lf 1008911876090298432) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162419) (lf 909834883244310596) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40133852209159) (lf 3440993) (lf 801715503818473480) (lf 40133852209159)) (node (lf 127004935774343) (lf 1008926174237950042) (lf 882806686598266936) (lf 127004935774343)) (node (lf 51132458688525) (lf 1008892084881031196) (lf 51132458688525) (lf 51132458688525)) (node (lf 7718199347) (lf 9150593980134220103758) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 963877532305375248) (lf 101164465455116) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 8264961079325340647440) (lf 120959567364166) (lf 8781505959233624260750)) (node (lf 133604958691475) (lf 8043735271623384268840) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846315739) (lf 1004417075508805644) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910035) (lf 878307491728326696) (lf 393252) (lf 1677910035)) (node (lf 12416639145) (lf 819747494782369816) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029609626) (lf 7600923349557583544374) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178765) (lf 990885382885965866) (lf 3178765) (lf 3178765))) (node (node (lf 270363) (lf 1116994973108994106) (lf 93462515286058) (lf 270363)) (node (lf 1613893) (lf 1117010363385823256) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 9150539929242110165056) (lf 1892547) (lf 1892547)) (node (lf 3326269) (lf 1004418178912763974) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1335431) (lf 3375433) (lf 14093639762) (lf 1335431)) (node (lf 1564823) (lf 105561438289955) (lf 882806686598234160) (lf 1564823)) (node (lf 98531217821735768226848834) (lf 6862972507520915324956) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 1117005965339246664) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 3424633) (lf 990866690986704904) (lf 2885787659)) (node (lf 31339370061861) (lf 963849490866044944) (lf 120958627840056) (lf 31339370061861)) (node (lf 131405532717199) (lf 7822203205952626606120) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662549) (lf 1826879) (lf 16443662549) (lf 16443662549))) (node (node (lf 114908697043081) (lf 10939334680) (lf 120955675049996) (lf 114908697043081)) (node (lf 133603213631667) (lf 927820693310603280) (lf 134155183489116) (lf 133603213631667)) (node (lf 12544308438262509879316) (lf 819750798014988334) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007727) (lf 14966489108) (lf 1007727) (lf 1007727))) (node (node (lf 1946378259) (lf 107214061273134) (lf 936859778536783908) (lf 1946378259)) (node (lf 855786745484361882) (lf 100060390408216) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 51132995575837) (lf 8265123229802647207990) (lf 51132995575837) (lf 51132995575837)) (node (lf 3490077) (lf 127556167467056) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3490127) (lf 1099005865245966440) (lf 2483200005)) (node (lf 12953329821) (lf 113262784528460) (lf 909834881834975280) (lf 12953329821)) (node (lf 57729796874311) (lf 7084387479601361141788) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016041) (lf 963883575726948428) (lf 16712016041) (lf 16712016041))) (node (node (lf 15944059559947) (lf 3506559) (lf 115457848393736) (lf 15944059559947)) (node (lf 127554691580040) (lf 6420223621556246741008) (lf 990906273405468732) (lf 127554691580040)) (node (lf 53331750395921) (lf 9150422822457658785832) (lf 53331750395921) (lf 53331750395921)) (node (lf 9150697582724241866934) (lf 909832137216704520) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10134659219) (lf 13087244312) (lf 8117450179329202356244) (lf 10134659219)) (node (lf 65424633258023) (lf 8043708236831480463376) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653250196) (lf 927837185985019950) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023615) (lf 115461539381284) (lf 2023615) (lf 2023615))) (node (node (lf 1286173) (lf 864791188510081078) (lf 936839987327270950) (lf 1286173)) (node (lf 516143) (lf 954868679756480536) (lf 516143) (lf 516143)) (node (lf 794719) (lf 102262903504954) (lf 794719) (lf 794719)) (node (lf 3227943) (lf 12348809272) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 74770012209160) (lf 4765048839)) (node (lf 10773348921001831055364) (lf 113260637421646) (lf 1098993765584617520) (lf 10773348921001831055364)) (node (lf 99740291233316286277107722) (lf 85767007830044) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1958097) (lf 1117015860944044108) (lf 1958097) (lf 1958097))) (node (node (lf 702640716170477700) (lf 837748700024881168) (lf 7674593209172499939340) (lf 702640716170477700)) (node (lf 26941189349415) (lf 7822203192758487072784) (lf 8560226106682844512324) (lf 26941189349415)) (node (lf 63227623530515) (lf 927833887450169384) (lf 63227623530515) (lf 63227623530515)) (node (lf 1153058410315284712) (lf 105012755988492) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10182981046451145187346) (lf 954870333855924252) (lf 11140382756) (lf 10182981046451145187346)) (node (lf 1515577) (lf 756690501989793816) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 9150512897748741242926) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17248821441) (lf 14966636582) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506572230805) (lf 864793393975787578) (lf 936839987327369254) (lf 121506572230805)) (node (lf 140750441922744) (lf 123151745384472) (lf 140750441922744) (lf 140750441922744)) (node (lf 1153045214564942032) (lf 954868679756578880) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326259) (lf 945863686705791044) (lf 3326259) (lf 3326259)))) (node (node (node (lf 40133852274697) (lf 3539297) (lf 909801896485978120) (lf 40133852274697)) (node (lf 6715398561535624495238) (lf 1117015865977405536) (lf 12348522552) (lf 6715398561535624495238)) (node (lf 51132458639373) (lf 8043708243428550230044) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443662515) (lf 8265123246295321624660) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 1116982327450206224) (lf 9395732492) (lf 1187857)) (node (lf 35737416572945) (lf 837748700360425488) (lf 8117504252211544850506) (lf 35737416572945)) (node (lf 8929206034056162730178) (lf 8265105207707556298792) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727732084829) (lf 14966423564) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3691175943) (lf 92364077555752) (lf 882806686598234148) (lf 3691175943)) (node (lf 12953526441) (lf 92364077334552) (lf 12953526441) (lf 12953526441)) (node (lf 53332555817037) (lf 8265006136212335362102) (lf 53332555817037) (lf 53332555817037)) (node (lf 3375377) (lf 122607894986800) (lf 3375377) (lf 3375377))) (node (node (lf 221199) (lf 107215269199936) (lf 8117369126630537445418) (lf 221199)) (node (lf 97926090784102505085681668) (lf 123153624596504) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 133056343589026) (lf 8265123235300205346880) (lf 133056343589026) (lf 133056343589026)) (node (lf 3440961) (lf 990900782491205702) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p37173 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x154e2e585528aa3172c2a84355878a0d521acc3c506b14cde0799336864b095c19242d784aa0b5a21bc3f1086d10ce1f88432885f0fc4217443187e210c2234c3f308d111ae1f9846a8a0b0fd4282454d8b9615322a7c5cb0a9d0f7e1e083de87bb0f041ee45e38b8e178a2bcc5c90af115d62e485748ae717242b945778b9215da999c3f3266517862e385e08bbf171c2ef45e58b8e1792a17c3f1285d13fe1fa84fea6d3172c9b4537f878a4dfa026c04d268d1f0e02787c2a887195433453c5826e0c3c9e28162a88301a4141543f832a50f643b879191421e42179c27f050a188417947a58f4a0822a1dc0410805216e43e885a8fc722843f1543985a20e7aa1bc1b103d550d634a84031022225a658c137196150ce11f83e0a8631e2c44b542f80e2189c21b542d81ee03cc016440387ce100aa15c5f700420a0aa14c5bf0ea61752a13d4270a2a144489e5427a2961474971450387ea140aa12c3c701de0262a11c22d0752068c0ea5421837603ac112541f845e21fc0ea87a1900e1e82a07c23b281d17662df85d888170124205541d8c3a1902a0dd2e7229e146498e54198ca217fa363c5bf0e9e1754363941790ee227e450889e994f16fc11785950ba92ddea0b8ca716f60d945bb4ca786e20dac653541786e60da41b78b9ca7af036c0f95053a0a641069eb81cd039e41029ebd05b0392413a829d053208e072c84f4cb187ce01040b093d70805140e3448502974f32c45d35415835e035c0f5525fa49244cc289925e8a07053c281541397c203245525411978e0ea45da540f8b7e1d4c2ea93ab07b150361f985fe87470f0c1d14cb1a81a0db41b18cb0a81b33341b38d80974f2e9c5c28361178d502e0a28504a81346a42859196a80f019414244ff8b92172c27f54058c4a18843a2540385a20e82187c251061d50061fa81450a054ffe6f38c79075236f29fec3f50a05222e445877390e21dca9fdc35b030e02529fcc2530c3a0a029fbc0e505d10e961e183a4a7eb06c40f853f3847a036c09542f5878e0bd29f8c3c1047e0f729f7c6030c6d4fb6127809f05914fae17886598cb217fa1ffc3e707fd4fa6127809f059d4f9e9f392e708864b3a9f3c449087a4be29f2c4490c06100a96cc47d08f611c496c53e39a92376417e8b28a7c34f8483c810921c14f86085810d20894f7e1e1867b0cfe0e829eec24f014e0b3a408c87110214f6e09c803f0a2a4dac9b081608f1721c43c553d986e61a529ebc8130f1b1fe43c653d58bea1bf299ec62726794f4e39c87350e6609ec1ae821d05ed4f461e093a38ebe4e8a9e7c75f048e0f829e6c0ef02554f2e3a683d6a793090c1f050c981b6035c864806900594f1e3e087aea78b04bc3c245e78ebe179a36ec6d70dba1d129e1c0a705991f5e169846a825f229c3eb4129825e083c09445e78b8e091c2f353c181e2049a9dfc14f0a0d0d161de8344a77b1dbc40553a987724ea29ddc03708010c86016934106420d629dcc0af08cd1f2645c87c8a76f21d43ccc8af0f310a0e1298282a76b02bc234533d84a64cf29d9c6f70bfd0f8e1e083e2a76306942b044a78b9a03ec25353af815e11aa9d6c5bf04764ea42eb93ab900621ee43e887aa75308ec1ed53a78b8e16bc2f153a58b920f0c37d87448813013c20453a3848e0f8a0fac243024907ce0f9820b03e94e8628e813702c5097e302825ea73f0a3c9cec25d2737021c9ccc7b10edf22a43b75397823e024a9cac1bf0b711ba60df85570b711b96374872b0dc94e4e42a88b90f1d4e46154825ca71f1d8c404538d854609729c5c0ff0121096e125825aa6f7092c9bd5389837e058a3c4c11f25311da640787690f12058a9c3c2bd012d4e160df8172a707183c31a5377808a4dda9c0c769112a1a5a9bfc6bd03160d62130c24b04c14df68498107244d4dee01d8260a6f3006c0098090904b209445387aea6ef047c048537583d205ca9b9c6070082147420253718cc219743a2536f8a2a4db609c8162a6d7182413053698d7a062c2a85367845e08242ea87a3117221ca9b2c3ed0cde04e4274536382c64d863da935f911e1e229aec17d0d4e06649adc6cf26b31e4c43e88a28133195417a40978132004404b53578b8e179a9aac3f3017211a29a6c141027e08923ddd34d0f75129e32d84a6a6a70f1c17953518b9a196c25550c983ba078c06b8225027e094c06f802d03ba078c86453498b9a129a40ac8a710491d8e3b18814800f001c0029348a69f20549a6c8a7110d20d644888348f870fbc3e147c1914e1f029a5c817104d21363b4884c9113183c21147658eca22229a4c3890ce20c423edc7690fb5205e3b28816a68f0fbc20447c38a661032177c3c705dd1ef63de88a90f851f6645387ba8f8b1f6444d87c4a68b21e43c0c8910f014d0e0c2818900594d060c3818300590f861e083e0a67f039417e8114a67b01c4142533b8fd222e445543d987720f6299cc08b011a00b299bc7310e5a0b4c179529da516142c94e5335841a08540f85333835e06cc235533184a600842fb8286a65f083c10b81f0a65b10ec22490b084bb092c12e431f84a617d418f8286a6571cc439481b107454ca625d84bd095e2d02993c069219301b41125051809a1032821d04320a200c401a90c8a0a3410c828803b2081410e0198039007e410a992c23b07ad) (ReplayFast.packedGroup 6 0xb441f0820b041e535aa88c735292d543e42a88730bb1543634186beaa171d749e441af835a06bc99c476782f205dc18787db0ecd534e0d194d2aa1306b40d7802ca9a70eb4a69550782f606623d4c7810f5120e64308838aa0b1764a81d43d033552763a683ab293954060d8932529b207bc0a1942ca9ff43ac872847321cd53f635a8744a9f7114ca7cc64f092153de37c83a329eb1a0c3a254f3847e53c63ae83e08c6f18dca77c7650f6153b699984aaa9d7200c43d85d8a9b306c4a6c54e9a9d211fc23b923ea9d3491423a9254a9cf1d843d78260a9cb068c1d481d6a9c70ebc3a683d8a9c308aca6e94a3875a528aa6fc0e505fa044aa6ec59b0e96175aa6dc2d10e521cb41d28217292d536616894d7a92e1cd41d254d58346534e3788392a99f1d34a6754d18eba19a2a67c3d9299b1c3ca65c8950ff9208e4118878a99309b41ad821d0131531e42b8544a98b01fc08a54c381c207fca3a54c182ea054c0c954bf847201fca5ec5d9287a0662a5dc07504c60afaa5cc7b9102552de3e4877ea96b1bd42298560a8bf0f5ca2f8198a9674d041ad54b181d2124aa57c4ad0bbd52b637d8578a957036406a802ca95315e42bb84ed0b75529e20886ab294b06042a254a38de2166c3a59434a9430bf4072949ca93f012c06f549d87b251cc089549b8df206d419183a6a93303bca4bc2d126a5525642f8796a9271c3c3d0c7a1116952460d586f50725523e07793f2a91b0194141548ba86a175aa44c61d0505521e1209356a90b06cc2bb54838c4e10d2a40c217024d51fe0d2858f0dde1582a3ec7f9116551ee0de86fb0aed51e60ad81d4a8ef1cec2a947958f2a21a2a3ac393058e4d4aa39c783100551c63a983d8a8df4edc0eb546d81de515aa35c75307b251a69d585d6a8cf075c9db85d6a8cb09142f1546386da0bfc1e95461848a4d5aa2fc7931005517612085e2a8b71044227545981de0b44a2bc65526a5515632d9352a8a7193c17454518c36190292fd42724bd513e426880ea89b1bbc2af519588ea4652a1cd449286b1c3ca10c89510e9500e0be8194a7f7220443953f78eda21ca9f5c23f07c54f96030806304494f6e1048882a797194c25453c38c0e50d29ddc6ef114d4ec63298668a75b166ca2453a18caa0bc29cfc7ef10fd432602590c886430f1419053678b7e4d9a179c25305e54e5e1e293faa71b0f1c9f5536b806a4e7a2eac74f0ba94cfe1dc93aca64b0f0ca1c4ba78b925082460c03727c922fe1df93f6917b0f1ca0148bb96ee2e9a45cc3b9279522be12593da915b0f9c9dd48a98c8e4f0a3ebc3f30fad229e2e093b091130fa444448a1807e4daa44dc60904c1097e125825e912301049d0487d808a4e5a438c60527190c2e128830a84b3092c12c43db87720f6a165c24f05950b3e12782ce859b093c166446187d61182433c237267d175e2df85d6883f0fa420f442587d210921a3c3bd068d09ae126826a84d3093413442e9877e0ba222ec3eb08b90d0e1de834285d70efc17542c9849e0b22188c25106210c36128830c900f0ee499243d787720f5a1eac3b907a90f4e1dc83d288030f9c20043fd87ce0ff2202c3e70809139e1f684e688430fa4210442387d2108a213c3e9084d138e1f684e289d70fb427544e587da13922aec5c10ab915862e0856089231714248455b8b82156a3d3c8070f4d201640388048fdf201c3f747e7900e1f9a3e6c8070f991e564038794841321f4104479f90fa1e7a41fc87d107d1fe643e88668f0721f43c1479390fa1e4a007c7f9001d1fde3fc87f68f731fe43dc477d8ff21df23bac7f90ee91f7e3fc87de8ed721c43b5486d90e221b23bdc8710ef5213e438884e907b224441e48239122208a3e5c8910f95214e450885290af228442b48219142208244ac8af115921864578860906322bc41847eb915e1faa440c8b911011db645c876c90bf22e442f48559172215241bc8b9106d1fa645c87e88fc322e43f0488f911e22523f9c88f0fe5211644d88449053226c41447f191361fc23e9c89b0fa51de644d8778908722a442147d191521f422f9c8a70be51d864538760908f229c4234727917a1c9a45bc8c10e4d221645d8726910722fc3934881916e1c9a2f9c8810be51eb644285f28f57220c2f942098f5608223d4c7a904111e9e3d682088f471e9c104476d8f460822007c76d001d1dae3b5800e8ecf1d9c00747618ec2003aa25c04f0a5e10321cac3bb07290e461dd839087270eec1c9455f8b82157a2a1c5c30a8515162e18544891f171424744938b8a124a22dc3eb08b5117e1f5845e89d30fb427454498b7e17522e8c5bf0ba1174e2df85d2a85308eca14440b87de102aa03c253280d41461f79050a88f0954a06540b87ea502a9d4c75327514f7632393dca79b090c9e653b987e64ee29dfc689277d4ebe1f993aea6e70f9c9b953a784824e9a9dac3f3276910261f7840881330f1c04c42f1878e0bc217bc3c705ed12ae2e684aaa88b0fcc82845718b9215c2206c3ef0819101e1f7840688cf0fcc233446587e61192252c5cd0949128e2e684a2895317342544357878a0d5a1adc3c506b50d761e2835c874f0f0c1d343a187860e821cfc3c3073d0a1612982848503094c140428784a60a1a283c3f50a0d14061fa850084ff094c13f443587e210d22aac5cb0aa9)) (q (ReplayFast.packedGroup 6 0xf0414482a7055258241c28eb4ace359c4b3ecef51fc959c67ad8f452c6e010c12e87b71022100c9c190012cfa59c478a567d8a26586c7fa567b87860f14b3cc143064959de0be959b2ceb4d640ca56738e0e1a5ab38c3c5078e0cb435185f505020a1c03282c49963147465856658086599412e566f80ae0222b36ced70d8a3ad2af3c03f031e0a94af3566b8cfa051429593fcacd30accb04566784b653bc31956658f621d94b095663aa2a0972b20c3c3078a0f1c13f8281003a5902b30c43b2c9b183cb26565fac8e096ab25d64b10155976021964cacb7183cb235659815a0b5ab2bc43b1ff13afeb1b83c5078e09fcb04805300363af475f8469087612244445655ac6e0f141e3860d0c1e0a1c0328ebcaca700d412f860f0886591ab28c3c3078e593e05c82d6ac9b591c12e564b8eca18d2b23d4ef0c693bd677a9646ac93191c22e5647ac163b3277acef51eb559165f09643ac863652b1dc01508193bd603a963707860f141e38409009a4d1c0088013002a00bc13f8287051217d430e82d7064a3bd48188ff91e8a3c6c7b88fad07d2015c1258605013e04dcb1d564386c60dac6f356418bea0c9231bc6050c6e097ab1fc03504bd4d862e280e904112a46548836515293c0609b93609deb0f0c1e382d71e023bc47538edf1dea110c02b846904be1224b1ec7af0ec62222b1dd63904b9213e42787b69deb3c0476d8ef11dd23bd47538edf1dca0fa4128813700ae029c12f96398ed61edaabfd57f265238742598b26ac6f0f141e396358c4e01c414356339f7a40dc3629030ac630244b17c01b01bd58b63db877b01a158ae24a9354ac535454130441f8c1e107ab13c563275d58960338434ac47029c323845eac43183c2f9561f8fca1e4c0ca561d878a0f1c1e08d1106d62e2ab0dc67d0d4558662969050ac2f0f0c1e29431829e1a2419248b78006001416787c506211f363e688b6a7b3133409647dd8ce204dca18830f0fba04bc3c5889327b20582a18c36706d20584a1886948ef31de43d9536182c24d8412f44258886183c02b8424ac2b00fc0b0936104b9584e21d860f27dd584630d8434ac1f19dc09e84e6ac1b098434a888f0f69582e0249346a81719f4a055609878a0f1cb03c06504fd58162649512ac0713349e5560187761bc444055ff8fc21feaafed4b904b913f62fa843309f957ee12a825305e113f627e8554a9eb1a1ca7a55f98de21c3aa9cc02d285a54e2afbc03f04b157d6064822b03ad51963ad9464abe70bd413885feabe309142679512abdf08542bc54f981d253e2af6c07f215157ae353817d0a8957a6a928708aabf08e4073955f0bb1579e04495e5a7320972aabc74b2aad578e3ab86e2aa0b08d403f84c12a0903b607580ed00590686a3983da8187030c0d081d6abc3068c3788390abbf1aec1ae55dd8e9616042eb55db8afe114c25892feabb31d4caea55d7845621cc43c876d0f0207040885517847212e4a8b55d5847213042ec55d38d5606041a355d18b36075aae7c17d0d4e150aae6c7b90f59572e18495c98d1a0cd2ae3cc012a7e2ed2ae2c24307b9570e2cd8cfcab830a948bd55bf8b3654faadec60b080556ee1c0875907c554fe1d6953eab7356e4add9187054248aaaddc2af055245b2adcd079212a0a8c83055b78de2522aadac5d92b5256ce3f3887eab634d04016831506b156be18c83a2ab5b4d0c2a946c98d520dac364546fa8de5122ad5c36b029956a61b595a782f61aa41a355a5839a073c86755a383161552ad0c3ad2915567e377948aab3b08d40cc559b8d4e1b2a0a6c17b2b2105260a68149044956660be95909923165c2cc857f1921565e276854cab2b56542cb859b16d556565f1859916e5564e0b781ea9917165c2cc8591191556463a794bd846a52f2ac7c2410b5e17829d1c3c506f64e8aac6d58d16b212c45a1558d897e12cc73b558b878606c411245e58b561792ac4c1b10749561e37c85feaa0f01fca835585963212e46f855838cb603ec254554b8302552aac0c7eb0ff951c611d9470aaff12c425f84bb163d4fd612093f4aafb4d14089557b85a20e92abcc65b28aa03ec17a87d704de09c421a84aaaaef060435582090fca0d12abac0f704f20bd2ab9c4ed0aa14fde2df817d27ee1762ab8c05504d5553632d954caadf08741ae556d80fe06623afc75f0bc555ae0fe8392aad31bbc38755678f261f92ab2d54103a9558eab18c930b46397aab1c59b0b2e31e2ab0c0470121557e248955d907a21e2aadc593046a555aaacc18b0aa5555ea2494210e19555607380e51abd522e3a5948aaaa750b417a55518e6615d2aa7c3f507e615caaa6c0fb05e9552e3558344aa9354f40cc54c7a98e20eaaa3c7a71081551610b9348aa871e840eb55418f3e1fb2a9fc1a30de2524c0eb553d8f221e8aa9dc7a10e1954e61699352aa6f0eec3f4876d072205d41848358aa6b085c2bb553389da4da2a2ac0fb28a954c63b2880aaa5f01d4131862b058554b632a82d926a554ae12085e0a9ef0f0ca7b5529808e4f940165527a59244ec28e92aaaa4b5084a245523842e04b2a81c7910ffe0f6a653c22f02b6540c6535521836616ac0f8546b847651aaa8fc1bd0745537e2eb934529bd54764308874aa370f640eb95198f3e200aa8bc0e702255456a5c8402aa271d6c9ab54d7a9b6) (q (ReplayFast.packedGroup 6 0x10ec315808904c60af44604eb78a223abe36286949183230408f90129183011c04980671ff11e5678d8eb900860f9c04486110522585c126825f0f5e1edc3da878b1022223c757851d26e6230480e8847027219bc9b781610be6139c27486950d2e08a40be84570dde163445386c50f2a0662757c04301120a4412f87b710220f9c315961704c60f0c1e28eaf1df23c14289867f11820c947538015003a0ca415e80949d5f010c044829104be1edc408878b1d6e3acc1f3961707860f147b78f790272144c33f81631182100c19281bf1d5e111400a802301be047c7b54eb780860224148825f2c2e3adc80e4ebf857a024a75bc7b710221e2c1f380890c2218ac1e183c50272144c0b188c1080606fc2228ebf064a005401180df1dbe0ca475b4edf9dae047c80d4eb7803a00540448263078e0f0415e80951d6a3adc75883cb05be326275fc66b0cfe0f9c044824d0f5e211c2f984e90c8e155c9d7900e9d730224148825b1dda1ebc3d987d90fa63afc75c80451d663d947c180890c220a4416f8269060a014c9c54ebf8f5e1f6477680890c220a4402a82691d663d9416f8f829d670f0c1e3965888bf156422f47f78c1e10fc31a4773a69611723b8cfc706563e921dac3c3078e3fd20aec25d29721002044cf5b078a0f1c77a8ebf27f20adc7a8808902ba3f941da8043006e3ab21dac3c5078e1874143801b00224fe415b963707821dcc79b8f231d5a3d4c21e8f2d07961fdc1da80ff01be07a47598dcc876b0f141e393f9056e187414380111e5a0cac7948ead2c6e3cdc21e801b00a60a241e183c1010e1dc43f983b51dbe369c1c482d91e413b7e1e283c70c3a0a1c00e801101b63acc29881729d670f141e3933104a61ce410c8f4b08e63ce49d78575115b19f42ff43b58782037c58681bf03d205bc1da8f4b0b3a2c423fbcf2307963ab411082110782049476f8b0a8ee73e5c30583c5078e4fe4144825d0f6a1fcc3db88110ee61fdc1e283c727f20adc76647f7878a0f1c30e8287003a014c00893f905120ad4b1b88ad200210f40438403020e1424782817303d240f4198850b0fed22b6b1b8f89078a0cac1e3861d050e0074029801127f20a240438403115a041c2848173037e3bc47598ee91f4e07a41da859d1f653bc61e58fcc9d670f141e3861d050e004400e850902e63acc7e64ee59ae60dac6ec4eb3837e0ec41da83890b3a3acc7ba81e91dc93ace1e283c70c3a0a1c00d83c305ad05760448f5102ba3f92755c1390fed05761e283c727f20adc15a861d050e007400d805300220a24b1b8f451e36010c305825d0f6e1e2c3b98ef11d5605840b28137027206fc3fb815d1d653bc628987f7065d3aae0c78ecc8fef0f0c1e29617064a19fc814415d9de2021407f80de81133d441e283c70c3a0a1c00d805300224fe414482b72c6e1fdc0ae860701123cdc7568f07087a00dc0c7851d2cde4ef4201408981123b340c78f1a8113181c021825d0f6e1dcc3c5808901fe0214755851d02c204dc09c8eb32c2e3b12044c607008609743db87730f1602247664ec1837e037a044c0891de210f406f8f15037e14740b2415d9e623ae47c18f110c1200d40c7825d0f6e1e2c3b9808501fe041c77680df037e22bc0ae8fdf026e585c7d447f79ea21fdc7f24ebd83d2037a3fbc68d078a0f1c30e82870036014c00893f905120ad415b96371e7e1fdc28b85112d12408a3fbc6071d7a00dc76084031ffe204c07f87b90fee3fb412e8edf9e46041c76f4fed81be06fc12e8f2d1e463d2c1e5870707693b0621e84470cc63fc275ec6071d5a3af4021825d0f6e204420184390cc63b0279fc607078a0f1c30e8287003a006c029801127f20a2415a82b72c6e3cfc7f681e901be03fc7668f891fff00dc7ff4fed8c0e3fb479b8f231d5a3b7c01b843d020e3ffe20193bd010d3fb6303804304ba1edc40884031d9a3e2621e8ff89e7f181c34685111fda3cfc021825d0f6e1dcc7c496891d893fd616b82da9f130cc4b0b8ef91f263fd4083843d010d3bc677880889e7f5a2479f4ef1810a10f47c481071de13fb628493749ea30f141e393f9056a3ef240dd38110353afe77a8ebf1ea218143018f309ea33fb43058f509d7f3afc8184fd58fc61e8a75fcf5b1dea3d1475f86c11faa4fbcb4193ef2c6e0f141e3804304ba1ec43b2960900ea3ffc30682c505015826b2a8632a7df0a2415382a92c123ad27eacf5b0d8258dc1e283c72cd20e0c140860d1faa3ffc1548ecc9fff010c7ff4fd59eb659a477a96371faa3ae415484432cfd3ffe12e96650f623af43b2844927dd3afe7ad8f452cae59f41f380431d7e09743db87b10ee620443b2964108922304284851d0a2e3ffc31a4859907a21627ffd637078a0f1c306860f050e3c547ff801100a600747c48173010e041c0f48ef0ad13585c1985687ac664fbab20c68d078a0f1c76680652cd20a1c2fa96869d7f010c1f3824b07860f141e38289055209fcb0496412caa006c75982d70ce23abc13087af0ec617cc3238ebead0f0cdcb3d8330ad0758dc7ea860f2ccd59c63b28632acaf3d6c77a96711fca58dcb2b56719e8a59c428496832c53010cb14568590261ee413056839dea3d6cb3f82890552582475c567f9eb658dc77a8fd50c1e597ab38cf5b1e8a59fcb38888d2d031ee412d567f878a) (ReplayFast.packedGroup 6 0x17627e3d4cb0e193f1622484431fd23ff42188fc380224d1a7dcc2df04d13ece2e585c91f4d13fe33e84fe9f5307ac2d94fa7828a14027d2c3f5277d3e8e2e485cd08c93e7e03384309f271d2c3894f898d4e05f43a8837107b61ffc3c88857113e06647c1c54508861b3a7bcc6fb037a0e927b7c3af075a2eaa7a8d4e929fd19d633a86f106213cde2cb86cb282e5122790c25305793b2e0389482915f16fc2c986930baa505c36547f98eaa1b9a374c20b2901071e79b802f1ede3c8430486e90a123d4479c824b0cde01241f688a1115e1ebc3db87b5108e1e2c44784e909ce4dbc34b86950b8205f40e381c103961d2437786a70e1e22c445988570ff215142b080a10ed6016c76582089eeb190432986dc9edf013c024813920b1117e050847708bd3dae2f884e88ce719cc33b83909ecb186c2194f5b82c613a47a9c8470f091ba63748f509e7f134c2bd8f3e9ea3012402790588dd31ba47904f4b83924dba374c6e91e6d3cfe2b8855908ee392a796c5591c951ba6017824b1e5a1ba402481cb21851ba6125802f1142145433781390dd13ce60e4936304c13cde02490668dd31ebc3db88470f1613a4374936e9e63092c4504f2da6de4d7c3da88a09e5353bc12e4f218092431a78ac5b1036616ea788c1b30af13c36154963e9e17183c221805708453c1e30895709e0b53543a6958107ad3be635e95a29deb00ec01a90489de30b540dc839e9d4f04f41888ea704c10c2e77885ed04b61ebc3e0812f06153bc618688b70fb61ed412c4eed807e0e2409b82cf0f8e1f043ed87af06223b9e2f682608f7f09a418287d30f7d3b6e145825c86170c3418585f1001a0b3a76ac3ad0d2d3ace3a883d7049b09343654eab8c1219c412e830f1d4f04bc3d74ea580460b5a749c22d2a352ddeb4284048f2b04f43ca48c18c16220e02182608f2b19dc27442c985923f32165d36111050b2677d8f45014a3f947d680430c1609843d7812f0f8223041648eb31e150b261c4879505960b242f8800d06211e563ca80889183010c30582610f5e04bc3e08089026e23041c483110be20b2c16f8f9691833acc7b8479585be3c32126c8051149028e18887df0f59016612680a300b2003a3b8c12f061d19b611b949c814b02947a243018ec21e12160c7d904d10296052860b1fc90296b0b808907860f143ca82c11fca010c18087711df23b6c09c8513014a3c1433f8329064a3bac00a801d051a09743db878b02c2063c0488ea6814b3f94160879506021dc476d96171df2144c09c8e9300860f0c1e283c10cde230412e80a50f6e1ed43c5888f02c2058c34a8697045219b2460c08905163b9a3b8d61701123c6c3b8902711822ddc1458f9e96ef144c09c8ea50086097405287b70f1605840b1818f037e3b5c76a48c1ac2e409c2898139008602241e183c5207e19fc19483251f8a005400e828d04ba1edc3c58161031e024476a4771811223043608b771d560a2c3b883291f453aaeb0b8eab1af2010c1e183c504ba1edc3c58163037e3b14192867f206d2dde021961707860f1428e8b7704ba1edc3da878b111e1a54335832502624e247624b7780860224126828b051a2ddc45048c1ac2e230428485130a3a40a474cc67f0d45230674c88c11dd31a3419b48c18ee2010c044826307860f146bc825d0f6e1e2c0b181bf1d8a0c942fa88c11daf0114b184ec5802a008c06f47718ee2022274cce991dad3ade147825c9d330f141e0838506be010cb0b82890572097477487b71d8a204420184470cc64042180ce991fca0c0477d4eab8a264072180c08900860a3412e87b30fa60c026bcc1311d550c06044828d01fe02247598f971ee20c047e6466d86d60dc433683ad1add19b6346961706120f0c1e283c106d60dc46b78d79034614f42bd81d70f2e1fa41c895e10cda1a5a74ccfe505821e5474c8eb69dd309743d788470272029433785c309cd3b5e19490369d6f3c6c7de96170652010c81b8ea1203a0296052825c9d3302241458f0d01120a2c74c8fa306523df274cc0890516010cb0b826116ef3e4c74c80a58cde145409c83ed011209341db87af0f6e1ed4423878b111e139c274936f02c21a5434b86a702fa1bbc2c781a504521d24367935d114601543fc82090ec202942b042c18f2a022419382c11dda3ed4146825b0f661f4c5bb430185be0f2c1804b779f063acc7b28fc91dae0222160c3270112010c16088990f7209743b8c28b051a3df2160cefb064e59ec0a1832b2c2e0c2412b82c116ee3adc75987711ee23f3433586970d82012c02185fb0bea0224126889b0e0e1ebc3e08f9705be3ba44548fc51f863ee432081e9015e4ce406f4ee981120f2c16f961c8ee3010c04487711fa63de4146825d0f661f4c7d18ed787963ae616f83029d6f585c1958b772cf619ac34a903696ef40dc288901c8583012c193967b0cd617d40a1832b2c2e0b045bb85091d6e144428b937520453ade5bb8509009640a4285937520792dde398873f0d2a40fc3718eb685831b04193967b0bea3adc0448263078a0f047e282c116ed3ade044826311830aec3204795ac2e022414886111d72010c3ca832b2cf619ac193825f0f6a1ec444787651d6e230476b8edf889218d2460c0890c2218ac46096869daf3b1476b966d0a221a5275bcef91e0a3adc77548c1888a)))) (q (q (ReplayFast.packedGroup 6 0x9042f254e3845a538aa6ec2412a4122a611794dc849f093c45448078ea6201aa05c52b2815580e0789602ad13010c20056878416085c09551e78c1e18448f35683ad065a144fc83a912d55a161d583af129d5a0e4ef8a21075a2542b3fc4b301ce08dc45c9473022159f621f919c94b328cc52c84af149159ee305851916ed59beadc966d853e0ab483456698ac611aa7d9c60300863ecaaacc6bd2ab1185e30b86190e8959062d69640acc71aa41a2565985a23de2b2bc5ab2a5502b605680a926a559562eb955d09255906276963f836615d2b1dd2f725ea1564977563781060d9cace56318e761cd43459418ac3b01bc2185609ac12111c22092ceac1342c421c90a8abfb085410681ec89fb00740c284fcab830ae404b53298c3e10ca979c06b04494b7e99492df166a12dc72152df898212d4596427384e60d6a968c2ab05625702966cdef096e375a85ec0e70972123a859d0b3217a042408690e8a17b41340859082a167495c85c8107222d42b628b851d22a5428e85190ad25a2110c85e50ada14642cc852843f2159428e85192d1259a42f2851d0b321454b36968844b259942f685e92dea5a3111c224843d25e542f6225844125a142ce85990bd087642ba859c445087242caaf2c28f2bca0212ad1c089051e0a2c758493384660652498c931126617faab8c22d046e08cc545551b847608cc5fe550f8b7e170c74454ff8b2a4532a74c669057e53963288286a67f1cd49a4475f8ea64cfa123c2470ebd2dde0218b76a9ab0914267812aa8eb067410b9474a93b0694a405483845e0752a40c22f03ad50ee11694e4a78f0d941b18bfca77b1d3cacd503f8ce20c3a771c74f046a543cae74ed9887650ea294c213043617243158ed9207e3b8c77f902104be054c29481ed205e072c9b193919f46402a9b1c55908ee31d2771c04d1db33cfc31594031db23b8a814d3b92015403615196129ed719f42834ed99fd2102c79f94030c060104201880b0eca1cbc31a8f4905463e6a764c03f26c60972450c11f09a11dbe30286348a03215444e445f8ab23dac22f44ff849622849e388a88817102c27f8fe90a3a40ea27fc4ff0a12403227fc40b0a263fa2205c5090816142479f85cb0b9213fc828876f2c7614023b7c76f1d9214542948ed88edf054c8218fa31e92015c22183e90c0a0aa4814966f0ede1ec49c8502985521814125815704ba1ebc3b0900b01423bfa27fc509205213fc817851b207540a6817850f204140962e385cd09a13ca630282a31e5250ba2d9c1e90b653ece153825c9eff010cb314f4f849e0b7c4544ee39e3e097c81a85c91f663dfc7a18ee3275e1f0c8148f3b1e6a3d3c30184730a164ef41fe47758eea2072796c50b08e63cb27bfcf7f1e3e1f0c7f44f7f9efe40d43028f1f1f66097c2e480431dfe09749d787b7102210042019029204a142c8175025a04a11cc8024fb38a563eca7bfcf1f206a0a8c153832d1efd50be30282a30c69500e21d8fe8a7df073c068536b8a4613fa397c6110c1e3cfa361c05526d5097e7d1825f1e3e3d2401d90350c0a1b0c40987b926f51b0ea25872f20521b0a9dfc03b10e14dce09e83109fc7122c9b94fd9825e0c322dac1bf0b693ea63088055053a09a2785c60308021cf622290168e5f14947d946c39fd2402c81d90210a22409a299c43b080514a62968fa884bf3c7c299902f04be402c36185290e5e1cf436f84770b9240842ac8e5a8d8740bc299825f201611dc29490350b961724785903b0d8640842ac8fd91fc64fbc72993bf0bb14fbe2e485cd1c8212d470753bf8b923f8c1af88770f22500c5ee4fe3846a2f727ecc5c70b923962785d03b0d8a3f0239bc78f03311a66aa38490883b138420e876084bf3fa439e85330e5e1b7c81790350c0600f439b8ff91012204c3b187b920761a643628fc11e163d24148825e9e1740d479f8f5f20163a0c7688f0b0916405c7ec82af1f353f6602b843b0c06171c2e684d101fe3ffa79fc5cb0b9a3d7ca178ffc9d07011c1598e8180ca025239bc51720751a6681d803d0c06171c2e485171ff2203c44787370a6a3a0474185810d311cde28b86030b9617240a285070cd61a52299c5331e3e1f0c8178fd90e6e3f8c79f900d89fe408279fc50b1e7d3f8e23b84ff017a1cdc2e38213043617247f185591e7e39642ca81f118e93f6627f80bd200a40347ec847f0a16171c109821b0b92392c726858303e231c2299c5331e3d4dee302937a910715643ca45338a5614cc284903511063cd47a78f431e76180c01e8ff9277b156440488470f2a0cac7954883a06a14242998fe9007618144418ff9205d220e3028882a7131da41ff53818f0a058a9bac5c70b9216da7d4d6190b8e084c10d85c90f863ea29b9c05f0c2a108a9b0c12509a1218e11a874f289219d6a0b86ce87cf19c43c6860707ce224409b86970d2a08a40d2867506220c3c2c7855f075a05ec43188690fc61fbc3d395a900b253529a5c8570f4541260be82350e9650fca24503f8a4e13fa81ed5e52cdd40c62e585cd1f3d40a62e385c90a6216c2813c475080914a62948fb2910752e444150238e32175a80dc89f0d9d4046a65870aa01f172c2e48fa4a003010cafe84049ff311fc2024ff182de07ba7f6c35906b60c5c7efc2750bfd3f4e11182132c1601340924fc983f2) (q (ReplayFast.packedGroup 6 0x75611481d507ad1bb60ad8233075e168445c81d58ffe200c3c8879f03a9067e354817b077e1d2411487e10eda2204ad49663033e1bb2bacc17b0d525d62be9c20d0aa15f461bb979caa3f0c6ca8f57cf86b20d5c0c38282add35ba43d157cd843a04b2a97c21d0255505e11a974f282e54babe5c3092f5954be3a7952eaf9313bc2a857c787061a84af1543da87a5122be2c235115d5f0e0d897c186260e8abdfc25304ae0d5abded4170d9907560ea8194af77218444257b9806a4e6c786437b86f65a9abdbc6570bfd5ed6346853a8e2f08ec3a983650bb21c5c43b575f84625d7abd9c31b07455ec63a486930d955ebe25b94c6a6b313ccb1f4933a6b224ca38bc89f0e2e1a34acd57ad8e6a1cec277869f0d155eae0258172af530c5c1ab57a789de06262a8854d031210cabd2c3f507e21532bd1c18b06ba4da4bd0c25707ea1a242ff552fa7ce56aca9780d2af3f0dfc1ef579d862e0d62b63c04501291c5e35581810e6a1cec42b87e30e2d5a5e1bc86e0aa97095412996968da35b1c15186d08e2f150caa584d306121a2a368c28b23e11b3636887170d995e6e35386ceacdf59bc15595b88ba31d2c2e8579987561bc4bcbc6930e195e5607e82248ba3165c2e847758eea174abc9d1ed05be483abc8d791097612d472357919c2a12c4710578fa6224b6c21d92f0af1b52d4bc5c83929f55e262bc82150aa958de0bd9636af0f08d40bd943eaf0b03a4a63c181298d1fae2d78d408f4b1fac3d25783af0612c425d8bccaf072f2c25a8bd8af0312c425d8dceaeff12c4b2a5525aa4a57e2bbec4b519bd5ade1b896b6a98f104435594c6aef705ecbbb577985460a2c83857778e9652f2bbac74b046a5952bb9c17b2ee30ebcb6f46ed8dda099c051576f8d8a4c42947d29b251e10ec944576dad1e0afabb5c2a123595da63e887b0aecf0abc14a82a122c55af685196bd057d5d9606483af2cfd556e34993128e3b08d445786930e3a556abb1cb0f09622c32bb0c3772e995d7e03f9732aebb2c142588b02ab1b563459b575b957212c455a5759acea1b2ababc6a92c015d566ab84b31abd5d4eba98d5509663572ba9c4b9097e3532ba8c35f05895d3e3a785d8a87f50fc2e9574d86264dfaba5c18b06b95976308965cae9316640649118ae8f06042a1574582f61e4444f8199055e034aba1d4bb2b55507ea0f85d6995b05ec0be8cacae8309b415e5481846a08c456853b7a76e51223bad3b72901021e02b84250eea021ab9fc8951f255cf63a5859328915cee1898334ae731e040885737841615d2a63d4c709255cd60bd9716ae6705f42a29393a7260662b98c59b075e5aaab97c377066d5cb689e91430876453ab95c40f2ab15ca6136972786ee0af22a2c17d0a895c9610a835cae4705ecb3154698ea651a440355b58e9e4f9a2a2c4110d4e15129f3c2352b6945569f39154ae430dfcb53571f896a5abab8ec05711164e0ab8dc14706655c669a6818cae2f1d4ca5e571582960892b89d35903315c46978843d25b55c3e30a8426ae1b00d4b85cf0d0886015c9cd57098e9e5c1e0cc93590d955c16ab395a8ae07062c1ad481f906e207ab80c41125e15bfe021825c85830b043d756fd803a0242b7dc6930da15be6260874f2de95bde2bb8b1482bb010c0ae56f584721764b79d34502215bc61069356addf4a24848843d251d5bb63e887b104b9550e11681f7875e22e2067c03b019e1de412e41db834a550cab441d983b207dc0ed419b895a4d5a0cbc19b03f2065a0eac1fd03a95bae0d186f12d915ba63f19662adcf14745bb56e5979637341b88e12adc706d499c56e1855a0a4c8b156df8ea2517ab6ec06d050959f68d2967d23595b6e2d48246adb3419c8d28447232d5b5e0388282adab417414b9068ada7419c14a915ea6b71aa49ad95068f7718447d487bb0c6957fe3a882332bfd4cb6aae85d8a2ab431499690a8a28345048569154a0370f5c80d87feada31cb439d86e6ad9f042c86d56cd8026006c04a56cb8e925b26354817b27b55b1e8d6829722bd5b1611984b52d515b0e032806306b95b063a796bf846a17623dec17b297909a63de8268ad7b01c421955ffab5257fc1eb56bb90461762b5cc17b1265517e119945ead6f08ccb5456b584765a82b59d43f0bb15ac62088544ad5f08ecb5456ad843a0492b55d4292756201ab54c75329d6201a445c88b010d5a9e12183e2ad4b052428356a38e5a1cec36f56a18cea1762069c6a90d9d033e0698003019d5a7e19381eaad3b06f42bc569b80ce3d92b4cc1b107455a5e07782ee86030c040b156958416085c0925693847a07aab48c17d29795a3e0338432ad1b19c409b8310ac97592c200400d82c6003406855f3826e40fa864c2532191579601a95e49d4f19dc7535539abf654e232cc6592be555de2e19576a7ef08d49fb43218bf60c82757c6011d5d4fbe04f93ee9e7300ec79c48af8e9222baacfc5812b3d3c0601f8f00aabf12e4aaf56658c065992ae8c22f2ba1556e3a5955aaa0f08c4a8354a1846e5282a5fc4c1297d2dde3058b76a93b160ca4e568b80760972b44c03f04b9409e01e90269db3180c76c4f4b80723d2a7fcc03d1ff153ee07494faa96b06aca5a54638462518a2eac5bf0ba95786305968884e7061c1394f07853a3c1a77ac0431de954861d695e08bcb) (ReplayFast.packedGroup 6 0x4ca43a187350e821cec32f960b26e22ecc71b8e771cbe12bcbc74dc986ee5f925d9cdc91c7513f627e835f2792022ca728f8305792d8e5b3836516c51dd60d18774923f5f9c1b2891489fb1cb4b9093c909fa271c3298735176624845e9891f16d22ee45e5874f30765e0c2cc85d710fe20141eb83a9175a5b8cc304bb3a79213f44e386530e6a1924a088935172e2dbc49b8bc5174a2fa45ef8751045a1aa42e284af17fe50641d7985710061fec41f960129f62ecca8f8bf8a8234f2427e808b0ca64ca4bc18f830cbe582cbc74f838e861cd43a0873b26e1271e32987350e5a2ff45b88b9917d65c845f0859917aa12d4117893b178e1d4c2eb887310fe20dc40294fb07ae2feca0881bd30c113f639697210e6a1d0c3a0873b26e24f2404594e509fa0d7c15e44fda792582c32f87350e861d0439d93710116194c994808d00ea192427e949b138e54bcb1885532f1e5e0411996772cfa0ebc7c196df02f6366ab3ecc812e663232b3bce792e663a2ab18c0750ca61924a4d960b1b91271e9e480750ca6022c04684fd0c92526cb05865f0e6a1d0c3a0873b26e25394144811d022e0b644e3549ba936375c6348d8b2ee638e2a4dc5bf046a1d3ca4d83bd0d5205ecad597092b3a5e04bc8878f2dbe1c04440549b986e35ccb988d8e938f194c9da80d5265203fc3a187350e821924b9a89c72cfa5e3c525978114b25064a5583b90ea208cc0a4934d2936617cb1898590d1a1a7c12c85bb0f6615c43e99817060a05f4b99967730725b7c0e68c80938f271c4b1896714fd271e32989c728ee29fc0ba8a192ee22a124e3ca1715020ebc4e357358ca63726bc78a4daf0212ecbc884b52e6231ba27ed60b0cbe1cd43a187410e764dc4329932900ea60145268dc92e6a194c324985114fa35a473b8e5f09fa03a425798189b9308a432f87350e861d0439d93710ca64ca416c8dc930a238ea6e4c0bd14fa3724c0394aab0a3194cc2884b52f1d61ae3a48e04ad8b4a44950843b2515271eb6f817b13a25b144e349d7943a0d8c4eb57e994360d8c4ea57359b1a376471b8e131c3e05ec25887532fd129fe9a19476949b287453f8a4d2e6a275a3dfc05f0f7d61861d19861074961a61d48d22aa4b166ca92586786263bc2c32c2eb30c70b1c16d569f83625a7c1d1586184ae0b5418c9338b0bf1d0c3a081472e2902ee16a80baadc706e4b7144cb848a03c4265812ab0bb0d64159835cb0b702d416b56bbaa6e1fea227d6bb089d6166021803f2279615e3a883d6b09f31646d583ad1c0937267018e911b92324cc27874d2a7d614ec298c7b30ab0eac6215853ae620ea46df5851990637c4b988e7ab09f558c74857b9828a05ca9e4c72d27925ee4c26c65f0251612e87f92b9301f11d4955434382f60d0abdcc2d901b603fc3a187350e821cb439d865f2a4651841d286530ca24dc402696bd2f7138ee71d8c6b2e623762bdcc2c506be0a24c0780532f726104bc0984b18d20ebc71c584baf225cc4c24c3ab188110de30f8436b08b61142bc584781e2129280dc751203561162bb84f50b753aae01a8eaab08700d49ce5841a17246949cdc03527360962c1fc06d29c960f6c1e983f089610fc858583fa18a110497c583da1724bc42219310b07708ec117823516cd56c613995b0b073484416f91eeae234b1c955844921395826b049711217160de85c92db08924c42c1ac18f228d60ce11e80db024960c630f842ead5b0834b56582f857e0b141bb94e4b05b01c4994582ba33a419c22191acb01b2f1c5c58bbd16ce2f043a7980c9b1305f40bd8d88af734b1c8c797b921390c861398320ab5b5e94ad64a4d94ba28dc2578a4cb05327fc50584af140d609e52e8a73146e531c4eb57cd841a5f328f4c61123d160965e2822918b1602633f9808b0473084a588c529e5b4bf496d930d1e5a4c3ac0bce551cfa32342cf9816b04312d42588a289497292c52d84af1469607e2d1858f1cb160768e682df2401606e4d689d314b628d4bc28a709f9337646fd8df1298e360241dc6a70822124c41d883710ae21cc7e496b0b03338dc73b8e89298e3682c0bcdf91caa3a1c7368d9b1b8a1d4435497bab02b1d0c3a080ab815602a4112581380d610cac08cd5d1a36351ca638d62aeaf5d5c3fd580f858a0ddca74580d845e5572a91c20b2a45602e10a8358b0135e8429d5807805600a4a4d9418b00b320c64b8c6b187a324c0bd84b52eed5e06c0297811bba12d46e658059bde37942578dd6b007286450384b1141513f6328865302525a3c39d941909fa154c076820d02556006224904cafff314462a83f9189d5ff60118172ad3b0fd41f98a152d3a278abfdd7bf13795fe63a4859728915fde1b885992d5554be106952eafeb0dc47c157f386e21bb299dd33b2bf15d6ebad8ab2afe31a440cf57ef8b0606949b353b78b364edcae85675acea1b3abf6c6f10dde36aca8f8dfeafd71a4cbac57e980ea52f2b4cc31b2d314d662d69358a82f0daca0b57e7923a0dac4e04675ae9e1a9c33a57e58e7609cc9bf818b26525e842aa57e3907e200abf0c453034a1a62aaec4b508221764aae94b0afbf007c21957dd81d212d4a6357db84a60aeabecc4f90d155f5e11c84b90bb15f56150906e9f0705f435382330ea20ebc45c945f0ffe215c44f8f82af771714a5a86f52f75))) (q (ReplayFast.packedGroup 6 0x1cd43a081b30aee079c1124701817a08e43a785d910f21e04b9c8075057e60fc43b889f10e616fc32483b905fa5aa468b86a91362220436587011735345e39a87410c92345468f8d170756557c68784530362562c68c81e70aed29ce05e8a7f0ca612d41af82390e9e176443c87812e7201d4539573984720444b9c80e701ca2e42ae9d5d317a112d632985cf01d65f9425a575d865e0cc434f817291ef08ec2ec44b5896a29fc32e80eb2eba037406b95b1058a5d0c1fa83f11192239403a8ef906e223dac04c2c5057a0194bb8575d8cba12d453f80eb14ba173c124983b0ca61d3c05e982f2e8601d402297af01be60540ba818b2eba2b645578b0f152a2c4c57e83bf01d2068c9fb575daeba0dc41e58a8b2b2a1dd4549575dab222a9cb988a8a896b194c2e780eb2fca12d2579caf32b332c041d58b3895e7173c258975d07562d1254fcad9161e2c34a7d8b1491ef566447b44b586ee12d246cc8d91362232238bca9513622baa25ac6530ca229fc2e7865d01d61924268804d15e65dc4b478021003e018ca3b9419096a2a7cbc7871715d92bce3298651051260bcb5e805330812a7e54f89b115e529ce32e8a72ae731d3c2ec959110f2080cb9c55b19e421cecad89743858a0af403294e4a7cf225438449b18e9e5d0c9f3490193622402bb6c4bf09723912baacde72b0b0bf46ab4c2f98b60bf46174a7f81d61cb4bcf8a7f2c5e2a9253fc0eb0e5a5e7c32986510b9e197405e873b046a60244d789b12aaa35b43a58a7f058a0af403a804500ca0a1cad8958501ae558cb794a7fb01219741bb975501ba035c53f4dfb877e0bf44408d810d5637ea68ecd39075634aa53fc72d2f3e26c44d786530ca2192468e8a7f305a5db2baac72d2f3e03ac6b6874b0ca6555411a85cf0cba02f452e9563305e01d4b799585ab0a0bf4baa56f3ade6175a6b6cd6d05fa381ac04c23501d61cb4bcf86530ca2173c32e80bd0e76240457288ff16322d74c0482c5057a011403282872f5e56c4583958d166e035c1d585970eea2aeac04c8ff16ba194c5a180e90e5a5e7c58c8753077e08d42e785bf0e6a192439d835f06ee2be40bd980901ba035c234958d166e165c2eb96b510e621fc20788370eda2014a7d819d07ae2d541d585790aee2c1c2d683a32b5a140ac04c35f15765cc45ae46758e9e19d241dc14f0a0912d658c8b0b15b22c3c58b8b1301d212d43a7883ab00f2d142578b38b00b0bf4ba957e5aafe4b7c58e57af8e6a1cec189980b07455e4e354836520355bc6b78979caf13168c59b578382ea05ecbce8af8acfb06940d1967caee70bf4ba996b6ae1f017cb875771808a0242548d77115220dc41b58aeaaee32c64552836315f15ad63a596549f9308e47e456a18ea25ad27e4c74f09825a826b2c2fd046e615c5b083af173526c650e82fd13613476aaa8d1d05fa3f246f884b71bb13476aaa8d1d1a92357cbd78d64935f286c17e89aeae6b23ec47e9418ae432c641bd96ab16b1244648e82fd12215c064cd82fd13fd5bd63a7807f098252fc10196f489ff0b7c27f567d960e59dea8f8b549a8f375c17e8d46accf2f14b18c2fd172d35a66b482fd1c0558be5e382fd1731526ebc99810a823419c220919ca793051429a5373802e009406f51e7875e5fda539c0eb14e53e0e8868443224138ee85c9835253137266a382fd164d2fa68d29793241e4bf48a384ff262529cec178a5d802258ba52cd26b25c64ba427bc67126e50dee5ac8b5d0b362aea075d5f109ee0dec06d81bf2792194c07f865f27e603ac14489c72c1611a452c44f786f6036c9e484f714e657c452e4a738e76094c12b865f2a5e0d7252ed3c906f6036c11e81bf0ca603fc144865f27e65a1c075960b08d2296451f8a4b2671296696d911725fa469423a860b019d13de27b80db0116194c994865f2a5e51da27bc0db138a57c427b49c584aa0b6a27bc4f701b608f4329808d00ea192432f840d27e65a1c07080eb08d2292c4e280ec9497059c0f544f781b6194c04680750c92197c9f9952f2d0e0384075960b08d213dc4e2ca3f138a609a51fca4b304228ac25d8a3e938b4b6c88b92fd303611d4ad589c489ef1944a0c80ed09ee05a4c04815086f757c41bd4a4d8e6a1cecbc444fd8ef603321e8d1e70c0a599a1bdd3c90116194c994865109fa293432f8dc9138e4bc41bd8bd317d210445fa437b8e7613f49e48653149a0f4432f960b0e5a0dec4e38e3b06be5efc96d808d0e9e60ec2ec8873106e29644908b8d2dca2f34ad894f908ea035488b4a598ca6194427e872d06f6293432f8dc9138e38ec324980d07964af24e3d78317a62fa42578bde87a329349e484fd0e5a0dec32886530c922ff45ea8b7117322fac4e38bc717c260ecbc180e906be0f442cc965508225f945fb4a4da79213f4396837b0ca603fc1448a5d0cbe582c5268371060e5e043e892db0f6223048d24a4d8ca61cb41bd873b011a293471d8a59149650641bb8a732b6129365268e3b86ee4a62526d781149a5e44b988c5f096231825d9c43b270529769e484fd0116194c99486510cbe372452e8e371cee397c74484af2e0129769e486530ca213f4396837b0cbe372439d8bb306be5efc0468649046a2974a0c832114e70354a97979c94bb28744d88a5d146e29cc1e8955c97671cb41bd808b0ca6) (q (ReplayFast.packedGroup 6 0x57324d7c653168a17141dc8909120a08a439a864907522c24acf8b3928322beca8f817b2fc22d5a47fc0eb0ca62a4c47f8af9135e1c5a57cc4b32ea926be32980eb1526240425a89af0cbe43f40649754935f26bc3298735075e0eb416d8dad0cbe5d549aa94190192547c88784531c0123fe07586531526171438b82290e762c64572874d075e03a447f835f15225ebc58381a30de254dc45597892bf123fe075865315262b94074871716320ebc3a683b911fe1714480822907ae200ca0c82290e6a1cecb3e820902f65e0c1bb8af887a3192416d865d0cbe0b1c960918d05d6098c1e84a939686357c17e8df08e2f35b45ae437b8e5a5e7c1bd426b80be09aa1bdc7171712599c38b8b8915ee194cc0a837b302e03ac25a8a930c921cec1188d1b1b5631646f783bb075a068c37885c52d9235a41bb95370f2e6034afa8de49a3708c4c0a83b906e20bf46168d291aba0ebc0d186f10b8a22e440187fb041205ec68d83772a6d2e2607584b506f61c5c54986530e9e60ec68f8b9b17120bf45de8b671756359625c94e097132d845c48b910b36528c25c85d69a3f60ec1bd874f0b7e03ac25a87171526194c32886491a3e35946be93fb06be0dacb3b865d2e4e29cc13196bb2e9e30fc4399601106e1a9cc118c57081e4dfcbd08ef8ad7703949d688730f926192b3bcc352cee4eb29fdd83b1afa194c32886490e764fec1bb97bf0cba29cc16280752b2205d4bce96bb12a617fab5dc0e50e9e4eb42cd88770f225bcc0cb80c9039254946d353fb877e1d3c2df96bb187e30d462986f10d524fecbeb56bb8e9e4eb443b8873113e59dca5d80d31b5218ac25c89b0acef528c6b74d7d98425bdc6904d658b7e194c32886490e7637cc6d78c5d01ce12e4beb83bb03464fdc4398dfd106e1db4249817502f6103c3e7855506ee5e849bf4d1f86e20bf46b29731183e309c1d58d1e9acb30c46968d610752347e25c96b69527194c32887352b3e0b6c32e82552e860d7c5499817135a35a42ff86a92a3e0c6c1d1819d2cce2bdc1de87350c9208c40bd8d1f1a6e37fc6f797ed0b820b2a68fc2fd2eca30b46aa8d67020e0ebc2d181da95ef381417e8d6a95271d3cc1d8a73152656542eb887310fe20dc4028d65177a24745dd8b8b0bfe53eca8f8bc295275d3c4d88873106e1f3c54989c11a32547c2ff4a9385fa5cc460e47cf9b060bf468f471786f6194c07586490e761c5c3e78b1715462b8c5ad8ab9160a2d04ab883712ede351c0d186f10b8a03a445c83772d751f3e38b837b0ca603ac39d874f30761f3c54a8a8b151e2a4c5538a9b2ede03a437881a30b3616fcb3b97308f9f1d3c1448af72b6235f45578ad9060e2c3c57e93ad0b360efc3e780e903461bc44399367025e555c3f494bb02ee40fca904d7d86e25adcb98975a95ef2c6c5848abd075229fcb5b471786f6194c32884b501d61cd416d865d0cbe0954acf8a910e2e2c5c57b8aa316b62ae41d78d7c8e2f1c5cbb68a8b11922a9c54d8a992b2a0ebc2ff84b1257e547c2db576dae425cc4bb64717aec61c5abb6d75b13622aaab90ca7f13622beaacfc3772f5d0dee32980eb16b20dec6178d6d2b3e5c84bb688a8ae435c8417e94a31a555c86a518dacab3f03ac5ac8c2f1ada166c4d789010ca6194425a87350cbe29ccbaa85ff0192547c2db911886f703ac5ac983b1202194c32887350e762aec58c8ae516ba2d0c1d780e92b3e2c1c5ae86f11576068c58c8753075e0decc1d85bf2e4259dea24835f152254dc439559f91fe56342ff959f2ced5c4e0be97132b35606e9bc982eb00b08cc1d5949aaf7705bc0f956f7a9464eb2a3cc5a128f14eb63a493acac63534c3f488ab2bf215ec2c796f6ab635dbc55783ad15f952ee3f087e92b520b7ca69533ba676534aa4dc6a906d6406c3158d7d82f60daca5d44b58e5a35f468b84b497372e6c17e8bc89a2f197ca4344b58e5a35f4a1984b501d6345c5e2963115454b36a4d88fa9a2f03ac6be865d01ba035c25a872d286626b468b83772b61345e07584b50e5a35f4a198b590ca6197439a86491a2e197c16c95892e860d7c15992cd1a8d526e50b82fd13554b3632998150ca21924bb8968f00c651dca4d98052599351ec0b8b1716822d6c57b8b050466171435483ab2c021fecc2b49ad91fa26b417e8a189a2f03ac25a872d1afa50cc5ac8653276a194432e87350c920afca72983f00d2345c32f82d92b12351cbdd58198f1a22326a3c04d2d7a351abddd817162e2d045ad8b3515ee2d4c58283b92f75605e3a8986ab02b039c0728d5c9ad335fc17e8d1a96b335a45ac5811808a037ac06cde50b463812bddc6a90b165eeabb2c2fd185a35ac6aa97651ab9602e58a81a5155d5dbe1d583af155952eeaff94bb2dbd5d761bb972704ea17fc18b975cae7308cc1148aae9afb03ac32e8d7cad534a64bb793129afb297476b982e896b1cb4bcf84b494ff2d142588b388e0308e4ba744b58cba194c25a8a730e0208e453f874f017a176443c87811a9a01d41624d4d84720444b9c80e701ca34cc1b88b9094e712fc25c8d4d05fa3772380ca7f096a29cc32e80bd0ca60d7c11c874f0bb221e43c0973900ea0afc4398837276a16fc3248377305e60fc03487011a2e34641de86a9136222045e486ef178534666ba8d111aee53ec6be4d178e86) (ReplayFast.packedGroup 6 0x19ac118974f10e620dc4d8874f0e6a1924ba18d19137626fc6ba8d7706be4d6478880c72abe564420697a10ece11d493447178e6a5a64be189c128310bae329819f096a0b6c9aa82c7138a0f4439694330cba29cc2df88d50462194407587350c92240438b8a932aaa5d5446485ff0e96165cb4c85d71b5a21cc37887c9106e0baca7d82631c025c9c78884f91bf523561e882310cbe1cb40cf94330ca6194425a80eb0e6a0bf4ba988d516b226b49668af7302e0dc42ff8d552d320b6c694935507564adc87e985708ee1ff444a95f891ab0f4432982fd2ea608c432e872d033e50cc32884b501d61cd439d82db138a23241b897732e9e26c443b879111aa0b5c00d8027305e17fc03a959d02ea237c1d597d11a1d235639a96992f86263ca0c48c992021c5cbaa85ff0b2e5a646958d1d2b6d0f4632f872d033e50cc329865101d61cd41e88a99154e2a5455188c9151e2a9454d88c70b2e1d2411d84b10bfe175c439883729f253ec2288aa11e224d6433e955b15390f46396819f2866194c32880eb0e6a0f4458b8ad9161e239458c88e3046a5d8cba785ff10e620dc54f94f908a23c4426984f91dc62c4a1e8c72d033e50cc3298651096a03ac39a864905b627149aa83d12b1a0dc446a8b5b166a5cd4b4c8b051a8e0eac1bb927b08e243ba46ac37126aa1cd453f88cb0bfe5a64c2d8af32d5615ec2c085970aee2cca465c8f1096223b21e8c4b5033e271416d823301d60a241e888d506e2232a46ac2330ca61cd45ad8b412e6a2be41d596991609232e119865d0ca6194439d974f2d6e26c443b879111960b5c00d8027305e17fc03a959d02ea5f44b9083ab15d1232e39a96992f862364a0c43d1938a1cb4a1986530ca21cd4324890116b21c5c5498ae5166e17fc3a580e90b2e5a64b5a85d7160e103c43983ab0f920f423e7c0c90b32519a3d2cb6706f70bf45b0419f81d612d41bd819f0f4a1f3a440cb9105fa2ef23e7c2db0cba0b5c00d981a8f4b194c32889c50cba197c483801907de008449080912d79067e396979f033e0dec32884b501d61cb439d87a5185e197432f88cb12a2254c2ff888106be1f3a440c65318a6314425989510ca2254c2ff8c5d0cbe197439d8c4f2ebe315cbd38c55080e5ffc349859d1101232e32f865d04620dc417e8653184e17144a2894918621d4432482db120e0b5c60f801300460eacbae98572eae3072440d6bd25c24b74b4793790cfa16e42348a4c8f4b03ac25a837b033e2abcb9c8abb06e2197432f8653156a171455e8aaf0e9a232c466864905b6241c55695b105ae615c00980230ff65d74b0086a91555099e87a81072121081e2d48576833f081c47f837b096a099c440819f138a1e943298a0b0cbe235450347a5896a0dec47f820704ce22043d247cfade25d0a3d2c19f0e9208a4329864905b6197432f890705ae004c011975d0f4a0efc07287cf0b8a23546d396eb1ae91f3e3a48d771b52377437894bb0b4622ac38747a58cbe241c11486531a4234cc68887cf0776068c2e280e702f61e920cfc6530e6a0eb416d865f26aa067c5058a072d3a03242598453221d067e16d82550cbe19741d682290ca6194432489070bfe348416b8da913c227746d3866b01ca004c00d80230b8a0324259982f2eba436488d80751ade1814088836b033e1dfa440c2290ca60dc417e83af11721fec4778881003e268432e982f11b62672477c653134600841d7865d305e267c46dc075019259fa440c7e90f9f194c16d865f058e241ca698d2711aa3492133c881144a194451085ff0cd634ec5118a1f0ca637cc14482db0cba197c9aa89071bd20b5c06484b30026006c011911b21b2443cbae860504b611543e794e50f721eb413390de91030bf444088da91bf05d40bd97d10f9d236e3298d610cbe356446ac0c9096643f2440c9b513660ea4696865f120d081e47f837b096a03ac44084ad11aa1d24481820711ca238c329873505b60b1c9aa890715fa616cb18420781d612d447f88d5120623bc2e2822906e222e43fe88950ff61fa43a486510c920b6c32e8255058e534c4d7820705ae2c0446d88df15ae238400980230b4617fcbae87130cd65fc457449af896a0b6c12a865d01d62204256837b0e5a567c483801900420244a7449078ca21cd439685ff06360e8c105935691df08a41b888b90ffa22543fd87e90e9223ba481c7490452194c32887350c9256c41d7959f11c62b6458788e515d617fc1df80e90b8a547cc058b150dde5b2246ac88101d6194cc038b2a910323fc11484b501d60a24481890715f226ba103c5c50e9208a4324820701d22b6446a88d315ae0dc4bf988b928321bc456f87fb11021fa435395212f962b8257cc6530c920b6c32e865f04aa4b0487e918d26aa1814125803b277e4adc3d787b70f660fac050877b0fa60334182830708aa11d4074837111724aa440183ef107e5064249866b2c4126be3a482290ca62c3c1b888b90ff61ff43f4889511df194c47888ef0e6a0b6c1638b2d2832534c2d18b032ad2547c59f49078452194c39a95b1075e567c4718ad9161e239457583bf01d21714a0c817b2a3e2a7cc059546920708a4329864916362b9c5a2837101d226bcc2b8803107e124c2488653168a24244838903120a197432f92c121fa463459c94190c0a4efc30784550cd6))))) (q (q (q (ReplayFast.packedGroup 6 0x4fca775cfbb1dd611ec7da52958a924a4e0378434a51f1ac42a94da181de53526bdd08324c61124921429b9af63684153829b22ad49ee3118744a4d33b2c17a865b3061499eafd802d285a019417a51d785160a7c8eb524f802e007c0494f6b8a7e3dac29b47cd846e0f62174c5c5077e193c3e682e8a4930684089523d8bf25f7a8e2c237022251cc1eb51318bea604a687cd0f248a499c28e91309af748ac6bd916c80d710d40359348a317019c0495187841e085c06d9693149605b407651638a120fe420392daa2b3013c206513384ca46e24d7c23b135d14a62949034a25b1d5c9ab4b5d8eaa19a20b2c60b0a2604e4b0a4085820e2d74042415f82ca00140af511b84960a3c02a90efac72096286fc20f013143661d58c06a1af3c54b4985ba9ac30fc46b050a18172593cad7802ca10f302466783ad1969240e481984ea0e314745ac50699c72375c1d78c68a0c34b1c98c9121260e4c8497383cb08ea14446ef49bfa51e26fc946843925252c160f48b04a0bb1d3cc0b4fed84625ce27efc6b52f913e2635b979c9eeb0dacb914f378df6547a700c64f296137ee37c96989b5b1af4b8146998c4e5b5a20ec5c50d310fa61f4841c814709440514dab8e923cda6d4c5cd1ee91d9e0bd87669afb35f445d4b9b973636ac6d48de69b570d841b78d949b530da46ba4da1a38a0a348bd4bc3978636841b4836f1ae536866c683611bb135f69cb835b008a54ba6bdc291236d35de1b6836f17e135b68f2828d232d358630f85fe96372c6c6b68d611bcd35b61b78373177535a6972911f08ea4c126b0c36d17c1357e00a801d012935762898b589a9b4b6c6a3c47f222d34ce00b801f012934ae9638445255534a65bb92e69a4f019c9944d21a22e4bf423a92da9a3f11b49174d1da2ee498c14891c09a3710e422292b4850701941414d19842a15d268bc473221d344686c846d21ad2d8e5b190d298b3316491d4d0f9a1e44cc28b912c9a1f146c28c924898b345bc14891b898ab0dbc5fe4c3d81de0492617d2a1052e4752140c6210501309e0be8d7a96c305ec0be8d9a95cb2d845724c1d87525aba5e1ccc319b60d946544ba59986336c1b88b7c9747330c3af8cd883ab056c0ea4b9b99d233141b28caa972f33143af8ce6972b4a64849844b25412e4e11a943e972308cc7c44b89814e59225b7c3891d4d2d8e8c4847523152d86bb397792da92d769cc825896b3230430580432a292c1e583838496830a849cd4b1b96fe33a41b88cc496272304a5c95e0961f0cdc583c34906690ac61588b0720d2417414d9060960f2c1c153828d20e12c1e583909485632c3c1588299054a458a587cb0f22b20a748c34b0f85520a3c8eb42838c420a0a583c29120d52c1602585252f712c0e84382a720bd2bf6337869695f7420c8e08af9851e45da57bd24d248610f48414a939526495a579d24d2106110c9314aeb99a22ba666984b119b12b968419263053a4702570cae12102496c224924095c32b84222844b20f92b868438447248d2b6602a95e495af420c8bb82a924c52aee8499185051e4752511c3a914452abe94d91d3053a4242556d1d525420a748494a9f953e428484c844521352a7e54f844b08924aa254fd2af088e4b0254dc36517452a4e841844724852a3e020851d278520ee344883a94ff487c910843d20f1277692692430876498a4d8c9dd1362491c21c924e93bb4904925843b24b5241e48389dc8eeb08bc3ba4a738b06392a511c1a31d25287e116979293c30dac6bb49bfa51e111421f928491db26fc47649ddb07660924ebc6a7203526fe1b88b62923f08cc49a48d9a78e23641b88ba49193247c46449bba1d2490c929917708ea0576305815c936b0d941b88ba0923f247c1b897e6936310fc222923c935f53ac9d449ada44e498c36292649347056ca7f499fafd224e2489c37106ca244a4c7c3772f7e3fb24a4c3772f7e062cb81979d1fbd2446106821d024d243e487847908de4a9a487d2bb08da4ab2483d83b046608b45b7490392060eac1d78c4a9207372c1d48c949203053c29d48ff85a25622478c58b05d523be05e82da91db30f41b18b70906320c443a48df91524e7ca6948dbaae616da46cd3c71b4123560db98448f7f18543df48c993ae24ea279c4f30b75220623a92948f9f5d5459b4741ab622c6a39bc49708c91c5e3a1874105ae616c0588224896b08e43e7419f8d26164caab40eb8e5a067c68b80ea87a316aca2e42eb8e9a0eaca5a947d2bf103ae396819f2866194c32887350cbe0f440758b9b2c5e2204488874905d6246c5c58bc5177617fc11c8a730b2e175c439883729f653e45e184511e2213cc33e955b177d0bae39694331102039cb17874912221cd432482fd046e243c5cb9753171e17fc2cb85d710e620dc248845108a62e5478884f30cfa556c5c940eb87a21974396819f2866194c32884b501d608c446a82eb16b226b49668af70bfe1cb4a198def0b8a605c39a873b2d320b6c6d5935530b60b5c00d982f00ea1c5c1bb83172f3a0cc499a869f0cfa15e42d847178c925d0c6bf835f0d5205ecb00873685d70f44329872d033e50cc32e8a7311aa08c432f8651096a1cec16d89c526aa0bacba789b110ee21e43c887810e2e0b5c009809b0036009cc1785ff00ea35344648377062e5e74a60832e9193) (ReplayFast.packedGroup 6 0x4da400190390b7e186400b8a4914fa27449a384bd11f6090c0d985690a6a299c7a08f128487095c2de81fb0b7e08941d3823d048627cc4b18a1707525e4a5f3c217093a15e247cc54f0a9a087439d84a8912740e447c8be70b8216fc73a85c31d0e4da46cf800311263a348ac853b2c1640e447c8be70b8216fc73a80030b863a1c9b48d9f1c66224c74691590a7614e42e28e71095a39642db804d097a2d4c11e93c0a2b317042df815317f20dacb0a4e9d86d64d6a449c5bf17ce17042e18e8711f21ac42a8889302a614ec2df85c11c6612b472c804d2c1612f44888b52912723e436085092072407c78e866f09c6211c44984091fce181c34a4e758b8216fc73f901f0a2214547f391591e392f9e5f38e738eb617042e184ad28c23a72729c4bd1ca5390689686b12fa52f9e25688f917ce1544106951298ff53341eb4be7895a179c395873b0d62177ca30948726ae15ec1078c7f26922f9a63fc8f9095a1cac9ab820d0a9e0fc435c86b51cb52f9e2e285c1040207ec38d8ded18fe2cfc7208be71ce639d41b883af2daf57d4a8cd51907ad396e7dd85fe97bb2f7425e8aa096ab396c25e8b549d3b2d3c72984bd1c59056e0ad962891f33a743ad88f8ad77000c81948f99d3a5aec25685e707ea17042de85c30bbe5184a4393570af6084471a96d70ca6539425488f9097a394c52396e891f316f4a7283f50b82170c47c8b4f2dd310a42ff4e358b8a1704100871b1c36375471a8e0f18ce2c9432983af01924d24749955505fa51546a256d78b8a170472084bd167d5aee256820f2a253a76b5e85c10b7e170c74396bb0a8e1714738842914ee0fd481c8e9d0bfd5b56b0581289d3b17042df8e591c66170c74385bd09de1a14b6a8e7f080e3a341fc87551d395b562e085bf0b863a1c2778e7f0d263a3ab5ec5c10b7e17143298e70ad7716fc2e08e330b8a39c425693cb0b7e17042e28f191ce15a769a48f1981e22d4c25e8e589e273c4c7f0851d1e313c4e2888f12ad33128c252873b2cfb08742aa5639ac7238ba789c5151e2554d625184a50e6a54d2aa2c5710ae61cd4aa254ad837a52b274ece9d0e8959d651988fb097a2922b1cc4bd1ca90ff62e285c107f9387e70f86931c41293652684a2ac63194c9a44f778c1214343838afc9ec33ddc7b082df1f3958a61b896158e4a07ec102871b2ce9513e2e285c30b7e39547368e2f097a580c5a84e239c4612f45a34f95816e11aa7a6c73b093615527a0cf410c324d0c0b985550286186c34585fe9e83005c01481729e2f004cbfe46198c32391e35a85fe898b391c3498e4487fb39cc3498e748007000c1fe84c4908b1d5c2ef44c5809a3bf21fec0032c16000c204967d000640e426288450a123b3c8168f470a423c341fe901e908b101c0014827875e533a262c57b08fa1314203480d8a363c72262c5390b82170cb1c43fd909e138a001d67d1fce40e4300800320120ff423d84791dfa02bc262880d0a3a18040019009015e131481696271e2e3d047ca804b03d2037c07f8844901b2034b148f4c901b589cb148f40898b18042e285bf0a22513c271802f008601044248f4d1e12210c0f484c501bd0ff681c800320122034021803d0c0217142df8ee10986210c40583fd2c621444b138f40901b40e430085c50b7e2032001c6010b8a16fc2368003101b2034200400388da17142e085bf0006116cb0a8826acff17142e080a70c8e1182262c0ff098959f6222844b1fce582c76756778eaa4e62b33c7572731592600e8172ac7338342768e0e908b17142df82a3098a211412d5631abc20ff428b8f4cac5f58bc2004f179e2e589c78c562f90261ee446056218a2e40b2b0ac8430985513e2888403289e138e2e085c30cde138ab06cfe7088a40caaf2c0af005956de05480af2691107e2e285c3083d16960e585a489cb17042e1813909c921ae22d881510d505160a2802cab5f1d6c2ef559f80ce0252422c8450f650c3e33b830eab1b0e2416f93ecab13142c5bb4edb8c163b6aab6c4951a394e7601a80df01fe4e727ecc7b91e190c2e146833b04b20c2c3d785f11fb151a611d9468826b04d409981372dd15596bf2957f1c2212e4704555f878a1acc3a2555b8d4a1cec1a3826305e9555605c846a8def1954334861b2946515425380b908d6172c32a83c7288e53d4a1f94e50d6a1bdc3455547899a03bc04c8d1d80e23472aa0c63b0bfd4c9e9938286aa43441c886843b2241347631384328da31b4468e551f8d72154aa4ac6ef08a60694a4a88a6aa2b0a141a88744a92b5254afa54ff8346534caa095f4a9d71824b0654e983465594a6954e58d0a1a043a254d58d6a1d14342855481e711a49aa80f326a553062908406a9774efc15187b30fa60c0aa5cc44902b9203640684c2a963382c71e84111c91528e7b2861b302601c404c547dadda0c0aa39c61d0509519e114822b1531514e5e58b1d00fa3342263c4c7101b2114406543f8cf619e43a253fb82ce05b4a1653eb9d160eac6e24fc181d2514a7decfc11f7a08926d0d46d05b236829e3c6af0d5a17fa9e1c3db04061ffc3c892cca73f08dc1b195032a0d4e6e3ac838127d5068611b81a0a7331ac436f5397846e01f417f81a1834204529acc4c90ca61d6c33452e1b032058a966c2312ad94ad61b893a89f7700942354fb581e2)) (q (ReplayFast.packedGroup 6 0x18ac32082b907ba24d4b148a168487056c2e185bf1d16090c0cd815b0b7e170c73e85c11d0e1c34646880d836605bc0f785bf0b8608f4b1c8b508e1b000c121815b0b7e170c2e08e870e1a170c2df8fd10b463952121c19b02b616fc2e18e7d0b823a1c00185ad1d163234121870d875e0eb46fc8dc5037a1bec1d1832907bd090e001815b033616fc2e18e7d0b823a1c2d6869f191a3954745852d0af629bc3468721040207ec38d84ad0e1a22cc3cf95f503ae2d4423d84712c064ec47eb861b2819056ea57815b048616a4739424382b6066c2e184ad048651845a342438b86066c0ad8e4901fe388a0adc24301fe52bc2bd84ad26ae179ca43820f101a056c2d48e3482b712b440694870bce090ca57857b0336318c6e8815b1c1520362569357041e13141088243295e066c2de84bd101a29c45218a410ca62cea538d4af0486203425e819b0b82392a406c4bd01fe000c2e0871b095a148c29685a926d23904b068bdd16aa36443158e9c848752bc00185c1095a090c291852d0b524da42f3946115ea2a8458a8b2506c6583478995c11f7d090e0cd85c10b7a12b49ab9461041a08446418b488337090c40686c10336142400185c10b8616fc7438a71169e32343518c858cf619f4b1f4b4f8b8616fc74585090b7a16847518653287e1a8a538c19b101a1b0428480030d4616ec2df85c30b7a37ec329943f1d360f049f58df8915706f437d83a2901b090c2e1819b0b7e2fd40cd82432a1e000c2e185bf101a32345378a710b823a1c34687210b7a08040fd871b0d3a4e6c74597b71bf22d3c64293a51b8a387c45588b50fd220141c888b906120d7c1b6836319fe366caaf835704ea4eca70fc70d0b3a3952642c6b31b3639541b1859d1f8e0f5a5a7c5c30b7e29bc53885c11d0e2d3c9f5480d8b8616fc5378a710b823a1c3468721040207ec38d869d1d165edc40683ad1b8a2d3e9e393a48487066c2848243080e12b42f280030d1a1c8410081fb0e36170c2f384a11ba631945e88e3112ab0ebc40644a1a7824d6cb064243833617042e184ad1c5a51845a7819b0b82170c729419b8b7e1704250819b1c661284121819b0b8216fc78c419b8486083c0cd44a18486083c2569357048608842de8003094250fc07885bf095a239c4aa84a307e659d4a274b4387e612b4a274a27a05a11e423e8fe7288a3bf24aac7330a8e2f9a473c0f1044208742de84ad0e8a239c1f884290b7e59d49d948e78aaa15b425144a18486087439d84a10aa5224e2fe86a2904f34245c18caf06d65c1a406c5a12a7651e2262c657085212a2121c6530486000c2de84ad269212a4215842905ef0fcc72d42438a12000c2de85bf095a194c9a484a907e610a42038243085617fca23825305ee13147b38f57101a26ac16f8f84901b177c2b18e410d45131639081fb0b7e12b41fc84791466179ca309487132e27f4473895514720bf4413442ba87e19f44064243895a12a4215842926920fcc00185bd0b7e090c26285ff1676203633c821f0aa113162df80171492289caf880911e25090e1f9867d0ac617fc2ef8a48809f1cec47c85510936152a001c4ad2072224c121880d26ae083c00184c5009e58c2262c003048612b440693570422083444985df0b52518473a85bd190613145218a411685320e47a88f316874cfc59d873b2f6e13e42a84b3ba766391c3a244c5848612b440688930bbe16a42bd94870bce12f46318dd102b738ac39082010e360ebca4995f48007090c44984ad101a177c2d494610b8a000c59d8e3d097a385a001c243095a20349ab820d0bbe15eca4394611cea179c00190390b8a387caac928f168613146418df31cf632140ad8bec9907171410081fb0e361a4c6f88c8317d636641d783632dad387e81c8893048612b440694611cea17141f895132bde2d0c25e8e1eabdf090c256880d26ae084444985df1cea16f43588e412cee15949b85513a6ae08442ef85c50b7a131451e86b11c82159427c94190e892d0e5a2869316854cfe2fa85f90852513a73ac2430eb612b412185c50b86518473a8b3d1c7e12f470c4e758486224c25685df0b5251842e18e751c46392273ac243095a4d5c10788930bbe16a481c84071cea58c2406c75b0485013e0278e748a2b39942d495ae809f1424206804f101a40b42b18f1d0a2a407a8acc1b7005939d67f385110a2e407c2b1902c848717142df82431c3a39d49e0960b1ff611047674f4189f2456273acf411ce9456635a81889e83000c99f4e758b7e17141218e1d08665a3c7a04243912616fc256824307ea456427c8e7514665336b74944faf6e12a410e951f0bfd39d6121889322b213b473a840727833f9c21c8ffa9ceb090c449915909f213b41fa85bf0852101c2ff8e7514914d6e30d96251e2545662e185bf1c5e000c8ac42438006170c2df82431c5e4566a279159267f186c8195159886a58947a0c011268e3c4e7f384471d9d152e10a821d267e15e2121c893095a23e4121873b0e6a126caf78550848712b447c842907e2224c2df8243043a4d242a585672766005c5198a49268e14d473aca6707f23f9a2a5c003206612b447c82430a9616f410f86610e89090e25688f908520fc444985bf0aa21ccc35a8be7269217fc51996bb095a23e421485510d6a511c44984630e662f9c358873f07e2) (q (ReplayFast.packedGroup 6 0x2fea5aac1391e7217b47ad4145808e05125a7c3bd02f61e9a5a4c0891d5a0a547914b47a356146c8d74b43842a0e8a59dc74d034a163c7494af98afe114c57c4b158d6e0c5c1ae4af98bae54742b04af58eb20e041ef4a7197e629c453c8b812a162a74a798b6d0b9e166c5e78097010216ec8614aa38eba0f7a550c4b9115129f637c97b2896b12fc25a4a798eba5e7a538d3cf17dd24a614093f90cd10c36338838906191bce35986e68abb157c2ae86f308b924964948925005929be0cb82332a050c3e09e830e94ab29548ca919e94ab11c423d91928dd30be43744a51a55e4aa421f92a4949b1ccc1d14a27ae3208924e8c7330aa9220644090f121ea11b4879488191024a242389286910311ec4404779807609843bc80ca92ab180c3039320926b0f1c3ad86550e8924ce1e281832e2a24ae359835891f31d440be89332f35239ea8481ea914b1324a9547038766032c1d88703046e4f6a450c08907860f1460382651865203601c81c901a11c961d68da68e4308cc11b8aa28e1b193cbc246e986c209948db469b98e239442cd8e4c8bd3171c2e688a08a9719bc27442c1852a2be2134c2c10bd617a413482cc8583097416087af0bde1f0416642c18582097228ac56f0ad614da262c59b045e555a250c1b3048216ac0f7449f8d62153224ec69b0bfd126e11e80db03e110aea0c8668840308bca37419ba30e4fca027c61b085d000e02780030336056e2968406809f013c2e285c102b6080470d419b895a56bc0cd4201895a066cb2b815b009e000c39085c5040207ec38d85c3085617d424e8c61095a066c2f3804f00061a3439085c5040207ec38d849b09da385c7108dcf12aa2f3224dc4ad0336179c02780030d1a1c842e2820103f61c6c2e18deb1cde2f944aa8514885712b40cd96570bce013c00187210b8a08040fd871b0b8610ac33d867d094237ac63e849f0b52126a24fce6f1cca1a3424f44a1809e3d02215c4ad0336179c02780030d1a1c842e2820103f61c6c2e1842b048212742508a5514be256c4958a0909da255452844a1895a170c38d81fb040217143908003009e066c24e83f50bfd127e4aa8be4893b10ac120820b0bce1a3424e85a90d4639047328deb1cde2f944aa8c7c893b15d439485de8857178489685a90d45090e0dd9158840b0114af2419b8b7e17140278e1d02b6101c2df804f0b8a38742e18e6d0b8239c400184ad09da14b496f960b009a244437495512ae5056e0278f132c1a5a6c9e0404f893e12b4027872b08565e94102933f0336056c3968729000607ec2df87550eba127427696412a6655cc1218215288e15d42ff852d04ae29f450b8a3313a258341d396850c565e4a24fc4ad009e1cac21597a5267e066c0ad85bf150217fa215c15b009e000c215849d8eaa1a8a215c19b08560814406804f0336170c2df8e5508563a2c3ae8df9191a168c1d78fd08857170c0cd85bf000614b42508e2e840b013c3ad85bf0b82013c215820517f216fc2e083710eba37fa102c19b0b8216fc747842b093e2294402889d0fc2066c02787290b8207ec10285bf098a37fc24e9856898b1d74027449f80061a34392871b0d9512761d783ab191e371c99597c30612598c6cf442b809e1d6c02785c10b7e1d54746415b809e1d6c2df815b0b8212b4027872d000619f42e18e871c66396425e8b5301e24d249d7872b095a54bc2a8415b800619f4027872d0e5212b4121815b0856289c24e804f0e52000c33e815b0aea085439585c30b7e154472a449d809e12b439480030cfa056c24dc57504161782215c69f0005056e001869f009e000c39081fb0e36170c2df815b033616ec7458e7d0d1a1d543ae8e891bf237ec9f58e1f116a2014c2b837117e9090e2518be72691066e3ad804e82b7013c001867d0bfa17ec39687290e5612b40ad8be72692118c2a893430eb6000c20385bb037e00bc33e867f0cd6170c0b68faf203e3f9c78e81370a26139c7a9816282b759f4254404f800612b40ad8243009e19f433c819b0856152c2a8442b800616f4b5e842a8337000c027867d048616f4256842b093623e2027c4ad0486127c262849d02b6066c00182050e3616fca66801704aa095c53384ed0a5a16b4a9988f9009e2744b3a8a3301e24ec4789934900ea567c2b4856705720e9cb538935142e5a0c1b1945e898b0fd41f983f11499127e24e824302b6066c00185c10b7e12b453c8e7f14ee148c47c84291c665edca06969c893b090c0ad80030b8216f42df849d14ee127c2628429093610aca0644c58486000c25684c50cfa23e2262c4ad0b82056c2df849d14f229dc12197b70952087424f951f2819127e0ad849d0b82066c2df8e7f00061a7c0ad849d0b7e170453b8a792f6e16fc24e815b0b8238cc256969c893b090c0ad819b000616fc256849d2a8a54d433e84ed0a8e299c6b088e726911276121815b0336000c2de85bf098a085c110849f093a50fc47387330aea13b45338b42898b090c0ad80030b7e12b4262870d0cf6503412a8253149259d4540946d13564fcc4b185a31ec11c362de8003048629bc25684c502b6066c2df940d002e299c9a3870c94df19f42ba821504323d34a1f470d8486000c2de84ed0aea082c10a82191e9a50fc3a286b10a6e054c12184ad098a0fcc0ad85bf0bfe28cc53e960d1e26) (ReplayFast.packedGroup 6 0xf42004deba85e53bc9df4d35afc6550a588c75508552b7e56f82fb05f22c4256fcd3505fe2b7a6e5c5bb0b6e371e2b1853a9b5f23542db4d9f81420332658c6071961366e17f82f915b9364610782f49af33a641974d61a53611ec87c4d47a1a211ec8c14d2d807a180c308964a99070a8c8eb4c4d82ba46125fdd2bd08da4ae25fccbfb17f1312e23c8d46987f19f4a064c0181ae3c5a5fec65501d52fee2368475222d2fe697e847b22212efe5388bbe97ef1cac39d866897eb182c7bf4be582fa4e4caf544378ca610da5e7c0f10ca613349a44bcd8d621542537c6bd2e95191629186449277159c23548a1aaaa515423348998166126423348978ace1192406c04700ca0adc04a4703892a4d1c00984688c8b19f42b185048c8709b417a43b78df65f020e0c0e70b8a1ffc40187910f0608240c881c1021d0c360bd8fd51ee90c2e2d1953e83af068c1d681d683b7163c0ed4131a6220ae494c40a585525c3204fc089043e08841088219013e3eb4b0b901d014a40ac7e681311e360c9c1958f451f7a40dc1468f770c120936b40889882633d1404f8fad2c2e4074052902b0a1e3f340e681390112087c1108211043200fc0b1935f0f161ed444b8f77206e0ca47de828d2bed02967e68131014a01347f24131826240dc04f8fad2c2e40740528fe51df6512c78d80391e964d7c3da889b1e8904c604f8fad014a3f941e183c50cfe0c9400a8bce813f3d147e68309014a3f941868f71049a0c2c78d8335007e586477d809f026217ac776430b814a512c7f2424d861640ac10887310bc63f341868f7107120c2404483c304320f141e383c11e360cd419781ef039a1a341af8c3f1866312c60f88a1067e08ec3a982df07060f6c1268c4c861702947f287c3061600d40a9902b04221cc42f18fcd061a3dc41c4830901120f0c1e383c1206e0cc4383835f1a5a36bc6e58bb705be1d4c537430ba056084439885e31f9a0c347b883890112087c1e1822104320c2c7de832d206e19c444d86090e0e1ed46e5888f0fe61a5c2ca83b2861b0c3401d82d91df50c361e383c32c9e401c7e68309014a3f9404482d91df60b5c7cb8013051609643db877b059e40aca258bcf06690b3e05081cf08ee0342052c30d1e8a02947d680430c16022413183c3078e3f3432183b704c21edc3bd81311ee2593c16b90070026026c00d8f9708ea20340668f1b01fe042c08390131d9a0cb43318ebe826309843d7812f0f82027c1c482cf1d4e4f742f8901d200e0c4433e85230ac604c428246439e8a02947d68fcd061a010c1fb8089043e088410882191df60b2416c8f7107120c2c1968fbc876f40ac7a2830d0086182c39c821908fe0984ac4967b0f6e407478d877b28164fbc2bb96511ee10c367a280a5206e2f947e683350086226c3db88110f5e1f040528fad0c1602241869027200e59445e68f70861b010c44d87b70ef60f0c1e38509061a3dc4b2782d7200e026c23a80d1037e3c5a186c5090c16010c44d87b710222fd481587b50fe61dec3d7812f0f8202947d686711d4202241db809f07120c349f493ed27ba0c4419e833f0c861914172900702761c0c49d939497eb145c7fc4be59e8a3bec7e682d91ee202947d686710086182c44d83890f5e1ed475387c1111e40749ee9007275e589c49d967320552f36ac68f96814b585c80e8be5206e19bc28883f7014a010c5e6832716ee53ac23d96330cc6404a5e6d617203a2f9481b851107ee02943058f1b02722f325f2d617203a0fdc052860b0d1a0cac78d8d790a262f3679c8fcc978f0b7c7d44bb58f821ebc4604b998ac6502a5b8c2292d9524ee2888517203a158c81548398b9653f2324cc010c922ff45cc8bc710722a9449d8b710b360ebc5da80fb17d612e445488750f32504c5e64bb58b3619549a99497058e2ed4a7f8be092772e645e38839154a1924600893b10722a943248bfd01f62fac25c8b99178e546c60084d117c924eea8d8bfd0caa525c5da86f107562f8425f8597291520e65fa8b71107212b4a47483997ea2dc4600864917fa20e45cc8bc717ee546c3a585d710e61fa411e865501de4d4c16383c7127624e4a4c82d301b660cc5da86f1072651d40d58bfb0b92292ca94969297ef19541d5949917692fd66008b99178e0ebc3248bfd0b3619540779353058e1d2ca4c933b17692fc605e95d097332e64a858aa4973330043248bfd0e96535c5da8b9910ea2254a798b710b362f761d695f89733535c3248bfd173253cc5b84b99847230043a5859b1152042cae34b6da9ea0c92324cda1154a30049e78bc70e9a08dc5f0864916e22f741d7941303b62db4ae346498482192241cc59717c119263ad945d274e5814af88be117aa15ec2d58bf117d62a942598bfb07f2039c22986ef0c922fdc26a84110ab620e4247464997f61bbc2298649105e1202324c453106e217ca7d848f092252d42ad8b99081e19245da84d3292e2fbe10e854e97cb2f845f58be517fa2f9e3ad948697cb165c3a585d710e6217c5f294f3178d2f962cb82fd17322f9449d893917ce2ed4a5a8bfb0b5a2fc48b18bd497cf195447f94db05a2561c37c86690c3a4e325f2c655127624e45f28bb5292e083c99780dd2a012f961d592be97bb30042d18b70836f06dc27a8572979f14b42064bcda87652745da8b6dacb2)))) (q (q (ReplayFast.packedGroup 6 0x192c1f283f307ea120438483f907f61444349868f0be64bec44386630c624c0a063cfd10af6239411c85cf1eee282c50384b301ce230c1f2855708a620bc24284810182031c51285b10e965774377850910e621d457c883710be22540d390bd0922156c38486130c9619bc30387ab10221dac20a8402905f20bc41a883710f2408c2484fd191ca3ddc5058a07004e00641f98fd11faa037c1758a150afe114c9824fd59eee282c25982dd07de0fcc3318f511faa28542bf845322264c2ca5d91a29fab0fcc1fa94ad05d6553c4f18953042e515c51282c711bd3f464728a070966009c00c83f32bb62854175895301be5d227e6c31306613f1e21e89fe9f7b16ac1754fb594a628427d6c08113fd3dde32d8f769f53278c37794ad14293e5e01085f705361b9c35982849eef0fc41f980fb09553dc610a820d03dd3d9e2fd802b066e0cd41bc832494d70fbc1fa89ee94a71ac4bd249efa62e4b94288931e934f194c251492f87f24b9211fc23f005600841f7801928ca2bac4668957012224340b9807f125e269c855851320b5269e287850b20a9260e10585e2925f0fbc1fa90572182146485348f58d525c1a175c1b32a9d08fe4af823f041606c40d989ef14ca23d453494f105d6283a47ac23f041623d4a788a0e91eb08fc47a81b314ca06c44f78a6d07563dda47ac23f036629940d889ef042e06745758a6929e6283c49780db11e924be3a9823b0dea201c52984b915f2290a403c3f107e6194c255423f847e2bac53442eb94da290c2c582eb114a294a11fc92f2a9e29945368581047e27bc4038a6b2736283c24d83ab11ea5aaca07835f06c60db417e89cb1306269c35994c8900f08fc4f7954f14ca29b42c0892f046a175443f880529e6283c1d58371100d298e07d9350847f553c5328a6d0b0224bc11a823f141e4e6c53585d510ee1f8c5318befa65650ca531c30906263dd44e5423f94da24bc24d88f52a9e29942c0823f14c6054c0f7820f148612fc3af82fd29b2269a531c58107e20fd48248a6317de16048248a6307e20fcc1fa8f67095a12e47b84f6787e20fd42c0904914c63be44e5817b047657743af887705fa1f8cbd2955b134d08fe11f836313960c4c16c839e847f553c532933503e607c40a9823f048224bc5078a691ece27bc53685811f2e0d7c1b8836314d6272c189892a9f2f0fc41fa90490a9e298a7bbc3ef07e63dda7b3c1f1048229a4aa78a6507de0fcc7b38a6d1eef160488092ad257611d45214f71ad32294a7b3c1f1047e283c1d58a6c9ec306b40b381ee9eb71a9c1b895cf0a021b2a7abc23f03dd3d4e1ba8aa29e373c6c6734f4d9bd20bfc59c4f45965e0bfc6ef4f19966a0bfc6f2419f8756067a77dd5812a853a86765954d1f3d1bde3aa80ef2a8e1bdc93448ad9d42019c1f88097012a34cc077804724d23bec313933d161e22b49b44efbaa9a4ca417a4ee98a462c3a756c7450ada35f2694cd292359236e46d85ba9d470eb499d4ea18996025a73dc49508d1366e6cd8d3105f62c326bed4e50a09331e66182fd1935326673d8ac897cb51443344aeb8eb6517240fc1eb03623fd2265d50b0996173c03380950092011cb6696c7103e1a642078cc717ca3e7c78c8dad11762bac64c823b0ea60ed47fa82db00ce10cc31193290b9e40c420784691df622043328745274a0e74b4985b71d592bae2e784ad08d22bac440977c97cb132c40f8cc71d461a6475084cd1f6a19a43958be51afa3ba478d84bb19ba3d06b988c0a9e373034b988cea9dd3330c25d8cc49afb207c2668ea11d4619a439587290d322f9403396c72d0e5b347fa83a306260e1494c4be586be35f2413c31306b9133e31186bd2c49132e0338095008e34ccb6696c71d46207c34c8075081e0fc4a858cc709963e7c2198f190bea36b441384cf0eb610aa413cd0919962e0c657875104661aa40bd8ee9104d132e2658d0919962e0c266837104663ed45f28c171a1633fc1d78f192dbe36b40bd8cae9e330e1453783131fe902ee0dc80ba9e274b6c989851d228d331e7518cc69df7337c64e932d1c013b361d595f8990f15fc2cc8591190d3afe07884cd02553ab66488d689d47207ca284c838b3608bca454c2f99065b846174e9bad9a11a2663c6990da1208e2b286fc903f3a6c09195bb1d36133426784ad0eaa5a6c7cf881f0d424e6240fd69b0d3201d420786d11932207c64d8ca1194a327c64e844d1046174240fc81f19be33845bf8ceb19ce03a432782330e9a164cb2a481f998e33646788cf91c02207c2264cc78ea608ec6638e7f8b2e164467e4cc79cfe175c6698ced10ee20842264c999932331c6678b7b19963314074864f0b2e5dd2226c3f9089914f62b6853c9d371d547508e9b0cd13a863298d269d37019c1f8861b2d36589407886530eaa5b1c699952f025655045e682110d0a20e2746c0672d8d3a263a582351cfd3536192832e83ef166c0fb83af2e7e1ff2625cc4b1a9a11f48834e7f81d2193cbbf4e7b998a0bf464e4e75ae622aa24b7c975119e0bf44b740ab81565e52739d12105b2484a738c67d066939b635e97a29ca7333465f83ab1a193926b6791a49c8f0b4416d4b47968e449a71ec1e92a5538d6aa684689c63465c8d48513224d38ae8d686c5235d388e39585509c3f55349aa4e1ba23a14448914e1788f6) (q (ReplayFast.packedGroup 6 0x49745fa825d0656135c26c87af0ee2486a2fbc0210bee270c14380c706c640f23d5c3ef2486182c84183f115ee0b04144924d00ae0fd492e835f07060ddc1bf984317ea28dc4e181d7124214442898751046e5d62160c0210bee25ec8bb82c105520a948e09263244e0a141bc941c8f4f5b4c14597d48e33182c12e468f87e60fd4239850b2601184e70d84750c264c22318d80f21fd184e1f783f307ea4b5c28893008ab71ccc39486e284d71854135448d87de0fd4226d42725d24544289931a853730bc14d423f8afe5e320ebca2503ae08fc2568483300508fe0eb8a19140e165c3a5844d12a6031c4ca83f1047e0bac50a855b10e620dca7d8a0b2c06201c47289ff01c24cbc11c80bd091a5bca241c3f107e6269a11fc1d7047e155c2d88a07089a254c2ad816f0905156e0eb85d11431120e0eb8a190b2e1d2c24183ef07ea21d444a97b50e1108fe0eb8a19140e165c3a5844d12a6120c1f983f5142a52b42d68a0f047e175c43a88950e121a343498a1d0ab607a47b3455b818e009c7fa423f83ae286411a891c83af11344a98fbd142a281c11f85af141e0f84505845303ad08fe226823e89070fcc1fa86f11f511136241844d2be22392226c3f507e6120c1f08a0b089a52b44f180c7132a03a450385a30456032425983fb0f2e1e7441b8781106a38040888fc7090d120e50385a307e22864241874b045e580c40388e501c2032425f96f313fe123603f891c89072864117874b140e168c063899507e60fd450598030bae21cc43a8837112a53ec50a94ad17ba278a226ca15140e168c06389950912114c9dd8865107a60a4a7d43e187e20fcc32984c90945031e1f080c72a16254c6d08a1928da0b1c512844d11be51644f1444d818e542c6d08f773005075e50383ef07e6075c4ff43e1818e542c51280c72a1603bca6c89e3047a036c61e8075291e12b47bb8a0b07e60fd46d08a07143227fc2cb85d110ee21cc410885f296a28541758f110b5a1ccc507844d08225e9450841d787f24b5a063c0c70906075c1f0848d0af63ddc9e794f312ba25b44b3823909721d2c2eb88770f2229e44a1890d2c6e255a1f0c1d7018e3d4c1f044918f0221e42eb43e1a9e625321a8c3510509075e0638483091a075c1f08f5313b50f867bb83e11ea627221f0c3e1279e35947a989d287c3535c7a989b883af1244a6b848d04563ddc01085f707e60fd419c83bd02f64f3c2ad81d713d627d42e280e7097222a4439876d033a06944f885790e521cd4bcf83e1050a36420ebc17b077a08ac2bd8f7703460eb40eb8a5b0e964d9c9db8101246d075e0d1817b077a08ac2e280e70eda08243cb87ed03ae534c05e98628ab708ac53089fb150a171407381a309722d3c43f96c115ea2a22248c48d1eee1244073892c892312342488f53122912467bb855b29ae12440d189188ab7171449644919eee124443f892d127e4f3c550893689230ef419c94d7045617ec01085f707e20fd43f787a702ea06042488285127e246449894d30aaa0b1c39d82f0892317ec2fb83f107ea24c42aa872b2f3d123e1f983f513ce52b4518448d891a4f3c47e448d8af653cc46694d711c21234247822f2b422422247cf771195123637889088907120c06344858e520f82241ca790eba1954a6b83c70bf600842fb94f11546082c10782132a9e026437e9514834f069c2d0859b14d1069e4af859312cd031e32a81a713c6391c7bb8a0b018e28640d389e30906281c1fa83f3295a2854229802707de00641f880df292e16bc47f821d141e1ccc2aa8a1109aa4b541fc89fe8907281c1fa83f3295a285422988e509661214246910f090627fa246c02700322bac06f4485817a03249fa8952834f069c512423f92a61d6c9d3823e89070fbc1f883f32216440c331843b2229069e0d380c7143223947bb8a0b140e009c00c83f30de22bac4a980df045603242d183ad07f6444c3cb84530fd251d4aa78a14834f031c50c88e5140e28940d382311239069e2bd83bb1eee282c25980e70b8a0fc41f983f50de2069c4a980c903460eb4a7f83fb058e1e5c3ce87e910be1db43c094b502ea044450a947505e215e43998555142206044e0826d1f5a25da0d3c57b07763ddc50584b301ce17141f883f51f7a285422994b50356219443487a7107a05d424789ff0a9e104450840c791ca3ddc5058a0709660fcc1fa82391fa215ec0638a15295a278c512874b0de2175c43a8799112a069c50e83fb12a616b450786930e110fee06481d6834f069c7bb8a0b07f612342e788e5140e12cc010801907e2120c31f89ff09a225dc0498081215d120e0d38f7714160fec24687231fa215ec4728a07096608e4512874b0bae21d444a887710ae0fd41f980c7142a52b44f18483138252947da44838d66120a1fdcfd10af623947bb8a0b140e12cc11c8a250e96175c43983f507e6031c50a94ad13c6039c2e296b52c020fec508841113fd120e3aa86f10e121a34b4b43fb8d4a5e920d3cfd10af6239411c8f771416281c25980e7034e1c64248883710e6174a0d3c8e51eee282c50384b31fa215ec0738239105e069c24185d72de621cc41b8fc72179069e7bb8a0b11ca039c50384b304723f442bd882f018e285446183f307ea03244a985ad1e22289450786eb0e96175c4398875106e225485e84910c26) (ReplayFast.packedGroup 6 0x479415c805f25ce0b3421f9107023e4b6a166c24b0905069e1f783e5000a0fc496783f325ae0fd4971919724d60b349748459034e44f2241c03b0142539a0d3c3ef064e069a22cc66f0c12092c01f8f3102721ebc3dc884709ce13a420b84190f5a0fa622c8760859b0ca41f781a7a5564a2c01880210032120c04840cf883213aa013c019004200c40138090819b182c8004027859a001401883ef07e20fcc1fa80ff019e465c8d0919d28120fa421c91a5023e436c01e80a1019a1ddc3be88151026009c7fc40cf859a0014018802107de00641f983f5012a0a2406792d725c6156424781a70a6a14dc195926b25561e5433b813d10a21f7c3dc831104b20e2401d82eba41a0b6488341a787e60fd4532954f05d615c4536820b0e52178c0d3448f87ea0fbc971850d0a1e4ba489e832d253a4aac241d2430803571440340cf806200640108095051203fc01583f107ea182c021825d0f6e20441f484050a12142c28c92f5229610e40b9930d037e047c067911c87d300c41f783f3019611cc23c811f25f90b36002803107de0fc41f991ab25ca4bdc982804308724c3c16680ff023e032c88f80a1019a1dec3db88c0859b00c401080190121075e5fc8d2125ae11c488340cb9ad2230c96b8477220d031e3a597ee804f17ac050845d0916123c8d240058062009c1f7801907e20fcc1fa80cb03ae120c8d091a9233a031c86d811f000a45dc23980df235606fc0f482d9224e38c48b480410272058c05386470f0a4d7c3e0880f1e9e0b3476c915f05ba46b415b942a800b00c40eb8483018e436c08f83f32342032c1f783f507d2001402091270a9646ac46694090802212c414861287d300c40eb8483018e436c08f80cb07de0fd41f4854b2356502446683f323420ffc40488150c27588c16c91688a97009c00c8ebc88030fd48d483f323422334441854b22fa0cac8d743e98062075c24180c721b6047c1fa91a90196009c1f78019224e38c409c83ff10261e347608162818f120c1fa83f32342032c018802107de006401e84750142031c71883ff10261df49c580cc818f0fcc24191a10142032c23a803d03ae031c1ff88130efa0334068822b07d246ac167918e87d300f41f991a108ea0ffc407888f1012054c05083f1233a0fd48d4857b080246bc303866f0d2a0fa48be8327230a198c71543e98cde1a5c4238815025e094409e87950622583c1f48ed5171253a2200c5311485031e1f98483234202840658475007a0fc48ce83f52352075c1f28511235e463c195917d04a219dc09e848f08022024409812f0ec21df4188830f00be034419c915f0752031c998448f8c06198c8d6448383ae032c1f983f516b2230428487b70f6220443b295e10906123c30983f30c1617ec19686a30cc61b043aa849b0c720a241518f96891f0fd42478475223a144c867448391821ec43b28509006217ec013801907e20fd408f80df0906123435186630d8218c428992f524ba403498c4631a25e450c806914e89071a3c021860b07ea07a4962931714d60cac93982d91d4e0e2490841d781960fcc2418b5911821edc40895e10d1e2fe431881d703d24c3c236930483af0fcc5fc80270032075c06f463187ea123c23686312619123e1f983f52602144c8a241d787e20fccc2381d725fa57c451f41d787e62fe406d895707e2611c51584532a16123c5fd83a903ad120e1f8919d07e646848d2848b090628aa318c513228d126e98382c188ea4482065c3ef2486032c100c0310042006404a40cb87de465c1f892cf00620a24065928b05660ae48f292e70c2a1814b2f40cb86be0fbc41792aa806300c43f78a2880630fbc1f887ed058223a40188957019602f424d848f034657c4a858a3503ae1d4c2cc83a90401126e16088e907de126c1f992d707e218c2065c03112ae0b0447483ef09360fc41f992d7220e5a5423880cb0c63114cb018a2a81970fcc1fa848f146215e43758a3b075a57c46418a3480630b0447488c507de126c85483f1259e015c1fa92e307e64b5c1f281bf01b660cc88396ad01e200c423b80a10a9e28ac97280cb145e114c3bb8a310ec216b426c8a2c85830fbc24d90a907e64b5c1608027003203fc086810725b6441c06f86311eee53ccb804631945613442298fbd1461126e16087ef0936075c31888e90eb229e44bd46318936542c0eb449b8fde28a445482890fde28ec470849b091e28c41d582eb0af618c224dc7ef14762384454828907920b042ab858b0c620eac4f381b111ca5c0447480db093608f4af895930b6123961f983f51eee23fc515873308a65e9498091a1145e13545fa463187de0fcc1fa918f25724b0c962860b0c6207a47bf85132275238645482890fde009c1f7801907e20fcc4ab83af231e4acc84e92b90c16015c9ce8630919b0fcc1fa91a10ab246a2465d1a108ea436a461c47308fe4442454c7ef058225ec3d382ff285623a407794593066279c4ab83a9231e0a8484e475985fe0bec063899a87bf0f2c0eb875907bd20be55188078796075a3f7c3f107de1fb68aa87ab8cc658223b8c31306ae0d543998b428bef54c49c142c1858245da26bc47521d10b0684183ef07e22bdc1608289248600dc926805707ea497430587ab244e0aecaf3912f0bee0ce477c8a2f09ae49942888bf489af0fbc921860b07ea))) (q (ReplayFast.packedGroup 6 0x291a417d50b105d220e12b825304aa0e841cf87332e49219e2cb897c909b05f43a583730d4e5c24ace8707287920be3ae94330a950f4e1af83d290570a648af481b84ae095490c838923f11f361d587cc8fdf0db49cb47ad8f5a094c12a93a08f5b1eb44c982550fde251411689b30e9a0ebc16d8807017a26a44ce85f306162642403c25505b602f40ed47ef900e26ac3f7880d8af62baa403c7ef133a165c4d947ef8fba26443d689930f8a234c11b87ef13561d4c4ce84bf0bae21d444a8ecd13651fbe002899d0f5a264c2fe85f9002e2bac2d785ab134a10344d989a91cb60eac4cb84bd07f24aa495384c908a626823eec25704aa00623e2c0db13891eb63d681bf04aa542c9b982da8f5b53cc4a2471582de224a242c39f041612141d045f3837a17ca389c7130e2a1c42391c411106e215424987232d61123e24795d881a71d3c069419b800a066a3c4c6a902f61e443f1889f032a3dd436581532b951df630e82b7280d1dde02086070fb91dc607893d88a035e6c28095ea8eb307a438cc0af293d1b4e32f8665287d1b2671c8c690b1e38ca347c60b0c0645ea31cc6af0c5118c600286f92a81184e4c68905010228e22fdd0fd257e072c89c45f384ae095437d83a68bdf08bc2cc84bf01925bca2acc59b0e1d152e9b989c489fb07245aa44eb99f23044664973119f913a60c7908289bf181c20144dda92e085c99244db8c9e5f7226cc5910ebd13563a989ae896349d4b32926c8937219ca5b88be891f4d14433448d85fa3f02241c2630ee11156354845488b31aa41b286ca88af3b34a10942888ab0dacbe2419f8de208ec0cf44278b8a0b2a20dc17b06d654f4a8341d58ea20dc40ea441784622d3a11fc4b1047d0da631783691f91105611a96b28827180440d8888880b08d4bfc440186260cba1fac64f2ab90fce17c940e87e30dbcb9843ef86e2550a165c64f05950fa69f3887487cb227c36440218cee00821f0c74d03410f7e2088e008403114c9dd41a7851e0a2c83b40d184361d1202fce1b220d00c6018829f0526457a018d177051a4702015c60b2dfd009e3598356804304f41c483110f8a4f7200cc1b1073d001601880210032001402f802700560804048803107e2034415c929121ee10e43c440d180620fbc1f89521023e0baa015c02700be0014018802100320fc40159185034e0ae404a402b80be00f40138031004200641f98091012a0fa407f828905721c6494b87b708ea028427e402780be009c018802100320fc4048809501fe0a2406883df233a182c02187190f6e1dec408802b07ca4432015c3f507e24bd4018802b023e4bc423684050a12144c1f0914287bf00c400c8005004202541f482b7051202441af805f0872104c92b91ed234a010c38c87af0fb209ac19c95c5257a0f7c46440d180420064018809106be0fcc929840101a1104e33183e9806200640028021012a0a2404880ff00be0fbc1f883f3034e182c021825d0f6e1dec1f4843908765e3c983811f2a42126c6cf43e980be0fc400281a7008603fc01883ef07e64bbc97c84452f1e047ca9083e588ea367a175d78f0872111497c41a7a33a10ec8d640d187e64ae2067c5c30b8213aa02fc00500560f941f7801907e20fcc1fa92cf25ae4b8c8cb805f0a12033c0d384d509b61374175910700760284209826107d21edc22b877b01a1104e01885fb07de181430492e725d20cac351832d24d6203452986d3251647941ab833b13990fa601d824b059a098420d95cc85d7017c06780270a1210520d3c0cf004e0fbc8cb805f0a120fd497183f325ae0fc4967802b00320fa41758415220e00ec0d385eb0bde17c413087af0f6e1d8c423877b09d6002c213845501a34e1406841a787de465c013805f0a12033c20a910700760fa412583f525c60fcc96b83f1259e00141f281a7027a137c935832b25d2182413087af102a17cc2098460882b00ac1f042eb804e033c1f483ef232e017c28483f525c60fcc96b83f1259e001401583e50832136417581a70076441c1f0c1e92f550bae1f783f325ae0f942f58647059a0baa067c3ef232e092c1fa92e307e64b5c1f892cf000a0f94c2c913d02720fa41f081a70bd617c413087af108e033c3b043e18bf6009c02f8509091a0fbc3518a5307ea4b8c2ab84d5082a295c1f085b0882b0fbc1f992d708a629120d3c24b034e1054208800f0ec221443d78416834f092c23081a7105a20ac20c87b9109a105e77384ea87d30fbc1f983e925ad069e007882d08c1017e1f7845925d2069c1849197004e001401885fb00be181497384170a62203435191e5065a1b4c94583570676272a20bc3ef049600c4010801930b244f420b87af2bee0a2404a441787ea0fbc971813d0cee0fcc96b83f1259e0f9442384e708321d841f4c0a701420baa02fc3f507de4b8c0d3813d0cee465c12583f325ae0fc4967800507ca017cc2c82610f5e211c3ca84e7082e10641f485f280bf0fbc22c92e907ea4b8c0d3813d232e009c00285fb0a62017c94592ab24860f7c351445987ea0fbc97181a7027a465c1f992d707e24b3c002803107ca182422c913d00be4a2c241825b054e35b440692e689070fd41f792e30cee00c43d787b5025e223c1878eaf06764b9c40691e480bf0fbc1f992d707e24b3c018802107ca00647418091012a) (q (ReplayFast.packedGroup 6 0x472a012c255105e2714003828904a600948ab91b1048a277c2f988cd27ba1f043d788c9005646ea012c255138a20bc51087ad077e095c01288e301b6280cb4189510be60e8444185a3275e284c39986eb137a2f3c2e08a090c9e114c100921724aa218419f85b70b722214be387491435009641787ad077e095c07280250126277cb418389071a3dec047838306ee246c50d89bd04620c32049c0ff01262712012c0ff138a0094049c7dd26e50096417825504ae47cc7b189c5017a277cb41838b011e009448d807f13f9023e12b8f21065e0cc431f8714804b1eb407283bf06ee246c4de8231067a1ea40874007905e1eb400f8255002e001c012809312ea277c4e281c12d06036c47182fb048a069c1c49165051e023c83941a784ae007c00b916b011e069a122c25704a609548d88389236907064e2882f12ea11443d682dd003e094c0e082fb11c62f3c504824522b60a8483684cb10fa476c24591de848b1eb412a82df0516459a0e0c9c5105e25d41298c591406198c0268d1f2469024e0128451000e20bc3d6825305ce0be404989c501b65a0c5e791b922de3164147866320f648d4026969b245e48c4236848b1479024e17380070f5a0be404981c1083a27e44828245097a28e2122c7ad05f2094c40d8663249e2b920e0c3ab038209144f44093803e094c00b91b922de0a3c049907a85cf001c41787ad077e0b7412b825304aa26344b985df0e9a0f544b788cf23723e048fb921501ca08dc3e682e7071e200c3fd82092c0205d41a086a506ba25c21eac9c5017a1d3406d897d128208b4185424591ba12f44f241c18f5a1d341d588dd01ca1fbc48b4025800e20bc0e083d5004a254441789750f5a1f1447182fb04a60912012c82f04a6156401296830bbe1f14122c9c5249e2b9433196571f7623348b9828f20fd00964178559004a158412292332c0a11a22b0c82f0ab20fce4e29233276a4ebc9b985ab11490f560e08007105e0fcc2b0855907aa2a041d589f287ab15842ef83d50ea620bcb4187ad0f8a10742cb890501ca12fc3f7893c883b293c1d589e887ab1584417968304aa1f1416d875304761eb405e841d07560f54a6f88dc883b1eb44828a4f01ca10722efc98d075625ca2b0c82f2d0609544ba8a21142e1d2c30982db0f5a036c2b082fb11c50fce0e0882f0f5a0fcc4ba8a2112a2285c30985df05f6271406d88e28c27165c50145df905e28843a5825505b615863d680bd01b6280c47180e50472107625f957d0bad0fce0e083f312d62a044e280bd0ea61eb406d8a4f120a12fca5043f3905e07042ac87ad04a61d3420e88030ffa1e0c44a83f30ac2271405e85df01b6184c47d80e5046e043c8dc828f22dd184e3d68029003e009400b823b0b2e23ac072810f00fa24922efc9630b2e25622b0c867131115663d682dd05f225bc4e280db128110761ec9471123d0fce3a681c1000e1c3c3d682550de225cc4f9894f05f251ac16d83d581b627a425f88dc8383001c41787ad037e5a0c0e0841d07aa068c4ef897313e6166c1f943d5905e001c0df9683038210741ea8803116615643d6874d045a538c17c89c512e6262405e95be8ab3277c50b86f10e9615621eac79f105e001c0df96830382107412a83d5142e23bcae843d58f3e095c2b094e30ffa22541ea89f30b36520c0a995c91f250f563cf83d50ac31eb417c89c517e226221eac3d50b36168c524454b82a6572220ec1bf2be2152a1ead4e30ffa22541e9c74d1d9907064178007037e5a0c4fc81c1034620bc510898d0f5a0be412a83d507a62a021ead5f1131a1eb44178a2105f2493c309907a87a71d4c4778e928383068c2bd83d513b207045408599149d07064178a210382297c264825704a61784106835d0e56177a0e0c25704a629bc53a822d131a1eb417c83bf07a612b42f0820d048a0d54482893d06be518c03e817d03810f4e3d680e90c9e0efc12b825329f210744208175100a0f4c1aa43d5905e28844c687ad05f2094c8994007905e1eb412b82550be60e841cf88830dd6067410581b107aa28844c689d914f625ac17c836104ca001c3e385610b1a293a3e3c7ad10ca21a43e588051f824ea452f96051501001e1ea898d110627641c387ad04ca20bc51082f904ae094c12a86e9000e46e21eac25704aa0e7c0d88883070e20bc3d6825307aa22244548265118a254417c89c511a61ba4003d157236246d49ee8647014e3bb43e387c122521f6c3d7832d000e471a469c7ad05f217cc1328253119b4ebc8de4007800e226a464c017268d23163d6882f04ae09541cf81b107aa222444188a904ca17cc1d78a130b1e0b6c2f98a130f5a094c9d788c323d6470c17d88e3179e280c2298a08918716dcaf89372915326f41d7894a911325d41d7894087ab20bc3d688a907aa099444448a984ae09541cf81b107421bac44185f30f5a26f44e7897112960be4116858f299d0f5641783d51113095c12a839f036217cc4ba898712821d34116880687ab20bc2f9825704aa0e84375839f0362082c39487ad111225444b082f90e9a0d841ea87fd112a1c3c2bd85810bc6258a444c00504a6095412b839f0362085c1d087350dd617cc41787ad0bfa17e444491e31152284c50185b71cb647742298a0909924d2245fcbb527b922a617c822d299d22262f985a30b1e) (ReplayFast.packedGroup 6 0x10d42358619100e4dc2126c609054e093475740018002002c0b0487da3da41bc22391e480e717e430e861b00e600b2434cdef1a6e35fc3868df890cf308461a8c530e1a315a432c73b0e5a1b82430c24b21dd21062d485e3041a55ca30fc61f24f500160028b10905f0014850481b800a554a0a2c00502891276002849c840b00141024807800a4eca30cc0050c31090e00282428fdf0014473442b800a10aa3f2c00524cd1f7600295088fb700148c347cd800a4f1a3e3c00527f51f1600294b28f530014aa047a1800a263a3c9c00512911d9e00296e2835f00140d74721800a5eda38ac0052a7103b600280ec8cb3001432c4713800a561a388c00529551c3e00294188e1700149c646ff800a4322336c0052681190e00293428c27001499c402d800a00b22ffc0050bfd17f61d7954329961c4a2f9c17d2e2d17b634285650a0d177e35887f88b571cd433440d1843203422b0c74d08ad0b9611782e4805308dc01445598e9a1f32100c58b04010da635483688a970ebc59d44d980863b6a267d2df2ac90b862fe82e089971d4c47b4427ab462d2220ec6550c85105e11d8720881b171c49a400380063e421f9c0031fb50f9e0018ec287cb000c80c43db80063db21eac0031e790e3e0019002871b000c7f943418006405219fc00505ba1eb4a16433d8b820f9a19dc3672e890c86117941e85cf08e4b7942e58e965492128c2510ecd0b8e1e488ec85c31adc19040878886021a165c74d2f310a3e3a496fa84d70dc4b6f4245877a55da0ecc229275907061b59506835b06b4525410f86c657fa049c0f12691023e25f84d880530bf41ed4027ad8200961b5878910ed007e01a911a800f00940038027005209140478027048a094c15d89c5105e095c049801f065e0cc40e081530d1a1d341d788a9121625a40ec9758803f271400f8017021d091612982bb138a20bc00f801711065a0c087c0db0121023e4178007004a009c1474029a46e043c0038025004e09140478f21138a094c15d804d051220bc3d685fd04ae00a417e826b23b223043d7812f051e0ce45378357061e47849fe850917ea198c26791df0872476a147c9130126267a135c2890f5a095c01482530bf2095400b833b05be481c46087af0fb204bc135830f2412482c94a835511ae0cbc19880db0a5605ca047c7ad04a60954047916e848b1eb41298255303a4872047d16705be456a013c35f04aa271441787ad077e095c1bb8383004e07043a683af03b2023cb41890b12d2252c2f983a1073e05ec35493af12c21bac0ce85c1059609144ad408f938a07041d781d907561d3412b87dd136e27dc047841d0d520cd434688931b56069c4f941c18f5a276449e8a87046605ec3a886a9051e036c48282fd03820f6a147c82f0f5a0efc12b82552d0617cc1d0839f275e29ec375819d0b820b2c52f8245979e4dca013c02713b224f454382330ea2615c0e0c7890ffd069e3ad93a6804f27143a6802703b222e43ff87fd0382225438581a70e1d070612b82550dd61bc41d08917136e1e244fb41a7938a009c0ec88b90ff61fa43a687ad077e095c34686ff066a07042e0858b0b0e091404781ab034e0e4c4858969129605ecaff82e50ed909163ee89588383271401381d9038217cc3ee896083b308dc11988c701b6242a0e0c2570d1a0cd4013874d011e07044a589d50d26069a0e0c8b90ffe1e4412b868d066a054c0e096b91271070645c87ff0f22095c346833502a61a4c0d396b91215069e4e280bd0f5a005c06d816f081a2904479859701ca0bf43368a67245e11b41f9408f82a6253c48b89b713ee05bcbf589ec804f1d3412a89c5017a095c116954310061ff43cf8895004e168c047870b0d1a0cd40a981d1033a068c1cf89e8811f095c12a86eb0de20e844f4402784ae07642a58712804b001c4178a21004a009c4ef85f30fba284c4a8808f0706246c50d82290e92201a047c82f1442271401389df0be6284c0e087dd12a2095c12a83a10dd602f412b832f0662054c34681d90f421c42013c82f1442009c3a481a71435009e4178a21011e284c0e08027137a06ac2e09569116a09144a888070452246a122c9c5105e1eb406d88e301ca105c48d41c18b16280a013c82f1442095c0138377065e0cc4449816f0a624b142c78950804f095c1298026811f023c0e0402786fa009a0e0c25704a620bc4de8a6f06ee5fec1aa8027065e0cc43998215112659ac2988574811f023c0d3c3830125043e3d6825704a609548fe921505be4722049c63f1e41023e4178a210de2095c50d8749011e3c84198862b0d1a1c2c45883e51235023e41789c506be246c04782310452238c06d8950811f20bc5108749138a02f404788e301b6280c1858950811f20bc51080ff021e1d2437889c504ae22cc385868d0d260cd4506816f26e5009612a882f138a288400387ad077e009404989df2d061bc406d88e3011e03941af838306ee246c50d89bd02f608c43a486a9021e1f941a3966305c60b7c1c596c9084e16fc0018f6d1412132450b410f8f26541c4fe4093905e288400382890f5a0efc12b8255070e17cc1d0839f11061f749d78a130dd606744de89510b82163c461809305c60b7c17091ff067648141c1891b16e2286a049c25704a609548f591612366191c9ee87c10f5e096c12c85ed116e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1352051c6a70ea2531c29994a706ca0604326864b10ba21543f38805113a0d14c2b959b0d9e19c409d838b0c5a028a187d6c127564ad2128cf791075056630c95ac80b31bd411785d510e6217c45383eb034a157c43a87990fd221dc3f183bb0e9e5274a418393072219cc050815902aa0944b07936710a201643ef95a9061d14ce2e283bd03024d2ca53406d80da01a4112451d8c021474299474588920aa45fa473d8cde22d2397c1dd04491bfe34f85fe898b1bc41d684c4837b06f41d283a326aa5e84a5640098012222a36ec009118d1b4e00488a88c3f002430f46978012220a340c0090da502ae00480aa8c2f002475645e9801235f22e6c009144d172e0048b6c8b93002449945c7801253522dec00929c916d6004943e8b670024993457d8012557a294c0090c2d137e00494f489870024ac541498012052222ec00929ed116e00493e488470024a02440b80121bfa201c0090db90ffe0049370867b00249a6431180121d12112c00904490a5e1af92d12cde2c0a12fc7492f2d086e11683a92a32508a109c00929ca5a92093c7cd0dc5017600488a90865016e64888ee807b17d4340835d30ba5232004cf490afa182c12f800908f600f42f4962e8013016c77f85090012086c81785c70b9216cc78f405b9dfe016c81a8f490afa097c256873d12122fd41448f5f024e0114740405b84be15f409385cd2d36016c21c8ffc80b73d245ac857c80133e8c02d903b00ba04e42be85130bd2010410d902f00124dd448681bf0ed256f2004d00b0afa017428980410bd20ffc404812f0ec600242e681272d36097c7fe8fe31ebe094c3be861d06720c3c7d880c78cfe17fa02ec91500b7016c2be86070bd2010428e840310261e3434685b480b715f430385e90082147420188130f72202402d805d11823caa02ec57d0c0e17a4020851d0806203c44788130f1a202409780090c56137c09380750b8e172c2e48671196204dc3bb903f11220c445478697077a3b541148749067a4d741728e8680b71d8c2e6812700125a6c2f4825f0b96172412b83091f4a3fdc23288f71fc63d643be861d062e17fa004cfa30011002e2f8845c8013245c2de903509be0a5c74a825f095a15f4020903504263c2c4058843101e223c40488150ec6180c39785e91e7e14a4205848b1eaa108c46b80090016017402d869708b623ec06384c28b7b097c256857d008240d41098f0b10161d94409878d101220543b1872f09be17a4153942f05223cfc205848b08460024005805d00b6000422d88fb0452069409380750b7a3a5caa449179e7640d412f84ad0afa01041098f0b10161d9439785e9285e3e3a48ac21b205e40ec9b59020921b097c2be846d0b9217342328f3a842715f412f847b0425137e26f8f488bd315f412f81270b9617342f444df84be15f409385cb0b9a137c2f4c4391f3e3ff212fc57d04be405c1fb85cd0b96049c7cf8ffd2806198c81a44df8afa086c81785c70b922fd428485b084bf405c2f484df1dfe198c12f44df8afa010409380750b8e172474f89152076147426f88091026203c097878d111e16d4810900f121a3ec4338833d2be62a3cad58e328b6b15f4020815307ee086c81785c70b92134c9b7853b0b6924562be821b205e4dac8108d5d1e9124362be821b205e4dac807903b19623ec2484c57d05222fd22f4c5e9024d241603282b7291115f67f4960b024d11060e4877884472efc5f983ab1761084e48b8efe824f11047688f49121240d44828ffd00ae049c4868fe90c16409407f89153085049e2e385cd202e133c80b8f491da211044849035120a3ff41118213024e01347f489170b9217349dc857d1c11245e2e485cd08da40a248ac2a11f35242639782a91e1a1814b2344419da2172c2e684411f8a40d2220c909120a24342208ffc922700d431b490d8446171c10985cd009a4d82485c27d0059242648289091ff9117e40a884708bd2426768843d1fd111067688441202d24162e585cd009d23f62c08c1491f701049c448d78cde19c446b8f4291ef172c2e48fab1f4a401246bd00f1e55163e46b8c6c852f0a5c1488f268afb122c805421b8afa15ec109821b1fe2163a479c16f1ead21c659c85811665161e675858119c915f643885c70b9215f472c8e610b0e39322bec8f30b2615f472e48f39ca21604725441582fa10522c7c8710b8e17244778e611cb2163c63b48ef91da31ec2c08c7491db160c2cd8e5c91d323a42ca8a7291d331d42be8c7090e34e44237847708e621c433188ed1fb921c6239847708de40d42e385cd11da3bbc7ee84d11e6a3e1c08f8ebb01fe21c416c8f6890e300d443880a50f5e23a479f48ed8b8e17340268ef71fa61342475cfd9111923a63ec8bc691cf165c3af453d8ace14f2472c2332935238e215863d0bfd238646486e291bb1d2ca5f48d7b092313a469cf6f16ca0eac5b346ab8d565d1a467c3ab2d5523362cb946891931a742ff4131826242e2463c3c10eba5392462c35f2b8a22ea461c2fd05fe328245bc6992ab122d609c851309cd22ce7bc832487f708ac2d183fa916313b42a74201af1608020b4c4f502d214da454c06f25e50ede0de83b6912703e4016488b874e089417694409113037406b8642910b1a642538d1c8fef0a8c302803500ae043444587f69107186c9a380110026) (ReplayFast.packedGroup 6 0xa848c247719d7e580c746877094c3295c3344a5f82ce05b40164a5b81a206c437e472382fa0664391878e92234274963844b25790bde40382f708d64ebc342801b12222f3421a4a578ca2265252ac91f044a1734b8d4291a542461487b91d50c0a4dec30882912c8d294e0238d5f02e50a36152828d20dd2196328886494a302242114617ac3a1a64aef842e8a7b0c4430b85bd0a7a1bf245bc8b714dd122e2458bb906de2f52527d2dd25b24422525d1f7245e48d48dc9231014e48ca3eec82707091ce666e8cd90b36302a287c00703e207cc02387dc8433086439c445fa2764b1496190ff2572143c22f4a3fab8630422b5ca3f199506e62fa81b90ad600b40da93d4887f165c21f4a49866a140c226439b8736052c1924a478a7a4eba0dcc1bb03721bf20c6c469048606341124a45abe216da121c2431f29290e1c28d4c85d303a41744a2f94aa28bc86a4367999e0d9c6c14a419bb637cc6c18dfd09b634ea51fcccf147b1d2ca1c49b1977226c45e24a3b8852580a23eccbb19f233244678cfc88df11f423784792205247e22d891e91d323a472c8e4d0b1231da474cc8711d128e66578ca119fe33c4257870c946f340c2c68c16852f0a5cadc4a358b6a1a8a21fc5a3182d0baebc782eb259e10fc9734a1599a2285469e45c78b8e547c2ff4a318d7218a2517ca551a2128b67068e1317963734515c17d04d50a0e32a828294533c6c66244eb9ca213ac6ef8c711c9e0fc47264a278f9a19ca374cd3d19a21ba46c24a25a2ea46fc1469224944310dcadb44c79c2e11ec2634a1d869e0e1250dc66d070928662fa86a28ee750448d24647a0ea111c906448b86e60db46ec40a788da191c053848b0ee63f8a50bc45b2d8d28561328d848dc71f343d485b50dc5284e62a8bc494231acc1bc86e6941f32ac6738cdf193a136c6714a0d8d42101a505ca6f14133474aac4a079f8609fa187cb7f19ce33a41878cc4940748ec83d8449245d17b62f6853a93ff234c5b949ed94fa511a1b2c9ed17aa2e7c1b28bb893fb498c222924293f71a1c19849f987460c6430949f78246047c00381af2b2527d626f833093e7364c72a8d550e1a390a364c05b0d9127c65fc924293db3b941b183711b1927aea8f828687230e4423d846d21cd27a6bc089c706c60dc44da8d8d095e36624f3cdcd09aa38424dad6450a6626d45dd45338a66590a4f2c37306d62b024f1c4df0f51277e4b3835893b705ecb0f95a8821f2c2c594810f15d92766554807f18152756569807f19b52636ab7809892e7259c1ae44f389e616da4a0c973131a2624172894093a7027c18849cf822e0cf430943a78e260e9a4e6c0af0955272e2da85bd0a7505960c781648d9f1b3c18849c9828a0b240a449c58c36547a4e1c3c30e260c424e0c16b005926f637c83a693734a2c94c84472125268e5be8cd91816268c66a49b78f9a1b7a4d9c46d222526c65ce8bc11716136c5de4205808a02bc1028643029215424d7c7670c8608924cec09f1339063600d818c935716f49fe49a98422088409245ab8e5216aa4d2c06d04fd268621185b2933f048408c8224933b259c188428580d20a1249ac01b1269266e6618cdd1e8233624cbccc32d5e33624cac8c92d45264e16e87ad078e0c4417a89670c4a0a124c8c65505ba1eb41e387550f9a0c424c7cc0d11be32e24c3c363196525f660d8ccf170e343468597f719d523c64788b24926b004449a497b90721ae42ff49779f0641324bacb3715322c340878aee92a735fc4a98e0292df35cc6ec95a7177125b611a8a9492d7016cb554969900e5f62299c53306d635d2219c61f0865259e35d86b70bfd2586ad495d28dab1b5436c831092bf46b48cb843b2339257683391ad0892465a0c6c0230319256e5fa910692af465c89385192355192e32592aa92a70dac5e24951888e4af24a7d27d2116111c93b412d84220884096494d816203f24a5ca511a364b0421d92b0929341d490984492419251600387670749250e01b86032e3924fe3e686e0927b4484c009106927343f40858107213524de0038217041e1f1c0f543518c4a0d4248dc2630112137c2ff490f921e246c9544935803a1f92499c2171263083c0f741e183ce0784112492d8b6a137c19a4925808e0cda490cb37165e1a4c59c491f831a089248dc90f1235247634f833686470c8c2ff491ba57e11cc95b49198086182c151966091d71814475938291ef001c47b49178c06592a48ac88d121b1ee4015490986ee58d2454c65d115123ee6978b8d06e2352247bc713074923be3aa96d10cd1235e26f85b5066121964648864918f108c14348b58f9a1fe2454c0070c7a1984453c45d0bfd22465768b2906ca2c2a445c00d0f6d04ae1088221025515c64038570801b00e43c5877b0019220e0a3818c90bb58b412c48559be20d8c6cc484395c60be458b47398e7215da410d18123a20a2c91048138c125a22407cb2305fa374a24ec6430a9d049e24e81269017489c8c2828b23a9202643b94288fcf460c912828b23a51f7e149829f22b91dde56d8b0b05f22b1a2b7c56f01a11da640385768d9f201c1094673878618c4188445f8272072c01c845f2701193641087a28c97427421e92b28abf149c203453386c60dc46ca4391a1ca4904238923e871726c46938ae0868b0134b6a413b8982)) (q (ReplayFast.packedGroup 6 0xfd61fa86f6840b02d416c946d01b2035406d80bd2a16001c09285cf06be0ae4045811f023a045cb0586130b562fdc4e48945040a4ed40db8daf089e234e1fa930e889f190c2a8420585b2047c2d58945023a045c04580d5000e582c05e861313922fdca8580db307601d406c82890b9e2f3cb018653275e090c20786690aea1d1c398857b0b7608144e782250a1205d4441944910ee1e440cc846d11a6113c8a391a51e0249ba469cd2b0976234c5f1446d97ae2eb44678bb8816b24a405a81f10252199433184cd309a5a5409280070b9e0d7c07f82bf1a3a11b422e85ff0c4a4e944b5c5b700b6244e98e91ab25ee0294861446d9352001cb568129099a0afc68e85c704c60b6c9aa84ad2d2a542c23680ef04e21964496840922aa1bdc2bd876900b51bdec1d86f688db0b6cc1d82d708da004c9a39155151215ec37bc5d3122621dc3f1896e83e3001c52240b5824a24a4a85800706be0ae4159808b011a0b6ca1286f7095a133432f86650236048c0f880b507861d9c16a845d135e08942ff8f9f1106293431440b5a6aa01d416b8023016a027c112891f02ea25ac2bd89f70dbd25aec1d896b0ba621dc3c8819911a627fa4fbc05b09da15ca489d4690b1e0ebc111c3a91b6d07c609282db06be24a415c950b0566509437b84cd26aa048c08d86650cbe12b4b05808b000e173c07f81bf13ee06bcb4981f1035a054c193832d0af616c4309809f01363bc45d385cd02ea25ec5c98733100e18a42078913138e088c5f08baf17c62eec0cf8bda8447612c1fc8222938f4b9c9749107232e18043bc491392262f5c4678bac8def0b6cb05808d0116542c00385ab2d0e066ca978bf7105e2f3c37b82d513f11bde2e786f711b652a402d930f0b9e5e044d9985325891bde03a85cf1f3e0bac37b97812f22271c3a997311b12163ca2f46f79a4211b637b96af08d925aeb5785d310ee21d43c8889512d606640bd8d811b0635bc3a795f892d72f245d5874b2bf113fe2e785bb0dbe4c1498f91ef2356498490884ff229924a61c181249227376c6e68597177234bc6e78ddb1d123732132ccc31a5e09946b941b78af6016c0db86de88af173c25d8ae887eb173cbc897810e96115cb98823b188e307c62083f518891ef66d38c51075a37a237bd85308d91b7e2e78c8b151d17b62f6853e88db35d46988de11b9a1c346ee4125824a0d0ea858384824b001c09241f58b76159429d412592d6291423684cd095a1d541af86630cbe1f3436f83c728da516437b80ef284a264416c812503ea098c37596ad044e0d0c2bd95950f7a244c4944a8f95c21a6a489ca0d22aa2a2470a47bd8b9e165c3de8a288687173c1af85d310ee1e443f18a8f122627fc1a18c1b1542333a1a1ca9f02a60cd418485cb029e0d0c2aa8d831b1e367404185f293ff2f5c5e48bb717da5c7c1d489fe953f5e1c0cb80831b1d244e36088c90d42283430685bb12252a3e2e98875112a21dc3f187910e9628f41f488d3153e1a345718153066a0c241a18af7151e2f746b74af787a65cc46194ae3af0e065c0418c37075e35ca36fc7cd08da198c4b58a45095a1d54a8586de8f7b166c3de808318bd2b862c9859518f52a8660e8cc0953f28f484383d32e62301a547c58f2c6e30d23f3c597149e166461887e718351b7e36085cf06be1b7c46486a1141a18342dd8a611916244e861926123564c7497282a10892244a544c2db26aa032a530ca2915ca4cf48aa89e79b9a2a3c4f34a4f8b2e166462e4a458fb660ca4b5c96b0cc611b24b5d50b12d51ef63a5859b0f7a30e2520ca3d190608d45b549b18e9650d42e8496b8eaa11b4256811f2d9a25ac32f87cd2c161334234811b00ea173c1af86df11920cb435090d701962904530949713610fa63a583e89483581c45686289363614cb5743e987d2175a4b5c46d023e173c3b889298eaa26da3b8c32d0d42435c9eb446d85ee11b41298d33247a04a40269609154111b63b8896b0eaa11b40cd865d125125ae3aa846d05ee066c3b889290c761b6c0948345025a173c20193b50bfe201c342950b148a5e0429a8f2c925304a41a29523288616ac49482d915ca542c1d28cc3210e2a7a3b8c7710efa509417b969b2d9a01d4236896b2a16173c1af97810b9e29044d8874b2eee1ef461349b3949e4b644d94a619bd22eec6288ddf0e96329a236ca6102522a2432e846c95431e9c4bc446d868a035406d800708d92a263aa8a890cd12a3e66882f91a792a260038a5694c35b34699819b14c2582c32e846c92d7056494780d92a5d11b636b863b05ee1d541af867308d2027c2018807148a25ac02d92e5260a614c236930e950f0f24a34875f0b1e0be4c344a619a661dc63aa8a6085ef1d545e796030ca61dc433482110c761b5c1ff8a87000e0bda543d6cd1a66201c2354a8584da5092540d2a125225b14221960b212529ee94c92912516461421c815c941328246d647bf85be1efa53ac12302360892211c2630112094c3aa89290b562fdc00284230dc219fcbe7497b92f60c42512c3052ed20962172c3ad05c91f9e17c84d488cf45fc14591ce816f02dc23347df8fce1f7c5124a7394ca489a536d0c323560a8493047a78f4e2bea535d18f16ee4aaa534d24316ee45da405c2af0546419a018c0311015296e0d98a5a94cf15942d84a65a126) (q (ReplayFast.packedGroup 6 0x4ac05a95c50dc622ea052c0050cc604aca97960b0cc21974003877d284a02d4ae286e317ca580c2e38e9b1102190c0528a0e847f32ec67b8ced193e08fc67c429199ce5abc66240a58fbe029421c8820829718ec33087cd11c10296233921e800b1ba40528291000a036c05a95c505b20a5c7bc88bb0b6e0ed494f805b146d001606d9459016a571407f811f2c0e0b642d5800707420a6c1d2814b0e22019c0268005118a1ac44df86ec800b001c5fb87550dc24f7c0024291816a571414884db11750a4600382910252133416d935509b602d4ae28a45052e03fc93f92a1230a43dc1da92970c0a028423a84412516102489b46ed981633741d78cc28dd302d435c429189b60294a2c82908daf0e6419746b9800e22d2052c4db016a571445d80a50d72036c05a95c5052e15aa35cc0a501b6136c05a95c501fe047c16c946d2c0e0a6c23686b11786582c456894a8d6348048e6921d0f7e22b493c46438dd237322b5c46d24fd143ec2987bc847b489490f847b21c1029611e86b1014911b6321850e825b241c4be8941087e25ec375812d0ad5029609484cd095a02d414b84db2b8a03fc4629093244e43dc9509185076a02949bd860525221ebc3d995472c6a11b43ec87d323aa1f9c1838f0715b25aacbc381c90a1d1ac626d80b52b8a1ac4a1294070bea357c740804714851ac626d8291ac0e582c14843b5973628a2148c0b5118a0a4445696c4847b02d411e81ad000e0b6c0cd87db0cbe1994c1996cd05ae0ed43f285cb008e0cba1b3c36717911a2e4c38b8689b71d5405a96d10ff222d433486b104a61eb4266829b131225e44b8898109b62612321d087075e0ea4660450f9836436460444f18b3e168c742446d881e58d45728d0b19e2328460b8ccb1a6a3802191d1551bae31a41168e391c22375c6da8c690e9a0c2a17cc5a3059308b4096424399ce28e466c41f19cc231dc3768e4c825b1d3463f40bb985a0be460b40b583e204b405d82b9016a0dfc02680db0c7a18fcaf8866305b2548c47b8903035e4aac4a8909c83e304b405d82b9032b198c09441459c7231a46eb8efb064502eea8580bb025a02d41c18145057e036caf882d928da58d40269155035d051609683830176036ca8595f1016a047c16c804d0b56251448192bd1a5606ba05dc12d2a16001caf880b501fe0e0c05d812913525ab415f81f1309a12b42668665035e347448385c722aa102449685ff04e221a40928145032a0ebc73c80e91ad5065661680e9190105160a283af1b462a0c73c8e8b01463a420a2cc3b12ca324c64080a319190496963918f213a029495940bb825a0b6c1c1950b000e57c405a82b301160234b0594250176065404f81af048604949aa82c9120629f416a85ff0e1e184c32186b9063215441d184f1028a1ca451a83348593612c1644243ac160b6c0038243024616ac175882f179e3e7a121c09f2c160b6ca8595f11d7e4d547cf82eb095a046c4f9891f1512612c0a485b7295a240a0d7d06908d906563b3985a824b001c5e78a3b0486049205dc12d2c16023404582db2a16001caf880b501fe06fc11e81af0fde143c0ca95930fb606b475f832d0b62197c332861326aa027c04d80bb123e271c4bd89550aca1a2c87f8e1b1d0a370c1d58df48d171de48d791a1235211d42888e4c88db2f4c6c58e3711ca375a1a1c74d202222e2191cc6929a636d217bcc4b223e4c3c23d92e48593364c5ef8de511ca397a096c32308da0d0c02686db0dae18ec06d80bd0eaa57c405a86630cba001ca8582f70ce617fc9da890305920c9c345812d2f9a0ffc2de8807179a16dc027890f2c123842345c00714a61424345890f14d51a2e2db85250c73201c34542c9859224b2236c32301b60d0c3aa95f1016a0d7c16c80072a1651b44db8a570d1a013435086690b76047c23697111af6240c7bc8639267a455231ccae51942339c51b983888db38e42368c6886470d0c3aa95f1016a0c8c31d86d70db6198c32e812902560bdc1a296cd1a660c4423487a90336201c2de85b70a6a294c22680cb1c990c8e1a187552be202d41af80072a1626dc52b877111920cb43508a0d0cd20b6c2dd84ad099a4d5431c832301962982191c00714ae0c8a31cc4cd05b64d54af885bb2a165164481913b0196463c955967b258911b67088dd70b4617f2191d607115a18e2102c323074507de02d944910ea22542e797812f22233c0fb87090dde31220dbc08d078602ec4d74195800e066a098c5cf12d504964f6964e816b02d409282d928da081402680db1252542c003828906be03fc09884ad099a198c32f8665276a0afc1319635011245540ca8f790dee15ec0db871104ee17fc1fac5bd0ae106568aa85cf0b6e016c86192e525ee250c98e41319252542c05a812505b20814026800706be5f3409683f50c7a0ad4330865d0bfe24b42de8153026218642a841318cc204b432e80070c7a17fc2de84df2a4622a42e782d928da013406d950b02624ebc2db805b179e234a098c63d0c5660ec00385cf100e15d41ff857b0b761a9428481952db221f4549846d25b64af4098926f241e4c3401b860b16dd11b625d864714d64ffc16f8863171d06562368d89032a218c3c888091bb10fd6a91946d01b2035406d82bf0b562fdc1319635074a580cb0495ad276a0fd42bd857700b5) (ReplayFast.packedGroup 6 0x12416c80bb2a460e7c06a80b528da001406c80070cda259c1ae86992c0611a4a8580db017a03fc1a2941d064616ac09885770af216ec5828ee8831b38146f2859d1be9048e6f4859b18a103be0dc81b681770014024800700e602d44b396c32d8d012600280492d5a01cc08d8375000e001402496ad00e6046c05a835f02521994c2684cd095a03bc1e280ff12ce29141ae83111a3a049405d9069028a04c437d84668177012409484cd05b64d5407f80ef000a5ab4039811b016a613433283c512ce0d7468e812514162914483835f2d2a2bcc8aa8407081224b458785ff0a5a149c13d85730262048c0c680bb17fe342c0419040828b266c83481310df6201c2c7827b0b322a1c6d283ad1bb504b6bb590c4824737e46658e03178a37bc04197328237277c129835481e715e42bb85210b75025624088310bad012602480ef00e602d400283c51a6604b4266811b0246582c332865f12ce0c44b618095008e22dc30b80f30da218a438985ff100e1b3c34089cb089a08fc67040f3824603cc69989672d86025402383c506225b341978a1d14ea3fd41ce82da825b02d4b668d33009201d40778073000a54bc5fb960b06b20d741af82830d325344b0184690336241c45b82eb133604b47068a2d1c222f2c709884d1c2904b66908a2f07222fe415192e68243047497f911908ea4b7208ec46f1365012632a8935284a001413d954b016a0f14740804700920474332892d0bfd0476a3682c705a65094002827b0caa552ca2c80ef00e65344b43952f0b56510ca4789df0bfe1d1c483835f066a1a3433e86ff0b764da42ba843508d63cb4b0182eb03ee0512077c0ef032903ce1ba83e281df198c077952f00e60014a4780f281df54bc039800501de03ce482835d000e259a077c661016a19745f296032a5e582c0398005279a55d4afd80f3284a03bc13d899313be17fc33d8685100e0d7c2db8535019623a44f784ea80b35abc02d8da71bc601646284119853e420a078ccfb19920dc45c04073800a095c07880d501b219b405a82d928da01ccb018699162a17fc18a842d0e2101ce039811d000a0f14076875501e20b64a3680d504ae03643368967016a0d6c49f84230cfe048408c85ff0b9209f4388411d800a0de403940ed8eaa095c32e89e280e703c49da950b000a035412b80d90cda0b6405a80db12ce0f1418a831706261c4407685ff0e1e09f41ad835f06520c9c096866107fe01cc37e811d142e01340fa856f0a2a113427584ff1206198c487412d8c52019c572804d08da5c444cd40f1825a133409480f1000a095c05a831706260a642ff412d800a04b4102825712ce0f1432e86610cc6137ca9785ff0c3a0d6a102c12d2b8a001412b8967016a03fc18b83130bfe081417096ad148a0d6c313829708da0492170c0b5000a046c14cd6cd1fea090e13d8098840b095c00283170bfe0c4c09689672a5e0d6c13d80b502525b347fa41b994260db41b98e02836f332c6848371170506be6a3917e831b0ebc05d412d800a0de40028349284a0d2c12b8967016a04b433181292d9a209c7fa412d800a0d24a12834b06be095c4b3950b162a209c19385ff0e1e0b6c7fa862930b65a4c00d80b5000a0f14b66843102522b94332846d025a28a208bc9b1148102d60028377000a02d406c80d505c2001c2ff896704ea1f1205ac005150a0f1405a81171e42063413a85ff1f120c5ca9786810661063654280b52e4e045e48286632a5e0d541ad825712cd02d6bed81292d5a61344b3866513be0d6c13a891a811b5efc3e24031811a480a002c005006218f400385ff0cc2197405a809f11ad023694287bf239d022e2de85508063001405a8f2100625714045946d01de0b4c32c82d9058a0234b0586550fca0f1c144831d06620cbc33c86810d3e19ec33e814102ce16ec22785751d4255e40d78a891369022e00280b51e4200c4ae2808b017a036c06a82bd058a098c03296352c16047c08e81170c260224b0185ab13920cf49da8daf11aa0bac29b86c91e5a27a494f408b800a02d404582c4814b23644a9408b800a00c405a8f21014a0814266812302360af4b1a808b050e189433282630112231c284960b011a571412189b5036e063406581b9044a1734441832e84872a048c28b59251506deacb93d508ca06da102c0a52c1614240028031051202d4ae282bd2c6a580c17581af13d246945ac92da835f43dc945929908f629ea052c0052c1602340458031016a571404f80a5099a197c3328123023628d404f8f2105120af4b1a88c7050e1ccc0d789b5040a032c232818d0ada1532102c7330b6206e42b2854d14a906be95190f715024a848c292910c0200ecb2640a58062001405a8f212b8a066c15e85bb2c6a0a1c175860d035e1b7c98e911f235637ac9304031816a001431f8f2111690016002829901490016002865d0061056600382048063110405a95c5117602d400280a5088200c42b580070cc2198c06c80d501b657145f281591336090c22b92988ad70b6406d95c5179e4ebc7bc856a806302d400293f900610a6616c946c8527022414c82931d61115e22b977c8a1f02247be82951d69136e39c8cd928d2330a233c50f1205110600280b5076b001c0a5412b931e33aa052c005032a001c002865d0cc6198409580a485370b6c36b8ff48257)))) (q (q (ReplayFast.packedGroup 6 0x33743a7840510fe2014347819b09a2553464d80291546330a347c00505b21a3c55193a101a1036633189b90cc603641338005163a08f434582bb158d204690f881120f10366330865d0cc6001455d82d915460aec9d08be5128603640d796ee92872b1c66c8cc301a23344047861883370b0c0cd468fa43e46dc915916d0d1e597237fcad1158a2b544678ac28d171a2c4a1847b0dfd250e822829521b925065688aa915aa0b94561493f8eb248a237bc0b90ded24ae0f4949e92532b145688e7515a92416944810d211900c6345803092072b1455483af15a92046223922485c70b8c61a8b6706d6316a12ec59707d106be25e84bb15a1066e1588903033606bc30288111dea0972481c00512062414564491799ce33ac60682e51971241648b890502124234696906a920b41148788037120a437248bd095021243e2408c7b70f6220443b286350c22473c8e98e1721b9243e0598224920b184487c891721e109f6301827c89ab2b546858ccf097e1352481caaf25364a248e98d2d21e924067bc846491fb18a44e1422f847208bc54548f98b3623f247bc46d2e212236551848a90c74a8484984492515152629d854910c5023606e80d70119221e443888d0fb21ee412d915f1e0e419a339c67316f523a64708a8c81a30344474475791c20dc446a461991d21d5c90f408b938a17fc30c808a81e303c46bb8bbf06e637da0c3c8f706da061a47bca9506de2a9227fc65509fd23b6204833686630cc4b3c833691d3331c56348e196f60bf45ba48d982ce102a46acccd05fa328a37fd091052a474a345d21f211a0a548e7424581ca091206ccce7198a2b2464e8b7f00fe0362035c06b009d0cf6626928a81fb03f419e436786ce1bfc34548c59a3a2312248c4912a2d232612a88c891a70014268482ba0be2d6483e44e9a44e13a4897411994e6046453982ab1055099e9f0826724490a361468aba9197259c1ad48c59b5a10bcb0e862306b5230666888b9958e12fc66c488bb06e222c86284452151222e225844725cd22060848ac690d32a3456983711589218e29d853f0a8e236a426c39912f51afe188861f0d7d20c64b38356905f05c44e0482ba1060a948bb428d851a20aa312d369267a15342a786252db9046608c9066905720ac83347f5801a1fd41d847ef826e04e493846d98db216d43f748279c2a37341d78c5e904336fc6f483a918f5206e1d58cb68a2b145489e47c58b6e04720f8c1f117bd1e4e3498342824337946dd83ab1cc1047608e81210f8a1e4a404c2d106491fde50d82248fdf1bf436a47e7a4d64b8c96b802124191f7e52d81ea8fb71f6c88481cd21951f6e0e781c9227d1f1623f8d1688b3085422c451b8b761a6c28d475797ea45b2379c7570de50e5e7fa839705b51efe7718ce68f7b16dc7b5477da2de2fd491747118efa469227ed1410e2213f23ddcdc70a7d1eb6687856324bd1e4e882847725a51df60ae92da8eef050c4804717894a128cac1820f043a1c5a2e3d4770b8d1dc62d797ba8ecf16646364711a28242b428c93228e17083c2554709a57e44640e491488dff0db41b08ba88def38d42a946e991562fbc2db46b191821ac412c46e3a23e07248a6468b8d160d9a36bc8df1969131666e8cb719b2131460546cf93fa495a358c03b007e432a344c4ab0aa75554455964e830b154c2a681850c8900360e4800c8d0f142c98d467b875632f2339cb7907562e1a32cc65919925abc67c4659997633241d58cfc8c87332467e83af1821184e1d78da48b934aac589918e829f09540a7943105aa00b22b7c0470fc915ae9a796128a3b4c74972843b25ed146e9728b13235514560e4888a8a1f49e4941843b24ed122e2458ba489ff55d438a44fda5da146c97540a7a44a487c8db922123ea029c91144f184f617fa275ce631bce0ebc63c44d7800a025a160d30705824b9a266c4df06ad0d261a4849b89be08fa247cb59119511c68d68b5925cd11be29d8335029e22cc2834467a4a6135c9214117822e25f222cc20d03d500d601a8eb688731d5433942e18e920b82042c2a101090476256811c814f10e405340418082147201ec6890079115e2cc88ec88831d4422c442388961fda0b4c5ad02d10e6e3a88f5a872357ec40d435586e223e2141c5a305050d2e35e8792868b001c32c4323800e1c2a149c2930a1d0c76343839a861b098c52842cd87d60b32170c36b2fd50a8e1de830c826b0ef409a4085806a021214ec2fd09350a6601f84fc85070eb4a7f427d853a1eea129d12b243e45b4838922c847f001c2ff870f0c5108166f38de90d26377a0fbc4f10b3a32520fac6df09e232220dcd29921ee11c494b41b7862e0cba0dacd9b1931066e6b0928c832b565452785990b2e0db460d418786e62c620acd37f04f65e820a2c0fd044904c60da815882574b94974851b2279035656f80d4824b14ec29f85ad0a0d0366260848e81ab332456682fd193d03463bb82fb05fe34ba05dc0cd25b502d60958ce680e70bfc6e64005abe20012024c80707fd0016039800500921d545084073800a02d43318073030e5f34b63952e80e70124002807306f224aa024c0bb0092035406c80db00e602d400283c501fe0b64a3680072a1619b44b3811b06ba0d7c34c8131095a198c4cf86650cbe01340689155024a05144f3413180e6) (q (ReplayFast.packedGroup 6 0x451c9868139234a445c4fe9310844308843a19348843317d410c83f4894b4d2425286570869290605693531266037a140d33d14c60a022fdc04d05b5053e0a782772f4107360e685fa8213421408490ea947f42cc49449659f4e06cc4b2471584de1c5251dcd1d094e25f2010d1fb246e494c90d802124b928e691b925321d2498492e81cf26c5255600a96fc910f221c4aa919b0c02466251bc2f105ea0b642bc4a2f912612a2516cea50649287637b82da943705ecb8340bb8176469250cc6232a1925164a291a4942f008c7fa4a13a75e0b6a508c09f0c3d283e1c184d685df011426b97710566007417749ff9a421c424fec6051e7127ee033977093f347c48f2844920dd1f6e3ed8c1093ef0c8cb1a49f5ae0a070230bca6f0c2d278e29a89e30a0d27ce48482be93df49a407b80fb086127b610785e292d725ac8bc49e99cc2163474749e7842a3f7a018c23d00610a5614a828b20c91c5eb278716839b07340e790cc93c74f2429f49dfa18e144485f493189524ccc49849cf842e12aa4e6cfe5084e2fd479149c99c3e593a058c0b109550cfe3be89c912090bbe19f82ee9393094c083815d20c500b6137802c938f2d7c60b8ee31825271655b8a8b1dc62ae22cdcd0d1a12166c60c49c195e256d45a549bf86461a624dcd35505b526ce60180c91939167e92c9119020e42ea2c4c59f18be382c2c48e0e8b3f167c712858d18c5167e2c2859f18cd26c660c80c915a5043e0878a96935f55c4c2b486990d22d648b749a9844648da4cdd18f16b24aaa3f3c73f17ea1f9c955473f8e7e463a4c9d12717ea44f24c7d4552aaa298a2cac98f1c22165462f498f8b3e16446344989905e24b2434d171248e0aa483e45038a0621a419a40f981f20a1a4c3c0d91c3611d408390b6930b035c06e802c9307490c5fa917691b3098c04488d89213242434c49819ffe418a4bececb26d258d24bcd16f247641ec9188f0d12e3015cb1e4123949e048a4b5cbf524892596a008fa70bea1da20a2c06d069e0512191d4551a3a0c8c89882ee92a709b415f4579842e083c0f5451b8b7607d42bc851a8c271ddc1ae458f9ef23bc423542238b1e088c3098387075a163a140c69904fe0a0403484aa92a3224c255494f88525562449c0f51125252e03484a8928b2fd496d49438e42231249fc4a901ea11aa49ccae5061d15e62bc92e4920b434c5fa90fa918b10a451848638c321542411d1a90a2246ba342c6851045094619a82510899204640892c48fb7414c43187db0892454c0e49124910f2554304860525d90e861d0839f0e52260a434c5bd2801218e84f92ad08924b2a2d0c8630b42167c675486398361674606450d8a1a27ba111c2231bb51a1e23b847f254d143634385170a191a1e34392e8907728fc67c4811a592145c955473b8e561cea33dcd0b0cf6332a34dc1b30ae507d60fa869a8feb0044b24473b8e661cec4bd473fa35245a48d0802122f91a3e24791968d1707243fa46198e661cec39f897a8c0f436c8cb84752341143628692e28af32d6486d847f23550946128943089b720ec7388504899b2ebc1d58be2898f5eec0b785232e5d126e17e8c0288f3336465b8cdd11be302a1dac8070af10d5e60480c915890aee37684da85272b24133c1af0982339a129d099020e43ea02ec6d3044a017407a802c847b24e40cac10b021a411a018d0e3246a042483d4029800e00c445a8028814f1ec43029670805300c416180a700521d6c00381950992197c9e888bb078a259c1ab88c50935065601882c3014e00a43ad800727a22fdc21597a91175029e018886300620b0c0028aad158e029c0a5d37d21ed029e0188aad0586218c34740318576001c0a5803100524f4432e86630eb6065430d80a6832b22ec1e280070bfe259c26640a7ac12122a018c0290cc6173c0028031014e0a4c0ca8253137208f2027c04f086a006c07c846b2691094e1338811098d029e018863b00524f4432e86630eb600140038abb0c0e17fc16c8a272742029c06a80d1036a0fe44a789050769029e3ad8f7d032a27d2018c0290cba198c3ad800517ca00c40539609047b099c563868b1639029e83c8a7f047a514a018c66300521d6c32e8be527a2001430c860705b24e8405380d101aa06d41fc89050061029e90f9079244a29fc053825328a611e449f46198c822864303cabb00524f4433180050a12563c16c93a10c3220444a788e9036a240c25e807f21210a4e13382931dd62b22263d21f244a48b48708607098d061e0c3886890ff00140da4117963a373417e8d3c8053045c35c8028882719bc20947df8e9657a21dacad5158a0eac561433187321bf2158c8ab0b61065631d8755000e19742da85fe822f0ed401440f180fe2dea046c9fb066100a60028007005221fc1618aa31176259c1ab83170bfe1834387831306b6083410a8b1b1b5a0f1419c80ef056221a425f808d2166199418886eb0dfa045cac987df266a03c4a008a190ace119c83080d90c06221c1fc8634822f2c6c077819508da045a046c2b1067202342369711258e4aac30188870c6921fe15d887f0cc619743308be52c1121fe0148aa30576122a402c0a9139903668548107220d00a606c88630051066e5608ad515a62a345688749004f08d4013402981b20b0c5568005158e2df466c8cdb19a2) (ReplayFast.packedGroup 6 0x2a603f95aa805b04ac27e8b472972145a010c02d009a199400389b70cbe221c02582d9064e12b405684d128aa02a41e4837f06ea50cc242871901be0a046008ae50a12245c01084d30a4a1b742ff88c50c724c7486192e5089209f2010cae50fce008439f894913f2096cbb48eb881530c9c1af81730152035c0578ef1095627cc4848ae511ee0aea0b9c04b000e527c0f1816711b2077444982bf0fed02b619393cf099205cc1c28a0b03be006c06b8ef1015a10c48aa80d11351077ea4f892b28b905ce9e7804b064e0ddc15f89f711b2037c76281731de214240e9d1550446192a0b8c74f004d017e8aa87e6805b001c33282db136e04b432f832706be001c02f93cf0cca1324204822506ee0afc68e8171048205bc0b3816d29ba51742f4802d03be2684036873305da15342e6417189920afc68e82630812221c9aa93cf02a6001c1a7857b0bba0d7416a88ab0b7214240b88525105e1274029827700da270c0ce86a522aa060419f81d315622da461b89db18d5074e1a381d2867f2c74413833e83a7119c0e9847996160ebc59541d3845603240e943478f361e643f187fd12de0d1caa18d8e88cf48dc129880a86bb3474204935522aa088cc2585c8869f001c2f1820b041a171c1a788ab14fa278c8aa858912250d3e8aa822310224b144828687067e25d2112d355064e03e40f2816702da0e1427f86170d7e4554068846683cb240c23686ed05a224f46bd89b3036a0bf41ab40f9ae22612c66840b58bc608341c2896706ba347454486be80bf0c9c02f837f06ea0b1c25694f30336102406c80f903ee1ba405a8479127a35ec8aa8475020e58ac85b40f980b61ce4455893d08fe02d202fc2c7064e12b41af80070cca134420480f9116e15ec1c2899d153e06fc0b7816702da0ac40f281df08fa299c27f88932c9e0b5c37f822500be208c04d834f10ba261c49c48b788120c9c1af800702d6059c0b6932f266a0e1427f8967116e154c1ae8ecb095505ae15d97111af611b41688553019606d207cc327000e0afc0b580f902ce05b4997802d13e61a2207cc00702d60afc1bb8409064e0d7c4c489f30aa603e405886fb0f752626131800701f60d14169826f0b7a2624286818d03ee2702058c9f32c9e02c416b416b857e0c9c0b5816f02ce05b4158802d112627cc550416b8b6e16ec455816b02e21494016889312fa2a86b2784aa953f16dc37d86d788da241c36b8d0b197a332c7828c168daf5abc60486d7199d185e34c8616953b168c2c58c66930334748aa480b90162fd44c0464b8c96266a371ca9d2b4a1b8a54ed13b21fe072c9624a1f9e2625124f4d05122a91e563ca936522691eee2db805b12250cc626f8331062118563dd95548c1f183c30a91f0830336245e88181173d208e41191969327187c21a491591560b5a409cdd11b0e318c50f8e28894b1294218480ba13248bc5a091888f7f41d412790b68ad322b417540b78ad202da35fd15519a104b656b880b0259105e20b86be8edf105c3b78231162d19b64f49481170517b62d681f2828b001c336814506b9010602085ec8edf105c35f8bc4845f519c1178c768a93272c2a4461396fe338c3df8ce88bef45dc92189150edd17b6443847113264b3c97491972cb6204a020cbf5110e11c44c9919d235e17dc02043c58eaa10da0c1c3c5062217b40c18612953709b4aa64517a18e145c861496d9c0a381c6fe8ee317911afe11c896c850b515c14282f0886f10dc33445498a9214fc35f853a81f30c344ce80f909552a3eab88b66950f379459a82fd1aa92a1654d8bbc950716ec0c6891383ee244a540c09f0b6929fe17d8d3894f70bf44d94a55aac629547314a75861a0a1a098c02302620b5a539c27105792986118811084fb498498e91ef25ca430cc1c827c8edf498c8e086110edd296e5ab8b3915ce53ec5a2459f85fa354a129cb6317ea094a21fc43f0b3e306a438c09f1469115e0fb887080b7115c02d8c77192a162c6474a53a76a26e2526c2630112199432f894d0b9521c60f8891281b3036492146dfa9a20e120fbca4d24c107c60fb8b5303e22cd20fbca5310e107c62c58b5a831b07d436f818d03ee07c24e0cb4d13822a7252ad563192e16647484a4da186041c88f409584720252314c3110c52201a35fc5b70aca1afa31cc59b138e10fc2cfc5991a1513ce2db84f30c7104262cf8a4d0211294e2cb857f16ad253613a825685db0bb44a64a518b5a5eea4f0cf79073e085c10943f587ea4af2475cd79066d164694f90f708fe4a2a07ecf1701fa05ca2c2c5910b0a16747474855887623aa3a0c9e110a9115e22b874092034d5448040358c1200d2462c6571189293e1bb84d6949309542ff478986d61e22513c509149125be1b2896e80130f0c004491b8eaa289a475c2a911d5095e12b891a837b1bec0de415982b236b24f0c37113c1217601d885c8e134aa40ae918c839b07343844a4d821a042c82749db8462276a49cc4671271256e4ad8606845f08d4117490f9f2a243c23546b78bea1adcbe740a5936a029425f8a908817098c044840a903f505440f4a4185b2037452046198e5618623d0c9670f4100b6169802c948b2a4406482e29487231c15f49e9a90208ba3a0d81f13d116be20484070b5e07ca1d4c7412b622c241d48abc93fb42fc0e3904c87eb))) (q (ReplayFast.packedGroup 6 0x50c442685068033007425680210cca1a0432f805b09a20b64a2a8007009a17fc194801907060dfc15f827713e61a8c18685090c96455405393d5044605a44c240a78b1e273c1cf401985b25154003804d0bfe1834196832906be02d405880d70d821a841bc86d50dd6036400c812d0cb2255ca0d9859014e096206cca5d04fe2b9413e89a3031a24bc51440d786be001c35183850a6e26744a7812d01b2037406b80191ee24f54aef84f51215036612482bb13c223da058d455009a0cb4194868d06ea0e04a7986a314ba14dc13f84d315ca231405886390c2502d6003804d0bfe0b64194835f0af602d42dd86a30b623c5406e80d7286600640f383790daa1abc2b289a5089e2b9437f865905da03440da88e907f257b205ac57b009a0cb4194868d06be001c350812d01620e144ce80b5003216b49ea40b58b6e0aec45588f6816304b405e835f07920dd4a7984850336297433684c5122e09fc0958d7b12ba25244fc848730b2182c16f947c80b700740108681000e17fc32f866505b213249da805a80bf352c17e8b2a80b713249e7804d0652016c1448383057e1a8c68e8509274e017c1d081d280bf1424291805e8157203c6a1405b89920134196832906be016c35083790daa1bac0588a5d0156178c1d0820f28ae0bcc572846d04fa5c442d080d1247102c600c84a10db102ae2bd86eb0b7222ac096846d2e22302c66182c919b9016e02683290d464e9c52e93a70a12001c1c28a0b133a4f4c218805b07424554068822310d21df202dc5090a4604b402f4021803a0cb4055802105b61a0400385ff0cbe1994268832901b207cc05a8377057e09c4b1a80b11156016c22b40b5803a0cb401086650d02197c00385ff015603640f984d106be03cc3508381016a125454140f3865a07cc16d82c7065212b41af80f3025a05aa079c4ad06ea04b437180f30336305c60d88ab11f207da06cc2db09a20cb419484ad028a15e4a1980d906ee0afc13896350d11036619684590af60ca41af81470d420de436a86af056216c453385670aa20a04572954d05da11f437f80d1036a0fe406c4147865a11642bc83290d4617b41c295550486577c48484aa828b0b6c16384d1065216dc45580f3057e09c405840f389a204b448b894101e6036449e8d7b22aa11d40838495216d02ae00e802105b61a0400385ff0cbe199419683290d1a12b40ad8a0d268e07cc00980ab06ee0afc1389635122a1eea055c1f3000e02ac1af8385120e2674375812d0dc628a460b825d183502ae1af8375025a1b8c0cd8c1716be301460c8c0b00fe0532010c01d000e02ac33286810cbe17fc01080d5865a15e422c877129ba090426186d90d4500862648a53065a03540108383016b04b437180cb1819008652993cf065a0ca4351850900420afc68e864b22aa032c41340218bc6083c5298007016a2b9468e802105f1035616d82c7279e0ca42ee80d50d420e0c2dc88ab025a0794b8880f399a232dc6058ac70506337206aca53279e0b6c196805120860ca435185090b5203541c28289057e34748aa833f091e11c430380d921525c2c96740d5800e259c4ce93d505a2619c1ce814481570cb4003815b080e28342af93470b5e091c284869f0022199426485ff0bc6294c105820d041e15cc43184311472008414486e308be244c0558c6d153a317a055d04312ee60ac12c87b70f161dec167930126da451204acb8d152e0bf45dc4021870a090c068812d0dc625dc5548a7b181100760108095066a00741bb804d0cca197c49680070bfe0afc186831d05b227dc13882770512035429f853b08de291c2b2951f043a222425580ab0b6d035612889e9008102ae00385dd0156051c44188b3111216e428491550081007604a80210cca197c4968007066a0b6406a8b0f003a13444db80f2803b0a04a2a93af04fe007445940f3a79e0e1206ac09515ca013432f82d905e20084332892d000e17fc19a80bd136e0d242688943144e03cc06a846f069a060a06ac35f19aa33ec56680d519f25bd453843498cca26dc572865f125a17fc1af93cf070a5cec4ce93d50dd602b4250827d08da549a1a3ca630956085c107821d13a2268217cd1551ea2514c41542ed8dfe2e8c5cb8a0309aa19cc33d8cad11b90b5616d8335125a0e64516427d8c8633846648c1105f233f2112c8c5100d03e61bd886681e735ec5728982815b14fc342853a81532c7c57f8b0b165623c458e40958cbe19940108007012a0ddc15f833505b624b42ff830d04e20e6450b85ca812b02543328007136e197c010833505b624b42ff80a9161e0c341c28399279e50c4268844d025a02b2054c2db058e24b419a8007136e12b41af8ae5015213444a18a27015a3d4cb9d83150cb2049436b40ad870a53cca78820f015a16ec66a883b0fb502b630a8549095502a616d93cf09920e14529834d01f20cc4a6e81e4812b199400389b70cbe00842569347080e00440098015066a0b6c49685ff015a134404a8b0f1012281a04ac2db066a0fdc1af800715ca250caa683971fea5cec1cc83850336187ca7987bb0cda03cc22880950af62954371853909a6271a04ac0a919b2334466d874f012902a6095848116fe32ac67380a919d104ae41988350f2221e42e98b832a0e32ba056c65f0cca4f3c2648385069a0d2419895330861) (q (ReplayFast.packedGroup 6 0x5cc9d78217041e3de42d985f50c1a00bc0f785ad0d460944020402f81be088c0178979258e3ca48c74059a1724c4496d91a510aa4bc2029c75b081a0c44463983f14ba01a40f0952a807f00b416c803b0b560dfc1c18289000e255402297711dae0acc177806300c2019c0f0952b05d617dc5fe8117145e55fc9da948505d625143888585261d00b601f82bf00762fdc2d5837f07060ddc003888b00a6016452980a700a200b432980b0805b014415f8bf706ee00b419482db0aa602e41388c3f089d00b602882bf051200b422c82db066a053c2a8402d9116372c29f82f7005a146a058c263000e3b2c2548a2f2166083c0d6810f08f22ac2053c32d064e0b6c2a9955504e2560c13785ff12d210d202cc88b0512016402dc9a7094e27ca02cc4cf13fd014e144875b081a0c4446380eb0ca6006c23489ba807f00fc159803b05121b3c2fb4047899e11a45f4403f80760e0c5fe86690eb60acc9bc8bf706fe0b6c01f8053008e553416b811700b60ca450e805880b7001c19a831b0bfe08fc306842900ce289c04881d708e200bc30a8f291c922c82023c05300760e0c5fe86690eb600fc16d82b326f20dfc14484cf14a6011c19480591c8e28dc11190fd256e1c2423a92a880b30b5c08b932b11561f12029c03b17ee0e0c5fe86690eb600fc159937912aa16ac1bf835f05d6014c723954d1c6a28dc04c89ef099e5a3c10b821d0a82236c2a881cd0bea52a408e850518f631e46288c4316d631dc28483ab00b1014e01d838317fa19a43ad803f05b60acc9bc89550b560dfc1bb828905ae014c1948a1d265622ac1d185b7042e0474b1880d9099e0732029c2eb05b60b1c003833506120c6c2ff80530852289c02d86152aaa4ff42ab83f51a56029c2228e7308f634a2053d107232e44f414c92e280b70d04b18804703ae03540708579150e035c06c822f09d613040e18a9905462bba029c4cf14a6011e0eb8f13017500fe159837f064e558450e893500ce0bac0eb81168077027c006c663095a0064b05801d001a1344332865f141e011416c94550076293c03a835f000e025c4aa97711dae0a24159889300a6018c03381bf03c2171c25593af2666155c3148f7908b61a9439985cb044e078cb1f833509a6586c3468509008e00fc4ee85f6808f4acc95592c70876266a01fc05b007e029c4af804730b2096406687af241a47943ec8fb8814f02540c080ab2b2217cc6ec40478a3a5cb44af859730b209644b687b7079e1e2c0af8163026652f201fc03f012a02ac6eb839b1c6d00fe28e972d12be00fc12c87b70f1621b40af81630b4e2d8409b87052e0e12c4935400d80320034507832d06521a34b05801d000e1344332865f0d0228d42ff804701f60d1426b404780760b6c2a98509012e25549bc828905663fd4462838711561ef47b58507037e207c2bc81b10af6089c25583a300ce1bac048802f018229ac06b8a690fde2a1c0b187df0f0e1fc41d9403b86fe025a006c0192c16197c332801d09a200340df8a4f000e025c4aa804705120accaa68887125a0b542ff831112f6188c0928a27135601044af972d1d9204e497a931908764b8a006c019141e197c00e84d1149e0d7c04b895526f20a24159837f2a9a011c124960b110e197c3328075095a001c16a8335125a02c4188897b06120e5c2ff8a19144e247c3068041093227744af952101aa032c12d85b70f6e1ec4a56876509a600ec00680d680770b0401d80a70c663ce40e4905d02662714a5e80b51875011e04b82b312aa001c19380472ac228744498067095503ce064952081ab4aac8c7984b2a4e033205ac1c12ace3dd200ec0190cca0074bb88ed700c601840f0945c80432bbc54c88e5166d007600c960b0992197c332801d0d02135c00385ff05b6283c351850914a6035419683290d1a4f3c527807505120acc010897b0c3228c4420806727aa02441c382d1005e02d429180cb81961b8c06c8a68816b14241af800710c605d405a40d9984a2acc17e8c50814f029c3d28a8a816b03045358a691a52209c275862d01ae036488e80b521b5036634581c92ae20f3c61c88f516d5035e89380cd22790306c258607058200ec30287ef1e72447405acea721d900864aa82b30512294c50786a3065a0ca47cf823f0e66008429185070bc6082c2bb40218a124f3c0108a6b104e257ca9086b1019a1452010d84b0c0e0b0401d86050fde3ce4a90895a803b0064b0584c90cbe1994256802105120acc9bc8469003900ee867914508ea44f200ed37912aa293c00382db003a02c4168803b12f6186416a88fd00ce558201dcf9f0a0652b447e803b0e660904b4f40b18b963fd42b78334807716e4065850d1c9652c4b1d401d85b64de44aa93cf149e01d41af80070a121dc400e8153064e011cab087e500a6018c03080671fea171c1c388ab11fa1ccc1d1819d0416178c109857b0076016e30791e925f100ee443805b0076045c238895b0d1e18d4a77937a8077221c4af952104b61ebc3da87b3025e1fcc3e9803b019a296201dc03b309602c40cb878f106e217c05a83b10766035c06082fd128e30ac614886109c2513206bcaab060a2ad43868ab6816b032418383af14b502c605380f91515029e0648a95075e2a9a02dc9dd1305007619a892d003a14fa010c4d70031007629d87770b52) (ReplayFast.packedGroup 6 0x1c46b88e2809f013c49f8464810b022419c80490c7a0a2404f86630cc21974002800711c6259c4ce85bd09be16d41ac8273100e4da4418820d2c22010415b9357099e021485c408986ee0122042d26f26264694986813d1d5501b639d854c8093012426b8088809301b402486630bce197400294f1041e12a4061404980da025c04f80850092198c32e8005000e022c04d82d901ae128cadb93af12761bec91b84a9041e088c06e8f61145d035e05e84cf276a490491a917523f24944589847301ae38e45958cdd1c42376c3a9875f01ce0a9417340d781ae375c6e78b0b04721d2c24840d7875622fa04dc09f010a025c036808b0cc6001404d80c3899e495a04dc09f0cc6197425484a3041e0874059890f12761bec99789a8811701b404b809f010a1ccc02486630cc21974ad7948726ae083410784a9112e135c331865d000a001c01882d92a5a2974a4480291496088c48d87dc806327c458e8827006101b604b809f010a198c330865d000a001c26b808b01a2560c036948726ae03e4107861d2a5a525c4038223047a02a2036c663012e135c045800501a2560c26780c3013e021432e8661000e1ea42da855b0c6218ec40380a90136035c036952d2165037e0b7892c80db085c107837900d9035e32e800701321f1c51b40c3800a0344a0e848b02564e8466182d102d1022e26b8097013e198c330865d0c56001400385e729e22a8c113820d041e0d7c04584a9099e2bd4a0e812519b2335c33a8cda81371ccc33186610cba001c31d86310f5203b440382230b6a13cc36492be812f01243318005012e01244568034812f025cb0440858cc2001c1ff85290f9a1902024d3470022101c33080070136198c002960b009a42cc044865d0cc201249ab820f095256bc20385a9290e1e9c17a8ac703022b545678acb15522afc25782008093198c002960b009a42cc0448409268e101c0088509009215eca60815b01ae1e9c56388d115a2060456a8773035e174492b91472172445c8f69313261a21d402a80850c1204e43cc94811e72007c0618ec881af1984003809b8c3a5074a398379024d012604f8663000a001c04d87a7023229b430e8351009207c204dc005158e2b440c08ad5035e023e2cb930e8113186c32086630cc2197400280070bfe016c34c809b005200d41af808f085e013c4038da90afa0222047c35f0c8239b406b808987820844044842704ca03449ab8a15158e336404789cc81af1ab400384030b7a137c066c08b100e062410e9349275e287204dc61b268e101c0088f65086a3f7c10e821f0d2e4d2202dc3c701ae27bc2de8624806b027c33196090c36198432e8007006a29242de85b509be016c06b89ef14761cec4b487d680b75b64b0482d912fa1e9c43e809b00b6111c82689df08f6033202dcef525c649ac85492e9220e096409e80550c121ebc166812f25ae13dc1c3964e806b198cb6c80df013e2a4cb04861b0cc21974003818f0f4e21f404d864705be016c18287d10bfe1ec42da802b215200d4974405b952642cc25e810d215200ac3d787c100b61efa06fc09f0cc62a4cb0486610cba5b6406f818f00521e9c43e809b03c212f408690a920b20334b738509218e1b6c51a40df8cc6582404f861b0cc2197406f41e1813e222c330865d1526582430d985901be191c0c787a710fa0b7c512418f8646198432e861b137e25f476589f7056a4a542a3825706b1037e4968a488137027c003888b0cc21974b6c8a930c56582430d840f25b642e401b860b00561ebc3da87b30f82211c3e9809b228e037c859830505be483c52485bd0b6a4c349898f13031e1cf206fc09f05b2483c16f824f25fa4ebc2ab85ff0b7a16d426f930d26263c4c3ca409b80561ebc3e090b900aa00dc04f8005000e054c0f090b300960b6490782df049e09a497e809b0eb24ebc06f85ff0366201c2de857483c300ac3d987d30f5e211c3058037013e0c1c56c830505be483c524866b0b7a16d426f930d262649bc28894eb06aa583a0ebc1370c3a0a320e9c2a1308505961528164831f19bc09c935f111e2bf40b086950e92063c28041c3a83a00a20d6c61109b21ec43b2860b05163b7a0cec69905b20c8a0cdc2b709ad063630282a92ca5060e302965b2d1106060028ac882e7158caaa416b92f6264a0b4ccdd1036265a036c06d28e5058e37883ad1905057e2a8814f800e222422c4091924a02420a6d7bd2d81052649893b4828f2cbc2608e4c828b01fc5644143857a135a09fc13f133d04de14484d7052d04ce32d84a72aaa4d4a095c2892a9a03e42678125852a47b207cc0050eb6179c9ab90df01a1035eaa694a281ab069c469407982fa03543a582350bb221dc42b95eb113e1e4477186a701965a4433a8415277a22bc03c8601270604e497040d580fa0dccbbb40cb82fa4b32060c85907bd02ee07387228173025c84140b184c627d2053c23100fe1d441b893c3034101a694580cd2309016e16c93b528aa4ebc7bc90752106427402d90890712349416f800520de236438c405b800a050c38c840b009a0c9c014405982921912029c5a909da21042f187332e6d010625184a9043a243a01fc6932f7a5cf2017d63512960a1a016c03b06ee16ac5fb802d007e0afc02982d913ee428c1bf83830512016426784890ca656dc02d94550952))))) (q (q (q (ReplayFast.packedGroup 6 0x340d48adb163e080459241a98b460ebc17e8d3f292a3512087c3770801023e58580d104222ff408781910eb6375c11c93e31bb61d2469780e50062045c04782bd097e165c16282632d52175c03a868d10e60b9c12e87c9017a1c7cc324191806219a2087cddb095a08449f18d2f077e03443a4810f1bae003426481171baa373c2e086ef0b16193ca7d978d107a36940f387271ae604be35383772e9a02aa087c21127c61d2425685cf021e06a46b980270129043e10893e30e9203446978b0b01ca313c018803b022e0b1403a85ee811f034458593e317fa0ddc04a8d73003e1d6c6ed8dd708aa3744068803b005e045c25f808e803f00ec334400d81a204bc006801f021e2b6a006c0d1025e4f8c3a48117161600340c882310129003658580d1025e4f8c3a481170eb6001c1bb8d73012a08c41098c4f01920c2c6d283c31e6e003447142138942054c0b782e11ba106465858bfd0eb6064405e82131b4a0c2c1e88c4e84270b647bc41918eb6537416d8031189e0b1c33482bd050613246d281bd0df60c32097c75b000e1f3431f838310ca4e94162937901ae3fd2087c01f01a2045c3ad828927c60254119837107a22ac41d785a32a865fcc2fe87ff0ff62c8434887910fc61fa42d4928123220ddc12d8aed021e1ebc7ba817b0d860b7c097819129a65a3200fc75b05fa08446a581571a460edc689801f0129084606881f7800e07d63e6863f03d70e0c3fc41a981a24f8c0f58dd7161608e41bb81a91ba2164cb9e88770f22214c0f781530a3e02542699369015605f435381930d8e01d431582c483df0ddc47541a981a20ddc585823902de10046d286f103521f7a0f5c68d0d2637440b7972e8353165c6e64157812a034408b83ab0de24f8c11b82fd06e2007cc2b8d1310061ff41bb879f112a0fec611824102ae15ec2ce85e1114a03546a04157a502097c3f5401f81a2045c9f18bfd05fa007c0f58d22803f05ec1b882fd003e308caa183af0b461ffc40187e30f3e598cafa8309034a22ac6a2401f82f61aa41b8875105fa266411b83b9000e06c422e88e3099234fc48085c501ce03546a0869305c25ec4b83815302ae228c44e84a104121f846a281a92b52114c00f91a083d7601406841e7877a1d24354872683cb194c0dcc005099d03d6114822b045a2a52049d56103d500b632b9349043a128c214842d0c36189c04984a70bf200b40dc843729a21d6c25380d1115a2b941af80f5041e222c02684091fea50dc51f41b9919622b41e294d1005206d402688bb037100b632b84a30c36189c0498221057a186c31382bf2c1600b20f0d387058506ee0958b38831f158cb348737004619942f441818302168c2cb8c6883031d9c71c4169844a25ea017c02f019b0014018803b005a1cc40b4402f86ee00c49a3960b002200bc39687350e861954521402fac1614bca60804d07060dfc1bb8005006200ec2848181078e033415f85ab17ee09c40c7802f099e0fd20c7c2632c1601342a88215041a55ec0f590b3075224440874181ac1653040268005006200ec2bd838306fe0ddc1af8005057e19a45fb89f304c61d6c2a690b3307a2bb45938b2912c2105cad985d482d31d0c33441438cd2194c1c5412b9ab20bf46f44127a096429423a90b4824b1bbc2c08a3c821b555450940f9a6fe095c6d640edac6a27aa06fc4ab11a502be0578e7a81af5dc40328142819b2fdc3ad85ab0caa0c42061c75b2885026e04d8d0b0b16339a04dc57f0b0d025e4f7958281134c5485d91a70e8a4b72042c3170d6d01ae2258880809f544445e4049800a2aca01ac0351041011e1b88b6a806b00d4c2a8c50806b0ebc39240318cc2198c0248005000e238c018865d013e137c0239357041626f404280890c7e179ca4395af0b6a16f415c863d0c5617ec01a8223009e16e440983b5089a1d6416d404f8a12266a023c65d0cc2027c3318049000e238c26f8089056a011c027804d1439013e04b80470cba198c024863d0186013c002806b099e118c330809f000e238c2da84df0b7a022415c82b5006a035c066809a81af022c28680cd9256287204bc06b0cba198404f86630092001400388e30b6a16f404482b9089a272c01a808b9642382c25f8e2680d7197404f86610cc60124002800711c6137c31e80c3008e013c2da85bd01120ae415a8289011601ac01a8a1e811718f40038807013658fc28681f5261d01ae3ac8a1c808f012404482b500621974330809f0cc6001400388e30b6a16f4061863d00d6269c267808b012e201c1da8f110376011ca4f82da808f133c0239256812f17ec2db85b1139607a416d408b8cba198404f86630092001c47185b50b7a026c04b40318cba198404f86630092001400388e30b6a137c2de80c301120ad431e86f700d6269c01884cf01ae033404d808a81af0ed410b82f5295a616a066c5b101be16da018c0c3009218f4331865d01120ad404f8661000a001c47184df0dee01ac4d382d90b7a0ae414495af0bce521c9ab820b041e24b41da88a905ea10242dc960900621424054822304a6045a061c0490c7a027c330865d000e030c00380490c7a17fc32e8007009218f404f8089056a198c33084df10721ad406640c38b7a17fa04dc535081214e204bc2190117101c796402f9d96560c01740898cc6012432e809f0cc2) (ReplayFast.packedGroup 6 0x1d2c6068b7f195600940ec4027800a2cdc67482fb1aad003e53c800b800a03a402f8a870e9e009c5dd8b0d046234c407283bf140201ec284887f001a01fcaea84c12df256ac43b80bd1aea1e4442b800b01b2003c6f084c726d1003e3a7817d1dc657ac9fb84190326027401c808280170014074805f150e1d3c0138b0d001a575443b879109822eec03f85bf046234c407283bf001637840be95d70325002e013800d010e002c6f1800501d2017c5438b0d1776130403f95ab1aea54cc03d400b800a009c586805f150e34c407280e9177601fcb7c80c5017e1d3caea887310be13041df8a05140201ec28481a52fde160c9fb817702f2003c41688510aba06ec273800b28fd021e00280e900be2a1c3a78027161a0034aea8873106e2eec260807f2b5635d469880c11c025cac6f0405f800a009c5868d3101ca0efc5dd807b01d221fc0da80eb0eb6064425684c9001a37742e280c11bc2014c9d38de301b20694034805f1ae901a6118841a804f01ec284800501d221fc0da80eb0512021c1b88031004e2a1c3ad801f058a582c0344027800a03a4043810d001a06ec43f823306e201ec0da9731004e0364260816f16020eac378802106861a34b97410d800a021c018887f01d20dc403d8007036a03ac0dd8125075e03640d88dfb0bfe04ac5438027095a133c2d5802d074a043416c8a50825700143ad8771003e6022092c00503760034043803110fe03a41b881b501d60494543875b26b2007c16282bd2c163474287412581d21d44043837104660f5c401887b10fe06d409295d902560edc010412b8b3e2cca074c1b50f9d01ee03d8bbb00f60014043cb8f05fa2a6203dc07b000a03a40cb800d036a379c0958749040a01fc118887f03de021c1bb827306ee001c00280312e4e0b1413a9561036f06dc2ff41ef800a21fc0da807b01d2065c6f380070d521a9c6ba8de103160ddc6d68f8904ea17fa0cbc00d00fe04ac11881b510fe0bf410c874d1a9e0dc434997131aa2065c3548d1503160ddc0f7827306b20cacab09096832f1d341b897131aa25c1c759817b075634541bb974d1a4903a603d812b046200140da86a5001a01fc07482fd04321d346a783710d265c4cb838d5102f61af468a40e980f6003403f86a5025608c400381b51bce08143a48967010f379c4da8a1b1ae901ee43f81b501d601ec352872b0e66027c0028b37165e2c341b88233000e2ce449097f3115e3acc5598b35010e0904be181b11342080400f82bc80f706d40028b37165e2c341b8823310fe01ec59a8b390e3a0eac22a88af16022bbc35383772e9a2cc203dc005036a2484002887f05122c340da8b3701d61d6c0c884ad09922cb40068add01d2193c0608371032e1ffc03d889f02a611040f78aee832f027c3ad8311000a2cdc586875106e208cc00383d7010e1be459c83ef156606c4100801f0d464a8a043d599161901ee3ff88030f22227c41f81970d9a124c03d808683ef088c16241b583ee21fa013d6af0062087c17e875304760f2400281b5000e0ebc1d580d91a4a08840138d56844760249bc829a84431c0443b889f04421b2c457868d1a9e05bc5c7972f02e23452110c6a90d4e3454bb08d50843f0f2400281b5043e18ac31f82192d5e5a8426586a910ee2bbc44f86cd0d1a2ce41d58b0106ee3f3210fc00516720f2400281b52d5e1d4c11d83af07562acc5808a992d7e21dc10f837707062bbc3c48218843f2a6400382c5057a01d49bc80652ef6297c2008aee8433561459b42138eaa00c400389b680e701cc58e40cb82fa54f4065404f85a20e7c10b804e82731d045428bea81eb03d47f68a8e81030a24040408387da04e41804081a8a602040418a98842319c49e241ff85fe126a0fac2ff160107ae0188b5c83532b1c2598cd28283001458e40c181821512059c0b3112611a209fd7ab028204fc7624157806222d2097c6031765045e1be84d681a31dbc2e784168157078c04f872e812b0f243ab408f81fe099a03cc25509e1017e1bb8a08801b001400380d103ea0032013c7cd03d5003604780d127c61d440068dc9022e017c0ab812f05fa12fc04a88fb00f2009c055834b1a2504be047800d1b92045c097805f0b2e055c394823b27c61d44558809506e21014467887715fe1e24be18aec82af023c02f8117001a37249f191e7012904be047815705fa04bc61180d117fa0644256800d1b924f8c3a880310076045c6a582c50b3203241d7807505ce07fc25a412f811e055c17e80d117fa0644256800d1b9208ec9f18751000e352c018803b022e0af42cb85d710ea22541e98d230362229c13a812f1a25055e0688bfd032212b40ab8aff1656023c0068dc927c60eac0d4415781a22ff40c884ad02ae2ac4047800d1b924f8c23c81a9ad6e02520abc08f001a37240688bfd032212b49f18007036237ec100801f0bfe0af413a8aed025f505c04a400d811e4f8c3a880d117fa0ee43ad8117032212b4264815715b62c7c2e2864f1656003459294fb0dde162c41e978d03ce1c9c57f812f15d9055e0d480d117fa1d6c0c884c9011e001c17e8c231a96055c69181b11bf60354100801f0bfe1a8c1628337057a09dcab042018c7a229a0d4c0d117fa1d6c0c884c9095a023c0d4820105fa352a100c0d117fa1d6c0c884ad09922cac0d4c117011e)) (q (ReplayFast.packedGroup 6 0x2eec5d78be30ea23a8a034c0d3004200e4264807d018200d407a808f136a01a45b58a991776248c4938ba1175e2f641dc875130ae068c2e280e70436200c3fe8209026a1e7c44a817f287602fc06287610f0a2ebc5f182cb02c101a6069802100721324060807d01b231446d38b0d1b9a37746ba83bb03461714073806881b301f404789b501a60024060803501ea1d44c2b87fd112a23946b88c3917ba365a069c0210072132400584ad018201f407a808f1bce36f463c8b370c92384c72283b9034601fc2e280e701961c8c72b80d31b2a05ec10488032a86398a069c0090016034635e80d0819701f4004800b000e0d7c2998967299100e601084ad0182023c01c807d0182008425680d3006a002400580cb17be23946c98a9b11a5032e01084ad00fa030401a80cb2d6e2ebc1728be281a700d407a80090512002c16e8bbb18a228045028da7161a379418183bb03461dd42df874f28921f5419080bf020e040406281550ed605e4aeb40d186ee5322065cb6b18a20dc4b5540218012002c32a81910eb601f40608035011e00c4b9489b50106032cb5580211cbd032e6288da71bd20b946f24021801226bcb5580210ffe1e440654083936a03d40048a550106615c01087ff10061e4443d80cb2b2a57644728d8481972f7c6c981c11c21030600586550012001c16894972742085c13887132af5028e32a800705a2525c9d0821704e217fc4e18683074d023e004808780160e0c04f80070f9a18fc3aa86550dc216d453985fe80fb29e4004407b923a23aa039d77105b5017e004805b80620b1201ccb3700be397a007c715072100260048aa300121d7403d800a8013003c3608009070a01f2004c0870012002c01c88d3007f00c4a21403986720014047807300123c64005800f0d82515407d82c705a2016c0688b1b0c5e00140058f4d007e3d1401c82ff07e2233c559857b2a5a5eea01cc6f10e9e2c345dd84c12baa52fcb7a9505029a237c43981fd00721fa4108839480fb01f4047c0050012003c5648cc519ce3344260808f2d6e2dfa047c08f00161954662800b19d60eac65c831309b9023e0048ce7001e021c6688005159233143a895d510ee227c26086c100162e6c65596af01a618aca2188d319d651541d582d11971021e004800b001e021c3608b1b011d021e004800f014600140048f19001e2c34043807d149e02d6018812c8147001478c8729001608ec1b782ff16720fc455988ff00b60eac0cf88cf30ae3d142bd81f10ffe58fcb20885709a62cc4ae78a98811f00145648ceb198a1ca451488ff19720eac148808f19a101f626b800f000a01f4586836f14c9027601892a0810f35d41b4807280fb0bfc00786c109ae2c6c5dd807d2125002600786c1001600249ac941d2a99002626b8087000a002c9e7800900e602744c086d0813b528c3d540878016002400786c12c16021c14b81d70c81021e3ad807b8caa0014018801e80b707d46d34009800a002c0078ac919a2016c65c80091956013c18480b516fd00260058655292e0874107821705a20bc4003827b0e2609ec20683530011016e66f8cd1279e331402d8ce500f633ac1d580870c56001456493cf198a08dc3ad800f19d60274c2b87ff113e0a3c670805313ae338a04ec6c11635021e002800b0eb619540038967133a201c121827b043a007c1ad407b800a2b2425b80e7279e331411b897f0eb6003c3608b9b195633ac37883ab0f26028c670805319c5016e0028ac919be039c2e293cf198a0ee4668800f0356016c655806916fd016e0d586f50aae0e1c0028ac919be039c2e2800b279e331411b8cd10eb6195400786c1000e016c6758967133a0eac37e801f1f1254dc0ba8b7f16361e3c966405b8016337c00786c1294633440028ac9096e039c9e78cc5046e2dfc58d807f0e465564671400f8016001c007862b00f6001404386550eaa18ec04e8ac9198a33441dc823701821acc2be957500b610e44038f6519be32e467285c501ce12dc0d58b7f00fe5564671817d0c9a516a04ec09d001e01ec00280870c76002c32a800701962c343a680d9050a2bbc16382d106c22644580880707562ccca4887e90ff60f5c1198a9881b30014007807b01962c7400586552aea016c5968f6501b2045caac80811662104485840d98016001404386552aea003c03d805b1eca032c5968b0d163a5564598841109ae020454c836d211d032e007807b010e0bfc6e680c10016001c32a86b30872369c1dd863b0eaa15f44038de30b8206acaba805b1eca377407380cb09ae0462065c35f2ab22eec6f082310195016e003863b0eaa19542be880728aa55344c7805b00f103060058655001e01ec31d82851192084a04ec087000a37a459c82ff19d5021e57a807a8107048c6f2407b99d20014731800b166e0bfc6f393cf29ae53cc72f8a551b7a31e4117874b00be042ca9f405f98f236f4a708e62801f002c0078ce91cc6001459b82ff1bce1954a6893cf29ae53cc2568e5f1b7a058c63c402789ae04b2007c0050016001c3e687550caa007c373400b801e002c0028b391ab20bec675400b8016009c53c800500164f3c59a8ce705f63552013c00b000a173c3a5800f29e63d4c1178af5004e017c03d8083067621dc0ec8ab305f63092041c00515de0bec68a407b800a2e3c17d8a9880bf) (q (ReplayFast.packedGroup 6 0x5c2bd95fd000617042e18703019e09040f681b31c5a157c2a740cf8e06005c2bd95fd0b82170c2df84071c6622c471740bf8006056c81640179dfa000c0ad8407268e157c00b80bf1e3a072c81640bf8006056c2e285c10b8616fc6308c6918ca319c05f84290e0615c2062c0030f863f9a055c677027a033a007c43b001e3b62030c06300c202aa05fd5970e56014a043c5c50b865c3a021c0a10b8a170423b886b008501ce0048f98808717042df84770b49000e81c80031f32010c1a080730e064d1c009846908d6005c20380872c16001408084c90b8616fc5a881071d9d021e1a0960b1d521c0c77985c308123b747708f310f5e1d8c21286631e0501ce0018efd2012010c81c8f99080e4d1c004960b08ee01cc0e38ec70a423b4a039c00908ee1024203850900e6407c290902c80e702842e285c109c62144425878d0f7220a423085eb00e63c24150968a80e73d2c7988f2e80870d047cc80c500e6002423a9009013e3efc7e786631f320f2c8199039008601cc331809f1f320ab436280bf1ff6125423286e50b8a16fc7348e772db637c2039d0391f32031404f8fb70cc63fbc02180030b8a17047e580871fd63ccc16d8073049a1ebc2f8866f102a3f840b98fd701421182043c5c10b7e1c1c0e7808710de169a085c4752011040630c9596818b000c77e40bf887615ac20f40ad88fe40b204fc341000a00ea047c08f018a159c40385650c4e02fa021c00320723e640218fe6810f1ee479980738c120a7cb454043ac423bf428883410a12002423a9009013e407a007d38f083d000e16c90390006198c0078f631f4201347928f850086226c3d78763102a59fc7c680af1f16007621d841e801f0b64001800f11a6515402680090cca198c32f8005017a07ec38d85c30b7e00747bc807316a237147458d6306160bf464694f31bf101ce0028007011e186406288070c4e2014039800d010e037424e84fb0ada2542043d81122a901ce402800529e253cc106820f1d8a527c2aa80870955007600285c10b7e2d4c6b382fd05f637fcbcf8d02801f000c02686650cc6197c0028007207217142e085c309924f3c00e8b3f1cd637b4b33808f05fa0bfc1fe8d5b19de399c00780a303be02b200ec0030992002433282d9017a17140fd871b0b863de41e8801d18fa37041858e6e803b00147628a5d279e199433180532cce01cc76b97ab020200741624101960e0cda039c04d0cc600149bb801d0051000e001804d07e60b641ed800520720f54021889b0f5e2054b3f838f276a194ca2a803129a20f94006891908920e341f3806700e503f64618ccb05f634da07ac8d3112e176c04140578b8a170c02b843d084102fe77c80be81d700d4199409381260472074c2372491036603f823110ee21e43c887810332080c01040d397fa0642068c4c90ca61d6c0c840cb857e2424162409f813e063a062c09f02d1030604f816a80db027c0364019813e006200ec09f0039010604f804080b3027c02c40bf813e0d1a058c09f0661026604f80fc8127027c487405d813e0172047c09f12f5021e04f853c8107027c219407d813e1b4a02fc09f0d0100e604f85ca806b027c26f4025aae613b468c4023813e077452f81e30da5008611894c48017027c09f4009800e01f401280210c5637a40028009001608740478de700461d245dd8dcd119600e2011c07d004a00d40108de91bce1d24002862b1b9a00e45dd400b80160264004c02100120ad415b805e8043009403e80090042021c6f34021804a01f4004800b00422eec0028b0d2e8237340f080b11ae90086011800500fa009401080090016020c6ba803b00fa009400580c31bca05c45dd4023804a008403e800b095a523c58680c31bca13046e6400f8026008c007408384da4e8420e820f042e1954aba800505b2024c4a9402580160024012841d043a001c3d0402580160084041872911fe4cdc32a802500be24d4002800714be0cdc197867f12aa0c92041c09f00161954012805f126a00140048007032200c4ab081e104e217fc3408336804b009400580210132001c3e38655146d0096005800904c609bc15982b5004a0d7c0058655000a023c010807d000e007c4ba87470eb64cdc11b83d714be1ffc3f18083046e0f5c401887b0caa00142ec96ab032a15ec52040839cbe2f7cad48d92804b0f341e78009056a002c1378655000a023c010807d000e007c3ad933729b6048452f80bf099a00946de83ab1cc500960128082817f365c1d58d70810750a42bd81f3126654b2034c37130ad008600280208073379c5868e9d1ae900d61bb80088043002400580070caa030401080390af600d4136841d2742272410b821d2e52027c31e86670ed2259c1988972806b002401a875b001600e42bd865500d2027c0048021001603040038031057a0b14137827112aa17fcab08a4d0d020cca034c01f056a27b404c403580fa023c01c80c1006a020a01cc07d018200d407a808f0012002c01c80d300d209b49d082c7017e032c0628c511b4e37a43a48ea2818b002c004826d27420b1cc2b87fb0fd203145598c4318f6317c03f86f12ad609aa062d8570ff61fa4005800904da4e84163841d042e27240ea80c51b7e36c4bfa80d11b7103160d194910726534c72e86eb040e394205fc00b001209b49d082c716d6) (ReplayFast.packedGroup 6 0x1c33288d3010a0034036899d12ce078413a8257100e0d6410e80ab058901b603d866506be010c00280313012001c06282c500da4de40328a5f0535021603d866506be010c00280313012005cabc954d14a209bc1628871012101ee00b804306be4fc4018807b010a495c05380b906ca5d0400640b985d6582cc1e40a79d96027a042c08500f60d7c0218005006260242d5801727e2029426797412e4e5f0c16d8ecb0e2d02161af8043000a00c4c04801727e21d6c9ac958f0bca034c2038465028627c4b72407b86be010c00280310b56001c03d81b111fe0e8c15e82c500ca0c7cab085ff029e09d4076407b800a0d7c021803130120b6c021835f000a00c4c048017057a0b14032956126f215e416b807b0689010e021801786be005a021c4d706be029c0218029000e013420484591195010e1af93f1014e02e4042869909ae00c400385ff0c421aec24580430cca274c8aa804d268e1024009829a808700140c3848b163612f41af813709ae010c85188e9081238ea05cc35f014e09e413d800701720b4c52f81b6817319540039353043a3e242ff40a786be4fc445d40498012489a023c0d1017231440238c5f014e31dc05c8c51001204ec02440a78eb600145598c5f01a202e46288b6b0012029c25b8c6f0ca612b40c840b9809202e41af80d927a231da06cc0d101720d7c06f8c3918be00243a78239098257541ee8b6b10f2083c03f83730f02045460680e5083a309205ccc5f01a2002405c8c770e9e1304aea80d916d502e607f8c5f16d601fc06f8c3900124e8c05c40df96d6317c068836b02f6037c63b80fd0ea203d207ec0d1000a2acc1b5817b01be31dc004939f01e9037e068874f297e0122068c0d1154603441c08c7881a303440028ab30012314406f835f0276317a06fcc7912b2055a068cc7918ee00c40028ab318be034463784b716d601fc0738c7b01be03d69e78c5081bf2dac004874d03420d7c1b186f31871033e07e884315a102fe05f875b000a001c0188a57003d02fe01888ee816f00c415f40af846e3aca056c5971a0502ae9bc960b08d6037c175409f806200140f0408f8312154410e9630801f003c76b408b900e15d427c85fe810f235417f8a7e80e7001c387406d857a0b140328a748007000c0f3406380061e8a030c00304110166001876c80af018cab040458116051c25d84bd1695010e8ba925b249606348404037a9de04ba00ec1b311e5002e01886b90016084c3aa80070db61a742154017800e055a005c005000e00ec0ab40038062002c7fd8341013e010c03a8003003a005c7df8f47052e407c0b28f1d06563ebc015884f0155005e7a380030cfa010c00e8037013e01d414b8017206640b4224852300ae1a8c360802b0c6e1ebc3068815149259fc7b94017803a010c819844902ba005c23980af2011010e00e80591d9e01841a08017008a047c8c582b31eba3e647a38043104a1362030c00b1ff501667df801d20663d1c1538043121a20b2021c0170682002c7fd80af00b2402200ec017009a3f9a007c0612ac1002e00580430062000c8198f1d003a20747a387b9065a3ecc7df400b808600c40058017203e40cc00e800f10321464414805700b359fc16c8f7280af005c81696272011010e7f380030016005c8288527203d002e00b804d1fce005c02185090a26142c1a08f1d205a07a400540438086139405580031e3a0cac7d740439092205c02b8087003a3b3c7ae819b2065005e00b8341017e023c7fd80431e3a144c00786632065010e001834100e601b402185dd00b2407a047c341008601cc24a80b700d901662b1889900b101b605f8f1d205a010c1a0866528ba01b400b8efd0b82170c23f81cb18e231d40298c7280db005c0368519205901b605f8f1c808701b402180f51df901b603680bf1dfa3c740e48fce80db010c2df89630b8a32042e18c8d00da0d0432986650cc6023a036c043002e3bf42df80cf00da02b463b40cf9dfa001400b85bf015a2cd2036cefd019200240678efd019201b2067c1cb1f3901b600480bf1e1d010e05f81f30006043402185b10a4616fc2e085c31d0e29dc001834100be17fc214806c8087000c0868341002e16b402180050cca194c01888710076177a05fc0bf00e7005c77e810b00e5014e029872b019d02fe080834100061994083852b000e02fc431806d041a12542f188d2817f005c77e85c30b7e02fc0568e54817f00141a08efd0b8a170c264945d017d010e2e185bf0085041e1a080031372125c3318665000e21c419688b482030d0408084c9000614c400b85c30b7e041c021c0431c5d041e1a08101092a125c0018b990a62061424f872b10e1040600185311732041c0808185093e19e43514107820e04364698340820f0d0405bc0b7112e17742ed807d0105040600b85c50b86399471f83f91c31010e2e185bf1caa0fe473e401780623f9c00b8efd0682000c203852d0a12582c3e18f1d1d9e40b48198043088640243818ffa81eb17042df8e59191e03240028b52819f1ca401240c58cc6001401d82bc80cf125403380f4817f31f471f80c91679005e7f38341018a000c2e285c10b8616fc00b80bf0af6033c0808e331c3a38bc5198c85036617fc39081ed08521c2a080c0172bfa09040f681b3000617042e18e2d080e157c71193a6819f)))) (q (q (ReplayFast.packedGroup 6 0x87403784a480871a6499e89bf1d9622141698079114213e431240338eb600ca020d2570372079402180450f5a0102025c21729d900ce0dc925680471a6499e8ecb02b24da200ec0230af600745758032803b15ec02582470046012c2bd801d00ed012e00580530096165c077804b0b2e014c66c8059004601dc0028ad10af601740728ca10406038466c802119962e0c03f826b29b219ea02ecccb0e9a2b44bdd80bd01d22e0c067807f2cb219ec8e24059800a01b4029c80d0045012e01181a7000a008c2bd8077036623cc56a8d0b097e333c68597bb15aa08e43a985d910f21e045c380bd19ba1d4c11c807f0222080c00b94be80470014029843f0af6008c60d858b00963052011c0530b4616340118d0680a7168460885a319f9008e21f857b0046012e1238c0916be012c422805306c601746024053955208dc256855701362aa42648c0b13b202ec607404b8aae026c554805300420dc460589d917225d7c04e809703fd008e21f93cf0b462b54064843f199e2b54115855700fa16842bd8b870146012c02c81a3198251ec7bc83b700464d52025cb87199e2b540738cf50046012c02e80208097038c073837100d21a9c51587ff100602bc80d807f0206041442b804b082657aa011c36700461324422405982fa0ee4115806100b2018c401879710ae01a40e8802102a61a8402e85391966134c35540a3845611b40e2965911560edc652830919660d9c12240a186e2000204ec23100425ccc2648c0e812f025c607409b9826014c60a407d9a0e014c680405d8d661a841bc95e28097216c3c18543040607e40894023870a0002007c0db007605bc0f194f10096078c0ee8007064e008c0b3805d0016003c1c2405daab2062c505894f00b9003e002800f11b202da011c1dd03c6001c0b3809b004601f45108430813738f48288005000e07a4025809b276a02cc9e5409b92ca026c0218f2c8137259434d4069846601a204cc7f50131025617f8094812715a44454047839a024c023408f918201b4149406b8c4e0c3433284a880cf2a04a06404f951a03245af4021810234249e7800515a633a4047804f000a2b4c0439257199a02046848067183234340278ca3000a2b4c04380211ca603945c284c913aa33cc1f0864f06be22ec241829c8043001456980e51a1a1d345c2823707b2200c3c1806b095a008466d406b81022f9c684404f810234240338c19170a33a4002804f09ae336c4ea81a719f6101c1fc909880cf33340df8d0d19d2026c03585a3000a06fc4d8874d0a96288c033409b9a1a33a400281bf136233341d7874d15a6328ca50808f897a336a040c0811832026c65f81a31a1a0eb43a58005011e2b4a04dc00519d2026c5c28ca31a1a1d2c04085cf0b362b4c4d880e5097e2754173409b9a1a02042e7859b1832535c1688ccd075e0014569945519e612e4a35806b80d62e12047c4b519d102060408d0d000a53cc5698ccd19d2023c043804f002e2332027c98b1ca6013ca6c831901ee261449b408f8102343467494f3199a005c4734081800a2b4c25f8ce880d7001456980870caa34346668c19075e08b43a68cdb13aa002425e80c900d632fcb2c81db1a0901ae06483fb0de21e5c3ce87e90f02530c5304067997e5964682405580122772024c0090eba0c3a012d60b004a002402487c3135a0b1414b8ce8809300241628048804b28344764019804a198cb058055000a006402d4055804a1024331960b0012001401d8049852e13a45bf4025804a582c02690b2804b0024003804900622fdc2d5960b0282101c9a380b700b60044009802f15e6189c21a85ff09de0094235808e80930014564960b0169010e25689a7099d000691380090002424cb059227230a0004849928b008643dc2c8847508f64a5c94c8067252200c448c92a08087001402180011dae424a021c0012126036c01880d6800302740219299000247543158075009243dc16c9185058a489c21189bf252101260219299017a18ac03a922702520abc162806a808718ac03a8049009a43dc162804280934a2c224862b00ea0a5c8c2800123aa0cf402a92972ada012202ad1850c5601d400091d508ea43dc162819d00930634948400184c618ac03a82c30002461403a922700aa18140e981ad029601349454043a542000484993470086004c8c292971cf611a47869291091225c2021c04908ee4a7c0ad88ec800300c40218005013643dc84992a1172a110c9488703252e0fac0508081254618042048407025a052c8c291370a122a3400081550ef102060218005013643dc5ca90932542110c9488703252e056c94f84770101010e02190928137424c0268043a516112402192a080a716a40294081a8a602040a28b7e80f700241874077813633940568d06806739fc685859d19f10006125803304c21ebc3db87610f1601dc000406d835e22e200fc0310caa00140038755003e055a021c00b0385005e03d804306be00c40028007002e6024332865f0c32274c042806d014624dc1a28a81011902166d6827501f1005e018804306be0b14042835f00860014018980900f6005c062877100ca5584475408586be010c053807b002e4fc40188005000e02acba886650cbe582c46989dd010a0d944b38273133a55840fb40ab8086005c5fe835f014e01ec9f88031000a) (q (ReplayFast.packedGroup 5 0x199432f800f0046001c014804d268e1024203801f05b600440098015006a29240608623073202c47fa80392a6627ba00fc00f065d00360028041001e003400f803b001e011a024d56104e20112023c041001a00c400382c5057a0194ab082710122031c19740458cca17fc02f80ea8087003c08d894d119501060078aa2807f0aacb36403b89160002019cac501e2330a017c001001f0104007803f008600c40028383007600bc02680450eb600cc0dc92f1234a4b6c48c9310808b521c0224041801e010c01880051a3a00bc4fd82be801f00fc020800f005d0106002803b00624d64329803f29e6001400381eb005e013416c80dd28aa011c17584a30952012c517800d275e0524107821d0b5a589c0208e9902a1011e017800513f600bc021803105b25154065402f8086033401f804702da07cc0178406808f011c021403f808600fcb0580cc807f01240218031000a00ec2d58377057e00fc3ad80c314e901260218011008f4d1c066403f808600c415f80050076001c0288047121234747658429007e4cdc07d84a7068a11ac066808b13ce101a023c051008600c4002803b06fe0a24023804d1d8a222c0244051808600bc2dd404980a2012428497ab229a4c7497b8183235501462ca8181001229a2024c08912d606e4ac1800c808f010c0668407005e0064002803b006202e40c08912808b234c0dc80d324ad010e002803b004f00c400dcbf700361fe4013801b017200b64468000804f006c26b800500862a8c47786d1005201342048019003a0cdc0ad81f3021256bc0c38928803716ac003802d008a1cb43298651004e020c00d8047132a0e12023c00529e6297416d4027805a011432a802709ae011c0f29257307a2df40068ca919b22bd40b88080808f00b49e780bf070900b60138379005a011c334875b1ea60d7c26b85ab000a023c92b807b003a60f466e800d1986336415d856111fe32da023cf53005a135c00286530caa009cc1e8cd10352003492b402d800e010c01685ff062e2c545379292805b010c368801b06463d4c2d5800514221d6c0479257001a17ec049401b80861b442d5800505b2006c0168409080e4d1c00c8509002200740238a110eb6023c1fa8521261d011e736843480370b642d58005008a194c32a865100e64ca4c1881310022006c037934705ae37ec0de8a7d0636082cbd694f10132136c2dc83851c82133c023404596ba1b7a016c2d909ae010c014835f0da22fdc00280071ea60de402285ff00e610ac3ad808f0092495c00e802d064e0c54189805113921bfc1c8812711c201fc006402d943a26340168616808b0c5c58a8a1d14de) (ReplayFast.packedGroup 4 0x4405c4019801a495a001c0030032003c02d800d000e055c4469226803f003400784090062016c274829716f900660018011000a001c007805b003e013420380190062055c4bb801b052e008446980d527a20d5c050804e803f000c00887ec8007007c331960b0022003c26b8289004e00340058003243e48ac8b69221006e00aa001c01f001e234c9e884d7004e008c33182bd0cca197c03a800500060d9400280070086015c087400384c6001c0018035112202a44ce8275100d00d601a80e501ce34fa001c00d1b9e37646ed8d2f1b4a1d243788fc10c9e0ba43e580030d4e35cc1a58dd2806b003411b81150efe1e043e48801006a15646a58fc11c4100d66d9848d1a45009e00f86632c16004402a801f0cc6582c008800f2d8a007c26b800f000a001c0ab865f0cc60af4008960b004e548403288d327a255840228275002e2912013c01f0cc6003c00280d68047198c00782bd00ca197c00280070091007eb05801124ae003401882ea802b0d9409c84b715210046018800f00220af4008800f000a00c468e9359000e189c2ff8ecb00e200545fb85ab058a558400f963501f604cc27c855102be08542ba891d0b75007ea64818b007a4da200ac011001e001c32f8665013e189c0388ecb0bfe03040428a810df20232008c4d7004e))) (q (ReplayFast.packedGroup 3 0x4b05801706ca2a444da80f305c5002600180190026582c0088663003a2774004800f000a001c0ab802f001a1994329979f018a0194ab0804504ea602400b8a452a41007600180190026003c002800702ae00bc00686650ca65e7c06280652ac2011413a83648027003c02d800d89ae003c00980290032198c0089155052e000c00c800d001e001400381570932132433286630ca62b1c66e8cd119b2008411c8597135a1a3403383e90dd601aa009c00300321994331865300220014003800f009a4d1c01282970026007400f815712ee11ac01080011226005c0ad85631276013c4fe899d00fe279200cc0310032) (q (ReplayFast.packedGroup 2 0x3c002800702ae1d6c9e8935926ae000410680070f420052001c0190cca003c001865300220024255820f07c6038453184c90cc60014005800d09ae00040168017163603bc0c38af3012a021c01f803306ae5be2006c00900160064332800f0006194c00884ab041e0f8c10e8663000a001c0219809058a) (ReplayFast.packedGroup 1 0x3c002800702ae00c400184ad0022006c00481b90ca612a4a68821d000e00043d080a4801300c400184ad0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37173 : (runProg 6 (evenMask 217) (s37173,get4 s37173 0) p37173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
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
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h44 h76 h82 h86 h88 h90 h94 h100 h102 h108 h118 h120
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u120 (R u118 (R u86 Z2783 86) 118) 120)
  have u114 := (R u120 (R u118 (R u86 Z2792 86) 118) 120)
  have u126 := (R u120 (R u118 (R u86 Z2794 86) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37173 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,Z6598,(R u1 Z3 1)⟩,⟨(R u15 Z734 15),(R Z4517 u102 102),(R Z7423 u94 94),(R u15 Z734 15)⟩,⟨Z1735,(R (R Z5056 u76 76) u126 126),Z1735,Z1735⟩,⟨(R u49 Z2543 49),Z5745,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z160,Z3765,(R Z6799 u88 88),Z160⟩,⟨Z965,(R Z4718 u126 126),(R Z7639 u94 94),Z965⟩,⟨(R Z1945 u54 54),Z5168,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u113 Z2952 113),Z5845,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z356,Z4044,(R Z6988 u94 94),Z356⟩,⟨(R Z1203 u22 22),(R Z4840 u102 102),(R (R Z7803 u44 44) u108 108),(R Z1203 u22 22)⟩,⟨Z2131,(R Z5302 u126 126),Z2131,Z2131⟩,⟨Z3184,Z6090,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z531 15),Z4222,(R Z7229 u82 82),(R u15 Z531 15)⟩,⟨(R u90 Z1433 90),(R Z4930 u76 76),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2351,Z5606,Z2351,Z2351⟩,⟨Z3395,(R (R Z6359 u88 88) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3654,(R (R Z6656 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u79 Z754 79),(R Z4550 u126 126),(R Z7503 u88 88),(R u79 Z754 79)⟩,⟨Z1787,Z5091,Z1787,Z1787⟩,⟨(R u113 Z2633 113),(R (R Z5767 u100 100) u126 126),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3861,(R Z6836 u94 94),(R u1 Z201 1)⟩,⟨Z982,(R Z4746 u76 76),(R (R Z7679 u44 44) u108 108),Z982⟩,⟨Z2022,Z5218,Z2022,Z2022⟩,⟨(R u90 Z3007 90),(R (R Z5935 u44 44) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z394,(R (R Z4084 u76 76) u100 100),(R (R Z7028 u44 44) u108 108),Z394⟩,⟨Z1277,(R Z4861 u100 100),(R (R Z7847 u44 44) u108 108),Z1277⟩,⟨Z2167,Z5443,Z2167,Z2167⟩,⟨(R u63 Z3239 63),(R Z6174 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4338,(R (R (R Z7267 u44 44) u82 82) u108 108),(R u15 Z620 15)⟩,⟨(R Z1495 u94 94),(R (R Z4982 u76 76) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2367,Z5648,Z2367,Z2367⟩,⟨Z3458,(R Z6391 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,Z6713,(R u1 Z44 1)⟩,⟨(R u79 Z788 79),(R Z4594 u102 102),(R Z7524 u88 88),(R u79 Z788 79)⟩,⟨Z1825,(R Z5128 u100 100),Z1825,Z1825⟩,⟨(R (R Z2697 u100 100) u114 114),(R Z5791 u102 102),(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩⟩,⟨⟨Z251,Z3886,Z6870,Z251⟩,⟨(R Z1020 u82 82),Z4771,(R Z7715 u94 94),(R Z1020 u82 82)⟩,⟨Z2048,(R Z5257 u126 126),Z2048,Z2048⟩,⟨Z3071,Z6002,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),Z4122,Z7134,(R u65 Z437 65)⟩,⟨Z1357,Z4879,Z1357,Z1357⟩,⟨Z2189,(R Z5466 u100 100),Z2189,Z2189⟩,⟨(R u127 Z3260 127),(R Z6211 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z676,Z4428,(R (R (R Z7315 u44 44) u88 88) u108 108),Z676⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5006 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5681,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3517,(R (R Z6476 u44 44) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R Z6752 u82 82),(R u65 Z115 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4648 u126 126),(R (R (R Z7557 u44 44) u88 88) u108 108),(R (R Z889 u22 22) u26 26)⟩,⟨Z1897,(R Z5149 u100 100),Z1897,Z1897⟩,⟨(R u120 (R u118 Z2896 118) 120),(R (R Z5813 u102 102) u126 126),(R u120 (R u118 Z2896 118) 120),(R u120 (R u118 Z2896 118) 120)⟩⟩,⟨⟨Z300,Z4004,(R Z6947 u88 88),Z300⟩,⟨Z1135,Z4807,Z7753,Z1135⟩,⟨Z2096,(R Z5278 u102 102),Z2096,Z2096⟩,⟨Z3119,(R Z6035 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R Z483 u26 26),Z4170,(R Z7184 u82 82),(R Z483 u26 26)⟩,⟨Z1399,(R Z4906 u76 76),Z1399,Z1399⟩,⟨Z2319,(R Z5487 u126 126),Z2319,Z2319⟩,⟨Z3317,Z6279,Z3317,Z3317⟩⟩,⟨⟨Z706,Z4471,(R Z7347 u94 94),Z706⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5027 u76 76) u102 102),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R Z2502 u108 108),(R Z5719 u102 102),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3572,Z6547,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R (R Z6611 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u15 Z741 15),Z4522,(R Z7435 u94 94),(R u15 Z741 15)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5062,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u49 Z2550 49),(R (R Z5753 u100 100) u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z165,Z3794,(R (R Z6813 u44 44) u108 108),Z165⟩,⟨Z970,(R Z4732 u126 126),Z7645,Z970⟩,⟨Z1977,Z5174,Z1977,Z1977⟩,⟨(R u113 Z2958 113),Z5858,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z366,(R Z4048 u126 126),Z6997,Z366⟩,⟨Z1235,(R Z4848 u126 126),(R (R Z7811 u44 44) u108 108),Z1235⟩,⟨Z2136,Z5308,Z2136,Z2136⟩,⟨(R Z3198 u54 54),(R Z6103 u82 82),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z556 79),Z4238,(R (R Z7238 u82 82) u94 94),(R u79 Z556 79)⟩,⟨Z1452,(R Z4954 u76 76),Z1452,Z1452⟩,⟨Z2355,(R Z5611 u100 100),Z2355,Z2355⟩,⟨Z3417,(R Z6366 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,Z6670,(R u65 Z31 65)⟩,⟨(R u15 Z759 15),(R (R Z4556 u100 100) u102 102),(R Z7508 u88 88),(R u15 Z759 15)⟩,⟨Z1808,Z5096,Z1808,Z1808⟩,⟨Z2645,(R Z5772 u100 100),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R (R Z6843 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z986,Z4751,(R Z7690 u94 94),Z986⟩,⟨Z2028,(R Z5237 u100 100),Z2028,Z2028⟩,⟨(R u63 Z3025 63),Z5955,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4088 u76 76) u102 102),(R Z7054 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1318 90),(R Z4866 u100 100),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2171,Z5450,Z2171,Z2171⟩,⟨(R u127 Z3248 127),(R Z6182 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4350,(R (R (R Z7278 u44 44) u82 82) u108 108),(R u15 Z633 15)⟩,⟨Z1503,(R (R Z4990 u76 76) u126 126),Z1503,Z1503⟩,⟨Z2375,Z5655,Z2375,Z2375⟩,⟨Z3464,Z6410,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3699,Z6721,(R u65 Z65 65)⟩,⟨(R Z810 u76 76),(R Z4606 u102 102),(R Z7530 u88 88),(R Z810 u76 76)⟩,⟨Z1834,Z5133,Z1834,Z1834⟩,⟨Z2806,(R Z5796 u102 102),Z2806,Z2806⟩⟩,⟨⟨Z262,(R Z3976 u76 76),(R Z6884 u82 82),Z262⟩,⟨(R Z1044 u22 22),(R Z4775 u102 102),(R (R (R Z7726 u44 44) u94 94) u108 108),(R Z1044 u22 22)⟩,⟨(R u120 Z2064 120),Z5261,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3093,Z6008,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z447 65),Z4132,Z7154,(R u65 Z447 65)⟩,⟨Z1369,Z4884,Z1369,Z1369⟩,⟨Z2230,(R Z5471 u100 100),Z2230,Z2230⟩,⟨(R u63 Z3265 63),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z688,Z4440,(R Z7321 u94 94),Z688⟩,⟨Z1606,(R (R Z5011 u76 76) u126 126),Z1606,Z1606⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5703,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3536,(R Z6494 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R Z6761 u82 82),(R u65 Z126 65)⟩,⟨Z940,Z4660,Z7590,Z940⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5153 u100 100),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u120 (R Z2910 u88 88) 120),Z5821,(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4012 u100 100),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u15 Z320 15)⟩,⟨Z1154,Z4826,(R (R Z7762 u44 44) u108 108),Z1154⟩,⟨Z2108,(R Z5283 u102 102),Z2108,Z2108⟩,⟨(R Z3123 u108 108),Z6050,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z492,Z4182,(R (R (R Z7197 u44 44) u82 82) u108 108),Z492⟩,⟨Z1403,(R (R Z4911 u76 76) u100 100),Z1403,Z1403⟩,⟨Z2330,Z5504,Z2330,Z2330⟩,⟨Z3324,Z6312,Z3324,Z3324⟩⟩,⟨⟨Z715,(R Z4478 u102 102),(R (R Z7365 u44 44) u108 108),Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5032 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2509 49),(R (R Z5724 u102 102) u126 126),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3589,(R (R Z6552 u44 44) u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,Z6630,(R u65 Z19 65)⟩,⟨(R u79 Z745 79),Z4532,(R (R Z7479 u44 44) u108 108),(R u79 Z745 79)⟩,⟨Z1770,Z5066,Z1770,Z1770⟩,⟨(R u49 Z2598 49),(R (R Z5757 u100 100) u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3830,Z6822,(R (R Z189 u76 76) u100 100)⟩,⟨Z974,(R Z4738 u76 76),(R (R Z7655 u44 44) u108 108),Z974⟩,⟨Z2001,(R Z5186 u126 126),Z2001,Z2001⟩,⟨Z2976,(R Z5871 u126 126),Z2976,Z2976⟩⟩,⟨⟨Z375,(R Z4064 u76 76),(R (R Z7011 u44 44) u108 108),Z375⟩,⟨(R Z1260 u26 26),Z4852,(R (R Z7824 u44 44) u108 108),(R Z1260 u26 26)⟩,⟨Z2144,Z5432,Z2144,Z2144⟩,⟨(R Z3202 u54 54),Z6130,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z586,Z4322,(R (R Z7244 u82 82) u94 94),Z586⟩,⟨Z1470,(R Z4958 u76 76),Z1470,Z1470⟩,⟨Z2359,(R Z5620 u102 102),Z2359,Z2359⟩,⟨Z3434,(R Z6375 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R (R Z6678 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),(R Z4572 u100 100),(R (R Z7513 u88 88) u94 94),(R u15 Z763 15)⟩,⟨(R Z1813 u100 100),(R Z5101 u126 126),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2668 u56 56),(R (R Z5778 u100 100) u126 126),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),Z3876,(R (R Z6851 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z990,(R Z4758 u100 100),(R Z7698 u94 94),Z990⟩,⟨Z2032,Z5245,Z2032,Z2032⟩,⟨(R u127 Z3050 127),(R Z5974 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z406,(R Z4098 u76 76),(R Z7091 u88 88),Z406⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z4870 u102 102),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2181,(R Z5455 u102 102),Z2181,Z2181⟩,⟨(R u127 Z3252 127),(R Z6194 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4364,(R Z7293 u88 88),(R u79 Z647 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z4995 u76 76),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R (R Z2395 u102 102) u126 126),(R (R Z5663 u100 100) u102 102),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3489,(R (R Z6432 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3706,(R Z6731 u82 82),(R Z87 u82 82)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4622,(R Z7539 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,(R Z5139 u102 102),Z1871,Z1871⟩,⟨(R u127 (R u120 Z2837 120) 127),(R (R Z5801 u102 102) u126 126),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R Z272 u22 22),Z3983,(R Z6905 u82 82),(R Z272 u22 22)⟩,⟨(R u86 Z1051 86),Z4780,Z7738,(R u86 Z1051 86)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5268 u100 100) u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z3097 u44 44),(R (R Z6012 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z455,Z4146,(R (R Z7166 u44 44) u108 108),Z455⟩,⟨Z1376,Z4890,Z1376,Z1376⟩,⟨(R Z2238 u108 108),(R Z5475 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3271 63),(R Z6222 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z692,Z4454,Z7334,Z692⟩,⟨Z1624,(R (R Z5015 u76 76) u100 100),Z1624,Z1624⟩,⟨(R Z2475 u44 44),(R Z5710 u100 100),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3546,(R Z6519 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,Z6776,(R u65 Z130 65)⟩,⟨Z950,Z4680,(R (R Z7618 u44 44) u108 108),Z950⟩,⟨Z1928,(R Z5158 u102 102),Z1928,Z1928⟩,⟨(R u49 Z2921 49),Z5828,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4020,Z6972,(R u79 Z335 79)⟩,⟨(R Z1177 u88 88),Z4831,(R (R Z7777 u44 44) u108 108),(R Z1177 u88 88)⟩,⟨Z2113,Z5288,Z2113,Z2113⟩,⟨(R u63 Z3128 63),Z6066,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4202,(R (R Z7205 u82 82) u88 88),(R u90 Z505 90)⟩,⟨Z1413,(R Z4919 u76 76),Z1413,Z1413⟩,⟨Z2342,(R Z5589 u102 102),Z2342,Z2342⟩,⟨Z3355,(R (R Z6330 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z721 u94 94),Z4496,(R (R Z7389 u44 44) u108 108),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5040 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2518 49),Z5730,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3601,Z6574,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,Z6643,(R u65 Z23 65)⟩,⟨(R u79 Z749 79),Z4540,(R Z7494 u88 88),(R u79 Z749 79)⟩,⟨Z1774,Z5071,Z1774,Z1774⟩,⟨(R u113 Z2622 113),(R Z5762 u100 100),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3849,(R Z6829 u94 94),(R (R Z193 u76 76) u100 100)⟩,⟨Z978,(R (R Z4742 u76 76) u102 102),(R (R Z7668 u44 44) u108 108),Z978⟩,⟨Z2007,Z5211,Z2007,Z2007⟩,⟨(R Z2991 u26 26),(R Z5899 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z383,(R Z4076 u76 76),Z7018,Z383⟩,⟨(R u90 Z1267 90),Z4857,(R (R Z7834 u44 44) u108 108),(R u90 Z1267 90)⟩,⟨Z2154,Z5438,Z2154,Z2154⟩,⟨(R u63 Z3234 63),Z6147,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4331 u100 100),(R Z7254 u82 82),(R Z590 u44 44)⟩,⟨Z1491,(R Z4964 u76 76),Z1491,Z1491⟩,⟨Z2363,Z5630,Z2363,Z2363⟩,⟨Z3452,(R (R (R Z6383 u44 44) u88 88) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3682,(R (R Z6687 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u15 Z767 15),(R (R Z4586 u100 100) u126 126),(R (R Z7518 u88 88) u94 94),(R u15 Z767 15)⟩,⟨Z1819,(R Z5118 u102 102),Z1819,Z1819⟩,⟨(R Z2673 u56 56),(R (R Z5785 u100 100) u126 126),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R (R Z6864 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z1016,Z4764,(R (R (R Z7707 u44 44) u94 94) u108 108),Z1016⟩,⟨Z2039,(R Z5249 u102 102),Z2039,Z2039⟩,⟨(R u127 Z3061 127),Z5990,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4114 u76 76),(R Z7121 u94 94),(R u1 Z415 1)⟩,⟨Z1341,(R (R Z4875 u102 102) u126 126),Z1341,Z1341⟩,⟨(R Z2185 u108 108),Z5462,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3256 127),(R Z6202 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4424,(R (R Z7309 u88 88) u94 94),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5002 u76 76) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2399 u102 102) u126 126),(R Z5674 u102 102),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3496,Z6462,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3721,(R (R Z6743 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4634,(R Z7548 u88 88),(R (R Z885 u22 22) u26 26)⟩,⟨Z1891,Z5144,Z1891,Z1891⟩,⟨(R u127 Z2850 127),(R Z5807 u102 102),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4000,(R Z6910 u82 82),(R u86 Z285 86)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z4802,Z7744,(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2087,(R Z5273 u100 100),Z2087,Z2087⟩,⟨Z3110,Z6028,Z3110,Z3110⟩⟩,⟨⟨Z470,(R Z4154 u102 102),(R Z7176 u82 82),Z470⟩,⟨Z1390,Z4899,Z1390,Z1390⟩,⟨Z2300,(R (R Z5480 u102 102) u126 126),Z2300,Z2300⟩,⟨(R u127 Z3297 127),Z6272,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z696,(R Z4466 u126 126),(R Z7343 u94 94),Z696⟩,⟨Z1630,(R (R Z5021 u76 76) u102 102),Z1630,Z1630⟩,⟨(R Z2479 u44 44),(R Z5715 u100 100),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3557,Z6540,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z152,Z3761,(R Z6794 u88 88),Z152⟩,⟨Z960,Z4696,(R Z7634 u94 94),Z960⟩,⟨Z1935,(R Z5163 u102 102),Z1935,Z1935⟩,⟨(R u113 Z2940 113),(R Z5834 u126 126),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4030,Z6979,(R u79 Z344 79)⟩,⟨Z1187,Z4836,(R (R Z7788 u44 44) u108 108),Z1187⟩,⟨Z2121,Z5294,Z2121,Z2121⟩,⟨(R u127 Z3163 127),Z6078,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4214 u100 100),(R (R Z7211 u82 82) u88 88),(R u15 Z517 15)⟩,⟨(R u90 Z1424 90),(R Z4925 u76 76),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2347,Z5601,Z2347,Z2347⟩,⟨Z3375,Z6346,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z727 15),(R Z4510 u126 126),(R Z7404 u88 88),(R u15 Z727 15)⟩,⟨Z1723,(R Z5047 u76 76),Z1723,Z1723⟩,⟨(R u113 Z2533 113),Z5739,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3613,(R (R Z6582 u44 44) u108 108),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,Z6603,(R u1 Z4 1)⟩,⟨(R u15 Z735 15),(R Z4518 u102 102),Z7424,(R u15 Z735 15)⟩,⟨Z1736,Z5058,Z1736,Z1736⟩,⟨(R u49 Z2544 49),Z5748,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z161,Z3773,(R (R (R Z6801 u44 44) u88 88) u108 108),Z161⟩,⟨Z966,(R Z4719 u126 126),(R Z7640 u94 94),Z966⟩,⟨Z1946,Z5170,Z1946,Z1946⟩,⟨(R u113 Z2953 113),Z5848,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z359,(R Z4045 u126 126),Z6993,Z359⟩,⟨(R (R Z1204 u22 22) u56 56),Z4841,Z7805,(R (R Z1204 u22 22) u56 56)⟩,⟨Z2133,Z5303,Z2133,Z2133⟩,⟨Z3190,Z6091,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z550 79),Z4228,(R Z7231 u82 82),(R u79 Z550 79)⟩,⟨(R u90 Z1435 90),(R Z4933 u76 76),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2352,(R Z5607 u126 126),Z2352,Z2352⟩,⟨Z3397,(R Z6362 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,Z6658,(R u65 Z28 65)⟩,⟨(R u79 Z755 79),(R Z4551 u126 126),(R Z7504 u88 88),(R u79 Z755 79)⟩,⟨Z1788,(R Z5092 u100 100),Z1788,Z1788⟩,⟨(R u113 Z2634 113),(R Z5768 u100 100),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3863,Z6839,(R u1 Z206 1)⟩,⟨Z983,(R Z4747 u76 76),(R (R Z7681 u44 44) u108 108),Z983⟩,⟨Z2024,Z5220,Z2024,Z2024⟩,⟨(R (R Z3012 u114 114) u126 126),Z5939,(R (R Z3012 u114 114) u126 126),(R (R Z3012 u114 114) u126 126)⟩⟩,⟨⟨Z397,(R (R Z4085 u76 76) u102 102),(R (R Z7030 u44 44) u108 108),Z397⟩,⟨Z1280,(R Z4862 u100 100),Z7850,Z1280⟩,⟨Z2168,(R Z5444 u100 100),Z2168,Z2168⟩,⟨(R u63 Z3241 63),(R (R Z6178 u82 82) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4340,(R Z7268 u82 82),(R u15 Z621 15)⟩,⟨(R Z1496 u94 94),(R Z4983 u76 76),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2368,(R Z5649 u126 126),Z2368,Z2368⟩,⟨Z3460,(R Z6398 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,(R Z6714 u82 82),(R u1 Z45 1)⟩,⟨(R u79 Z792 79),(R Z4596 u102 102),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u79 Z792 79)⟩,⟨Z1828,(R Z5129 u102 102),Z1828,Z1828⟩,⟨(R u49 Z2713 49),(R Z5792 u102 102),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z256,Z3930,(R (R Z6874 u44 44) u108 108),Z256⟩,⟨(R Z1021 u88 88),Z4772,(R (R (R Z7718 u44 44) u94 94) u108 108),(R Z1021 u88 88)⟩,⟨(R Z2051 u56 56),(R Z5258 u100 100),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z3082,Z6003,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z440 65),Z4124,(R (R Z7140 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1362,Z4881,Z1362,Z1362⟩,⟨(R Z2212 u44 44),(R Z5467 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3261 127),(R Z6212 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z677,(R Z4432 u100 100),(R Z7316 u88 88),Z677⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5007 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5689,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3519,Z6478,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,(R (R Z6753 u82 82) u94 94),(R u65 Z116 65)⟩,⟨Z917,Z4652,(R (R (R Z7558 u44 44) u88 88) u108 108),Z917⟩,⟨Z1912,(R Z5150 u100 100),Z1912,Z1912⟩,⟨(R u120 (R u118 Z2897 118) 120),(R (R Z5816 u102 102) u126 126),(R u120 (R u118 Z2897 118) 120),(R u120 (R u118 Z2897 118) 120)⟩⟩,⟨⟨(R u15 Z305 15),Z4006,(R (R Z6948 u88 88) u94 94),(R u15 Z305 15)⟩,⟨Z1136,Z4809,(R (R Z7754 u44 44) u108 108),Z1136⟩,⟨Z2104,(R Z5279 u102 102),Z2104,Z2104⟩,⟨(R Z3120 u108 108),(R Z6036 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z484 u26 26),Z4174,(R Z7185 u82 82),(R Z484 u26 26)⟩,⟨Z1400,(R Z4908 u76 76),Z1400,Z1400⟩,⟨Z2326,Z5495,Z2326,Z2326⟩,⟨Z3318,(R Z6295 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z708,Z4472,(R Z7349 u94 94),Z708⟩,⟨(R Z1657 u88 88),(R (R (R Z5028 u76 76) u102 102) u126 126),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2503 u108 108),(R Z5720 u102 102),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3575,Z6548,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R (R Z6612 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u79 Z742 79),Z4524,(R Z7438 u94 94),(R u79 Z742 79)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5063 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u49 Z2551 49),(R (R Z5754 u100 100) u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z173,Z3799,(R Z6818 u94 94),Z173⟩,⟨Z971,(R Z4733 u76 76),(R (R Z7647 u44 44) u108 108),Z971⟩,⟨Z1978,(R Z5177 u126 126),Z1978,Z1978⟩,⟨Z2961,(R Z5859 u126 126),Z2961,Z2961⟩⟩,⟨⟨Z369,(R Z4050 u76 76),Z7001,Z369⟩,⟨(R Z1256 u26 26),(R Z4849 u100 100),Z7812,(R Z1256 u26 26)⟩,⟨Z2141,(R Z5309 u126 126),Z2141,Z2141⟩,⟨(R Z3199 u54 54),Z6110,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z557 79),Z4246,(R (R Z7240 u82 82) u94 94),(R u79 Z557 79)⟩,⟨Z1453,(R Z4955 u76 76),Z1453,Z1453⟩,⟨Z2356,(R Z5613 u100 100),Z2356,Z2356⟩,⟨Z3418,(R Z6367 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R (R Z6674 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u15 Z760 15),(R Z4560 u100 100),(R Z7509 u88 88),(R u15 Z760 15)⟩,⟨Z1809,Z5097,Z1809,Z1809⟩,⟨Z2647,(R (R Z5773 u100 100) u126 126),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z225 65),Z3873,Z6844,(R u65 Z225 65)⟩,⟨Z987,Z4755,(R (R (R Z7692 u44 44) u94 94) u108 108),Z987⟩,⟨Z2029,(R Z5238 u102 102),Z2029,Z2029⟩,⟨(R u63 Z3037 63),Z5958,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4090 u76 76),(R Z7083 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1324 90),(R (R Z4867 u100 100) u126 126),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2172,Z5452,Z2172,Z2172⟩,⟨(R u127 Z3249 127),(R Z6184 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4354,(R (R (R Z7283 u44 44) u82 82) u108 108),(R u15 Z634 15)⟩,⟨Z1504,(R Z4991 u76 76),Z1504,Z1504⟩,⟨Z2378,Z5659,Z2378,Z2378⟩,⟨Z3465,Z6420,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3701,Z6724,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4608 u102 102),(R Z7532 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1837,Z5134,Z1837,Z1837⟩,⟨(R u63 Z2820 63),(R Z5797 u102 102),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3978,Z6891,(R Z268 u22 22)⟩,⟨(R Z1045 u22 22),Z4776,(R Z7727 u94 94),(R Z1045 u22 22)⟩,⟨Z2065,Z5264,Z2065,Z2065⟩,⟨(R Z3094 u44 44),(R (R Z6009 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),Z4138,(R (R Z7158 u44 44) u108 108),(R u65 Z449 65)⟩,⟨Z1370,Z4885,Z1370,Z1370⟩,⟨Z2235,(R (R Z5472 u100 100) u126 126),Z2235,Z2235⟩,⟨(R u63 Z3267 63),(R Z6218 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z689,Z4444,Z7328,Z689⟩,⟨Z1617,(R (R (R Z5012 u76 76) u100 100) u102 102),Z1617,Z1617⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5704 u126 126),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3540,(R Z6495 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,Z6767,(R u65 Z127 65)⟩,⟨Z941,Z4668,(R (R Z7592 u44 44) u108 108),Z941⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5155 u100 100),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2912,Z5823,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),(R Z4014 u102 102),(R Z6955 u88 88),(R u79 Z328 79)⟩,⟨Z1155,Z4827,Z7763,Z1155⟩,⟨Z2109,(R (R Z5284 u102 102) u126 126),Z2109,Z2109⟩,⟨Z3124,Z6054,Z3124,Z3124⟩⟩,⟨⟨(R u90 Z495 90),(R Z4186 u126 126),(R (R Z7202 u82 82) u88 88),(R u90 Z495 90)⟩,⟨Z1404,(R (R Z4912 u76 76) u102 102),Z1404,Z1404⟩,⟨Z2331,(R Z5505 u126 126),Z2331,Z2331⟩,⟨Z3325,Z6322,Z3325,Z3325⟩⟩,⟨⟨(R Z718 u94 94),Z4484,Z7373,(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5034 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2510 49),Z5726,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3591,Z6555,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R (R Z6634 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u79 Z746 79),Z4534,(R (R Z7480 u44 44) u108 108),(R u79 Z746 79)⟩,⟨Z1771,Z5067,Z1771,Z1771⟩,⟨(R u49 Z2606 49),(R (R Z5759 u100 100) u102 102),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3842,(R (R Z6824 u44 44) u108 108),(R Z190 u100 100)⟩,⟨Z975,(R Z4739 u76 76),Z7657,Z975⟩,⟨Z2002,Z5188,Z2002,Z2002⟩,⟨Z2977,Z5879,Z2977,Z2977⟩⟩,⟨⟨Z377,(R Z4070 u76 76),Z7012,Z377⟩,⟨(R u90 Z1262 90),Z4853,(R (R Z7826 u44 44) u108 108),(R u90 Z1262 90)⟩,⟨Z2145,(R Z5433 u100 100),Z2145,Z2145⟩,⟨(R Z3203 u54 54),Z6131,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R Z587 u44 44),Z4326,(R Z7249 u82 82),(R Z587 u44 44)⟩,⟨Z1471,(R Z4959 u76 76),Z1471,Z1471⟩,⟨Z2360,(R Z5621 u102 102),Z2360,Z2360⟩,⟨Z3437,(R Z6378 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3674,(R (R Z6679 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u15 Z764 15),(R Z4574 u100 100),(R (R Z7514 u88 88) u94 94),(R u15 Z764 15)⟩,⟨(R Z1814 u100 100),Z5115,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2669 u56 56),(R Z5779 u100 100),(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,Z6853,(R u65 Z233 65)⟩,⟨Z1004,(R Z4759 u102 102),(R (R (R Z7700 u44 44) u94 94) u108 108),Z1004⟩,⟨Z2034,(R Z5246 u126 126),Z2034,Z2034⟩,⟨(R u127 Z3051 127),Z5978,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4100 u76 76),(R Z7094 u88 88),(R u1 Z408 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z4871 u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2182,Z5456,Z2182,Z2182⟩,⟨(R u127 Z3253 127),(R Z6195 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4366 u126 126),Z7303,(R u79 Z648 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z4998 u76 76),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2396 u102 102),(R Z5664 u100 100),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3491,Z6434,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3710,(R Z6737 u94 94),Z88⟩,⟨(R u113 (R u65 Z853 65) 113),Z4624,(R (R (R Z7541 u44 44) u88 88) u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1873,Z5140,Z1873,Z1873⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z5802 u102 102),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R Z273 u22 22),Z3990,(R (R Z6906 u82 82) u94 94),(R Z273 u22 22)⟩,⟨(R u86 Z1052 86),Z4782,Z7741,(R u86 Z1052 86)⟩,⟨Z2083,(R Z5269 u100 100),Z2083,Z2083⟩,⟨Z3099,Z6015,Z3099,Z3099⟩⟩,⟨⟨Z459,Z4148,Z7167,Z459⟩,⟨Z1382,Z4894,Z1382,Z1382⟩,⟨(R Z2240 u108 108),(R Z5476 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3274 63),(R Z6230 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z693,Z4456,Z7336,Z693⟩,⟨Z1627,(R (R Z5017 u76 76) u100 100),Z1627,Z1627⟩,⟨(R Z2476 u44 44),(R Z5711 u100 100),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3547,(R Z6530 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z139,Z3758,(R Z6779 u88 88),Z139⟩,⟨Z951,Z4688,(R (R Z7623 u44 44) u108 108),Z951⟩,⟨Z1929,(R Z5159 u102 102),Z1929,Z1929⟩,⟨(R u49 Z2929 49),Z5830,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4022,Z6974,(R u79 Z340 79)⟩,⟨(R Z1179 u88 88),Z4832,Z7779,(R Z1179 u88 88)⟩,⟨Z2115,Z5290,Z2115,Z2115⟩,⟨(R u63 Z3138 63),Z6067,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4206,(R (R Z7207 u82 82) u88 88),(R Z507 u76 76)⟩,⟨Z1414,(R (R Z4920 u76 76) u126 126),Z1414,Z1414⟩,⟨Z2343,(R Z5598 u100 100),Z2343,Z2343⟩,⟨Z3357,(R (R Z6331 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z722 u94 94),Z4498,(R Z7398 u88 88),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5041 u76 76) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R Z5731 u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3602,Z6575,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,Z6650,(R u65 Z24 65)⟩,⟨(R u79 Z750 79),Z4546,(R (R (R Z7496 u44 44) u88 88) u108 108),(R u79 Z750 79)⟩,⟨Z1775,(R Z5072 u126 126),Z1775,Z1775⟩,⟨(R u113 Z2623 113),(R Z5763 u100 100),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z194,Z3854,(R Z6832 u94 94),Z194⟩,⟨Z979,(R Z4743 u76 76),Z7670,Z979⟩,⟨Z2015,(R Z5212 u100 100),Z2015,Z2015⟩,⟨Z2994,(R Z5911 u94 94),Z2994,Z2994⟩⟩,⟨⟨Z386,(R Z4078 u76 76),Z7019,Z386⟩,⟨(R u90 Z1268 90),(R Z4858 u126 126),(R (R Z7836 u44 44) u108 108),(R u90 Z1268 90)⟩,⟨Z2155,Z5439,Z2155,Z2155⟩,⟨(R u63 Z3235 63),(R (R Z6150 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4332 u100 100),(R Z7256 u82 82),(R Z591 u44 44)⟩,⟨Z1492,(R (R Z4965 u76 76) u126 126),Z1492,Z1492⟩,⟨Z2364,Z5639,Z2364,Z2364⟩,⟨Z3454,(R (R (R Z6384 u44 44) u88 88) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3683,(R (R Z6688 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u15 Z768 15),(R (R Z4588 u100 100) u126 126),(R (R Z7519 u88 88) u94 94),(R u15 Z768 15)⟩,⟨Z1821,Z5123,Z1821,Z1821⟩,⟨(R u120 Z2678 120),(R (R Z5788 u100 100) u126 126),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z244,Z3882,Z6865,Z244⟩,⟨(R (R Z1017 u82 82) u88 88),Z4766,(R Z7708 u94 94),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2041,Z5251,Z2041,Z2041⟩,⟨(R u127 Z3062 127),Z5992,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4116 u76 76),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u1 Z423 1)⟩,⟨Z1343,Z4876,Z1343,Z1343⟩,⟨(R Z2186 u108 108),(R Z5463 u126 126),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3257 127),(R Z6204 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4425,(R Z7310 u88 88),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5003 u76 76) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2400 u102 102) u126 126),(R Z5676 u102 102),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨Z3498,Z6466,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3722,Z6744,(R u1 Z101 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4636,(R Z7549 u88 88),(R (R Z886 u22 22) u26 26)⟩,⟨Z1893,Z5146,Z1893,Z1893⟩,⟨(R u127 Z2852 127),(R Z5809 u102 102),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4001,(R (R (R Z6912 u44 44) u82 82) u108 108),(R u86 Z287 86)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R Z4803 u100 100),(R (R Z7749 u44 44) u108 108),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2089,(R Z5275 u100 100),Z2089,Z2089⟩,⟨Z3112,Z6030,Z3112,Z3112⟩⟩,⟨⟨Z472,Z4158,(R (R Z7177 u82 82) u94 94),Z472⟩,⟨Z1392,(R Z4900 u126 126),Z1392,Z1392⟩,⟨Z2316,Z5483,Z2316,Z2316⟩,⟨(R u127 (R u120 Z3298 120) 127),(R (R Z6274 u44 44) u108 108),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨Z697,(R Z4468 u126 126),(R Z7344 u94 94),Z697⟩,⟨Z1631,(R (R Z5022 u76 76) u102 102),Z1631,Z1631⟩,⟨Z2494,(R (R Z5716 u100 100) u126 126),Z2494,Z2494⟩,⟨Z3559,Z6543,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z156,Z3762,(R (R Z6795 u88 88) u94 94),Z156⟩,⟨Z961,(R Z4706 u126 126),(R Z7635 u94 94),Z961⟩,⟨Z1937,(R (R Z5164 u102 102) u126 126),Z1937,Z1937⟩,⟨(R u113 Z2943 113),(R Z5837 u126 126),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4034,(R Z6982 u94 94),(R u79 Z346 79)⟩,⟨Z1188,(R Z4837 u126 126),Z7797,Z1188⟩,⟨Z2122,Z5296,Z2122,Z2122⟩,⟨(R u127 Z3166 127),(R (R Z6082 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4216 u100 100),(R (R Z7212 u82 82) u88 88),(R u15 Z518 15)⟩,⟨Z1425,(R Z4926 u76 76),Z1425,Z1425⟩,⟨Z2348,Z5602,Z2348,Z2348⟩,⟨Z3378,(R Z6351 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z730 15),(R Z4512 u126 126),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u15 Z730 15)⟩,⟨Z1729,(R Z5049 u76 76),Z1729,Z1729⟩,⟨(R u113 Z2537 113),Z5741,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3614,(R (R Z6583 u44 44) u108 108),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,Z6608,(R u1 Z5 1)⟩,⟨(R u15 Z737 15),(R Z4519 u102 102),Z7430,(R u15 Z737 15)⟩,⟨Z1737,Z5060,Z1737,Z1737⟩,⟨(R u49 Z2545 49),(R Z5749 u126 126),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z162,Z3774,(R Z6802 u88 88),Z162⟩,⟨Z967,(R Z4720 u126 126),Z7643,Z967⟩,⟨(R Z1948 u54 54),(R Z5171 u126 126),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2955 113),(R Z5849 u126 126),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z360,(R Z4046 u126 126),Z6994,Z360⟩,⟨(R (R Z1205 u22 22) u56 56),Z4845,(R (R Z7808 u44 44) u108 108),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2134,Z5305,Z2134,Z2134⟩,⟨Z3193,Z6098,Z3193,Z3193⟩⟩,⟨⟨(R u79 Z551 79),Z4230,(R (R (R Z7233 u44 44) u82 82) u108 108),(R u79 Z551 79)⟩,⟨(R Z1445 u76 76),(R Z4935 u76 76),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2353,(R (R Z5608 u100 100) u102 102),Z2353,Z2353⟩,⟨Z3412,(R Z6363 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,Z6660,(R u65 Z29 65)⟩,⟨(R u79 Z757 79),(R Z4552 u126 126),(R Z7505 u88 88),(R u79 Z757 79)⟩,⟨Z1789,(R Z5093 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2635 113),(R Z5769 u100 100),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3864,Z6841,(R u1 Z207 1)⟩,⟨Z984,(R Z4749 u76 76),(R Z7688 u94 94),Z984⟩,⟨Z2025,(R Z5221 u126 126),Z2025,Z2025⟩,⟨Z3018,Z5943,Z3018,Z3018⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4086 u76 76) u102 102),Z7031,(R Z400 u88 88)⟩,⟨Z1287,(R Z4863 u100 100),Z1287,Z1287⟩,⟨Z2169,(R Z5445 u102 102),Z2169,Z2169⟩,⟨(R u63 Z3242 63),(R (R Z6179 u82 82) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4342,(R (R (R Z7273 u44 44) u82 82) u108 108),(R u15 Z622 15)⟩,⟨(R Z1497 u94 94),(R Z4987 u76 76),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2370,(R Z5653 u100 100),Z2370,Z2370⟩,⟨Z3462,Z6402,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,Z6719,(R u65 Z62 65)⟩,⟨(R u79 Z793 79),(R Z4600 u102 102),(R Z7527 u88 88),(R u79 Z793 79)⟩,⟨Z1830,Z5130,Z1830,Z1830⟩,⟨(R u49 Z2718 49),(R Z5794 u102 102),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z258,(R Z3934 u100 100),(R (R Z6875 u44 44) u108 108),Z258⟩,⟨(R (R Z1022 u82 82) u88 88),Z4773,(R (R (R Z7723 u44 44) u94 94) u108 108),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2055 u56 56),(R Z5259 u102 102),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3086,Z6006,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z441 65),Z4130,(R (R Z7147 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1364,(R Z4882 u126 126),Z1364,Z1364⟩,⟨(R Z2214 u44 44),(R Z5468 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3263 127),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z681,(R Z4436 u102 102),(R Z7317 u88 88),Z681⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5008 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5694,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3521,Z6482,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3738,(R Z6757 u82 82),(R u65 Z117 65)⟩,⟨Z922,Z4656,(R (R (R Z7560 u44 44) u88 88) u108 108),Z922⟩,⟨(R (R Z1918 u102 102) u117 117),(R Z5151 u100 100),(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,⟨(R u120 (R u118 Z2899 118) 120),Z5817,(R u120 (R u118 Z2899 118) 120),(R u120 (R u118 Z2899 118) 120)⟩⟩,⟨⟨(R u15 Z308 15),Z4008,(R Z6949 u88 88),(R u15 Z308 15)⟩,⟨Z1141,Z4811,(R (R Z7759 u44 44) u108 108),Z1141⟩,⟨Z2105,(R Z5280 u102 102),Z2105,Z2105⟩,⟨(R Z3121 u108 108),Z6042,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z485 u26 26),Z4175,(R (R Z7188 u82 82) u88 88),(R Z485 u26 26)⟩,⟨Z1401,(R Z4909 u76 76),Z1401,Z1401⟩,⟨Z2327,Z5497,Z2327,Z2327⟩,⟨Z3320,Z6310,Z3320,Z3320⟩⟩,⟨⟨Z710,(R Z4474 u100 100),(R (R Z7357 u44 44) u108 108),Z710⟩,⟨Z1659,(R Z5030 u76 76),Z1659,Z1659⟩,⟨Z2504,(R Z5721 u102 102),Z2504,Z2504⟩,⟨Z3578,(R (R Z6550 u44 44) u108 108),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,Z6616,(R u1 Z12 1)⟩,⟨(R u79 Z743 79),Z4526,(R (R Z7448 u44 44) u108 108),(R u79 Z743 79)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5064 u102 102),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2594,(R (R Z5755 u100 100) u102 102),Z2594,Z2594⟩⟩,⟨⟨Z179,Z3800,Z6819,Z179⟩,⟨Z972,(R Z4734 u76 76),Z7649,Z972⟩,⟨Z1989,Z5179,Z1989,Z1989⟩,⟨Z2965,Z5864,Z2965,Z2965⟩⟩,⟨⟨Z372,(R Z4052 u76 76),(R (R Z7004 u44 44) u108 108),Z372⟩,⟨(R Z1257 u26 26),(R Z4850 u102 102),(R (R Z7818 u44 44) u108 108),(R Z1257 u26 26)⟩,⟨Z2142,(R Z5312 u126 126),Z2142,Z2142⟩,⟨Z3200,(R Z6114 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R Z562 u76 76),(R Z4250 u126 126),(R (R Z7241 u82 82) u94 94),(R Z562 u76 76)⟩,⟨Z1455,(R (R Z4956 u76 76) u100 100),Z1455,Z1455⟩,⟨Z2357,(R Z5615 u100 100),Z2357,Z2357⟩,⟨Z3420,(R Z6371 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R (R Z6675 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u15 Z761 15),(R Z4564 u100 100),(R Z7511 u88 88),(R u15 Z761 15)⟩,⟨Z1810,Z5098,Z1810,Z1810⟩,⟨Z2661,(R Z5774 u100 100),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z226 65),Z3874,Z6845,(R u65 Z226 65)⟩,⟨Z988,Z4756,(R Z7693 u94 94),Z988⟩,⟨Z2030,Z5241,Z2030,Z2030⟩,⟨(R u127 Z3045 127),(R Z5962 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4092 u76 76),(R Z7085 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1330 90),(R Z4868 u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2179,(R Z5453 u126 126),Z2179,Z2179⟩,⟨(R u127 Z3250 127),(R (R Z6190 u82 82) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4356,(R (R (R Z7284 u44 44) u82 82) u108 108),(R u79 Z645 79)⟩,⟨Z1510,(R (R Z4992 u76 76) u100 100),Z1510,Z1510⟩,⟨Z2381,Z5661,Z2381,Z2381⟩,⟨Z3467,(R (R Z6430 u44 44) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3703,(R (R Z6726 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4616 u102 102),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1840 u44 44),Z5136,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u63 Z2823 63),(R Z5798 u102 102),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z270 u22 22),Z3980,Z6894,(R Z270 u22 22)⟩,⟨(R Z1046 u22 22),Z4777,Z7734,(R Z1046 u22 22)⟩,⟨(R u120 Z2066 120),Z5266,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R Z3095 u44 44),(R (R Z6010 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),Z4140,(R (R Z7163 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1371,Z4887,Z1371,Z1371⟩,⟨(R Z2236 u108 108),(R Z5473 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3268 63),(R Z6219 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z690,Z4448,(R Z7332 u94 94),Z690⟩,⟨Z1620,(R (R Z5013 u76 76) u100 100),Z1620,Z1620⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5708 u100 100) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3543,(R (R (R Z6514 u44 44) u94 94) u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3747,(R Z6768 u94 94),(R u65 Z128 65)⟩,⟨Z948,(R Z4672 u126 126),(R (R Z7600 u44 44) u108 108),Z948⟩,⟨Z1925,(R (R Z5156 u100 100) u126 126),Z1925,Z1925⟩,⟨(R u49 Z2917 49),Z5824,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4016 u102 102),(R (R Z6966 u44 44) u108 108),(R u79 Z331 79)⟩,⟨Z1167,(R Z4828 u100 100),Z7767,Z1167⟩,⟨Z2110,Z5285,Z2110,Z2110⟩,⟨(R u63 Z3126 63),Z6062,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4188 u126 126),(R (R Z7203 u82 82) u88 88),(R u90 Z502 90)⟩,⟨Z1411,(R Z4914 u76 76),Z1411,Z1411⟩,⟨Z2338,(R Z5508 u126 126),Z2338,Z2338⟩,⟨Z3327,Z6323,Z3327,Z3327⟩⟩,⟨⟨Z719,Z4486,(R (R Z7378 u44 44) u108 108),Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5035 u76 76) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2511 49),Z5727,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3595,Z6558,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R (R Z6635 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u79 Z747 79),Z4536,(R (R Z7490 u88 88) u94 94),(R u79 Z747 79)⟩,⟨Z1772,Z5068,Z1772,Z1772⟩,⟨(R u49 Z2610 49),(R (R (R Z5760 u100 100) u102 102) u126 126),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3847,Z6826,(R (R Z191 u76 76) u100 100)⟩,⟨Z976,(R Z4740 u76 76),Z7660,Z976⟩,⟨Z2004,(R Z5189 u126 126),Z2004,Z2004⟩,⟨(R Z2989 u26 26),(R Z5886 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z378,(R Z4072 u76 76),Z7013,Z378⟩,⟨(R u90 Z1264 90),Z4854,Z7827,(R u90 Z1264 90)⟩,⟨Z2146,(R Z5434 u102 102),Z2146,Z2146⟩,⟨(R u63 Z3232 63),Z6134,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4328,(R Z7250 u82 82),(R Z588 u44 44)⟩,⟨Z1473,(R Z4961 u76 76),Z1473,Z1473⟩,⟨Z2361,(R Z5623 u102 102),Z2361,Z2361⟩,⟨Z3439,(R Z6379 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R (R Z6680 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u15 Z765 15),(R Z4576 u100 100),(R (R Z7515 u88 88) u94 94),(R u15 Z765 15)⟩,⟨(R Z1815 u100 100),Z5116,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2670 u56 56),(R (R Z5782 u100 100) u126 126),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u65 Z237 65),Z3879,Z6856,(R u65 Z237 65)⟩,⟨Z1005,Z4760,(R Z7702 u94 94),Z1005⟩,⟨Z2035,Z5247,Z2035,Z2035⟩,⟨(R u127 Z3056 127),Z5982,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4106 u76 76),(R (R Z7102 u44 44) u108 108),(R u1 Z411 1)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R Z4872 u102 102),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R Z2183 u108 108),Z5457,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3254 127),(R Z6196 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4368 u126 126),(R Z7307 u88 88),(R u79 Z656 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5000 u76 76),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2397 u126 126),(R Z5668 u100 100),(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨Z3493,Z6454,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,Z6738,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4626,(R Z7542 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1874,Z5141,Z1874,Z1874⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z5803 u102 102),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u86 Z276 86),Z3992,(R Z6907 u82 82),(R u86 Z276 86)⟩,⟨(R u86 Z1057 86),(R Z4783 u126 126),Z7742,(R u86 Z1057 86)⟩,⟨Z2084,(R Z5270 u100 100),Z2084,Z2084⟩,⟨Z3101,Z6018,Z3101,Z3101⟩⟩,⟨⟨Z460,(R Z4150 u100 100),Z7171,Z460⟩,⟨Z1388,Z4896,Z1388,Z1388⟩,⟨Z2241,(R Z5477 u102 102),Z2241,Z2241⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z6232 u82 82),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨Z694,Z4462,(R (R Z7338 u44 44) u108 108),Z694⟩,⟨Z1628,(R (R Z5019 u76 76) u100 100),Z1628,Z1628⟩,⟨(R Z2477 u44 44),(R Z5712 u100 100),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3550,Z6534,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3759,(R (R Z6788 u44 44) u108 108),Z141⟩,⟨Z952,(R Z4690 u126 126),(R (R Z7624 u44 44) u108 108),Z952⟩,⟨Z1931,(R Z5160 u102 102),Z1931,Z1931⟩,⟨(R u49 Z2930 49),(R Z5831 u126 126),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4024,Z6975,(R u79 Z341 79)⟩,⟨(R Z1180 u88 88),Z4833,(R (R Z7782 u44 44) u108 108),(R Z1180 u88 88)⟩,⟨Z2116,(R Z5291 u126 126),Z2116,Z2116⟩,⟨(R u63 Z3140 63),Z6070,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,Z4210,(R (R Z7208 u82 82) u88 88),Z512⟩,⟨(R u90 Z1421 90),(R Z4922 u76 76),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2344,(R Z5599 u102 102),Z2344,Z2344⟩,⟨Z3359,Z6334,Z3359,Z3359⟩⟩,⟨⟨(R Z723 u94 94),Z4500,(R Z7399 u88 88),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5043 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),Z5734,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3603,Z6578,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R (R Z6654 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u79 Z751 79),Z4548,(R (R Z7501 u88 88) u94 94),(R u79 Z751 79)⟩,⟨Z1783,Z5089,Z1783,Z1783⟩,⟨(R u113 Z2624 113),(R Z5764 u100 100),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3858,(R (R (R Z6834 u44 44) u94 94) u108 108),(R u1 Z199 1)⟩,⟨Z980,(R Z4744 u76 76),(R (R Z7673 u44 44) u108 108),Z980⟩,⟨Z2016,(R Z5213 u102 102),Z2016,Z2016⟩,⟨(R u90 Z2995 90),Z5915,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z390,(R Z4080 u76 76),(R (R Z7022 u44 44) u108 108),Z390⟩,⟨(R u90 Z1271 90),(R (R Z4859 u100 100) u102 102),(R (R Z7843 u44 44) u108 108),(R u90 Z1271 90)⟩,⟨Z2156,Z5441,Z2156,Z2156⟩,⟨(R u63 Z3237 63),(R (R Z6151 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z618,(R Z4334 u102 102),(R (R (R Z7260 u44 44) u82 82) u108 108),Z618⟩,⟨Z1493,(R Z4980 u76 76),Z1493,Z1493⟩,⟨Z2365,(R Z5642 u126 126),Z2365,Z2365⟩,⟨Z3455,(R Z6387 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,Z6698,(R u1 Z42 1)⟩,⟨(R u79 Z786 79),(R Z4590 u102 102),(R Z7522 u88 88),(R u79 Z786 79)⟩,⟨Z1822,Z5125,Z1822,Z1822⟩,⟨(R u120 Z2680 120),(R Z5789 u102 102),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z247,Z3884,Z6866,Z247⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4767 u126 126),(R (R (R Z7713 u44 44) u94 94) u108 108),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2043,Z5254,Z2043,Z2043⟩,⟨(R u127 Z3063 127),Z5994,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4118 u76 76) u126 126),(R (R Z7132 u44 44) u108 108),(R u1 Z426 1)⟩,⟨Z1355,Z4877,Z1355,Z1355⟩,⟨Z2187,(R (R Z5464 u100 100) u102 102),Z2187,Z2187⟩,⟨(R u127 Z3258 127),(R Z6207 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4426,(R Z7312 u88 88),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5004 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2401,(R Z5678 u102 102),Z2401,Z2401⟩,⟨Z3500,(R (R Z6474 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3724,(R Z6748 u82 82),(R u1 Z103 1)⟩,⟨(R Z887 u22 22),Z4644,(R (R (R Z7552 u44 44) u88 88) u108 108),(R Z887 u22 22)⟩,⟨Z1894,(R Z5147 u126 126),Z1894,Z1894⟩,⟨(R u120 (R u118 Z2886 118) 120),(R (R Z5810 u102 102) u126 126),(R u120 (R u118 Z2886 118) 120),(R u120 (R u118 Z2886 118) 120)⟩⟩,⟨⟨(R u86 Z290 86),Z4002,Z6920,(R u86 Z290 86)⟩,⟨Z1129,(R Z4804 u102 102),Z7750,Z1129⟩,⟨Z2090,(R (R Z5276 u100 100) u126 126),Z2090,Z2090⟩,⟨Z3115,Z6031,Z3115,Z3115⟩⟩,⟨⟨(R Z480 u26 26),Z4160,(R Z7181 u82 82),(R Z480 u26 26)⟩,⟨Z1393,(R Z4903 u126 126),Z1393,Z1393⟩,⟨Z2317,Z5484,Z2317,Z2317⟩,⟨(R u127 (R u120 Z3299 120) 127),(R (R Z6275 u44 44) u108 108),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨Z702,Z4469,(R Z7345 u94 94),Z702⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5024 u76 76) u102 102),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2495,(R Z5717 u102 102),Z2495,Z2495⟩,⟨Z3560,Z6544,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z158,Z3763,(R Z6796 u88 88),Z158⟩,⟨Z963,Z4714,(R Z7636 u94 94),Z963⟩,⟨Z1939,Z5166,Z1939,Z1939⟩,⟨(R u113 Z2946 113),Z5839,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z349,Z4036,(R Z6985 u94 94),Z349⟩,⟨Z1190,Z4838,(R (R Z7798 u44 44) u108 108),Z1190⟩,⟨Z2125,(R Z5297 u126 126),Z2125,Z2125⟩,⟨(R (R Z3175 u117 117) u126 126),(R (R Z6083 u44 44) u108 108),(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4218 u102 102),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u15 Z519 15)⟩,⟨Z1429,(R (R Z4927 u76 76) u100 100),Z1429,Z1429⟩,⟨Z2349,Z5603,Z2349,Z2349⟩,⟨Z3380,(R Z6354 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z731 15),(R Z4514 u100 100),(R Z7412 u94 94),(R u15 Z731 15)⟩,⟨Z1733,(R Z5052 u76 76),Z1733,Z1733⟩,⟨(R u113 Z2538 113),(R Z5742 u126 126),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3615,(R (R Z6584 u44 44) u108 108),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R (R Z6610 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u15 Z738 15),(R Z4520 u102 102),(R Z7434 u94 94),(R u15 Z738 15)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z5061,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u49 Z2549 49),(R Z5752 u126 126),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z164,Z3793,(R Z6803 u88 88),Z164⟩,⟨Z969,(R Z4730 u126 126),Z7644,Z969⟩,⟨(R Z1950 u54 54),Z5173,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2956 113),Z5853,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z365,(R Z4047 u126 126),(R (R Z6996 u44 44) u108 108),Z365⟩,⟨(R (R Z1208 u22 22) u56 56),Z4847,(R (R Z7809 u44 44) u108 108),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2135,(R Z5306 u126 126),Z2135,Z2135⟩,⟨Z3196,(R Z6102 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z555 79),Z4234,(R Z7235 u82 82),(R u79 Z555 79)⟩,⟨Z1447,(R (R Z4936 u76 76) u126 126),Z1447,Z1447⟩,⟨Z2354,(R Z5610 u100 100),Z2354,Z2354⟩,⟨Z3415,(R Z6364 u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,Z6662,(R u65 Z30 65)⟩,⟨Z758,(R (R Z4554 u100 100) u102 102),(R (R (R Z7507 u44 44) u88 88) u108 108),Z758⟩,⟨Z1791,Z5094,Z1791,Z1791⟩,⟨(R u113 Z2636 113),(R Z5770 u100 100),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3866,Z6842,(R u1 Z213 1)⟩,⟨Z985,(R (R Z4750 u76 76) u126 126),(R Z7689 u94 94),Z985⟩,⟨Z2027,Z5236,Z2027,Z2027⟩,⟨(R u63 Z3024 63),Z5954,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z401,(R (R Z4087 u76 76) u102 102),(R (R (R Z7048 u44 44) u82 82) u108 108),Z401⟩,⟨(R u90 Z1317 90),(R Z4864 u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2170,Z5446,Z2170,Z2170⟩,⟨(R u63 Z3247 63),(R (R Z6180 u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4344,(R Z7274 u82 82),(R u15 Z631 15)⟩,⟨Z1499,(R Z4989 u76 76),Z1499,Z1499⟩,⟨Z2371,(R Z5654 u102 102),Z2371,Z2371⟩,⟨Z3463,(R Z6406 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,(R Z6720 u94 94),(R u65 Z63 65)⟩,⟨(R u79 Z794 79),(R Z4602 u102 102),(R Z7528 u88 88),(R u79 Z794 79)⟩,⟨Z1831,Z5132,Z1831,Z1831⟩,⟨(R u49 Z2719 49),(R (R Z5795 u102 102) u126 126),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z260,(R Z3974 u76 76),(R (R Z6877 u44 44) u108 108),Z260⟩,⟨Z1023,(R Z4774 u100 100),(R (R (R Z7724 u44 44) u94 94) u108 108),Z1023⟩,⟨(R Z2056 u56 56),Z5260,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z3092 u44 44),Z6007,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4131,(R (R Z7153 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1366,Z4883,Z1366,Z1366⟩,⟨Z2229,(R Z5469 u100 100),Z2229,Z2229⟩,⟨Z3264,(R (R (R Z6215 u44 44) u82 82) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z682,Z4438,(R Z7319 u88 88),Z682⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5010 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5698,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3522,Z6490,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R (R (R Z6759 u44 44) u82 82) u108 108),(R u65 Z118 65)⟩,⟨Z935,Z4658,(R Z7563 u88 88),Z935⟩,⟨(R Z1919 u102 102),(R Z5152 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2902 120),Z5818,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4010 u100 100),(R Z6951 u88 88),(R u15 Z309 15)⟩,⟨Z1142,(R Z4812 u126 126),(R (R Z7760 u44 44) u108 108),Z1142⟩,⟨Z2107,(R Z5281 u102 102),Z2107,Z2107⟩,⟨(R Z3122 u108 108),(R Z6046 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u90 Z491 90),Z4176,(R (R Z7191 u82 82) u94 94),(R u90 Z491 90)⟩,⟨Z1402,(R Z4910 u76 76),Z1402,Z1402⟩,⟨Z2329,Z5499,Z2329,Z2329⟩,⟨Z3323,Z6311,Z3323,Z3323⟩⟩,⟨⟨Z712,(R Z4476 u100 100),Z7363,Z712⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5031 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2505 u108 108),(R Z5723 u102 102),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3579,(R (R Z6551 u44 44) u108 108),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,Z6626,(R u1 Z18 1)⟩,⟨(R u79 Z744 79),Z4528,(R (R Z7469 u44 44) u108 108),(R u79 Z744 79)⟩,⟨Z1765,Z5065,Z1765,Z1765⟩,⟨(R u49 Z2597 49),(R (R Z5756 u100 100) u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3823,Z6820,(R Z188 u76 76)⟩,⟨Z973,(R Z4736 u76 76),Z7653,Z973⟩,⟨Z1999,Z5183,Z1999,Z1999⟩,⟨Z2971,(R Z5865 u126 126),Z2971,Z2971⟩⟩,⟨⟨Z374,(R Z4062 u76 76),Z7009,Z374⟩,⟨(R Z1259 u26 26),Z4851,(R (R Z7823 u44 44) u108 108),(R Z1259 u26 26)⟩,⟨Z2143,Z5431,Z2143,Z2143⟩,⟨(R Z3201 u54 54),(R Z6115 u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z579,Z4320,(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),Z579⟩,⟨Z1464,(R (R Z4957 u76 76) u102 102),Z1464,Z1464⟩,⟨Z2358,(R (R Z5616 u100 100) u126 126),Z2358,Z2358⟩,⟨Z3432,(R Z6372 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3671,(R (R Z6676 u44 44) u108 108),Z35⟩,⟨(R u15 Z762 15),(R Z4568 u100 100),(R (R Z7512 u88 88) u94 94),(R u15 Z762 15)⟩,⟨(R Z1812 u100 100),Z5100,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2667,(R Z5775 u100 100),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z227 65),Z3875,Z6849,(R u65 Z227 65)⟩,⟨Z989,Z4757,(R Z7694 u94 94),Z989⟩,⟨Z2031,Z5243,Z2031,Z2031⟩,⟨(R u127 Z3049 127),Z5970,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4096 u76 76),(R (R (R Z7090 u44 44) u88 88) u108 108),(R Z405 u88 88)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z4869 u102 102),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2180,(R Z5454 u100 100),Z2180,Z2180⟩,⟨(R u127 Z3251 127),(R (R Z6191 u82 82) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4362,(R (R (R Z7286 u44 44) u82 82) u108 108),(R u79 Z646 79)⟩,⟨Z1516,(R (R Z4993 u76 76) u102 102),Z1516,Z1516⟩,⟨Z2387,(R Z5662 u126 126),Z2387,Z2387⟩,⟨Z3488,(R (R Z6431 u44 44) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3704,Z6727,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4618 u102 102) u126 126),(R Z7536 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1843 u44 44),(R Z5138 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u63 Z2826 63),(R Z5800 u102 102),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z271 u22 22),Z3982,(R (R Z6896 u44 44) u108 108),(R Z271 u22 22)⟩,⟨(R Z1048 u22 22),Z4779,(R (R Z7736 u44 44) u108 108),(R Z1048 u22 22)⟩,⟨(R u120 Z2076 120),(R Z5267 u126 126),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3096 u44 44),(R (R Z6011 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),Z4142,(R (R Z7164 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1375,Z4889,Z1375,Z1375⟩,⟨(R Z2237 u108 108),(R Z5474 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3270 63),(R Z6220 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z691,Z4450,Z7333,Z691⟩,⟨Z1621,(R (R Z5014 u76 76) u100 100),Z1621,Z1621⟩,⟨Z2454,(R Z5709 u100 100),Z2454,Z2454⟩,⟨Z3545,(R (R (R Z6515 u44 44) u94 94) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3749,(R (R Z6774 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z949,Z4678,(R (R Z7613 u44 44) u108 108),Z949⟩,⟨Z1926,(R Z5157 u102 102),Z1926,Z1926⟩,⟨(R u49 Z2920 49),(R Z5827 u126 126),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4018,(R Z6971 u94 94),(R u79 Z334 79)⟩,⟨(R Z1176 u88 88),(R Z4829 u102 102),(R (R Z7771 u44 44) u108 108),(R Z1176 u88 88)⟩,⟨Z2112,Z5287,Z2112,Z2112⟩,⟨(R u63 Z3127 63),Z6064,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4194,(R (R (R Z7204 u82 82) u88 88) u94 94),(R u90 Z504 90)⟩,⟨Z1412,(R Z4917 u76 76),Z1412,Z1412⟩,⟨Z2340,Z5587,Z2340,Z2340⟩,⟨Z3352,Z6326,Z3352,Z3352⟩⟩,⟨⟨(R Z720 u94 94),Z4488,(R (R Z7388 u44 44) u108 108),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5038 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2514 49),Z5728,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3596,Z6559,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R (R Z6636 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u79 Z748 79),Z4538,(R Z7493 u88 88),(R u79 Z748 79)⟩,⟨Z1773,Z5069,Z1773,Z1773⟩,⟨(R u113 Z2621 113),(R Z5761 u100 100),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3848,Z6828,(R (R Z192 u76 76) u100 100)⟩,⟨Z977,(R (R Z4741 u76 76) u100 100),(R (R Z7662 u44 44) u108 108),Z977⟩,⟨Z2006,(R Z5192 u126 126),Z2006,Z2006⟩,⟨(R Z2990 u26 26),(R Z5898 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z380,(R Z4074 u76 76),(R (R Z7017 u44 44) u108 108),Z380⟩,⟨(R u90 Z1265 90),Z4855,(R (R Z7833 u44 44) u108 108),(R u90 Z1265 90)⟩,⟨Z2153,Z5435,Z2153,Z2153⟩,⟨(R u63 Z3233 63),Z6139,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4330 u100 100),(R (R (R Z7252 u44 44) u82 82) u108 108),(R Z589 u44 44)⟩,⟨Z1490,(R Z4962 u76 76),Z1490,Z1490⟩,⟨Z2362,(R (R Z5624 u102 102) u126 126),Z2362,Z2362⟩,⟨Z3451,(R (R (R Z6382 u44 44) u88 88) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R (R Z6686 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u15 Z766 15),(R Z4584 u100 100),(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R u15 Z766 15)⟩,⟨Z1817,(R Z5117 u100 100),Z1817,Z1817⟩,⟨Z2671,(R Z5784 u100 100),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z238 65),Z3880,(R (R Z6858 u44 44) u108 108),(R u65 Z238 65)⟩,⟨Z1006,Z4762,(R Z7705 u94 94),Z1006⟩,⟨Z2037,(R Z5248 u100 100),Z2037,Z2037⟩,⟨(R u127 Z3057 127),(R Z5986 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4108 u76 76),(R (R Z7113 u44 44) u108 108),(R u1 Z414 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z4874 u102 102),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R Z2184 u108 108),Z5460,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3255 127),(R Z6198 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4422,(R Z7308 u88 88),(R u79 Z657 79)⟩,⟨Z1553,(R (R Z5001 u76 76) u126 126),Z1553,Z1553⟩,⟨(R (R Z2398 u102 102) u126 126),(R (R Z5671 u100 100) u126 126),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3495,Z6455,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,Z6742,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4628,(R (R (R Z7547 u44 44) u88 88) u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1879,Z5142,Z1879,Z1879⟩,⟨(R u127 Z2849 127),(R Z5805 u102 102),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3998,(R Z6909 u82 82),(R u86 Z281 86)⟩,⟨(R Z1075 u117 117),Z4801,(R (R Z7743 u44 44) u108 108),(R Z1075 u117 117)⟩,⟨Z2086,(R Z5271 u100 100),Z2086,Z2086⟩,⟨Z3106,Z6026,Z3106,Z3106⟩⟩,⟨⟨Z463,(R Z4152 u100 100),(R (R Z7174 u82 82) u88 88),Z463⟩,⟨Z1389,(R Z4897 u126 126),Z1389,Z1389⟩,⟨Z2295,(R Z5479 u102 102),Z2295,Z2295⟩,⟨(R u127 Z3296 127),Z6255,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z695,Z4464,Z7340,Z695⟩,⟨Z1629,(R (R (R Z5020 u76 76) u100 100) u126 126),Z1629,Z1629⟩,⟨Z2478,(R Z5713 u100 100),Z2478,Z2478⟩,⟨Z3553,Z6539,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z150,Z3760,(R Z6793 u88 88),Z150⟩,⟨Z953,Z4694,(R Z7633 u94 94),Z953⟩,⟨Z1933,(R Z5161 u102 102),Z1933,Z1933⟩,⟨(R u49 Z2932 49),Z5833,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4028,(R (R Z6977 u44 44) u108 108),(R u79 Z343 79)⟩,⟨Z1181,Z4834,(R (R Z7787 u44 44) u108 108),Z1181⟩,⟨Z2119,Z5293,Z2119,Z2119⟩,⟨(R u127 Z3162 127),Z6076,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4212,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u15 Z513 15)⟩,⟨(R u90 Z1422 90),(R Z4924 u76 76),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2345,Z5600,Z2345,Z2345⟩,⟨Z3372,Z6335,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z726 15),Z4506,(R (R Z7400 u88 88) u94 94),(R u15 Z726 15)⟩,⟨Z1712,(R Z5045 u76 76),Z1712,Z1712⟩,⟨(R u113 Z2532 113),Z5736,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3604,Z6580,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3652,(R (R Z6655 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z752 79),(R Z4549 u126 126),(R Z7502 u88 88),(R u79 Z752 79)⟩,⟨Z1786,Z5090,Z1786,Z1786⟩,⟨(R u113 Z2632 113),(R Z5766 u100 100),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3860,(R Z6835 u94 94),(R u1 Z200 1)⟩,⟨Z981,(R Z4745 u76 76),(R (R Z7678 u44 44) u108 108),Z981⟩,⟨Z2019,Z5215,Z2019,Z2019⟩,⟨(R u90 Z3001 90),(R (R Z5934 u44 44) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z392,(R (R Z4082 u76 76) u100 100),(R (R Z7027 u44 44) u108 108),Z392⟩,⟨Z1274,(R Z4860 u100 100),(R (R Z7845 u44 44) u108 108),Z1274⟩,⟨(R Z2159 u44 44),(R Z5442 u126 126),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3238 63),(R (R Z6152 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4336 u102 102),(R Z7265 u82 82),(R u15 Z619 15)⟩,⟨(R Z1494 u94 94),(R (R Z4981 u76 76) u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2366,Z5643,Z2366,Z2366⟩,⟨Z3456,(R Z6390 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3686,Z6706,(R u1 Z43 1)⟩,⟨(R u79 Z787 79),(R Z4592 u102 102),(R Z7523 u88 88),(R u79 Z787 79)⟩,⟨Z1824,Z5127,Z1824,Z1824⟩,⟨(R u120 Z2691 120),(R Z5790 u102 102),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z249,Z3885,(R (R Z6869 u44 44) u108 108),Z249⟩,⟨(R (R Z1019 u82 82) u88 88),Z4769,(R Z7714 u94 94),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2045,Z5256,Z2045,Z2045⟩,⟨Z3068,Z5998,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4120 u76 76) u126 126),Z7133,(R u65 Z434 65)⟩,⟨Z1356,Z4878,Z1356,Z1356⟩,⟨(R Z2188 u108 108),(R Z5465 u100 100),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3259 127),(R Z6210 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z671,Z4427,(R Z7313 u88 88),Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5005 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5679 u102 102) u126 126),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3501,(R (R Z6475 u44 44) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R (R Z6750 u82 82) u88 88),(R u1 Z104 1)⟩,⟨(R Z888 u26 26),(R Z4646 u126 126),(R Z7556 u88 88),(R Z888 u26 26)⟩,⟨Z1896,(R (R Z5148 u100 100) u102 102),Z1896,Z1896⟩,⟨(R u120 (R u118 Z2888 118) 120),(R Z5812 u102 102),(R u120 (R u118 Z2888 118) 120),(R u120 (R u118 Z2888 118) 120)⟩⟩,⟨⟨(R Z295 u102 102),Z4003,Z6925,(R Z295 u102 102)⟩,⟨Z1130,Z4806,Z7751,Z1130⟩,⟨Z2093,(R Z5277 u102 102),Z2093,Z2093⟩,⟨(R Z3118 u108 108),(R Z6034 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z482 u26 26),Z4164,(R (R (R Z7183 u44 44) u82 82) u108 108),(R Z482 u26 26)⟩,⟨Z1394,(R Z4904 u76 76),Z1394,Z1394⟩,⟨Z2318,Z5486,Z2318,Z2318⟩,⟨(R u127 Z3300 127),(R (R Z6276 u44 44) u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z704,Z4470,(R Z7346 u94 94),Z704⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5025 u76 76) u102 102),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R Z2501 u108 108),(R Z5718 u102 102),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3561,Z6546,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z159,Z3764,(R Z6798 u88 88),Z159⟩,⟨Z964,Z4716,(R (R (R Z7638 u44 44) u94 94) u108 108),Z964⟩,⟨Z1942,Z5167,Z1942,Z1942⟩,⟨(R u113 Z2947 113),Z5843,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z353,Z4042,(R (R (R Z6987 u44 44) u94 94) u108 108),Z353⟩,⟨Z1199,(R Z4839 u100 100),Z7799,Z1199⟩,⟨Z2130,Z5299,Z2130,Z2130⟩,⟨Z3183,(R (R Z6084 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z529 15),(R Z4219 u102 102),(R Z7228 u82 82),(R u15 Z529 15)⟩,⟨(R u90 Z1431 90),(R (R Z4928 u76 76) u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2350,Z5604,Z2350,Z2350⟩,⟨Z3392,(R Z6356 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z732 15),(R Z4516 u100 100),Z7419,(R u15 Z732 15)⟩,⟨Z1734,(R (R Z5053 u76 76) u126 126),Z1734,Z1734⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),Z5743,(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩,⟨Z3616,Z6586,Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37173 ok37173)
