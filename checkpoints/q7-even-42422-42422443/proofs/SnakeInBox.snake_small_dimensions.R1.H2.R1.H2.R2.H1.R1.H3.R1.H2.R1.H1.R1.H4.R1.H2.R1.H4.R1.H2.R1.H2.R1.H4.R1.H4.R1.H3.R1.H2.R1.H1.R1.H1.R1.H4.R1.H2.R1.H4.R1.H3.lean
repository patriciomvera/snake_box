import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s29469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 8117513251714218213436) (lf 57349)) (node (lf 7046766629) (lf 1116978477548142608) (lf 7046766629) (lf 7046766629)) (node (lf 12322785372643846045710) (lf 900815587817979950) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7181262891) (lf 8117315066942334484492) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 3154485265) (lf 131948912148496) (lf 3154485265) (lf 3154485265)) (node (lf 64327403610195) (lf 963880277192048712) (lf 64327403610195) (lf 64327403610195)) (node (lf 16309182643) (lf 8560036929110215540756) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981059645553156100) (lf 878304193193394216) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1405189058262908968) (lf 1134992876326453276) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 121510733373595) (lf 1004400583371014164) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315186360) (lf 8117369123332002562084) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 990895282651824268) (lf 1080971125167358006) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 6778691657) (lf 1134999473396219944) (lf 6778691657) (lf 6778691657)) (node (lf 1990891) (lf 1044957721445335096) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 801734198066298922) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335431) (lf 3342667) (lf 1098987168514900038) (lf 1335431)) (node (lf 32438613270539) (lf 94561490010128) (lf 32438613270539) (lf 32438613270539)) (node (lf 44535523155985) (lf 900822184887795764) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980418733) (lf 7674674273965792755724) (lf 16980418733) (lf 16980418733))) (node (node (lf 81000834017453136398098442) (lf 94568939094032) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 133603213598867) (lf 1135039055815114768) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045589) (lf 9298276015816687157320) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641205973) (lf 828743701202665492) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429642899) (lf 878301994438541356) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 7600833269868454576168) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 1004406082002976804) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 8560136017098110894116) (lf 16846119099) (lf 16846119099))) (node (node (lf 270365) (lf 963880284506996808) (lf 270365) (lf 270365)) (node (lf 118211393167559) (lf 9150666016837537234984) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241445) (lf 1099000917913403462) (lf 15638241445) (lf 15638241445)) (node (lf 3293453) (lf 7453313365971596410930) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1220741) (lf 3391835) (lf 9003056057440805912656) (lf 1220741)) (node (lf 3020251149) (lf 927837185984806928) (lf 3020251149) (lf 3020251149)) (node (lf 14027440328) (lf 963883575726948404) (lf 14027440328) (lf 14027440328)) (node (lf 16040943791) (lf 7674755338759085572108) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301723143) (lf 117660831105040) (lf 5301723143) (lf 5301723143)) (node (lf 33538930286629) (lf 6715389547731715719196) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 1135043453861691468) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880279) (lf 9002956945263654748180) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550643867) (lf 837765199141748782) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860085) (lf 9150368779262130241576) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510666338460) (lf 1004417077253636134) (lf 121510666338460) (lf 121510666338460)) (node (lf 16980549821) (lf 945846087607533604) (lf 16980549821) (lf 16980549821))) (node (node (lf 125905692598437) (lf 981897981551394894) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047159881) (lf 954857684640104492) (lf 7047159881) (lf 7047159881)) (node (lf 16577781959) (lf 122610311200856) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 9002947954557074407474) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 11611185293) (lf 900822184887795728) (lf 11611185293) (lf 11611185293)) (node (lf 118211795902611) (lf 9298059833138968330294) (lf 118211795902611) (lf 118211795902611)) (node (lf 8255348851) (lf 8560280119092047478796) (lf 8255348851) (lf 8255348851))) (node (node (lf 10403094675) (lf 107212853313564) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 1116978477548339228) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 1004392886252634124) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950943288) (lf 8560036937906308562980) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85835946946058649289785356) (lf 13086851124) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139100905906333) (lf 9150404808059149271080) (lf 139100905906333) (lf 139100905906333)) (node (lf 876645) (lf 1004406082942500914) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 8560136018197622521894) (lf 2056431) (lf 2056431))) (node (node (lf 100616656707719) (lf 1117012567442522202) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053955576127045770) (lf 927836086473424940) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789404873) (lf 6272631652368769122316) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162419) (lf 8560226100085774745656) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 90119) (lf 3227973) (lf 1098981670956761148) (lf 90119)) (node (lf 101716168335525) (lf 819747494782369808) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912858300559) (lf 7379535394676855488558) (lf 114912858300559) (lf 114912858300559)) (node (lf 1925291) (lf 7305676342096147333132) (lf 1925291) (lf 1925291))) (node (node (lf 13624369291) (lf 3441021) (lf 13624369291) (lf 13624369291)) (node (lf 7583686673) (lf 1080977167783411728) (lf 7583686673) (lf 7583686673)) (node (lf 51132995624981) (lf 1135017065582264392) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867093) (lf 7748398204264028389396) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295474325) (lf 927848736896958504) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 8855392004271011168284) (lf 16711622839) (lf 16711622839)) (node (lf 8191345281055680184474) (lf 1004413777510744084) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 7674674287159932289060) (lf 8389615675) (lf 8389615675))) (node (node (lf 221207) (lf 900827140340645946) (lf 221207) (lf 221207)) (node (lf 1459221259950292996) (lf 9298086847040151207976) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1990819) (lf 1004418178241675324) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 828755795830571050) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3490127) (lf 8117513259410799607882) (lf 1597579)) (node (lf 102816082665643) (lf 94563100622864) (lf 102816082665643) (lf 102816082665643)) (node (lf 7583965263) (lf 927851479636181044) (lf 7583965263) (lf 7583965263)) (node (lf 138554573144236) (lf 7453331359479384997900) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 774704907278172292) (lf 13086654480) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1089973376418857106) (lf 756690502795198492) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510330785941) (lf 1080977167783411788) (lf 121510330785941) (lf 121510330785941)) (node (lf 1117027414004498644) (lf 9002857866071852417044) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1237141) (lf 107213927055404) (lf 1237141) (lf 1237141)) (node (lf 103916399583387) (lf 8855211866882985787432) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369933) (lf 1004418176631062564) (lf 8389369933) (lf 8389369933)) (node (lf 14020102025499227619420) (lf 891802892078989348) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 352291) (lf 113262784528460) (lf 352291) (lf 352291)) (node (lf 7896134315035445444742) (lf 6715398563727063498796) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 1004423676739420234) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 9002839868166017318962) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 8560280157574954451026) (lf 11074183301)) (node (lf 4094009381) (lf 1116988373152940048) (lf 4094009381) (lf 4094009381)) (node (lf 16107839688) (lf 963886874261880884) (lf 16107839688) (lf 16107839688)) (node (lf 1974385) (lf 9002920912068589207564) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 131954482479120) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864357) (lf 7822194192156302082076) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 9150666037728258162766) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 9003001981259928535060) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627467) (lf 954870335063883822) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810925) (lf 900812289283096616) (lf 68723570810925) (lf 68723570810925)) (node (lf 1827035) (lf 1044957720237375526) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 1044925280483475492) (lf 1056891) (lf 1056891))) (node (node (lf 1026913085091496068) (lf 1135020368882270286) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638077641) (lf 7379517379178834346028) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642343) (lf 134155384815704) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260709) (lf 1044932977064869938) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1646727) (lf 3457393) (lf 1646727) (lf 1646727)) (node (lf 3154468903) (lf 1080966172666970128) (lf 3154468903) (lf 3154468903)) (node (lf 133605361377491) (lf 1135007169977614390) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896947) (lf 6567779561946705330196) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013756563) (lf 981891931620196380) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 837755297698627612) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900403601495457864) (lf 1004403881369075724) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 113643749955257345633878072) (lf 7305676355290286866468) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127663781805736230924) (lf 119859854393396) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516143) (lf 9150422822457658785832) (lf 516143) (lf 516143)) (node (lf 942187) (lf 1004418177570586674) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 909818390100131878) (lf 1958111) (lf 1958111))) (node (node (lf 8486322024707362447522) (lf 1135039058432458864) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6241755211) (lf 1116987273641558060) (lf 6241755211) (lf 6241755211)) (node (lf 136905372803273) (lf 7453223273088327909388) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375413) (lf 990893079266000952) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 9518673074317735018500) (lf 3162439) (lf 909835982286176326) (lf 9518673074317735018500)) (node (lf 15637749927) (lf 927833887449874448) (lf 15637749927) (lf 15637749927)) (node (lf 113813078204559) (lf 981880382318805038) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250155) (lf 8560054939110678544396) (lf 16846250155) (lf 16846250155))) (node (node (lf 15944059559947) (lf 3408255) (lf 15944059559947) (lf 15944059559947)) (node (lf 7583637521) (lf 1117009263874179088) (lf 7583637521) (lf 7583637521)) (node (lf 6241853525) (lf 9150539933640156676168) (lf 6241853525) (lf 6241853525)) (node (lf 68727329169461) (lf 7305712375291212873748) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838659603) (lf 1080956280485314600) (lf 5838659603) (lf 5838659603)) (node (lf 16711622825) (lf 9150566931048665137180) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 1004423673115541524) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 8560118002699601379364) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269911) (lf 963877535123947578) (lf 1269911) (lf 1269911)) (node (lf 47834058006599) (lf 9150539916047970631720) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852597349) (lf 1044957721713770556) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 909820589123387434) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3227987) (lf 1098989367538155594) (lf 1089541)) (node (lf 102816082649227) (lf 1080958476085461008) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535388905489) (lf 1117002666804314164) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584211023) (lf 8560136003903971360780) (lf 7584211023) (lf 7584211023))) (node (node (lf 774704907278172292) (lf 107214866432016) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339638579221) (lf 756690504405811228) (lf 31339638579221) (lf 31339638579221)) (node (lf 120960574963860) (lf 1117009263874179148) (lf 120960574963860) (lf 120960574963860)) (node (lf 8121147507) (lf 7748542319452104507412) (lf 8121147507) (lf 8121147507))) (node (node (lf 12349259924) (lf 981891932693938220) (lf 12349259924) (lf 12349259924)) (node (lf 846779546229620890) (lf 6715398561528040243240) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 51132995575837) (lf 1044957720103157796) (lf 51132995575837) (lf 51132995575837)) (node (lf 14020102025498824769596) (lf 7748542328248197529636) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1400995) (lf 117660831105100) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 7600842279266732589100) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 122609505861712) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 9002857882564526833714) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764917767) (lf 3490145) (lf 1099005860212703320) (lf 4764917767)) (node (lf 103915460059301) (lf 116553870114832) (lf 103915460059301) (lf 103915460059301)) (node (lf 63228026216531) (lf 1080983764853276724) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194345) (lf 8560226075896518934540) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140973581) (lf 138551552344080) (lf 1140973581) (lf 1140973581)) (node (lf 64325524299797) (lf 9150359765465805717532) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553951382) (lf 9150566961834990714964) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440295513) (lf 6789149506826970382372) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1286173) (lf 981891932828155950) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 963862685005807656) (lf 12685107357) (lf 12685107357)) (node (lf 8657772625) (lf 1004411579963850794) (lf 8657772625) (lf 8657772625)) (node (lf 1007679) (lf 9003056033251550101540) (lf 1007679) (lf 1007679))) (node (node (lf 30239321546759) (lf 1080980471888609364) (lf 30239321546759) (lf 30239321546759)) (node (lf 58829174317131) (lf 7379535393577343860780) (lf 58829174317131) (lf 58829174317131)) (node (lf 66527500509225) (lf 6051198665889813790732) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211559) (lf 846777890921480248) (lf 3211559) (lf 3211559)))) (node (node (node (lf 109962438164612) (lf 3309941) (lf 109962438164612) (lf 109962438164612)) (node (lf 131403384971407) (lf 954873077803057168) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056162730178) (lf 9150485882748046737466) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577896691) (lf 7453223277486374420500) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004465171) (lf 1135014318951071772) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107986675685179542) (lf 9150485866255372320796) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 67626072694859) (lf 1004418175020449804) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956283625) (lf 9002776810074652622884) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 103914386137229) (lf 138549404860468) (lf 103914386137229) (lf 103914386137229)) (node (lf 17181409464) (lf 9150485872852442087464) (lf 17181409464) (lf 17181409464)) (node (lf 1925349) (lf 1099000916571226162) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 945847187119161382) (lf 8658067569) (lf 8658067569))) (node (node (lf 1384489) (lf 756690501989793808) (lf 1384489) (lf 1384489)) (node (lf 5436448781) (lf 8855392013067104190508) (lf 5436448781) (lf 5436448781)) (node (lf 9150666052579048063144) (lf 8117306059743079727116) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3506487) (lf 7453376421863937851452) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 8560226107782356140102) (lf 1335429)) (node (lf 15637881001) (lf 1080956277062172688) (lf 15637881001) (lf 15637881001)) (node (lf 8781650092566125265038) (lf 9150666020136072118318) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980467885) (lf 7305712370893166362636) (lf 16980467885) (lf 16980467885))) (node (node (lf 42334217707533) (lf 89620666875920) (lf 42334217707533) (lf 42334217707533)) (node (lf 92484965266054652776169490) (lf 1117010363385823248) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5973385237) (lf 9298122893429356281928) (lf 5973385237) (lf 5973385237)) (node (lf 139104933028083) (lf 8560090972305744085012) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237127) (lf 1135014319756378152) (lf 1237127) (lf 1237127)) (node (lf 33539064487979) (lf 6715389554328785485864) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241869853) (lf 1004393987374891044) (lf 6241869853) (lf 6241869853)) (node (lf 16846315739) (lf 7674692301558441803812) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826967) (lf 1135014320964337722) (lf 1826967) (lf 1826967)) (node (lf 47834057990151) (lf 9150548923247225389096) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564517) (lf 1004418178912763974) (lf 7852564517) (lf 7852564517)) (node (lf 3326211) (lf 990885382684606506) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3424599) (lf 1044949469739286608) (lf 2483200005)) (node (lf 8633913991695749628042) (lf 819750793317302288) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436416017) (lf 119852807847988) (lf 5436416017) (lf 5436416017)) (node (lf 16175194347) (lf 7748524300655548481548) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973575) (lf 13086851088) (lf 1140973575) (lf 1140973575)) (node (lf 64325524299827) (lf 9150341751067296202780) (lf 64325524299827) (lf 64325524299827)) (node (lf 134155184283796) (lf 1117012562409111628) (lf 134155184283796) (lf 134155184283796)) (node (lf 16712130803) (lf 8117504222524730900500) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107127819) (lf 1135014320024813612) (lf 6107127819) (lf 6107127819)) (node (lf 1126002723126591642) (lf 7600842277067709333544) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 121510733455517) (lf 1004403883113906214) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249050869) (lf 936838888352776228) (lf 17249050869) (lf 17249050869))) (node (node (lf 88255274414894044227608610) (lf 138549404860492) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874311) (lf 9150368781461153497132) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 122609640079442) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 8117459203021131530290) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1237127) (lf 3195235) (lf 1237127) (lf 1237127)) (node (lf 12684992683) (lf 900819985864507408) (lf 12684992683) (lf 12684992683)) (node (lf 12470512451469814947858) (lf 837769591349788726) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16175145169) (lf 9002956940865608237068) (lf 16175145169) (lf 16175145169))) (node (node (lf 3422724115) (lf 878297595318222876) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 7822203199355556839452) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882133) (lf 122606687084582) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528305946681) (lf 7674593222366639472676) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 33537050976269) (lf 1135002774548742190) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 1134999473396023336) (lf 139100906021021) (lf 139100906021021)) (node (lf 1585337443753328672) (lf 122606955724842) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2105591) (lf 8560090982201348735014) (lf 2105591) (lf 2105591))) (node (node (lf 88859811120682653817520134) (lf 1080981571400237142) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328513094859710474) (lf 7896107278036934131756) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 108807751456828358694338600) (lf 7748299120674179547148) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244331) (lf 7748542339243313807416) (lf 3244331) (lf 3244331)))) (node (node (node (lf 5033517067) (lf 3424633) (lf 5033517067) (lf 5033517067)) (node (lf 130853629149326) (lf 1135017065582231568) (lf 130853629149326) (lf 130853629149326)) (node (lf 8929206034056095482002) (lf 1116994970222952506) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 8560027921910960783380) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981046450943836164) (lf 92362466721827) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524279136309) (lf 963856087936237596) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439179) (lf 1099000914021089292) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284712) (lf 7453286336677250744356) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 846763051944411276) (lf 107214598144054) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1663171) (lf 963862685006004264) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1004417078461595704) (lf 1925351) (lf 1925351)) (node (lf 1056881) (lf 1098969576328855590) (lf 1056881) (lf 1056881))) (node (node (lf 3825541159) (lf 85767007469584) (lf 3825541159) (lf 3825541159)) (node (lf 61028331806795) (lf 9150548925446248644652) (lf 61028331806795) (lf 61028331806795)) (node (lf 9150666052578913616040) (lf 6567788564747913576460) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391803) (lf 9002920938456868274236) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 9002956967253887303740) (lf 90117)) (node (lf 57728185999397) (lf 774711497837576208) (lf 57728185999397) (lf 57728185999397)) (node (lf 12322920481182758551566) (lf 95662612316206) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1958123) (lf 8560036924712169029644) (lf 1958123) (lf 1958123))) (node (node (lf 11476787339) (lf 3375485) (lf 11476787339) (lf 11476787339)) (node (lf 7583686701) (lf 136347495530512) (lf 7583686701) (lf 7583686701)) (node (lf 48933972369429) (lf 981894675969966152) (lf 48933972369429) (lf 48933972369429)) (node (lf 9224480056519836713138) (lf 9002758786880050085908) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312403) (lf 92369916100648) (lf 10537312403) (lf 10537312403)) (node (lf 1405189058262892584) (lf 9150512887853136592924) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 138003542139035) (lf 1004403881905946644) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153058410180968632) (lf 8560090981101837107236) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 270359) (lf 1116992774085738550) (lf 270359) (lf 270359)) (node (lf 5704851461) (lf 7822347321140702724136) (lf 5704851461) (lf 5704851461)) (node (lf 1925315) (lf 1099000916973879352) (lf 1925315) (lf 1925315)) (node (lf 2105593) (lf 9002812842170206535722) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1597575) (lf 3359055) (lf 936859779073704010) (lf 1597575)) (node (lf 58827831877675) (lf 819749693805658128) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465225) (lf 102259682132020) (lf 5436465225) (lf 5436465225)) (node (lf 138554573144292) (lf 7748461250260765179916) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 81000834017453136196747268) (lf 107213926793232) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 837769598262853778) (lf 1135043453861691408) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7852433429) (lf 954876376337989708) (lf 7852433429) (lf 7852433429)) (node (lf 9298276040563618513108) (lf 9002839851673342902292) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12282159239) (lf 900814494413422636) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 7822194198753371848744) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241820749) (lf 1004411579561197604) (lf 6241820749) (lf 6241820749)) (node (lf 9298289549712696230074) (lf 9002857874867945439268) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270353) (lf 981894683016511560) (lf 270353) (lf 270353)) (node (lf 113812943986823) (lf 9298239969427482083368) (lf 113812943986823) (lf 113812943986823)) (node (lf 2007269) (lf 1004417079669555274) (lf 2007269) (lf 2007269)) (node (lf 3326221) (lf 7674674294856513683506) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1351813) (lf 3473755) (lf 990907372917162066) (lf 1351813)) (node (lf 33538124898341) (lf 954858784151683088) (lf 33538124898341) (lf 33538124898341)) (node (lf 131955422773448) (lf 981897974504865844) (lf 131955422773448) (lf 131955422773448)) (node (lf 16040911023) (lf 7748542315054057996300) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 119857706909712) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286613) (lf 6862963500321660567580) (lf 33538930286613) (lf 33538930286613)) (node (lf 65426781003847) (lf 7896161339924160348238) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 990873288056700948) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698127515) (lf 900827139535339566) (lf 14698127515) (lf 14698127515)) (node (lf 33539064438813) (lf 9297942731852075089960) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135028616763703452) (lf 1004418176765280294) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664395965) (lf 8560235096289913225252) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 774711505958748292) (lf 1080977171206242382) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12101532535098593321030) (lf 1080958476085526572) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16577781927) (lf 127550328864831) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 945853784188928050) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 11208417415) (lf 11208417415)) (node (lf 12684992653) (lf 102259682131984) (lf 12684992653) (lf 12684992653)) (node (lf 133605361361107) (lf 927841584031563830) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679251) (lf 9003001976861882023948) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 927848736091652124) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 7379517370382741323804) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901717) (lf 1004393985764278284) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950812216) (lf 9002758795676143108132) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127537679366701088780) (lf 113262784528436) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1135011022429847708) (lf 7379535391378320605224) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 942181) (lf 1004411580500721714) (lf 942181) (lf 942181)) (node (lf 2056415) (lf 9002857875967457067046) (lf 2056415) (lf 2056415))) (node (node (lf 127005875314855) (lf 1135026965952036954) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053962173196812426) (lf 954857684640301100) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136904835915945) (lf 6567779557548658819084) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277107) (lf 9002947957855609290808) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 155655) (lf 3260741) (lf 8560280145480326545468) (lf 155655)) (node (lf 11342766245) (lf 837761893560287248) (lf 11342766245) (lf 11342766245)) (node (lf 114912858267791) (lf 837765193303277614) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943819) (lf 7674611223571009454092) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 3020234769) (lf 1117005965339246608) (lf 3020234769) (lf 3020234769)) (node (lf 7852433491) (lf 7896134315027861192776) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867061) (lf 9002776801278559600660) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14295408773) (lf 954870334661230632) (lf 14295408773) (lf 14295408773)) (node (lf 12416639145) (lf 9150539909450900865052) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675162) (lf 1004417076045676564) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332443) (lf 7748461263454904713252) (lf 8255332443) (lf 8255332443))) (node (node (lf 221199) (lf 107214866579514) (lf 221199) (lf 221199)) (node (lf 1459221260487163908) (lf 7896161319033439420456) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1597603) (lf 103359999107132) (lf 1597603) (lf 1597603)) (node (lf 3195139) (lf 846770194340085802) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3211601) (lf 9002956974950468698186) (lf 1335443)) (node (lf 96218878664843) (lf 927836086473162768) (lf 96218878664843) (lf 96218878664843)) (node (lf 5436465169) (lf 954873077803057204) (lf 5436465169) (lf 5436465169)) (node (lf 138554170441900) (lf 7674692288364302270476) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 85771370446980) (lf 100066497314832) (lf 85771370446980) (lf 85771370446980)) (node (lf 8929061901273685835922) (lf 6715371533333206204444) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470319253) (lf 1117005965339246668) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135041812513980628) (lf 7453376399873705295892) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12416376981) (lf 927848737165393964) (lf 12416376981) (lf 12416376981)) (node (lf 138001394393259) (lf 9150359772062875484200) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241755165) (lf 122606553071652) (lf 6241755165) (lf 6241755165)) (node (lf 14020102025499227619388) (lf 8560181053094384680996) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 417827) (lf 116553870311459) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 6862972516317008347180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 1044957722653294666) (lf 7449944167) (lf 7449944167)) (node (lf 3195157) (lf 7674692309255023198258) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3408225) (lf 9003002015344788996178) (lf 1105927)) (node (lf 3020201997) (lf 1135002771930857488) (lf 3020201997) (lf 3020201997)) (node (lf 1728595) (lf 981902372551442484) (lf 1728595) (lf 1728595)) (node (lf 7584211049) (lf 7748569336651822268428) (lf 7584211049) (lf 7584211049))) (node (node (lf 13892706439) (lf 136350381572112) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864341) (lf 7895981168451274506268) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 8043744303011894837332) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 9003056024455457079316) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698111115) (lf 963865988708352046) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810909) (lf 92364077432872) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827031) (lf 1099000915765919782) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 1098968476817227812) (lf 1056887) (lf 1056887))) (node (node (lf 1026915284114751620) (lf 963886874261880867) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127557309112518) (lf 819749695282135084) (lf 127557309112518) (lf 127557309112518)) (node (lf 66528037642341) (lf 1044957723861254236) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309861) (lf 1098976173398622258) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384581) (lf 3482023) (lf 1384581) (lf 1384581)) (node (lf 7449468971) (lf 1116994970222805008) (lf 7449468971) (lf 7449468971)) (node (lf 120410953375891) (lf 900822185156345914) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255332435) (lf 6789140490831622602772) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161436819) (lf 1080953531236483100) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 9297996768450533867548) (lf 135801968418983) (lf 135801968418983)) (node (lf 1794139) (lf 1004406080392364044) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 7748398213060121411620) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 103914386186381) (lf 131952334995508) (lf 103914386186381) (lf 103914386186381)) (node (lf 17248526521) (lf 900812289551695912) (lf 17248526521) (lf 17248526521)) (node (lf 942115) (lf 122607492595762) (lf 942115) (lf 942115)) (node (lf 1153058960071049438) (lf 8560199068592405823526) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 8486285992611741450374) (lf 1135039060579942512) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5167996941) (lf 1135001672419475500) (lf 5167996941) (lf 5167996941)) (node (lf 136905372803241) (lf 7674584201973245181964) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391797) (lf 1044936275599753272) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 9002920943954426413126) (lf 1106053)) (node (lf 12416524453) (lf 954855485616750608) (lf 12416524453) (lf 12416524453)) (node (lf 8781650092566125297862) (lf 1080959575597350958) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 9002776796880513089548) (lf 15772246187) (lf 15772246187))) (node (node (lf 42332338626571) (lf 3441023) (lf 42332338626571) (lf 42332338626571)) (node (lf 1369155862459154472) (lf 1135023662652096528) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 64327672078421) (lf 9298113886230101524552) (lf 64327672078421) (lf 64327672078421)) (node (lf 112434676557187077582389332) (lf 7674647256766074994708) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838659591) (lf 1116985077504344104) (lf 5838659591) (lf 5838659591)) (node (lf 2039993) (lf 9298140883638609985564) (lf 2039993) (lf 2039993)) (node (lf 6241869909) (lf 1044957719029415956) (lf 6241869909) (lf 6241869909)) (node (lf 16980599019) (lf 9002839860469435924516) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269903) (lf 981891933633462330) (lf 1269903) (lf 1269903)) (node (lf 56630151028807) (lf 9298113868637915480104) (lf 56630151028807) (lf 56630151028807)) (node (lf 860261) (lf 1099000917242314812) (lf 860261) (lf 860261)) (node (lf 3285391) (lf 936842186887659562) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 3277139) (lf 9003002010946742485066) (lf 1409392645)) (node (lf 8633913991695816810658) (lf 1116987273641295888) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7583965261) (lf 1135017065582231604) (lf 7583965261) (lf 7583965261)) (node (lf 7584210991) (lf 9002857861673805905932) (lf 7584210991) (lf 7584210991))) (node (node (lf 94568470126724) (lf 109962102112272) (lf 94568470126724) (lf 94568470126724)) (node (lf 64325255864371) (lf 7822176177757792567324) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364884) (lf 1135023662652096588) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147479) (lf 909808494495481876) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 1080958479508570156) (lf 1269787) (lf 1269787)) (node (lf 1126003273486450858) (lf 6862972514117985091624) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725718556701) (lf 1099000915631702052) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599029) (lf 909817290588504100) (lf 16980599029) (lf 16980599029))) (node (node (lf 1466531) (lf 119859854393420) (lf 1466531) (lf 1466531)) (node (lf 5436416071) (lf 7822203208151649861676) (lf 5436416071) (lf 5436416071)) (node (lf 6912794663) (lf 1004423677142073424) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 7453376416366379712562) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 9003056064037875679324) (lf 4765048839)) (node (lf 95119232770189) (lf 117653515960336) (lf 95119232770189) (lf 95119232770189)) (node (lf 50033618214931) (lf 1117024657037197364) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194321) (lf 9002947933666353479692) (lf 16175194321) (lf 16175194321))) (node (node (lf 5435957261) (lf 756694358065217564) (lf 5435957261) (lf 5435957261)) (node (lf 64324987297813) (lf 9297933718055750565916) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553853078) (lf 9298276022413756923988) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440164409) (lf 6936723459416915230756) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 15944730714125) (lf 1080959579020197934) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091067) (lf 981877083783725096) (lf 16980091067) (lf 16980091067)) (node (lf 5973352481) (lf 1004413778987139114) (lf 5973352481) (lf 5973352481)) (node (lf 974959) (lf 6936741474914936373286) (lf 974959) (lf 974959))) (node (node (lf 56628540153895) (lf 1117009268907638868) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979623499) (lf 837764093791649836) (lf 58829979623499) (lf 58829979623499)) (node (lf 108807751488355205487820872) (lf 6272559594774731063308) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309863) (lf 9002857885863061717048) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 963880277192015888) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 9298059835337991585850) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846332147) (lf 7674584206371291693076) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190509587) (lf 774711505823563816) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107986125593821334) (lf 9298059818845317169180) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 50033349713947) (lf 122604942458892) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956283577) (lf 6789203550022498926628) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506572181645) (lf 138551552344116) (lf 121506572181645) (lf 121506572181645)) (node (lf 2097340) (lf 9298059825442386935848) (lf 2097340) (lf 2097340)) (node (lf 1990885) (lf 1004406083345154104) (lf 1990885) (lf 1990885)) (node (lf 1056893) (lf 8560235097389424853030) (lf 1056893) (lf 1056893))) (node (node (lf 2751782949) (lf 774704900767711248) (lf 2751782949) (lf 2751782949)) (node (lf 6241755149) (lf 9150539918246993887276) (lf 6241755149) (lf 6241755149)) (node (lf 8855486620552901755048) (lf 8560027917512914272268) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211577) (lf 891816086218522684) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 945864779305205830) (lf 1597573)) (node (lf 1044936279962468516) (lf 1116985074618007568) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8781650092016033906830) (lf 9298239972726016966702) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980517093) (lf 7748434228663000907788) (lf 16980517093) (lf 16980517093))) (node (node (lf 42334217805837) (lf 107212852920336) (lf 42334217805837) (lf 42334217805837)) (node (lf 92487031301390908245950482) (lf 1135024762163740688) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610133) (lf 9150566955237920948296) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641320661) (lf 9002812830075578630164) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1499287) (lf 783720904101576748) (lf 1499287) (lf 1499287)) (node (lf 94902964506261946789871642) (lf 6862963506918730334248) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398294605) (lf 1004396186398179364) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846315707) (lf 7748479277853414228004) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826959) (lf 109964249628744) (lf 1826959) (lf 1826959)) (node (lf 12027736550504854519879) (lf 9298122875837170237480) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 827429) (lf 122608834773062) (lf 827429) (lf 827429)) (node (lf 3457287) (lf 1098971775352111146) (lf 3457287) (lf 3457287)))) (node (node (node (lf 172037) (lf 3490135) (lf 1098992666073038928) (lf 172037)) (node (lf 1417261) (lf 837765192095219728) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 131948912148532) (lf 7583965201) (lf 7583965201)) (node (lf 16175194343) (lf 891789697939456012) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154255887) (lf 113260637044752) (lf 3154255887) (lf 3154255887)) (node (lf 29140480991253) (lf 9297915703657241051164) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 1135026961187029068) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 9002947938064399990804) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107389979) (lf 95668450787374) (lf 6107389979) (lf 6107389979)) (node (lf 1548349) (lf 7822203205952626606120) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 1004406082137194534) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050845) (lf 8117504231320823922724) (lf 17249050845) (lf 17249050845))) (node (node (lf 88255274378863047984037892) (lf 138551552344140) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745223) (lf 9297942734051098345516) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 1004423677276291154) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 9002902918560800620594) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1368199) (lf 3309923) (lf 1368199) (lf 1368199)) (node (lf 11611234445) (lf 100060658843664) (lf 11611234445) (lf 11611234445)) (node (lf 12470512453668838203410) (lf 900819986133090358) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 17248952529) (lf 990868890010189836) (lf 17248952529) (lf 17248952529))) (node (node (lf 5570207763) (lf 107212853116956) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796951) (lf 900805692213329948) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973401673) (lf 122607492390962) (lf 5973401673) (lf 5973401673)) (node (lf 70926621024345) (lf 7748380198661611896868) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 51129237020685) (lf 107214597963828) (lf 51129237020685) (lf 51129237020685)) (node (lf 12684992669) (lf 7379517376979811090472) (lf 12684992669) (lf 12684992669)) (node (lf 1585337443753263136) (lf 1004423674591936554) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 2105583) (lf 8560118003799113007142) (lf 2105583) (lf 2105583))) (node (node (lf 100617059377319) (lf 1117010368419266646) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328519691929477130) (lf 8855337969871575646252) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 108807751488355205487591464) (lf 666609716570521612) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309867) (lf 909828285704781880) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 130853629116558) (lf 113254932774928) (lf 130853629116558) (lf 130853629116558)) (node (lf 1744981) (lf 9298140900131284402234) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 9002749779680795328532) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981059645553156114) (lf 92369915904040) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 66524279136297) (lf 981870486714155036) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139091) (lf 1004392886789505044) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302812360888) (lf 7674647265562168016932) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 990878240020267148) (lf 954870335600754742) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1728707) (lf 981877083783921704) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1004418177973239864) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 8560280133385698639910) (lf 17249050873) (lf 17249050873))) (node (node (lf 7046766631) (lf 954848888546885648) (lf 7046766631) (lf 7046766631)) (node (lf 44535523139599) (lf 9298140892434703007788) (lf 44535523139599) (lf 44535523139599)) (node (lf 1925227) (lf 7453232280287582666764) (lf 1925227) (lf 1925227)) (node (lf 3440955) (lf 936852082492309564) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 990895278289256508) (lf 155653)) (node (lf 7046897705) (lf 783718697226534928) (lf 7046897705) (lf 7046897705)) (node (lf 12322920481182758518798) (lf 1080959575597154350) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2056427) (lf 6567806579146423091212) (lf 2056427) (lf 2056427))) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 3154452497) (lf 138546787221520) (lf 3154452497) (lf 3154452497)) (node (lf 6241820755) (lf 1080973869248512072) (lf 6241820755) (lf 6241820755)) (node (lf 2007157) (lf 6567806583544469602324) (lf 2007157) (lf 2007157))) (node (node (lf 14295408787) (lf 107213658619944) (lf 14295408787) (lf 14295408787)) (node (lf 12416639145) (lf 7896161312436369653788) (lf 12416639145) (lf 12416639145)) (node (lf 138003407855771) (lf 1004406080929234964) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056315) (lf 9002812838871671652388) (lf 2056315) (lf 2056315))) (node (node (lf 270351) (lf 1116999922186387510) (lf 270351) (lf 270351)) (node (lf 1459221260487196744) (lf 8855364989270316662824) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 1925283) (lf 1004411581171810364) (lf 1925283) (lf 1925283)) (node (lf 2105585) (lf 7305739408983605051434) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1204363) (lf 3408207) (lf 8117504252211544850506) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 837764092583575568) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843434569) (lf 1116994970222805044) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135039063198040236) (lf 828739303156154380) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 81000834017453136398098436) (lf 95668450738192) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1089973376620322978) (lf 6346436651858344083484) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762974726248130400632852) (lf 963883575726948428) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982863588) (lf 7674692292762348781588) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429642887) (lf 900827139401121836) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 7895981175048344272936) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369941) (lf 1004413778584485924) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 7453376408669798318116) (lf 2072701) (lf 2072701))) (node (node (lf 303139) (lf 1117002671837872200) (lf 303139) (lf 303139)) (node (lf 127008023060679) (lf 9298275998224501112872) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876133) (lf 1004418179181199434) (lf 1876133) (lf 1876133)) (node (lf 3440913) (lf 7748461271151486107698) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 1044950569250914386) (lf 10000375941)) (node (lf 24741897609229) (lf 963865983540641808) (lf 24741897609229) (lf 24741897609229)) (node (lf 16107839694) (lf 1080977167783411764) (lf 16107839694) (lf 16107839694)) (node (lf 16040714415) (lf 909804096448970764) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 119859854393360) (lf 11745222795) (lf 11745222795)) (node (lf 64325524332597) (lf 7379472334386467536924) (lf 64325524332597) (lf 64325524332597)) (node (lf 12618104419557713788950) (lf 9150539936938691559502) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577781975) (lf 1044916484390453268) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 95668450983982) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 819747494782468136) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553297944732) (lf 122606687289382) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980353213) (lf 9002956954059747770404) (lf 16980353213) (lf 16980353213))) (node (node (lf 1026915284316102818) (lf 1080977173353726030) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 14027399367) (lf 1116987273641361452) (lf 14027399367) (lf 14027399367)) (node (lf 15503777959) (lf 127558314950744) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 9002956961756329164850) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 13356032135) (lf 13356032135)) (node (lf 846771849111306380) (lf 954865381221548048) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120410819158163) (lf 963870381587398710) (lf 120410819158163) (lf 120410819158163)) (node (lf 7852679219) (lf 6125057704176870785044) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 954870333855924252) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 819740899189112860) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426865737) (lf 1004396184787566604) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643491687329514818043960) (lf 6567806592340562624548) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 85837127663781805736280084) (lf 116561319460916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 837761894768394280) (lf 516155) (lf 516155)) (node (lf 876647) (lf 1004413779524010034) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 8560181054193896308774) (lf 2023663) (lf 2023663))) (node (node (lf 100617059360903) (lf 1117024659922944112) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 981879282807177260) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803301) (lf 6936714439023520940044) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309875) (lf 945857082723811384) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 286727) (lf 3293509) (lf 9003056046445689634876) (lf 286727)) (node (lf 12416524455) (lf 900812289282998288) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967695) (lf 8855337970971087274030) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943787) (lf 7748398199865981878284) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583670313) (lf 963886874261880848) (lf 7583670313) (lf 7583670313)) (node (lf 5704933397) (lf 9298086864632337252424) (lf 5704933397) (lf 5704933397)) (node (lf 66528306044981) (lf 6789203541226405904404) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 954848892909928580) (lf 963877533915988008) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622839) (lf 9298113862040845713436) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 1004418175557320724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255266875) (lf 828752497295687716) (lf 8255266875) (lf 8255266875))) (node (node (lf 188431) (lf 927848738104918074) (lf 188431) (lf 188431)) (node (lf 1459221260487196676) (lf 8043735271623384268840) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 8929278100447367282850) (lf 122608163684412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 891806190613872682) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3162451) (lf 990902974870650954) (lf 1597587)) (node (lf 129204361732267) (lf 954857684640038928) (lf 129204361732267) (lf 129204361732267)) (node (lf 62127843434513) (lf 963880277192015924) (lf 62127843434513) (lf 62127843434513)) (node (lf 138554573095084) (lf 7748479264659274694668) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 94567463469188) (lf 107214597963792) (lf 94567463469188) (lf 94567463469188)) (node (lf 33538930286643) (lf 6862945485923151052828) (lf 33538930286643) (lf 33538930286643)) (node (lf 134705007206549) (lf 963886874261880908) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135043461982748884) (lf 891794095985967124) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1515671) (lf 954870334929666092) (lf 1515671) (lf 1515671)) (node (lf 138001394393243) (lf 9297933724652820332584) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369885) (lf 1004423674189283364) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658288700) (lf 9002902910864219226148) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1351843) (lf 116561319460940) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 7379481350381815316524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986815079) (lf 1099000918181838922) (lf 7986815079) (lf 7986815079)) (node (lf 3277077) (lf 846774592386596914) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3440993) (lf 1044956066809086040) (lf 4764852231)) (node (lf 4094009357) (lf 109955995041808) (lf 4094009357) (lf 4094009357)) (node (lf 50033618231379) (lf 1080981565829988404) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584161873) (lf 936825694213242892) (lf 7584161873) (lf 7584161873))) (node (node (lf 13892968591) (lf 136352529055760) (lf 13892968591) (lf 13892968591)) (node (lf 33538661720085) (lf 8043555121041219354652) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553951430) (lf 9150548947436481200212) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2039929) (lf 6272640672762163413028) (lf 2039929) (lf 2039929))) (node (node (lf 14698373275) (lf 963877534318641198) (lf 14698373275) (lf 14698373275)) (node (lf 68723570745373) (lf 927833887449972776) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827023) (lf 1004400584847409194) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 8560280132286187012132) (lf 1007735) (lf 1007735))) (node (node (lf 1368103) (lf 963886881576763476) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8855256905078282829868) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 1099000919389798492) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326245) (lf 9003001997752602951730) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1646725) (lf 3178869) (lf 1646725) (lf 1646725)) (node (lf 96218744414351) (lf 109956263641104) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092909203) (lf 7822320309438543102010) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255332403) (lf 6936714443421567451156) (lf 8255332403) (lf 8255332403))) (node (node (lf 7748434236364146507923) (lf 1080971123422527516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 828762948696850582) (lf 900805692481929244) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 51133398278219) (lf 1004411577950584844) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554745) (lf 765702102512386084) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121506572230797) (lf 131954482479156) (lf 121506572230797) (lf 121506572230797)) (node (lf 1540280) (lf 7822320299542938452008) (lf 1540280) (lf 1540280)) (node (lf 13060808272824844976162) (lf 1004423675128807474) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 2105473) (lf 936839987864404006) (lf 2105473) (lf 2105473))) (node (node (lf 8486322021408760414342) (lf 1135043456478969976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132458688525) (lf 8855364991469339918380) (lf 51132458688525) (lf 51132458688525)) (node (lf 132506789159081) (lf 7748371178268217606156) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359031) (lf 1098979471933505592) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 936857580050448454) (lf 1138821)) (node (lf 128105521160357) (lf 963862685005709328) (lf 128105521160357) (lf 128105521160357)) (node (lf 8191291231262545068174) (lf 1135002771931103278) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980517099) (lf 6789203536828359393292) (lf 16980517099) (lf 16980517099))) (node (node (lf 24740957921293) (lf 3506559) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 981902372551442448) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 8043744296414825070664) (lf 51133264076821) (lf 51133264076821)) (node (lf 112434528969722038816768052) (lf 7748434233061047418900) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5838921751) (lf 1116999921246863400) (lf 5838921751) (lf 5838921751)) (node (lf 16711622825) (lf 6420241649148895789096) (lf 16711622825) (lf 16711622825)) (node (lf 6241869901) (lf 1099000914557960212) (lf 6241869901) (lf 6241869901)) (node (lf 16980599003) (lf 7305757420083579682852) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826971) (lf 1080966176089964602) (lf 1826971) (lf 1826971)) (node (lf 43435608825863) (lf 8043744278822639026216) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047258149) (lf 1004413780866187334) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 945849386142416938) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 9002956978249003581520) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 1135001672419213328) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436448785) (lf 116553870311476) (lf 5436448785) (lf 5436448785)) (node (lf 7449927759) (lf 7453376395475658784780) (lf 7449927759) (lf 7449927759))) (node (node (lf 1171471) (lf 109964249595920) (lf 1171471) (lf 1171471)) (node (lf 33538661834789) (lf 8043537106642709839900) (lf 33538661834789) (lf 33538661834789)) (node (lf 134154714497172) (lf 981902372551442508) (lf 134154714497172) (lf 134154714497172)) (node (lf 8121147447) (lf 9002920916466635718676) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959660571) (lf 1116987276527599660) (lf 3959660571) (lf 3959660571)) (node (lf 1126003273486450842) (lf 7379481348182792060968) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725718491165) (lf 1004396186532397094) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599005) (lf 8560199067492894195748) (lf 16980599005) (lf 16980599005))) (node (node (lf 1351717) (lf 131954482479180) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 7895990184446622285868) (lf 5973286983) (lf 5973286983)) (node (lf 16040927463) (lf 1044957723055947856) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 7748524321546269409330) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9666409167489918418951) (lf 3539297) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 11611234469) (lf 131948911951888) (lf 11611234469) (lf 11611234469)) (node (lf 12470512453668972429395) (lf 1135043453861691444) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 132507192074449) (lf 945832893468000268) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10035389081661512728588) (lf 878294296783290396) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 93091568025198314593337380) (lf 7379481341585722294300) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 122605479125012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077785) (lf 7305658340891777351716) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 18143888187405) (lf 1116988376039227438) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399599773) (lf 1080956277062271016) (lf 103916399599773) (lf 103916399599773)) (node (lf 1585337443753328720) (lf 1004418177033715754) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 14093889000144529899582) (lf 8560054953404329705510) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 88859811120685952419553314) (lf 1135023667417153620) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 58829979639883) (lf 8855274919476792344620) (lf 58829979639883) (lf 58829979639883)) (node (lf 108807751488355205487820840) (lf 7305577262904345001996) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424553) (lf 7453376419664914595896) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2885787659) (lf 3375481) (lf 2885787659) (lf 2885787659)) (node (lf 96218677297294) (lf 1080973869248479248) (lf 96218677297294) (lf 96218677297294)) (node (lf 8929188018558074372242) (lf 981886979388571706) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 7748371182666264117268) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004465157) (lf 878296496611885096) (lf 29139004465157) (lf 29139004465157)) (node (lf 1515577) (lf 927827290380402716) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191374874) (lf 1004423672578670604) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 136905641238713) (lf 6936777502612443775012) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121508719730837) (lf 878304194132918326) (lf 121508719730837) (lf 121508719730837)) (node (lf 2097336) (lf 927833887450169384) (lf 2097336) (lf 2097336)) (node (lf 1876163) (lf 1004411580903374904) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 990883183661350950) (lf 8658034801) (lf 8658034801))) (node (node (lf 31338833174565) (lf 783712100156669968) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 9298113870836938735660) (lf 1695823) (lf 1695823)) (node (lf 9150634525732254580904) (lf 9002749775282748817420) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3277113) (lf 7748542341442337062972) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 990900775847395398) (lf 1138823)) (node (lf 1400875) (lf 1134999473395925008) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 900819985864507444) (lf 1712209) (lf 1712209)) (node (lf 16175112365) (lf 8117369110137863028748) (lf 16175112365) (lf 16175112365))) (node (node (lf 81000833945388945089052676) (lf 92369915805712) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 92487031319405306755432466) (lf 1135026961187029008) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852499029) (lf 9150666034429723279432) (lf 7852499029) (lf 7852499029)) (node (lf 139104933028069) (lf 6936804515414115024916) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1761431) (lf 878297596391964716) (lf 1761431) (lf 1761431)) (node (lf 94905178124558541550665770) (lf 7379472340983537303592) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605909) (lf 1004400584444756004) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250203) (lf 846766895805202468) (lf 16846250203) (lf 16846250203))) (node (node (lf 122056126677134) (lf 954873085252239432) (lf 122056126677134) (lf 122056126677134)) (node (lf 12027736546106405347334) (lf 8855419032465845207080) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1908965) (lf 1004423676470984774) (lf 1908965) (lf 1908965)) (node (lf 3178765) (lf 6936804531906789441586) (lf 3178765) (lf 3178765)))) (node (node (node (lf 303109) (lf 3277145) (lf 8560280156475442823248) (lf 303109)) (node (lf 3020251173) (lf 900815587817930768) (lf 3020251173) (lf 3020251173)) (node (lf 101553901283135817486237712) (lf 136347495530548) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194319) (lf 8117459182130410602508) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301739535) (lf 113262784528400) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412517) (lf 6420241642551826022428) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587207) (lf 1117024657037197388) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130775) (lf 945837291514511380) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361555) (lf 107214061076526) (lf 10537361555) (lf 10537361555)) (node (lf 33539064504365) (lf 7895990182247599030312) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053717661) (lf 1004411579695415334) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050813) (lf 8560226089090658467876) (lf 17249050813) (lf 17249050813))) (node (node (lf 88255274414891845003001860) (lf 954876383787122766) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973352521) (lf 900814488306352172) (lf 5973352521) (lf 5973352521)) (node (lf 16040911047) (lf 1044957723190165586) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 7748542335944778924082) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1630343) (lf 3342691) (lf 1630343) (lf 1630343)) (node (lf 103915460010125) (lf 954863182198259728) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410953392339) (lf 7822320307239519846454) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731804368) (lf 1044912086343942156) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5570453523) (lf 878301993364799516) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 85767007666204) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901719) (lf 122608834625599) (lf 8120901719) (lf 8120901719)) (node (lf 66527500640313) (lf 747687704002871332) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51131384569877) (lf 107214866432052) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091053) (lf 819747496258879528) (lf 16980091053) (lf 16980091053)) (node (lf 1585337443484827680) (lf 1044957720505810986) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 2105567) (lf 846767995316830246) (lf 2105567) (lf 2105567))) (node (node (lf 96218610196615) (lf 1135024766928781398) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173398212802) (lf 9150485875051465343020) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 108807751488355205353373736) (lf 9002677717688710758412) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326251) (lf 936849883469054008) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10403029131) (lf 3506553) (lf 10403029131) (lf 10403029131)) (node (lf 1071952929991475342) (lf 116553870311440) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 51133264076883) (lf 927851479636213832) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315731) (lf 747678907909849108) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981059645083369476) (lf 878301994170105896) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279119913) (lf 1080949679992700956) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733439131) (lf 1004393986301149204) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284664) (lf 7748434241857140441124) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 990895282651873428) (lf 963877534855512118) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5704884297) (lf 1080956277062467624) (lf 5704884297) (lf 5704884297)) (node (lf 1892547) (lf 122607895248952) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 9003001991155533185062) (lf 17249050865) (lf 17249050865))) (node (node (lf 57728185999399) (lf 963856087935844368) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028331806791) (lf 9150666019036560490540) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449960523) (lf 7674593209172499939340) (lf 7449960523) (lf 7449960523)) (node (lf 3506491) (lf 9002947960054632546364) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 1044938474623008828) (lf 286725)) (node (lf 10920940896786378440740) (lf 92362466721808) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 114912858300615) (lf 1116988373152989230) (lf 114912858300615) (lf 114912858300615)) (node (lf 1925323) (lf 6936741460621285212172) (lf 1925323) (lf 1925323))) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 7583686697) (lf 963883575726948368) (lf 7583686697) (lf 7583686697)) (node (lf 64327672045651) (lf 1117002666804346952) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306159669) (lf 7305676346494193844244) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10537312389) (lf 927833893154439208) (lf 10537312389) (lf 10537312389)) (node (lf 1515703) (lf 8043735265026314502172) (lf 1515703) (lf 1515703)) (node (lf 9224371956933029675210) (lf 1004411578487455764) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 6936804524210208047140) (lf 8389615707) (lf 8389615707))) (node (node (lf 516129) (lf 1135014320695902262) (lf 516129) (lf 516129)) (node (lf 1459212463857270788) (lf 9150512894450206359592) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1990851) (lf 1004413780195098684) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 7748461266753439596586) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3457359) (lf 945866978328461386) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 900814488306286608) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523123217) (lf 109956263641140) (lf 44535523123217) (lf 44535523123217)) (node (lf 131957100675244) (lf 7305757406889440149516) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 95118293049477) (lf 10939170832) (lf 95118293049477) (lf 95118293049477)) (node (lf 1089971177395601554) (lf 6420223628153316507676) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134705007206611) (lf 981897974504865868) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982863572) (lf 846758099712180244) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14429905047) (lf 94568939356204) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393267) (lf 8043555127638289121320) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241820701) (lf 1004417077119418404) (lf 6241820701) (lf 6241820701)) (node (lf 68727329235005) (lf 7748524313849688014884) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 319523) (lf 113260637044812) (lf 319523) (lf 319523)) (node (lf 8486466157489772093634) (lf 783720896652492844) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443547813) (lf 122609103208522) (lf 16443547813) (lf 16443547813)) (node (lf 3457297) (lf 828760193877082162) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 1098993765584666706) (lf 11074117765)) (node (lf 33538124898317) (lf 1080959575597105168) (lf 33538124898317) (lf 33538124898317)) (node (lf 131955422773448) (lf 1117005965339246644) (lf 131955422773448) (lf 131955422773448)) (node (lf 8855513644349823500462) (lf 8117477196528920117260) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 131952334995472) (lf 13892706443) (lf 13892706443)) (node (lf 31339638464533) (lf 774704902915325980) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713690646) (lf 8043744299713359953998) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16577781943) (lf 1098959680724205588) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 107214061273134) (lf 14698111123) (lf 14698111123)) (node (lf 33538661785629) (lf 837761893560385576) (lf 33538661785629) (lf 33538661785629)) (node (lf 138553297895580) (lf 1004423674323501094) (lf 138553297895580) (lf 138553297895580)) (node (lf 9445872513900345000124) (lf 990882084149723172) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8412490009117514285188) (lf 1117005970372755534) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012103) (lf 1135001672419278892) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 134148203937855) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 990889780731117618) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384583) (lf 3285391) (lf 1384583) (lf 1384583)) (node (lf 1433647) (lf 963872580610506768) (lf 1433647) (lf 1433647)) (node (lf 133604958691475) (lf 1080963973643862070) (lf 133604958691475) (lf 133604958691475)) (node (lf 7986896979) (lf 6272631656766815633428) (lf 7986896979) (lf 7986896979))) (node (node (lf 12013723795) (lf 963877533110681628) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 7379535384781250838556) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 1004400582834143244) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445145505848) (lf 6936741473815424745508) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736280076) (lf 117660831105076) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 8855274917277769089064) (lf 516151) (lf 516151)) (node (lf 942183) (lf 1004417078058942514) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 7674755353052736733222) (lf 2023647) (lf 2023647))) (node (node (lf 6715398561535624495238) (lf 1117024662070427760) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436448843) (lf 1080958476085723180) (lf 5436448843) (lf 5436448843)) (node (lf 132506789388489) (lf 7305649320498383061004) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326259) (lf 8117513249515194957880) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 7674755370644922777670) (lf 155659)) (node (lf 128105521160359) (lf 92364077334544) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405532717255) (lf 9298059828740921819182) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250187) (lf 765688908372852748) (lf 16846250187) (lf 16846250187))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 7583670289) (lf 1080980466318344208) (lf 7583670289) (lf 7583670289)) (node (lf 64327135158293) (lf 7896161336625625464904) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 6936777493816350752788) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237015) (lf 981891932425502760) (lf 1237015) (lf 1237015)) (node (lf 1515689) (lf 8043744272225569259548) (lf 1515689) (lf 1515689)) (node (lf 9224371956382669815962) (lf 122605479329812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 8117396144929766834212) (lf 8255135803) (lf 8255135803))) (node (node (lf 10551816850932691550222) (lf 954870335869190202) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1630279) (lf 8855392010868080934952) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1004423675799896124) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 9002902914162754109482) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3195219) (lf 1044946171204403274) (lf 7158066364012550996100)) (node (lf 102815948431499) (lf 963864884028997648) (lf 102815948431499) (lf 102815948431499)) (node (lf 5436448841) (lf 1080973869248479284) (lf 5436448841) (lf 5436448841)) (node (lf 1957999) (lf 846753701665669132) (lf 1957999) (lf 1957999))) (node (node (lf 94568470126730) (lf 102265520603152) (lf 94568470126730) (lf 94568470126730)) (node (lf 31339638579237) (lf 7379454319987958022172) (lf 31339638579237) (lf 31339638579237)) (node (lf 134155184283858) (lf 981901273039798348) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023543) (lf 9002902902068126203924) (lf 2023543) (lf 2023543))) (node (node (lf 1515669) (lf 963877534184423468) (lf 1515669) (lf 1515669)) (node (lf 102816351084699) (lf 783718697629237288) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718556749) (lf 1044925280483270692) (lf 68725718556749) (lf 68725718556749)) (node (lf 14020102025499227422780) (lf 7674755351953225105444) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1368227) (lf 117653516156963) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 783720898263105580) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274567) (lf 1004418179583852624) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 8560136024794692288562) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617434119) (lf 3473761) (lf 1098999263142838360) (lf 2617434119)) (node (lf 33538124849165) (lf 5100699664) (lf 33538124849165) (lf 33538124849165)) (node (lf 47834460741651) (lf 1117010363385823284) (lf 47834460741651) (lf 47834460741651)) (node (lf 13577380161132323209296) (lf 8117504218126684389388) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 927837190347636870) (lf 138549404860432) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 64325524299813) (lf 8855211860285916020764) (lf 64325524299813) (lf 64325524299813)) (node (lf 999917328870719638) (lf 9298122900026426048596) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528440393833) (lf 6567788577942053109796) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8043618171440365453450) (lf 981880387217866798) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107373) (lf 954855485616848936) (lf 12685107373) (lf 12685107373)) (node (lf 6241853521) (lf 1004406082405629994) (lf 6241853521) (lf 6241853521)) (node (lf 1007727) (lf 9003001990056021557284) (lf 1007727) (lf 1007727))) (node (node (lf 30239724216359) (lf 981901280086278228) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081294923) (lf 9297978762848117375020) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642281) (lf 1099005867393450088) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 9003056040948131495986) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646761) (lf 3277173) (lf 1646761) (lf 1646761)) (node (lf 131403384971431) (lf 927851479636181008) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361344659) (lf 8855337977568157040698) (lf 133605361344659) (lf 133605361344659)) (node (lf 7718199347) (lf 7305649324896429572116) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 1116999920441557020) (lf 1220629) (lf 1220629)) (node (lf 1107986675685277846) (lf 8855337961075482624028) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 67626206978131) (lf 1004413776973873164) (lf 67626206978131) (lf 67626206978131)) (node (lf 136905775456441) (lf 8560054952304818077732) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121508719730843) (lf 136350381572148) (lf 121508719730843) (lf 121508719730843)) (node (lf 17181409464) (lf 8855337967672552390696) (lf 17181409464) (lf 17181409464)) (node (lf 1892581) (lf 1044957721042681906) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 8560226090190170095654) (lf 8658067577) (lf 8658067577))) (node (node (lf 8486322024707295297670) (lf 1135043458626453624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241787981) (lf 8043735273822407524396) (lf 6241787981) (lf 6241787981)) (node (lf 9150666052579048063176) (lf 738667310608580620) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424567) (lf 9003056044246666379320) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 8117504250012521594950) (lf 1204357)) (node (lf 15637749925) (lf 981877083783626768) (lf 15637749925) (lf 15637749925)) (node (lf 8781650092566125297806) (lf 9298140893534214635566) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175161517) (lf 6936777489418304241676) (lf 16175161517) (lf 16175161517))) (node (node (lf 42333143965709) (lf 13086851107) (lf 42333143965709) (lf 42333143965709)) (node (lf 32439284441139) (lf 1080981565829988368) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852466261) (lf 9150548940839411433544) (lf 7852466261) (lf 7852466261)) (node (lf 112434676543674628493180980) (lf 801722103438393364) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1237139) (lf 1134999476013858856) (lf 1237139) (lf 1237139)) (node (lf 1531963) (lf 774711498374479912) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 747687702325149732) (lf 8389369947) (lf 8389369947)) (node (lf 16980598971) (lf 7453331372673524531236) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237135) (lf 1080971125435793466) (lf 1237135) (lf 1237135)) (node (lf 47833655336967) (lf 8855401018067335692328) (lf 47833655336967) (lf 47833655336967)) (node (lf 958565) (lf 1004417079401119814) (lf 958565) (lf 958565)) (node (lf 3318163) (lf 9002956957358282653738) (lf 3318163) (lf 3318163)))) (node (node (node (lf 106501) (lf 3408215) (lf 990906273405534288) (lf 106501)) (node (lf 8633913990596238000266) (lf 95661001654288) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7583965257) (lf 117653516156980) (lf 7583965257) (lf 7583965257)) (node (lf 7449731119) (lf 7674737324360576057356) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973579) (lf 10939367440) (lf 1140973579) (lf 1140973579)) (node (lf 33538661834773) (lf 8855193845887406506012) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098999269653364884) (lf 1080983764853276748) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986667575) (lf 936830092259754004) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 1116999921515298860) (lf 6107144219) (lf 6107144219)) (node (lf 1126003273486385306) (lf 783718699239850024) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 139103053766869) (lf 1004400584578973734) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980598973) (lf 9002920925262728740900) (lf 16980598973) (lf 16980598973))) (node (node (lf 29140078370853) (lf 136352529055820) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047028807) (lf 8855220876281263800364) (lf 7047028807) (lf 7047028807)) (node (lf 16577798375) (lf 1099000918584492112) (lf 16577798375) (lf 16577798375)) (node (lf 3440925) (lf 891810588660383794) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1171591) (lf 3162467) (lf 1171591) (lf 1171591)) (node (lf 103915460059277) (lf 136347495333904) (lf 103915460059277) (lf 103915460059277)) (node (lf 12470404365078758055954) (lf 7379535399074901999670) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 17248952553) (lf 8117513225325939146764) (lf 17248952553) (lf 17248952553))) (node (node (lf 1204243) (lf 783715955829489692) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 783712102170083356) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 122606552866852) (lf 5973401685) (lf 5973401685)) (node (lf 66528306077753) (lf 7453232293481722200100) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51129505521685) (lf 1116999921649516590) (lf 51129505521685) (lf 51129505521685)) (node (lf 139100906021037) (lf 1116985074618105896) (lf 139100906021037) (lf 139100906021037)) (node (lf 1585317652275527712) (lf 93464394457130) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 2105595) (lf 6789203551122010554406) (lf 2105595) (lf 2105595))) (node (node (lf 88859811084653856798556166) (lf 981902379597906006) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175256455500821782538) (lf 900814488574951468) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 108807456308923179341512744) (lf 7674512144379207122956) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162411) (lf 891813887195267128) (lf 3162411) (lf 3162411)))) (node (node (node (lf 5033271307) (lf 3408249) (lf 5033271307) (lf 5033271307)) (node (lf 130853629149350) (lf 1117002666804314128) (lf 130853629149350) (lf 130853629149350)) (node (lf 8929206032956583854226) (lf 1080966172667117626) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662515) (lf 738671708655091732) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 783718705078321192) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813353) (lf 954848888547278876) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696388745191309338) (lf 1044957718492545036) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 141303956185273) (lf 7305712384087305895972) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121508719730829) (lf 900827140072210486) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630403) (lf 954855485617045544) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 1004413779926663224) (lf 1876131) (lf 1876131)) (node (lf 1056889) (lf 1044926379995103270) (lf 1056889) (lf 1056889))) (node (node (lf 57727112241189) (lf 900805692213133328) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523139655) (lf 8855401020266358947884) (lf 44535523139655) (lf 44535523139655)) (node (lf 9150666052579047833768) (lf 6272640659568023879692) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3359035) (lf 909830484728037436) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1044943972181147718) (lf 1204359)) (node (lf 32438747504683) (lf 783720896249823248) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465229) (lf 1116992771199516724) (lf 5436465229) (lf 5436465229)) (node (lf 16980517037) (lf 7305739392490930634764) (lf 16980517037) (lf 16980517037))) (node (node (lf 81000834017446539126980612) (lf 107213658325008) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92487031319406406267060242) (lf 1117024657037197328) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 6241820693) (lf 9298239987019668127816) (lf 6241820693) (lf 6241820693)) (node (lf 139104933028053) (lf 7674674278363839266836) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282159251) (lf 107213926858796) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 774711499985092648) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 1004403882979688484) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250171) (lf 8117414159328276348964) (lf 16846250171) (lf 16846250171))) (node (node (lf 2214830097) (lf 963880277192015907) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504451858438) (lf 9298140890235679752232) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16443580645) (lf 1044957722384859206) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 7305739413381651562546) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3359067) (lf 9003002014245277368400) (lf 1155205)) (node (lf 4094009387) (lf 95662612267024) (lf 4094009387) (lf 4094009387)) (node (lf 132505178595529) (lf 138546787221556) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194287) (lf 9002902897670079692812) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723147) (lf 116561319460880) (lf 5301723147) (lf 5301723147)) (node (lf 64324987412501) (lf 774704901304713244) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106587159) (lf 1135039055815114828) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130743) (lf 8117513229723985657876) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361547) (lf 819750800632234030) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504349) (lf 8855220874082240544808) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553297944788) (lf 1004413778718703654) (lf 138553297944788) (lf 138553297944788)) (node (lf 16980549853) (lf 9002947946860493013028) (lf 16980549853) (lf 16980549853))) (node (node (lf 88255274414894044026257412) (lf 963883583041880142) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047094345) (lf 94563100688428) (lf 7047094345) (lf 7047094345)) (node (lf 16040911015) (lf 1099000918718709842) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 8117477217419641045042) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 11208351879) (lf 11208351879)) (node (lf 12684992677) (lf 1080963973643681808) (lf 12684992677) (lf 12684992677)) (node (lf 133605092925651) (lf 8855337975369133785142) (lf 133605092925651) (lf 133605092925651)) (node (lf 1990771) (lf 1098955282677694476) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 878304192388087836) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 954848888547082268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882121) (lf 1004384090159480844) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950943320) (lf 8117315080136474017828) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 51131384569869) (lf 109964249595956) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091037) (lf 8855256902879259574312) (lf 16980091037) (lf 16980091037)) (node (lf 843877) (lf 1099000916034355242) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 8117414160427787976742) (lf 2056439) (lf 2056439))) (node (node (lf 127005338443943) (lf 1080983770423492698) (lf 127005338443943) (lf 127005338443943)) (node (lf 981897982089117834) (lf 9298059827641410191404) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803303) (lf 6125057699778824273932) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211569) (lf 8117504242315940200504) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 3154485289) (lf 117653516156944) (lf 3154485289) (lf 3154485289)) (node (lf 5973385299) (lf 954873077803089992) (lf 5973385299) (lf 5973385299)) (node (lf 16846315699) (lf 8117315071340380995604) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840616371454885892) (lf 837761900606865448) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1405154423445291048) (lf 1116978477548535836) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 138003542139083) (lf 1004396185324437524) (lf 138003542139083) (lf 138003542139083)) (node (lf 1121531563521933496) (lf 801730899531415588) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 990895282651873420) (lf 1080963977066709046) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5167980549) (lf 1116985074618302504) (lf 5167980549) (lf 5167980549)) (node (lf 1892515) (lf 1004423675531460664) (lf 1892515) (lf 1892515)) (node (lf 2105597) (lf 9003056034351061729318) (lf 2105597) (lf 2105597))) (node (node (lf 3825541157) (lf 1080949679992307728) (lf 3825541157) (lf 3825541157)) (node (lf 61028197556295) (lf 9298239971626505338924) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255266891) (lf 747674509863337996) (lf 8255266891) (lf 8255266891)) (node (lf 3522875) (lf 945859281747066940) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p29469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ab2155c1b305550a960d982a4855306cc1544239836208e21d7c377075d0eae1bb83aa874f0ddc1d343a986ee0ea21f0c37907c10f8e1bc83e288ef0dec23b44cd8a961332267c54b099d143e2a4850e8a17152428545098a921422286c5490a1945a61bb916ea2830c348b440478b4a011a89bc37b226d448e0d891228b17162c8a051898b4e072284dc54b2135433e0d990cea10306bc840518786b630c28c2c59f0d49313e31f865c8fdf0dd45ab87ef18632f144b7c28b14ad1fbe1838373186231541a7835b184a2b84384813506762d5c0348a57033e1fbc1428291180e314c31f87fb84b209da3f7cc1f06ce25bc8bf8c4f0d6e045417087f10fde214c43d87c10ff6063c19080b5043a43a60f381ed0b7e09e206fc0e501be445c874518380760e2a8c0c57b0d491f5643d87d4a2ff047473f483b90a620ea8bec87b0fdd21c64388694a2f705040bc51798d2a0e2c438c80d10e145de06c9146a2eb0a441428c532112301a8b9c7af10e145c630a861b0b1909ce3b58273033945be03285c5075d45b606480c5005d02ce00d8575016545ae2be802303d545a635f916782360bba870c43321c108be0a4822ea2cb125c24584a31d7911d61bd84749ebf04747af5159826a059241bc77722b2113441f8841111e221c424883721fa458e0c184c4a2c316742fa515f8eee138c293914d22bb068442a915b82ca1eee40187baa2b304ec387844d09e9455e38b8332a2ab18ec31c858ca2a7046c17651518342149c3bb90fd0dbe453e426887990f621e28a6c1a10a4e15628a5c5bb0be14526764848d2095451e01d80fd228b44141c544758d0211d28a1c37b09693d7e2a586c5074a134a73fc54b20e244e436284d288eb03ac23a4047808e09840594e019cfe38040ac8f5ea28315f401181ec8fbb20043ee513f81ca11da89ed135227144ee24284911e8144e602d81eca26f15242a58470a26b170c2df876aa26708a4199429b83560a6a898c37b01ca11d2897c717066944b63bf8370a2570dec23a512982360bc2893c717066d44960a0817ea247184c0458236a2431dbc345872c839706b42d381caa23f164c2ec511d84ee190c320858ca23712f42745119835201d41135117823a134288ac1a900f2089a889c1ad04ba442a888c6a70cea12c2406c8471019443e2d386a48f5f211c3d7510d808e070a885c047039544262d187410d49441e1f9815b21464334882c80f0f6320043d851038af215ec39150718b8a41c2880c0f702c943fe2ce85bb038d43f62718558a1f70d7c87cc77f06e543de3bc843b0ab543d683d87c4a1e7071c3bd876a8def0ddc2a6854b075d1bbe37786f70ed543c613e8085019a0f82877c07904491f8643f87e0839306b402481c8a1db03ac23c42df86ce0b7a875c5a1016543a61bb8061019a0eba873c5a104a6011c05950e581020f7a871c54b024a00bc09e819ca1c310ec2148a7a82c7156c0b190df90961c4e44387b4838f1c4c388858c816706b40e340af815e005405941eb835e07aa86ec08107c141c60d79070a1b71e0c1848374a1b302041f150d78b3a181c313485190a6214286ac70f02760c7a869c5490e421daa868c1c9009212e2867c68101d60a9a866c2bf0946036407f50cb8b2a06f2864c5b300a60e7a863c3c900e1431601f80aaa18706943e2880510be06f41c5868f0bb1430622584ae8e071c5c3b546ff8e061d6437f50bf8f12201285ec17704c602ca85dc127033942e6100823d20bd42de23d80fc8f5b06941678243037d1e4e40587930f5a03e285ac171015142b6194819c82d705ac05447d7a15a1f5a859c20120bd42c63c9886f0d2d42be364812705dd42b643f8804a15707c403850a981b603f2853c15b014506ee01b81a9048a166c0dd50a582520672851c5970076128c1c650a18cae19443b5509f8cfe1c84154448f891e036c07f509d8b320b4c0df509b8d92049c26850998342063c2ac87bd111e212284bc663212b036c22d509381fe42463e4908f90ce1eb2846c7c90f261eb407e508b8dd61bc43b550898c7e09ea843c7ed111e21d2842c5a10389420e03f80a881c30de407050818b76083c173806303d90386309808b07c1037e07080df033941fe322827aa0c31534322841a903706cc83044178a9a105a40bc847102d204643f881a8f131e24408507d835a072283dc87f0fad41e608e819c90671e4c4194861800216bc1ce478d8f1a218240fc6590be51f8e3c987e290271e3440947d191021f423cbc797103d1f3e43f87ce8fb321cc3ec5077835a072a3d3c84f0c5b21ac3d341258242049401746298c5a15c431441238246047c01741198232045c01750758e2a050c28550738b3a1972838c06503d941be1a88372a0db1fdc4478882a0d7038c15346ad8eb608ae11582788d4f1ab42b986a6a0cb2a4426e8a8ca0c3038c33b82a6a0bf06940dd42ad855a418482f4e179c2e379415e8e32a0c3419479182af1f6108be3ab822f066d0ab683082c5055a0b047825069936611344d850678eae050419a506585660b2477a506389da26ca82fd05f20c3418415c82cf1de5418678982b51f51417e7838f9d057a3f4a82ed05d086610dc21d8a6ca0bb4174540843919094176217843514e9416e3ae905980be018c0ce5057808a043275fc47f09223afa82ac499070d) (ReplayFast.packedGroup 6 0xa92900c611046d47fe084817ca3fb1c1c39747b98f7205928fdc67f0a15427e3af909f05dd47e6413884ea3ef0a5c86a51f5824e134a8f9c291051e2caa8f8c55923df43bc39651998ee646628f6d16d04f514261bd83790a1147ae066827aa3d319dc88450cb8d6e0b7a033c06700d60464865802ea3cf1a4407b8ec8a3c30d3c5b44305860a0dd43ac875b23c147963dd81668f731ee43fe519f826a1c248cf81668f6b14b43da4c1f823a307a8f1c3650fee1e6418f810f052a0bba8f0c1db04f6477e0cb82f0a3bb117484d51af869e46ba8b7c0cd22dd476e04f91d98f46203a8ebc5d923ab1e3440351d3a1de15628e8c0430b4a41da1d1c3a308312106420884a98a701fc5abc03f0159295e8d9838a8fdf295c3f791b918a60db41488b56a35f46bc1b94321826a0c8209ec13d027e00ba8e7c1450339473608e84d286430d1419051cb90822092893c141224d47260848130a38f1b043b551c5879e18dc20151c38e360cd433dc67b0ed54706024907696af0c3c5ab51bf8f1a1f1a8dec8510ab946ee01b80a2a3731e141b951b7833e46d48d2c345234946d629687730ab546be11487570eb60cdc0c991a2a31b14b43848bc486431c2419050b58c1208ca83cc54b20f11fbe85a87ee98ab1e1432e47ef8fde295a40cc819109d30960838103005d1fbe0d187ef06760d7c1a88c2518a943c605a818b23192f163bc90f121ed2b8613a827b0c8208da3f7cae114ae2f14629877d0fdd2f168d7828f178946ce3e6880ea3631c3c1e784f6a35f0d7457051ad8f0a46828d5c7210a1d46a630e858c987b143c286845d0a8d2b865708c550a5a1dcc0d0833b14ae30f421a80970ab6212c42787130c5a059c0c580d4a34f045426351a58e1214b43b990f085431c6c0a282a10671468e11482788fdf1fbc8d0c30f06e9467e39787bb8f76222a874c2190cb91fbe87487850fdd467602d81ea984b30943848c3d23371dcc2949199a1e2156a8cbc5bb03d546560a1850ca32717141d65191821205ea8c7c14d0e4214328c6c321043a09e2874cc5321d22d5a8c5d0df02cd461e08d8130a2ff04d40b3496f82ce437c2ad47ef8fde2d5c52b828b12dd433602190cc92df0d745e2405780ae01c23f7c96f0fdd45d631f8278a2df191413c47ef95c2315429687ef15c130c602e80708fdf31543f78b57186206843b9916f0ab610bc61e516f9096219c19d834f184a4546384872ea27b097488651079066202a87fc70709e943f64338754a1e31cbc877c867109543a61488a56a1a31f743e050cd8b4241f2865c105026142d685a8a5680b3215c424405780ae01640ce47958f2a1efa863c59d0be11fbe3f78374a187165c8bc4c1f8742134a3f7c96f0fdd301e02181c292df461c5ab47ef96ae1fbc1838c1f039e301c57081cd18aa25bc52b50b5886a30f24b7c19f067625bc1489175178a314c066834f0c7e311c6128277085604d438490b4a17318fc13b50b5843a1dcc296855b06421ffe3ff8854a13b03ac34082a88fdf0bd43f75055808641f273fc5972185011602290b4912b06bc8744893835e45fa41bc6b3106d22460d7913c82c706840b1488f86f243c2446c1ad21a1221e2719150910b06bc73f48818eee43f243fc1af21fd21ee01d910690e71804877486f807242723d6c5990f5921ae0d290ca90a700ec8664847807e431a414c59521710a660d58298844f06a4113422583520892170c36705c107660d381d883ab069c0ea41d7834e075a16ec36705b90c761b2831c837b06940de41b9834a06e20dfc1a5037d0a7e0d5829e853b06ac14e4803807641523cdc8030f351ffe40187fe831f214c0c747b990a61ee2400c8531051004640080108f9b20043e647a390021e8a3f3c8010fcd1e5642387948f43211c3d0405590d60152434c86b10d1209e4358826903321ac40c483590f620d241cc87b1071219e44388849083221c42047f9910e1fe23f5c8870fd5215e44788568f33223c3cc483f911e20fa411c88f10451fde44787f68fdb223c3f6485d90ce21ba41ec86710791fd643387f4903b21cc40e479f90e61e7a415c88110551fce44087f28fbf22043ef47c390fe1f0a3c3c87f0f0d20b643f882c8eab22443aa485b912a1d5242cc8930ea9215e44687548adb21642b647c390ae15b23e0c85d0ad91efe42d856c831f1f040c747bd8f7e063a3cdc7c3031d1e663de818e80ab1e6c02a40118f3200423cac79500211e463c880108f1f1e3c008478b8f1600423c3c78700211ed60d0855b1096221c3da813502ca2214384872d1092223c3fb82bf063d0c6e1b2831a863f0d9418f432186ca0c8275fc4991d7d44e60d79138a22f152c88b513f86f644fa885c1ad221544360d6910ca1ef068c87b51158c024452872c37921c943b634090eca1b30de486c509f8366427a86ac36521a942160d69084a1bb0de486e50758a7641d20e1c1ad038507160d681c48837153420d4235836208d2119c1b10465141e2a4850687cb0de41f243df86f20f7a1eec37907b941ae0d9906a882b153420a44138a9a104a20cc54d083111c61bd847083db06bc0f641e9835e07a20f7c1af03dd08de0d88236854706cc15142a783660a9a23cc37b08f111ce1bd847283cf06bc0f343ad86ee0eb226ac54b09a9134e2a584d289a3152c26846ad818a)) (q (ReplayFast.packedGroup 6 0x20341c58385007a338498c932d2616084c67a87010e7e12b4353532988f611fc9988cf0a31333dc0f8918926514c7e6728cf319ee1d743b38cf90df2125c36a931ea657039423c531fa626164c3f7932b2622218c406838b007a4c7c6708ceb265a0b141098ce8a65707c49958ceb059e33842d281c899cb33cc67b93130b261d743b38cdf007612641c588070f1a339467c86f90daa4c440f887ef05a20b4c675932519c1339666f8cf719e6126499c86cd00764c4c2c9838b100e1e3498885a3101e1f343d8933b0a9615349958ceb267a33840fb82cd19c603fc963916902ba08ec1218ced19ea33942d7873f0c12174c99fc6490c494cf60f8932ca673337c01d93130b2633cc24c838b100e1e3440787b1267a4c440f887ef267233ac88493250cee338415d8ce6a67b337c01d93130b2633cc24c838b101e1ec467986dd19d2337c99d80fd267233ac884867719ce0aec670825f26454ce666f933919be152c2a482cd056e33846738677221e1cfc25880eb08f14cee2a5854901ae036c06c8cf119ce1a0423c53398b461a9c354873f0cea19dc67a8cf119ce057406d82b701fd4cde39f853ea663152c2a49330a66b11ec251848d19f233c4999c675226d4cc60728472a65f0dec876532d8b4a4152995c1f1264a4ca61008ce0a64f1d140ba8542a64b097c60353238b4a084c0e2532199da45a4671531f807a00ec6708cdf263b097c98dc5a523814c662a4854d262f181c1ee53158a921d1429f53138a9615341d883b7261a33b2988c5930a96153492d8ced22d2338c2d885d9261f0ec4986c05d07514c2e1f483f319dd4c263b98730a60f098c057530586260dd2981c1af035a086a8c9c06523254c06292868911024bfe8a786e2a5fb1e0438047038efa1c0a97dc30b05e14be68ea85d6a5ef0f042c981fd8dba07f42ec52f5847618aa979c59124d54bc618b8236a5df014c0eb52ed8b761f42956c07707da4ab23dec5b9075506fe12781be80ab01543de52eb88b22086005839e8fbb180403a824507b620843ee87a30f9a089404f828520bd4b8e225851125c54ba63a292dea5cf0b440ac848ea5cb1c5428352e38a0e13b41f68caea5c313b465752df8c12096431550938c12189a0dfc2cd02b2424c0df52dd8c0e0f8296dc6d50ba54b662bc81eaa5af184c1f152d58a7e050c2a352d38286143a968c2cf0d2d1f4617181ec8f171f443c552cf85c60a9a966c11d099d48a63649228a59715c42b78407075600741f052c980ba0eba963c03d037d4b1601280b0a58707cc82f479581b203f2111c025015908862cc8665037a0a6c3f087c483a7088c11081a703a2074c3ca4c7b8e82098c63d52c181ba19bc22d52bf8e7e497e2d186aa98f7168c303862a95d7168c92f47e798f6146457547c1853a1f9c3e052bd8f6203f295dc7cf03ad4ae600e80aca56f0e2c8838458a53b167494e52b5804a0a8a959c0d7228d4ac636b8694a55f005c01280aaa55b13b41ed43b98b5e0ee4955c64d0bad4aa62d785d6a54f197432680d315114a960de91b307114a8e33a858ca54305cc055529f84ca182411c529d8cb217ba94dd07b044d4a662bc862aa52f15e431152958b02188a949c6490bad437630390dca2ef128c8bb52918df64a3e36b87eea51b1604352528b8d9a4422944c17701554a1e52b81bca50b01d404f52838c26022c11c52818c020f628ded1bd0fe149fe2768afaa4fb164415f927c902b20cc40a509181b20aec848527d8cca49aa93dc5c500ca07ba93cc5e90df149de0b88746a4eb181c86c5273880e0382938ca57037d49be27c90d8a4db01741d6526b8daa126c34a52698c0e188a933c677054949962d282612215498e2d3825f20ed49862cf86a8a0af05cc82b525f8cea1cfc355525d8daa1fba848c0fd212221aa846c0392119496e1db85af223d496633780dd08b1423684681bca4af21743e4513f8cea44fa92ac0430b4e41f2929c05b03cd49461b2870910ad493e8d9905ea49b06c40d782768cf719fc33d42dd8d6a0a5c17c82dca4973a7c7f182d31e1108ae017916d0455492628b87070ee606848da834b23dd491e1e0911ea48b0534390850aa4871dec34f86fca3e31dcc8f85241826a1c2418f523f8ee6145c2ad523d8a2a0f3c20f9024a4770d6c1b9505b8eb6416c13d5239834610e42ae52378d6e04541705235862248b273fc7c31cfd1fe63fc8754a4671f343e052318b360e2a917d0ef0e6148b63c18374a33f0d148cf4753909a213c43c88690dce1d4c327518b834204dc28c9163a316156241dc6b3244621f4428883b22c61572915c3650e1218c442b5229824e1352913c345233148963839198a4471acc371522188ca151290fc5290a561454589521d88ba1332586c5290a56148c586521b802600740584a8b886a107c54543a3819618f41d1521982820cda38dc7570e361c7c839858c998b33142158a909993332421d84291515485e32280cd0831432e08a90caa42b01fc909c6090469449e1ac912694df107c21a842f14dd332665e841f1991483e9078a9f08662a0a908c141225d483e21a843b197917e633b86a88bef17dc2b785f883cb03240f2827aa41b0414085802ea41700fc054520988ba13428fdd1fb028e0a8a903c25b066d48162d186a4a407096431451eb8c8a47aa8fdd0cf23f6) (ReplayFast.packedGroup 6 0x15346a98d551ab2356c2c9803709da0f046c08805100e2044416878d255a4b042b285691a9a115433b80e3055212f419b8d51263a44248b48d1b0d9a34d48b9c1f7223d42c62d18dab0eba0dca853c3c11b81373e6c382b51b9734fc6bb8d651b8b0b8c40d4dbd8b4636ae3a092de9b3f084c82a4d918b364b1a6b7c5490a9a43926aec6df10b321e442c4d318f1220b422c84570ace0f3c1cd4d138a9233de39f8544988f014c2d9839c951b19bc22c479190661e42243d14f0dcd11f612e910a889f017437b4207840e35746e242079b8a121c23e847b089e33dc98c8dab040e152c2a48c471a2600ec698837b21da129c6b78dcb01b20fa4401880f0f6203f415d8a8c9a63168c3b4875d0a9615346de84b1097a1cfc6cf805d0dee0ea42bc83c50cba188a623c48708fa11ec2278cf7263236ac10381990a961d9c2a684ad0956372c9328dbd07d234c427684bd007a367c1c39169100a20b49608d6f10a7206c09782f0890f11f423d844f19ee15246e784871b96165c4298173095215149328dbd1b8a1c943a28d310cc635746c8803d23120b3c858880a90a7373c2cb847d08f6113c67b854b0a92344c4298c4706f643b46b78dc501b2451c6aed30f076a367a623c4b508f92a562b7929890a70b4c54644878a2211f42278cf7263236ac2a483e9090e04249328d3110a621ee56e85191871214e6e782bd1ade36d425744879b9e11ec2a585491a2612dc01d90a306f643b44078d6f0f62036415f80fc88fb152c2a4847d1b7a0dec876933108e644dc9998d6f1a26035c00f857b0cbe373c15f86f71b3e121c6e584a1263236ac103854d0b2e0fa48a383911945121e15f8549094614fc2a0872502a2165c34b917310a511f62278cf70a9211f46e78663090e372c29f8541262a1c940a881731b22165c2458d1305a200ec54a8100890f11f46e793191b56081c27684871ab911f698c8dab0a922fbc6e584ed1b8a11f443d4bef8a924cda43dc3e9195d113e98c8dab0a92113c5f78dcb07da21ec9998dbd09da1214657487b806e4c646d58bef1b960fb403b82070a96152423d887b1b7a0dec87684ab1ade344c0d580d902b603e43d4908f0f0e202c1c3930f072e367a43dcbef011e06548c8847b006e4c646d58dcb07da081c0cc854b0ece15342768c471b8a12f46cf9169261e0e1c402882d258235bc40d867705e20c34884887b02be3642623c44b09612fbe39f85490a7e1f6439f85a3040e06642538dbd1b8a04c425e8d9f00ba1bdc2bd87e786261a923ecc73f0a9212b429f444fa63236ac03b875d0ece15246e787d91b961f9c62393311b7a113c24580370b2e36044028dc50df22fbc08385409b030fac1c6444fa66236f4103844f08a635762a4875d0ece371437c84dd19a1311e3f38dcf263236ac03b82070eba1d9c2a4847b021612a46de8dc50df20fac01b8597071a20145f7845309ba32e25f7c54d0a96081c25e8d9f22d235240d3882d0cc64c646d5845b0f0e012c37b83a90ade16a4037812f0f8641f46c083d51a621b641648c468fcf373c2a585491a2600cc3f384a316222fbc1bd90ed262635bc06c92bd21452fbe25a8b11811e20260ca85490a824c540bc47e7a6320fac6d547d99b9e4c646d5807707da1f646ae80370fce2024689815b01461e8c40790a6901300dc3f393191b560fb42888dcf00ee15242cb849d18ca203c3d180a302be364412c93451b7a13b42578bee8fcf08ec6e7854b0a921f9c5888dbd01ca11e42b991c110112c46288844b095e4c646d58dcf093a1d8c971487b8a92137458847e78fce344a404c24b1a611f9e250815b263236ac1f6887b214635bc4078db50f6236f43eec0db01f11f6698c8dab1b9e1f9c12093191b561f6440490a71a264c743ee80351a611f9e10e85111b9e023c3b1875d032a15246c8833702fe1d1c0af87270fce2c4c18c84ed1ade36d46de47dd87da4d1498e8dbd1a6213b42cc87dca14f4c646d583ed21451f6630083ed00ee152c2a487d90f3e207488a92ad1b7a0dec8768d6f063236449a28d130066429a9a2c54b0a920dec8768d6f26624c7423d8d31006e165c15e9343871a46cc96352bda57a203a9a0c5490a7d4cee097875d0ece1c02309c5490a9a022c30983e4a6731d0c2a1531f8cee0aa2989c54b0a9243b42548d6f057e344a987c54b0a9a4c3a05fc0bf01821e1a988c85d0d25442e2d3910a9b6b152c2a4932e998f00f4927838c98cb0fcc1c64a95a2e61a5a546d2651a6126be3248444840f081c3eac75d06e9072e02481ca8f4b10ac54642078a9a4c446da84410eba152c2a48207194a331c28a8dcb00da4c646d583eb262633da103c5490a964c7c65a8a95017a068c2a693111b6a11041d88195025e01bc1e28dc51a262de46cf880309322014407880b0f121f3441e90c909d21ddc10387a5109a03542ad808f0a2214640bd8af8840f26bc17a87d510f2081c145886f0dc20c1c35a8c64a63f15349888db508821d7403693191b560fac1f48cf71b964c4e85e8372952b15342a5854914fe2a1c54a83cf263236aa988c54b0a9a4c4453f841f150d4c462a5854d085610d4652518988f612b41c585971b9d1fe638787f923ed339667b8cf319ca462436e812f19d14c2e13481d6a31333cc6729329263e462467b93130b261d743b3931110c6))) (q (q (ReplayFast.packedGroup 6 0x329668c91691a452c461e091788d6319dc358480989e220061f583c107111ac625692be89e3369c6e48db9091636021f6d1d9071103060188d0901820fb468583f71a16081c3b4875d0a9a4a9a1f6c08f1012343c01b82070b260fac1db8389100a1e248588cd50a9615242a683ed0daa1b4436d8d15094e343425e8cb5073e329427984f1009a01441ff885b031e068c53f43ed806e081c2c98389100e1e34858854d135e174a1ccc54d088103060188b11040e341c9878d0907d600dc2c980310a9a152c8b48cfd216211ec1c688070f1a030439f81fb1a2a176436a8d0e818300c404781950a9203040bc8544818334241f58037040e164c23d838d100e1e3440787a3100a20444068d07261e00c41cc854d0a9645a467e81a700ee42c466a854907da1efc1ec870b19ee15142ec85d702a21dd4318809d085a201c3c688050f9e1764358885b1002101406080c303ad33de0f881f721810fb6683860119fe152c2a692e90ade4b221ccc0770a22023c10381950a9215341f6815102f20cec2c9803707d60e6423d853d071a329c65d8805101e20443d183db013a17fc21581a323310e666838195011e0fb40bc805d07321bdc68a856f0af6326e3a186aa87db15241cc8cf71a290e6603b83eb006e081c2c98d0f07820e24402881107ae201c3c68d0721621d743b385490d0a1b5437c85d319360f142148d0a8063023c0ca803107323444684817b07d943069928cfaa163152c2a685b10b5e33f48b48d0687db0fb468a82070eba1d9c68786f90daa42c428c8afea163152465c4dcb9b961b5c36a8d7c9b97372436e8d829607152464d8c910a320424578488d8a9615342d885af1a7e45a46ca47918ad2159497547278f9e0762229d11901ba1e421ccc76700621d7437c8399040e2c0c22986d70daa04bc6be4453806e164c4468c65100e1e34393845299a3152c2a68d4522d2366a581c207160616c42d7881c9607081c6e480370b26223463288070f1a1d9c3ae86f908a61b744d5c12f1b05223624e84911b911c9e01b85930a92159c2d885af103a1c9c24e84af18ca3344405851726211c9e01b854b0a9215341bd90ed266211ec632880b10ba1a4c34a8727111a45a46c28d63263a0af4691488d9a7634dc98e82bd1a3120762a5854d1a9645a46d0445387e600dc2c9854b0a92114c6d68dc9092231944028811103a22341bd90ed266235c40d587c3197215341ea851902122c0a446c549095e36fc2768cd0903b152c2a485690cbe4ab49958dbe88a700dc2c987630eba152424e8c65100a202c42e83a9095e334428b85190d26334c585865f0cca198c3a38359253235a21d4c49d0b26152c2a4837b21da039423c865f0b0215cc34986950e4a1c9c22983a9034a0af43e18d651ac235ac30083c11a9a174c12c933e88a7012483e91c103e2491c12f8d8c8753164c6928d2b1a3a34841e081ab0ba61f0c32486010c4a096468d43998062081c2a585491b5237342c8808d073211ec01b83eb071a201c3c683a91b760dec87680e51ada370423c866507821b54923857322f207c415e888d1a590ea601890c1073300dc6e693311b76198c10385911b5201dc1d4848b07d6152c2a4854d195a32bc651838d08a60f541cc8804875306940d48d2d1ab6169412a91c0811b152c2a685b10b5e351c8b48d9c806300c440e808d1355012e025854b0a9a0f141d4439990220e641ec49ab87d600dc1038593266636ec03b854b0a9215346ac8cad195e328c4d5838d08a2114c1ea880507331e1c3e1804b0732372a6acd3331b7611fc6e0408d903a1d8c6ac808d266612446dc408d87da023c0464d59890a4b8a418c6090c492076999808f1b4a36a41f98485011b06542a48caf0a2e14646598af70e8205fa018c08f040e065423d808d1a2234240bd83ed00ee00c42c9803718ca201440787a30f9a028c0af8d052162096412f8cff105233ea018c08d1a12081c98988051a22023c0ca817b040e4cdc3a0823b0b460fb423d83631ab234340188d010646090467f403189da08ec9608831103a4ab42b0918920ee00c46325313a6264cde1268d04a62708ec047819502f634248588d10a313092c67d511989da4b02858c741105a20441f6847b06c6356468684ed255a4b043008d01064633fa6acc7410b4611ec3b1854b032a15241bd90ed0cea0ce46879109036218242c98037071a0f04366858d0c4a201c2d4864903771e342e9408d840e11ec25590b11ab201d40d4808d1b8236ec6d486010b2600dc1f5838d100a203c83d882d03764b1c6b680dd0cde116400887c3097a012c6e5c5a90dee36720ddc763032a0c5c19b9119263a0914696408d840e11ec25590b11ab201d40d4808f032a066c04687630eba1d9c8c48da51b4e164c01b83f3071a2014407882d0f9a4c4c2b493371aca19dc9638337263a4424692870103760bd40fb8dcaa66f12ac6d28da708f6037422c8011097a012c6ca86f706ee15fc9065313905a41ec03a81a926264b1c6b280dd0cde116400887c3097a012c2d486f71b294c4e3b18195062e0cdc88c931d048a34928c4c60107da164c01b838d100a203c83d88110f9a4ab48c492c71ad24c4c4148d28a627072c98e823b1b120c6488a52c78cee4a6607182a8a3131d8c0ca8317066e446498e82451a5135663b1854b032a) (ReplayFast.packedGroup 6 0x207415f8d3d268e20742c88d3d0cca4cec3f0886d223349ac66842219906036416b8d3d0b2a0aec01c8201037a08843e287cb103a1f843d7933b0cde4c5485bd0b7266542c62ca8201266e46fc0de4c838b8e4462046c5c70b5216c42d7844f21620124046931b261e04bc69c408d8b8e16a42d885af089e42c48ed8c83011a4acc69c933f0e030b0440e8d850cee1c02959c44f256542c62d885af011a16a469e90b11906082c82a93470ae6207416582d1057e34e49a2931aa1630aec163931b216234e29a3c20b24a94c3e04685c7055e0ac498753458ed2066c69e8d8505c60a9c152801f064609e40f7531b8a96153498d533f811a171c16482cb261d02362d785b1011a334299dc2d705c6358c06c829a99bb152c2a68cdd22d2336292bd25703794c3e8ed8c82a56734f4858c20d1623016c3e8408d8b6216bc046930f1039023604685af0b62157c2a5854916224c543e08675216211e41e092b296230f040468b110b8e44642af80db228d124e0b98540811b16bc2d8847b011a2074999847f262902362d785b10b8e1204249849b262a02348608048962316bc2d88cd116224c5423f85b10b5e34e42e3933923b6320c1018cd10abe4a1e01e83c1250d2c462e3933923b6320c02485b10b5e34e466886dd0abe159c3e09331103a11ec01e8b10a6730664990c0ef02614c6e6b191691a6d4c562a5854d1a8645a46cc530f8d0a16bc2d8875d0ece171c9874d398a9615346ba91691a714c3e37c925d19a14b862a5854d2641481e12d827b242947a61069138a23304bc0244e7f8b0215cc3154dcf807a39fa66ac03d250d320e2a5854d19a922360d4823f04d221ca0eac04923b600c41038763032a15243e081d51a52338493a87d91a4a34b42c983e9090a0e14402882d223234749638677103622346418dcf04c6481a6e7c763032a485419b90db221133fe03f82349907206c1718769033609ea446c6770eba0dc4380c75d0ece1c020eac049040e1d743b38cff03aa4b443ec888d1afe0abc1608d6d1b1e19dc380c701221122363ec803d0f8236ec2ca85a31b8211fc1c58805101e1f3c3e6888d0e8220a496f8d5a911b1f640468763032a363c15a8d6d258e206c19b82d705c6182412d807f046a4b846a341d599fe081c2ca8049006215246729275261e320c446803d090a0e2c402880f100e1f3c3e6878d23d24c546e78d8703ee0ad482f8d650476090c40d8d5305ae182403f81d504694c562a492750b461d0441492df1aa547a6446859504060abc16085d91aca361c36691e8a61f1f043ae8767025e1c046bd82af058235a48f48d88a5c307dc0eac26703a9320e27682071906080427683e925c134c669888218f122082970c54900de2dea641c54907d2320a949c54b0a9a4c32429c1990ece214a67fccff2676012289bc48507d24b8267fc56d040e165402487c10b4600c42a48ce524ea00f40de87c50f9620341c4838b08f61f64354865f19fe0fa42428da499ff16540d2808d1b52310c3e147c189564cc22b6c201040d01268ed8031040e337c67d80490ada1654024803d0f82201c3c6880f0f9a168c949882919fd1f062a492751a120e241c583e908f62fbc688456d9a2a4c3c2a4803119be49d4684820723b633ec2ca81a5216200f42b685710ae61f041c58805101e1f0c3e6931a8f8311ec24591371a1915b667d803d1a2a4c3c2a492751a1216540d290b10a964cfc1c4838b07d211ec2458d111a1a4c541bd90ed08e6341468080d7059e310c2b687c10f1a0c6499c4c438a9215341e983d118854cfe2a492751a1216540d290b1100a201c3e1878d0c024ce69498cfea66f165410092aaa5271654858860904b608049498626a637180467f825b00fe08dc10081bd057a0b3c98d8d00a64f15242a6808107c94c6e1918d04a61f152c2a486630cca34349978d00a5a300c467252c9854e0ce28edc03124ca33928ecc4a7266520261e0924723aa0e220e5c21303910306331869480934c3c1db8d0680634c6401880c103960122278c549264d072e10384f10f9221743e5880d039600d42ca90c10a921f6498a853f0e4a20246d28dad1b0e198c24592d08397081c23d84ad006a165486081cb2167203c3e684f1806a165412590b283970e2c1e084f0809300dc01880c10a9201240e5824d1a4205d43a28544839708ec98d4049806203040e580490a9a47641f883eb088a368a8ecd1c1040e16448608d291a4a122c03b9313071a476c69351c18eba4c741b945d587ee311a024c0310c92072c060820723820fac69285a5009243046d2848b111a16446d3907d0daa0f040f885d523aa0e2a8e0c031040e072c2c880c12382349498d82550c3e354c03a91d8a38300c43ae820703961644342876700ee476430f91c125921be45f451c1a63603020e5c0c10062081c8e087d91b5a34cc03b81cb0b260fac8ec861f263547662a4853f0a8a11ec0a8838d23b2028a8e0c0310182072c8e087d91b59072e11d824d266e4b8c0e58d20a66f34cc98e8d92a3830fac03b82070b261f649898db72382476e06991da837706ec403532b82a21c942a153138a9a1112988c59520bd4bae2c991c0a5c705d42a484ad26714b2636a8d2aa54f182411b51c1871246261e083bf1b614306254933099ef18043e148099012081a66ac5b10b5e)) (q (ReplayFast.packedGroup 6 0x1e6442d884907fa156a1d4c54b0a920dec87691d9188509762a5854901b603646a1932f1a6d02a602a83bb001a152c2a480a9192a145464040a98a22171c27980550776164c110838b1016217440787b101de152c2a484bd1a860dec8768b9d1a6e12e406c825d0152057469d9147057611f468c40a981b203e2006c0550776152c2a485c72632164c40e847b001a0dec8768d3709e60e2c402880f1016201c3d8885d0f1a0ea4024927d1a9647646a380d9015209764098ce281531524006854b06f643b469b881d08f601541dd85930b8e13cc1c5880b10ba4c6440288070f1a0ea4024927d1a9619d423c80d923b2009400b8d47101e1ec407c914702a2057415d80a91a76097468c481382b603e21d4c08d218212ac6a38d4b0f820ea2279c03b007a476c68c400d903a11ec2c98055077602346a184bd001a20bc419881310160e7c000838a801b350c02a84bd103a11ec2c9838f0b8e0f2c98c8d3f077602342a6800d088a1924698880510be0e2c2e9803b03aa1f02006c055071e171c1e584bd103a11ec2c993191a7e0eec66c808d0a9615341c28805100e1e24408878d073e0e6c3c8800d0012014402683ff0f860f6c333870b09e6111453f86490346174c0c786db10b520762c993191a7e01541dd854b0a922254671881d1a8e12441f48385101621745ce8d43097a13b46654b9d8a9615242e3837b21da4cc49998d37173a012244ac59300aa171c98c8d3f0a961524018803310020fac110880b10ba22546a1837b21da4ccc621cd37173b49f46a54895897a32b240ec59300aa0e3c2e383cb077602342a4854d088a1504324815102e60124110803b0716203c40387b10f1a174c3e091d901f2036c6a147c19a961b546a245fb8eba016c10682e30fa215ec152837305c6066c40e425785c61f442bd88948443088425184991b910886246847b266612646dc41bf8a9615346524155a1ea445202ac5fb076208842e381d504ae055469182010bf600f466883b1037e36142ca8d3d00aa15ec24c838b250e203c16382bb0f9a34e498d882905c60a941918d508bf7095c2fd83991b2d06fe12b85fb1b2e1534220825702aa348c2ca8249040234f40df820d1a720b040dc87c70f1a02341d885d90dba33420dfc25702aa348c1248201037e4b8401f85951a7a016c04680710762334401e905f0f961f1c406878d0716138c88f415584ae05522fdc257173a3614326875d083a171c3b4865d1a7a088402a8579011a4d1c6918595037e080412492e1264e36543e0804900720b342fd47c1834a152c2a4854d0f824c546218c45189a31440dc83d508a248ca621c2b505824c6c6e28d38973b095c326875d083a171c3b4865d1a7a088402a85790a924d1c6918201188600c402492e10f824b8c99393151b3a36542768b9d18a2078c106881b1a720abc98d4c4384ae088469e93471a461d7420e85c70ed2197402d80550af6066c01c85fb05760b1c98d8d3905c6083444ac2a5103b0c8c44a45fb8c9a02342a68c45084642c20dfc22100aa15ec2e38595006217ec01c81bf08f64ccc98a848319a117ee2a5854901ae036c23c931484af152c2a6916925260f146a0864d0a9a152c8b485fb1a3233442e382570092126494983b10b2600ec1c588070f1a01542b7808d0bae07c482a45fb8a9a152c8b48cd10b8e095c024849925260ec42c9803b0716201c3c683c51a82023499b4257a5260ec411085c701de0752110c0550afe15f42bc808d0eba152c3b3854d0b8e20742c88257044245a402e929319a21be41d883c50daa125c6a08c43190603bc8ed85fb1a324c6c01e82bd22f1320e40e8cd1092e095c2a58549009212d401d90ed22f20afc98d4c438a9a33122fdc03123b601249708d190082038c99381a5007a00bc69f838b00fe201467b8d3484af152c2a486630cca4c54876931a8443055469181a51a7a016c40e859100aa15fc2be857b0af202342e385fb188600c4024820125c2010411093271b2a1f0c3008d5100fe00bc06b80e304ae4c6a621c1551a46207416980390b2208040de87c910ba44622fdc59110da17ec16991188e03174434a45fb8f8a34f42c880550af6171c024820104420b6e01e81bc84430af4164931b1a720b8c83541559a7a01542b7820b20a901563ae87670b8e113c69e805526364acc69c81551a46476c9a3881d0df60b2c947415580aa4c6c9598d39089e171c0aa82c90e01055602a931b256634e410185951b6a4c5422785c7007a06f43e587c7101a1e340aa92e1006202e498c8d9482ab00f402a931b256634e41018595089e02342a4854d02aa43946ca83e71b2e111422086490762175a0aac055263636d498a838d08fe334205cc48d1b0101562278d3d00b633740468769033606643b381ab052a088469c82ef03da07bc0f8820b1a4609e42ca82af0c263654641881d2522036401c81bd0f8a1f2c3f087af0f4242dc98a866f0f860a6c14e825705b64b8412580770f0e310c051809f026a055405c805484af0a540d5807f24d6095c3f081ab0f860a742fd92f0a52334f41058d230b2a07c414a81ab011a171c018804925c21f0403f93150cde49ac0b88257241549ae03f8763032a361419a824903721f143e185fb04b608da641cd390eba1d9c2e38685252108862278d3d23d2320c1108d23268e) (ReplayFast.packedGroup 6 0x14b46e290ef0ee105a62968dc521be05a2982cbc305162952980cb17051e281a97dcb1d051e28325e7d2fb051a2f3a97dc9f1051e2a928e2ca47238a2ca45188285176d1ed63b987b4a5ef0eac0648274988b31142158a54a5e308140fc8ee0a5cf286c1478ba0a5c30a3c1468a12a567018c0f652b1825a0672957c2bf1ccd4a467968e6f057e3bda523ca47051e0a0c1468a04a51f1ddc876528b80ca07aa173c06305cd4a1e5d08b550d162e8a547cb8f05162a3a935ca89083e2a02924c68b25fe1572570c19315c209d259fc14d02860d8a523cb3f143209fc5234b3f85020a2c59f5247864a0aa2920cb6f051629d291fc29719b148ce0698deea44b3d240fd8edca10342040ce5215852e3c128fccee31cca0afc76751f5852228b28e2d1c5050e0a4450f51f3861e0c4c2fb48178fa6205c86451e784d22c52173c2e703d947165018289162905ae03e816aa36b2c741488a26903320642ae51b1900a1e241cf4ae18652021c5705183865208da8bcc769054e0a94192917781ce067289fc3530551446e8f98a3297eb2f045fa868b17e544660bb80aea1eb1d6c3b286f8a1db139c875c4870ab93ae60ed8eb8979f0a444f940a58d6a1b9a050c6b5179d000e052800301411ef61e3805d0f792fb62158bec90d3453c2ae464f909e21a432750cd857e45da85bc05d075542c697c838888a706ac22948098b262022115d24d045520ee26e883a8e371d8438d45918b224ac205cc03b017142462c99286900300dc4004cdb8ede336a83ac517244941ae01c90908ee31dc439845338a66479a41bc4dd106d1ed61a087b49a8335146a04b8b83422e2a54bc59b152d26be28c89ae9b0300dc6c046db8b261b6a82dc5b125ed416601992e698cb00dc6324fcf8192416a061c0c32389354609d91b095d7166c6a844a7894e2baa79dc78506e93ae608d92fa9d330d149204dc5834246d2439c1a910e521be0d2886e998b010c6624d9584b648526bec0ef23b512ae255913e874710fc1d14d498a9241d2006c00d1a91354601e83889a8b0a1414088f29a83227413f88a09a7710ac5ba4d3989f20f8a698c175021933de36491f499c716d42db876a99bb14b45e24cdb89c64c0266cc6b505bd334603f807b04f1332e2ad91f90809331610b90ea996b40bc82684ed208932962be85750bdd32562de83aa94f710bc21c842314f5322e21c8437085e2a02200c0bd08561002641cc831d2e0ad473b4c83859a0adc77f4c8199020aec1698fc099033aec15e8e9298a3314415e82bb1d5d314674882d31f75310e6218fcf05a63a62621c2bd05763b2a5cec21721992e6e89a905903d92e560d783770b8a071a5c5c5190ab1204e26e8812961f3ae479d82d3207d2c0e05e842d0c62101257cc0890a020f8a54bc03d26852a3603f823694ff1dec37c49cb8f064c124d7c137105d267e5438429152d22560d08164907b068c215923e905f06840b348138eee488a3e0cdad0c26357a3a8c2d3057e347236dc3b723051b462a585490a56146465a45fb8a96152457c8515161d02fe02a85c7076e02fc0ea44e9a1ca369a23ec4bd24b102fe05f80ef001a066427440bf80aa17ec05f8221076e164c01d838b100e1e3400686d1228e1b6c9a3847c8db7023415d93371acd1b4606b882f08ad11f602a838f0b8e17ec05f83cb001a016c11083b70b2600ec1c58805105a347406c82b108f917ee110859300aa0edc00685fb1ad603648a382bb268e34aa2fdc00d044201541db85931b6a4d1c6dc8d2b01b6451c16385fb1af902fe05f839889d317ec098447d88fa347c417820d002e01c223ec2bb1a5212f4546445781b603646b443fd89ea1d443cc43a9860e04c205fc41d044201541db859300760e2c405883d101e1ec4402882d0f12003404680bf0a2247641fe839f09d2002c028804d0db603e40d093470ab6212423e83a908ae04dc3cc820119ad11f61108055076e164c01d838b101e1ec404688050f120e7c00580f9228e03bc006819902624d1c342854b0a9208342fd8b95015249243a18b9a87fb02fc8ec822100aa0edc2c9803b0716201c3c6800d011a153425e8813135e175a05fc22100aa0edc2c9803b0716203c3d880ef001a06642a58549026201bc9a387c1017e0dec8768675105e035c8a380f901520ff410092af08f90ff602a82210b260edc01d838b100e1e34046928b248d02fe0068221007601541db85930716203c3d887c1268e201c3c6880b107a2014416878901de02342a584b1112a0ea425e80db22360e6c1cf845708b22c144e580bf0da20144385866f0a3217ec66d83fc912b02342a5924710a713745c547c182a203e406b80db01b220bc3e08d68905f152c2a4881d8cea11e2409d34707511f0633b92ce8f2319dc35244f3a20a03fa23ecce102b634b21d4c2011a5109763bb918a815302a468e82cd1ac102a615d82b71a4100366a2800d00aa0eec046875d0ece171c2c984f30152476c0248d19034a09746a19331218212ac23d8d470df21f04581425d897a11fc1c588050f1220b43c887c30cc619bc6a588531a6d02a62e384f30b26003402a83bb19b202342a5854d04420e2c402880f10161e2441687b110ba20f40548d4704ba0ea46a184bd08b2115c4cf8c8b073e199c38580bf00a20ff61dd80f922361b6c09b81a1031e)))) (q (q (q (ReplayFast.packedGroup 6 0x18ec0f486551476171c05288750fda0b840e781f3143e2ec479c4a2d964228b45014655883a19542ae8be10346280a534d38517fa48948d68a68974f1cfc3154a5f97522c641428a22945b068c215855c81434e0c91291ad14d24e0c51684e301424e0c3ad8375244a18e4837823321f61a9c5e091ad0c760c1c0f48731038a3de2050d383145a1d6c1b9833b06ea0c1c17a91ad244a297c90a8777174e138c2938bb9229a0d4c0504a2da44a46b45164bb3a2be2eba323c57b0b02191a444c7310c7218ec44492251a8a2eca5daca2f164a0a145da539582ca1eee3dd9120976718ec31c92250e6222245d99154a7270dec1bb9229125d4e460a48234a3cf07cc7414f799f363d2c7bc81f323cd45e629e847288bf117c2684d45923a0a1447a4bb39a8a246a516ca2d17652eae3b781a117552f1e09a833f22012f065e09179178d4e3e3018624a29f453c3724bab869614b43458bab0ab14e369288709068a220c39647b99d320d1409a87b8a71716d42f753898c06189a9c3c71302c94e163249383a44a1d6c8d091c48163006c01480b0a6f31a3c07b80971bb92eee43c8bbb0d0a488a9b6c4cd0b19489631f86410e62189a266c37b06ee133288dc1b306f61a042c64935926a24dc2c64bbb8d6e04543b08765107245f45dd4f77857e3bfa5fcc4e709b62fe27b7ce8103e639e25f0c7610ed21d6c4488a3ba44a080451d4bbb898a432c22582950d0528ee0f98f768e974de482846e988be445a372c6e90e961b9251cc7430d4d222645188a10b1921de88d8bfc8fd71dcc51c47e9819e06723a4c68b0eee2eea370c7770d1e148c7b742d5852e1ad416a86e10fd2062451d46e185aa1fa43f587f710ee0c7c3a486e08e631cc430d888896730a049b64a418d6a029414b90ed10ea060c51dc7ed19b128e629485548e632f844e58889235a18fc39889f593ea0a2c13f8a4893eb2d041408a1a8e6322245f091ad0c7e2ce49ae827f05161ddc3ad8375060e18f431f862f149628fc5208a390e621ad44cf888313ea49448378a3a967322245f0875b06ea0c1c8d6863f26ba18fc98087770c7a1d6c3178b390502283c5088a090e62107c35a8883133e49444f8906f14152ce63bb863d0c7e1d6c3178b39166e2cc45a1841f0e621ad4441899f24a22a9c8378b32a6ef1a3c3458b92a2f31a3c5fa515f850a28a2050c84d10f21a3c3718bab01412eee5d58554977329a490a8a2d14be03dc8af8135144a0a1458d4a5f94be2a925d5c84d109621e443386e30e9a4482516ca2d050a2c8a5d3c75b0c5e2ecc5dc8ba9174e138c347877706ce1ad4371887d10ea214442b914d157a41bc87d8bab0e122eea5f0c75b06ea04bc44486530b4a168c3ad8375060e0dcc8d6863d0c7e15cc90a917919022f849bb50dfa1be155a8c5c09b23154e060418234a39733043478c3ea02b40e41db9014818735448e580c2a6ff1c1c09b872d26fb1eec0b251fd8d221fba87ec70721fa47f29bdc7090639474e8e99150a5ff1b5c81c4f6fa5fe155276cced91edd2f06345868917813dbe79e81f31edd4de61008f4a9db308040fd8ed8a32b14ec8ca4a41883e29029bbca2b083e28a29b9c32304654dc63d3855a8e631ddc1a4868b0a521cc29b7c7770ab92f86215843517c145e61539179004a007c067536d947a09fc5065363824e0bca9aed35d051609fc51b535d940e0a04597530196860a0450e4d3b886a34ea5d8c28508562ec297dd1d3261148565108b17050a2e9a534cb2b14660a145dc4a5f93e60a1455e499f8eee1a2c9174889a6021d6c8d0837525f647149ae8645060e0dcc2d285a30ae622249ba8353088a0a940979373190122263ad91a106ea4bec4e593050d164714322837306760c1c317888926ce41bc152899f051606dc534921514bd267e3b78b5f16ce1ad49b748898d161dbc17a852d245e4c249b888891432297c43c81b70d6a1b8440981fb133e224c771535d8eb619141b9862917da28c487d8745159e2f9c05784450a56025c7275315822a1312980d34726011dc61a38770a45f14b46e2834b245d4c06980935d179d4c068e286450eb64c54146828f26024d8c1a3842913964d841ba837326da28743b8c68b0ee14c568e286450eb60dd41b993150c524db618385a50b3a168c2b98353088a0a940979290a62b4db498a5367a6ce2ada9bacba305162a829b9d26b26e30a2c2158b84a6df1c2492890ee8ff30d9c3fc515da2ba156a9b2c43b26c94db61488a20a6d70c2437d53699de209046fa4bed97da28c29b3cacf051627fa9b2c42914554d8e508828f16414d8688d828d25cd4d7e3bb8ba0a52332043268c4398864a449af8f509903320479f8e73057e3bea86fd0df105d4c165d0828b153d4bee9829314a36b46d414692faa6bf0afc1698f02902f205c977535da1f618a29adc249049a37ba9accead076e3b129abc5cd26ab139c81c517f83420d0c8bf53538ef21572948cc431cf131466289290a6a32b840ce534f807a0e329a6c7790c9e15729a5c14d028a11da9a4c12705e14aee95d87c4a68f1d6c8d0533f807a4cfa3d3c7a701a94bbe2d992eea68b05041538334a6871fb4170524781d2491a3efc7df0f8e417a99fd24f15d54cee09b91e523f94c9e03f920aa63703dc8af5315a6022d52987c307054943be441872a8ee3) (ReplayFast.packedGroup 6 0x17ac3b580210e31423631e908d0ed54fde30383e2a3571c54287471d829a46aa38cc7190e3a16329fac08907c54fce2bc8626a7e30b2c2c85107a20e0e2a380c2d30e0221aa9f7c081005d4fb610c807081cb039401753eb8d7a445a970c261198919be337829aa587166c96150d1a0aa15bc8ce4c7d83524342537d2e114de10ac63e51a98c2e46a296bc08b25ad4f8603293e0a7d317942ef858ca7cf1cc48395369a6d2092c11e8e128447005c1114e5d9c760edc72e53e5812e026455f4e1d9be20af470e4107820e2d2c5038b59168e2aa43f7809727c714d40cf919ea7c317141d553df97be2ef43458bdc89a71b1426953dd86f611848b65201865648023efc63f21121f7c13b53db8af215c42fa53d98cf60a92840d08121114f5e13b8279019207b28fec68923f919e633e86790ed54f56360876b0cfa13528f7ccb3186a1a2c6584ca384c6446251cc0c504f11f7e0628236872331fc651839119590a4e3ef82928d7718fc339ccd116ad19c633986710ed51ae637a8a388d231dcc29286910e1247bc2aa46218d761ae42c646198c3218829e7cc770522298a9bbc30d22514bf62f492fc94ff1a7c53f52af8ef2068c21d855c9bc7374415f8de29dcb4abc7724c258d7a134a237c46f0a1d04fe2e0876a820f4ddc9e74103820e040c8b6819d027e30929e9c5cf18854f46926802f22da016c13d53cf8fde2e443488ba4a79b17345aa53cb83e607fc7ad5237835e09f2010c019004201c240ec4b9103a12c2030c061082511c633a847089cb48dc2728ec71f960aec7a54923924624940174f938af63e4a9e4c56f0af218929e3ca2117860a4458b451d8a3a1a248a44061875a018420b533b833e0d3404a933aa78b183c1ee53c38c0a18929e0c35d21f14efe2f085e7038d42362f285df038d02fe05f820682031e0432e40fb8b36123406d908c800b040400280faa77b16742bc86050dde17c29ddc49f091a395a9a4c4a314ad20062c98800906f144c41b445f8d82117a8cac71523291ba636086e8a5171b249a452118b8a4a2a64bc3592421324664893bb09ae325a2dac6510b6940b672d83eb20594eee2718c919922137464753b993b2277c22689d0a76f182c1ee53b583ee39429d9cb6f08662daa9d8c3f31c9940661da83c1077a40629d7ce4d07d6408a760d165093211fc76053ad8b3a189a207c5bd081e42da9cec05b27394eae1f48e40a7533c6c2458f22a54b166c01e92a4a4e337ac1f38de8848f377c1238ecca01b00f49384f63a01a3d8c0fb8f229efb414c7a781f71ef92dd62198b748b7f16fc0f450d18c024344439464f8ef2193c2ad4b7588522dd2940c07925014e9e8d98d909bef093c1218df6a74b0fac78b4a579b22166c01e8a56a747165c7a853a181b612348a3539f9b2246cc575539d8b7e07aa861c66321854b1600b92c4a737198c34b45b58b6a4e662ce85f2a72f00ec25190c2a72b14646574895826e146444a53918b364cfa897d157272244ba848c49721214df607584b48fff4df439743219b8a1ffc190538ba4121512232c14708c9118e2318546a70b168c3c8536d8dd24db2924c77724914dd6292924080b31374359805899b31ddc26e886910250c7e66c8189063d25be0d1896ea6cf1a24271852523e14d8645e841f117125be04b852b12dd09960d881ad04c92ec65d88320a33f1dbc8cf5351859a3aea97fcfe10daa3f8a7eecfdd25fe40ea310c6210b194c164338728a1d71ddc35984dd21d51e9e3d385569487194452152e194de29ec53652418ee6332a91bc68b0d1e2a4a912c1a30eee10e487651d3803600a405551b581ca12ba013c019004e02aa6ffcdff04d2383a88dc3b725513fae7eb83b71fd5426629691d29033168c31143c390320f0a7ccc5cd18852f867e082b51e7d2f3e78c8fab057a3ff25dace2f07d63fda5d4c5bd075d1196287850d08ca151a522cf9904d23dd24d2c9a509ce13744d049a593b6136c4d24169834205a2521c59d271522963b087690eb62f3a31cc60b07c101f6912863880f701f403d819c8c734d1c0508a470eb60dd40979323060e27d439887610ed21d948508a45099a18e413f828b17c2229427191550dd2290a31cc7310142291c31c863b0eca445c88d84cd0ca64d7431e8ba922aa19d469d8c809753350447b4a45a68e02844fa8a470c721d6c1ba93230ca61d843b4876521420c1c31e8ba904fe0a2c5228be0975327d45d484dd176a34ee69d9099142109c63b4826f04e24d428afd1b5248142b687d80ae94bf1da452f93812159426620f8a0ea0db004c00a80ce864b03a419282a29f2701841d54ba9942a0a0459e4b3996722ea27bcc2972195351687d862a99ff16f485b4bcfa26a07ba5e0c4e30dc1291626e8a449777139c5d54bb9896212e433a86a4976b3ce4125823d1c9a33fc7c94bb1a0da45425d4ca3d05162cd2547c7070a4204dc9ca405980b21572534c519026e4262521ca4305162cea52fc60d04650c6e0d0813526a61ffc18d4a2d979e4d9a50fd361260922269ba828d051e287232ad2e1151d02864e580a085c3073c91b41c58a52332a050ca690eb646849c181c5014248943b2888909ba1ba45da41c5a44a1d6c8d08375060e4e0c39881c505ea02843b2888914be1ddc3748bb5022a2eec426863d0eee28b49128a5f0d6a)) (q (ReplayFast.packedGroup 6 0x10440978ed71d024a0407e82cd1eaa3d84937c25924253cd601283f515d6203c3d18805102207cc100803d20fe3cd48bbced725023d546ca92131c06436611d8f6b81a601dc04f4f3595d6201c415880f0f9a40340f982011e6a380c069843d050e28fa79acd95025e3d54740823d10de295c7bf82cd18f63d82280c3c7078a3b641d8805d06ee0fc41f783e71e6a3b5c2a684110c0e3dac2cd803d040207cc1c58f7b1c062014937803f010243644168f7309d614049608f59036645dc0174f6b878e0f1476c83e71dae181c79a841107de4d8c86c936f1dc23b7c10285011ed63c429b7c3c7078a3b641f38ed70c0e4d8c86c8f3508220fbc0fc81fb1e223d342808f6b8a9a4ac279aced907e20f9c76b90dd26c608040f98e029daf3b5c10081f31ed53b5e79a81fb1dad4d8e76c83f11bbe4d0e0fd8df2a67f0ddc1d293faa63f0fc40698a0e853b199414e4f11a01a3b440fd8f10a5f701f4315877d0cb9403610093ca9b9f40346e752d987de4ec2959d03904a63db2806c3e707d639326e7d02307e2391266ac7590eca1972627d2a70466020c13d470da54a2bac14693a68d9f07fc330c59b19a9172e3c28c4e8b931ddc1488289051e23e458b8b2f235e2d1c95983650b961724325900d255e40ec42486cf265a215c79c870d0cc2373a806c4e30daa40349968f3ea56740e482084e30b2e40349968f3ca46f18f45d452078d7a1342546c60904b62a32846c77b211947f60d1936ea3df046c9595145a28a00128e5c6c926c545a619d834f06ba2ab418f8aba9483173452047018e0245a27d8c3e307be4b622f2c5e50c410f7e96b916f07bd13fe27f93c49d1f0af416782d31d1d3a6e74d82bb059a3ec274dcea9056a3a6a8e3c6bf26ed4446187836ca21704d41a28166a1db1e0ca0250a78ae25022797c06f140d37368bb931e9b83167432c86229aa315ec2b985f490870d741b948278a96471a27bc35d23710aae33d82aa8807168c3134185879e1c3c09d8d5109ee210c0c28827080536ee3da87ee863b087418e4c65890a31926d9c74122224422632c59b18c9039602080e49483139c3bc8437148112866d984a1092a3d2a6d9cf4f09363d1a420c515079e13de2ad884109ed36ae2158dc492df10d44b74da986ba44b26ced3c9218d363e67d87511a6535fe1a983729adb0d0418f466fa3de47f48e540dd81ba19ba6adc3f107d63cba6acc5850aee18aa6a3c593274534b623f84971cb134462ce85f10c4533d62c9859720a117c62bc85710be132c62be85750be132b62bf85770be131fe2c285770c4527fe2c185750c4521b66568cb109be31fa3c5c1b1246d1c0684d90708cd31afc8944613827a05e20ebc78b03ad15b6334885a84c300cc0ac80a284a716c42eb4209880e0f820d4c4e70eee174417d81cf014a43b443a81832685012e57b852d196501163ae804b008a34b402181c304260dd2025c0451a5a15b46be91db040e012c20e87690eba065432e864d04c2097c67a817b1b1e034c0ac89fe809715b410390a71b661c040228d2d0ada476c01d82070b260e2c0d48805101621740258d47017e373497d93f11afe082443680451a5a0fac0238cf480971da40cd85490a9a0734025807307be36a41f5807919ea481c6ad41a99b6615b41038593008a34b48ed803b0712202c42e8805263236a46888cf504a6356c03c81a884a7011469691db040e094c88593230c2534462b682070b26011469691db00760e2440293191b52010c03b81a91ab6012c6a3820b0fc709540e1404b808a34b42b691db007636ec0d387870096014c6ce41a9808a34b42b691db007636ec103808d0b2606a430087870f86012c97d8d9d1b9a014c05f46139b9a35fc97d93f08adb01145ce8d2c808b166c01e8613008a15242a687e3040e15b4046905f0f961f1c406878d214e0e242eb8649262643946d983e71b511f8e2a687e30fcb0f2422047e38a9a184c2a487e321ca36a23f1c7e51b6615343de8d9d0b3600f402283e707ee0e2499f8805101e07c43c487cd188e36446a3805b0b7607fc6bf812f0fa21f8c688461399ea00d40228d590ada35b41e48db307e2166c38083b10716203c3d180d3013e4a1403b8d5b0c2636a26b6c3990a9a36cc3f28a6e9ab333d401a80450b36417c3e5880d0e023604436d3191b511c0623d87011ab23732380c4971b81011638080450b4609246d58d8e8fcb15346d991890766081c3de8d9c8fc70aec6b64045808a1c0611e8d5a808b01141258cf4808b01fca07823b008a35b419192a6808b01146e68dbb25f608ec25182d3007216649538317053a1f943f187e1101a1f24436838b037a1a5c34a83b10e0207c439286cd152a45841034045a81e08ec688824b0089495e2cc92572735011667a807f0089503e1248d8e9b77036c06c8dbaa5f719943318dbb9ada36d46dd52bb8ee64bea877d2bb20bd140e282850309610c7e17c82970e121dbc34590ef0fda1fdc18f540da42203349f046a18a5a06848f8469b8d421a6c2c653fd8c861daa8aad1550cb9458e0d09162874f16e41d3414b82964ff29f7c03f27dd502e1ad91b8a81316043555407828605ea8f2d1e50e594a562b99294a80b0c4c1b7525f8cea497aa01c46909a150062f4865ca7ff0e8460f876508254ff60a3802ea7f71ba42c653f98f02) (ReplayFast.packedGroup 6 0xbae63d82ee82471c04036907105d6048a43bca1f10ed34be9198f3898f71d641ba47018b8a01748f79211018a1bdc3808d2f04f11c061bb81af242241c42e283c70eca180c3228c7b0e0246bc84e830722cd36f62718b4e9a5f021c0ce4d2d9506138c53e44959d763cfc81f849514ad345e35f92428943128473b4c7b8eb618fc03e8731271e1a6437c4bb18ee614b45d84c4f9e3a092c7174927a3d618e44934b99860e2e622b8c57125192fce900836b0ed52e669e0854e96cf0ddc1d080cf21c52cf68e58b3b81d6426a493c0e104ed22367a0848d1ced1a7616384990cc11a6634c869d0b191ac61ad836c8d2700f43494695886a2952349d24f071519b621d87b4824701742e286f720e248440d78377005e048c06f81308b5b034c8f245ab820604c22b6d1eb01c1154e06280890339154623084b48a9f2d545d18b67174235b45af4501967a0a2450a44f996820a2450d446589c6135c5cc43fb96760a2450943f984a24c8a14fcd2d1caa122c72f429d84d2382a14cc3f1006e0e220fcc21324a9074619180ec80070f1c001933d034f28ec23f8491092e069c0fd81f31e863d342538f50834f054c1008f731ef6129c7bf41539dc63b6c2538ede800707c4996800282031e048aa40d78a8e151427c84b4813b48842a3401188ca1512001c3c5078e28ec76c86b1020207ec001809d007e42f4008409d82021ac40fd83c7147607e478880030b563bbc134850107623c8404e916f025e437473c8ed710061f5c446409da372304c1488a3e800704040fd86b1078e0f1476c8a3b000600462a78f4c800704040fd83c70d620f1476c85011be60ec401b8387100a20b440787a300063c840398eef04b206c43f08011002a01049538e79062e0c8c78180d91b7a3d44621829c80e709045f94011820207ec1e386b1078a3b642808df3076200dc1c38805105a203c3d180031e421d14403882b01a607e47888a3b00ba0ddc008802f00e6027c04e823b051a090421e8eef0aa2154c304808b01063b5c1fd83f90466035c0978e7881af4dcc78187e11a5e069c0a980d90f0e013c0e8818f01ad08ce13d908902db1cc49c740d79a5e4dcc1198f03062e0a7c336856c802304040fd83c70d620f1476c85011be60ec401b8387100a20b440787a300063c84403882b0fc2034c0fc8f1101ae00940978011013e2fcc03b8eef1dae182412c8d3917c636f425a40119db2034c0fd81a704760a34120843d1dde0fd4953831706463c0c0b681d1002201dc2d6416d853236f4621400381a600dc02e8377049a027c5f9800300e601dc777815f02b23b5c0d886091e9a39e469c804125ae3d0c01784eb01c64b0478141018d6214041e383c51db228ec1d88ee10b26081432683851e222014407880b100e41ec40887a310ba1e3441581011da605b477186d50ba6159c34a82d1124d05b676983c5078e3b6451d85a302da08ec11f8ecd0a9e18245d38ede82db3b4c1e38ee1078a3b6432683b102da3b342d58ddf006e034c04f843d00ee0fd42d6c0e11dad16ae0d8805d06ee00fc03f825b044600ba0b6c3c71dc20814788800d078a3b6451d83b100ba0ddc10e8bf31bbe00fc0b6828510e604b476b90dd082249d48b7819d128a052a0b6cee10c9a003421e83f50a9e437476f8ed70e7e01e44398601222a0f6c1338317063213ac76785450cee05b41548dcd004a033a080c3b1078e14043588ee10b260e14403882b101e1e8c402907b078a3b643268a3b0d263b3408085ab1d021d041318c7b1dae445418b83630a9e05dc76f45ab8e82168c02e823b0516090421e8ddf07ea153c01f8c7b1dbe05dc54a862b02d615141d786051879040635886931d9a0cec1d883c70a023b842c98385100e20ac3c6880b10ba201440883c51db2193468b8a3b1dc61b542e985ab02020a2c120843d1bbe0fd42a8854f21ba3b5c03c85ac82030f1c3588ee114763b8c36a86931d9a0ec42808593070a203c3d183c51db21934627810104c63a066ef8bf3806e4a12080c0a117e204045f94c4f878e3b842c98ee307620e14405885d1476203c3d1880520f608147888c4f1d9e04bc0d983c7078a3b6402e83771cca12d401d909d01d64a1418b8ddf222a4fbc76b4693878e1ac41e286931475313e93e8927825e3992349cee1040a3c4476c854f1dbe1d1449345ad8daa174c2b285670b5a0f6c87e8692924f096490192df06d64f9a358c501078e0f1476c8a3b076201741bb820103e6403449386b11eaa06c4627823b049609247018f610a9e00fc03f8f7b005e05dc9624c4f878e0ec452b8e81189e3d82740c2cd025e3a02627c25901421eb41918f59057a36f47bf47ad8c12313a358caeb101e1f343d1880520f607cc100803d047a295c9428e0321ba3b5c88a83170a9e3dec3588f6104c61d140bb83628d630b3418c87ad1d023d643588f7e924f14041d883c715d6203c3d18805102207cc100803d078a3b6402e837707ea3cd48bb907f1ed63b5c9b18f55047a295c9428e0327de06cc4938f5904c60ad47b0528581a64a129b1c3c7076201741bb81b11b2a022c7019213005e092c12c804114ae3d841668e809ed74a047aa8d951c06092c7b5517787ea033420880c722ed3cd61fa850107620f1c575880f0f62201440881f30402403401e83c51db2035c0128f35019a))) (q (q (ReplayFast.packedGroup 6 0x8ce1438a3c834f0aac02e800300e2010c020803f002e0054010921125260414178810705de28ec09689cb23723154317819d034e08cc5d983eb1dae082620392dc834f04140d38c550f0a4a4c91d834f0c2e053c10486131dae17041f5876b0a061414268886c865b3b641de80d307e229b2178c0030f7a16e4082802125260ddc8b086590b3a195c1d0908d21424fe4027871b05e10aae4e582aa85e3440c391926d0cfa4faa155c05d000601c401f801724224a4c1968b4109f2286c4fa8ba116560414a05878505e22ae41b987ef16c20d3c12c8b6905562dfc14b80971bf209a4702432d80ba000c03880412526125403e91c50f0a0dd41b985cb05ea0cec20e84e506a20d4c54a926d216e102c83c8b3f065a15143b58db309721abc264846b143a285c28e8a1289cb000c24a91c50f0a0dcc03e802125260ddc27287370ed61704936882722e1139624a91c50f0a000c949807d24220bc402e8071002e0aac2e5841d06e60cec1ba812d05ea010c0208a9506c649b485b840b20f22cfc0b78db3097218cc26886af08d6283450384e5142511ae0d1846b19b6138c5ac86e1170118ce33c84768c271874082837724da46a438c88268b97186432e45c986aa45ea24ac05d000601c40218041007e005424a835b0b9205e2178c11b060e15441784495800618649e0838f0b96283424a8437083a28640828c548b97000c30c93c1071e068c2e5861308720f0c5d18ab7133e2d522e5c05d00e24a4c0828c550b9618be205906c8c3316e48b0461396de0a2459a45cb8eee4f043c291b906ea0cec1a7812d060e0674099861312de172c2738b6a8c272aa48b48aaa8b97068c4b78b8121322d9224aca0d143a281c4f887b5092a282c50c834f237117260a0929e8aa31704364926c8467092c12082328a670c1c8a941a98d6a06a2280c1350a560d0c04d9162892b06841e1c7790b9a139c1e14469955e1ed45b1445f955a2aec6b68aaa88232d8c6b68b7288030b3407d43cd8a2a14ac2918b06874b14b40d091988743170435e926c85df40349788f108467484c76681fb1ddd074627d8722838b2ddc5c08b4b0a662ac2091ced707d6041e08381f32685041e70182011bbd041631e8cfe8007272c00140eb86ee0e949519206809f180c302876a800701b4091800301d6013c50c8ba11222017408383c5071e0ddc0e28b7d020a47f46d893af1c9a21241e68099012e208c5948ab7080204f45c28411214a0d6c30941058246000c075804f038a2df45d087771432068c488838f06ee13742718b97171e0e941d0811d08be2e1405e81050c322e8c294855b2482212c3a78867250e1ca2082c11d00fa4714314827b23da09dc9ee90f90326031408281d1254d0716091800301d6013c50c8ba1020e0f141d8842b086a2e141d091eb172e291c26e932d272234ba027c10701d6048c00183c5078e0e3c1778233038a013c69d863d18a9013e507861f143a22741d8838f08d2285435984dd0fd63db481c884d0b62164c41c92b3234e131c42f804f0e4d07161e283c70b96048c00183c5078e01740e2923718a907163bb81a30c3e0e3c1d08d3b08d2241c48188f7122e02f431b81c488d30e841d286170c3a187c1bb933f23521b0488b8469262e14fc24a8b77170648f45c6449589c64ebc81b8525170111ae5c9907517190bbe5bf85cb143610d40d189f516822cac05d861f174a31543b985290c5e18f46658b86820f041c1e283c705de31521fdc07b0fd10bbe17782630eb60dca177c10704670f141e3822f80fa3152083c03f01d6048c00183771222041c03e91c5044647b2083c123000603ac02e803f12220ddc131825b06da0dcc0968b990eae1d7403d8337066603a401740eb8c92048c00183c7020e13e48e28775046603ac19d834f06b608bc5028a1d140e282c4f886330d161c2418f852d133e2ec43508a09271a193413486d3060e3d6a117c28916862ccc8c68aa681d708cc3248107238a048c00184f900ba0dcc1b682f500da0c1c075828911ee2d0c5988b2f034610ec3458d6d19b2267c5998501154e08bc5b340eb8c92041c8e283c50246000c27c837306da4cb4097830700da1d5c11983c700ba0ddc44e8a1d14123cbc6b68a0b045e00bc0a28335066e03ac9c28d95096a0bbc1fd42338c92041c9e091c4820f048c083877f278201f413b8d7f0f59041e0918649000601741198ba511122cb40838307143d08ce09191eb0c92000c1c78233143633245c38631017a068c920852916fd08ce32481231b9a08cc59e909b23961a0415491af0c5108ce6e6812323d60f14324800300ba0e3c1bb810700fa08cc13b924d016a031430486250b4601b48f6846b092a0a3c32a8a1109c61a24214903a892b280c5908b23034610ec318937488d748342a841079b9a048c00183c5078e01741bb83b100da0474083812f06da0dd412c875b04ed041e99691eb020e096413b876509a2433c2e486752409041e8d7823b23d60dcc3ac875b09a209dc926822b08da11ac23090cf04b6184c9028545020e4a445ba84952075373609191eb0c9201741d78c7b8ade4a5a2e4d291169a281c21685c89753166c3494a1fa3d64a2c5d483af04f617048ef474b868241d2380cec71cee0af474b42ef9d82459472f903b0e964c7a091d071060e17148f790710246) (ReplayFast.packedGroup 6 0x231409b8425119218fc0d08613117a14442c3857506a623442a187730e0e371420e842318aa22d42f487ff0d4a03bc25a458b830a226c451865506f60de438e88c5026e1444389858a884b10944e588cc8cab0d1c45444258ef214440c2889b0342184c45e84290ab62144318837706f619544588365084a228c382885b0d6a1acc391c8ad24522302382c70927822342212c65511621de428881851136068430988bd0852156c4258713084a45fa32ac1851136184c45e8429235e228c1bd83790e3a231409b87790a2206842ad884b0e2622a428883470b1720bc212c09b1171061630988bd0a22161c0168425115a0d9c0c288cd0eee1ad42c588c90c6210a4391884910ae1c1432a88b106a24d12391c7770aaa1374394465586f20dec382870f25a623122c5c78521f641bc1b9872311a1061628884250b061e0c91a858b030a121ea05906f0fbd061628884250b0e00b415387830c2622f41bc88c90c621de42148487192e465445c88b1030a2312243c5750b0648ec3124425884a436c466442591520ddc1bd922911821acc26e8777060a227c30988bd05fa11dc46484290b9e121c2aa427384e6109423b88ad0caa272c46686b5084a1ddc30988bd0b0e00b41bb837921f619d444d88c50a3246e419d913f06a622a445882970ff23ee41ff8fbe8cab10943c2837311a2272c46684250f0a161c016857500360de41bd833b0e461c748d7906f118a195444d88a9054e1a9483b81a10d162a3c4d4cf4f05763f32391c33b115a22c418f88a8884b272c2128723120f01bc6584723919a109446487230b9e01bc44f4723919a1c8c45f85870aea0dec483904909161aa4829472391921dd430988bd0c620dec25786850e461ca62a788c08e470de41bd84dd0d6632d46e18d5d0e462312212c6130e52233465288c9116a173445e8425088e4d52483c5270a26226c1d088c48e53008c00d923500e109ce394827291131ddc3bc89e690db0db479d85750b060d6c31247e986be44b2394c72921f61d3e2ba85830c551d2e28b89b28e5343eca0589fe84e700a400d80ab04e51c8e38285068da73d3c78082b31e1d142670e8e6284e71c8c30983790e52142433a8273088a10d436980971c820fa472742738efe187c3a586c1005a008c01485830afa1f7c11b814f03da45d40cd819706ea0ba4139474b8e6e46e233ac37906f64b92284c5750b0618ac4ff91af086a46e419d82590e9645d447881930a1219d23a5c19f0c2610d43a78999131a41d43a58993026614223a7c6130e9e27241d2c70907491d3e09a874b812e067c1bb837906f614ac4b78e471cae38f486f87770ee60f3c25e847f13de278c4ee89d50d7a4872394c6130aea160c4d488e10e5218ac4dd91af13161c241a2842b07491ca6391890527820a2c49447238e4615d42c186270c561b043ef820d1e751c9e4b088db12d21fbc9f2825c8e474f048d689fe8e0710ac19046e1a34a3712364c6c90c924f044ff46d386f2238c470923d11d11b2632485750b06189a360c77f1afd1a063bf91a08ceb236c46f88e903461d2a32ac52d0a2e23a2319c52d0a4a2392317c09726e118661a291508c2719141bb8379019a106a2e5c37b0aa1133635e84cc8b830ddc1bc863d08351546821848b209d153e1bb837b2599105631e84128743050c284417f91ca46e40bf81930286273c1bb8379074210544de923d13590e864e8817f032622fc1bb8379088a0a241d0451d8a2a26b2282c0cd20c10eae833837282ff05fc4b243a1a0c225220bfc17f071f46e44ff417f8b0e15d42c190ed0d5205fc38b9219224a1d1c12d877d0c4d05fe2ba858721da1aa401682a902fa05fc932812f05590bc609a81a10eee13745c5884d1092212c43c87f70e2643540b282b1057e488a116c30d230d08a69ad8f1c834f047417a8130824f1e148dc8bf306e9000e0938003034e0bc40829293045215e42e085c50fbe1c0c54a4229834e000c85b851d23d5049e1788003034e08a4a0691750b8a0414926837723520e8411690710aa20e3c09391a327c201741d5841728063ec21d5c05d00e2010400b825b0cb60eaa23bc78508d70c1c1ba43ab8aa24a4c30e861f04b2184c9b6853f217606040a7422985e2000c0d38105074208a48f587850882172a1d0d19323d64c32114c05d00e2005c082929307421e043b593eb023a19e4235940d019a42e43de83ab04521be423b925f2412440a235d0892346141483842f180060bc41e1c9cb0bed0e3e00a8c3085e3000c0d3849505e24a4c02e838f0a3a47ac235930d075632540c9857b04ee015c00b80410c3208a415491cb078511de38a8a7f08ed0f0e114857b0ade272c9e0854f0d4a111c82e929107851866001929300ba069c23591eb192a09dc1d585c1018a18649fe920106e518663bf93c88a3b017400180710082464c8388127075114169f5909d2281140e64593b28787281c5aa8b490fde068c1e144e589ca0b3c74d44e589ca39ec15c8e6889cb0adc1688f04892b010c618446ba3d6325413d440b8e761cd43b5432da716151a178c00305e2464c838812700ba01c402083a885e3069c001929300ba47ac64a827b0326015c01f8a3b020e110c19642ab9e4207ec76941a7800601749088071007e010c15581a7139618640838a3b08923b641de80d314ea)) (q (ReplayFast.packedGroup 6 0xdec17187bf0962161c2ba874313961a923dfc02900360de425680ab0e971ffc81642e380f20b8c19d87dd11c21d2c34287bf0e8226ea3a5c7dd12c20dec3a5882f025e12d2417c02d003626b43f8c10d090d1f761ad89288f7f068429692ba8e97161c01683790e960b241578fcb20620aa45758317064620143f88f9a8e97161c01683790f7e0aa457583170646201483d874a8f7f3e9c15e8fec8e973f6c88a8f8885c701e41718aeb101e1f346c887b1007a20bc3a587bf20111d2e2c3857510da26ec35587dd07421d2c80247dd88f605441bd8fff095a1f74753482f9b22161c0168575105e402443686ab0d4a26ec43784ad1d4e0aec1638fad0f3a3f42437c8e10a5a4012436c37b1ffe0de47fb873f200a19d4831482f9b221efe164886f1fa204bc75347af83e20b3416080230aea15f464191431d421e443e886f51cfa07dc76243d58ee629a205dc0bb11510b8e4b082e307a91e7618682a686330dec18c43d5925223841a589bb022a251c45c861f051226d2171c07906f20f541718aeb101e1f346c882c1059a3f6c0978eb287ab0dec575880f0f9a364416082cd06333f940978ebc85c701e44b081a50b0e00b41bb837906f60b0416782cd0632320c7508ead0b362bac15482a7100a203438e922905c61e244d989b11cfa11442d98c4707aa1efa18cc5870aea0de4084812f0a9e26b47f689b10d5611348ca89b2844b0b041668fe9025e3b0a03cc31912520c64112882f1e3a0ddc794837b1e820de4799858300f237bc3ce886d06d91e763ce87a31022203c1c4856100ee0f6495683f71e8e1ebc79c486d86f23ccc03b8261025e39da03cc07904b63bb2417c03b1cee1e5e097836c844b01e47768259105d01e618c83791e66161c01680790c021e5c3ed8225222a0c5c154886c915b00b400d8d3090db099c011857d04d23b7417581ee8f2f0de4799860100f20ddc794837b1e8200b42c1880d0f2e0f6c1ec84ed07ee3d1c79c87af07120e1401b847b111a415c6f747af8b2e21b218cc37b1e820de479980290b06006c1f483eb07ce3d1c6f78f3916ae098c12d80ab11163c7477681511cee223401d80db063244543ed87af101a03fc1c582d110db21b47a5431986f23ccc1f58def00522d5c12d8eed04c63c742c3802d062e0c641548efe911700a400d92a090db164c7a4873f1b8120be1bc8f33005224a45ab882e90b7045411a483d9e6620be1f58dee8fff0fa41f98e448ffb04544a1436f86761e0c1b747fb8cb2189a0aac2c705920abc1608ead20423edc7f992c706460c5c7c6823d02aa417a3f8d07b22291ca62ba801b20f91c162cd905e8cab397c1f590308c330de41bd848b204d162e1ad90ec890f0dec8b2846b9d8e123482340c38a2a030a18fc09701a909ce1bc837b2355063e1bb83790829061618382eb02cf0c8c1b6411584e604540b3818f063e06121d5c351075510b67478e9a863f43ec4ff4185830a063c476831f05222352212c3c9088d108e0978c42863f0c3c0c2818f11da184c471842d11b6144418f88f10e8a44b218fc37b06ea48d41b6875911de0cec17c874909ba445c473418f85ae063c18f91ad11a90c7e2ba858321f6502c315418f8f0a008c2c1857d03e207b424380230afa07c40f69089030a184c47188db085646e419d8f3b05ea065c28889cb11de063c3a4842311e1063e1bb837b09ba133c4734167822a09cc0c285110aea160c0b3818f10da0c7c1a6c35b0c550d2617481ec863f15d400d834d20ee0c7c18385870aea261c4ad834921da0c3c352898511fa1a2c0db8f22869b161c01691af06e60aa41a68783281610941838980884b43dc4258867060e261c4ba89850e120d04890434d85d6256a18fc3071241063e2c3802d11ba0c1c79d818f235e0aa4175418f8aea160c31241678efe43ec23588dc822b09cc2128167235e06143098115017a27244c689cb031e258c6b689c6822b059c8d781850a2204540c7c19f0a22161c01689cb0552063c1758985130e256c4ba876f0d161c241a291e5012e25e2175c30702360baa0c7c02d06f20dec0998137026a264c4ba850f060e046c84f4115a35e008c2be837906f60b5c08a8133026e04d44c9850f0eae1d848d0837303da1fea08ad1af033e184c1a688551396063c08781150c32162c4e583450caa0c7c6d589628cab36ac4e3461986ee0dec2678990831f161c2ba86a506ce1e640c787b30fe21ff430c899912ba0d2c8808165131e03bc8a146198c3225cc4f782f9247d18664458e99052e1fbc3b78618869b0d9c8d7819f0f36043c08a858b13960d344b389911ada276a2c5c54f13b90d361bb837b099d059e0c281670a220d3404b8928869b184c49580bd1272067c215877326e1059e0c2861302ce14441a6828b12110d3604a819f08560a2c1bc837b12320d346e2884b0e26442c4d789010e3a243a0b3d1ad02cd10861bc837b13121c744d14167830a1444309828f012a0de41bd89c513d610841a6816713be1c741d2899682cf067c09b81670e26212c41e4421884226d22a1c1510a89109613984238efe1d141b941858a22061444d84251192108c8d788b10e0a150c0d0861f244e23422a1c61326c1108e21288c90f0a061421183730e8a0d8a211c8a3084a23240c2889b0caa162c42591b9030a226c1bd83790e3a) (ReplayFast.packedGroup 6 0xdec8048fff1fe6401c7ae8f8b0cc616bc1348c7c81a301e400d81f924c60db205cc0790b0e006c2c980b9042e084c67a9263200e0dbc896920481731ca403c40a382820cc204fc0790aea006c83e809f00de01e4109892506da082c2ba911304a237fc3fe409f80f2084c10b83771cba089404f8ff3076e401a04fc0790aea444a03cc02900360dec03c8167013e055405c81f101a20edc0518fe51e1a3894944888b1fa210040d240a383e200a400d837706f6086409780a31cba4114762928901f60b3480340d186ee0dec80d8f291fae03440978ff308023ab20aac09f00f20ec42ba857d06ee0de41bd81551e663c3405183eb043217d409786f5111a450c4d6415580f205541db809f0762008c00d8379053e40bc9f68fda853f01e41d88023003642ac2cd803700f20ec42c380230aea006c38287cb101a360423d8071053e04bc18a86a9090d0a7e00d80790762008c038809f06ee3fac10882e2834b3a8410c8ec482ab027c03c83b10b0e00b4011801b06ee0dec80d8f291fae01c409781f10616086475682a7203e12348358fb681e740541d983bf203d02e61d88023003601c2051cf29076e3d2204fc2f502ce0dec11281550172027c7a08f1d05fe198c3a18f4a813f158c0aa816706f600f40ff905f0f8a1f2c3d0880d013e1d147ff86630e7e402204fc0790b060ddc04f8ff307660edc7fd8dc1200d027e2b1816700f2027c1c68d810601027e408856b0ad2059c28880790052006c1bb837b06fa069480d92891caa01dc1ec83db0146027c1ca81370e1613d40cf8787108a03cc8ad41a58cc60d9a0aac16700f20ddc1bc837b204e40447998ff707660edc0ff9023205e05542c18dc082ab00f439287432062122c164925681730bd4112816702aa0a7c18c80b90e8a3c7205cc037034a166c0ff905f0f8a1f2c40887c30f42203405c431982ce0d342cd803d06310d36014801b1e3a4a246f7431982ce1d1403c802306ee3c747f98e2f034a07fc1d983b720be3fec80387c5108e1f0c10885b31eb90a7e0aa82f5044a059c03c802306ee0bfc0d2859b007a07fc82f87c50f9620443e187a1101a02e414f8ff31c5e0ecc1db85b31ff6401c7ae8211108d0a7e14f83018052160c00d837706024a246e08e5c860300a400d83792512373a14fc02900360e34944847b0b0e15d41bd86ab053d0346014801b06ee4a2471d40b982ce144403c837706f60fac03b80a3013e0f6c1ec819f084e034409b83930c6a101480d882501724e1a17fc0790b060ddc79483b3076e3ce46e08f4882ab0bd411281670aea18040aa8f1d25d23bb20aac07902ce0bd41128601069a17f42ff856106320ddc01e81ff20be1f143e587c9105a20343fa82ff05920abc0aa83b707060e041b3838d07a6115426183010b0e15d43668d5d0d4a371a1c0c3b70fea0bd41128601069a17f42ff8561063200a439d8381071a0f4c22a84c30602357408a8d8b24de355a1c1c587005a00a416b82a7022a3eb49378f8087030df48d0890486cf11ec2c385750f7e1aac4569008869b15d41bd8fff25d23e5217fc1ff007a158482f87c90fea17f42ff81670a2201e41d882d906320bd411280230aea15f408a830305fe272c35a82d706ea1d540f7877f0f0a219c2f7872f0436246218cc2f50eda0dd2171c023003601c410d89cb1e76329216cc36705fd089619d836c83b3153c4d84167803601e41d8802300e207c40b3837706f6089489d8485093a127c1c083832036411c75e831920be0edc3e290450f9e08447b880530b66076416b82d910363f0a112c01b00f20ec4011807103e2059c1bc837b044a409c7a083e905c5089600d80790762008c03881f102ce00a41bb8379044a404479983b70b3600f4817905f04221f2c7b4880d00a616cc8778c6504d239147c8825b16ad089600d80790762008c03881f102ce0fa411282e38b36331a112c3b10046006c276822506f612c409780710b0e00b42be83771e520ecc1db8f391e92084476e805305c637bc01b807708a63bfc153866925390b8e276822506f612c408491d2844b273c33a83a10c6627520b3c07907620ddc7a3901d076e413401e859b06ee407401180290b06006c03881f10432084482f8fe91eea1f1402985b321de1f3c1338a4503b208e416c81671f8d01e6014807905c60e3c1a686930f4e1ffc5ab8263044a40123ffc3a106f6145429189cf0f5f042425847a78742023c4b488a90a2a1e9a349c34d011e0b8c288869311521e9e05d879d886a068c3d340bb817a02ec4b1861312791a4e1a6838f02e601e42c3879d0fba166c95f873f08f61ebc349479d869a0e3c0b9817700f2161c01685751d4e0b4c16382bb20123f447d6873f0f3a1a923dfc5870aea11ec3558486869b0e3c17185750b060de43a587bf0ffe1d141a647bf85c621b41c780790aea160c19d87bf0c4620be32d83728f7f0cec1bc874b0a7a1cfc39d8655059e2594243812f06e119561bc8654871f0b8c1bd87bf105e12d409791d310da21bc896838e90df0dec25a812f095e15d42c187450c46196c1ba486d86f2373a417c7bf05c601e401680290036043424389650fba02ac1bc874b0ffe1d142a347dd859e0b3476347bf85c6161c1bc87bf23a64afc3a547bf85c60dec3df84b10fba161c39f90ed24091ffe1bc8bb48fbb))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd426b84db017626944ce80d1044a1d1439d9404844b0a548a089770a8a13ac210829712bd034614a914112ee15d42c1853d021218ac4af85c9052e262205dc17509ba135c2ba85830602188c3a280bb063214f412140bb866205d42ba85830602188c3a280bb0e7e136c26e84d7006a034404b8225056a0ae46fa430182ea137426b83310a220ddc1b783cb083a10fc1c181a11396274c4e388cd017a025c9b883010ee60f3c4f7853713c10e0e0ba84d709ba0ddc1b783cb0cb6272c1c143818aea160c1c043838aea160c4e988ef0a7a0e0691d862a86df05d426e83310b0e15d42c1857d0bd2196432b818f119a2a2c1b78097013223bc91d893486df0ddc1bd8e4b097a38da1b3c289022a272c4ab433182ea13744e589b686030ddc1bc837b1c6a12f472141758a9e05d217fc4290c62193a12ac11512a105d60ba89cd044f138c17f41758b0e15d4113833b0e8a272c4ed825511ce05d418a425593ba1dbc1bc837b0a861c744c889b1026a25bc4604227a1da276c11389dd0eee0952113d0ed044e239c01a829513621c944ed85870aea0de44b386a506961a2c70b83eb1ff1095611388e7060226c2113c36721da161c2ba8330806b161c2ba80350a9e089c12a88e706ce0554876833086d3273427189da86cf14f40aac9cd09c605521a6c4d713a9095626b803509ba090c01a8227063209542c38575066200d4876433182120c5212ac4dd006a089c18c853d04a90c6626e90ed11dd0a7e48383ca844f0a7c26e8226862b1a948a14227853e153c2718777139a26c40d081510a220de41bd830113ba151438e89910f720d1474c8709044d0c06460853713ae04dc2888097086a058c077873f22850b6e144811512990a7e01a811521da255c8dc89e70512233212ac4d7048743b44e942278fee03bc44191430d0a1cb2112c0290b060dec11284bd1bda295c11d8243022a08d470642258052160c1bb8de714ae090c11d885b1c11069618382a6817702ec1f5837706f6389c25e8e2c82ab43b44ed40d1a1da233205dc37706f20dec7f884bd1fe900d62a780bb034a161c0168575006a22b44e680d113a61d14355822502aa072c169830081a3069401a84dd139900d62c3857501a21b3401a91430e861a9201ac0d102ea00d426e88e6806b02ec25680d1034a008c2be8115006a07bc0978587005a0a9c1bb837906f6089c36c8f571c2a3e847cf8fa51de6014c2d983b5062a12f48d842278b0e00b41538fa906020be44be4035805a03bc19d858706f20dec18382eb055244fc01a89dd0e3a275c547819f11810346068812f01a2450c3a185870aea1f9a068c0bb034a161c016837906f60b6c12a82a705521c7401a89db1a2e151201ac587005a0aa41918317054e15d41bb83190e860344352829f044e0cc41a680351c3e0b1c6ea434d86ee0de475582c71fa90cc67c282c71d0d0c562cd8d80844f008c00d837706f239bc7928ee91bce00ec03b83eb0c02090411387db101a0e1c40083b11e5601c410891c6853f15d42c1837906f612f414f83311cea3cc46f68eeb076a0fac401831510090cc61bc837b058e376475880351d110c662c3802d05520c8c18b837906f60c6419884bd205639647a280351f2d0cc61bb8379202638fc7968f8f006b01dc1f580350b360914300834d07190c661bb837906320cc42cc82c91faa387c7c280771b020914300834da5362012198c37706f23c947748de70b2e3604402907b0482445218cc5750b060de41bd84bd053e0b247988ded1dd6165c6c088050e8a0c5683d92f522290a7e1bc837b1fb23c2c7118f8700ee0fac1228601044e0ed43eb8aea84ab02ec1bb837b05fe0a7c0e584ad06020b2412a430186ee0dec7e284bd1f750bfe4e589da85b702ec19d85110b0e15d40ba85390a7a450c352868505b60a7c4ee89d70ee608b4383897d0e5a220c3fb91f706a2264216dc587005a089214fc37706f605540e582c704ab3e7c25e8fa483970ddc1bd8efd097a3bda0aac37706f63a5425e8e908177069428881cb02aa05d405d854f12cd02ee19d8587005a0de41bd825511b60aa438e896909b60bfc09b80ef1152067c05d81650f660b6c3cc84bf053d0bfe1b482e3822a24f214fc37706f638e414f8f2685b720fc25e84c107f90956097825506ee0b6c25e8ef71f3e3eec01e86d921850b6e1bd8efd0d9e3e9214fc09514ad09561bb837906f6137c1da8fb31dee3ed470c8fbb0b36198c4388d8082ab072c0d281548397161c01685750e86034435281cb044b08b415341cb8b0e15d41bc837b0d4a13344b38225097a386c0e58fbc844b0ddc1bc8fb31c32072e1f58960834b11ec016801b06f606946988ec0834b11ec2c385751935059e11e824b1c1d05568a1896481f701e411d874e81a312b445640b98b360b6a04fc11522d501e603c8575003641f405c8379013e3fdc03c85870aea160c2be801b042e084c8178fdb04be498c81886ff0dae24d204fc0b900f2161c1bc833b013e40c40fc836f225a443a04fc37706f202e4808809f006e023c03c85750afa18642cb80d1071a0e2c6e783b1076e40bc10b881e81a302e430c837b06f2409c331809f00f215d4407880b0f62217482c8eb303963f6c1628591173a40ba05cc0d1017201e42ba801b20fa41dc5ce82130416097c12a822506ee) (ReplayFast.packedGroup 6 0xdec38e898a805b043c016841d031e08e203cc3e71c8d00b608a8523005a04540d285870aea01e435180b30a7e151c1548757070101e601a8115005a15d42c381a50d5202cc03c823b06f20dec05a902b09463ac40588e430e8a09347fa40b584760de4245848d1d6a02c47248745049a3fe2059c37906f640a42459032816305cc058402d822a148c08a802301f60de41bd802d0e3a1ddc0598d4904e6237c09983eb02c603dc4ae40b381f6008c1bd8379005a1c7408a81a50b0e15d435189990d120342016c02d022a069401a85870aea02cc351853f0b9502ce01a810f0c260694014858300360de4059861f046a02b489385410e9502ce08785c1016a008c11288b0805b043c08a80fb034a161c2ba80b3138200b429f86a90c3e02f43478962817b00a400d837b07d6153c4df844d015a3962016c0fb0eee045401a802d13921a243838174805b008c4c6810f022a03ec0d28587005a15d400d837b0e2e1df435489630e8e1a3c1ac810d229102ce1e780fb0eee00d42aa884f0c5a23140598931017a068c0118993021e090c18f88e884870d548dc4225806a090c03c410f8d920dec1bc8023132e1c740d2810f0a9e4ee2087c6c905b61b24444811506f60de401189970e3a277c28d80fb006a1acc1238225083a155441d884d05ea20e441a84c5094a043c990422581f604543648247034a161c2ba86a90449091e347896c844b0de41bd902b07ce40d20c8c02301f60cec98d895d06ae247a08ac1a5022a252445f8191050224b20bac52907ce027c3f540d1806a172c2a380350caa05cc243402381a2008c1bd8d4902ea0694472801b006a161c01685750d521fc20bac0230cea144407d803502ea08943bb81a1229a212c3898bc712c108e621a841f1179089607d877702ea00a4011801b06f635240558273026603ec0d28587005a15d4354810d044a22a419f931a844b045401a9379127a1404144891f09ee25b20bac02304e604cc07d81a5135a22fc3bb896f067e2592011c035004601e446280b385020952011c0fb034a08943bb82e3022a0bb441b80290c3e04ec387801b015a08e48d680b302ea008a11cc0fb034a00d42c3802d0aea006c1bd833b06be1504354810d22921a3c39388a880471ddc01680230052006c494891d11464e4c47a84350346248442081a912560b844914175a2d600a418b8583047205d42a7894c82eb087c140889f02ea073c7a98df7048d0bb630f8035135a24b428090fb11c90b8e289851c85b7153c4ec40c3883e030a07dc8cd01f60a0408a895685530de41bd850f25aa141a121c0990f3906960d288cd01a21dfc0d28243235a210c4f3828f126d090e0d2811512ae0a1448a41a5806a06942a7824300f22304037828b1219090e2a781a501a2090c4608115129a0c1c6d48281125d090e0d2854f134203444be824305c61ad44d088c10552243416d89d90efa4d1c220865c85c70b8c21c88c085c7184c4a681a90d022432154c5d105f6489212ec2f506e9089601a85750b0601e411d8626834b1ddc0d280fb0476034417685870052006c056822505520974084830122120602154c281022a00d44a3893d0552254212ec1a505c603ea112c1a501f60344176853d044a0974171c1150502236212ec035012a0d1c140811504ba2542112c28105c5069607d877701a20bb401a88c5034a14f444d88b9055222a20d2c0d105da231407d823b1152089444d82f1116204540d2430186f6042417bc53d096d0bc619f851905e106962c3802d0b060d4c89781a522590bb629b867485c310fc0c742a9868e462a14fce671d0a0af474540a386a2028a121c5750afa089e2fa91ad0bdd072e79d8624832300d411d807882ff0d148ac417586ee0dec39140fb806a01e2068c03501f5027e982884a806b153c068809f006a161c2ba837b09ae13744e589d311de12bc25880ef0fde1a9433a89e102ea0cec87c4175912a1edc8be877f234204544ab8587005a24548b58155130a046c18382ed227e44b20aac2f705c1034604f803506f20dec4738227139a12bc258868501de259c0d080d10d3e2774296877306964dfc4eb871d13224b1c3dc9141052e25f2068c09f11ce089c4e681a106f600d4258896701de12bc2c3857513b61a944d287770cea275c09b851901a245741a393c1125d034620e8155031e064204fc03506f6090c0ba817f139a3afc0ba8243006a05fc068806f0742275c4e68513013e25f4486896705ee04bc01a837b08fe3f9a04fc06f013d05fe01a824302a2161c01685750b06135c0bf81cb09b6450418686bf133a0aa497e835906aa189204fc09f238d072e01a824302a2161c0168575003605fc4bd84db133a01bc485829f06b20d844c782a912ca41f44968297036e072a14fc243006a136c4ce815102fe0cec1d089cf069a27fc1bb85e9079622fc20e81a320e905d6121836902ea090e01a822586f61eba0aac377053d00d601a854f02aa137411289cb13cd08962a7815509ba0d9c4e5854f02aa13744664035806a00a400d80ab02ee46e20aac15523a600d20aac03502ee055487685870aea05cc29e83148323230421589be817706440984035817643b401a417589ae13744e940d1939a13844d04035806a15d400d907d0a9e01bc4d240bb806a15d42c1874504be18aa01ac1750976)) (q (ReplayFast.packedGroup 6 0x2f41c08019004e0d3c8d6828511fd02f60488383004e0cec44c88af034202f4461835320ea233a1c6c34f004d02461c1837b00320e341428091235a234a048c019071a0a141c0837b004e0cec0d681af026a187c1c787b5122e02444f6877712de26e21c7d1b712e10e361c0838306f6226430f88a70f6a233a1c0c38106f50e0e1bd802706b60e063c291a103210dee0138019118e0dec475828106b624ca1bdc8c7004e0064140893306ba0d3c4f4896b0f6a26521bcc35d004d0dde290933a827b04f40bd43719e460afc77a436f819600ba10ac1a326cd028e29c80a2839308540e440fd8002002c07e43698eca1d6c37d4367895244c21acc5bb035e167c378908b0ce2184415843578b7608441e485f2827f17742af85da820316f409f401b803604021aac01b0b550d3600d86988667006c8f6433180361792072c01b01c90c7e00d869a8637006c38c414b8036052a18cc01b22a90c5600d93d0827b006c09e431180361882081c01b02050c3600d93be8603006c9f442f1803646a2115c01b04550bb600d871a80cf006c03342e3803645c2170c01b22390b6e00d887e85ab006c87941c78036071a08cc01b0231049600d8124805f006c01742b180361632156c0e107be4edc51c42a99ba60b4c70942739bc637d2138c67d09f611e2132c037070d09863b0865c83b306840ec425586761392039c3f100e5091e01e92c2848729ec53741d384e2074a11cc59b1a8d08d610590d0828f051c23742258036099c00c916c83b31dcc84c41d38c1a297a0e5c23b22bd06263b9922e82cb1ddc41d4027a1f2009a051c14323fd009e8888191004e16240d981ad0aee43b40ba8cad0d4a059448b891311f61a2c05182ad025e06220b2c5770b121a940d981ad03960ab40b2812f13da4f4c4f44165803206cc0d681af055a04bc2728f630d163a3c0b2898283970064143896a8323350400c4175836606bc2994165839e3b4a051c1b303620d041a588ff0146234a013c7852476009a0a6c11d184900660a6801902ca072c222414d803205340ba81d90856072c463414d832200640a6924d268e22720a6c191003206cc0d781b1249a42e413a875b0ec2064c19c81d3122223fc1b988fb029a48ec1ae88d30f6a245a0e9c1d3003107660b281af036242e44e141d3a68e49320e5c1af036242e20c8c019035e06c485c8190834b37f49da8dea832300640b2819102ea231c21589c2832306bc0f881ad1db2272c65641758032059421d8174831f3bec78482b11ce505d621488ba82cb0334322878a829b0a3c05040f59bca090477340f1847a092c7034019836606bc00c8533127d00664e580f1003205344a085890366255407a893b052e0be47d491091f39043665682ee81eb25540788019029a25040d981ad035e0bd4187893b11ee0a5c6b6895901ea254c27b891b036e0b540fd8ece81eb05344a089551ada256414b88f701e200640d986490b9e32b416a8faf036e0d7448d4019803203c60a6894112760cfc1a080f112b1006649d80f512b21a2c4aa8313127603d400c88d70d0a06cc0d685770b0a0ab41ad81ca81eb0064078d0fb11ad00660ba89590efe0dd400c817512b224ec0a6894103660c1c187893f11ee0a5c07881b712360d740978e8e81e306cc0d6812f1cd1006600c895502ea256449d868d0d0e05344a081b3035a06bc0d880ef01e20b4c07a82bf05963bd47728ecf1de60d74183830f123624fc0e988f6803306cc0d6893b00320b4c15f82cb06263bca00cc93b02a205344a081b3005606b40d7801902ca043418991c7127e0a5c73482c91d1905960b2852b128905960ba895903421a1449d814d128204d40d981ad035e05943db87b322fa1fdc18991c7248624fc35e91f71296253c7bc853705921b4a0bac9cb12aa1a2c49d414d836606c405188d70b1215dc49d814d22ae0ccc4ac875706960dc40ba812f0fce06260d981ad1d363c8a0bac93b0d160c4c4aa414d86a60d3c6ac40bd829a02f20b1c777014904de3228638826716ec1089138822b194c32d86708223138c429410f8b6245ca07dc43b086628a207bc03b01b61e4c1c540d1a2ca3b0423540bd836606c439083388167068429584350c5d009e01382648163167431140ab86261fa2048c3110bd6086a01ac78124f100b614b831a8037272c00d40298fe61f1a011c7730ab1006e06883b1016600b401180fb034a00d4014801b06f20dec4c589ad112e02f438e82e30a9e26c405886b31172068c440884d107220d407b84c511c2150405581890222044c72b8037012a02443c7878703221e7c4029001071209842cb84a481ef00b4011898b01660d6407d86b3034a02f41718777135a00d42c3857506f620d443c86a912c21a3c80186e305861292068c0d121f602ca068c02d11c200b401180fb034a00a400d837706f20dec4c589ad017a266c45c80ab0e3a147c3bb8137087215040689229023a25e426a86b50eb203dc04a93bb02c503de05e8137016600b4011898b0e2e06944d680fb125206443a386850c3e221c2e689b481a300d41bd9043016300b40d280b1135902f6016802306f20dec4c5871d136502d6262818921fd02c60589068816700b40d289ad0162161c2ba81a50d4600b407d89bb13661a24059844d03b102ce01a837b208d02c6016802306f2) (ReplayFast.packedGroup 6 0x55e679824b1a55042e26e8cd2815735a425e8d6280b301643ae837324760d74210405982ae061c02c810b01560a043b4819b0eba15242a68393158e2ac431b8ad707420dcc156932504f606dc0e68d2507fe06fa02cd1ad00b1055e02c838d02ae0e542a4828102c20e34288819902ba07542a58549266236d42388d8e82bb0654842910d1afa05ea085c54905020e040ca851102160584202819902ba42140b8817b2662075698c835e833306642898be5036e2dea0cccbe3036e2dda0b8c75d0a921534872819902e20dca0ccc54b0a9206641e981d5265e0f6a0ccc2810a924ccc1af83db0576066493086771ad20f7c6b2419983321bd409841d58502152c2a483d3265e0d7c1fe82d308450576288810b02ba06540bd8ce501de00c20aec15d080a070a0aec4050a920a041c081950a22042c0ae81610a9615341d881d502f605f402490e5221a088c239835f05a61d041fe842387be36b2202c10b02ae0e5402c41d58ec61d74077803103aa49dc672439580de1da43ae854d048611048748d788703061c08541c3807e4ae403841878a2206548c881090a92152c111881c82af066417a87e92392055a0b2c01d00e1058661c85131869042e055805905020e34210810b15fe058414091ad07420bf45584161815617ec1408059071a10840858aff0d661ddc2a48afb158e46b41d08ab1036e058419d835315d21fe45728307180e347a0b0c42107260a0428887630eba1d1c4fc842b02c9042e3b3818681571524140851917ca05441c686d1080a01640cc8767030e46b41d08cb916f613740db80ab1a564c8c09840ab8216070c695405985021d9c2a4805901de02ac0a88393071a10841d08395070214640d08cb717ca0d1c0c38161197200c42e3825d21d505860d087670a92061c65c84dd26a6212c3898161026a31d41a98d8c871f0af468f4157850215240ae40ab8156055a1afc5491a5244dc69240ab80b20a0428887630eba1524084815d06be02ac10f87470b461aa20aec15d0a4a144c65d415d9966145c657415785021d745638afd051a46845584059850214440ca854902ae05ec1c9839502ba2bf43b184210eba14441c986310ef205943a3854905022bec1c0838d0ece0e3c1a98ae906ca1c3c0c3805915fd0e3e14081a313f1061e189924282cb15241408afb070210841c686850d3e2bfc26e86b304ba059466c922309de061c42c425d8eba09720aec511032a055c0bd83810a920a04210838f071a14640ad815d0d3e32e426e8cf282bb14440ca815702f60e3c0ad815d19d6108467c821f06a60e8415f82cb19ce4c3c67444218502152420fc4051602145c57d438f809214440ca815702f60e4c14085490a9a0e541c744058a3214b465d44019ad60aec69543a18502152443d41578a221d8c3ae862902ae1d1c1af83a087fb36fc1698d2887bf13b42448cae87b7152468491371a190f4e1df8d1519f60af468043bf8ea235c415d8d328743087c0ab85110a961524962847909660e321cac42915fa146465b438d8502152413ec27d0a4e4e5213ecafb0a262bda10fc5810ae6189a0abc6290a92153487282810a221da43b1819b0a9606542d187410c4e05f42bc85810c124b1490d833708f21bdc0ab8049017e073413e838d1b0e354c0ae821e871b0e343b18195066e0a0427685191aaa087e5748ac7043e2b5a1c6c763032a0cdc140854915f62f9463a8c1102ba087c6a741578a2206540be85490a9a4394140838d02ae341c6c28d9902ba49fa0abc511032a05f41c983f702ad0e4e14085490a9a329c28c8af482af15340ab838f884a342a0abc511032a05f41c085c70a9a055c2128dae82af0a042a4854d09da12f465b8afb194e18c40ab934c871b0654288817d050234246c38d5302ba08fc5634281a6320fa414083ef2626368a140c38d0ed21d7432e83e90a9a152414083dd071a0fcc6778441040e164c2a6854907ba023432483b124ca3494100803d0bae218c432880d0f9a0e2c414849f093a07543e0438d87d215342a4828107ba0fbc32c8da2850318242bc85810b0a0bc4171819b22ea15242948515182e2fec1408a9c87031b442fd437b89c645321bcc6b726290726034806d025a473c01741b3810e4ac20c8c7850cf105d62d081c8821b036c24684588123167c37a8790804300844538091050a0062048c091003204341448021235a25aa086c021114d024647d8021821a00840d980270032064430f835b069e05d4048828512260e0448b899f11a5024645588cf06f622ba010c091021a18f43c08021087e5002010c021036746b408641ad8d7a1bf2086c379071a231c4e588cb021a06b444e8cad071d06b6086838d118e272c4658379036606b41c9806f025e3e644594393843204361c689cb0aee15fc086930300de17ba086c1ad035e043444e438f836606b42e78422871b0e3400c828902ea25fa1c6c9cb004e0064144828113ca24cc1ae834f13d235b44ca437993960de21c1c2f914810e0644e843512050de60138589221102461bc8091086a10ac4d3437b9ada272c46543799176024420f88b6817b11742674091812202f41bd88af07020de44678019114e05d44558d6d119648d4143889c86f30de44504381850600621bdc0190512024205ec09100320e34144801905062282048c37b0122))) (q (q (ReplayFast.packedGroup 6 0x476c24c803b040e00343ae87670df20e346df8db50f2a35c21c6c00d24b90af602c804519e247646da8cf924fa339a140c4990076164c0068059008a15242a281512289075615e82070782164c02a82811b2e07541c08d232626476c324803b0716201c3c6905b071a35d40fc8da085030af410380550b260f0494983c505020e04693819523b50e0600681f70cc10af62a687bd1b2e09962a687e483ab016402280ab08fe0752048c381057a0994048838f07924c646d1438f876a00342a58c2c8123081c1c78049006204bc1d086dd01210e866bb8d6f19d10e3e2c9808d076a003424c86db228e20844024381876a00342a58767185a01bc5298b510522313401a85e9040e07ec05f435f80b608448cb42bd801a152c2a68c4082bb016402280ab08fe12648ec815c8503016402280ab08fe47646d7426584ca00342a58c3684cb00342a58549079e312a12eca8b195610ac541425789ba30b2122c4db1999084e0cc939683ab47646cc41ab815234720cac00d00b201149d08daf23b236d46db80a91acd061e386828b087905ee67985490a9a0f9c2744177801a4e820abc4dd1891043e02c80451a52430467d40ab80b2011424c84971a2a11fc8608dbe8153165c8664091801a1fba03ac0592682011201ccdb51a9900360eb87d5001a00e40978d0e807301d4006821300721f542a6825d07a6075468a8cfb009212043de820f1a0e33f402985b3096a02a401e91b1246101d63ea812f001a343c01c854d03aa012425e87bd1a0d003610980390a9a03bc1fe8091001a1ef425a8075097a36841698d2280eb00e410983fd0906152c2a68cc30152323c1e487a500e902a62a587d509ce0c4c6664075807201d2006c039012203bc109800d0eba1d9c37c82070a9612d41e0806f192100360068091807237241698d2a801b00343ae80390ece1be40778213096a05ea03acdb705a6349a006c039077e02a43ea819b03e2061c006805b04ad00e605487d500b201148ec8743035600e405580750122081c05f808d021e34a4695848d0076164c1c58805100e1e243c682ad1a46113c2b782bc821f07e43ea407580ea00e408787d4815700e40548059008a1d0c3ea807501560f041038091021f07e468e40ab80721f540fc8d2a807302ac103803907620edc1e08194807302ac05f820703ee05dc0da81ab00b201148ec80391b7212340ab8ba8807302ac05f820703ee165404681ab007202a402c80450e8612641c58ba9100e1e3408785d70d9a19249c28177015201d467382451a9a168c14040ab835600e40548059008a1d0c3ea91d900ea153437a859f0d720244352847b1ad235ac22b865f0b3608643de8d5101560ec495b417782ee02a20d5c0a900b201143a192e30faa01d402480911a0102a60d580a904ca0e04166835e8703016402287d900910d7e0d5803d04ca0164022873f0b4602a405f820703ee165404681d7042601d46b08d8907be36343c8848d07821b348eb838a835709940548207011a02fc0eb821300ea01640228d1d1a5206ac695848300760f042c9838b100a201c3c4878d055a348c227856f0e7e0af63c886cd06bd02a61328059008a1f540eb82bd01521cfc04842bd84ca016402282bd095a11ec2a687bd0faa075c109807519f6343c6838d0d1a020ed401e859b071620143c482ad041e33f215ec2650b3e1f5437a81d700ea17e4054812f1a0109960eb82651a66364c166825d1a29099613281d71a420b4c1ef426583ae0b3c168825d19f5083e10785bb1621097609787d4846b083c976421380b2011422591d9218207520ebc7d502eb084c996407584ba01d415c82b7056a05d40eb8d1f173a476a0bacd151a6605d46be41d783f204bc67d41ab80b201142a491db009200c4256849319c101d614a825d057a0afc03a8d73015207e46c94075857a4ce415e82bb01de0a5402c804504ca081c03a83d323b202fc2008d29090606ac6918059008a476469484830e8602342a5854d089e4c342b7857b076200ec2c9838b0d4a201c366878d0bb207c400141ab87760e8203ac2bd04ca081c04682bf01b206ac3b4819b042607e41fc9055227a09e46af856f19f208d403a803b089e352c6d0826903f6014c0eb4265973a0aec077829500b201142a683d323b21d0c35c86f50b3e1004694847b0d4a05dc67082190f7a354469183b1079211f4693883307e2202c132417780b201143a1854902ee151215ec29504ba016402283df057a340c024838f07a633ec8ec87430d721bd42cf8d0f1a1a11ec352803d0b360a542a682190f7a35441c083b107fd0e3e5ce8048857b09741c782bd025e2e7468f41759b0605d469943ffa20e11f215ec2bd00b20114971825d13550e3e02c804525c609746be812f071e360a1efcd0504ba04bc6b9417b8a9611940bd41bf9a5212f40df43db9a5242a467d43af8a9615342dc83ae874312f4156881524b10e569978d9887273344017438d811a4b6a1c0cd070576358a1afc1fb0bb103fe01d80ff220a0e1a156c4bd21910a06304874104b2189213fc28b04fe292a0eac5490a960f4c99783fd1a1906663318665033234a20dbc54b0a9235949978da481734d3c8d980b8833336d468e4195a526366a0c3c1fb040d05ee2a58111172105c658284dd161505866b28d6707ee358a0aec03119e1) (ReplayFast.packedGroup 6 0x20143f080471b3207cc69e81af00b604cc1af82d701ba01446b14047807600f491888050fc21e2402c80451ade002c86080471b4a015469f82ad1b4d015602c8045218235bc6d2803f001a1da40d7805b02660d7c16b80dd1aca01460718392808f00ec01e9231100a20443c4800d14ae08ec02c80451ade002c0b9803f01220f9c1fb85d52502011c8418d34808f00ec0068a57047635bc005876903360d7c13c8059008a05cc993400b8b360024048800d0a9a012468487bd07ce002c683403b801200ec2c98597040e011c026d2e119f5011e02c804502e64b8402c80451a2634ca01dcd6f0012024420e8059008a00ec103804923b602348c490c1042634941c288050f12011c02a83f7073606fc69540478122107401d8207231200248ed8213070a201c3c6808d009234ac0fe812f1a3d00ee048854d0f7a00ec1d9804c807715343de8d6f007e0024048800d0ed200ec099835f05ae011c1098d231a4a33ec087838507ee20143f0881101ba4a0468e8d1b01c601fc18a404786be08443b4819b21ce09e201dc54d0f7a011c01d804da5c2348a023d2e11a3100ee6b78b9d0122084c6928385217e175201cc00919be00e48e08ce080730024048800d0a9215342cd931725a233bc3de83e719da002e05c8a97269e0ecc1fb88071056061a004d3190072153400587bd012200ec6d68da107ce00246e4403b808e036c246800b032a00ec048800d00b2011402683f107ce33bc9708d13042605442799230809b003401d804701b612340ca92bd070d0026023848d007606541c38805105a20443c48091097a0fdc004810c808f00e40269319008d013601c804d032a01d46df8db51ae2014440288031b91014606c80910072153400587bd1b420fdc0ca800d0f121f8440885d50012352c028829a80eb00e4026854d00161ef40ca809100b201148ec8d9907ee01d440287891022002405480fd1ad100262b48567001101d602c80450e7e00e4026819500760e1c23d807481fb03642a6800b0f7a36640ca8091001a1e243f085d50536350c028c2d70265011e02c8047008901360488059008a0f9c98c8047835647646d240398122011c01c83e7263201340db40398b2e065401d84a30716201c415880f0f9a201440887890a9a002c3de815d03e2024420e800d0a9202a40268d63262e16740db805102c2175401c8d37036218242dd82b10cbe4e5c366914b173a192468e843d05163642054c7890a9a002c3de815d032a02442a58549052a4cbc6cc9317036e17546a1805b046a35ec0ff8b9d1a510146048841d0a9615240db928102c20fdc1ca400987b200241ce404d832a02a2023c597032a05da01cc0391aa9002e98c8091083a00ec103817b25d6203c3d1815d03e207540058047180e4364672400b81fa081c0ae81fb19ae024420e803b040e05ec975880b10ba201440887890b2602340ca800d00aa02fc11083f71a660e740cc80090016014402692f30d2e0f5c1ea80fe81fb024420e803b040e05ec975880f0f6220143c4808d02ba065400681f700aa08841fb80fd07390756048841d0076081c0bd92eb101e1e8c0ae81f1042e075469242178122010c02387e319ca01cc6a941d5840e024420e803b02f64bac403878d011a065499b417b840e164c046815d03e2065401d809107e20f9c0bd838b100e1e3498c8cef008e4cdc10941ab8a92153498b8dac82f712640bd415d832a00ec048841d00b201142a481ab02ba081c2c992eb05320e2c1f3933508f6128c29f8d6f0e7e36b20aec1ab02ba065401d81d5070e200c851848d00b201146e491d91b710756109821703a9084e04883e70a92153498b8d2483ab02442a68d3a82f702441f8817a835706ac1098b9d03a9084e403878d032a0244103808d0b264aaa0eac80f0f62057401d80ef001a01640228d3323b234a424683da835707545ce819502ba165c342880b10ba203c3d882231a5236d40d541d5832a201c3c6821303aa165c04883b9040d084e2cb8091089e01741d785a92556081a0eac5970d0a202c42e880f0f6206541118d991b6a02a46b141958122152c2a6819482bb02442a5854d02ba06561d883b3077a4c346cd415d8a9a152402c8045262e00340488661254a11ec25183e717de36b2048c091032a0ec40ae4195812200340ca8db10792081c2c981d51b724e8402c80451a1e00c48ed8cf31a5605cc10941d58122016402290c103aa343a111c4a3007603bc0068059008a1524225848f273612d499541d580b201148ec8db51b9202a46b54195812205761cc8db08123057413281d5012212f46d781d5076a016402291d9218236d46db8d670152342a0aec1d5076a0164022820702ba0af48608049032a0a04111861f2625065602c8045057a430402482070b2607541da819484470164022854b0a920a04057822322f10af60ae838d040e164c0ea8091097a0ed40068059008a34a401e821302a205cc02484992289084e0068059008a15242a080af08f608ec52b415d83aa024425e8059008a05740248031218233c20aec1d5076a024425e838d02ba0e3c103800d0db6202c42e82bd074234cc36a82128743075485986da871f081c02c804523b202fc1c08d28871b081c0ea8091097a016402291db09321b6c40788070f621e341c691d9017e07e482d8d7a871b)) (q (ReplayFast.packedGroup 6 0x1e244068861071500060268077049a37cc04583c51bce16bc2c98def01ea1824013823b02ba03840c88de91bea125c36a819510be218c3c4880d070a0e2c36d83e9000e00044308dd11be20e7c1e884bb097a1f0c6f6865f06cd0576222808b809a01dc1268deb057a022c90b82430796022e0268077049a37ac15e802704760dc404591eb216e006c82e408b800608341b64077811601dc15e91eb0fca022c0268f1902ba05ce82e865706e50576026808b0b3a03d4304823b057a01dc31380758b3a009c31f90890cae1f7c2f0819300e9022e045804d04523c82045c04d00ee3b4c79085b105560af48f58de501ea022c11f8de523d63b4c155808b04863c62045cf2104ce022c1e28f1525de205c3e987cf101a217c78e8593006e496c26c838a81173c842d88f190c9a0b2a03bc04d01ea0af4013823b04de01dc1d8808b03961674304817281170134790829b00ef01dc2ce808b0cb20d5a045c0770422000c099804d01ea18242ce80270b760ac415e826f009a379478c80d3057a485c78a80f51e3a33dc07082d714220a345448a87097a002478d4077809a3c8407a82bd04de09b46f28609047600dc1248f1902ba0e0403b8f150b5e08fc20d808b25ae0a3c11d8a6d01360fcc4fb8f1f0a7208d469c93a914e108fe01b84470c9208fc07093a480ef00dc2c98609004e49cc2e2800327c2464c78b93a5041a0fd403b83891e0e201440388110f1a0f642b2823f0bb2192436b8f230b460d621c0c04d1e42057407a8de504923c6401b83c51e2a16bc1c0828f851e026411f43819e420f1478a85af1e3a00dc304823b0702026c9d283f301c24b5c78f843f046a18a4791853b0a6e125c4fd43819012283c36e820d1e0d0576145828d02ba46e453a415d8476013407a82bd04da08147838127254e009c0ae42498b26193406983f10532201c3c6882b087a0fd412492a91e2a000c03793e084930fd40f8800301c20b5a11ac5a3174d06462d181910c5507d67e982d31d3901368dc804c8397195c2ce86090b760ac403f8133042245042fa41918c361df408a8733046905ce312826f0b760582078c1f51ff90136078823b18a601320b0c5ef00930c44024404d8492092c15e804d23d6064482e84471c5501360c880f10c12092c12482bd004e08ec13781cb1c6216740b985bb0c4a17bc026831102c21dec37e41cb832244440e543598c4a2e54158877f104d072e125824903960edc0018e2684471ce405c41918476064462980f0832303c4304823b275a0d64124824b1c6203c4304823b0c4e168c719803d0762092c12483c50446389c36a8497032206521acc249049603c411d8e2b1c620d641f386291c521b048914359807a193410083b1047e16bc1b88e2681e3092407882bd04761aec1ac437180de000a1acc24901e208ec16a43558b3a08ec84980f4803715bc2bc857b00364bea16bcf1707ee3c5211fc593216103d607a823f049a378203dc12d00f50b5685686288597164c97c8298857b44448dc8a46855f484c041812684530f0411442ad8b3a424a14dc3c104450a061658f2284cb0f9c9524257a7e617ba056c07b0159093e11d8628846b0154158407580ea0ac2111d35b189d0886044803a842f052c28542138e6e0232103d1cd033907f616382cb1e7d07260e487ee83eb0b4c75241d780fe0a9a0a7c715029d07569ae92148393139c12b41bf8f0a02320dbc70105a60aec7e541b383660b1c1578e9283673a7c15d8fa2835737f40fa8e20833b2fe45ee84dd17b1066e21683711cd9066608e813080c7018c02f803a832b164c2d7925b051a174a0c8d1d52461061e2dd81330cae0bb415886c3008905ee35f936a82f305041a8817882ef0b4c9a441738b3a0b6c9e14009801206420b0c00906b1057600481c8820300240804127801206ca08ac0090229043e00493d8821b00242a9410380120fea027c009009d03fe004840a81fb002409340df80120d5206ec00927a90366004810281830024840407b801201ea05fc0090cf102e6004867080af002402b40ab80124ef2054c009214902460048b9a811b0024671407f801219ea03ac0092385016600480de80ab002489a405180122242026c0090ddd012600482d4808f0024850404580121daa01dc009033900e62328b90806304d438491e4801b0c3c3f4400ba43e107a004c195001a1534004800b00621ef404883f1006e152498b81d70072348c695810f1a4a0e1c25e807707ee20143c48811073615941ec400d8a9a002400580310f7a02441f88037001a166c01d8d0707660e2440787cd0496364201dc09100160fc4006803b04962a5a01dc059008a43042cd809100160fc401b800d032a0e2440787cd1b22093c01d92e31b1a11fc6c4403b88f6016402280ab09e23632005c009001600ec66f932919e500ee0048091001a15346b7803b0f7a011c6848d0707ce0ecc1fb8049254a2bac40788070f9a20ac0c38d9080930024026404780b201142a4847b092500ee23d800900b201142a48493009100e6004810f08fe34aa005c091083a003402c8045007235bc01d859b007a002c8608047040e46241c08661246202fc101880b10ba04bc6bd8d831b960302023c0910a9a1ef402383b3077a366a023c54d0f7a01640228d6f0076002c860803d007e00343b486612462) (ReplayFast.packedGroup 6 0x1a42055c6030155028600080a0869300045d9432b859a0b3c7514329892208be24b822e864f005c02b4007800e492a0b2c01502c90ab61568c26862301e481283eb1c9d01e61f7807885d308047f041fd83fa00ea0a4c02502924b2206ec11d01b90b9e6138c8718d632246b68c5a855f2b6c1578af085c74b6472d83f1206d0b5e18d86828597049426842af95ce2bcc6b68ae2855b322463587b515d90a8657f8cc10f6a31e214dcca115e236ec638427f961a09fa122c4e109ce091203bc07709710a2e2a384fb096909fe02585250a4e2c0203cc3f100f1062e0c58044804f1df401341d9868a076213ec63f0b7d09c61da8c50833b0674103875f03150576188815d0e66011212bc327054909363bb868f229e0dea120c77d004e07a2024c04922c1087e23a80d0828f00bc96e814683fb052c9fa41c7879a09f20b6c4b91921049e05c86a281872d2c5a38b4d165e030c5a940f3a03203ca06ec0dd09a60ac2090c121049903066ad9270810702240a583e480ef09c425a40278c2a186c0e3821e800308ec00080270b3a020c03b8a47042603040938309271205b2093c077010608ec0008027245a084a003c00703fa0b2475d410390620d4c85a40c1804e08ec1568083804e08ec32b86510206020c66291ad139611dc12083750266178409790b926ba030403f80b9024d03069ae89f50106040c010800105c6442412b93688107009c2ce800104763cec14580f50182020c13f92a6851708ec00080270b3a42d413fc35325bd065e0cb813084c316743154103804e194411d8673235a08ec00080270b3a098432886570cb209041ba8003007e01a40968413020509068d680270cae000411d89cb048109863038d45260d095e345827f2601021e0439182849f318c6348c5915ca1c0c52d42139b3a1cf4109424d88c2133a109c2131b39092e23185448427084c86342418b3a4f6c2fa82130c5508f62cf80b90d4908be24c8ec882f702e405f84b482d7013c313407d8b3a095a028cb3b215d009e000823b00fa01dc013803f02d6015a013c077000601f4028823b238a2ce43c28375180e0abc013415d86221be2088c04f0c49009e08883b7004d049e9b4812704e609047724027804e08f41258e0880fb00840288001047601f43a0806f238a186c30a803504760144000807d00de0d4c85a90fb015e301c3a0817a806b0c4401a407d9396093c117865b06ea093c117843f0cb608ec03e805100024c8c0c2806f13ea01a4036812d0206057407a8609270200ea081c16b020508be127823b045d08c62d185710c49061605c920482f727d40aec11126d21b540ae4167817e44aa088c167047a092c70840fd8eae098201cc1110071025603181e680a301dc04a8001047603f485c8051152a11dc89c40518efa08c439b805081fb08ec127817b00fa03f4184818482f701dc04a816d0efe0254000823b0e6e1d040bd807d04ee01141748374846318fc13380190c2a1df430d8737043f08d4022416d800208ec0b6877f0e6e017a0c2c095047601dc3c1800102da1cdc3a090f500bf09dc13c805f054105b69e4816d27ad05a602f81ec8027007400940fd8c86093204ac077000208ec30480950e7a1cdc1a992a7003a009414d821f212644fc39887ad05d60a82076c2670032011413d82350b8607b204ac23b000203d430480770c5218ac54a863f0f0a31542b985a50b4610741738363015e0c8c118832b030a272c07e86cb01223cec08e907923d6249c0648441187a02541458ed7020e28ec097806d07d603b46964095847602bc000833b012a0ca416582d702d22ae2194ca0715522d4c3b98376812b151411d80af15762d645c08a1d17122e7c04a852b079e387472442e78c7e03d41a88f3b254e1eb4173832882d302540b4818901de0b4c1394329818a00ea16bc99f034641d455a42cb93e2267c50d42bd87d609ca14dc267003218fc30d829b0fbd0aa600183ca854301540f6429b808a015411a81ec80ef46b403b40279bce090477440138026009a0c5c8270d8a0ac2059c18b01650a3e35a82f924910a3662183c1036f1c040db8f771e9509be5498a51152229746b68a6481db099c00c8231065600bc02280ed08c2119c365424d84ce006403e8641069a0da2124c2a106721c7c158423f99a614b458542358d8e1b0c158404d84ce00641188329009908a60a5850c832b43840ca41cb8c1e01120cac43524d501de000823b00ee46820c8d0cf2599061e3d6827682e7182415841679dde09046f9415d82ce37bc1208eec824f08f412582a88233011419c807f0d9503d61948087254d022e39b873d008901de39e86288003000411d91d080eb170c1a4404d823200ea013c01f0629000600082bd04761aec00082bd04764e0c339400783fa39ca000c04d01ea182411d80010b3a1fec003804d00ee09346f581730001001e02680010b3a03d430482bd004e08ec003863f0cae17b42f08075030e0ac489c826d046e01fc361812722cd001e02683550003013403b824d1be608a40458001105e1122000c08b009a01dc1268df301ea182415e826704760f146f38def0b2600046ef810725de1f3c42f819525521b5432484031be9000602680f50c1201dc1268df301160f146f38def0002164c11d83f5087e189c2d18df5092e1b540ca885f10c6)))) (q (q (q (ReplayFast.packedGroup 6 0xa8a086c239252a0b9c152815f04ce45bc08684430246060209bc30707a103c69e082e1061e11541b98759239a1d5c9968307062604bc08580f1026e11240794137826e2d240e48a3a826f04dc1de83a714762db2078d32d00b607dc89c81e70892066c899857b242e0f3407841f780b601c400b92cf0af61f420dcca4d185e0a24600410ba782042c301881902161d6c91d83b108aa4f0411d81f7037201bc097831306e60c1c1e5932d04c609641a7840d02bd07de0858455079619142224181830203046408c43007a193414941b9841a4e720c0c0c103721f143e587cf101a06041f3826505324bbc71a418187324bbc1dc8e3682170c4c0854175818e1062085c17527824a5463d83b108aa08ec097806900de042c1318259240a0c1c1b5834f06b607b4087827702bf0ddc1d78381053e31440db8c43080216bc11c8409089a114c1c280e91ada113c139410b80da01bc034812d025e11541e593c118f600841d8830706e611140fb81ed0eb21d5c60f815f0836064c1d79295240a08ec1de819b08ea0a9428783370a7e096c0c0810a88a7126424b8ddd1d0639ec01b805308a5115e21b843914a908fe3ac823e88ab0c3c001445384d243ba15cc2b924f50e061c08b4317460a2450e44099412282c6b68a1c859f12bc1678478857345bc15c43f9a2de110a15cc2b927c215bc97b404b836e012a1b3c3f909ba1022025c74b06ce012a0f4c15703d230d2167d1b509710b362b69282838f320458791fb038d0ad616782cd056a3a4a227c09716c9113622f8ab8885311a45b943a595522d641d28b468813280455187b514d50afe4f88a1b133e281a13ac409085108961128274856f0adc7528ffd057e3eaa215ca4f18760a246014385870a2d7a1eacdf101d239821dbcba9107908be215822e85c331fc170431f9866309c29a8ada85c34a5463d831f076d0ae68b793e105c23e4c13a42b7856e3a4c1688fc0856f0adc15c8eba832b06541ea404b8a8e07a4025436fa70a433c25a4085810a4b72179c0e305e50c7e18f920484ab0adc73940f181e20f940e49038818f031c1b740f181e24a6412a441f95f2107a11fc23f09a110f621d8a4c84ab09545e741d18e6a19f40e840ff8b6e03fa1dcc299077109961cc83f104ca37ea216c67f24311036151810f054a039c2068646884b007c3e84387870e1092215c52f0a62146c589442995be14ac61a4387893a12441c34427823a13443ac823e884b154424b847f20951026291852715b90e9e1228c908163067c1d340ab815602c21dec4b5219e066a1cec0371bd509561de8be0847f1d7c3b2818a83fb181c9fa41f7888a057c28241e994ae37bc1f98f4682bf181c20481fc826f087c0cd410b8336087c09b815f0072042c1a58f6303ee1a2c11f413796122b641438ab2821b181c447810d026d05de0f4839c8217042c667415f82be3a9c78e81772011057e3ee8def02be3d1a0a7d3f70a8201e2078c14f01e107a62198694829f095479f82d11ce502560f480550e2e07a40f3809500aa007400f814e8847000459144218eee21a43bb86de846b08d489443a7812e467a065c3a7075a007406593f7082d107e204803a813f1dcc04f802288172e0455881d916c90ffe042803a862312d4265831086f70dec83243d396962d9455887b517010dee27184d715310c0e5078b7f1a762de40d190ea837b1fbc271815680530c0c01481bc86e3039c153432d87a60dc20abc1570fdd0ac604682b0862312d425c84c906590aee21a8b1e83eb07d478341599bbe0564732429f853e0ffc15d82d31f050b3e7d582bb1d490956167935081e303c478c407980f20dec18841f79e3e38040fb900a833709540cd437b87e64eaa0b7c16f0075012e2a3804b06f50926000840a828b051412444118ade4602205c01911e60a1c499416b82d618a2202cb5b08222dc2200cc43040207ec8fc43d787ae2d1a1ffcee51de10c866198c2106422b6a1fec1f31ec909c613881b687f700049e343f994ce27f43da8a9a87eb39c479b82bf1df103a600082011751039e07480e700750f963f783e31692173c61743e38ba24f320e5c1cb07c50f7e00081ff27210f6e3bd86fa8397182c0e543d98ae220621ebcb5903b22aa21ead0e1150210ac65443d3886a10cc50c43d198f644e21e7c0d3020d0f368708c44877f08140ff8f3c877b0ae41678efa87730fac80743b7a14e2062174c2e91e11038e071937c875f0ebc5aa8a0705122cba1d7c3af050a0a4460243af94aa0a1c51b43a18972092c25a438b80020e2a1cfc5f127590e7661d843b149d0c7e379831e873714ac81b42ab855608040f98f60873337f41f58f66872b45bc891850487273b142519050871f03ec5f3438d826641c41e5438b94522c7c1488be6870f1214823415d8ef605721bdd39f1e8d0dde1bd8376870b0a24598438187020a1c1488a4a87032a841428c1a86f70dec143829114910dee60c8285153d0dde27c8ba086e32df421d8a0e86d30a141488c1282d7168c39c816a86cf4e7c250421f88f6087a0ddc59303750a4e2ca8201052506ee0dd838a863f1bb4027831e803715fc00d40f7891a03da199d24d06650b8601082e084af19fc12b42478002091a07ac25901e90d6630d861500420ac2075c0eb18490d5e3ba87528527000414943558682) (ReplayFast.packedGroup 6 0x27cc0af82911549057e8d691a1159e1dfc0af8ad282df1dfc8d0877702ae27cc0d1855b145a46e40b4c8490fee21348be8abf06a62b0c19d8157235a3cec23b8aa505ea2b047bc91f70d6a0b745658acd178207340e7871515922af429b845d15c2142a0b0c77713e6068c0ab85290ab6212c433833b02d24c220afc5290ee6055c4f981a30ab6212c43381610676057c984816915a10586324816082d31a2c55f4161a22228b20afc6490f0646845164157886a27ca0a5c607080505263bc935e806f00dc1f691ba803f16740b04017802e007c03841479bb60fac759404585ca011203ac17b042e12e40d884b480c7018c03a413d8eee04f209bcbcb177e2fa45f58d6d17a5047e08f813717ad04f63bc8bfc826f10cc5ed411f885e10dc5f34115977a2f7c5e48d6d17a1040608083ac81d7099407582811549039e19780e6810b021458b40e3800603ca06bc1b3031d033e55e8aa5158a2b440d48ac0813b027410081fb1dbd030e15a8efb04aa3c62060ccf7032102260378008808b011403b811f05e5020e0ed91ea8073038c0eb402b9bd6394c1698dd680130c4c0044027a2ea05a413b4009801200d41cf80828013002401a80270e8243e2013c5a31cfe1a92004c035014200d4015861b0c2a1df401c82f50042197487c85c70bc20c341e38745025a01b411f8359004e44e40c5835300121f7c04481fd082601e41a48302810700e4154402b806a08fc01c91b9060e04b4097838d00da01a43c28035180e00ac1a88003006a39fc15283cb0ca209840c38607000207546408085069203041f883e703e637ea015c0351cfe2a54010836305da00ac867832506de0c8c1b885472172052492280cf27ee18f49ff811880572a541b182ed1cfe00ac2f39073079633540e99237222e0ce4188934a80574b7c0158149005d01563a281f6807300d409b80390e82481408a8230807304dc1b58307007201541a98737006a035a02ac035007218a2025d1f517e100e61838035026e0dac99280210ca6196402a86150c360d4c3a287370316043c0419253025e12e40258039036e02f60008b1680ab04bc02a408596362cb458c8d6d1655015632c8307006a2a5489c8e7f0ca610fc09b836b264a107417a83b1004204b4034806d078a08fc02a84b9027a0d8c04281c5017a463c3a5822f084502f630380e107ba4b743908148810b12e451d832904fe3df40008bf480ab2a5473f82390676144405e906f02de0a940c387ad010a0a2c0618055028e314414f8c430b5e00042298b22828f36f43f7405580020152061c47b0a72030c621800101d22c7c15e83f4817b0d8c2a38545017a1b2c8694145806a18a209bd1b9006a07d2075c347067a2ab206bc0a1238a020e02f818701ea024202acb1716561d24596403580de07441ae89cb00aa00d479d8d1080ab07441ae89cb01ae0154041803503a20cec1ec832d03ce2e9450d8ba116fe14a45e2870923c1035e0e8825f006a015406b82ef0106096463d819522de467206bc3bf05d102ae78982011fdd01560e88069010600d412c825f06760d6c1a783750eda1d6406b841d074a01541e980ab22521134059c0b312dd035e17780ab98f611148b781ea810700d479d4055857e287201ac1d106b600d40e8835d015600d40e8835d047a008401a85e105e2194432b86590c2e16740e8835d04c6097c09785e904760ec401083a10a8e0d3c183800900fe109c068827f04de07a40e380d30a1100d60e8835d06b600d4078404b947610040de40358042187430b8035009604b403480830f0203ac02a865c810700d40e891090d4e1ba4025806918aa015691b83ca809700d4189824a806b04bc18381d1004200d40258c550c7e16fc31d863d0c3a1e1418c834f04be03f466a812d00d201b402a8083026e002c0a580d7045104de09b87ef04ba2c3a09bc1371a763df436a809d9e9a07cc7bd408394760f5c2058d3b0736113202ac545028a4ad40a3404b825e074432d8653069e0c1c087843f0c2e1874131825f067608ec1d88021025a01a403683c501ba01542a3809d0096020c06bc085007502762a3832902ae0dec13f817107aa057c04b866e80ab196c329810f083a187411d802108f62ee40bd84b501ae0bc404e81b10456015414583d3074a0edc22683671752025c139428b8802048c52782851805092e08a9204847b1bd432b86510479085e02a82f08113142c10b850701120e8c1f041d1a37207da0a2c54504960b5a01ac61d0c2e00d2015c02b028906c630281d082e706c40b942418e2a0a2a024c5b5009106be0d78240828f16240a3410384b2040a126c4e304990a669b28bec852746bc1bb4281867e2c6a07dc0fb071d09965548b1706862d1a0fec1fd07fe4fda11fc12d00da02b207dc0fb086a28c20fbc1ef03eb43e431441dd83ea07740fb82811cd907de16282c31cf507d60fa832b1e260b4473541ef81e20db20f3cfdd25fe1b6436e9040824b0b2c092823e83bb0b1c16082c91d51039e07382a28303115c21e8c2e82bf26a47644137a07e1b5481e410d83ba08aa085c22b03dd03c60788219278202aa078d3c105c2042c187830701e20d3c0af8259265a04bc22a810d01e60a341fc83ae821b042c187830701e20d3c1ad825904c64cb4189812d025e11549e0823b026e04320afc325064e)) (q (ReplayFast.packedGroup 6 0xee00f859b007a06d404f8ebb0f7a3abc1d980531d6a0f9c1fb8389100a1e2440885d525023a0c745835f0b7609b400083df23de4e7c751820f033603d401d4053813e3aec3de8eaf0766007c02981ff03e63a8c74185bb0112011c9cc405380024e441f890dd1bb9007e04f8ebb03e2084474182470f8a1e243e7801f0f7a3abc1d980530b6617549858eb501c23a2a00fc2111d06091c3e287cf20f600040f8802123d6011c0398ddd1b2a3a2c13492ef10e63abc75a83c7081e16e4303801e80e7011c2ce821123d63a0c12387cb0f4208640da809f1d7601cc06983f11d16040c0ee8a4e803f167400f8622813f1964046c3c9089101de1f783e91d7601dc75a408b8b3a290c2f780ff18f5020612f836c80ef0204104406383c608d2002cb491696281c218808d034602e405f85570212213441c800500c62d6404580770331022e0848b5106f22d1408d80770261018e1d88b4b011a281c21880bf0212068c05c8557109a20e400280630fde212441f808b16a21acc05a8b53028614e40af940681170ec45a5808d140e10c405f8109034602e42ab884d10720014031877310f206640008b170116024e0018cf681170bd43f78b45014a502c1f24063845a2d141bc808a800b054405f847b00c600143d48b4b140e02340d180b90212112c06d80a301261fbc9f58b5108a2027c5ac80c10d0a12d204fc69f05ed024e0468b4b140e10c405c80bf00c6028c06d815108f600143d4882d0346155c426887902121ddc04984590cc6032a049c08d1696281c05c80bf00c623e4049809e8147112c0a8847b000a1ea44168a0703462d4c84b909501463524335833b23e22d62049c113031a036c0a8847b000a1ea421881a30aae213c316837f0f0e024c06a409f8d661ddc05f806301b6112c0a8847b000a423c40587ab0fe61ea45a58a07086202340d180b90aae213443c883910aa23e42638397013e352405b8b52813f054405f847b00c600143d4882d01a2425c04f40d19696281c218808d034602e42ab884d10721acc26383970eee02fc03180db02a211ec002908f10161eac3f987a910f2215447c80b786fe1b6c3c386e7016e04e416c879a80c7042404683b11696281c2188eb701a24d64031844881a305946188209007e051a065c66708a21b8c0d38b50813f054405f847b000a1ea406d8b4b011a281c05c81a316b20304335809e818320b422d8707013d02fe5a5837d169d02e629485150a462d645a98b4f01460d8405e408d811a139c3f7408d89b6022e5a88003029901fe5038099012e2c5ca058aa880ef0c4c3f78307168a1ad417a8a070872068c94783e309ee02f2024d0b701e5011e8d68f3b0112196432b86510b3a00840248617008e1d7c03b85b905e20c6c05f9117019501de03180490c2e011c30f86590cae19442ce8021002e059406e807f2816272c23b91b9218a45846a89185069e440c03b824105ce0e9c171406380c601fe0978f3a80c7000c0248617008e187c32c86570ca21674010801702ca0374031816700fe43142a3808b1aa2049c1d3812905c609fc0b490368117151c32c90c50ebe195c328859d0042177c180831b0172072c0a7800b01a210541c88169202d01fe02486572475018e32b80210b3a1944024861701ba005c023861f02f601dc1808184809319642ce80630c56011c39a8651004201242dc87110ebe1c540aa86570042005c0b281c301ba072c03c8001059e04a45f1406393964f6a023c6570b3a0084023808d066217d201cc18b0201009e31480a10f0a018c00191b91396009c03f810f248e095c0608323152a0462013c6290f0a02844e58185025e000c0318c07000200840458c550072022454a91e9147610040ea80270339022e4e591b9025e000c3c28c0700020084050859d026602240b285f527b606740df81b7240209dc0ea40278af21824013406388ee18a200ec0010c521e1483780cf14062cb479d8313162e2cac34582bb0311006e00090fb019e0074360801a803b028400e86c10f5900760508277238a018c360801c80c7000450190fb019e028413b8b1f012e02bc58a8435053a37f200ec00121f60574067401b80020284031816f003a09e40d785bb02ba006a00ec61b0c2a1dfc0508001216a08dc00e80ed02ba0b6c07e40638efe064c1b98063011505be0008b2914061de458d90fb019e04d4075896f163d0576050841d16361b8459681510cb2185430d8a03163e03ac3708b2d026a23cc4b7877702ba2caa0b4c43914f905865d78be7051228a20afc03f00ad04a623d912b070d011609480d880733cec2ce85a30b4a194c32d8089235a15cc01c8045002e11dc1534045825e15bc022840108ee47a2022c1d5002611dc22081ed23d500e609780390002000c58e8271162d00e6097815f0002000c060821f1646011401c415f8ae615bc21292ce82af00045eb41558efa167c39986150ca2088c15840cf93962b445638171159e1e140678ad302c20dca067c171159e1e144f9815f02ae05bc28885230a2a2b24566871502aa033c31f90f900be05a41a9912323fa141c26e845d159505560b78515159a148c5648171159e27cc0d1877702ae47741838acb225a13740b4855c819f2af455f89f303462a943bb86cd02ae2b040678187159613748de8154830f1ba47af835882e3) (ReplayFast.packedGroup 6 0x4e0008bad144e0a245ed401187821a72005c015004a002a003c01d061e00748d68006801704341994007803a46843bf91111396004c0008007235e0d445f480fb17d62efc4cf80ce800f00748d0877f1396004c1828001026e00748d0877f13961ac4003920f05421fba003c6b1003a46843bf8007187e05dc61186e115b9001e003801d0026468435686b10efe1d6c3ab8305004209ec13b91eb059a032410e8195088a093c0358315002208a417c800b1fbd001e009801d003e468435686b10efe1d6c3ac830503be01bc0358211062a417422482ad000e01640794007800e499c06b401fa3421d6c8888251041609da00ec013003a1b34004801f07161ac48d78da906ea1d6401d93cf007200dc17e8d6d0d16009c8b3811b2252020401f8573253204c201fd14b0f2202aa01dc32d07a5007e00f8009003a004c183838b235e4f040138037007235b49e74039950a0a4465f403798760a44527402798ce0a4452d401f803a004c0008b1f27820c1c8d78b8116ba2d946b68b4a803b272c5bf8a830522002465e40138012004c00f8a8106d22df40138cbf085600dc00e8afc806f00dc4e58cbc806f14b43b9834b033e1a2c888834f18ee1c2409a85ad0f69009e9e08012803f004c00f802727823052013c01f147e0a4459b80130856009c00e8ad6804f19b4605834f2221007e0098289050e283c00f89f9004e0d3c1ae8a6308562a143da806f20b9009e14482872222283a00fc013003b0d6c888401380020582007c039004e04bc00e800f0726125c24c801e801f07c4013812f003a003c9968f6e801f004c007403383e200da009c03f004e07c4044800901e2028400991c4801f009c01c803b03e204b400e800300024cf451d8033020e0ed4007809d011205940278ed900e6048c303841f25b9013e1f883cf14d900ee2c78d9f047100e6013808903e2000c00e802703f200cc51d83b50002002401c8a2705222f6a01cc027001203c201bc037052208ca019c3fd1e55007600e8027a67a0bba00ec02703f60074100933d1bbe192407882d4804f07c40fd801d04024cf46ef807b007e009c1e08089002e015c0198a8d04b605049054033804200bc1128069001200da013d33d14750076013808f03f6080410281f10006000499e8ed1055628ec76a812f077639940ac8033003a164c24c800f01ee054a013c1f1264a07ec10082051da204bc7328033003a3b8c3a081fb040207c41028ed1025e3994019801d1dc6000c76a8a3b0776000404485930932003c04e8153094e03dc25e93a1259a29cc64c80d30311007610081fb03e20814768812f1cca000c76a85af14760eec000849b0daa02240dd8649052203c4513400f87e6056c007401b8b3a1bc437585e3009e0d340884013802601c2004c047003a3cec8d68009004e3cec23b91b9235a0074004801b0f0a197499289cb030a04bc044801703ae00ec1a7940b007100ee9928401004e01dc929401da35a272c8dc84771e7600ec32c800900ea022402f834f003901d603a89cb0076196400491ad08ee007203ac0751396006c3c2803b0cb200240c28f3b237246b49928477069e043c097828c803b000400e808480eb272c01d8659001246b48dc87ef017a0d3ca058074807700ec00dc477139646b4328801b001246e4050834f006a017c31e86530c76012202fc4051691006e23b91ad04fa194c79d91b9264a3b6431e80890485002630f80a10c3e46b479d801b0f0a186c8dc8737004218540c591ad21f611dc30f835300be02543a087451e764c944e5812f147612e4004824502d9017e8d68785237211dc31f805f0fbe021c0484077806a09648b7844080eb2d2c5038b59168e2aa403f93e2807311dc4e591b906c601d43f78035055e00e45268c2118660c7c0584075a37246b479d812f13961e1423b80e30ca601dc00191ad23720d8c07186531e7604bc30b861d13961e1401080dd006a00842a381c900ea28ea03bc3b106c60cec20e84410cb2061412c84b9051a45bc13a83a524a60272039c03902ad00ee0238c54807300e48dc803a80a7011c32e403b83de00e619d815706ba0d6c1a78c8918d61c245768a6d007233746424039939611dc173403794ea30341428b6e801f00cc1c4880f0f6200dc00780f8803f007c7658073007639ec01e859b0002014c82f80a5003e3b2c01c807701e23a8c3e3878d1d8e1b7488f925b0b523abc0cc926c80ef00e4051905d08923aea01cc0a5007201da052c035014501de029803b1cf6007c7658ec7078200049c84053803e3b2c01d82011cf500e605280771d5e07c402e8105186200e40294077803e3b2c01d8e7b0b2a0294757805d020a00e46ee803f186201cc03b4039804200e203bc10500ba008403b8ddd00730fc475d865b007101de01d8e7b007a007c765864900ee3b2405687c70f1a094c09f8e83041a3a8c36e8ec6815b00fc988886b047602b488c812d03b9029601d8e7b003e3b2c324803d0b2a00041009311237e446a01cc3f307d63b2475a92cb0c0e101c27f8038814701bc01d8e7b003e3b2c0448ea304063b1c37f86dd013f0004595407387823b1a01dd1d1265a097c888401f803e2e7473d401f813e3aec00f83f107de37747648ca303a1007e000803b003e027c75d80031d5e485c1d9835f23ce4e42029c03f1bb9))) (q (q (ReplayFast.packedGroup 6 0x32846308c730876011c016404f83020c8201bc04b0342008401b8c6f18e2315c21d8047051d00de01087b503b2011c01b404b94b229dc5268a611ada29e2018c9cb00e606e402780630f6a0684296803700b21a2c6b680ef0062034c01c8a58808b46843bf830f2222272c82e80450d620d3c02580730372013c3da806393ee2bbc1448ad4809f31bc53082891811012e82e830f0d621dfc1a7829b0eda00840f88267060a1ab403481a1008e1574426884922fa208c0258a79193e31846468c3318e62c0c17c82dd1ef2205a025c1a10096317c60e8c570cda2962025c55d10921ad41478c29185e48ac610404789c6019c62e8c6d185635b46494045a0ba111c8d0877f0eb20c3c4e5800100262ef45138bdf17ba4f7c18281a317920be41478fe300ee081a01fc30f001203c40014037809e29da00fd05d009200040f38bdc802f011c007c00f0096005c9839110802f012c10c90fb0d6218a2007c9cb011a012c10c80070b3a003c01b808a801f01d403c8da9003e44b2006c063001e033c87d8bff0ee6000c5e1806f002e00345188bdb023e06640d1923917ee21243fb923506da46845fe833b06a21d6414786b317aa2f3492882eb1d720a545db826b26f5003e518800313960c3c1b6813d0676003a00bc00313962ff4273806f17b5003e0598be6800b1ac41ad91b90b160034187830723e6112482e801700da011400281c91126003a00bc01706b600fc151807f02f2029c02b406d856e4954061400d801a0d6c8dc806c801b000c097800d0d6246b431440118406004203fc19301cd009e185802680930ec4024407d80aa28cc04d8a0080f7027c03d8ab9010a2da409a807f174a0d143b9807d143502168d78b4114360a240048ba080ff01fc042808705262caa043c07f25cd02165b48b7f00fe286c03d8ab9026a05244b7833f0fdd01fe30f809e80fb25bc5bf407b8006502c1bb87ef00f643ec5d291af16d21c241a08a1b0346466c5bf407b943610d45bf4077882242da03ad26900f101ce64f8a790512303a036c0f10d6100f601e839c805f031c0178221082d007e303862b0c4e1cf400f4069869e0d741574063861e000a02cc7090f7605fa022c1810089015604b8099019d014e2ce8226809f10ec64e404b800600d41e1404587ca17dc81c403f854610b4153403780aa0512013c0210ade15e4031402380de000e4e5803f0c92028400091c510ee000c01184dd09c6139c5928b2300a62c72011c0030002008c58d80270006000450181a3007e192443b83fb08760a3c58c868b008a0c1c1b6803706761a8406740458002000c0118b1b007e19241fd8a030876068c43b874d0d822cb4924899f05ea00dc06740278d822cb2011c03f0002000c501864910ee1dd401380230e122cb487d80cf026a00ee4b780068047008c0138365007e00040018a03255e21243fb864907f610ec0d188770eea471442b864b0c6210841ab8b2105660c748b74023804e00fc000800314064abc42487f70c920fec21d8877238a02843a686b30d6a2c9458c90f1004604d409d80cf164e43ec596835523ba2c8a013c317007e19241fd8003000203ac1a0804a8047000c000803f0c9221dc35a8b190e9a1abc50192af1096219c1fd8775004643ec596868b06821caa011c3171092068c075830723c5000e000803f0522192443b85cf238a09240508a2105fa000c51a868b009e033c01d86e510fa21d442887ed0046288c18380448047000435a8d6d144a41bc1a883ab02820db414a8fcf05be009c0c1817d0a22008a01dc001007e0a443248877238a028426e84e309ce00ea027c001007e0a440018a351442192443b82fd0b9e47140508bab1776093426e803b944e00ec0298a2e8007000401f82911442192443b82fd0b9e471405090fb0efe1b040678375144a0934183803b1446043c1c18a27009e13740018a2e809f00fc32488770b9e000414886c1144a1dfc1ba830714460a5c87c82131f91012e87d8b2c807f000401f8009165100fe4e58001007e00245fe804b17860bf41a880cf06a62ffc0508bbb17562f6c26e84e317ee2fc402991c48097272c000803f00122ff40258bcd05f602840278bff00b20eac067837300d247143ab9071066a064c13d406980020dcc5e187591756473426e8bf680b30a540008009009e2ffc4e58bfd00962f3417d83731786433c3ac868b222e2fdc86590871025013e360803e80970c1c1b6403f8012000401f80cf21f6272c5fe8bd517fe012c5e18d6d060e2f32025c00117aa00fc06790fb17fe272c5fe8bc31ada2f3401080a1238a01160f28045230d00fe00489cb014200048e2887717aa012c14c804f007e138c26e84e717e22fdc5ed80538126000a027c00114620bd41ba91b70efe2ffa001c11d0006221403681210665012e0018394807f0004518819f139621dc14c87770aba21348be8879007e0dd43bf81d917fd00fe4e5887700020c1c1fd8bcd02c607ec16e403b8002012a01cc11b075100de01b83750efe0db419d89cb0d620d440008b2d1656021458d811b0e1208548e48b22806f0dd43bf875b13960db40108a1b143a281c01b84091416046c3da89f10d62280c1418a0503ca037a01bc34f06a2280c3b889f0804f04ac06c4025808e01f200fc61f0142014a00ec62902d60f6a00ac0090c51) (ReplayFast.packedGroup 4 0x460098e53006237ac0088019059204bc71040198022010400c807100b6004c72980311bd6166c01e812f1c4206ac72686d9005100660098e53006237ac1d8800114ae125c72640118026394c018802b0022393401c9253001e00c46f58e51034a4242009c00f1ca2004c01a8e4d07820012009c0070c52052c39f80788023004471b8e4d076a003c0094011807e388472680311bd6003c72883c10022375c074805d04ce006424b849108fe394c7278e4b0956039427e80c5015100c65ce8e5100620f04726403180622e7401982a9000900ce5ce83b1092a03ca018c06f000900b6079801387960016004802d0026000c0188a0d05122cd4019803700f61dd40018289166a46bc0028b4916c62abc09a833f007500de8d7858b06122d246d48503085100ce4e58013000600c40168a0d05122cd48d793c100bd00c60098003005a272c0198291006246bc9e0804a80630c1c01682910026000c01986b113ee36a453c91af14c241743da8a4c805b0004006801316de272c01991af18de4f0464f802d0d6241743708aee805b32746178d6d060e317a009d1ad008a46843bf911113960004016801317ba0334041916f022a01ac026402d808a46843bf876d22220cec18789cb00421ac41a7803101061ab48b78069043a012c0278037193e)) (q (ReplayFast.packedGroup 3 0x44224800501e60ae412c9110801700d401f801f003600d40048449000a005c03580f327c2464c03285c524f60ae4010810b001618240b9846d0025008632288a4803700d40028021006a002400d844901c5006e01f8035004200440f0802700d6046c0048449268e03cc02483ad00a2006a010c0350012014c01385f6803f005c008c0110435006e010802e8033008400d401380420492008c9cb007e010c0088197173a002405d805720f204c408b83750eb6004c0409076802700842b785a7038249b42248175003d004698e8796801f0024007803f1c41003e00780311bd600440f880131ca60b2472890911c99) (q (ReplayFast.packedGroup 2 0x14007800d26ae01f2001c03f0006004c008800b0012112400e86bd232600b2009c77b000643ec0058009007e171c00c859d0bc64174224938921ae02bc0038001001a003c0d680cf00aa01840d0852b05fe28aa001c0030017272c01a8009001617dc004844901c60012005c01b006a002401f800b0b3a) (ReplayFast.packedGroup 0 0xb0046002c00a800b001243ec001905d0892009405780070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29469 : (runProg 6 (evenMask 217) (s29469,get4 s29469 0) p29469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6329 := (m.poolC false [20, 43] [30] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h34 h48 h68 h72 h76 h88 h90 h96 h102 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u98 := (R u34 Z1712 34)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s29469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,Z7719,(R u1 Z3 1)⟩,⟨(R u24 Z983 24),(R Z4766 u72 72),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z1999 u47 47),(R Z5421 u90 90),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u49 Z2719 49),Z6928,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1185 24),(R (R Z4873 u72 72) u102 102),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2139,(R Z5755 u102 102),Z2139,Z2139⟩,⟨(R u113 Z2958 113),Z7065,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z485 u12 12),Z4208,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R (R Z1419 u12 12) u32 32),(R Z5164 u102 102),(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,⟨Z2330,Z6120,Z2330,Z2330⟩,⟨(R Z3122 u108 108),Z7223,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z723 u80 80),Z4460,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u34 Z1726 34),(R Z5284 u102 102),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u113 Z2534 113),Z6484,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),(R Z7418 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3670,(R Z7790 u108 108),(R u65 Z26 65)⟩,⟨Z1031,(R (R Z4785 u72 72) u90 90),Z1031,Z1031⟩,⟨Z2034,(R Z5522 u90 90),Z2034,Z2034⟩,⟨(R u118 Z2797 118),Z6975,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z271,(R Z3986 u72 72),Z271,Z271⟩,⟨Z1280,(R Z4902 u72 72),Z1280,Z1280⟩,⟨Z2155,Z5788,Z2155,Z2155⟩,⟨Z3005,(R Z7113 u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z551 79),Z4264,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,Z5200,Z1471,Z1471⟩,⟨Z2358,Z6192,Z2358,Z2358⟩,⟨(R u127 Z3166 127),Z7245,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4568,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1796,Z5310,Z1796,Z1796⟩,⟨(R u113 Z2571 113),Z6600,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3378,Z7570,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3735,Z7831,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u24 Z1079 24),(R Z4805 u72 72),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),(R Z5560 u90 90),(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨(R u127 Z2847 127),Z7009,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4028 u72 72),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1299,Z5075,Z1299,Z1299⟩,⟨Z2198,(R Z5816 u102 102),Z2198,Z2198⟩,⟨(R u127 Z3056 127),Z7162,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4322,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1507,Z5220,Z1507,Z1507⟩,⟨(R (R Z2396 u102 102) u112 112),Z6268,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u118 Z3221 118),(R Z7278 u108 108),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z903,Z4632,Z903,Z903⟩,⟨(R u34 Z1832 34),(R Z5333 u90 90),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u113 Z2634 113),(R Z6676 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,Z7617,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u118 Z1121 118),(R Z4839 u72 72),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2113,Z5616,Z2113,Z2113⟩,⟨(R u49 Z2917 49),Z7031,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4156 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,(R Z5113 u90 90),Z1366,Z1366⟩,⟨(R u48 Z2253 48),Z6036,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3093,Z7185,Z3093,Z3093⟩⟩,⟨⟨Z692,(R (R Z4388 u90 90) u102 102),Z692,Z692⟩,⟨Z1546,Z5245,Z1546,Z1546⟩,⟨(R u49 Z2510 49),Z6408,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),Z7350,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z951,Z4704,Z951,Z951⟩,⟨(R Z1920 u102 102),(R Z5382 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2679,Z6902,Z2679,Z2679⟩,⟨Z3553,Z7670,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R Z7726 u108 108),(R u1 Z8 1)⟩,⟨Z998,(R Z4771 u72 72),Z998,Z998⟩,⟨Z2007,Z5444,Z2007,Z2007⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6937,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z238 65),Z3876,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1192 24),(R Z4880 u72 72),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2143,(R Z5760 u102 102),Z2143,Z2143⟩,⟨Z2977,Z7076,Z2977,Z2977⟩⟩,⟨⟨(R u76 Z498 76),Z4224,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u96 Z1427 96),Z5175,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2343,Z6140,Z2343,Z2343⟩,⟨(R u63 Z3128 63),Z7231,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4476,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5291,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u113 Z2538 113),Z6512,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,(R Z7429 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,Z7804,(R u65 Z30 65)⟩,⟨Z1051,(R (R Z4790 u72 72) u102 102),Z1051,Z1051⟩,⟨(R u48 Z2038 48),(R Z5543 u90 90),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 (R Z2803 u102 102) 118),Z6984,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z3996 u72 72) u90 90),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1286 u90 90),(R Z5059 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2169,(R Z5793 u102 102),Z2169,Z2169⟩,⟨(R Z3015 u90 90),Z7127,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4280 u102 102),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1481,Z5205,Z1481,Z1481⟩,⟨(R u48 Z2362 48),Z6212,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3198 u54 54),(R Z7260 u108 108),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4592 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1813,Z5314,Z1813,Z1813⟩,⟨Z2594,Z6616,Z2594,Z2594⟩,⟨Z3412,Z7577,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,Z7837,(R u65 Z69 65)⟩,⟨(R u24 Z1087 24),(R Z4811 u72 72),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R Z5566 u90 90),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨Z2859,Z7015,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),(R Z4040 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1303,Z5081,Z1303,Z1303⟩,⟨Z2229,Z5835,Z2229,Z2229⟩,⟨(R u127 Z3063 127),Z7169,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4344,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1518,(R Z5225 u90 90),Z1518,Z1518⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6284,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),(R Z7284 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z914 u90 90),Z4648,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u68 Z1863 68),Z5342,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2652,(R Z6688 u108 108),Z2652,Z2652⟩,⟨Z3493,(R Z7624 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3829,(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨(R u24 Z1130 24),(R Z4846 u72 72),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2121,(R Z5624 u102 102),Z2121,Z2121⟩,⟨(R u49 Z2927 49),Z7040,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4172,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1376,(R Z5129 u102 102),Z1376,Z1376⟩,⟨(R Z2266 u12 12),Z6056,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3097,Z7193,Z3097,Z3097⟩⟩,⟨⟨Z697,(R Z4404 u90 90),Z697,Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5256,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),Z6428,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),(R Z7372 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z965,Z4726,Z965,Z965⟩,⟨(R u34 Z1929 34),(R Z5388 u102 102),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2690,Z6909,Z2690,Z2690⟩,⟨Z3563,(R Z7678 u108 108),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3642,(R Z7771 u108 108),(R (R u1 Z18 1) u33 33)⟩,⟨(R u68 Z1006 68),(R Z4776 u72 72),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2016,(R Z5476 u102 102),Z2016,Z2016⟩,⟨(R u113 Z2744 113),Z6943,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z249,Z3882,Z249,Z249⟩,⟨(R u24 Z1201 24),(R Z4887 u72 72),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u34 Z2147 34),Z5772,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨Z2984,Z7098,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z525 15),Z4242,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u96 Z1438 96),Z5185,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2348,Z6156,Z2348,Z2348⟩,⟨(R u127 Z3151 127),Z7235,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4492,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1770,Z5296,Z1770,Z1770⟩,⟨(R u49 Z2543 49),Z6524,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3323,(R Z7463 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3701,(R Z7811 u108 108),Z35⟩,⟨Z1063,(R Z4796 u72 72),Z1063,Z1063⟩,⟨Z2043,(R Z5549 u90 90),Z2043,Z2043⟩,⟨(R u63 Z2814 63),Z6989,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4004 u72 72),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1291,(R Z5064 u102 102),Z1291,Z1291⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5800 u102 102),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u63 Z3019 63),Z7146,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4296,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R Z1494 u95 95),Z5209,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2366,Z6224,Z2366,Z2366⟩,⟨(R Z3203 u54 54),Z7266,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4600 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1818,Z5319,Z1818,Z1818⟩,⟨(R u49 Z2598 49),(R Z6636 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,Z7587,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R Z7847 u108 108),(R u1 Z103 1)⟩,⟨Z1107,(R (R Z4819 u72 72) u90 90),Z1107,Z1107⟩,⟨Z2095,(R Z5578 u90 90),Z2095,Z2095⟩,⟨(R u118 Z2886 118),Z7019,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4048 u72 72),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1307,Z5086,Z1307,Z1307⟩,⟨(R Z2238 u108 108),Z5845,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3079,Z7176,Z3079,Z3079⟩⟩,⟨⟨Z671,Z4352,Z671,Z671⟩,⟨(R u96 Z1529 96),(R Z5229 u90 90),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u48 Z2471 48),Z6316,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u63 Z3240 63),Z7291,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z925,Z4664,Z925,Z925⟩,⟨Z1874,Z5353,Z1874,Z1874⟩,⟨Z2667,Z6884,Z2667,Z2667⟩,⟨Z3500,(R Z7638 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3848,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨Z1171,(R Z4861 u72 72),Z1171,Z1171⟩,⟨Z2130,Z5670,Z2130,Z2130⟩,⟨(R u113 Z2940 113),Z7045,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z465,Z4188,Z465,Z465⟩,⟨(R Z1392 u95 95),Z5155,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2312,Z6080,Z2312,Z2312⟩,⟨Z3108,Z7201,Z3108,Z3108⟩⟩,⟨⟨Z714,(R Z4418 u90 90),Z714,Z714⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z5275,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u113 Z2526 113),Z6448,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R Z7383 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z970,(R Z4751 u72 72),Z970,Z970⟩,⟨(R u34 Z1937 34),Z5400,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2695,Z6913,Z2695,Z2695⟩,⟨Z3578,Z7697,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,Z7779,(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),(R Z4781 u72 72),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2028,Z5506,Z2028,Z2028⟩,⟨(R u118 Z2788 118),Z6962,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z263,(R Z3978 u72 72),Z263,Z263⟩,⟨Z1256,(R Z4892 u72 72),Z1256,Z1256⟩,⟨(R u34 Z2151 34),Z5778,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2992,Z7104,Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4252,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1452,Z5195,Z1452,Z1452⟩,⟨(R u48 Z2352 48),Z6172,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3162 127),Z7241,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4512,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1783,Z5301,Z1783,Z1783⟩,⟨(R u49 Z2550 49),Z6580,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3327,(R Z7479 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R Z7824 u108 108),(R u1 Z43 1)⟩,⟨Z1075,(R Z4800 u72 72),Z1075,Z1075⟩,⟨(R u48 Z2048 48),(R (R Z5554 u90 90) u102 102),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u127 Z2834 127),Z7003,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4016 u72 72) u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1295,Z5071,Z1295,Z1295⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5809 u102 102),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u127 Z3045 127),Z7154,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4312,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1499 u95 95),Z5214,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2381,Z6248,Z2381,Z2381⟩,⟨(R u118 Z3214 118),(R Z7273 u108 108),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z886,(R Z4618 u102 102),Z886,Z886⟩,⟨Z1824,Z5325,Z1824,Z1824⟩,⟨(R u113 Z2623 113),(R Z6656 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,Z7601,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3767,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u118 Z1111 118),(R Z4828 u72 72),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R Z2107 u33 33),(R Z5589 u102 102),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u118 Z2897 118),Z7026,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u1 Z414 1),Z4132,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z5095,Z1343,Z1343⟩,⟨Z2245,Z5890,Z2245,Z2245⟩,⟨Z3087,Z7181,Z3087,Z3087⟩⟩,⟨⟨Z688,Z4366,Z688,Z688⟩,⟨Z1536,(R Z5234 u90 90),Z1536,Z1536⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6332 u108 108),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3249 127),Z7329,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z941,Z4684,Z941,Z941⟩,⟨(R Z1894 u33 33),Z5376,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2671,Z6895,Z2671,Z2671⟩,⟨Z3521,Z7661,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3860,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4867 u72 72),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2135,(R Z5678 u102 102),Z2135,Z2135⟩,⟨(R u113 Z2952 113),Z7050,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4197 u90 90),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1398,(R Z5159 u102 102),Z1398,Z1398⟩,⟨Z2326,Z6100,Z2326,Z2326⟩,⟨(R Z3118 u108 108),Z7219,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4436 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5279 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),Z6468,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7391 u108 108),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u24 Z975 24),(R (R Z4759 u72 72) u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1980,Z5406,Z1980,Z1980⟩,⟨Z2699,Z6919,Z2699,Z2699⟩,⟨Z3591,Z7711,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,Z7722,(R u1 Z4 1)⟩,⟨Z985,(R Z4768 u72 72),Z985,Z985⟩,⟨(R Z2001 u47 47),(R (R Z5422 u90 90) u102 102),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6929,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1186 24),(R (R Z4874 u72 72) u102 102),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2140,(R Z5756 u102 102),Z2140,Z2140⟩,⟨Z2961,Z7067,Z2961,Z2961⟩⟩,⟨⟨(R u76 Z486 76),(R Z4218 u102 102),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R (R Z1420 u12 12) u32 32),Z5170,(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨Z2331,Z6124,Z2331,Z2331⟩,⟨(R Z3123 u108 108),Z7224,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z727 15),Z4462,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u34 Z1727 34),Z5285,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u113 Z2535 113),Z6492,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7422,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3680,(R Z7798 u108 108),(R u65 Z27 65)⟩,⟨Z1032,(R Z4786 u72 72),Z1032,Z1032⟩,⟨(R u48 Z2035 48),(R (R Z5523 u90 90) u102 102),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6976,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨Z272,(R Z3988 u72 72),Z272,Z272⟩,⟨(R Z1282 u90 90),(R Z4903 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u34 Z2156 34),(R Z5789 u102 102),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3012,Z7117,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z555 79),Z4274,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,Z5201,Z1478,Z1478⟩,⟨(R u48 Z2359 48),Z6200,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3175,Z7247,Z3175,Z3175⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4572,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1798,Z5311,Z1798,Z1798⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6604,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3380,Z7571,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3738,(R Z7833 u108 108),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1081,(R Z4806 u72 72),Z1081,Z1081⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5561 u90 90),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u127 Z2850 127),Z7010,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4030 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1300,Z5076,Z1300,Z1300⟩,⟨Z2203,Z5817,Z2203,Z2203⟩,⟨(R u127 Z3057 127),(R Z7163 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4332,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1508,Z5221,Z1508,Z1508⟩,⟨(R Z2397 u112 112),Z6272,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3222,Z7280,Z3222,Z3222⟩⟩,⟨⟨(R Z911 u90 90),Z4638,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1843 u4 4),(R Z5337 u90 90),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2635 113),(R Z6677 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3467,(R Z7618 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u118 Z1122 118),(R (R Z4840 u72 72) u102 102),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2115,(R Z5617 u102 102),Z2115,Z2115⟩,⟨(R u49 Z2920 49),Z7033,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4160,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,Z5117,Z1369,Z1369⟩,⟨(R u48 Z2254 48),Z6040,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3094,Z7187,Z3094,Z3094⟩⟩,⟨⟨Z693,(R Z4392 u90 90),Z693,Z693⟩,⟨(R Z1551 u90 90),Z5248,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2511 49),Z6416,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3255 127),Z7352,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z952,Z4708,Z952,Z952⟩,⟨(R Z1922 u102 102),(R Z5383 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2682,Z6904,Z2682,Z2682⟩,⟨Z3559,Z7672,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3637,Z7727,(R u1 Z9 1)⟩,⟨(R u68 Z999 68),(R Z4772 u72 72),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2010,(R Z5445 u102 102),Z2010,Z2010⟩,⟨(R u113 Z2738 113),Z6939,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1194 24),(R Z4881 u72 72),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u34 Z2144 34),Z5762,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2978,Z7081,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z500 76),Z4228,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u76 Z1428 76),Z5176,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2344,Z6144,Z2344,Z2344⟩,⟨(R u63 Z3136 63),Z7232,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4480 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5292,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2539 113),(R Z6513 u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3319,(R Z7439 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,Z7807,(R u65 Z31 65)⟩,⟨Z1052,(R Z4791 u72 72),Z1052,Z1052⟩,⟨(R u48 Z2039 48),(R Z5544 u90 90),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6985,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z3998 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1287,Z5060,Z1287,Z1287⟩,⟨Z2172,(R Z5794 u102 102),Z2172,Z2172⟩,⟨(R Z3016 u90 90),Z7137,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u76 Z594 76),Z4284,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1482,Z5206,Z1482,Z1482⟩,⟨(R u48 Z2363 48),(R Z6216 u108 108),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3199 u54 54),Z7262,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4593 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1814,Z5315,Z1814,Z1814⟩,⟨(R u49 Z2595 49),Z6620,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3413,Z7581,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3759,Z7839,Z88⟩,⟨(R u24 Z1088 24),(R Z4812 u72 72),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2083,(R Z5572 u90 90),Z2083,Z2083⟩,⟨(R u24 Z2866 24),Z7016,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4042 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1304,Z5082,Z1304,Z1304⟩,⟨Z2230,Z5838,Z2230,Z2230⟩,⟨Z3068,Z7171,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z659 79),Z4346,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1519,(R (R Z5226 u90 90) u102 102),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6292,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),(R Z7286 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z915 u90 90),Z4649,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5343 u102 102),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2658,Z6692,Z2658,Z2658⟩,⟨Z3495,(R Z7626 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3830,(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨(R u24 Z1133 24),(R Z4847 u72 72),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2122,(R Z5663 u102 102),Z2122,Z2122⟩,⟨(R u49 Z2929 49),Z7041,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4178,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,Z5137,Z1382,Z1382⟩,⟨Z2295,Z6060,Z2295,Z2295⟩,⟨Z3099,Z7196,Z3099,Z3099⟩⟩,⟨⟨Z705,(R Z4410 u90 90),Z705,Z705⟩,⟨(R u96 Z1645 96),(R Z5268 u102 102),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2522 49),(R Z6432 u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7374,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z966,Z4728,Z966,Z966⟩,⟨(R u34 Z1931 34),(R Z5389 u102 102),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2691,Z6910,Z2691,Z2691⟩,⟨Z3564,(R Z7679 u108 108),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,Z7775,(R u65 Z19 65)⟩,⟨(R u68 Z1010 68),(R Z4777 u72 72),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2024,(R Z5478 u102 102),Z2024,Z2024⟩,⟨(R u113 Z2745 113),Z6945,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z251,Z3883,Z251,Z251⟩,⟨(R (R u24 Z1204 24) u32 32),(R Z4888 u72 72),(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2148,Z5773,Z2148,Z2148⟩,⟨Z2986,Z7100,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z530 15),Z4246,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5186,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u48 Z2349 48),Z6160,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3152 127),Z7237,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4496,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1771,Z5297,Z1771,Z1771⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6532,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3324,(R Z7469 u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3703,Z7814,(R u1 Z40 1)⟩,⟨Z1071,(R Z4797 u72 72),Z1071,Z1071⟩,⟨(R u48 Z2044 48),(R Z5550 u90 90),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u63 Z2815 63),Z6991,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4010 u72 72),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1292,Z5066,Z1292,Z1292⟩,⟨(R Z2185 u108 108),(R Z5801 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3024 63),(R Z7147 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z618,Z4302,Z618,Z618⟩,⟨(R Z1495 u95 95),Z5210,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2367,Z6232,Z2367,Z2367⟩,⟨(R u118 Z3208 118),(R Z7267 u108 108),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4604 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u34 Z1819 34),Z5320,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 Z2610 49),Z6640,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,Z7597,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,Z7850,(R u1 Z104 1)⟩,⟨Z1108,(R (R Z4820 u72 72) u90 90),Z1108,Z1108⟩,⟨Z2096,(R Z5584 u90 90),Z2096,Z2096⟩,⟨(R u118 Z2888 118),Z7021,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u24 Z369 24),Z4122,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1308,Z5087,Z1308,Z1308⟩,⟨(R Z2240 u108 108),Z5852,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3081,Z7177,Z3081,Z3081⟩⟩,⟨⟨Z676,Z4358,Z676,Z676⟩,⟨(R u96 Z1530 96),(R Z5230 u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u48 Z2472 48),Z6320,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨(R u63 Z3241 63),Z7296,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z926,Z4668,Z926,Z926⟩,⟨Z1879,(R Z5354 u102 102),Z1879,Z1879⟩,⟨Z2668,Z6886,Z2668,Z2668⟩,⟨Z3505,Z7642,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z194,Z3854,Z194,Z194⟩,⟨Z1174,(R Z4862 u72 72),Z1174,Z1174⟩,⟨Z2131,Z5671,Z2131,Z2131⟩,⟨(R u113 Z2943 113),Z7046,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z466,Z4190,Z466,Z466⟩,⟨(R Z1393 u95 95),Z5156,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2313,(R Z6084 u108 108),Z2313,Z2313⟩,⟨Z3110,Z7215,Z3110,Z3110⟩⟩,⟨⟨Z715,(R Z4420 u90 90),Z715,Z715⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),Z5276,(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨(R u113 Z2527 113),Z6452,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7385,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u24 Z971 24),(R Z4752 u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u34 Z1942 34),Z5401,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2696,Z6914,Z2696,Z2696⟩,⟨Z3582,(R Z7700 u108 108),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R Z7782 u108 108),(R u65 Z23 65)⟩,⟨(R Z1018 u88 88),(R Z4782 u72 72),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2029,Z5507,Z2029,Z2029⟩,⟨(R u118 Z2790 118),Z6965,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z267,(R Z3980 u72 72),Z267,Z267⟩,⟨Z1259,(R Z4893 u72 72),Z1259,Z1259⟩,⟨Z2152,Z5781,Z2152,Z2152⟩,⟨Z2994,Z7106,Z2994,Z2994⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4254,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1468,Z5196,Z1468,Z1468⟩,⟨Z2353,Z6176,Z2353,Z2353⟩,⟨(R u127 Z3163 127),Z7242,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4556 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1786 u33 33),Z5302,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6584 u108 108),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3345,(R Z7482 u108 108),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3722,(R Z7826 u108 108),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1076,(R Z4801 u72 72),Z1076,Z1076⟩,⟨(R u48 Z2050 48),(R (R Z5556 u90 90) u102 102),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z2837 127),(R Z7004 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4018 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1296,Z5072,Z1296,Z1296⟩,⟨Z2189,(R Z5810 u102 102),Z2189,Z2189⟩,⟨(R u127 Z3049 127),Z7157,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4314 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1500,Z5215,Z1500,Z1500⟩,⟨Z2384,Z6252,Z2384,Z2384⟩,⟨(R u118 Z3217 118),Z7274,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z887,(R Z4620 u102 102),Z887,Z887⟩,⟨Z1826,Z5326,Z1826,Z1826⟩,⟨(R u113 Z2624 113),Z6660,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,Z7604,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3773,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u118 Z1112 118),(R (R Z4829 u72 72) u102 102),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R Z2108 u33 33),(R Z5608 u102 102),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u118 Z2899 118),(R Z7027 u108 108),(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4136 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1344,(R Z5105 u90 90),Z1344,Z1344⟩,⟨(R u48 Z2247 48),Z5902,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3088,Z7182,Z3088,Z3088⟩⟩,⟨⟨Z689,(R Z4372 u90 90),Z689,Z689⟩,⟨(R u96 Z1540 96),Z5237,(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6336,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u127 Z3250 127),Z7340,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z948,Z4688,Z948,Z948⟩,⟨(R Z1896 u33 33),Z5379,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2672,(R Z6896 u108 108),Z2672,Z2672⟩,⟨Z3524,(R Z7662 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z4868 u72 72) u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2136,Z5701,Z2136,Z2136⟩,⟨(R u113 Z2953 113),Z7052,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4198 u90 90),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1403,(R Z5160 u102 102),Z1403,Z1403⟩,⟨Z2327,Z6104,Z2327,Z2327⟩,⟨Z3119,Z7220,Z3119,Z3119⟩⟩,⟨⟨(R Z719 u80 80),Z4444,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5280 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),Z6472,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),Z7392,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u24 Z977 24),(R Z4761 u72 72),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1981,Z5411,Z1981,Z1981⟩,⟨Z2700,Z6924,Z2700,Z2700⟩,⟨Z3593,(R Z7713 u108 108),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R Z7723 u108 108),(R u1 Z5 1)⟩,⟨(R u24 Z988 24),(R Z4769 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z2002 u47 47),(R Z5428 u90 90),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6933,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1188 24),(R (R Z4875 u72 72) u102 102),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u34 Z2141 34),(R Z5758 u102 102),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2965,Z7069,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z489 76),(R Z4220 u102 102),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u96 Z1425 96),Z5172,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2340,Z6128,Z2340,Z2340⟩,⟨Z3124,Z7226,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z728 15),Z4464,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5289,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u113 Z2536 113),Z6500,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7425,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,Z7799,(R u65 Z28 65)⟩,⟨Z1046,(R Z4787 u72 72),Z1046,Z1046⟩,⟨Z2036,(R Z5530 u90 90),Z2036,Z2036⟩,⟨(R u118 Z2801 118),(R Z6977 u108 108),(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨Z273,(R Z3990 u72 72),Z273,Z273⟩,⟨(R Z1283 u90 90),Z5057,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2159,(R Z5790 u102 102),Z2159,Z2159⟩,⟨(R Z3013 u90 90),Z7121,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z556 79),Z4276,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,Z5202,Z1479,Z1479⟩,⟨(R u48 Z2360 48),Z6204,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3177,Z7257,Z3177,Z3177⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4584,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1799,Z5312,Z1799,Z1799⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6608,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3394,Z7572,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R Z7834 u108 108),(R u65 Z66 65)⟩,⟨Z1082,(R Z4807 u72 72),Z1082,Z1082⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R Z5563 u90 90),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R u127 Z2852 127),(R Z7011 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4032 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1301,Z5078,Z1301,Z1301⟩,⟨(R Z2212 u47 47),Z5821,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3061 127),(R Z7164 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4334 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,(R Z5222 u90 90),Z1510,Z1510⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6276 u108 108),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u118 Z3223 118),Z7282,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R Z912 u90 90),Z4640,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u68 Z1851 68),(R Z5338 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2636 113),(R Z6680 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3488,Z7622,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1123 u88 88),(R Z4842 u72 72),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2116,(R Z5619 u102 102),Z2116,Z2116⟩,⟨(R u49 Z2921 49),Z7037,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4164,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,(R Z5118 u102 102),Z1371,Z1371⟩,⟨Z2256,Z6044,Z2256,Z2256⟩,⟨Z3095,Z7189,Z3095,Z3095⟩⟩,⟨⟨Z694,(R Z4396 u90 90),Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5249 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2514 49),Z6420,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),Z7367,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z960,Z4722,Z960,Z960⟩,⟨Z1923,(R Z5385 u102 102),Z1923,Z1923⟩,⟨Z2684,Z6906,Z2684,Z2684⟩,⟨Z3560,(R Z7673 u108 108),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3639,Z7731,(R u1 Z10 1)⟩,⟨(R u68 Z1004 68),(R Z4774 u72 72),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2013,Z5470,Z2013,Z2013⟩,⟨(R u113 Z2739 113),Z6940,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z244,Z3880,Z244,Z244⟩,⟨(R u24 Z1195 24),(R Z4883 u72 72),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u34 Z2145 34),Z5767,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2980,Z7095,Z2980,Z2980⟩⟩,⟨⟨(R Z510 u90 90),Z4232,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u76 Z1430 76),Z5177,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2345,Z6148,Z2345,Z2345⟩,⟨(R u63 Z3139 63),(R Z7233 u108 108),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4484,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5293,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2540 113),(R Z6516 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,(R Z7456 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3697,(R Z7808 u108 108),(R u65 Z32 65)⟩,⟨Z1053,(R Z4792 u72 72),Z1053,Z1053⟩,⟨Z2040,(R Z5545 u90 90),Z2040,Z2040⟩,⟨(R u118 (R Z2805 u102 102) 118),Z6986,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4000 u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1289,Z5061,Z1289,Z1289⟩,⟨Z2181,(R Z5796 u102 102),Z2181,Z2181⟩,⟨(R Z3017 u90 90),(R Z7140 u108 108),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4288,(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1483,Z5207,Z1483,Z1483⟩,⟨(R u48 Z2364 48),Z6220,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3200,Z7264,Z3200,Z3200⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4596 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1815,Z5317,Z1815,Z1815⟩,⟨(R u49 Z2596 49),Z6628,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3417,(R Z7583 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,(R Z7843 u108 108),(R u1 Z101 1)⟩,⟨(R u24 Z1090 24),(R (R Z4816 u72 72) u90 90),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2084,(R Z5574 u90 90),Z2084,Z2084⟩,⟨(R u24 Z2878 24),(R Z7017 u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4044 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1305,Z5083,Z1305,Z1305⟩,⟨(R Z2236 u108 108),Z5841,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3071,Z7173,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z660 79),Z4348,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1520,(R Z5227 u90 90),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6300,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),Z7287,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z917,Z4652,Z917,Z917⟩,⟨Z1871,Z5349,Z1871,Z1871⟩,⟨Z2664,Z6700,Z2664,Z2664⟩,⟨Z3496,Z7629,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3842,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1167,(R (R Z4859 u72 72) u102 102),Z1167,Z1167⟩,⟨Z2125,Z5665,Z2125,Z2125⟩,⟨(R u49 Z2930 49),Z7042,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z455,Z4180,Z455,Z455⟩,⟨(R Z1388 u95 95),(R Z5148 u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2300,Z6068,Z2300,Z2300⟩,⟨Z3101,(R Z7197 u108 108),Z3101,Z3101⟩⟩,⟨⟨Z706,(R Z4412 u90 90),Z706,Z706⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),Z5270,(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6436,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3264,(R Z7378 u108 108),Z3264,Z3264⟩⟩,⟨⟨Z967,Z4730,Z967,Z967⟩,⟨Z1933,Z5394,Z1933,Z1933⟩,⟨Z2692,Z6911,Z2692,Z2692⟩,⟨Z3572,(R Z7681 u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z7777 u108 108),(R u65 Z20 65)⟩,⟨Z1011,(R Z4778 u72 72),Z1011,Z1011⟩,⟨Z2025,(R Z5480 u102 102),Z2025,Z2025⟩,⟨(R u118 Z2781 118),Z6959,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z261,Z3885,Z261,Z261⟩,⟨Z1235,(R Z4889 u72 72),Z1235,Z1235⟩,⟨Z2149,Z5774,Z2149,Z2149⟩,⟨Z2989,Z7101,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z531 15),Z4248,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1440 76),Z5193,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u48 Z2350 48),Z6168,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3153 127),Z7239,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4502,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1772,Z5298,Z1772,Z1772⟩,⟨(R u49 Z2545 49),Z6572,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3325,(R Z7474 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,Z7822,(R u1 Z41 1)⟩,⟨Z1072,(R Z4798 u72 72),Z1072,Z1072⟩,⟨(R u48 Z2045 48),(R (R Z5552 u90 90) u102 102),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u63 Z2823 63),Z7001,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z300,(R Z4012 u72 72),Z300,Z300⟩,⟨Z1293,Z5068,Z1293,Z1293⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5802 u102 102),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u63 Z3025 63),Z7151,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4306,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1496 u95 95),Z5212,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2368,Z6236,Z2368,Z2368⟩,⟨(R u118 Z3211 118),Z7269,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z864,(R Z4612 u102 102),Z864,Z864⟩,⟨(R u34 Z1820 34),Z5321,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2621 113),Z6644,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3452,Z7599,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3764,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R u118 Z1109 118),(R (R Z4823 u72 72) u90 90),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R Z2104 u33 33),(R Z5586 u90 90),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2891,(R Z7022 u108 108),Z2891,Z2891⟩⟩,⟨⟨(R Z375 u4 4),Z4124,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1310,Z5092,Z1310,Z1310⟩,⟨Z2241,Z5882,Z2241,Z2241⟩,⟨Z3085,Z7179,Z3085,Z3085⟩⟩,⟨⟨Z682,Z4362,Z682,Z682⟩,⟨Z1534,(R Z5232 u90 90),Z1534,Z1534⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6328,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7304,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z939,Z4672,Z939,Z939⟩,⟨Z1885,Z5360,Z1885,Z1885⟩,⟨Z2669,Z6892,Z2669,Z2669⟩,⟨Z3510,Z7652,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3858,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4865 u72 72),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2133,(R Z5675 u102 102),Z2133,Z2133⟩,⟨(R u113 Z2946 113),Z7047,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z476,Z4192,Z476,Z476⟩,⟨Z1394,(R Z5157 u102 102),Z1394,Z1394⟩,⟨(R Z2318 u47 47),Z6088,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3112,Z7216,Z3112,Z3112⟩⟩,⟨⟨Z716,Z4424,Z716,Z716⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R Z5277 u102 102),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R u113 Z2528 113),Z6460,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),(R Z7388 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z972,(R Z4753 u72 72),Z972,Z972⟩,⟨Z1977,Z5402,Z1977,Z1977⟩,⟨Z2697,Z6916,Z2697,Z2697⟩,⟨Z3585,Z7706,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,(R Z7787 u108 108),(R u65 Z24 65)⟩,⟨Z1023,(R Z4783 u72 72),Z1023,Z1023⟩,⟨Z2030,(R Z5511 u90 90),Z2030,Z2030⟩,⟨(R u118 Z2792 118),Z6967,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨Z269,(R Z3982 u72 72),Z269,Z269⟩,⟨Z1260,(R Z4897 u72 72),Z1260,Z1260⟩,⟨(R u34 Z2153 34),Z5786,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3002,Z7107,Z3002,Z3002⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4256,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1469,Z5198,Z1469,Z1469⟩,⟨Z2354,Z6184,Z2354,Z2354⟩,⟨(R u127 Z3164 127),(R Z7243 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4564,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R Z1788 u33 33),Z5304,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6588,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3372,Z7567,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3729,Z7827,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u24 Z1077 24),(R Z4803 u72 72),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2053,(R (R Z5557 u90 90) u102 102),Z2053,Z2053⟩,⟨(R u127 Z2840 127),Z7005,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4020 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1297,Z5073,Z1297,Z1297⟩,⟨Z2191,(R Z5814 u102 102),Z2191,Z2191⟩,⟨(R u127 Z3050 127),(R Z7158 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4316 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1505,Z5216,Z1505,Z1505⟩,⟨Z2393,Z6260,Z2393,Z2393⟩,⟨(R u118 Z3218 118),Z7275,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z888,Z4624,Z888,Z888⟩,⟨(R u34 Z1829 34),(R Z5330 u90 90),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2632 113),Z6664,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,Z7606,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3774,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1119,(R Z4831 u72 72),Z1119,Z1119⟩,⟨Z2110,Z5610,Z2110,Z2110⟩,⟨(R Z2910 u88 88),(R Z7028 u108 108),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z426 1),Z4140,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1363,(R (R Z5106 u90 90) u102 102),Z1363,Z1363⟩,⟨(R u48 Z2248 48),Z5918,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3091,(R Z7183 u108 108),Z3091,Z3091⟩⟩,⟨⟨Z690,(R Z4376 u90 90),Z690,Z690⟩,⟨(R u96 Z1541 96),(R Z5238 u102 102),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6340,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨(R u127 Z3251 127),(R Z7348 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z949,Z4692,Z949,Z949⟩,⟨(R Z1918 u102 102),Z5380,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2673,Z6900,Z2673,Z2673⟩,⟨Z3525,(R Z7668 u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3863,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1181 u95 95),(R (R Z4869 u72 72) u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2137,(R Z5753 u102 102),Z2137,Z2137⟩,⟨(R u113 Z2955 113),(R Z7063 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4204,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1409,(R Z5162 u102 102),Z1409,Z1409⟩,⟨Z2328,Z6108,Z2328,Z2328⟩,⟨(R Z3120 u108 108),Z7221,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z720 u80 80),Z4448,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u34 Z1723 34),(R Z5282 u102 102),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2532 113),(R Z6476 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),Z7394,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z979,(R Z4762 u72 72),Z979,Z979⟩,⟨Z1983,Z5415,Z1983,Z1983⟩,⟨(R u49 Z2712 49),Z6925,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3595,Z7717,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R Z7724 u108 108),(R u1 Z6 1)⟩,⟨(R Z994 u4 4),(R (R Z4770 u72 72) u90 90),(R Z994 u4 4),(R Z994 u4 4)⟩,⟨Z2004,(R Z5429 u90 90),Z2004,Z2004⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6935,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1189 24),(R Z4877 u72 72),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2142,(R Z5759 u102 102),Z2142,Z2142⟩,⟨Z2969,Z7073,Z2969,Z2969⟩⟩,⟨⟨(R u76 Z496 76),Z4222,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5173,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2342,Z6136,Z2342,Z2342⟩,⟨(R u63 Z3127 63),Z7227,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z729 15),Z4468,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5290,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u113 Z2537 113),Z6504,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,Z7428,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,(R Z7803 u108 108),(R u65 Z29 65)⟩,⟨Z1048,(R Z4789 u72 72),Z1048,Z1048⟩,⟨Z2037,(R (R Z5542 u90 90) u102 102),Z2037,Z2037⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6983,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨Z290,(R (R Z3994 u72 72) u90 90),Z290,Z290⟩,⟨(R Z1285 u90 90),Z5058,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2168,(R Z5791 u102 102),Z2168,Z2168⟩,⟨(R Z3014 u90 90),(R Z7123 u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4278 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1480,Z5203,Z1480,Z1480⟩,⟨(R u48 Z2361 48),Z6208,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3196,Z7259,Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4590 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1812,(R Z5313 u90 90),Z1812,Z1812⟩,⟨(R u113 Z2576 113),(R Z6612 u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3395,(R Z7573 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R Z7836 u108 108),(R u65 Z67 65)⟩,⟨Z1084,(R Z4810 u72 72),Z1084,Z1084⟩,⟨(R (R Z2081 u72 72) u112 112),(R Z5564 u90 90),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨Z2855,Z7012,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),(R Z4038 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1302,(R Z5079 u102 102),Z1302,Z1302⟩,⟨(R Z2214 u47 47),Z5823,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3062 127),(R Z7166 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4336 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1517,(R Z5223 u90 90),Z1517,Z1517⟩,⟨(R (R Z2400 u102 102) u112 112),Z6280,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3226,(R Z7283 u108 108),Z3226,Z3226⟩⟩,⟨⟨Z913,Z4644,Z913,Z913⟩,⟨(R u68 Z1854 68),(R Z5339 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2647,(R Z6685 u108 108),Z2647,Z2647⟩,⟨Z3489,(R Z7623 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3823,(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1129,(R Z4843 u72 72),Z1129,Z1129⟩,⟨Z2119,(R Z5622 u102 102),Z2119,Z2119⟩,⟨(R u49 Z2926 49),Z7038,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4168,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,Z5128,Z1375,Z1375⟩,⟨(R u48 Z2259 48),Z6052,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3096,Z7191,Z3096,Z3096⟩⟩,⟨⟨Z695,(R Z4400 u90 90),Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5255,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),Z6424,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),Z7370,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z964,Z4724,Z964,Z964⟩,⟨(R u34 Z1925 34),(R Z5387 u102 102),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2685,Z6908,Z2685,Z2685⟩,⟨Z3561,Z7674,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,Z7769,(R u1 Z12 1)⟩,⟨Z1005,(R (R Z4775 u72 72) u102 102),Z1005,Z1005⟩,⟨Z2015,Z5472,Z2015,Z2015⟩,⟨(R u113 Z2743 113),(R Z6941 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R u24 Z1198 24),(R Z4886 u72 72),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2146,Z5768,Z2146,Z2146⟩,⟨Z2981,Z7096,Z2981,Z2981⟩⟩,⟨⟨Z512,Z4236,Z512,Z512⟩,⟨(R u96 (R u76 Z1437 76) 96),Z5178,(R u96 (R u76 Z1437 76) 96),(R u96 (R u76 Z1437 76) 96)⟩,⟨Z2347,(R Z6152 u108 108),Z2347,Z2347⟩,⟨(R u63 Z3140 63),Z7234,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4488,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1765,Z5295,Z1765,Z1765⟩,⟨Z2541,Z6520,Z2541,Z2541⟩,⟨Z3321,Z7460,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3699,(R Z7809 u108 108),(R u65 Z34 65)⟩,⟨Z1057,(R Z4793 u72 72),Z1057,Z1057⟩,⟨(R u48 Z2041 48),(R Z5548 u90 90),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2806,(R Z6987 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4002 u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1290,Z5063,Z1290,Z1290⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5797 u102 102),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3018,Z7144,Z3018,Z3018⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4292,(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1490,(R Z5208 u90 90),Z1490,Z1490⟩,⟨Z2365,Z6221,Z2365,Z2365⟩,⟨(R Z3201 u54 54),Z7265,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4597 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,(R Z5318 u102 102),Z1817,Z1817⟩,⟨(R u49 Z2597 49),Z6632,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,Z7585,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R Z7845 u108 108),(R u1 Z102 1)⟩,⟨Z1093,(R (R (R Z4817 u72 72) u90 90) u102 102),Z1093,Z1093⟩,⟨Z2087,(R Z5575 u90 90),Z2087,Z2087⟩,⟨(R Z2880 u54 54),Z7018,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4046 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1306,Z5085,Z1306,Z1306⟩,⟨(R Z2237 u108 108),Z5842,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3073,Z7175,Z3073,Z3073⟩⟩,⟨⟨Z669,Z4350,Z669,Z669⟩,⟨(R u96 Z1528 96),(R Z5228 u90 90),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u48 Z2465 48),Z6308,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u63 Z3238 63),Z7289,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z922,Z4656,Z922,Z922⟩,⟨Z1873,Z5351,Z1873,Z1873⟩,⟨Z2665,Z6708,Z2665,Z2665⟩,⟨Z3498,Z7631,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3847,(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨Z1168,(R Z4860 u72 72),Z1168,Z1168⟩,⟨Z2128,Z5669,Z2128,Z2128⟩,⟨(R u49 Z2932 49),Z7044,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,Z4184,Z459,Z459⟩,⟨(R Z1390 u95 95),Z5154,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2301,Z6072,Z2301,Z2301⟩,⟨Z3106,Z7199,Z3106,Z3106⟩⟩,⟨⟨Z707,(R Z4414 u90 90),Z707,Z707⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z5274,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u113 Z2525 113),Z6440,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),Z7380,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z969,Z4732,Z969,Z969⟩,⟨(R u34 Z1935 34),Z5398,(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨Z2694,(R Z6912 u108 108),Z2694,Z2694⟩,⟨Z3575,Z7686,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z7778,(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R Z4779 u72 72),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2027,Z5502,Z2027,Z2027⟩,⟨(R u118 Z2783 118),Z6960,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z262,(R Z3938 u102 102),Z262,Z262⟩,⟨Z1236,(R Z4891 u72 72),Z1236,Z1236⟩,⟨(R u34 Z2150 34),Z5777,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2990,(R Z7102 u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4250,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1447,(R Z5194 u90 90),Z1447,Z1447⟩,⟨(R u48 Z2351 48),Z6169,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3154 127),Z7240,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4504,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1774,Z5300,Z1774,Z1774⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6576,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3326,Z7478,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3718,(R Z7823 u108 108),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1074,(R (R Z4799 u72 72) u90 90),Z1074,Z1074⟩,⟨(R u48 Z2047 48),(R (R Z5553 u90 90) u102 102),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u63 Z2826 63),Z7002,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4014 u72 72) u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1294,Z5070,Z1294,Z1294⟩,⟨(R Z2187 u98 98),(R Z5808 u102 102),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u63 Z3037 63),(R Z7153 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4308,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1497 u95 95),(R Z5213 u102 102),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2380,Z6244,Z2380,Z2380⟩,⟨(R u118 Z3212 118),Z7271,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z875,(R Z4616 u102 102),Z875,Z875⟩,⟨(R u34 Z1821 34),Z5324,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2622 113),Z6652,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3454,(R Z7600 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3765,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1110,(R (R Z4824 u72 72) u90 90),Z1110,Z1110⟩,⟨(R Z2105 u33 33),Z5588,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u118 Z2896 118),Z7023,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z406,Z4130,Z406,Z406⟩,⟨Z1341,(R Z5093 u102 102),Z1341,Z1341⟩,⟨(R u48 Z2243 48),Z5886,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3086,Z7180,Z3086,Z3086⟩⟩,⟨⟨Z684,Z4364,Z684,Z684⟩,⟨Z1535,(R Z5233 u90 90),Z1535,Z1535⟩,⟨(R u48 (R Z2476 u47 47) 48),(R Z6329 u108 108),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨(R u127 Z3248 127),Z7320,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z940,Z4676,Z940,Z940⟩,⟨(R Z1893 u33 33),(R Z5373 u102 102),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2670,Z6894,Z2670,Z2670⟩,⟨Z3517,(R Z7655 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3859,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4866 u72 72),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2134,(R Z5677 u102 102),Z2134,Z2134⟩,⟨(R u113 Z2947 113),(R Z7048 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z478,Z4194,Z478,Z478⟩,⟨Z1396,(R Z5158 u102 102),Z1396,Z1396⟩,⟨(R Z2319 u47 47),Z6092,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3115,Z7218,Z3115,Z3115⟩⟩,⟨⟨Z717,Z4432,Z717,Z717⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5278 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2529 113),Z6464,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7389 u108 108),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z974,(R Z4758 u72 72),Z974,Z974⟩,⟨Z1978,Z5405,Z1978,Z1978⟩,⟨Z2698,Z6917,Z2698,Z2698⟩,⟨Z3589,(R Z7707 u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R Z7788 u108 108),(R u65 Z25 65)⟩,⟨Z1025,(R Z4784 u72 72),Z1025,Z1025⟩,⟨(R u48 Z2032 48),(R Z5519 u90 90),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2794 118),Z6973,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨Z270,(R Z3984 u72 72),Z270,Z270⟩,⟨Z1261,(R Z4901 u72 72),Z1261,Z1261⟩,⟨(R u34 Z2154 34),Z5787,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3003,Z7111,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z550 79),(R Z4260 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,(R Z5199 u102 102),Z1470,Z1470⟩,⟨Z2355,Z6188,Z2355,Z2355⟩,⟨(R u127 Z3165 127),Z7244,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4565,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1789 u33 33),Z5306,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2569 113),Z6592,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3375,Z7569,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3733,Z7829,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u24 Z1078 24),(R (R Z4804 u72 72) u102 102),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2062,(R (R Z5558 u90 90) u102 102),Z2062,Z2062⟩,⟨(R u127 Z2841 127),Z7008,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4024 u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1298,(R Z5074 u90 90),Z1298,Z1298⟩,⟨Z2193,(R Z5815 u102 102),Z2193,Z2193⟩,⟨(R u127 Z3051 127),Z7159,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4318,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1506,Z5219,Z1506,Z1506⟩,⟨(R (R Z2395 u102 102) u112 112),Z6264,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u118 Z3220 118),Z7277,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z889,Z4628,Z889,Z889⟩,⟨(R u34 Z1830 34),(R (R Z5331 u90 90) u102 102),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2633 113),Z6672,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3464,Z7608,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u118 Z1120 118),(R Z4835 u72 72),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2112,Z5614,Z2112,Z2112⟩,⟨Z2912,(R Z7030 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z434 65),Z4144,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,(R Z5108 u90 90),Z1364,Z1364⟩,⟨Z2250,Z6032,Z2250,Z2250⟩,⟨Z3092,Z7184,Z3092,Z3092⟩⟩,⟨⟨Z691,(R Z4384 u90 90),Z691,Z691⟩,⟨(R u96 Z1542 96),Z5244,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2509 49),Z6348,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),Z7349,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z950,Z4700,Z950,Z950⟩,⟨(R Z1919 u102 102),Z5381,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2678,Z6901,Z2678,Z2678⟩,⟨Z3546,Z7669,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1183 24),(R (R Z4870 u72 72) u102 102),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u34 Z2138 34),(R Z5754 u102 102),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u113 Z2956 113),Z7064,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z484,Z4206,Z484,Z484⟩,⟨(R (R Z1415 u12 12) u32 32),(R Z5163 u102 102),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2329,Z6112,Z2329,Z2329⟩,⟨(R Z3121 u108 108),(R Z7222 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z721 u80 80),Z4458,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u34 Z1725 34),(R Z5283 u102 102),(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u113 Z2533 113),Z6480,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7396,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u24 Z981 24),(R Z4765 u72 72),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1989,Z5416,Z1989,Z1989⟩,⟨(R u49 Z2717 49),(R Z6927 u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3596,(R Z7718 u108 108),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29469 ok29469)
