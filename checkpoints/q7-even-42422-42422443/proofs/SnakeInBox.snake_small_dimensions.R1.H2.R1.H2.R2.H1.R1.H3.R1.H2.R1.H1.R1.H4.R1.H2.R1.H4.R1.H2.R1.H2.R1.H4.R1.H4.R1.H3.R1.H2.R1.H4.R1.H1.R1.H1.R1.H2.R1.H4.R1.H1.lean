import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s40165 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8255332411) (lf 909808495837659156) (lf 57349)) (node (lf 6107389979) (lf 3219847) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124557991190806554) (lf 100059182366760) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389369933) (lf 1099000915765919782) (lf 8389369933) (lf 8389369933))) (node (node (lf 79790579942186610048679940) (lf 1056881) (lf 7231970447087142141994) (lf 79790579942186610048679940)) (node (lf 1269903) (lf 918813493921382416) (lf 1269903) (lf 1269903)) (node (lf 13490495621) (lf 1116988373152940076) (lf 13490495621) (lf 13490495621)) (node (lf 16040927463) (lf 7231754255613330292744) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 3375401) (lf 7453367412465659838520) (lf 1171471)) (node (lf 128654538793098) (lf 837753097467297816) (lf 128654538793098) (lf 128654538793098)) (node (lf 8043708269824413548682) (lf 9150422829054728552500) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110016824881924623630434348) (lf 882780299661443080) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10537312403) (lf 3408207) (lf 134153572876356) (lf 10537312403)) (node (lf 16443154611) (lf 9298275989428408090648) (lf 16443154611) (lf 16443154611)) (node (lf 16443285653) (lf 8043708269816829296716) (lf 16443285653) (lf 16443285653)) (node (lf 13724936103172250566708) (lf 103363488743436) (lf 13724936103172250566708) (lf 13724936103172250566708)))) (node (node (node (lf 1204363) (lf 70926889558077) (lf 93469628776486) (lf 1204363)) (node (lf 33537319477269) (lf 900803493189935128) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860085) (lf 1135002771930857512) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827031) (lf 1004411580903374904) (lf 1827031) (lf 1827031))) (node (node (lf 900803497552822404) (lf 3318163) (lf 891806191956049962) (lf 900803497552822404)) (node (lf 10805780625) (lf 6715425569931664982032) (lf 10805780625) (lf 10805780625)) (node (lf 118211393151111) (lf 1080966172666970156) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642313) (lf 666607517547266056) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13892968591) (lf 3457327) (lf 1044936275599753272) (lf 13892968591)) (node (lf 11142328850567594852366) (lf 9297942723055982067736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12249124504285601153036) (lf 8855364995867386429492) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943823) (lf 945830695786921992) (lf 16040943823) (lf 16040943823))) (node (node (lf 5838675991) (lf 3473755) (lf 1044943972449714246) (lf 5838675991)) (node (lf 93696104730989123407855638) (lf 837755296490553372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419557713690646) (lf 9298276023513268551766) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 9298276040563618513076) (lf 108861046964236) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 1220741) (lf 1153060609606975708) (lf 103365233573926) (lf 1220741)) (node (lf 121506572230797) (lf 138546786959395) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685058205) (lf 981886979388424232) (lf 12685058205) (lf 12685058205)) (node (lf 876611) (lf 1004413780731969604) (lf 876611) (lf 876611))) (node (node (lf 13624270987) (lf 3440913) (lf 8560118010396182773810) (lf 13624270987)) (node (lf 56628540137479) (lf 8043744265628499492880) (lf 56628540137479) (lf 56628540137479)) (node (lf 57730333745161) (lf 1117005965339246636) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110461640) (lf 8560054936911655288840) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10805715081) (lf 3277113) (lf 8117477222917199183932) (lf 10805715081)) (node (lf 30240126951443) (lf 9150404799263056248856) (lf 30240126951443) (lf 30240126951443)) (node (lf 1504262753983447054) (lf 9150485880549023481910) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 17248952553) (lf 6567788564747913576460) (lf 17248952553) (lf 17248952553))) (node (node (lf 48929945346069) (lf 3342691) (lf 134155183489116) (lf 48929945346069)) (node (lf 1515577) (lf 7600869292068403839004) (lf 1515577) (lf 1515577)) (node (lf 5973286937) (lf 1004418174752014344) (lf 5973286937) (lf 5973286937)) (node (lf 16577781943) (lf 1098955282677858316) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208417415) (lf 2105591) (lf 1098969576328855590) (lf 11208417415)) (node (lf 8117414157133615890572) (lf 6641512492847125954576) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 581699) (lf 1080977167783411752) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1826904) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217805837) (lf 3391773) (lf 11946098738) (lf 42334217805837)) (node (lf 1333096278779019272) (lf 83565836828696) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 50032947060747) (lf 7527172397661583638574) (lf 50032947060747) (lf 50032947060747)) (node (lf 1126030764498567338) (lf 828737105475076104) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 14161207443) (lf 3293509) (lf 9003056046445689634876) (lf 14161207443)) (node (lf 64325255864371) (lf 8043699234030272217112) (lf 64325255864371) (lf 64325255864371)) (node (lf 14698602707) (lf 8855355999663247949896) (lf 14698602707) (lf 14698602707)) (node (lf 16577880275) (lf 7231925394598193938444) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094462613) (lf 3506545) (lf 101715094462613) (lf 101715094462613)) (node (lf 136901614297269) (lf 9150485866255372320796) (lf 136901614297269) (lf 136901614297269)) (node (lf 121510733439131) (lf 1004410478975811604) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955257345633878072) (lf 7231952420594004721684) (lf 113643749955257345633878072) (lf 113643749955257345633878072))))) (node (node (node (node (lf 548869) (lf 16980599019) (lf 9932996628) (lf 548869)) (node (lf 12550643867) (lf 3416479) (lf 12550643867) (lf 12550643867)) (node (lf 103916399583387) (lf 113254932512808) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853197) (lf 1004410480452206634) (lf 14832853197) (lf 14832853197))) (node (node (lf 79791760605869320014209030) (lf 17249018097) (lf 846770194340085802) (lf 79791760605869320014209030)) (node (lf 1826959) (lf 1080943082922639376) (lf 1826959) (lf 1826959)) (node (lf 47834058006599) (lf 918833285130780716) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 7748263089678137262088) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301739535) (lf 3195179) (lf 882806689282687032) (lf 5301739535)) (node (lf 59927477723179) (lf 963853888912719896) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679437) (lf 8043681235024925491252) (lf 1679437) (lf 1679437)) (node (lf 7584211051) (lf 9002893888271801679880) (lf 7584211051) (lf 7584211051))) (node (node (lf 99516071190661) (lf 3195219) (lf 1098986069003272260) (lf 99516071190661)) (node (lf 12416622741) (lf 837755296490520604) (lf 12416622741) (lf 12416622741)) (node (lf 134154513055892) (lf 9298122895628379537484) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980549875) (lf 8560136003903971360780) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1409359877) (lf 68726792364093) (lf 6789203551122010554406) (lf 1409359877)) (node (lf 51131384569877) (lf 85766403620892) (lf 51131384569877) (lf 51131384569877)) (node (lf 33538661785629) (lf 918833285130780712) (lf 33538661785629) (lf 33538661785629)) (node (lf 1585337443753328672) (lf 122607895248952) (lf 1585337443753328672) (lf 1585337443753328672))) (node (node (lf 1006739467) (lf 3211529) (lf 11409391658) (lf 1006739467)) (node (lf 352291) (lf 7600869285471334072336) (lf 352291) (lf 352291)) (node (lf 8486466154191170060422) (lf 963880277192015916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205487820872) (lf 6272640657369000624136) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 18143082815497) (lf 3195187) (lf 9003056044246666379320) (lf 18143082815497)) (node (lf 16040452267) (lf 7527082313574408159256) (lf 16040452267) (lf 16040452267)) (node (lf 120960038027460) (lf 8855401024664405458996) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040714415) (lf 1098953083654438920) (lf 16040714415) (lf 16040714415))) (node (node (lf 10268893331) (lf 3375457) (lf 134153975529546) (lf 10268893331)) (node (lf 135802102669491) (lf 963856087935975452) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553951430) (lf 122609640030271) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986896983) (lf 9395961868) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 1543577607) (lf 1139548161054572732) (lf 9002857875967457067046) (lf 1543577607)) (node (lf 121506840682645) (lf 1135006070465789987) (lf 121506840682645) (lf 121506840682645)) (node (lf 1135011022429913244) (lf 918844280247222312) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1925349) (lf 1004423676336767044) (lf 1925349) (lf 1925349))) (node (node (lf 7453250302387237781643) (lf 3522835) (lf 103366038880306) (lf 7453250302387237781643)) (node (lf 100617059360903) (lf 6420169582758764707864) (lf 100617059360903) (lf 100617059360903)) (node (lf 110514274869385) (lf 1117012562409111596) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 6936777487219280986120) (lf 1925227) (lf 1925227))) (node (node (lf 1812111379) (lf 3440955) (lf 12617351228) (lf 1812111379)) (node (lf 102816619602099) (lf 8855274908481676066840) (lf 102816619602099) (lf 102816619602099)) (node (lf 999912930287337614) (lf 9150666024534118629430) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 91268860657676) (lf 7852679251) (lf 7852679251))) (node (node (lf 48930482233365) (lf 3342697) (lf 1098999263142838360) (lf 48930482233365)) (node (lf 31339772715033) (lf 9150395794262824747036) (lf 31339772715033) (lf 31339772715033)) (node (lf 1794139) (lf 1004393985764278284) (lf 1794139) (lf 1794139)) (node (lf 66528440393833) (lf 6567806583544469602324) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1122313) (lf 2056431) (lf 6936777505910978658346) (lf 1122313)) (node (lf 516129) (lf 7895891089861657165840) (lf 516129) (lf 516129)) (node (lf 1630403) (lf 1117010363385823272) (lf 1630403) (lf 1630403)) (node (lf 1908965) (lf 1826924) (lf 1908965) (lf 1908965))) (node (node (lf 86321394720907) (lf 3522845) (lf 134152364916786) (lf 86321394720907)) (node (lf 1400875) (lf 837753097467265048) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 9150503890549486485550) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792478797) (lf 7453331357280361742344) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1220629) (lf 3260743) (lf 891820484265033796) (lf 1220629)) (node (lf 33538930286613) (lf 7896134288639582126104) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569875) (lf 9150512912042392404040) (lf 14698569875) (lf 14698569875)) (node (lf 16309182643) (lf 801717706734059532) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094446217) (lf 3228021) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 8043699236229295472668) (lf 12416622745) (lf 12416622745)) (node (lf 138003407790235) (lf 1099000914557960212) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905641238713) (lf 103364025614356) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 548875) (lf 16846315707) (lf 1044916484390453268) (lf 548875)) (node (lf 12550627467) (lf 3383707) (lf 12550627467) (lf 12550627467)) (node (lf 846779546229620890) (lf 136347495268392) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 121510733389981) (lf 1004410480989077554) (lf 121510733389981) (lf 121510733389981))) (node (node (lf 110511187370119) (lf 3187075) (lf 9002857878166480322602) (lf 110511187370119)) (node (lf 2214830097) (lf 819734300642869264) (lf 2214830097) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 1080962874132037676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 630578721870413832) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956875) (lf 3375405) (lf 909828287046959160) (lf 9731956875)) (node (lf 1351139265865949226) (lf 6641611576436974796824) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 59929625469003) (lf 7600977391653600460852) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449960495) (lf 111059801817096) (lf 7449960495) (lf 7449960495))) (node (node (lf 10537312389) (lf 3359063) (lf 9003056050843736145988) (lf 10537312389)) (node (lf 134702859460757) (lf 963856087935942684) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106587207) (lf 9150666036628746534988) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028021) (lf 7453367388276404027404) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 4630683653) (lf 114852675792889672121417788) (lf 801732000385220646) (lf 4630683653)) (node (lf 85837127663781805736280084) (lf 4496654376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11658900734477227950108) (lf 1116991671687872552) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 876645) (lf 1004413780195098684) (lf 876645) (lf 876645))) (node (node (lf 5033287691) (lf 3326217) (lf 1098971775352111146) (lf 5033287691)) (node (lf 1867956) (lf 9150395787665754980368) (lf 1867956) (lf 1867956)) (node (lf 57729259987013) (lf 1135017065582231596) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404873) (lf 6789167505832317108232) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1224996691971784716) (lf 3326259) (lf 107764756545596) (lf 1224996691971784716)) (node (lf 131403384971407) (lf 9150395792063801491480) (lf 131403384971407) (lf 131403384971407)) (node (lf 990904631520952460) (lf 9150566944242804670516) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 70926084186217) (lf 1098953083654602760) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12282159251) (lf 3490145) (lf 1098989367538319434) (lf 12282159251)) (node (lf 135801968418983) (lf 1134992876326191132) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 1004393985495842824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113038991888536552793096246) (lf 134149814779916) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 4764852231) (lf 1056879) (lf 8117450189224807006246) (lf 4764852231)) (node (lf 121506572181645) (lf 1135017065582231587) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548473) (lf 1080973869248479272) (lf 1548473) (lf 1548473)) (node (lf 1990887) (lf 1004418178912763974) (lf 1990887) (lf 1990887))) (node (node (lf 42332338626571) (lf 3293461) (lf 846774593728774194) (lf 42332338626571)) (node (lf 126456052433063) (lf 7379400274593406222360) (lf 126456052433063) (lf 126456052433063)) (node (lf 110514207752328) (lf 1135043453861691436) (lf 110514207752328) (lf 110514207752328)) (node (lf 7449960491) (lf 801715507710803976) (lf 7449960491) (lf 7449960491))) (node (node (lf 5570256915) (lf 3178813) (lf 990895278289256508) (lf 5570256915)) (node (lf 102816619585683) (lf 7600959361861928157208) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728595) (lf 8043681238323460374586) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 6789167508031340363788) (lf 8255332435) (lf 8255332435))) (node (node (lf 48932092846089) (lf 3342701) (lf 9003056064037875679324) (lf 48932092846089)) (node (lf 66524279119913) (lf 9150404801462079504412) (lf 66524279119913) (lf 66524279119913)) (node (lf 67626206978123) (lf 882782497342480396) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528306077753) (lf 93468420816916) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13745036271621) (lf 1958111) (lf 801734199408476202) (lf 13745036271621)) (node (lf 516119) (lf 6641530507245635469328) (lf 516119) (lf 516119)) (node (lf 11953940561512800755778) (lf 1135026961187029032) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892455) (lf 122610311200856) (lf 1892455) (lf 1892455))) (node (node (lf 112710479126669) (lf 3473695) (lf 990889781804892210) (lf 112710479126669)) (node (lf 90068884478223274941366282) (lf 963853888912687128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509478091) (lf 7527091336166825705524) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129722662957) (lf 8117414143935113560072) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10182728842672787832836) (lf 3457353) (lf 8560199085085080240196) (lf 10182728842672787832836)) (node (lf 11363716799950966136882) (lf 8043744270026546003992) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16443482323) (lf 9150548940839411433544) (lf 16443482323) (lf 16443482323)) (node (lf 68727597867109) (lf 101164465455116) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 828750302635278484) (lf 3252619) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1116994424628740248) (lf 8043744272225569259548) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 9224371956933029609626) (lf 1004406082137194534) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315284664) (lf 107762072190996) (lf 1153058410315284664) (lf 1153058410315284664))))) (node (node (node (node (lf 1204357) (lf 9298289549712696230074) (lf 1044916484659019796) (lf 1204357)) (node (lf 1286173) (lf 3539327) (lf 1286173) (lf 1286173)) (node (lf 1126002723126591642) (lf 837765192095219752) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980353181) (lf 122607492595762) (lf 16980353181) (lf 16980353181))) (node (node (lf 110511187435657) (lf 3252619) (lf 882798991359115306) (lf 110511187435657)) (node (lf 270353) (lf 1080943082922672144) (lf 270353) (lf 270353)) (node (lf 113812943986823) (lf 918834384642424876) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500754985) (lf 6789068426640514777096) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11745222795) (lf 3522861) (lf 127555697705016) (lf 11745222795)) (node (lf 1433647) (lf 7527055291976643887128) (lf 1433647) (lf 1433647)) (node (lf 51132458639373) (lf 9150503893848021368884) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194347) (lf 120955406614536) (lf 16175194347) (lf 16175194347))) (node (node (lf 1237015) (lf 3277145) (lf 13288439878) (lf 1237015)) (node (lf 31339772796967) (lf 1134992876326158364) (lf 31339772796967) (lf 31339772796967)) (node (lf 47834326425623) (lf 9298276019115222040654) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549861) (lf 8117450174931155845132) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221568645) (lf 141304224719069) (lf 8560118003799113007142) (lf 13221568645)) (node (lf 86322065875085) (lf 98959536521251) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091067) (lf 1080963973643681832) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 103361341284412) (lf 942183) (lf 942183))) (node (node (lf 10403029131) (lf 3293453) (lf 1098971775352274986) (lf 10403029131)) (node (lf 1368103) (lf 8855337954478412857360) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 1080976068271767596) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899593) (lf 7453250292487068925960) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9731956873) (lf 3473719) (lf 9002893916859104002108) (lf 9731956873)) (node (lf 1974417) (lf 7527091320773662916632) (lf 1974417) (lf 1974417)) (node (lf 43435743043599) (lf 9298276004821570879540) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200723052) (lf 7231790286609372577804) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 14429905047) (lf 3195235) (lf 884824) (lf 14429905047)) (node (lf 1107986675685277862) (lf 6715425576528734748700) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 66526426882121) (lf 1004406080123928584) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130743) (lf 1098955282677694476) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11208302727) (lf 974959) (lf 11140956198) (lf 11208302727)) (node (lf 8117288054694580748428) (lf 1135019264605519907) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1515681) (lf 981896874993221672) (lf 1515681) (lf 1515681)) (node (lf 7315726437) (lf 14966931530) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957921293) (lf 3473689) (lf 882803390747803698) (lf 24740957921293)) (node (lf 31338833174537) (lf 8043483061248158040088) (lf 31338833174537) (lf 31338833174537)) (node (lf 127556839309448) (lf 9150395804158429397038) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040943787) (lf 101164197019656) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403094675) (lf 3178821) (lf 8560280145480326545468) (lf 10403094675)) (node (lf 1089973376486105234) (lf 9150485864056349065240) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 63228026183699) (lf 9150666026733141884986) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577896691) (lf 8560054939110678544396) (lf 16577896691) (lf 16577896691))) (node (node (lf 84628054252196339615170568) (lf 3408241) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94300641405253634983526424) (lf 7527172387765978988572) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12765696388745191374874) (lf 1099000914021089292) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 113643749955258445950943288) (lf 97866467393556) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 22541666230281) (lf 8658067569) (lf 828755795830571050) (lf 22541666230281)) (node (lf 1319063) (lf 79167790317584) (lf 1319063) (lf 1319063)) (node (lf 11953940561512599404548) (lf 810743593928343596) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274535) (lf 6124949611188743929864) (lf 7047274535) (lf 7047274535))) (node (node (lf 918813498284261508) (lf 3211559) (lf 846777890921480248) (lf 918813498284261508)) (node (lf 129205167055019) (lf 1134990677302902808) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206375243915) (lf 9297978767246163886132) (lf 129206375243915) (lf 129206375243915)) (node (lf 68726792233005) (lf 7305793433487435923464) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10182836931263069331460) (lf 3293515) (lf 13154058308) (lf 10182836931263069331460)) (node (lf 12685058227) (lf 9150566928849641881624) (lf 12685058227) (lf 12685058227)) (node (lf 16443400341) (lf 9298140907827865796680) (lf 16443400341) (lf 16443400341)) (node (lf 112434676557187077582389300) (lf 828739304498331660) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (node (lf 94902964506261946789871642) (lf 9150666010240467468316) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8389369947) (lf 14966636582) (lf 8389369947) (lf 8389369947)) (node (lf 2056315) (lf 882786898073387028) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 90117) (lf 8255135803) (lf 9932832788) (lf 90117)) (node (lf 85232590957988797898440714) (lf 3309947) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103916399648939) (lf 102258474057768) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241755165) (lf 828755794152849450) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760533807327459983364) (lf 17249050873) (lf 7305757423382114566186) (lf 79791760533807327459983364)) (node (lf 1826971) (lf 927820693310341136) (lf 1826971) (lf 1826971)) (node (lf 13758931077) (lf 819754091852234796) (lf 13758931077) (lf 13758931077)) (node (lf 16577798375) (lf 7305541231908302716936) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140973579) (lf 3424553) (lf 107764488110136) (lf 1140973579)) (node (lf 128655344099466) (lf 900803493190008856) (lf 128655344099466) (lf 128655344099466)) (node (lf 8634004080183119200394) (lf 9297996781644673400884) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824868412175078228012) (lf 8117450172732132589576) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12147925139) (lf 3457359) (lf 945863681135755332) (lf 12147925139)) (node (lf 134702322573461) (lf 85764860084252) (lf 134702322573461) (lf 134702322573461)) (node (lf 134155184259268) (lf 8043744298613848326220) (lf 134155184259268) (lf 134155184259268)) (node (lf 139104933028083) (lf 7748479264659274694668) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 873778601320824964) (lf 68727329366109) (lf 765703202024013862) (lf 873778601320824964)) (node (lf 51129505521685) (lf 1116999920173121560) (lf 51129505521685) (lf 51129505521685)) (node (lf 33539064438813) (lf 819754091852234792) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827023) (lf 1004413779926663224) (lf 1827023) (lf 1827023))) (node (node (lf 900803498022609030) (lf 3326211) (lf 111062083518506) (lf 900803498022609030)) (node (lf 1319065) (lf 6862999522521609830416) (lf 1319065) (lf 1319065)) (node (lf 8486466157489772093634) (lf 1116994970222805036) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642281) (lf 8117233999950018412552) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600842263877932630150) (lf 3506479) (lf 101162318233656) (lf 7600842263877932630150)) (node (lf 11142328850567594819598) (lf 6715425574329711493144) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12249124504285601103884) (lf 9150512901047276126260) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040943791) (lf 9002956938666584981512) (lf 16040943791) (lf 16040943791))) (node (node (lf 3691175955) (lf 3490139) (lf 1098987168515063878) (lf 3691175955)) (node (lf 93696104730989123407757334) (lf 900805692213264412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 9298276037806919712880) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 8560181039900245147660) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1613957) (lf 1153060609606975676) (lf 846767995316830246) (lf 1613957)) (node (lf 121508719730843) (lf 138546787147820) (lf 121508719730843) (lf 121508719730843)) (node (lf 16980091061) (lf 1080966172666970152) (lf 16980091061) (lf 16980091061)) (node (lf 942115) (lf 14966882372) (lf 942115) (lf 942115))) (node (node (lf 11476885643) (lf 3457297) (lf 828760195219259442) (lf 11476885643)) (node (lf 88858040197222780681601030) (lf 9150548910053085855760) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12101532535098123534344) (lf 1080981565829988396) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1117020816129425608) (lf 765686710691774472) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 720655664502898824) (lf 3326265) (lf 12617187388) (lf 720655664502898824)) (node (lf 63225878437907) (lf 9297978751853001097240) (lf 63225878437907) (lf 63225878437907)) (node (lf 131405532717255) (lf 9298059833138968330294) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541480) (lf 6789149493632830849036) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 31337759301641) (lf 3178857) (lf 15570141288) (lf 31337759301641)) (node (lf 31339772813353) (lf 7896017197248293535772) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120901657) (lf 122604674023432) (lf 8120901657) (lf 8120901657)) (node (lf 16577650871) (lf 6567788569145960087572) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13355901063) (lf 2105583) (lf 1044926380263669798) (lf 13355901063)) (node (lf 270363) (lf 6715299469142098378768) (lf 270363) (lf 270363)) (node (lf 614467) (lf 1117005965339246632) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 14967079004) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000833945388945089052676) (lf 3440925) (lf 120958225186866) (lf 81000833945388945089052676)) (node (lf 1333122668064743462) (lf 783709901133512728) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 58829040082955) (lf 8855337970971087274030) (lf 58829040082955) (lf 58829040082955)) (node (lf 68727060930667) (lf 9002839845076273135624) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12013756563) (lf 3342661) (lf 1098981670956924988) (lf 12013756563)) (node (lf 33538661834773) (lf 8855355973274968883224) (lf 33538661834773) (lf 33538661834773)) (node (lf 16309215443) (lf 9150503904843137646664) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 97865930522636) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462601) (lf 3539313) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639129) (lf 9298059818845317169180) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139083) (lf 1004411578487455764) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554793) (lf 101165002326036) (lf 136905775554793) (lf 136905775554793))))) (node (node (node (node (lf 155655) (lf 16980599003) (lf 134150351650836) (lf 155655)) (node (lf 14698127515) (lf 3506557) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393259) (lf 117653515894824) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353243) (lf 1099000916034355242) (lf 16980353243) (lf 16980353243))) (node (node (lf 79791760605869320014209028) (lf 2105593) (lf 8117414162626811232298) (lf 79791760605869320014209028)) (node (lf 999887088542466190) (lf 1116971880478474256) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 47834057990151) (lf 927840484519739436) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911015) (lf 630578720528236552) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301723147) (lf 3244331) (lf 108863999754296) (lf 5301723147)) (node (lf 59926403964941) (lf 1080947480969183256) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132458688581) (lf 8855337974269622157364) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211047) (lf 108860778528776) (lf 7584211047) (lf 7584211047))) (node (node (lf 10268876933) (lf 3277139) (lf 8560280149878373056580) (lf 10268876933)) (node (lf 16443187381) (lf 900805692213231644) (lf 16443187381) (lf 16443187381)) (node (lf 1098999269451923604) (lf 8855419052257054507084) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 139104664576181) (lf 846753703007846412) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630585349) (lf 114852675792889672658419804) (lf 6936777503711955402790) (lf 4630585349)) (node (lf 51131384569869) (lf 918820090991108124) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810925) (lf 927840484519739432) (lf 68723570810925) (lf 68723570810925)) (node (lf 193522637176864) (lf 122607895412792) (lf 193522637176864) (lf 193522637176864))) (node (node (lf 2885787659) (lf 3227913) (lf 134151828045866) (lf 2885787659)) (node (lf 417827) (lf 7896017190651223769104) (lf 417827) (lf 417827)) (node (lf 8486466157489704943750) (lf 981894675969933356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807456308923179341512744) (lf 7231871349203642138632) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10035172900632860393480) (lf 3227955) (lf 1098979471933669432) (lf 10035172900632860393480)) (node (lf 11745419407) (lf 7600869289869380583448) (lf 11745419407) (lf 11745419407)) (node (lf 990904631520952460) (lf 9150548929844295155764) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8855513644349823500462) (lf 990866692060708872) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268893319) (lf 3408225) (lf 111057922883658) (lf 10268893319)) (node (lf 101717107859607) (lf 981870486713892892) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 14965997631) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986896951) (lf 120955675049996) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 2617319431) (lf 1153060609204125884) (lf 7453367402570055188518) (lf 2617319431)) (node (lf 103914654638221) (lf 1135006070465912884) (lf 103914654638221) (lf 103914654638221)) (node (lf 516155) (lf 927851479636181032) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 1099000917779185732) (lf 1990885) (lf 1990885))) (node (node (lf 1155085) (lf 3178773) (lf 846774592386596914) (lf 1155085)) (node (lf 127005875364007) (lf 6641530511643681980440) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 1135026961187029036) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 97865662087176) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422724115) (lf 3473723) (lf 134153036005436) (lf 3422724115)) (node (lf 100617462112403) (lf 9150422813661565763608) (lf 100617462112403) (lf 100617462112403)) (node (lf 1071978770998050958) (lf 9298276005921082507318) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 747674509863337996) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759285257) (lf 3178861) (lf 127550597431384) (lf 31337759285257)) (node (lf 66524279136297) (lf 9297969746852769595420) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398278219) (lf 1004400582834143244) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440295513) (lf 6789167512429386874900) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 13745036271623) (lf 2056415) (lf 7231925411090868355114) (lf 13745036271623)) (node (lf 221207) (lf 9150269686876188377104) (lf 221207) (lf 221207)) (node (lf 1663171) (lf 1135024762163740712) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 16376389748) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787531) (lf 3359007) (lf 945853785531105330) (lf 112709673787531)) (node (lf 32438747504683) (lf 900803493189976088) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233316286277107722) (lf 9150512897748741242926) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68726792478765) (lf 103363220307976) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 15944596496403) (lf 3293511) (lf 891820485607211076) (lf 15944596496403)) (node (lf 64325524332597) (lf 8855364980474223640600) (lf 64325524332597) (lf 64325524332597)) (node (lf 16309182611) (lf 9298086864632337252424) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 6936804511016068513804) (lf 2007157) (lf 2007157))) (node (node (lf 101715631349897) (lf 3277173) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622837) (lf 8855355975473992138780) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675210) (lf 1004396186532397094) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185273) (lf 846758099712180244) (lf 141303956185273) (lf 141303956185273))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16846250203) (lf 81371108933652) (lf 77978150488493595035746308)) (node (lf 14698111115) (lf 3408255) (lf 14698111115) (lf 14698111115)) (node (lf 1126003273486450858) (lf 138546786959400) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103053766813) (lf 1004411580500721714) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 84122371432581) (lf 3195139) (lf 7305793452179133595690) (lf 84122371432581)) (node (lf 270365) (lf 837748699420786704) (lf 270365) (lf 270365)) (node (lf 98531217821732469624815622) (lf 1116991671687872556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 9002641686692668473352) (lf 1908841) (lf 1908841))) (node (node (lf 9731956871) (lf 3391789) (lf 115461069619256) (lf 9731956871)) (node (lf 1351139264859291660) (lf 6715398552731947221016) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 51132458688525) (lf 7896125296833490157620) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449927727) (lf 909801898767892488) (lf 7449927727) (lf 7449927727))) (node (node (lf 12147990677) (lf 3408215) (lf 1098986069003436100) (lf 12147990677)) (node (lf 16443154581) (lf 981870486713860124) (lf 16443154581) (lf 16443154581)) (node (lf 65426915254343) (lf 9298276018015710412876) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712114405) (lf 107761535320076) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 9463472261) (lf 114852675792886373586534460) (lf 6936804525309719674918) (lf 9463472261)) (node (lf 85837127663781805736280076) (lf 136347495235619) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 95509714816837451367415836) (lf 1135006070465789992) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 942181) (lf 12616982588) (lf 942181) (lf 942181))) (node (node (lf 2885902347) (lf 3178765) (lf 990885383758381098) (lf 2885902347)) (node (lf 1867908) (lf 9297969740255699828752) (lf 1867908) (lf 1867908)) (node (lf 40136939708425) (lf 927853678659469356) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 6936741458422261956616) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1224996691971784712) (lf 3375413) (lf 882808886963765308) (lf 1224996691971784712)) (node (lf 1071952929991475342) (lf 9297969744653746339864) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 120960037978252) (lf 9298140896832749518900) (lf 120960037978252) (lf 120960037978252)) (node (lf 13577380161132323242088) (lf 6124985642184786214924) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14429642899) (lf 3514795) (lf 127557442535506) (lf 14429642899)) (node (lf 135801968418967) (lf 6641611578635998052380) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401673) (lf 1004400582565707784) (lf 5973401673) (lf 5973401673)) (node (lf 16712130803) (lf 990868890010189836) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4765048839) (lf 1056831) (lf 8560172046994641551398) (lf 4765048839)) (node (lf 121508719730837) (lf 1135017065582231619) (lf 121508719730837) (lf 121508719730837)) (node (lf 12685090977) (lf 1117002666804314152) (lf 12685090977) (lf 12685090977)) (node (lf 1990891) (lf 122608834773062) (lf 1990891) (lf 1990891))) (node (node (lf 42333143932939) (lf 3326229) (lf 7453367409167124955186) (lf 42333143932939)) (node (lf 126455515504774) (lf 7526974227183351070744) (lf 126455515504774) (lf 126455515504774)) (node (lf 1044945627757707400) (lf 7379508373079091216430) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8255266891) (lf 9002812823478508863496) (lf 8255266891) (lf 8255266891))) (node (node (lf 5570453523) (lf 3326269) (lf 1044938474623008828) (lf 5570453523)) (node (lf 837769598330101906) (lf 7896107267041817853976) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 63228026216531) (lf 8855337977568157040698) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332403) (lf 7231889365801174908940) (lf 8255332403) (lf 8255332403))) (node (node (lf 84626873552489231146975240) (lf 3211631) (lf 1099005860212736104) (lf 84626873552489231146975240)) (node (lf 66524279119897) (lf 7379535384781250838556) (lf 66524279119897) (lf 66524279119897)) (node (lf 67626206978075) (lf 1004410478438940684) (lf 67626206978075) (lf 67626206978075)) (node (lf 66528305946681) (lf 765693306419363860) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 22541129293829) (lf 1153058960071049438) (lf 6936804527508742930474) (lf 22541129293829)) (node (lf 516111) (lf 7379400270195359711248) (lf 516111) (lf 516111)) (node (lf 11953832472922519257092) (lf 1117024657037197352) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449944167) (lf 134155384815704) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093893) (lf 3490079) (lf 1044932977333436466) (lf 112710479093893)) (node (lf 90068884532266470469812234) (lf 981868287690604568) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 113813212455051) (lf 7896026217641687826484) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930637) (lf 8560136001704948105224) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10182836931263069331474) (lf 3162443) (lf 909834884116725828) (lf 10182836931263069331474)) (node (lf 12416622771) (lf 8855401009271242670104) (lf 12416622771) (lf 12416622771)) (node (lf 14832787605) (lf 9298122893429356281928) (lf 14832787605) (lf 14832787605)) (node (lf 68727597867061) (lf 828739303156154380) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 828746454143238280) (lf 3277175) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1531963) (lf 9150548916650155622428) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 1004410480183771174) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531563521933496) (lf 882786896731209748) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1597573) (lf 2072701) (lf 9003056024455457079316) (lf 1597573)) (node (lf 15944730714125) (lf 810727101253836816) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 900815587817930792) (lf 1548349) (lf 1548349)) (node (lf 139103053652125) (lf 1099000916571226162) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 684626317392527492) (lf 3260675) (lf 8560172049193664806954) (lf 684626317392527492)) (node (lf 10805813401) (lf 1116971880478507024) (lf 10805813401) (lf 10805813401)) (node (lf 127008023060679) (lf 1080963973643681836) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 6936642379230459625480) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13892706443) (lf 3359023) (lf 12348915768) (lf 13892706443)) (node (lf 61026049777679) (lf 7895990173451506008088) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 9298077846437966217268) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194343) (lf 127552476479496) (lf 16175194343) (lf 16175194343))) (node (node (lf 1677910035) (lf 3359067) (lf 134153707094086) (lf 1677910035)) (node (lf 65424633258007) (lf 783712100156801052) (lf 65424633258007) (lf 65424633258007)) (node (lf 12618104419557713788998) (lf 8855419057754612645974) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 139104664461493) (lf 8560172032700990390284) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 10000375941) (lf 141304224719037) (lf 828753598149492774) (lf 10000375941)) (node (lf 103914386186389) (lf 98960543219756) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399665309) (lf 1116992771199516712) (lf 103916399665309) (lf 103916399665309)) (node (lf 843843) (lf 122608163848252) (lf 843843) (lf 843843))) (node (node (lf 11476770955) (lf 3326221) (lf 6936804531906789441586) (lf 11476770955)) (node (lf 30239724216359) (lf 9150485859658302554128) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745221) (lf 1117004865827602476) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803273) (lf 93467615510536) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 88520417976457) (lf 3506487) (lf 108864268189756) (lf 88520417976457)) (node (lf 16107552912) (lf 7600878297068635340824) (lf 16107552912) (lf 16107552912)) (node (lf 1504262753983479878) (lf 9150422830154240180278) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 1657395039200723048) (lf 81373255860236) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7896026202252887867526) (lf 3228003) (lf 16375513176) (lf 7896026202252887867526)) (node (lf 1107986675685277846) (lf 6862999529118679597084) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 48934106505241) (lf 1004410478170505224) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577880279) (lf 990868891083964428) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13355786375) (lf 909375) (lf 134151559610406) (lf 13355786375)) (node (lf 8117414157133615939732) (lf 5756068777307456864272) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 2105529) (lf 1080976068271767592) (lf 2105529) (lf 2105529)) (node (lf 7852597349) (lf 122609103208522) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143965709) (lf 3490073) (lf 108863597101106) (lf 42333143965709)) (node (lf 57728185999399) (lf 8855139800492854706200) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 9297969756748374245422) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 828737104132898824) (lf 16846250187) (lf 16846250187))) (node (node (lf 12013707411) (lf 3195205) (lf 990895279363031100) (lf 12013707411)) (node (lf 1089973376620322962) (lf 9298059816646293913624) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12470404365078690807826) (lf 9298276008120105762874) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846332147) (lf 9002776796880513089548) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054252200188107210760) (lf 3441009) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11511308765289616048152) (lf 7896107269240841109532) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12765696388745191309338) (lf 1004393986301149204) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 113643749955258445950812216) (lf 801722103438393364) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 40133852274697) (lf 1056893) (lf 8560118005998136262698) (lf 40133852274697)) (node (lf 1319055) (lf 810727101253877776) (lf 1319055) (lf 1319055)) (node (lf 13758963909) (lf 900815587817930796) (lf 13758963909) (lf 13758963909)) (node (lf 7449927751) (lf 6272523563778688778248) (lf 7449927751) (lf 7449927751))) (node (node (lf 918820095555379338) (lf 3260711) (lf 8560136028093227171896) (lf 918820095555379338)) (node (lf 129204361715851) (lf 783709901133545496) (lf 129204361715851) (lf 129204361715851)) (node (lf 129207314800843) (lf 7527109350565335220276) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630630988) (lf 7453367386077380771848) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 99516071190675) (lf 3342667) (lf 120959433146436) (lf 99516071190675)) (node (lf 103915996995733) (lf 9298140881439586730008) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443482309) (lf 9150666034429723279432) (lf 16443482309) (lf 16443482309)) (node (lf 13724936103172250681396) (lf 9002839847275296391180) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 3959660571) (lf 3506553) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665770) (lf 9298275991627431346204) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869853) (lf 1004418176765280294) (lf 6241869853) (lf 6241869853)) (node (lf 8389615707) (lf 111060607123476) (lf 8389615707) (lf 8389615707)))))) (node (node (node (node (node (lf 155653) (lf 114248065300118170422165562) (lf 120956211920916) (lf 155653)) (node (lf 10537361555) (lf 3375485) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648923) (lf 109955994976296) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369885) (lf 1004403883382341674) (lf 8389369885) (lf 8389369885))) (node (node (lf 79791760605864921497911300) (lf 17249050865) (lf 103365502009386) (lf 79791760605864921497911300)) (node (lf 1237135) (lf 963849490866176016) (lf 1237135) (lf 1237135)) (node (lf 8412634141899923931268) (lf 837768490630152236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 7453115184498247565320) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140973575) (lf 3522857) (lf 882806687940509752) (lf 1140973575)) (node (lf 1053944579064422538) (lf 918817891967926296) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8634058123378647646346) (lf 7527172400960118521908) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110016824881924623227781164) (lf 8560172030501967134728) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 99516339658901) (lf 3490127) (lf 1044942872669519940) (lf 99516339658901)) (node (lf 12685090997) (lf 783712100156768284) (lf 12685090997) (lf 12685090997)) (node (lf 120960373522580) (lf 8855401037858544992332) (lf 120960373522580) (lf 120960373522580)) (node (lf 16712114419) (lf 846753701665669132) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 1089541) (lf 68727329366077) (lf 8560054953404329705510) (lf 1089541)) (node (lf 33537050976269) (lf 85764591607836) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860077) (lf 837768490630152232) (lf 68723570860077) (lf 68723570860077)) (node (lf 193522637176920) (lf 14966784056) (lf 193522637176920) (lf 193522637176920))) (node (node (lf 900803498022609028) (lf 3350935) (lf 11409227818) (lf 900803498022609028)) (node (lf 1319057) (lf 7379508356586416799760) (lf 1319057) (lf 1319057)) (node (lf 7896134315035445444742) (lf 918844280247222316) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129453998121) (lf 8559955857719852957704) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1187857) (lf 3522863) (lf 990893080339775544) (lf 1187857)) (node (lf 11745452199) (lf 6862999526919656341528) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 9298086853637220974644) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 1044909887320686600) (lf 16040911055) (lf 16040911055))) (node (node (lf 3691175943) (lf 3539291) (lf 127556905664586) (lf 3691175943)) (node (lf 101717107957927) (lf 918820090991181852) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 122604673818632) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 111060070252556) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1105927) (lf 9445872513900345000124) (lf 8560136018197622521894) (lf 1105927)) (node (lf 88521223348365) (lf 918833285130903604) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980091037) (lf 1116994970222805032) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 1004418178778546244) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624369291) (lf 3490065) (lf 7231970451485188653106) (lf 13624369291)) (node (lf 88859811084653856798556166) (lf 702645107438092312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532535098123517960) (lf 1117010363385823276) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1117024664621465800) (lf 9002776794681489833992) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1204243) (lf 3359035) (lf 120958896275516) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 7527109335172172431384) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 113813078204559) (lf 9150503894947532996662) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 6936723446222775697420) (lf 1990771) (lf 1990771))) (node (node (lf 48932092846103) (lf 3211625) (lf 134155988795496) (lf 48932092846103)) (node (lf 31339772813337) (lf 8043591149838238384156) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426767385) (lf 1004423672310235144) (lf 66526426767385) (lf 66526426767385)) (node (lf 9150697582724241866934) (lf 7231871355800711905300) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 13356032135) (lf 2105567) (lf 1098969576329019430) (lf 13356032135)) (node (lf 270359) (lf 7379382255796850196496) (lf 270359) (lf 270359)) (node (lf 680003) (lf 1135020364117164072) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 15571083368) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017446539126980612) (lf 3473693) (lf 127555295051826) (lf 81000834017446539126980612)) (node (lf 10920940896786378440712) (lf 810731499300388888) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 58829979639883) (lf 9150485876150976970798) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722712141) (lf 7231970428395444469768) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14161240211) (lf 3162439) (lf 7453376426261984362564) (lf 14161240211)) (node (lf 64325524299827) (lf 9150503878454858579992) (lf 64325524299827) (lf 64325524299827)) (node (lf 14430134419) (lf 9298077857433082495048) (lf 14430134419) (lf 14430134419)) (node (lf 16846315731) (lf 801717705391882252) (lf 16846315731) (lf 16846315731))) (node (node (lf 88520954912905) (lf 3424627) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622839) (lf 7600977378459460927516) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 14966489108) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456441) (lf 8560117993903508357140) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 286727) (lf 16980598971) (lf 8560235087493820203028) (lf 286727)) (node (lf 12550627475) (lf 3539325) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 119852807585832) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 1004403883919212594) (lf 14832853149) (lf 14832853149))) (node (node (lf 84122371432583) (lf 2105585) (lf 8560136020396645777450) (lf 84122371432583)) (node (lf 1318945) (lf 1134986279256391696) (lf 1318945) (lf 1318945)) (node (lf 56630687883271) (lf 963869282075574316) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781959) (lf 8117197971152999383048) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301723143) (lf 3309867) (lf 111063023042616) (lf 5301723143)) (node (lf 59927477723149) (lf 1116976278525018136) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928551710789) (lf 9150485879449511854132) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211023) (lf 891787498916200456) (lf 7584211023) (lf 7584211023))) (node (node (lf 12147957909) (lf 3293523) (lf 990899677409542212) (lf 12147957909)) (node (lf 12685058197) (lf 918820090991149084) (lf 12685058197) (lf 12685058197)) (node (lf 134155184144532) (lf 9150566957436944203852) (lf 134155184144532) (lf 134155184144532)) (node (lf 139104933028069) (lf 9002857861673805905932) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 1409392645) (lf 114852675792889672658419772) (lf 97867675353126) (lf 1409392645)) (node (lf 85835946946058649289785356) (lf 918820090991370268) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570810909) (lf 963869282075574312) (lf 68723570810909) (lf 68723570810909)) (node (lf 193522637144096) (lf 1099000916973879352) (lf 193522637144096) (lf 193522637144096))) (node (node (lf 5033271307) (lf 3260681) (lf 1044928579018358826) (lf 5033271307)) (node (lf 15369412741) (lf 8043591143241168617488) (lf 15369412741) (lf 15369412741)) (node (lf 1646665) (lf 1080973869248479276) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 747672310840082440) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10035172900632860393480) (lf 3277107) (lf 7305793462074738245692) (lf 10035172900632860393480)) (node (lf 16040452263) (lf 7896017195049270280216) (lf 16040452263) (lf 16040452263)) (node (lf 112713499443340) (lf 9298122882434240004148) (lf 112713499443340) (lf 112713499443340)) (node (lf 1974385) (lf 9003001974662858768392) (lf 1974385) (lf 1974385))) (node (node (lf 12282175639) (lf 3440993) (lf 1098989367538155594) (lf 12282175639)) (node (lf 135802102669479) (lf 1080949679992438812) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 1004379691844468744) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986798647) (lf 127552744914956) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4764803079) (lf 1056891) (lf 107763280150566) (lf 4764803079)) (node (lf 121506840682637) (lf 1080973869248479267) (lf 121506840682637) (lf 121506840682637)) (node (lf 516151) (lf 963880277192015912) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 1004413780866187334) (lf 1876163) (lf 1876163))) (node (node (lf 15944059559947) (lf 3195157) (lf 8117414167024857743410) (lf 15944059559947)) (node (lf 127005338427527) (lf 6715317487938654404632) (lf 127005338427527) (lf 127005338427527)) (node (lf 128106595131529) (lf 1117024657037197356) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742795) (lf 7748434226463977652232) (lf 7315742795) (lf 7315742795))) (node (node (lf 5570207763) (lf 3506491) (lf 945859281747066940) (lf 5570207763)) (node (lf 133602945179827) (lf 9297996766251510611992) (lf 133602945179827) (lf 133602945179827)) (node (lf 1071978770998018190) (lf 7527172404258653405242) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896979) (lf 8560036924712169029644) (lf 7986896979) (lf 7986896979))) (node (node (lf 48929945329673) (lf 3244397) (lf 1099005860212703320) (lf 48929945329673)) (node (lf 66524279136281) (lf 7379517370382741323804) (lf 66524279136281) (lf 66524279136281)) (node (lf 67626206978131) (lf 1004403881369075724) (lf 67626206978131) (lf 67626206978131)) (node (lf 66528440295481) (lf 7231889370199221420052) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 22541129293831) (lf 2023663) (lf 97867943788586) (lf 22541129293831)) (node (lf 221199) (lf 702640709391581200) (lf 221199) (lf 221199)) (node (lf 1728707) (lf 1080983764853276712) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 122609640079442) (lf 2007269) (lf 2007269))) (node (node (lf 112710479093899) (lf 3408159) (lf 1044932977064869938) (lf 112710479093899)) (node (lf 58827831877675) (lf 918817891967893528) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 9150666020136072118318) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 59930564993069) (lf 7748479262460251439112) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 15944596496389) (lf 3342663) (lf 111063828348996) (lf 15944596496389)) (node (lf 64325255864341) (lf 9150512885654113337368) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929206034056095482002) (lf 8043744296414825070664) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867123) (lf 7231952416195958210572) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6789122479188201341064) (lf 3309941) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136901614280857) (lf 9150503880653881835548) (lf 136901614280857) (lf 136901614280857)) (node (lf 8191345281055680184474) (lf 1004400584578973734) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410315284712) (lf 846758101054357524) (lf 1153058410315284712) (lf 1153058410315284712))))) (node (node (node (node (lf 1106053) (lf 16846250171) (lf 8560280123490093989908) (lf 1106053)) (node (lf 14698373275) (lf 3441023) (lf 14698373275) (lf 14698373275)) (node (lf 1126003273486450842) (lf 810743593928343592) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16980353229) (lf 14966734898) (lf 16980353229) (lf 16980353229))) (node (node (lf 110510650499205) (lf 3219847) (lf 7453367404769078444074) (lf 110510650499205)) (node (lf 2214797329) (lf 900799095143497744) (lf 2214797329) (lf 2214797329)) (node (lf 118211393167559) (lf 1135006070465789996) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642343) (lf 6272559592575707807752) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11745239183) (lf 3457325) (lf 12348751928) (lf 11745239183)) (node (lf 11068532865973856059404) (lf 6862972505321892069400) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551710733) (lf 8043699249423435006004) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449731119) (lf 9002920909869565952008) (lf 7449731119) (lf 7449731119))) (node (node (lf 12147925125) (lf 3424599) (lf 13288276038) (lf 12147925125)) (node (lf 9002857885867424759956) (lf 1080949679992406044) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 9150548944137946316878) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641205941) (lf 7748515293456293724172) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 10000343173) (lf 139105067245789) (lf 101166210285606) (lf 10000343173)) (node (lf 85837127663780156267462668) (lf 138546786926627) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685107381) (lf 900819985864507432) (lf 12685107381) (lf 12685107381)) (node (lf 827459) (lf 1004418178241675324) (lf 827459) (lf 827459))) (node (node (lf 5033517067) (lf 3195149) (lf 1044928579286925354) (lf 5033517067)) (node (lf 15302295684) (lf 7379517363785671557136) (lf 15302295684) (lf 15302295684)) (node (lf 57730333745223) (lf 963882476215304236) (lf 57730333745223) (lf 57730333745223)) (node (lf 136905372803301) (lf 7231889363602151653384) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1224996691971768328) (lf 3359031) (lf 8560172059089269456956) (lf 1224996691971768328)) (node (lf 1433745) (lf 6863008534118911098904) (lf 1433745) (lf 1433745)) (node (lf 1695823) (lf 9150666023434607001652) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 6567707499954620760076) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12282159239) (lf 3539297) (lf 14764703832) (lf 12282159239)) (node (lf 135801968320663) (lf 7527055294175667142684) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901719) (lf 1004403881100640264) (lf 8120901719) (lf 8120901719)) (node (lf 16712130791) (lf 1044912086343942156) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 9597689991) (lf 1007735) (lf 882796793678037030) (lf 9597689991)) (node (lf 121508719730829) (lf 927853678659469347) (lf 121508719730829) (lf 121508719730829)) (node (lf 1548449) (lf 1135017065582231592) (lf 1548449) (lf 1548449)) (node (lf 1089999768121016514) (lf 1004423676470984774) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 15944059559941) (lf 3375385) (lf 107764085456946) (lf 15944059559941)) (node (lf 126456052375686) (lf 7600761203478323494936) (lf 126456052375686) (lf 126456052375686)) (node (lf 1044945627757707400) (lf 7527082325669036064814) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7181262891) (lf 6936804508817045258248) (lf 7181262891) (lf 7181262891))) (node (node (lf 82814444134824463330082835) (lf 3350935) (lf 103361341489212) (lf 82814444134824463330082835)) (node (lf 1089973376620331187) (lf 8043681219631762702360) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 50033618214931) (lf 9298059835337991585850) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 93467883945996) (lf 7718199347) (lf 7718199347))) (node (node (lf 84628054144109948558278664) (lf 3285391) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 66524279021593) (lf 7527109337371195686940) (lf 66524279021593) (lf 66524279021593)) (node (lf 67626072694859) (lf 1004411577950584844) (lf 67626072694859) (lf 67626072694859)) (node (lf 66527500640313) (lf 7231925398996240449556) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 40133315338245) (lf 2105473) (lf 7231952432688632627242) (lf 40133315338245)) (node (lf 10551816850932691550222) (lf 7526974222785304559632) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 97926681079912863791333380) (lf 1135039055815114792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 134155384815724) (lf 7986815079) (lf 7986815079))) (node (node (lf 702640716170477700) (lf 3522847) (lf 7231970454783723536440) (lf 702640716170477700)) (node (lf 90068884532267569981440010) (lf 1080947480969150488) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314784459) (lf 8855256909476329340980) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930605) (lf 846751503984590856) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182836929063844724740) (lf 3244363) (lf 9002920942854914785348) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 9150548914451132366872) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443400389) (lf 8855419050058031251528) (lf 16443400389) (lf 16443400389)) (node (lf 66528306044981) (lf 8117396131735627300876) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 828750302635278472) (lf 3375481) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33539064487979) (lf 9150566931048665137180) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 1004411579695415334) (lf 1810525) (lf 1810525)) (node (lf 1153058410315186360) (lf 8117450179329202356244) (lf 1153058410315186360) (lf 1153058410315186360))))) (node (node (node (node (lf 1138823) (lf 68727732084845) (lf 6789167522324991524902) (lf 1138823)) (node (lf 33537051025429) (lf 810727102260609040) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504365) (lf 1080959575597105192) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135028616763637916) (lf 1004406083345154104) (lf 1135028616763637916) (lf 1135028616763637916))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 882798992701292586) (lf 7379382255801213173892)) (node (lf 10805813393) (lf 1134986279256424464) (lf 10805813393) (lf 10805813393)) (node (lf 118210990497927) (lf 1116992771199516716) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129454227497) (lf 7231790284410349322248) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11745222791) (lf 3408175) (lf 134152767569976) (lf 11745222791)) (node (lf 11142112669538808283150) (lf 8855220865286147522584) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59929625468941) (lf 7896134304032744914996) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194319) (lf 9127690248) (lf 16175194319) (lf 16175194319))) (node (node (lf 1677910023) (lf 3391835) (lf 1044943972181147718) (lf 1677910023)) (node (lf 93694038668630720082395158) (lf 810733698323677212) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12617969311018801217558) (lf 9150566962934502342742) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16980549813) (lf 882782500026875916) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1155205) (lf 141304224522429) (lf 7231970444888118886438) (lf 1155205)) (node (lf 121506572230805) (lf 131948911886371) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100906021045) (lf 1135007169977434152) (lf 139100906021045) (lf 139100906021045)) (node (lf 843811) (lf 1099000917242314812) (lf 843811) (lf 843811))) (node (node (lf 13624254603) (lf 3375377) (lf 7231952437086679138354) (lf 13624254603)) (node (lf 30239321546759) (lf 9298059812248247402512) (lf 30239321546759) (lf 30239321546759)) (node (lf 48933166948361) (lf 1135019264605519916) (lf 48933166948361) (lf 48933166948361)) (node (lf 9150666052579048063176) (lf 765686709349597192) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9731940489) (lf 3522871) (lf 8560181066288524214332) (lf 9731940489)) (node (lf 1466419) (lf 7896026202248525037592) (lf 1466419) (lf 1466419)) (node (lf 1504245711217672206) (lf 7527172402059630149686) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 1657395039200706664) (lf 666609716570521612) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1253401) (lf 3260771) (lf 127558113624156) (lf 1253401)) (node (lf 1107986675685179542) (lf 7379508363183486566428) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 66526426882073) (lf 1004411577682149384) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577880247) (lf 1044912086612508684) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208351879) (lf 14093889000144529899582) (lf 1044926379995103270) (lf 11208351879)) (node (lf 8117414157133615939724) (lf 684626310882066448) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 140750106329248) (lf 1117004865827602472) (lf 140750106329248) (lf 140750106329248)) (node (lf 7047258181) (lf 1099000918181838922) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217707533) (lf 3326235) (lf 111062620389426) (lf 42334217707533)) (node (lf 57727112241161) (lf 9150287705672744402968) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081294923) (lf 9150404811357684154414) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250155) (lf 8117396129536604045320) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161191059) (lf 3227973) (lf 9003002003250161090620) (lf 14161191059)) (node (lf 1482805) (lf 7600977376260437671960) (lf 1482805) (lf 1482805)) (node (lf 12470512451469747699730) (lf 7600977402648716738632) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662547) (lf 6789203536828359393292) (lf 16443662547) (lf 16443662547))) (node (node (lf 84628054252200188107194376) (lf 3457393) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639157) (lf 8043681221830785957916) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439179) (lf 1004400583371014164) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643491687329514818043960) (lf 8560090972305744085012) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 40134926016521) (lf 8658034801) (lf 828755797172748330) (lf 40134926016521)) (node (lf 1826977) (lf 837748699420753936) (lf 1826977) (lf 1826977)) (node (lf 125907840344261) (lf 918829986595848236) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 6789032397843495747592) (lf 7449927719) (lf 7449927719))) (node (node (lf 918820095354028164) (lf 3309863) (lf 846777892263657528) (lf 918820095354028164)) (node (lf 102266259726474) (lf 810731499300421656) (lf 102266259726474) (lf 102266259726474)) (node (lf 120410416439435) (lf 8043618184630142189620) (lf 120410416439435) (lf 120410416439435)) (node (lf 110016824881924623630630956) (lf 107761266884616) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10268876947) (lf 3391821) (lf 127556503011396) (lf 10268876947)) (node (lf 134702859460787) (lf 9150666008041444212760) (lf 134702859460787) (lf 134702859460787)) (node (lf 14832672917) (lf 9298239987019668127816) (lf 14832672917) (lf 14832672917)) (node (lf 13724918087124272316468) (lf 7231970430594467725324) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 6107144219) (lf 3539321) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 95660598984744) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605901) (lf 122606687289382) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389615675) (lf 8117477200926966628372) (lf 8389615675) (lf 8389615675)))))) (node (node (node (node (node (lf 286725) (lf 16980599027) (lf 127553281785876) (lf 286725)) (node (lf 10537361547) (lf 3391869) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393267) (lf 112155286667304) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718491165) (lf 1004406082405629994) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 79791760605869319544422404) (lf 2105597) (lf 7748479281151949111338) (lf 79791760605869319544422404)) (node (lf 1826967) (lf 981863889644093456) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 900818886352863276) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 76974940848136) (lf 15638257831) (lf 15638257831))) (node (node (lf 3154255887) (lf 3162411) (lf 8560172056890246201400) (lf 3154255887)) (node (lf 33538124898317) (lf 927825091356885016) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634058124478159274122) (lf 7896107282434980642868) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 882780301003620360) (lf 1957999) (lf 1957999))) (node (node (lf 10537345173) (lf 3162451) (lf 107759388000324) (lf 10537345173)) (node (lf 103916265447573) (lf 810733698323644444) (lf 103916265447573) (lf 103916265447573)) (node (lf 134155184259220) (lf 9150548943038434689100) (lf 134155184259220) (lf 134155184259220)) (node (lf 136905641320629) (lf 8117414146134136815628) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 872488965) (lf 68727329235005) (lf 765703203366191142) (lf 872488965)) (node (lf 51129237020685) (lf 85764860043292) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860061) (lf 900818886352863272) (lf 68723570860061) (lf 68723570860061)) (node (lf 193520221224992) (lf 1004418177973239864) (lf 193520221224992) (lf 193520221224992))) (node (node (lf 1138699) (lf 3178761) (lf 127554758180906) (lf 1138699)) (node (lf 319523) (lf 7527082309176361648144) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 927851479636181036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 666607518889443336) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9346855575561) (lf 3162419) (lf 1044936275868319800) (lf 9346855575561)) (node (lf 11745452175) (lf 7379508360984463310872) (lf 11745452175) (lf 11745452175)) (node (lf 121509793849485) (lf 8043744285419708792884) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 74774039166984) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838921751) (lf 3318163) (lf 13556875338) (lf 5838921751)) (node (lf 101717107957911) (lf 927827290380140572) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 122607895044152) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 909804096448970764) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1006706695) (lf 1153060609606779068) (lf 846767996659007526) (lf 1006706695)) (node (lf 103914654638229) (lf 1116999922052169780) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100905971869) (lf 1135009369000722472) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892581) (lf 122608700555332) (lf 1892581) (lf 1892581))) (node (node (lf 13624500363) (lf 3522833) (lf 7305757427780161077298) (lf 13624500363)) (node (lf 88859811120682653817520134) (lf 702645107706527768) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147973) (lf 1080983764853276716) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621449416) (lf 6789203534629336137736) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1543675923) (lf 3391803) (lf 127555966140476) (lf 1543675923)) (node (lf 92487031319405306755432466) (lf 7896044216647034552344) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071978770998051014) (lf 9150548930943806783542) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255348851) (lf 7231871351402665394188) (lf 8255348851) (lf 8255348851))) (node (node (lf 18143619751945) (lf 3309929) (lf 16375513196) (lf 18143619751945)) (node (lf 66524279136309) (lf 8855247889082935050268) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900403601495359512) (lf 1099000913752653832) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2039929) (lf 747678907909849108) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7305658333200028598407) (lf 2056439) (lf 6789203553321033809962) (lf 7305658333200028598407)) (node (lf 270351) (lf 7526956208386795044880) (lf 270351) (lf 270351)) (node (lf 1614019) (lf 1080981565829988392) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 884799) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017453136196747268) (lf 3490077) (lf 11946262578) (lf 81000834017453136196747268)) (node (lf 1333122668064743432) (lf 819738698689347608) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 50033081278475) (lf 9298059828740921819182) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129722712109) (lf 7305757404690416893960) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 14161436819) (lf 3211591) (lf 108864805060676) (lf 14161436819)) (node (lf 64324987412501) (lf 9298077831044803428376) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309248211) (lf 8855365006862502707272) (lf 16309248211) (lf 16309248211)) (node (lf 16846315699) (lf 8560090967907697573900) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715631349909) (lf 3178869) (lf 101715631349909) (lf 101715631349909)) (node (lf 136901614297241) (lf 7896125283639350624284) (lf 136901614297241) (lf 136901614297241)) (node (lf 120410684874907) (lf 122605479329812) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283625) (lf 828743702544842772) (lf 141303956283625) (lf 141303956283625))))) (node (node (node (node (lf 155659) (lf 16846315739) (lf 990873288056700948) (lf 155659)) (node (lf 14698111123) (lf 3359103) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109995) (lf 131948911886376) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766861) (lf 1004406082942500914) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 110510650499207) (lf 3162371) (lf 846770195682263082) (lf 110510650499207)) (node (lf 2214830105) (lf 810727101253910544) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768226848834) (lf 981883680853491756) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781927) (lf 8559919828922833928200) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301985295) (lf 3326251) (lf 909828285704781880) (lf 5301985295)) (node (lf 1351112876580225036) (lf 1134990677302935576) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 42336231399437) (lf 9298059832039456702516) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210991) (lf 891787500258377736) (lf 7584210991) (lf 7584210991))) (node (node (lf 99516339626117) (lf 3342675) (lf 1044942872938086468) (lf 99516339626117)) (node (lf 16443220149) (lf 927827290380107804) (lf 16443220149) (lf 16443220149)) (node (lf 1761367) (lf 9298140910026889052236) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 7305793435686459179020) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 4630618117) (lf 114852675792889672658288700) (lf 801731999043043366) (lf 4630618117)) (node (lf 85837127537679366701088780) (lf 2953117731) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570745373) (lf 1080962874132037672) (lf 68723570745373) (lf 68723570745373)) (node (lf 843877) (lf 1004410481660166204) (lf 843877) (lf 843877))) (node (node (lf 2885804043) (lf 3293449) (lf 93465736839210) (lf 2885804043)) (node (lf 1474692) (lf 8855247882485865283600) (lf 1474692) (lf 1474692)) (node (lf 48933166964805) (lf 1117002666804314156) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803303) (lf 747672312182259720) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1224988445433233416) (lf 3309875) (lf 7453367414664683094076) (lf 1224988445433233416)) (node (lf 96218744414351) (lf 8855247886883911794712) (lf 96218744414351) (lf 96218744414351)) (node (lf 120960038027404) (lf 8855419039062914973748) (lf 120960038027404) (lf 120960038027404)) (node (lf 62129856946281) (lf 1044909887589253128) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429659287) (lf 3473761) (lf 9003056054142271029322) (lf 14429659287)) (node (lf 100617327796375) (lf 1116978477548273692) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553853078) (lf 1004384089891045384) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986667575) (lf 9396125708) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2617368583) (lf 1056887) (lf 882796792335859750) (lf 2617368583)) (node (lf 103914386137229) (lf 1080973869248479299) (lf 103914386137229) (lf 103914386137229)) (node (lf 516143) (lf 981894675969933352) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 14966898758) (lf 1925351) (lf 1925351))) (node (node (lf 24740152582155) (lf 3277077) (lf 8560136024794692288562) (lf 24740152582155)) (node (lf 100067236438150) (lf 6862891440528599253016) (lf 100067236438150) (lf 100067236438150)) (node (lf 127556839325892) (lf 1135039055815114796) (lf 127556839325892) (lf 127556839325892)) (node (lf 7315742763) (lf 801715506368626696) (lf 7315742763) (lf 7315742763))) (node (node (lf 5570224147) (lf 3522875) (lf 8560235109484052758588) (lf 5570224147)) (node (lf 102816485367955) (lf 7527172385566955733016) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092016033906830) (lf 7600959380553625829434) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896947) (lf 747674511205515276) (lf 7986896947) (lf 7986896947))) (node (node (lf 48932092846101) (lf 3260781) (lf 134148204101720) (lf 48932092846101)) (node (lf 31339638497305) (lf 7527091322972686172188) (lf 31339638497305) (lf 31339638497305)) (node (lf 51133398278171) (lf 1004406080392364044) (lf 51133398278171) (lf 51133398278171)) (node (lf 66528306077785) (lf 7453250299084138692628) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 40133852209159) (lf 2023647) (lf 8560090984400371990570) (lf 40133852209159)) (node (lf 188431) (lf 702640709660016656) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 1117012562409111592) (lf 1613893) (lf 1613893)) (node (lf 1876165) (lf 1099000918718709842) (lf 1876165) (lf 1876165))) (node (node (lf 86321394720901) (lf 3440927) (lf 97863783350322) (lf 86321394720901)) (node (lf 90068884532267570048622626) (lf 927825091356852248) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 120410416455883) (lf 9298276001523035996206) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930661) (lf 846751502642413576) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 29139004497941) (lf 3424585) (lf 909834882774548548) (lf 29139004497941)) (node (lf 64325524299797) (lf 9298086838244058185752) (lf 64325524299797) (lf 64325524299797)) (node (lf 14832787653) (lf 8855401035659521736776) (lf 14832787653) (lf 14832787653)) (node (lf 66528306159669) (lf 7453313345080875483148) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 720660063086346376) (lf 3342709) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711622809) (lf 9298077833243826683932) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 1004403883113906214) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812360888) (lf 7453367392674450538516) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 1138821) (lf 16846119099) (lf 990873289130475540) (lf 1138821)) (node (lf 8043618171440365453450) (lf 3506559) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126003273486385306) (lf 819750793317302312) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14832738461) (lf 1004418177570586674) (lf 14832738461) (lf 14832738461))) (node (node (lf 110511187370117) (lf 3227907) (lf 107763548586026) (lf 110511187370117)) (node (lf 270361) (lf 963849490866208784) (lf 270361) (lf 270361)) (node (lf 127007486189767) (lf 900819985864507436) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243881) (lf 6567707497755597504520) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13892722831) (lf 3506477) (lf 120958627840056) (lf 13892722831)) (node (lf 1351139265865949196) (lf 7379481339386699038744) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 59929625468997) (lf 8855355988668131672116) (lf 59929625468997) (lf 59929625468997)) (node (lf 110620845065368920025317422) (lf 9127526408) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6641530511650192507012) (lf 3490135) (lf 127556637229126) (lf 6641530511650192507012)) (node (lf 1499191) (lf 1116978477548240924) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 9150666037728258162766) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114357) (lf 882782498684698636) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1122437) (lf 139105067245757) (lf 828753596807315494) (lf 1122437)) (node (lf 85837127663781805736230924) (lf 138546787147816) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107357) (lf 981884780365135912) (lf 12685107357) (lf 12685107357)) (node (lf 876647) (lf 122608163684412) (lf 876647) (lf 876647))) (node (node (lf 9597722763) (lf 3244301) (lf 9003056036550084984874) (lf 9597722763)) (node (lf 15302295684) (lf 7527172381168909221904) (lf 15302295684) (lf 15302295684)) (node (lf 48933166964745) (lf 981896874993221676) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789388489) (lf 7305676339897124077576) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9731956877) (lf 3424567) (lf 882808888305942588) (lf 9731956877)) (node (lf 1974447) (lf 7379517368183718068248) (lf 1974447) (lf 1974447)) (node (lf 61028197556295) (lf 9298239976024551850036) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657386792662171752) (lf 6789068428839538032652) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14429642887) (lf 3162467) (lf 15570108504) (lf 14429642887)) (node (lf 828762948696850582) (lf 9150368772665060474908) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 5973401625) (lf 846751500964691976) (lf 5973401625) (lf 5973401625)) (node (lf 16712130775) (lf 76973062422540) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 10134560903) (lf 1007727) (lf 11140792358) (lf 10134560903)) (node (lf 6936696433977169445004) (lf 1117004865827602467) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 2105533) (lf 963882476215304232) (lf 2105533) (lf 2105533)) (node (lf 1876069) (lf 1099000917913403462) (lf 1876069) (lf 1876069))) (node (node (lf 42332338626565) (lf 3424537) (lf 882803389405626418) (lf 42332338626565)) (node (lf 1035927981531652230) (lf 7895909108658213191704) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127556839325832) (lf 7896017207143898185774) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943819) (lf 7231952413996934955016) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 3547567) (lf 1098981670956761148) (lf 10134659219)) (node (lf 1089971177462849682) (lf 8855337958876459368472) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 63227757748243) (lf 9150548933142830039098) (lf 63227757748243) (lf 63227757748243)) (node (lf 111830139851395719213236274) (lf 765688908372852748) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 84628054252200188107210772) (lf 3375473) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11511308765289750364200) (lf 9150422815860589019164) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12765561280206010400794) (lf 14966423564) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 113643749955258445950943320) (lf 7453286327881157722132) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 22541666164741) (lf 8658067577) (lf 101166478721066) (lf 22541666164741)) (node (lf 1319067) (lf 9150287701274697891856) (lf 1319067) (lf 1319067)) (node (lf 11953940559313576148996) (lf 1135043453861691432) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274567) (lf 5460866824533992112136) (lf 7047274567) (lf 7047274567))) (node (node (lf 7526974222789667537028) (lf 3162407) (lf 103366441533496) (lf 7526974222789667537028)) (node (lf 102816082649227) (lf 1116976278524985368) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410282221707) (lf 9150404814656219037748) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129722466349) (lf 9002857859474782650376) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10182836931262867980292) (lf 3260747) (lf 115461874925636) (lf 10182836931262867980292)) (node (lf 134702591025331) (lf 9298122867041077215256) (lf 134702591025331) (lf 134702591025331)) (node (lf 14161584277) (lf 9150566955237920948296) (lf 14161584277) (lf 14161584277)) (node (lf 13724936103172250681444) (lf 8560117989505461846028) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 828750302635262088) (lf 3424633) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 67624059232307) (lf 9298140883638609985564) (lf 67624059232307) (lf 67624059232307)) (node (lf 6241869901) (lf 1004413778718703654) (lf 6241869901) (lf 6241869901)) (node (lf 1153058410180968632) (lf 8560172037099036901396) (lf 1153058410180968632) (lf 1153058410180968632))))) (node (node (node (node (lf 1204359) (lf 70926889558125) (lf 6936741474914936373286) (lf 1204359)) (node (lf 18143888187405) (lf 107212584615960) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504349) (lf 1116988373152940072) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827035) (lf 1004410481391730744) (lf 1827035) (lf 1827035))) (node (node (lf 900799099506311300) (lf 3293443) (lf 8560181056392919564330) (lf 900799099506311300)) (node (lf 1319069) (lf 6641611572038928285712) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 900822184887795756) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738601) (lf 81372987424776) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13892706439) (lf 3440943) (lf 945857084065988664) (lf 13892706439)) (node (lf 11142328850567594852390) (lf 9150368770466037219352) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12249052438445024641036) (lf 8043708256622689763380) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194287) (lf 134149546344456) (lf 16175194287) (lf 16175194287))) (node (node (lf 3691192343) (lf 3440987) (lf 108858899628102) (lf 3691192343)) (node (lf 93696104730989123407855654) (lf 819740897712635932) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419557713788950) (lf 9150666042126304673878) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16443547829) (lf 9002893890470824935436) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13221601413) (lf 139104664395965) (lf 7305757421183091310630) (lf 13221601413)) (node (lf 103914386186381) (lf 131948912074796) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021021) (lf 900822184887795752) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 1004411581708681284) (lf 942187) (lf 942187))) (node (node (lf 11476787339) (lf 3408145) (lf 8117396152626348228658) (lf 11476787339)) (node (lf 56628540153895) (lf 9150503874056812068880) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729259970569) (lf 1080977167783411756) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621465828) (lf 8117333079141820743688) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10805715085) (lf 3178809) (lf 111063291478076) (lf 10805715085)) (node (lf 32439284441139) (lf 8855256894083166552088) (lf 32439284441139) (lf 32439284441139)) (node (lf 1504262753983479822) (lf 8855337975369133785142) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16175194345) (lf 8559955859918876213260) (lf 16175194345) (lf 16175194345))) (node (node (lf 13745439023113) (lf 3309923) (lf 14764834908) (lf 13745439023113)) (node (lf 1107986125593821334) (lf 7527082315773431414812) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901705) (lf 14966390792) (lf 8120901705) (lf 8120901705)) (node (lf 16577781975) (lf 9003056020057410568204) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13355835527) (lf 2105595) (lf 91266713583654) (lf 13355835527)) (node (lf 8117414155484147122316) (lf 684626311150501904) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 1135019264605519912) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 14966997074) (lf 7852630117) (lf 7852630117))) (node (node (lf 42333143932933) (lf 3375389) (lf 115460666966066) (lf 42333143932933)) (node (lf 57728185999369) (lf 9297861658262689251352) (lf 57728185999369) (lf 57728185999369)) (node (lf 58829979623499) (lf 9150422825756193669166) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772246187) (lf 8560117987306438590472) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013723795) (lf 3260741) (lf 1044938474891575356) (lf 12013723795)) (node (lf 31339638579221) (lf 7896125281440327368728) (lf 31339638579221) (lf 31339638579221)) (node (lf 12470512453668770955282) (lf 7896125307828606435400) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443662515) (lf 6936777489418304241676) (lf 16443662515) (lf 16443662515))) (node (node (lf 84122774184073) (lf 3482023) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 8855337961075482624028) (lf 101717107974297) (lf 101717107974297)) (node (lf 138003542139091) (lf 1004406080929234964) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445145505848) (lf 6936804515414115024916) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 40134926082057) (lf 1056889) (lf 9002839863767970807850) (lf 40134926082057)) (node (lf 1269911) (lf 900799095143464976) (lf 1269911) (lf 1269911)) (node (lf 15369576645) (lf 1080959575597105196) (lf 15369576645) (lf 15369576645)) (node (lf 6912794663) (lf 6936606350433440595976) (lf 6912794663) (lf 6912794663))) (node (node (lf 918820095555379332) (lf 3326247) (lf 9002857885863061717048) (lf 918820095555379332)) (node (lf 128655344124075) (lf 819738698689380376) (lf 128655344124075) (lf 128655344124075)) (node (lf 8634058124478226456770) (lf 8855274923874838855732) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 110016382146554406048989228) (lf 7748515291257270468616) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339626131) (lf 3359055) (lf 13154222148) (lf 99516339626131)) (node (lf 12148170901) (lf 9298239960631389061144) (lf 12148170901) (lf 12148170901)) (node (lf 16443482261) (lf 9298276015816687157320) (lf 16443482261) (lf 16443482261)) (node (lf 13724936101522781798452) (lf 7305757406889440149516) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3959644179) (lf 3187075) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124558541550600218) (lf 98959536521256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 1004423674323501094) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255332443) (lf 8560199058696801173524) (lf 8255332443) (lf 8255332443)))))))
set_option maxRecDepth 524288 in
private def p40165 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f943f58872a56307340ba52af816a0bc2956c74b02961dfc03a8346924f27fc49352ab87124aa602082b4a54f045c0a141f783ee45fc33191c683ef197c330918083e707cc13c81f6a54b059c2b643a1889a0e82951c8a912b54a860158474a53f0aa4155906ca53b0cb4169529ba2f2146c7d45299817a140294bc20b040e140294ac62123de008c102828aa527284448d52918c5608bc947c9ab251b2824470528b85464a260d781f491ef170c47b52698f4e49a2943c8810e1a150439d9285a3f225fa403c809100e195207fc6d70e5503ee07d801701fd49ee05e85029f4b3e948bf927b22d93e967d2850f0a1a3eba7d2d1a70a363e92788cf1d0a1a3c42941c6650f1e1afa940c26d026149fe4058613108d49f60fe85daa4f714542868f92a4f31c3c39d52778e1e0aec191454b8c4604842a55275817a1412939c80f0ace17ba938d27122fe14647d752718a2e14747c9526f9f5646fc28d917a936326cc4d8526d8cd249ae01e82b2a4d3113415d870f064609bc1d15267835a0a8c1f181f4a4cb200c10083fca4c72054930c71910e5497e30f881710e54976020858ca4b71acc3f652598f1e2112130c76902ce0d5a12fc25f04ee0982924c64524921c0a92bc367029605da92ac67f00a6124a454ca011151494e366910ea457049419d47f79ee648ac83c47f38fee21843f9525180820aba927c99114222352926c96512b111c622f8470a4971914924c9cb13fe26da923c6cd0dfd4916019813d01f1490e22f8478a4831b3c18586fea47f06f40ba523d853607c291dc0f50472091414552398e0648de4ae89cd93e2273291ac72d067504ee125813b01e948ce3248300a45320943bf4907a452241a918c2a303e1227644e89eb0efd48be3e181b9077548b6325837908060d62915c30b224525ce4b9922993fe2562913c1e503be0a2a912c663006211e2910c14d02ed48763e181b90b59485614982750c5223ac50889a8a42711943a4814d0abd233e4ea88ce8fcf09d44ce8a0911d91f8e3f187e710e541460d087a503b61f7c47cc8db136627ea47bc44d033e1e9c1d188958fbe24d450889f49123202c2f747058cd20ac2052c0bb01e9028e05280150145094623582508e030eac318c06105a90b0e38286310e01094636f80c70a05001e003800504a105660cb802102ae04fc07a415782b2055c14540038006484c015917e80eb249c4ff89e680e7487447b4003820e01d403980710212049408080030585152e394854a9097188c394854e9093212442f884a87b3018c0114003a42a484c015802900063fc2128c74b0689000e01282b30cda00ac8c08025242219343238693005601a4001825107b208e412280ed1122188c44a904d09a60a2c8f691e2912b0abc0c28aea91230abc0c28aee84a3196433c922111ee22444e186ad0fa2440a001c0252422191c07f80f904a2093c00e80bb017a000c47c8895055e06141698aef065a23fe311854a91f30094157818515d9225682885112095000e32c8679244223dc47c8891112a270c48486ad0fa243d483a83090005229645288fea42f23f44b5c9a712d50b0e0839213058548369068906a417217439d8a0f23f328444eb4f9f93fe25ca161c07500e601c401580270052009400380051e723e7c32f91f924220b0c7b68f470fa20acc157864706ba482c1c6874b1efa20943bc89e71122249c90b83451ea60e5c19282d09f3f00ac0138029004a3ce47cf8393244719b415b496591222592910c007000219e41625217800e00141b29216a43b27fc4e151758056009c7c9497993fe241a001c00700061b3c17848a1835e0a2a1ecc02b0052009407f80f5003a02ec05e8ff1004a0acc01292110a12002400186470cda228482a909d22e6464c88482d50daa13a43e882af072e25ec1ae83d9128722944a148a18cda195c2849095243a425c004800700060c241788907121a224445089cb12f21c0c274882522e948763368025243a488284ac6cf0d9a4252910d139243f0e34157521d8c8e009490885090012000c157835d071a44bc81e90f509d20b543e88973072e224449f83d8931722744c5521b8cee1242909c0252425486635689c5912a271290bc3f50e960d1a90ac02524260094159802b0cd245f2496c89d1259259e44a8966a42719bc15942c38002001c33c82c511ee22444e1802b004e00a40128f3924223db490a82b706ba482c1c992130585485632b866d0d5a484e3e88f9ea4230e24157520f8cd20aca906c9ff1395482e79c837f1ec1482650088f8a40f19a4337918ea40b22844bc520390fa1f6a8ffc91513be2392161c00700020e641ec91ff058548064ff88f6a3f300ac013802523f147fe47b89ff127d22664e6889913d21dfa8fcd1f9056547f6495890b93e2242a8fdc6790d5947e6334866f1f3547de14b807923eb18ac8f9c13523e326bc461c9df118547be0d981b7004547b60da81b1004547ae0d581a9004547a6405820b0bdd479e0838132a3cb1be406e8520a3c7019416a51e18c3e13bc2a5427384e609b43fe83ff1062477e4a28a11140947761ba91db82b60d5a197c32f05f947663af8356a3af09e413f825c9b0f2d942db8d86a223081c1058504a203475c888851b2201475e28a850f22113c3625884bf09763c328eac85f04121052239c45f08e5) (ReplayFast.packedGroup 6 0x277e36a92ae93bb118490d413b806604ea4d9c03124ad269e3da925a9347220c92c4321889e0c82177c2a905dd0bce15482f285eb0aa417a42f185520bc2276c46309d9123e230848e8927118424943a3889a0e8a163c2a7058d0b1615382c48647113c191431d889e0c72274c46309d10e7e226839e873b11341ce43fb88960fea18fc44f063d0d1e155834688eb117c23a4957806211ca2aec4650ab9124623084908ab711942ad48dd92ae23720aac95702a9253e4ab894e927b255c49e492592ae249248cc957123124164ab8904918f255c4634275936609d2473c9b311cd26164d9898492ab26cc4d148c59366231246dc9b311b5080e4aa820280272554009495392aa254a45dc955117522c64aa88b092632554498489f934e227a45cc9a7117126364d3898c93ab277c4ee498393be260a4b8c9df12e124864ef8920922b277c48a475793f21d5a4cac9f9132925be4fc896e93a72824503499d941226724beca0912f9251e50489469227282448949b9942226e2451ca111145266e508899a932328444c8497f942225fa4a2ca11128924d650889348f6327543d849c193aa27aa4ccc9d5133125064ea894092eb27c44ba48b793e222da38bca010e2d23ce4ff88f2911f27fc447498793fe261a42eca1910b926fe509885c937b285c42e49bb942a21724dcca0f10b9201650188048f6327cc3d8475793ca1d5a38bc9d30e2d19164de8644936f26ec32248f593721912479c9b70c8923c64e0864491df26fc322427591e609d2475c8f104e9237647a8274919323bc13a48a391d609d2101c8dd0405055646481548027228c009489f913e004a44dc89b0025225e44b80129127224c009488f911e004a470c2930c5626ac50488e103f608c450387fd105e26a4508894506ce0ff2200c44b08010fe622583f887fb112c1fe43ff88960ffa275c46309d5157e232855e9123187c448531990d24c62971c62125c54c261f49308a7170a6495d52dd8daa4b7294bc46b252d4a662359298a54b1da4952527588d649d2912c45f244949962259264a4f711ac93d525588c24952939c61f24e547a630991e8a4230104908454f8c46153a242c467090917ae30f85ea8a0f11ac283450188d6140227fc46b09fd152631185488a8f188c2a3454d8c461532197c0bf065d15b6236856c895311a425445b18c4216c22d7c6210b5d16b631085ac895711a425544a788d2129a251c4690945129623484a48a0711ac281450588d614122d4c6210b5116ae31085aaa7131c748f045f38c3e17ca2f7c61f0bdd17b630f85ec8be3187c2f8511188d64442326c4690c994d5e1f39356872719b41c9521d8c4248729c3c6650f414e160a58345256e05da9c1c1d7270326b446bc9f911ad4dfe0c381eea6fb40ec185901c91db23b413a537b806211da9bcc17726ef4b2423b5375829a4cb2481c9f912054dce0d7932703dd4dc649d89979366265a49bc9f9126d4dbe30b8d18a6db082412b42b5859e0b4400a864705694dae01893698efa4d9e23b936592c227b29b1c14b26594d86193935f817e0c029aec0dd23ed4d6e46889eca6b31a3c34387ee8c9b019434884aa823b047408c802288ef117c23b401b8036193415953578f724d560d683baa6a7202c3098844a6a306bc994534f806e4c5c9a6c64705654d2e343920f002a0b529a4c1fb04614d1e14989b5046223a64ab88e8a68b0a840f65343901a104a9a0c0d9250208ba99fc6870d854cf67e39043044a3d2a99dc32505a6007417e53398e361c6432a5335935a27de4fc89f69d1b4cd47468229045639da746cea3044a3a3299bc6870d7d4cd674d8e7f044e3bc2999c03501354cc656e8b4b08462c32963c66f258d4cbe430886710814cb622f803102ea4b2423b4bf597ae2fd45fc880304024aec995c9a91422266c2ed53298c421efc24d85aea64f18848f193170f7e16ba992cb5900f22aea991c46b0dbe1952990c27704fe07b298fc03700b2026a487c955121d4c7698a9316a637007c04d531990c6211a98bc05905a94c56347868b10e50d161558344a6270a6c0f65311901a1052930c88524c14c3e443845ca61b19dc02686ad010e271e4e388af934e22ba985c3bd035a06d4050530985464c1e221845ca3f3041c226870f110249dc39d891ba3f2246a982c10706454c0e4068416a603082412e52ff8dbe031c18152fd90ee1dcc41752fb8cda0e0415b52eda5da4bd297cc65d0d594bde39387230ca94bd615480ab05e5467655b8bd901b232928b4d19d230a12e48b4519d897e12cc8ce52f395ba29ac06c8b0ca5e34bc40e881cd1e6d4bc67b981cb1e794bbe25f865d08ed4bb64bc88b2a5d73ac47e581cd20f14ba60208196a5cf219c42f87f4a5cb21e441752e3835e16b2970c02f08f14b7e13b827f03dd4b7615480b505e54b6e3ae858488f3198423c4961934e258296cc27704fe07d296bc66f25ab010c15a52d38cda1e82468c9a711a14b463a0873f10e54b3e01e82aea59b0f543be52cb807a0ada28cc45f0a32089c91292572593258c469c95511a54b1e02182b2a58b193c3288818a3c71a448f152c390d2219c16583bf050a0cca960c887108d4afe387844f020e0c8295ec70f0dea1ce295dc8810c550e4e1c992a8a573197c4128702a56f249c46552b588d2188c31084aaa567)) (q (ReplayFast.packedGroup 6 0x4e4648c85f50bee4e42a4ac8810c0618ac4d789d5066a3364649870f0dee1ce2a2ac42728a9524e2a084b50e755246105825ca91f0a2c1d7833291d7230c4754981933a2602a46c6a500fa4ec2a45c2991232041c09888bd11864a4c4d7862b10a221ec1908d3905d20bac680948984124c0aa43c29b030e07c2a42c2050302096aa41c62d270207724b9c97308ed34ae440829928de18b49c586f51a56032ca31546f8e1e041c4d489af2526230c4ea92bf28de04c2a40c86110ce211aa3fc70313a322ec4e85353a6a615e412d547d8f7621caa3dc18704ad51e626e94778e2a14faa3ac76310e551ce38a8320a8e30a7c980546f86161ce2a36c9b10c5951ae274920511dd51a640a84169a5724642fa91d728ca17e413b829b1a622cc42db8d2b28cf15842f788670b59519648c85f50bf24e469c8825ca8c7041c38789e2a8c30a4448c833719b230c46498107026222f44619293135e516c3158d3910a20c844f582e905d60aec6808cf7101a4c0c209827705064c3c1d48872a8bf0f8c67b4713884e1c4aa2ec1070261516e302887b0c5551664d789d5118626a494981070e1e49e44f582dd0265515e0fd94558ffa0ffa450c6211141514e23d852892e325c44d7545185d60ffaa27c47b09b14e269c484ef023e046c2f685690045513603d8132916b271445a544b830e07caa24c80b288f082c9f95445a78e1ce2a21c29900f61704a20c62d2702076aa1fc0f303220962a1ec88127464e2aa1ac0d9286950ee46b88c0a87301ec2e08135286f47c43165435820e0bac09892bf28674a4c45e5431900613742ed542fa3da0ef2a16c10f0a8150ae30293de8be7205c2f953df852603649c593df285326bc13688c30261509e2b085f2a84b1ebc0d385a08e271ff40fd844b0c0a21ec14989a91356251494689d307fe0ff41188233106220bc50c80ab0d9e1d2c0a580db0dfe272c4bc892711e60bc41a287ad0e2626e29ecc70d27b1508e26d852ea84308542f8541f906228364748a0ca83b080440183fea75708cc9d58130a83711ec26854198402176aa0bc61727c9505623d852ca82709ec14281eea823040408b83210e2a348aa07c1ad077950363439408a81713bc294540980b20b4aa03c2fd25fe03b4297540590f6180437c9403a74618aa940d2810465500634382d2a7ff06840ed53fd841617c248cc45712314fee34884a8a7f30a040a153f783fa17fc9fac7fb0bb525564aa8a0aa7e713bc2f853df85264f7a9f8c29b030e09629f7c4ef0a9547fe43c91ff27154fb63fe8a010e1e0bac9e2c9d7252625149e2832084e71ff44188273140a4a4c19053eb89de4fa610a88170be11cf624a854d10da16ba39bc73d10a21cda9f3c2930c5547fe4d589af13a6275441888570e71246648c844523fd4f9623d8532a7c7040408a8cd90e1e4f861758320a7a700dc15b51ff923247fc2fa93d317914f363cc8840a3ff2f24149891908364f34558843923fe324c6808d3501b207ec9efd38b27bb4a3c11953db911e232c0ba51ff883610e419b8c931a02336406c81fb05d608cc8ff830ea7b3042429f53d7918604ca9eac5f527a717ec698880b10821e6415853cf83f608ca9e6d3cf179224649e692cf25ae14ca9e8c0bd01f94f3e5e489190bea18549e6cd1919260384149841b08720ce46808d3503f622049e4c233251e18aa9cac88f12b14e3601b9394923330c45238d39271a4efc48c85f50c0217e468c8d3104164f24598829b030e096407980ed23d611440f853c990f601fc14b85c127922ac431689ad135e235c46181350266032c13781d5053e4f2e0b48258a793170414b887b06720cd46498d3519b228049e3d3bb0c5924669df938d1a7230c420d8437192634043fe887b12322ac403e82990c5626a44d589af128a274c4618831026604d418593c584da0ffa9e1d305013d4efe69c8bc90c0a4efa9e0c70d0e754efe5e4938d1a7230c443d8293277e2ac403e862b192626bc06c88c302694efe43d8339066a34d46498cd914024ef631593bb936227829dcc8c702654ede4bf88bca76b1c5419153b38d0e4c5a9d8c133275f231c39d53ad826a4eae46188e4a7531fec2ec538da71a34329d3c037008207ca9d2c629274720c49d0c9d313554e7e9c5939da3e204ca9cdc96111dd4e6648788f0a72f01049cac669056d4e4e4dc89a8a723082c698538f914626a29c6d2d70e0a4d06157803709b14c3603c80d9026947d614c80dd23e94c1602a805705154b8610580f125c2050c12c8111022606440c08022a5df227c47749198672246443c8d34a5c3082c23d813d011e025412c852b030213dc01149198ffa0cd419c8cd91a6a0bac37a83111062246450651f3a3e64e2a95ec2751379278e0988739118f231c4f152b18e3a1532957c03301ea4ab600e809aa543198c9b4529185364dfa938c0ed004549be38e8742a4d312542d752618ff649f292dc1090265496601b82aea4af21ec91dc6050c51486e4a789b4a0a3059c3b48358943320bc32f883082b300ec0ac4a1785224d0250ac03b2475284e25c930c94230aac9564a0f85264a42504c3cb24d1281e2de9050940700a49584a0190f24af247bc3cd11ed27fe938926e93f3146c97049f380564bba4f8c80924c127ae227930488f3117c23c49e588be4a8228cc0310a31) (q (ReplayFast.packedGroup 6 0x3c414e825c88e7012c0158087254611ca1ecc28b02c20f62ab1c215102e17baab0c8830f1e1fc2a64c87b2991557e14b807b2905557608881130045556e049808d004555660fd95578ffa0ff2aaac87b0bf218aaa55c2992955554e23d858aaaa30a64316554f8f5e069c1d1554d885e0baca2b554b8c0a08caaa4c1a10f4a167aaa3c937129155164a389beaa872be437a8af4a7e7109c9f9493d927a26d2aa0d1ed00460d2c1dd553f9dc207347f3553d8b7e170c2da85a916a554ee14981fd0bf64f769ee86288d8f0a4c3635521879a5482a9cc3cd033e1e9c1d15537aa6e449c3e991d2aa6f1f3c3ea912aaa5327d40fd84270ffa53eaa92d5252a5154d6114822b1e7954ce3d2952313f626c44cb862d04ca167a665d533199617ec5d855338bf218145d553c18d464f02a92c5c12a4954c637a88328b6306e42d85441852e5102a97c5f915bd54b63fd9402aa570a5c0ed5529aa4e35c42e18b52aa4f16d42db8b58aa4b16fc2d98b74aa471e943ed5521833e543aa8fc20504ad05962e18d8682c305940b0828aa35746ac7db850f230d547637b86f319a1546e35284c297ef180430185f717ed546658786f31615545e37b8b7eaa2b15842d45513aa2618043028ad2aa272d9c3018adeaa23064c12b550f90fe0a5c2e19440aa1b0fa40f6550b841210ec12b550984120a2a691c11f0e3a348aa83c209082d541610584f50be1540e30b80f3090614ca9bfc29b24e24dfaa69c617287e534c0114bc986021c845e455018e5253fe090854ca97b069ca5e5489887e5222a7ec803040253ee4a283fea833200ca0c54498c1e5122a5bc20926214f56a5b821527aa105aa7cc28126c2105a363c1fb100617ec1ff941104651b1636286470d8d4a0614888c511ce4a02a79c0db29e553de32480170a0e14c2a7ac10929e70a44a5a54f1a3e204c2a53c8810532529aa77c17d0316008a475c8eb026153b614c8133117a230c45189af038218b2a75c03301e953a62b085aca75b4eb4116538f8b6e06849c7862ca9cf012c16354e580f6076aa71c6dd0605538613583fea9bf05bc1478230a9bb1fec41848db91b624eaa6dd41104615366302860117d9535e29f94d5930626baa69c20503020962a68c33f24c9533e19f83fca99b06e42d754cb835e16baa64c629298f4e8441754c5927a2172139c2eb04e5500e43d9402a9870d4c19f90cca97752ec2b088670bdd11ae236846b0bd95306104825aa4e3185c13f81ab03524fc4a1f9270a97f09bc09954bd8f5e0e82a5dc5610bda16b427b91eea97326a431554b789ee084c2f854938e1a22f4462897f13c2524aa59c01f032d50eea1d81d2a92b083c145548b835a07b40348132a8cb4edc09954618be20a0447f545f941a08caa0fc60927d55046473894ca7e707ec3fe941f046547fe37a91fea7c7012c33c92eea77f00ec07a48e18c0a23829c8c1af24d14dbe2b0921c85cb240c1724d3983fe0ff269ac02f08ea0394695c8bb12c5346644f890c9a0327144ad4cd9806a4c140114c93a60a026a618d3a10c512f2636f88fe96631a342544ab190164fca48cc47b0a550d469678ab1067234d419a8cd90e1e113c6188c9317920a7448c8351261e22046808d1927221bdc39c89e1136218ac13382972936517c5984d019792246467bc61b1a550d465588bc9053a34e41a892590285291e0d681f086a32ac419c8d35066a33646498a0113ae4a4c37a8879089e30c45e4829d1232291c08082810222044c9f194112936095c68082e919ee10441a8804100452f269b78d1917922ac419c8d3515620a4ca4a536fa77e2f2448c8c9326de108c6808887101a185442354218cda0ac29eac30105fa1b7ca10536fa59e2ac4649833512323e048a4830b210a48d615782b1002e48ca8f2c5b7034218b42ce8d31932a26b2691c4990a993436404830295634b3c6918d0d12320a7c9878ab11a57484412f4ab1956234346918c930bea186c68c80dd2916336419b8d350dee3eba691d2cf1a72343414f8c931562246414c887b28ca18ac4d489ab135e4a4c4e988c31a4634d4446833708ba33646188107291604cc03c8b3107c633dc15d89eb063a215c18583071061348e43d8ab10532343414f94650c5626bc4ea89ab12fa324c48c86f51a561ce466c88570e1a50f469184250a96340426d930123ca4dba686d4b31a72343407d8919246a21a430a92c09a1b2ac45e48291192603646868d35066e33640838131117a4a4c48c8f811a6248d6a598d391a1a34d44428c9315622f2406c93d528c134c6383832106123eba686d2cf296634e46498bc912322ac406c8f810846340440688871a1a3eac42285fb045234c479d82150af22242686cab1179248d461894b31a72324c48c80d91f02108c680880d1bae221c14885f5271647cc4d7807900fa230c5988d0d02620a8c080810908ba348c1f187290a9a21cc24a849710861d643e254b399262ac45e480d9052252cc69a833719b2041ca5ac131118626bca2d54b39232324c21786f5229152c64ce89aaa8f70a6ca3d54af852a52b603c8132a957042409854a98c2a14caa53c70d0212278aa52c4db0a95528e4c889a90c5952864d8862aa93f19a4361529581de4a52a4ec19d03360d14496889aa8ab07eca2a549b8e1e49dca4cc91b0e71525e10282070045) (ReplayFast.packedGroup 6 0x5ba602082b2adcf19e433b8dfcadcb340497c56e39a0211d2b70c66d25555b7e3a4877cadbb258c45d95c8adb7056c0cb56d982a60d1ab6bcd0108ed5b569218d2b9a56039ab69c69711e55b4625f89e4ad9f19e402582dd05895b36432827d2d970e3422e56c99bca5b1e432827d2d8b5b0c908845cabb312fcaec56c38082487ab60c44d0f4e26e2726c50f097611d26f1c03708820aba2acc88f0ab223ca6edc6210c4619e433b8ddb0c9a378a6fbc6210c4619e433b8df70c9a3932b5fc109053250dea1b813281c701e407156bd8c42188c33c86771be737cc3268e3ead77121c2694dfd8c42188c6fe864d1ca55ae602c80a0ad6f18843118e010c9a395ab2cc6210c3e5962b5ac15b06b15ace31086230cf219dcb58cdff0c9a3952b57d3bb0e715ab61c782b6ad570fd496e43838ebe056c1c18358ad530d74abd531b80324c6ab53d5971a5611e24ddc9f71375156e4b289870aba156c31c84dd091d5a962939298ac43014c33f849082cb06f431081649b2b170c6ca4897912e25d4b1056a382d21622b50c2972d3f21fc314969da66a1f7aa2bc5b70ab9267e3a588d30cc6117c1b389b302961dfc3be828f03fa1d4c1a383450bfe1764213819f133e269449b894f11ba54e40279456ad37068414b85b710f64e0c314569987aa281ab4bc64906055a5602d92b4ad1f1884311968ead2722744af5691977e17ec68a568f80b61324252568d8a1e490ab45c6530ad95876b0e8962ad1315fc42156878c3e188cb42c0c70dbe141ab41c75f06b1165e2cc85970a7214dc95e567b803a03d2086c61f021a1374b3d410d8c465a0a085c10b021a223ab41c5b516d95a0633692caacff188430f9656acfb17ec5b0567b8b6a2de2b3cc0170a0d59de0ba9675a6b61dfab36c27d0506187c5bc85fb15ba111cb36566f8c3e59bc56c56738882096ab38c79d15b32b642fd860516f559be13e8283088259b60c9825aa8e7043ca39566b90d62194b34c79d1081599e01b92faaccb0a4cb31d65d0c5559869648170a5df05343a492eeacbf22049c5965da7761ceaaa2c8032a8a5342b2dc4cf014159660ae856cac231d2c0a5847712b2258c4af892711a65842b2bc46d254937561cb83449b9337543268dc8acab016c252483390f620cab29c817042a105a003c66313ce27b44938961000e11daaf8c6612be11d4e3a987fd068d59462e186010fb64cd431453fb80ca4feaa97d3350fb54c4621e931095b354bc56c564f91121fd295bd2b7068d593668086aaac9712ec32e87d505b61ab29fcc27727f12b0e2e18ac2ac93196cad4564787e60c0ab22c0530589590e19282d2ac831a14253563f8ca60c0ab1ec98d125d58ee4368742ac730dbc1129220ac6f202c2f547778eee1bcc35456358dbe1412b19c0ad0a2a0392b18d4c50745588605686cd2c4158be33b84b9009a1242274c6cd09d158b61b795eb044a27b44689220a5eb1b3c18592f4ac570e9416a5629901a210ab13c67929cd589633b84b90d59588e9048892ac431454274561f874a0d5ab0ec8d302e9586e25796198a3611d2b0bc86710c21e6e3cd8842ac2b031406384168b631f0c2d85613894612ac02d84d8ac232704b07c3471366109c3bf42bd854e0af415f92eeac1b27dc471560b82a61d542af5609ab7626f2b03c50d0d9a1c0ab02c1cd010d003e0078346ac0727044e755af8a4e56bab00c347126223c2affc92712a1013e15380af009e004a452c8a512c557f610c80fcabf7192c15b55f9839612fc99655f78032008407c55f58d9e1bfaaf9c01d01f157c692192370dfd57be00c802101f9020602581cb010157b63678703084e4b72af5c749245157a62d084870a99579e3e8877cab9f12e4ae755e5815a13a2af1c66f24d5243633b86aa9173565448688b92b2d5786015847725460212aefc96b11dd57764ac847692d322744b455db8daa4e6496e55d985be00ac4b1895b1162271404383cd25f1575e4588086abab005415955b185fe56c417e55d38342548cae8c8f903ad573e0268086ab9b1f441a855cb809a072c04355c981560392182c6df018e0c12ae3c6cf11e557166c3816516bd361e2c785b51b0d51b6a36893aab87052c1b395b72b834d6c50155b78cb60d9cadb55bf931625a2adec5f716f12b0e56185b714d556ee0878274ab73259c44955b78e9656a2adac69100ca0b5aad9c6bb0fd956c6327801d05ad56be2ee9274ab5b016c25455ab816a1b5427555a98f9e1df2ad3c1670ed20d6aad2c4cd124b00e4242485d924a2172ad1c66d0565568617f82fd0c92005c159559fa6b605d2966c74b0296567c1a2892f124e23444f392cd02e9567e1e483cb2b3b05d49ad877cab3719bc96555998ebe0d52acbc0ab01cd56561fa86cf25e9564e25e8476ab231f3c1a8558f81760bf2ac6c4b90cee562e0268492ab131a1425455878eaa054c2ae558593821df2ac1c35506a6192cac0c019056d55fe3a5877ca6e34dc42d0557da3e25542abdc037244555e61f69577831a07c2abac059059d55ce3878738aa9316f4aa4547588961ff44dc47678ece51d21cfc7a7067e0f1c1cf55718ffa20c2ab7c0db052208caab6c7890f324bdaa3bc10f28ed55ae4c58644aad306bc0f754c78bf21fec43d829328b610b4a635567818202dc29654d785320424a6b862caacb)))) (q (q (ReplayFast.packedGroup 6 0x1644a938e450f1e15c45ad85f91c9148fe3af87a09cab19b41c782b09ca3548c6ffc99113e937f6336838b056137ee336838b056d37d643f953a9be7100c2244df18042006407a4dc980625b226d8d56b0ab92de63368dd4944700a4ae5446788ce196cb5b865d1be6195cb648169144636c4143862104fa188c2bd81ef2d6237f40e6857b008605a46e482b688cf37f45bc84671bf65adc6f896c91bea288c6d88029039a4b5c1ae8e509bf72de45118db12d9205a4143862104fa188c2bd8dfd03de07346fd864d1caa4b5c6e4c27d0506187c6e44dfb944636c4b648b791bfa07340b4827d050e07bc2bd82830c3e37fc96b8dc9871e1e7412d8ad896f3288c6d896c9005218843118df308be12fc4f9896311a64b2c3268b791bf648fc33685711bfa37fc0e68dc8a47f2de46fd8df308be288c6d889f312be270495296b696f337cc22f8a231b6227cc4af89c12d9237d49b48b7926d65adcadb923ea6d737cc5118db1097e5b246fa8dfd039a4cb41ae9420a6d34da41c09420a6d31544b5196c8a59737cc22f8a231b6227cc4af89c12d9205a49b496b7254a162291fc45f13e625644c38927097e0d9cafc932d037e48fa952d6c90c42187c23692a516f256dc6fe4dc99bea4cb40b8835d044e4b2c6e453698ed637cc22f8a231b6227cc4b188d3097e1a4cb648df5005205a4143862104fa187c6fe81ef09aa07345a98b5525ab4cb40b895270f1e531c5ad52b5887e21126f9c6210c4637ca91fc755068a1574aa787af26e137d60a6814b1bea37ec3b48b78a447185c12c4df7871e55ea6fac6210c3e05140a6856d1bf537c6310861f0e921d2c6fd92a516f1288e5118ded8c8e375601b82b294475a546fa805914462de4b3f8dd51bf65becb6480372cce5adc1b687d11bda4b1c71f4ded8e92053432e803126d21df425689ed0142234491f4a23ad2a37d402c828710de0cf451183bb05a937ae49382ab11e60d1c364964694475a546fa93172d92376cb5b83671bb65adc32d8a229bb70e2cabd4a239bea1d2c511892713ce56a46fe463d806604f404f410d8ce219e433b863d1b625a5408696c89bab5a546f6410d8cf219dc31e8db1021a0d7433893d32af6192cb5b836d06ce5bec6ed8b788c7b04341ae86770cf219c4143827d0d2601a4b7384c10c7a0b7c34c96fb2d924b5c0b481cd03de375495a8df509aa0b541f28b589bab5b240b492d70c42187c00a801f056e192c3368dbd8ada162231ec10d06ba19dc33c86710c7a2de46de8df5256a0054b64836724465ada6ded6e7098204341ae86930c4618843268069050e09f4b648169039a4b5c0f784d515d518f6b7384c100d204341ae86770cf219c414388650c4209f4437861f0c461a4c31e96fb03ea1fd40e88dbd0faa2d64b5b875f1baa193426a847b16ca15ecade96b29bab0a1c4378df5077a4ad400f83568c7b5b9c03486770cf20a1c432827d10de1a4cb648169039a07bc31e96b70fda1f3c57b463dadce01a413e82872d9205a40f786790cee0734086835d0ebe18f4b40841b02d209f41418dc904ae0894562463d8cf219dcb3f8dfb2d920534b7381cd005204341ae863b0c7a19c431086231bb6193495a96fd1baa37c4022801f114e372444783590156100c6f54ddb9bea0e941ab801f2c55375633c86772cfe37ec0a696e7039a00a4086835d0c7618f433886210c46193495a96fd1be2011400f88a71162223c1ac8963080627cc6f596bd016a5bc46fb4b798c42188c5bc4dbd821a0db4b64410d8cee19e40868dfc94470e5c1d28e1302960d12317c03108ee2564493814b068a54e4996410d8cee19e451196b7021a5af46de96c8821b5b246ea86770cf2288cb5b87cf2b2221bc34988650fda043433881690c5e376c2b796b32cda59ba6edc28704fa07bc1ef968f262e37d2317cdd50cee19e451196b70f9e18bc31c877d13da23446fd814d02ea00b4337926b1b913756511810d0cee19e43388ddb2d9205a40e68dd50b1236c4b478ded9bea0164b154ddb8c42187c23692a52d92375633b867914465adc3e7862f0c721df44f389270ce207346d88dbd2d7a5a3c6fa8e13262e052c6ea4dbd8f9e18bc31c84bb26d5288e33b86790c5e18e433886210c3e288c6fd846d254a15e42ba875d1bb65af42b680310976051400f8477265a4ad44ac81cd1bea36f470989271bd9288ea2b8a230cd64b52acfc8a91199515e1c5810c9bdb375498b4a238c5e18e4b5e84bb144615fc6ed814d00624cb423b8959130e515a511c5512d8e1612086d6c90cf219dcb7d8dfd0faa21bc34988650fea0a1c310827d0c3e188c0b481cf03e2288c086814d029637ec9528b799c2619346f6410d850e09f40b481f10cee19e46fe96fb039e21bc34988650fea1f543108b750b662d6430f8b790c5e18e4311932d2d7a11ec6c3810d0bee37dcb5992990af63724b5b802d1ca3567cad44dfb8c42188c6fd864d1ca15bfe1c093d2adfb188431184a3256a12b402280869b6318843118dbd0c9a36c2ac8c76b0cee19e4432886f0d261fb4ac88dfcadf718843118e210c9a37ba6e4c6210c463722b7cd201114d5bde05d8300acab18843119654adeb16d42e18b2cade7016c26756f18c3e188c2929298addf12d42588e46a3e70a648f955c785521964ae356ed870a0abab75c03d2b45) (q (ReplayFast.packedGroup 6 0xd9c3ed574f914e02126fac5c31be95d3600b801d01415d2e3d3819f25795d2643f82970b8618b2b3dc0152cf55d1e2da8b08ae8b0f4c5ff5743961a16dc6625741847e03d2b90c03b2e415cfe2e0944092d723f44b59254ae7b16f49ff570b802e5c2a4b8c9710c595cee1e683d518015ce62df8b02ae6f32543798c88ae6b09542c65733a70618b27dfc4890b413d9e7df8f3f06ce3d9ab98cc0118220f34570572f84aa03eab96c157032d5cae30a861901f55ca625c84bf22d55c9e3e891ceae4b200c9c95723867e439ab90c24f032e008407a571f82c215b2b8ec5bf2d3b5a74316571b95c216dc60557198f4e1f7ab8bc02b2e2d4e6e9cd9224ac83132c02d9640ae2f0214951d2a313c95c5699a862cae2726ec3ef5711935e1cce4ea8732ae1f2584b59570d817603e2b85c01d01395c2620b9507042203f2b7cc02b097e012cb6796f901095c1e6078c5b0df231d2b82c0312e071d2c950570183425102b7ec927068d5bee3a5814b068d5936b268474ade35acc45296ceaddf052c1a256e7803a0c02b68c0c3060158ae3258647074a58ac00f835aabf31974afc55db88c6576a45cc30d11714b361b692ccaba716f4ae95483852e520aa99c5b52a654e3e14b938ea8730a54a1c530d85224c32af3c65b2bcd56f62e095bcad1b00c4b464e4d805e3932040c2d90101586e017961aabd70dbcaf5562d8cbe58b2a96c5f92a59557e2e0955eaa6321e4a98554b8526552a9eac81727a949c613c9270a7db10949f648e188422382508c3671421587e330961ea92b0a4ca4a537185324dc26d4c5fb1b5116662da8598ad7b00bcb4645818cba1602b25c6792c9558e60169638ac0f1984b0355bb889e56eaacac3092b295436151950ca8f3043ca3c5431840250c2a1fc617287d4f3630a93cca85710bca155277889e49da47bc87f11ed0bc618582f0ac4f0b74b135559884e5562a82c6112a09516e149945a9563183c55854478c22511a4fcc45f13f127ce22f89f293bf0aa44ef56b7806e483a984c887261147a630f91e8ad671974b6842f181561b3c17856b18cc6564ab54c5dd0a095a8e279811b0a9153363e194ccacdf1a043418872ac871a1cb2155a58cce5692b23c60d2c8d59b63d383a0acb718aca6a8540ac8f1584ae5561f8a1a11c2ae5c20b0bdd56f603f83c92a5556a636b8506ab231a24253553d80be0a2a29ec1090a79549e14e811305153be677c95272a7a12e48be5527aa4e3bf277cd5912a4e3be2ac8d53d22cd466e8cd84b1238955ae33c82c4aa7b12fc2599196aa4f3c6c2588f0aa9731d9c1ac54a38c46045c14554958bf618a26c3c7c71b0e170c5af47ff8b6a1ffaa2bc7210ca94dc608394f127154dae37a88790e714da6084870d0a814b5605d8302a597220c3f652a583f6107c43f82930bf618a44d689a9135627dc4a2928d0fc249941b382309ce3187ca4a4e5d853a03c49534e49853e11726e2c7970fe53706386965e9b570fb40f84da983fa2fc26d2c293046135c614c955497e30a4c11947ff90fe548a3aece5d2d0e382a1a2c74b0689166643f8297294655222c0c4b126f50036730800d0b0215ec731458188ce12d42cc800d04fa0a0c2fa875d0b221ffc2c0825916ab28845a9c6210c3e180c2fd8d829443188430f8be70bee2fc23ffc5910bea188413e828314421ffc2c0825894431644310861f08f617ec6b647ff88f62f6a3aec00d0aea397a2ccc00d0aea119c2bd8e610b321d7472f47e78bf22d9a3aec57b1cc65bc4310861f0b2239642e58d830a2239a22ccd6f11cc6166472f85cb1cb1166625a86210c3e397c2c8847b1ad9003600696c88b2b1644ac3448b8b22397a006c48b2cce119c006848b1c925bbc32e8599028a05942ca4599ad524cb22cac14d0296385a0e4c3e303e10596310861f00a31d742b6400d9bf2122c23384870c42187c34981bd001a1d742b6801900b2596a006ce610b6e16546fc848b00b2392423381692dde1974018847712b627140e4895912ca0434247849300a2161400681bd08c2188430f86930b861aa438688810c5626a44d5897f13a614fc2cc80a11ada35c4019879702ca341c30b816f17b5166624384ce82cb1dac310827d0506187c27284dd11e61ffc0b2878f1b121874972841b04ad16560b485f50b09122e0b4848b0b2a17d42c286210c3e1d742b680190b32370c0e58dfb1c51166630f875d0c4215b400c81cf039a37ec6da4595891616542b88e71039a37122cac48b02d209f414381ef08ce121c34984d51c925bbc32e803108ee256c4e28959130e25942cc81cd1b8205342ca45999b86072c6fe8e288b2b0a5c243810d10de54f40e685b70d5237046d2848f0aba1c34440874d0ea226e4a5c448b82d209f414381ef08ce121c34984d51c925bbc32e803108ee258c45888d312b237e4432862110de187c3118b5316aa2d4451092a52596122c0a2814d029639b470b95270ebe1fd43cb961e8917122c23081710216223c14981fd09ce16546d58dc31cda020c2cc80cd11d516562ca85911b521f9c2eb52cb82d209f414381ef0c3e2d543108b53006211dc4b188d30ed615c43ae856d1ce2051496a52a582d2188430f85f50bf616140b8875d028a15b2724c4672dde121c143862104fa187c3498e472d9205a45bc8dbb09aa07bc0e68b5316aa) (ReplayFast.packedGroup 6 0x626e2d79524b1335e64c4bd3bb0e6d6256175831e9f4712cc7d15893910251127efc1cd1fbd62463c887eeb11f1e443f8588d961a1704657588b89de1522c44c279050a050ac43c5c3169d5ce62e19738b10b059c2c458838ff607f42ff85d8b103516c90d9454b0ff53a430e578d8d125e32a97c87f2a5d61f6300862aae2b21fc2da97150ffd61eeb36826b07f961e63058840b0ef082c9f853c98532036c30193c8b0e71714c3945b1a0a216c2c3ac053058d61ce03d81d8a20306848809522b0e3064cc06523b90ee170c91d586f87a6170cbbb586d8de655c28efd1df28a9272646989c89273248449c4231885a08c2c35d1190f9e4472c34d11523761f448db577b93a620aab4ed77b0c554c4e43f87a50b6a5a720c2c1852625610e1a4984308290276019809cb0cf21ecb2d586585325d9a6dec6091b796016436980528ad2b0e0de8ac2b0ab41441c18584af0b3c5cc2a9114adb31d2cb6c4c318c0a30c24b8d1271eee146c88344c392e2130abb8c2972f095c962259724873b067c1ce4b73aee2170c2da8b72b0c71a242555861822e1522c2fc11300cd61762b285acb0b7486c2004d099a1e17e46845859b0b212ec2608ee4b0b344d425e8ef2a32b3c5c8bc84b32329615e78b9179097e46dac2ac1cb2005614ea669524afdf1a24251472b8c8e1caa236c46d2fdd61063af98408e57192439552d38ebe4b4ac28c0b9016e0a2ac27c05f094d5e4e3d284892f261682c26c6d90601612e19f94bcb093030c1454d9fb092367c2d98d7ab09316fc2da8d6eb08f16d40d397b2b08b0cf4932584384fe0eeac20c7690b1160fe0dc8769077d60f625f8e8ab077005c18058398c1217aac1bc8770b86180431451dfa3be55c2b92d725292908c63fd85ff03fa08c2c1ac6010bf23452bf2c77310fe5f92bd9c5fb03fa4852aa5c6052f66552ac19c6d905fd60c626e91a6b05f1bd437b8d1ab05b00f4052582b8c06283ac00c60d3001584eb0984ceb0530aecaa7582790c621b4ad958238912608c31658258d021b02c11d4d52859283632886530e5508c61188a0d25f960860cf87a72ba156ee0fd95baabff57fc219581f87760ee40da82d2ada3104cb688414b03b21a4431981aaeef21ec0b786052eed5dd6bba88c8b037185442058198ac616b2c0bc7a528e9605613f8890b02711ec2c65811892a16a2c07c03b032d603630b825eb0171b64b7b5809a66a1f72c03c86910c6210abbbc28f0c5226b44d588d7251a5ddc0eb57e5afca18a2a6dd559084e07eca6d5805892a5faaa2bc72528ad600e9c081d4b003159cae557ffa246441428d8f72affb06341a857fba9aa14ea236c46d08d216a23b4c46d0ed2195250fca1f0ca95fe612080fcafef200c10085d8afeb16fc2d98cc4afe71a843538c0eafe31da42c457efa3de16ba3f0c56325c51f763f0884f0fb95fb621a8c02afd7158c2d4462590f61892bf4c7a72e320cfcb8e89f504ca24d4b3646258c021892bf3c1af29d15f964d689ab13ee274c3ed885525f92fc65f88626afc70384a9d48db91b60e82bf0d1b722f212c48ca4981a8622604a3c55bd833e56f2927d24f2a555f7e14b819f270523b64a388ec87f71ff41fd57dd8c2e14cab5dc0692d7530c66189570afb703c45c5579181c25e42becc19f0b825f5e43d9440afab446488584b122055f4e30d8846afa3184c9fe55d1aba21f6abe7c40305fd5f3643f862caf97008400f8122a7074e0c31357c9a14e12fc84b57c783720efabe2c16f085a516c30289ad1356235c94681d504d63692be1c28f10ee18142e197c1986220cabdfd28f279d5ef60d3859eaf7707a426c57b990c621b43f657b780f25482aa2c44d2a894d1e9a3862aaf6b0f943f757b3a51e18a2bd8c87f18e52fc69478bf0af5f16dc63457ad9f5a1f447d857ab9d0e3eb425f8f92af5325acb2254c5889a1ebca62954ea9470a74a5157a7a49e076a8cdd19b23015e960cf9440af47038430193ceaf43067cb3648939152224a9e7c29308464f3a8b4c87f22d15e7e3d285a0a2d30a5c8b4579d910218b2bcdc19f03ad5e664408624af2f5d5c46a5795926e0e8abc9c26f0a8145a6a9c85c328d93c368b48f0caf2305bc11a578f8f4e0f343ef578d892a1caa880c8f903b53dbe8808f791eda14347b7578b903a26e2bc4c50d08f15e1e0a6855caf0b170c43f81db11f21f6abc1c1b907795e068c384b1233d5dfe2e09550a3433cbc8c784b323415df621f8846aef747c409656458cfe591244ac8952a9d5de62e19742aeaf24d41d1479b82c65d5a131c61727e108de11b8f271e1e12bc7834237846e45ac25b9186846f12cc25e919e846b08d4131823683bb21a4431879a83b3077413281d8aeef09ac11855318c0a516c9d09530aeeb24dcb3648e190f62382bb9d75f00ca1ca4ac84d01a5f23404238577196fa16dc6cf576f87de028aba0c0b92e815db696a843701495dae82883beaed30e1492c576790fe5c72bb2c6f50dee3592bb1c60f10815d862db8d6e8833085420c575f80ca0b4a355c6f50dee317a039c6792d9e01cc355552f8ee654babaec5512aa554bea97862caeb71dcca914f0d9e4a3c347805759842a082c2245757880a0d62baac5c10b8635eaba8c2970b861e9c0cf887f2ea15d4e30485610b055d4631689ad11ae24dc4fb966d03ae))) (q (ReplayFast.packedGroup 6 0x588e021866f09090b16b1182c4ae3b00b411280e684cb16fc43f86a707960aecb8c971d13ea0994bab599d8d9e1c0accdc041241d666615480ab111d5966b2c8582af8321ecbe0587b8e92157a499caf5172a05bc6174371878e0cfc3fe877330f624cc1b8587b926a2514c3d5997aca20484ca459958c0a0a4ca645993820e23aacc8c451108526764ce8992a60f0fac983598f8f261e1432a598d8e4e21ca9eec29327b9662e15181eeb2f7084ccbd595d80666572cc4c29b03dd517ea2f882eb30f0f9472444fb901e195427d85f0b30b085440b8414b3070fbc151845cb3031edc934597f8e4a127c2a6592790c62184c93597d892a4e444368546b2f7083c011597987da07cac1cc4f53071609638e9824b2ef16ac2d4828510da1532cbac29d254d17ce10a85f2901f203c4098654b2e7045c2a6597180b6657acb7c6830f761952cb6c3252ca165ae1ae92d6b2d300f407a596786da579acb2c8893255658e02d84c90141658605e80f8b2bf00dc050595d817a008acadc6710d8105760ae802283ff1edc97140b392f202cc17981ff111d13ae36684eab2b3009c04255d98cf2012c4ac95d92402539a698d79d1a621682c74c8250cbe1bf2bbac10f31d1277e15489de828f05240a3814b2ee9655e01b8059013d0c16c19830511fd65563dc8872ad330a5403c9698b2a71714bc75635818e58d2ca4c065329165462238848b29f1ad43578654a127424c84d84b91d6904b614a816f01b608d447188e511ae230c0e9826f0259653653d807b15c9652e59380791549652634884a6b28f01fc03e8a60b28b1efc2d754e38816538aca1c64f0c921b0a80bc76706a940065c5807915a1142e80b8ff90a1640023b0c7650ec221caca0c3850e091a1e34382d4956f0a3c1488a668eb72d3c55b807918911d663ad875910e564fe148842f01b208cac9ec6bb0e8564ee0c0819102394ed608793b49c5338a414559398e2a0aec4f559378f6a1ecc32a5935890e5402c99c2b10e0a19b4c95593191160facc92592f8e1a1ce2c96c7a50b7a1f7aa07c3e7281d64ae3db87ecb2531edcc93c49524d20a142a6434186820e824e4c9c902ed5e7e0d085bd2f3d64160908729320a152ac92c4411c91648e9e39278a9cb0a54a72591f8d66647ac90c8812aa1647e35c8806b23b220c420591b892a540248dc6a310fa041c93c891b24ed1f5e43e9551135a26bc4fb89d50fae646642c873ab22f169403184a881171edc2d74089811600040445915871e5a02c89c66313661d2cb3a59118876541ab53c51b2d4d643e3878107291964360c780f304bd642e34688728d7b59bc35e5909a5be0962bc9c5b92f25641e3508c2eb20b4bfc19940518b1a01442c2405f80be1292c81c70f313b21f4c4e58e98e2a51dcc748322af271c3443e86a10e76276c4f089952f2564060d681ecaf272614bc958ff830e096ac7ec05b013d63ee36d84feb1f311041f48e48b1ef186442458f590d2217c3a158f38d621adc403589f90fa627abb5c1b9299a4874b28976ab1e31864c77c79d109163b63c792cab1d71ad43578806b1d326144914179801a39920b9c179000a05cab32c8812cc9639623498e4b1cf1a9439b5819835e55daac9c0292b25393632e8e4c810300a4040561b8cc2586aaf5c65f2bd558b6016962c887b203421e58018f766062969c38125a55e861e697a0afd71eecbf5542d8e2a50b2b58c02b2d615f464079800af07202cbe847e18f761f82bafc7c32f055946348975eaa0b204ca8254b7887e52da2acc4650ab10f6623483d8a5c31834970560185565802af6c8772ca152ee18495ec88d711aca5d549b889e526aa4ec19f29394e262359388b15362a4bce57738d920c0a345c68b2ee55de60c6858cae8f35d42fd8bdeae875d0cbbc9746b1cb1a2432a58ddb1ba3642c71d11b1ee2146c88158e190fe18a2c6fd23708e15b76b6e8474b0070a5cc0158dd8b862d8ac6dc52727a160fec1f921cb1b363648b384b522f9636625d84af232d635e3e79366b1ab078c14558d3892a5332c5ec0593179634613f85eea6cf198c01893670f0162cec5898b2b19f2b842e18c10ad5f2204b579798a733043c93b49df8daa4e644ef53bd91024ef439c48b9844a22e2bd7d7af15ee16d457857af8b865ebab88c8812e2218aac66c6690d813aa676082db1d5139e674782db1cf1632e0c681f29d5f418c79782db1d5d418e16f82d920c540ce76a903305ba43ea9c1c2972705632603f81da9d073a0c2588e8eb18f1f3cb8158c583960e6457358c3854a110c9874c5798ae16dc57658c180565c0ac5fc14d1a3162f634582d2a53b1a2c94e58bb80564a82c5cd26d09b15be616e96f89d9b1d243a58ecc97e31d243bf478b85262fc20eec86910c6210c0ee878b2671598e4409662b16f446481a82dd1db149d6390927530c162d681b912105ba3b6ac43d8871ac562ce62985c315d562c62df85c115ed5f2635386a51b213aeebe48ebab15f3bac8a384bf2261150e32c8661230903fe2a180feb15b47ac0fa58ab80624a82a3fc6cf061602aca3f80e4b0371e74c0d58a99102597221ec43d082d60861e69820a88b2204a2258a79976170c58258a592962484a3958a39f5e452418390a8a88b1bdca2258a185d651cac4fd79d0d425972c4ec6a10e7536960fe85fb1b49) (q (ReplayFast.packedGroup 6 0x4b7637a91b887731ee41dc51fd87ea0d1c8fe92dcb44f082420851abb44e64828b7c01312f613b27d3d1ab1f4e45bc28a8f96b49f21ecbd94fa78a1a3e9aaa5c87b2a953e9e28d8fa6b49b3d2c1869042b497198418586ff246e2792951d2a3010d6926433885f0fe1623e441988eb0eb19fcc3a5a4790ce210aa22c70f2889691693e884d3375690e0839a41853204c2d1fc6bb099d68f614c94f1a9e218aa139c42504e54ec643e93b0b477230c4d7862aa763042438686a3276168e614c93bcb46f06842db9440b46b1bd4ab85a3384ee1172d18c29f088a4c3ad17c0d929e967ee21399fab45b1c34c495a2b888663ba389d45b11c21c4ad14c0db33a9689e4d788c32955689618694aab13f16fcc4f5a23835e16aad10c4272ae1687e06d91f2b43b09fc13c825ab43709ec1995a198e3a151ac0fd4ab286651ca425c12110954a76b41905102c622420dac3e50f720eec1dc8287036a4a7443953598f720ee49ac981eb42f08140bf825ab2cb1aeccb25673853e59ca523c3e7148d685637993bcb4270a6ca845a1197f60f5456f5a0f84024fd26d5c1af1b5568362df85c3164d477e21391deb4171e543f95039857640e2132c7a704c94f760fd8603084603849ee5a0987c65d7a261c8810d4216fc2615a07852617ec9a35a058b7e1a9c2615427a84e1872d01c6050526500ad00c68d0f6e56b2235c60908d567fe2e1819f079a54aac37c42d30dd60fe24d87c3307d67f63dc9560b3f721ec30291de82cf059c90e59f9a0a20844913828b01360a74b6d585d8f6e61723c6c86d10c61fd23c1c7830f1a1952b93d727239550ee445943ab3ef31cc1e98c2eb3eb170c58559f38232031414559f18aca1622cf7caed0b863172b14c8872c515cd6c8a9734b3db0c0417e86dd082967ae34687b7095566aecd58facb3d312ac3278506b3cf177430e59e58c3a17742c4446988d2126c3f08654b3c700c423a59e18b862bd2cefc02f0cba19e4b2659dd843a05240bb400f87ea003c17957a78b7a0684bd3979ea49f16d41ea81a1249e5e7acedc71d30c567663db87f4a96307f4a5859bb852617ec315596b8dee180c9de551baf3a26b44b7951ab247663cc9559018d4a22042e09922af9b0a64be65377a6ee05cac7dd8fb320229e403f8a5eb20301f403d8ae0b1f7301454a807916055f1e3e197c6adcb12fcb7296b2afd31254cb9554785466402955c6a12fd14a7e89599bb1ef5437621090db867e5344aa394bc9b630e2c1c0922e9313005c907496d8cd24aaa247c51b091e4352492c6b5326d1dde06386df0601190e2f198fa891f147424790e30afa3f62247c509091e005c3218777124a121433390e4924b439426390da8eef677432c851d0c861ddc01690e321b615ec26490e921c23b2c3e781cd32d51dde49290de8c8714244b6856f1b62588c32190df095a053487087490cee197c2c887cf0aba26244c389c513ce1dda321c50921be438432190e52b4a3b2a6d8c96d0af643a24b6c51d21c5123e28e848f124b15bc8714643839a0534232802d009a12dc2c889250c8618e4249896d11a622c40098171019a020a492c1cd029a00b402685910aba676c4c7448f924a123c01685150a3a142487190dd21be15ec36f814d21d24384836929f0cbe1d240e680ab2c4636c486d84c721ca1f3ccb5d96b0ad136c6232804d0b22004c4c7855c924b123c32486c90a2a147428490e30af615bc76590dd21c2437c87495a5124a132436f8465029a197c3a490e521b64a7c2c886771b61123e28a851d0a12676428e90e3029a1454284857b33ba677c2568ecb21ba438487495a50992141428190e521b6172429a86770b22123cc3d59df8af6053401685150a12437487090e90a0a07342e4987b131e234ccb58174b3bb1424b11448f891e2622cedc8d3116205c406d8082b3b3438c86e96a921bd123e4b3848eb3af0a1413d8097031607baa07c7b9281d48361848703241a4b72ceac1fb084e08cacc1c88b330516c62d8922eafa7221c22297d2a9630a4c2fd92bb29621762182c2fd02360c1296dd2db0f41674e3c78840ae2f12fcb8b42c1924e0a9c3a5814b11e6223c1608344abfb57f44d959d18ca2192c361547d8c4251f2a7dd4fb11bd673e3b3835a87f307ec1fc559d8b1a5aa42c445698e920534ace420f841e15a42f659cd86560b4a0aec1170e7a1254c4484d10a4a618209ac03502b904be097826702695fa62df88812fd1672e226819f11b920ae3b886ef105567262fb84dd26555196084946526d14cae995862a923b244c48e59c782124a1ac23c87f308d671616c82dd0fbd670e40692c0b0db21e4c36431781c21be418b59c1892a6182af0c65d097e5782b73c2d1059e193cb7359bf885647facded897271566ee185907ea123458c185909086e310841b859879116661aa50c8812941612617e80bf30915386a7083a2b3730aec083870f13d650cc099543b87ca1ee43fa530d879e01e414a816f28764c32cdbc5c10c5966d638799b391025974c9059b1910251bcc905435852250d2cd6d9ad1f6166becd7835107aa30a2cd7c3cf07a63172cd6d1810a36471acd5d17d0a36470acd4c86d317a0ef2cd3c6610cba198c8e9551daa3a333437c8da2b34b193c32486beb3475334b28975eb3431ee41dd599f86960edababd49704ad) (ReplayFast.packedGroup 6 0x5966b2c858cb633012c0268466abe70054af95b17b62e39a42888e58b62f187c31192991cd214746eb5b158c2a1e3c9975b138bee4aeabdec86d10c61c9439094438f2a1fc2a18c87b288520c643c842f0dea20c29c4c7af2f791e0ea18899b13521892241c20b2712120c3c1584387ba68ccc2183bb10be6ae2d88c3eb3185635600b801d0186026c0f598d4b61f00cc64947958f2a1e1c32a4d95911a1d825b6d65129992da66ca8b6d0b6a2da26cac5b71b296c3630a95c4b6171d2c32f88250d9e1dfc4f38979124e003a08fc11b023e53bad84c6630a2e208cb498478882b19943f4923e842b085440b9653082a1ddc13085f2b60f0c8442b9450a8235534a0899d4a96b0364a5a5b058e1e642abb1c80b2ec56c0e3db87f0b58307f4d6052ab878e4aaad80c8810e756bfe03481f2b5fb041c9cf5a298522181cd145a558c066952d7dc5610b5525ae0cf81a112d56be6946993eb14b0bacc52954caa7b018ca9e5af78d721acc32a53e791024f9ad7ac0db25016bce3c7888330f16bc630092baacd3221cb345aef99b2096221fc209087d4d4e28286db108d47a614d932104ad184e14f8887088a082c8f4861326a56bb62ac95dcb5d7047c0115ae9a596268ad73c61510916b9614d827f04ae03a407791eab5c71834d70c20b31fd60562b094e90c166052d6fd6510a966522d6ec1fd05264caa9cfc299273d577e26384848003000400581748923577c248455f829a157ad6dc80b108565ae149996ab5b31fec2fc89b913526a02d0ac86d10c61fbab15c3732c560adac85c60134294ee614a807b277262724b5c96b30e958160149604ac8b1a24c855217a42e591297ec42b25f91e0e30b820b271213bc079852a8037006c3c1492580362492c91c01b324504d600d8134b31f006ccc7595d8036657227dc01b09f5203e00d880eb2df006ccb7597b803665eababc01b2ead64ee00d993aa52b006c94a54978036525ac75c01b31d564de00d9936a85f006ca1758f3803663caca7c01b329d62b600d98ac83bb006c0ee580580366012a2bc01b28ad55b600d956caab7006caad555d80365572aa0c01b2a814dfe00d937ea9df006ca7754d38036534a97bc01b25ed49c600d927099b3006c66c52e180364b8299cc01b2671201e00d8806a3db006c8f651eb803647aa8f7c01b23dd008e00d80228cab006c32a5ad788425342d6ad6f506a11d963b285df0ad96b4e28a851b209536ae2779ac887231edc6d583910fe16b463db87970fe16a9e4449aa6a7271e949c9923ab59f1814b2f5a3582961d2cb0048f7857623dab27c6bb0f6e593a618c293186161063259840aa970a4caa55261884a68d22fec5fd24c169d63d39a74836b222c0da59b7852e66dac80c2973201576616c95d8b0f3202cc3c434183460d02aa3c3e32a8d4c1e4459306b33f06c4ccf411d80360472ba5c44d2e9536f66de858ca68f0a4c9a3569d85325a72618c87b186161063289840af8b0a4cbe255ed852e57b2a4ec2ab29394e263049388a4eb49d4cb958238b66608abbbc42d2eed54c62179530abb70aa4aed553390fe54ca91dc28f24755d461e99750b59b198437d5acb891e3d82d64c11711fd518e4409462b58f1854a405ac58bf649f2d61c80b25815266387888129324afad60c5ff29bd6afe105860d27e163fe14d98feb57b00bcacb5abb884a0bac8475ab984f21172a48c29f29216ade151930eb56b1a8c39d5ab3835e022ad58c78f0fe54ebe440870d275e52aad57c8850e8564f6444993cb55b11ec26753e58c364f92d55c5f527c96aa630b819330256a9e35d926eb54b21e437a882cb5470a5403c81d2b46b21e4d1a546189de5182d50c72306656a7e3db94cb035e0a8c19c83ef251607c401a98fcafcb170cbf25a9d87ba64929e2c2eb0e1e4f1439a54db851e5564302894d29b626c40e79a80b467219c4308435346610527dfc48912fe26442a088591f7d654630c9950b53710dcb295a9990fe5c62c8fc4452581001e3a580070ef94b2e00d878f10ce647c9655a97882a104436e96f6b52b2cbc37a8b32887f10fc12d519580624652b30c031029a4656b3084769e174654769da97352a12bc7854ecd8c3a014240ac01b10222054ca747559d9a3b4c3aa8f22b52f3bf4d4ac4b7097a459ad49cf81228a089c7f45a918ac207fa418c60510616a3ec93926eb51b6a3477284b922696a3625984b11de56a2e3318476a8c70a64a3155b3911256cad44c1010a9d62464419890b50f222cc92509f897e427ad42c61513456a0e3dc83bcb50321ec3145a7f886e3922d3ec2a307c669ee443843908b94a8e01592a2b4f3167c13593a8a7371dc43b6939ab4ef219c42248939126021ad3ac6a707966192b99c2972e6569ce42b853eb4e321fca4a5381a70263824b4c65b12d22772d37d3c901b60da450757e388525f8abc8c4292f21689e21b9a26b3630a64cd85a6d879e0f541a85837852e60dad35c2992739608e38a9822b4d32234c9254c1887653029a4c4272691699e208841304ee217c22e56098e2a5822bbdd77b135569961e09a30b0530f0cc1454a1a9422782d31c29b04ae698613f81f0b4bf1a8c9055a5d91021c344de89b13375696e3869710aa231104a885a5980f266e2d2bc3e903e1695606d9370a4c313749305a538f721fc2d28c28310e5))))) (q (q (q (ReplayFast.packedGroup 6 0x2b542448e528b97199cb638dbf04460a1c432862104fa21bc2e5847b0fea07c472d45cb8b1619b45aa926b1ba5162e33396c92d8e2d547328dbf0bea0a1c43792c71c3e162c725967f06da0eec708874b32ce279c49396ef0732172a5aacdc916aa199c732865d04461424921896311a611bc2ba8dbf0bea0a1c43796c72d92372c6fc81790b163864b3f8db307764d3a6e5d6c708de17d415c8dcb0b1938666df814b02ea0d7c1b38e2c9b9736fc4378287077a199cb648e650cba088c284924312c6234c2ba8165044e08a470b8dcb0296391c0ba84b106be36d4b2a8e209b97383cc8a8dca9c2f36fc4378287077a0e04ca0417186ae006497d416582e205cc0a2814b029a0d740b291d91c2d2d563338e650cba088c284924312b6271423784ad2d8e2d547228e471cda592c2fa85852cfe3862736c66d0aea36fc6da96ff1c19391e33396c91cca197411185092486258c4698dbf02964cb40b8835f06c6089c70e99151b99391611185f5302539061b393629c130e64c3a4b558cce5b1c11185f502f2604a2e5d34f1bf115d6b6486671b7e219443785cb0fea15d22e5c1690b962d54b3f86671cca36fc11184ad08f6382470f8e0d0cba052c8ca932d044e08a41b38dcd1c3a64547164e09844611ec25681690b962d54b3f802900d2199c7328509144622b445888cf12c659f40a5835f02e9288e16f8029010e288cad2457582d2172c5aa967f04fa0a1c0348dbf03da00a43338e650512188414195251c3238a40a5835f02ea57e44688e4713da15d4739874b2bcd2d5613e828700d236fc0f6866704461424432862110de6c5c7138b551c8a11ec3fa95251cd9172e6df81690cce219443785cb0fea6c8a2e5c6671cca05a46df8551362e05e416e82230a1212b423d85cb08e6387a2e5c6671cca05a413e828700d236fc0f68551362e05e4025802905ba12b404388a7054e0534232888f044611ecb6585cb1c825a1c2848b551c1202acb388dd2b64709f414380691b7e07b43108e5baa4a3982720c6671b7e088c28488650c4221bc7118b551c8211ec3fa95251cb55b2e6df828704fa05a40f6861f15e559c633685f504fa0a0c30f803d322a096cb3882b69bd338b4b658de8b55718142fc8bc4ab0b48944ac892702965612b65c1cb1b8d56163a596ef0cc64894a7b895f079a56126f0cde1006200ac6d74de19bc200a46dd40078cc60e6400355bf8c42188cadf561d806258744ab46678cce49b4d5555bf8d0a12aa954c591364656fcac346679b7e389495486672d96073c6f256cb90de36fc310866704fa0a1c0f895252ac217d4141861f15b249b412c4667a5525b2c6df827d050e07c433385f50506187c936825915b237546c656cb9b7e09f4432845d08861c12954cdbf0cce219413e96cb25513636144828704fa0a0c6c646678cca199a0cbc035032d596612785328ccf17d432586672cb16c962fc8b92a6ef00c49bb59e9844611ec2fa86210c3e188c26c805100b60084cf45b238b224952d55daab04456c8664785f919296c7e2df85b51ae5161e2a88586b6371dfc31f92b8b62f17d42c3591386ce644ad2fcdb9039a38daca0c66d0ebe56041ab57698d421a945cb56918cba00c4921567d9b665acc708566b8b6e17046b955458032483aa7bd225006258726dfd6c71b7e0e2c2fa8de7a58e16326dfd2d7044617d430f862305620abc96794f69b1b38a46e181cb1bcd362e0e681cf1b692d5673281792bb25aca5a9c70d11024f64942873893c7042438686f513c509a63d2887d34bd088ed8b85f510d6219430f826916a6362c5aa95452cd65a4411188410ed61e3cd8d8d8c8447187cd8b8b53044609a4aa2966b0bf636fa476c44b021e23b4a284dbf867229d45c6807924b236fab35cb531b1617d4b355545acfa2b4aa99d56131da65044d14e5b9cb6172c7364b538bea0a0c5a98d81832659ca5a9c5f52a8909a62fa82832a6609a45a98223362e360438a95ef866e2ed2ad2c04b08cd551613e8283259e5b1c12c426984d217d41419533830e4fc411185f510e20a1c432862104fa187c0f7813d2bee0144ad287429b1f317c2fc8c589443007404f426996a62884d8b85f51b16363c5f687a510fe187c5f4886b2cd25a44a998269083610e45ea9545179e4964aa342699b1617d4435886504d221126c7c86f0b9932de349874296a7187cd8b85fb196e08645a98d8f0bea21ac143827d10de59a42e696911b1a10a42da953303de38dcbb481f0aa67062c1574223ad8e088a4ddc1a12e651f9e3f38b6084476c5c2fa886b10ca09f4141822304b236046c595ef17d61c344408269108117361f7956084d3187cd8b8be916aa362c3b5879d0f1e5a445f685b50f4a6c74a9997152a46173413489bab63b0f445c65b1b852e0f4cb8a55ef84465b241138dd69b176c5c30f8d159b1e2fbc2fc8be8844737942fa82231a2a362c94cc35d259d362e6c5861f362e363c2fa8283253217e4b398be8a5330a0cb398bee9b1f17ec3028d8e9b176c5c30f8d83b06a346a68ac86b10ca21040b2991f2bdd088e111861f0c464a6472c42239cbe6c5c30f85cb1b1632dc1118d8f0dea39a2111c61f362e18846c185f510d62194420876b0f3a1e3c68a8d8d323e2fa4111971507a23162b48db170c3e5a426c0db170c3e188c6c085fb17c9) (q (ReplayFast.packedGroup 6 0xd44b66828315ee0b64310858b10de05e443284b50fe254943118b7500a2398c6fc864d09a2393c2b7848a850707446c6410d8b1612d40bc88650c4221bc1418e650fde370c08695252f5e19bc16d84d5090e119a141c669021b12d46e3858b02f20034432862104fa21bc3f88dc30fa654941a884ad24d60a0c6d9874b08ba0e349638de102190a0e6d6800d096a371c3e983510b1609f4141837f06f236bc12b8db9039e089456e40758e960e64b77807532cd162e0bc828704fa07d225ac17904fa219472a845c882b0dcc967422389b254920bcc17910ca21bc11182b79bfa1fb2111d2c7050e09f4b6381ef02f2188426c8e5a82f34b1c9368705070a0e2cb6380511cc621ac432862104fa0a0c30f862304ae210c30e95451b7a194c2969679241d05c60e6932c821b00346dd92a11b8d038e58597511935003600684510445003600680511cc612d407185712cfe386a071c4b5044600341ae80e31c36376c6d9852b1cca05e408692d71c210436437828705720efc16e9b19021a088cb63800d1bba00a41ae865d097e27cc4b1895b1162271404386ad037a1f1c1f840e386ba1c14435828301c6105c25a835d056e4b5cb64802d082a39940b88e6f1c16371c7258465029a0aa40559b19272a27ca20ac35d24b10ade1ae925910d60a0c0718417096a0d7496b8e65021a088c1ae81711cde37647058dc71c96119401e89f32c5639d44ac8e012402571c16e94e70e8a0e5c1aa417186ba19b415b40e382e212d4b63835d04fa0a0c94c82570a563994b64942125320ba41ae875d1bb2038c92c8dc681c708941ae9b19005a02b4737814d08ca4b5c725865d0a1e27cc25f895912c6598444788bb01c628920b8c4b504465b1c1ae80511cc60a1c310827d1c6a377c71e8465029a376c94c8dcf02e21fa420a92d71c5e38ec71b81ef0a366c320b8c58b2532373cb438e31015a088cb638ddf096a38f46ed8db900521d7c1ae8e6502f20434d8c82dd054e227c47e94e7072e05c22c5c4b51c7a19b41ae886b0506105c15b44b5ad920dbc25a92991b9d12d630f86212d8e12d4b2b852b2d920dbc71a874908ca399432d810d06ba162c70382a90baa23cc4ac92d71c5e27e471d45d58d9e38ea2c5d6c906de0d742c592d71c5d162e29596c906de5a1c71880ad005a399432d835d2d1a162c92c8db88b1714ac7329b1912b2187c31082232d8e12d4b2b96c906de38d40a6846506ba223c1538df9074a0c9415a44b5801a383c1b78ddc8447088c25a8e2d0b1638741b796c88b97241c23b458b8a560d7415884b510de21943f782231c5a0034706858b1c56206c3248e65021a187c31096571c4e1d2423296c90cde387c2e585d50a1248944ac95c71c0a100c916866780420c0a2eac14d0cb604343a484651b4e187c31184ff1c461b34286922512b225744c388f3139a61ec52a8a2b14ae1bec2ea87c934b9172e02886191cc5162e3248e650446014473196c90cde38ac70f858b04aa185c1118dcd1c3e38ac25a8e2d1cca196c086886f10ca1fbc30f8621001a3834b2b8e270e92119431184ff1ede388cb5e86cd12c223bc52c877314ad162e08682230c3e18840068e0d2cae389c25a8e2d0e9211941ae80511cc61874284922512b2571c6f98e04896b088c0068e0d0ebe0d7443782870a5605e415c83bd02e10adeac09682801b00341b196c8801b088c1ae80511cc65b241b3800d1c3a38f46ed8db900521c14732817905ba012c71b9a5f0982021c458896313e615ec717400dad920d9c19e822306ba0a24143827d050621bc22883bb1c5a19b40068e651c5212d46f782b70d0d12d6111835d271a36d40288e630ae2389c2c584b51c41162e1ae866d2b7e0ade00a82b6896b12dc954400d8446014473183671c5a15c47138289050e09f4141800d0b16388425a8e288b17088cc8a8dcd005a19b4006869304460144731883f02d20d74144828710ca188413e828310de188c0f88e290fea1e842bd95250ca2387c25696950956197423b8db51b1601144b182dd2bad12d625a92a88b0329a42da8a6a8aeb0054a594223844614ae1ae870489130054169422386ba3994b6396c906da088c0bc846725ae392c258858112c622c492c83c11bd2288c6e34223ad920db4732835d04464b5c725925903da371a111c3c110de5b241af8e6506ba0144731886504fa1fd422e857b107e49649698db31c2207b6aec89f282cb0c2cb534051ad8e5b240b28051039e3982028d6c90bea188430f81ed0b1a014400c81450cda5ab46df886f050e199c0bc82b9077a088c2848e6503da387cb48896311a600c470e822902ee0d741b199411c1907b6111847b02ca06f43338dbf05120a1c432862104fa0a0c43787f52a4a38a20b2c5751b7e088c143827d16aa5b1c0b28dbb03da11ec3338dbf10ca188443787f52a4a370a0b2c6672d925b1c5aa8dbf044617d4143827d050621bc2c5817905720ef42e580cb044e00b412c8165119648042448ad51b9267a42954dc98cce05e47328dbf1c3e0b6c01b8e3f30ea0e6497d8e1095ab199c2c581791cca36fc5aa96c72d92172c11385f5050609f406582590912387c16d886f050e0ae41de802d02ca232c90096551c2e38fc7048e108913199c6df8223050e2194310827d10de188c23d968f0fea07c4a928ad115ae) (ReplayFast.packedGroup 6 0x390605c97f89c7f1e4471ec883108538ee16a949723da0a2a71bc28104f6096a71ac1cd2b2646544b1800b11625812718c1bb051538be89e84bf1dcd38b614d88a0967b47ac59e4e2b8cba59320f1c1eb03c62962714c1eb1c4f078c1454855874a56d207cca5901f1167609f81370515166e4d689a9132a266c2cd859d10aa09ac2ec4e2583fa1feca2f4e23a5da5722710c8071081387e8f5923c9c3b68341a84e1b818a0a2a70cc15f037520a64148827238d295652a835088cf663c2334e17818a030450a48958f4e225270ac5b30b6e2baa709d5c9333222ca708c76706ad383e44588729c1b1b6c2834dd99bb22a3a705c6cf241938260c683949c0f445c87b88292235381636684630cbe1d2492592469c03202c10b4df9901e154a40ac8150ba929562df8a549be75574011856d01d637becbd84f7019137a61f78de09bcb22344394de191161fc26efd7f5195e16d46544bdd8c0a17e45ee4b318422083401145a78b4e2cc26eed8d92fc137666419a75190d225615d83cb1129375eaae81429ba706b41454dcf8e1e62526e6d9ff0972654a6e5c29700fe546a6e4c87f053201f4d024dc782f6062408e4dc3831a0f7e3cb99792d6e1fca0c2c3df030936fe1a48435308536ee991852c9b731584c1c4db58ac21824ab1495583fa21e421785ff29ba25549d44db3880641426d7c1af03e136b608e83329b4f0c943bb406180c201741454da185024a5c88887210a99367632d91fa9b3705041454d958cc64dea6c6c3672ddd362e4d992c9351521164068439108935b609092b091f3170c43f978f11f267fa6abc0c30515351e3dc97b48fbb1a8c1ea87dc9a4f1ff421399949a3b0424386948c9a2b0a7c104843704ad341e6798cad194a1bcc6584cf3aeca358437c8d7c801b00346ca4cd9801a54f2649c00d1925335e0069b0e97ef0034b224bf3801a63525bac00d35dd2dc6006901696d30034b964b55801a67ca5a3c00d33f12cf60069a1295af0034c244ad5801a673a560c00d331929a600694b88d7b003435e4a59801a61423b0c00d0ec11d66006875894af00349e14a23801a655250ac00d244d27c6006952690e70034b374871801a4b423b3c00d0ecd0f6600683d890df0034a844161801a0582435c00d19b12196006948e8fc7003498247a9801a28523aec00d13e11d1600693148c9b003498e4623801a4aca310c00d0fc5187e006926282af00340ab4159801a05622eac00d10e50a2e006828a8aa700343b0971e8a6f111cc784467b26e1fc2144d92505610a1e006953d094d09f65fb8d14821b197423b40518aa61ea42cf400d9cc2043413e85911cbe043413e8a57095e00340288e630ae215ccb3f8e6b1c2a37943a581790b7a62aa086ce4f050e0434b4a864724d6375a143c2871cca119c52b865d0976043401796c908ee257c4ad89c1138a592c14496950c8e38949e98ddb06e639acadb8e14851339942338a5709761974017847712b62714b258e2112be2704b64810d001a21944378ddb0fda395c3e795b706a20dcc7094287821a188cb208e4e84fb295c243846f0c4209f41439525099e5adc086428784fa295c25781bd050e379432686611cd10a1e143810d03d238943e983931cd50a1e00697fc84fb09f429b810d10ca21bc30f87f10fea0a1ca068a57095e09f429b8e591bf2175492a8e691bae25944ac961a850f0434143886f05124eccb3383ba851321c414483332d0e396230fc27d0a6e003431083eb07ca30b4679853919ae0cdc19a8d290eba2aaa29cc2bb2ee909f600688650c4221bc3118d1d04fa1e5c512427d8c42188c0068d1d050e09f4511886a8a6f295c25780511cc6188430f85390a6e29645348ac115aa5714d86861716aa21ec3a28ad728b626a44da894516d22dd45b887fb167a0a1c310886f07760cf41a49559168d2da614982870c4221bc30f85c31b3a07f4ce58d4707760cf41a495591aad2d566d085c316ed2b5e310861f10f6516c4d489b515ae2dd45b887fb07ba2cf6b608b3c95af0a4c310861f0b8636740fe83dd3396351a56aca57095e2b04143827d14452b060868069001a0144731862106a2341c689887f2dea026455586172d3a2f0c06c8c8c94d3295c257853914b2121c237810d001a18845348ad51582341c04c8aab0eba68fc6944ad594ae12bc086800d00a2398c432862110de2b546898b2d0c2e185414b8bc31a5a07f4a2d89b5339633cc1f2938d0fe92b56086886510de1e5c3f887ed07c24ecc52b8e6b1bf2198c92a924d08e129a652b84af021a0034432862110de187c6b68d2715822dc4534961f12b21e5c4b287f10fda49541f093b31bf12b06143827d2af1296652b800d050e188413e861f0a1e143426e8d6d1a4e29646ce8a692af22dc2534c6210c3e0034693805110ca21bc14b87970fda56cc3499a5b1b352966310861f021a01a4028887f0b865a745b880991581295e9638e4294ab16d46834a2587d61fc2511c18d34ad21ae310862316d11d76086806900a204249cf474595ae170c5f9464d801a014473193751cbe15c4b3f8e6b02f238522eac0511cc6187c31196a48b1707f4d03456989a21a1435f44b58c961afa245c1cd0ad10a0e2da835082f3198c720410d82f23894730810d096a1f4c735410d8b1621bc0bc8865096a1fc4730810d001a))) (q (ReplayFast.packedGroup 6 0x6160d68184908b221c42241b383666172498c931133d45be231916e858b0a9c1625609889e5822c24c60334dd611e3679a4a81670aa40594147889a051a9e0c87d2781610e2fd9a44b07f69b4cfb583db07e5332415c87d105560ee226984693bf118c4ef576b8f865daac1cc29b321101ce16e8072a55b005c9565567aace048a128c50904a14a6e94d91b8b04f473c87781792025462689990992312461cd8590d697e702fc5f95803817e030c50a57fd8b121634306856cacc3598429657f98a5a141cbf5c6090a65288600b8a20afcb07eca6f55dd911e5772afdc37f2bf65ad2bf0c64f003a0b4abe3c61d0bc21622929d2370df9443e8879253224558ce3b085acaa7b54f45b254438b8201fc76d510fa20a3dcc891910f0cc200bc37f89d12c6524963578889124a510abdcc8890fdd05ee0bd81f0af6b0d3c20857ad90ee1dcc3ec57818ca61b74ac085d4aef747bc2d65427a6725422121c243284e16329d1c60127455d96d6d8216ae7363acaae450f8a1e3a142868e908a1f146c2878f1299cb339415d8d408ecb1d942c645df8bbe16229d1c87b27461892b96c87b2ef618aab1ed63d0b6617045af563dac7a2d3ab20dab3035e59040fa522da45a1752618c42718615ca6020837f055d56fe16895bf059d14060628500ae4f0184169571f8d6e1952b86c0e901de008ab82d9e50b195bfe24b84fa9b870fb46e156ef901a5572b71c76b31ed5b3640585d4ad9703c4c3856c9853a03c40a14ca9995216cc2e08b08ad8f63d442156c1b3b61d0aa06c867281906260c4817b0045556e106955a99532c0c2db8ca8ad7b22243c68742ad5b1984c6f86fead4f534cbf5802309f21952b52c5c315c14b8614e92e0ad435ce4c46569d91121d0c38c871b0f2a6852141c28319192056088811329dd1f96444873f0fca20525b6cb6d2f8d32d658285b719694bee38d92fa97bb2f745f185fb1af15a5612e825f006a525ab48c27f019247b25c9c5f70c062e4a209c417041a3844209548d83265d5a9d2c87b274927c6078829d31124fe40a189f129191aa632e96e30d515a3e63585b715f1090e2c685890486178430e4e318fc638c2b22cc492c8a3382b46c03932c5534e0d994d284a718741298588ad0f470c25f917ead0b3bdc7728e9b2e0a3b22b3fc78f323959f6c5783091d7559e603181af095558ee430963aa467005400e9233056559d6323864f30760aca0b0c15702c21622b38c37f0b11407e16e901eacdf0c2c846523f86fa48fa244c2b1055e191c2444f6b9ea20c247b556618a0e17942995657818a65ec28354b9a97262b2788cf111e0d595624e8022ac9b170cb505645857634f2b1ec5b71abd58ae8f5802302ae07c2b0fc6dd05fd586eb0d830d06123d5281fc04d009640fab0dcf8106164212b02d1091eda0c2c83a55f9aa4a517c36155e78dba1752aeac3510b862ca2626caeb0b6e31327acd1371dea12fc8af44a5861a0c247ac44a389461294adfc6472ba956d68238ef505ba457a741ce83061a0c1c83e4e83a1fa0c2c8394e659d06399418584b0ab6701040c682aeab4b154c2c4559398662be41e98c7691ef34f46248d6319c223dc5a747658eca1622ac0c6830f8955764428842aa7b2d9c5a2837116711ef63de9354a2230a1413d81f0a1f3444487c5527951601ec6294e5b81b2396aa8bc16f06a154263708654a9fb030c18154d38aca16aa2b3c5670c3952e601d81f2a96721f43ef46bd8cca20dc35e548f8eb21d842c44df99bf21752a46c11129a5255637a8954a8fb21b443187f082cf059c917545f8d0a651291ec5d50c3e48f2a06c6e132dd060e0c18022a78746e478e84bd22fd4e56b6c963d2b0d39be7378ad6a6f7440c3e89180a6eb5e048e54075a1c246dc88a9057237601d4801529581d24a52205c6dd08154d8ebaa8b7d0b7e2d5a20cc81708314c761dd8a22a62b222ccec530594b203f297dc719331e609a976d22f27f5102e20582fea5a713cc47f45a7852e5f922a2c5a70a8a0a2a968c0d9178d351e4458d4689a711ec26952b39a7e0dc46bd4cd999b212a27d1c1af2ad22964a77440780c20b3a1dfc867080e0efa1ddc867080e0eea7c7cdb518cd3a0e7c78e83097e3e8a21dd2cf305a49ac21d8e74a5533c9c8c384bf23954a663dc83e131214a5e4418a229ca70abc15880151ca5498e302969aa49b4f74621524b8e8a0b527c7cf8f1f3612e4740523d90221952916d47d0f7e1952913c605177d48363d383c72a5d47ee01e970c8f0718043c151d9803668528d0d1c70fa2470a8cace4b1d4e073c793513daa6e5c9a888d2f11cee073c74550fb8c2a14c287cd2f11cf9427e37c951695875404b4247bd8f821ef432a458195861602849d97b0be1405e39387231fbf663cbdc4ee78db61752760d4fd13513adec0199b69ceb192496a4e738ece4772737c409051539b6b7b864924d5169e03185a69cbf397c73691610fa6454a736c7d10faa455a735c29b04ad39a6b3a817689634684b948f0709623c3a732d0931cca427c75b4e65896212cc7604e2fb51a38bc8964e63af5a3dc2730cfb5307a3e5a72fd0ff21f61f3c87c4e5b83f6552a128c2511f49396671f88673121395e05c80f49ca7191c16a4e4f86d60d42725c1d10396404a723ceef03963faa722ced51fbe43e2721c35b0729) (q (ReplayFast.packedGroup 6 0x3b6435c81cd30b106560ca920eb0b35ba47f1584daf7a65ca0c1d7bd3592126427981950305297e54d85c314bd5f0e19b8b18a9434b1c26c530d866e668a240cd230e3a12542a694d309a2046c24080228d174c3434554438bf255549cf89a904da266c9d44159826e05629bec47b29514c36963925d8e0a136281cc43918491cce37a829710fe181491d842f2f864e944d787d110ae1cca814c4392b312b9e8148af7078e2b9a814c3d333d1406e1a885c315c93b8e37b911a9daf67846394ec78652613274cd4a10e6d36ce2fa884499cb625cc904b2795fa01e4547468f96e20aec19f90288d171a2c593868b0d1e2ffc6729b310e0a50ea672cc0515c2170488a468f8d161a3c57e8c87288650841e49a4928fa222c5118c828d1f1a3c345911528426cc458bc88b34a51a3e3459b4719511a2e92e85f5365e1a2cc59868f06a2309c572887f052e18a44d788c3162e0ce4da44b1795ca0a5c613835131661b1461798951e4a627c03d870f368629ea347db2f0d1662cca10925d0bea2c5cd99868f06726cd457b8a5d10fe55444d788c3366e564cd188ac5085203643c5826d34811a3ed978b170d1e1a2cc5994210d8a339457b8af50d4247341b6925120213396d9786c528421a2cc598b1736661a3c1e99b3533d24b1c15782b1066a3c3400a8647334612a258bdb2f367e1a2ed97868b1c3a44543479b3b06a21a3c3538e1d0d8a3c94ccb99468d175084d97868b33f24452345d421365e4974a92868b162e69b41e883c31b666c3c5a0921d0ade15cc19b83d10d8a2df4c2c86a506d60da480d4b178e0a3b7a345db2f2a4a508492e868f0d162d6467282af259e0ac438280150c8e0cdc91a8b17253e1f3ccd182d520722cda672cb590d1e1b145ab86a3258e4b3c894877312e26002345db2f0d1e54941578041258e50842c492cf21f23a6467298530f865d7c345996d0baa115c7414ce58b860abc02092c719c93a66d97868f2a4a0abc02092cf21f2006442f88691d32614cbaf81b9245e65b453483bb1d053a662e19b2f258e508415780410b124b3c87c8ce58d1e3504130819f19ca0cd455d9325261a3b8c76b8e991b163b1a672c2af002a0ac432382d5246a33949be5b4994f60cdc03d91e718296cee19c9b3ab68f1edca108de0b65f5084d97580196b618545a74b27ad425d1488a468fb00269b45ac83d1164d16ae90e91e30b5216ac3478630a4bb508492e5b4188566d049b55b458dea1cdada1c33518296d0642b9aa4836f668c167965105a206dcca24edf9dbe130425e92c7220d3b7e76f92c709763b5ad9fd8b322296ceeca38f16b3f367e4d9d5b3d8e1e624ad9dda6d07a26ccc5ac807d14d56ce606c8da8b66f1dcc8dd5b3587a6549ad99cf2906da49447505745ae8a69b458683d115f967e6d3683390d8a0f445ac8b7d0d4a3c94ccbc2d9066a122482e5801b3f2314a6d9d52531663874d879a6d07860f445a09853245e06e490e975f332e60046d9868b0f3611544324e0f9c1e1b02d98db31079e0f0c57f5b3195c20f146005b2f8e0a1fcad96cb3f0dea2d0ad95cafd17fe0f246415b29911a3922d93c16306b16c8ed8b80fb3633222c72457078d565c1ad8bc2a51116117292ed2c724ba0abad87d52531663874cd199f3b4da0f44cf956f3a58e5bcad85d6610fc56bbe2c485dd0b1958261479608b5bb5ab487791cf1b16404ad69d2ff0a956a866de968ab51b14cc29685e31c1969be2f0828ab4bf10949d2424990f65afa11ec035049208f46495a5b82c236f298bc883259617527ccc64f262e6a82726ce4d1f3208a479c4e4d845608947fa4907920e3932d2bd6350a95692e07083148baf07f42eb4497892e13c432a585184fe61422f0c58d0bc21622d22c2973609092e3cb858c847f092c11f828a98471e5cd544b2386a22c8c1a88c23079a2b92506c359141a29a2d1fd73b079232729bcc03126f1481e80c920721e6362c8e95a1582c6008ad09c5a5099d68361e48d4ab40f219cb235a05b35e2bb2591c3d5164567e661383d315d567de6028caf0d4632b2cfaca610b6e2aaac83cb2f0b6e34a2b45c5890b1a56742ee968a82c7058c0af828ab12b0d44c4a8c270d46342ac4ac6a7320d5f26c4a97c918b61a8462e45e18bc215b2cf9c3c3168167a6d3683c51875676e463992eb3b31a8c5b2574598225d1457059cf8dae1b6c31199a48fdf220c3f756cd910e5b32773c6d71dcd07660b781d89c471b3c711598da5ee66a2cbccca519722c14c808c7cb10b056cc425967b136614c43088672495159e2b3858896470f2c5914f4191166c0a247cf41091e40c27a3dad31e8d658e3018be2b2ab45147d5822520096506a808250a01f6614b1a4fb39f66089480759098c9e19243298dbab1e31f04a0458df8c9e192436056b9ae9a5ae4a1757f1afe236f2b79c0372d6e5bcc04d58d990ce217c3f658d58eee14b225ac65109695da6bb48bf90d4e2e52c56d4570a9962566248d630d463582c48cbeb0d462fb2c46d2c50e896176cfa8cccb0a309e412b4e35897a38d2144c88d051156161b39584937716dc4dd58478bf66b721f6c36536150e461f68390ae6b093cb9a58418a36611ab9bd82f2e6d372e2e08dca9b1700c46c54317885e0c5a0b2c02f02c957ee3299840a4af0104afd4db98526495a4cfc8131b71) (ReplayFast.packedGroup 6 0x1da4a504e839b0a11dc4b188d332da38d4741830d20651da634587690cca4b1c3cb85690d893ac60a5961c95836c5c19d47698ec249b46c2920f002e19a43b486c531be1b04d2499370602222c56047698cd24b1c3b485689d073f9c87e822502e538fe7b690f5061a44223b4c761076a1a2c907801724da361476380190cd24b1c1ca86b3349216243b4888b362e288c56a82f906751d861da807701121a2c3b092c7071e0de476f87f31c7e136473ecb570d462d6271fcfe5220e44a40bc90c08ec30ed403b868b06ba4b1c907926d071e0de400b80251c7e1d84cd28e148ec31a2c1c7947d241e0d7403b83b5258e49b41bc80251c7e006400a832f0772222c21a84550b121fc43b095a10f6e0c9c0dd9a6e9c8b2d8c37a8b669c7f581494f8e3f1c8a16fc0bc8fe71f960c2c79b4e458e96198cabf92a113da12f44b08ee113f239f271fd0c320ce0c2c7ae4b9188ae1752310c6d90dba18821dac68b06ba666c9638393071a0dfc0208edf0566192471f8e45076a2e42737d07b1d620b7480e4b918d160e341ae999b258e0e4c1bf8edf172201dc0448ed50d5613641848b5916ae1a8c83d4e459eee3dec73e8f6d1eba1f3cc604e3f9daa0c343554e359eee39f416e8f4285af4cec1928dbf24660b5a6c2ce831ed63de25c8d99b12ab3714345440b9c7e219cc47434f96ae1bd45ad40778d16170c963807708161dec6c289551c8a0c2418692eb21f202ec01e926b1cda568c324864b064e0e5496a840d069e58a4a8e8f6f1b7a47bc2ce828b053e65a24aac68b00ee102c3bd8d85258e170c2e0838f172254747b7858d0b1218244aa4d858fe6682c1c7907e92ab185c2a884d917c25d546bf89551aed102e03b868b241e49b400b840b334a38d2205d20f002e01dc93690f90ef60c2c975830d1c8a1a2c20598df1c29102e03b926d241e43e43bd830d1c8a0c2c975868b002e385435992c700ee49b433490f90ef60c34722830b25d61a2c1c78b910b6e194c6dd8d8480ef4b1c2e185c101121a2c1ae8393071a0dfc020920f05663b5432486ab06120c347a08077076b064c80c40779cfa3dec7b680771eb90cbe192843508ae115420595b130660cbc2ea83b51cdd42ee0b1835a80ef01dcb814f6fb1ba1bd46c94d89817603f26c2c88b086a1fc497f87b71ede361437a8d88a0ff3914935830d21f14066b7b833530593d06758907b20ea41fc8338077318d3b5687a90ff1daa397cc6090ba8d5754dc77091090d5644aa771cdb104453b6636292c71daf19a42b44e35a1f21dec186830b1c8a4bac70ac4350605315e5b986f736193136a6685ab0c6215cc99785ae9723110c34547819d2a0c1c74d477ba32a54fa355d8bb0e96430a319c7b7030515c63c086330ef506562c4818311161d820c1d5451b790226345818331663b5c0ca857115ee02243ce944f33de1bdca9b4089830615c457b81951dae62c4c59868b06ba2be437a944f33de1804a9b876b2a622b140c986ab0faa66f4797901901122bceacf81728d5754dc8938ee1224a3f9c34d857b1c6a44222b8c19503063b5cbd798b30d16170c5c88c770d561bd4a2799ef15e615c48ca4b91af5e62cc3ce944f33de2bccca88b9695e71bdc301996b01c24f9c386870f1356318c60f897d092a212c418c4db0a411aae14b85c3032a060c76b98b30d1631dc37a944f33de6bc4c858ee11356215c0e689d31fce20c42b8c193172d06560c18ed731661a2c3558af717221f4c2b8879d032a67bc37b91c68ae32bdc3e98ed72f5e62cc57c86f5238e2be4cd286650d7e65bc34293290b52545413f85510ae215e4579967312aa2b125c8c1831dae62cc3458b91032a3b8ccf74b9183061aac76b8af90dea446a4abc669266d1aae34981831dae62cc34585c3052e1aac0e881cf12ae0654cf786f71d4e1cdc0c989e1172e26c430192ba92af31dc37a8ed88d57170c0c18ed731661a2c3558957032b1e7430a819530251aae63b86f50d552a16c97928526d1255ecf786f70d5525063ce88ad8c2a110c42446ab9dc207340ca8fe683071a2c6e2868b0d56060c70a8b9118991aae57a87970b6e3d020c1c6930d16060c40d988f0f6e6c5462b86f70e6e27844d886ab115a630c4ab48adb37a180c29b8ac48d570a5c2db92bb0c062a12125d9311589060e0c186ab095a1a4c12587c70d160d74b8881252bae3c7404488ad12820f6ab88c6ab1e3a255c0e899bd15da180457c41838d261a2cc2c8b9115f211ec37a84d10306121c57792870e1a040413397112d9218145624b91849607440e78b910d156166125868b33d2616457c942b18462b12c2cc1d1039e2e42aebc1cf03a21a2c76cc1951d4d2e460ca8e9e84971a2c6e2868b049638545c88c4db3c22bc25c8c5c133c23132542d68f0a6e2e424abca8914ba2a0437b82970b6e1cdc54289e10f6e26c4c479af11519092e345824b12ae67e409280dd1ee26a1c07d495788f6142435c84ad0d160d74c4b8ed9220661644ab802b2c3a258c00595d68497092c34599f9312e3b8c57a59f998ae1edc88d988f2e0d092e35c847b33f1060e2688e5d03062b143cb824b0c2a18242c48af915e615444aa4957a206255cc2c59f989a21a2ccf482b324d60054cfc99eb332d67e615292a69e833d0463359e994ba16dc54299e18f6e665e3cb8de0b12f)))) (q (q (ReplayFast.packedGroup 6 0x60c03b82890b02549419b81b685130a240c1807706721a2c1a68581316654942b9975f09622234c928eb1094a4bca17cc2f925e512c63458289258e0d3476f81830b0262cc258857300ee638c355c339111a0cdcc9287770a5a46722c0d2c7051213622b9ce351cf20b7c16c8f4c89630d746c28e351cde0e3c1bc830b0d5512061e48d44876b16242c685a330fd0d36144818329425494144818300ee5d7c345926b0c965bac963833931ea0d348fd80fb2bee6444b9a81931c850d3634594a131665bac06592c706720d34b3d9969017a14a430a888d06721d0c93795911df20ec475898b6876329945688b5129ea2d6a1a6c6170326163217fc3251c2a36fc17f97e105f90be61e58b368513483c00a807705120a3619b9400851301dc39f8741241e006400b999b24da19a496381830d160a34a9286b109a2523c32a82f905121d94d5086e085131cfcccd92c70e82483c00c926d071e0e043ce828935720eda144c6690d62523c32a95811c7e3b9c4098289282a3b3217cd5250d624c8c6dd8fa52b890a3603b920f002e666c9368669258e060c345975f051a0be4baf873f0d2616242b0834d32861b0cafc8685050a3b4ccbf83332ff2141c7d288f6869b16342c4873f0e82523c35884d1090219542d185a510e21d74d46992530fd0be6ccd8669258e0be436182cb09a10cbe32987bb247a0c0a165c73f0e82523c2c486550b461b74438428d80ee1d04ccd926d0cd2060c19c868b071e0e041658d8507620a2422e9a67051a09e413d95f90e7a0cbc3ce834d0796298c59d8b43076a2b321a6ca5d158a2be4d178aee865f4cc49798f80859701dc345818305960be63a0920f002e49b496386b10d0a21ccb3a95011da66504d46988685971d0439f8759070219a432a86dd10e20cdc121da332b41088e05e8e0c83071a2c3cb807711121fcc3f886bb0f661edc963920f24da666c00b801903066a847d2963c81130b5431882d1065608fcb3d40778446090c345879700ee4b1c77140778d16088c3ce87970596090c03b8089065e0be41c796eb069912961e585bf166d0d3662681d1039e1dec87c830d1d350be604480770d16088c3cb832f0f3a0b2c12191e3258e0e3cad196eb09aa0054a928eb1059e659c2d585610f020cd413f82790962095c73e82f885970e4c111c24301121a2c3f989710ae616041ca92c706920d341a582232ebe2dccbf897fd2b8a1bdcada95370ef64cc2111c5730d1625c42c0839506960d3496382430fe601dc2c682cb0446649414f97fd0c2e218ca6699a332da0cac5358865048212945b2951d3145088e165858112e215cc12187f300ee088ca6699a3066a29ac3b087d30faa397ca9b996d061242da535d96d07611d865c08b7d15ba50ac53543b183a2073c3bd8e9506123a6a111d2c70fe6088a165c58112e21a2c963858d0bea0e542b983b106960d2412187f300ee630c9879a31110e182c30a833b01f60a3413b827b05920b2c19683250baa1d8440382ad0046032426d8ad9094b1f5472f84a52a6d2b665fa933116fa4f7c53545818ae6090c3f9868b258e0dfc58b457392e2090c03b80890d162b64963857318ae0e5496387f30b121634afd98852b4e1604c92829f2ffa185c68a820910c2217c01e9709017639b419383d908d9315e1ca85892c52569a2b9c24301122b6403b87f3065e22044b8868b00820acc2b981930b0131363c08eae8b030cbc2c085c307922f446a586f5085e56d22c0c7812a6e56d456e842f170115ce3f9884931864c3cb0b85f50ae609e42d68c57361a3b5c2c04ad9811201dc12187f3065e25c434591e315b20e5496384d52a4a3ac42d595a7189a385421e4c4da58e478c76a443da61e09dc21e4ad9a3c6022403b82430fe60cbc4b8868b258e0dfc02084d50566064ca928eb10c8e16ac3188c4d0ae61584c4d878115b268cca9b933122b5385619296e692e3090c3f98971258e38547414ed7a0c647d2741c97100ee090c3458089258e1fcc221832f1d063ac43c0953720c62d6479784bb1e0d3b563c0953709622d62758c5c10b860f246a04e838486528271fc5d517ee1f1270ad75f044525c612187f30d164b1c1c68379088610d42208b170b121fcc8f184d52a4a534c2b0845708aa25c400e821700c12c5e917822292e30b54962924a85f31dec56c82f88f031bd43c04243a58e090c76b86c48f036cb41e58b80865f0cbc2e183c91a910cbe5be83cb167d0be63bd99bd14d60f2c53142438d161e5c1978243241e0064ccd86690d166924a3e83950c66222cd8b87f114460cecc9b82f915a918ce4459b1708ba686c19d432f8d161e5c58b934a8487090c963868b071a0e3c44587f10f6618ca121c68b0f02483c00b8e150f021b7c34583790f020cbc1dc838f3492483c00c8015071a4b1c2c69931088610d422a82432f8e56840dd832705150cbe197868a8f031a2c1c78669071a4b1c3c099371bc11e06a3e9a490dc264c422197048ed30e3cd248379036a4d2a000c00101051d860e881cf0f0243e21dac109296901de76a96eb1daa1da43b083b500ee0224345835d258e0e0476f8e3f1d061e5c73e8fe512e23ac48604e83a58e38fc77095a3004a3b7c1ae8e8309a93b8632e8661224d3b563b483b500ee1fcc9638edf1daa2d645ab858d2a6e1bdc37a98009dab) (q (ReplayFast.packedGroup 6 0x19a496384d10d0a090c35f920f002a1a2c25599eb032a3782121d2c709a21a1403b926d253619a4ccd80750e821cfc121978504972c1429684f1291e287a121c6bb0e7e1d0496384d10d0a483c00b80150cd2666c93684ad00ee01d4255930d04865e1457042438e5a4a6c03a824321f268fc76d9123220a01e4c20910f20f20cbc9914243961a2bfc1e59114811332ec1ea8b0480ef4b1c34580770cd2022436298df326e665a0cac6690f0e36c43ca838f23c6188456092f70c65022634580890f2e483c00c8017333649b403a819533c25a2c7d28cb4832b666c34580890f2e51f40ca99e10d150226334856900ef01d4345872d0e821cfc03b96a12e86633c35b86b124da483cccd8025291e195404483373346054ed1f8b0d07962bfa044c6c92d421344256974306ba638cc5394151b763b9c2d1858907020e3c044953f2212447c7f390c302a65872044d6ad20ea43d47f08f6d117242f203bc6bb35a232a203ad2c7011201dc345807505fe090c3f982cb0d16022416b82438d1601d417f808900ee49b43b484b080eb02243e3807500ee1a2c12187f30f22092c17c838f15820d3c18c875c85f30224121868b05af682c935424b851a3b6c8909123206e441433c97070a125b92121c0890f8e01d403b868b222a49b4121920f333619a41c78379004a69241dc824b095a383a125c6e104960be47808ea11e523b3c16b958485f30be48278ff3318a435a17cc35d0cc20b5c4f2896312860f6c1eb81cb1f8e0e647ed424b85f20b647808ea11e52092c76742f9a09e3f1c830902f0497198496642438816090cccd82f922aa3edc8ca9013044a092a17cc2f92a850b5e28484432e0d0a267da9153060e42b20f6c0e101ba29b2052d6cf2df223f406e970e81130a2403a80770d164b1c04480a503da0bfc25884a50fee0e3c1c6837908762bd457b913d07621bdc350876083db0b5c092868b00ee0a2404480a5258e0d3423991cb1e4e461c0f6905e88e701dc14492c701121a2c05282d7024a0d341a7985707630b5c34580770512022405292c700ea1104c6184d909510d3e2a184b10d6a69341a784730d5e0c6425f83b10eee3e9a1a6cedb2242448cbff9105206e012c2a1971685af1a2c03b82890112029403a833b06320b5c17f84b1094a1fdc1c68441088610ec57a8a5d158a50ac57c42d780ee4b1c16b868b0eba1ad403a8443088252841a64761a30a40448e6958521d91d76954875c8d6b1ad41a78473097e1aba3aed1cb1e4e461c7db905f0cba0ec406e96f88d6b150c1a79a4d08e601ccb6788fd12c21abc37b89e48d5f3e5c186913288e73a2c1868eee876357644f2434f9f6a0c348a942f9a1f20c3472342d79db64484bff91052de240da052c28d05fe12943fb82df07620292146c28d31690226963828900ea01dc345926b0c8e4454044847309b2615c14680a531860b5c17c834f071a5e12044c2890d5e022403b96eb258e615cc348c52869b615c25440898d5e01d419d807724d64454323803d01964b1c144868b051a0b5c05282f906f25d04220844308aa0224917996919b202f4786884b069e0f541a646af85125282355c8631b59160603191ef1c310be617c82df1d7a0c2477742f9a15a0c248a9428d85f20a3475644a998a22bac6298c550e662e2a239c4d930ae31445758c53052e0cd4c618c1b18aa511439997db18910a2603a8ed88487090c144830d1e4e0b6482f42899dde0b6482142439d160b647a541838e520a2203ac68b00ea37140c18075111201dc345873f08e64b1c121447385fe12c49a5838f3492288a121c0750d16249435786bb0306222403b920f3336005488a82431e1612a43db87f10c420b2e1c784b084874a6c35d8243094a0b2c16c843b15d5090e49286530d6a1abc35d8dbb169e1aac87c4183a4da255403ac0770d164b1c121807503060bfc25284b1071e0e341bc87f7087613642398e6525da478a239c7f715d62d6416f913d07633ed418590ac85f30b6c16c8f24851b0b7c16c905c830701d412192c70e5a01dc345828d0762060c16584a509620b641c7838d08762bdc575913d1cc20c2c84c84bf2159060e39692c70762060c73092a9061a62bc19b84352b41060e19c888d066e6494ad08dbf05f2060c57542f98ae60be41e483d51a810ec676d9121220a12fc1d8443ba5e2392c0e5830b1fa50ec6bff8edb206e44847b9910505ba677a03ac68b24d6191c03a8339111a0cdcc92967b05a50a3612194a0814b472c16f8f2680eb090ca50868b00ee445405296eb01964b1c1ae828d071a0de403a428db1ea5574146967d27850a36b1d8339111a649422e926f04f20d341d883bd079a0f5461a40a5807a0ce421d9b290149090e9078015051a01dc963926d253619a43a083390d16090c361868510e63c2c19b9675094a12c43ad8435088614b429985e32589090e03b92c724da4a6cccd868b095a445412182cb094a0b64258838f06f211cc2c086e1a30e4654c13458186164292239cf9721f211ca258c4b10b0242bc18391548b030c34185908889633d5c7db83091f0912967938e8b06163af2165d02320be0c2c7a542438d624b1c268920f002e666c334873f0e821a2c19b83012b4236fc30f978104860e04165434d9ad235fc55d94f517c10a260908332830730d41e68c5280ef) (ReplayFast.packedGroup 6 0x162426881eb0122025cb53902f1c3213c42b58654a05f559c2a945678a5a159a812cfaf201208948a445dfa3124a6cd6e45678ace18742ef9426a0470fb475a50199e62145c7964ffd8a2e14347fe45659e0e3bec28a8e80848b00842b2977a807703ec01d8244a02718542c64f459cfe0b747a24ff39dd608947434fe5840a096a7f0c7fd34bd2e26214841d171126066038bfd180630244c08c0c9fb716dc6964fd388be11848b24f739ee60d423ded4090f7a55d27d3d4d91f4e364a6c1cd83306a17dc6994ea1af763a827e3c6010c062e627dbd1590f9e45727dad02d1d960b748724fa7a9b2180c5fd4f77a5be39aa7b9c5b515553dbe8a9867920853db6c0194ee9b8f09ec1428dc703e13dae43e887917f5119ec9b87f50d66119a060c0c131593d76334968693c721e44f145a787a6169a21ec43908790fb618483ec89371efc24d4195886e51c208cc11903293d5e21c962886631b641984b47803a2d1a498c03112610b061b382c09e9b0a449d5449188c212427a5c45f27353d0e436940c9d6f1b64bc046bd90761af2712c5c11d6d373643f8dcc8bff17fc7124f418b7a440279bc0bd26a53c961b39a349e1b1c2438588f29e0317ec6374ee38e523b7e70784991c312b7613f828515b93b6e20f8c029db3525c12e4ed7992a18145ce4ed59d8e17520c0c1910302008a769cdf1301d08ae11599549d9f036c603440f881e1752766da57030530965c38bff08463092345c2970d153af606c8c889d630374538433186624d7a757c49510952dee2fb8b7a9d5b025c754c091004534ae0178d2a9d43133c26c805b26653a56c348e9530d53a6e3019a1e9d2b1f4c3ea91c49d074dec8be435382c60d4a5b6c07928812156c1e94cd10aa2db273ed78d0b51126e24d85a89cf3081c0644d138b6a344a737d45711fd39963cd82589ca316f43d281a11ca21682730c1cd15e508ae1159a929c976214bf84e47848e08ec3f14e43844a3eb2680c6790cba340271ac29f2d29386608d854c9c2b16fc2e08b649c1f008c08d92d29c0316d4694422b845208ac79d4dff8f4e16d40d385a11bfe6a62579caf3010d378642b93bc9b7701e49274db1955616645304d69a0b6471416e8f1e9aaf0a7cbab4d55993a3fa48a5836721913516149862c9a8331dc3028b96996b32d41b78367219532d67ed83651fd52c6e2da85c316351f6e43f87da962f5b343058b16993b315c7ec8c8386de43a262bc36306ca402a452c8a52c4d31362db942497eb0a0413d825696e7615c5b984bb09823bf25b9d17d097a3c6a5accd7f085a2f825a8c70f13792cde43f887b1102368a08dc11b35d52c8e8e29181097e3c7a40ad8890542050c40a81ee962f2184d3b4ae7852a696256ec0c923dd2b6622f846522ed2b56c4682d2956b2cdc03c8ab494bf218452f4acd8d461cda560d7e917c92aee351927894d7082c2f64a65889e664a531c0db025d297e433886d24592976a8091e30305092603c82488db71b6c93d4245848a03e23b4c7690dfd296e1688745101a296a3dec6470c9e1944b5a87bc94b70b4416784070e8a007400f8e00943f108c2178d5493cb08ec9904667886a660a207c6dd081e199c56a4971910a5b1a4aac2992969250e4038842851b02fc6ab4077851a01dc1a883cb1905249607980ed23d523de52c93be9173056c534415382a65cc2091c01f0246058a444c7190e3647621a6c40f069907b60f68b8d01b22a02432cba3084e327a3fbd131227e14348a447bb85326a023cad2172c411e1eaf392d48f0359d4253477b8d9e57c23b4d23708e91d86142969085b33aa416f82d920491d7613d993b04b11b86cd79a0516520f445b246b59efa420418591368d5f21fcb5f468b85320a4c52d46338846356a310c42f084a2f5a239c47333e62c8a2b4c6f90ffa4e8a044c089180d158e2fa964c8a871814d9244a98f121e6432a43b58b1216941da44a5a8be1954cb7963288e72b9c591443b8cc2494c23b440b8ac616221ebc6a519990ee66078c130de6301a1d8c51522190e061e58b38869f568421a9234869b1b7440c432f98a21bd462a42f98e8a5c9a16bc2a3111a1172165c1af299a651416a428d982230041e38bfe8497127403341b78d0a33620cac2fb066501de1e883c3193901d603a95b303e501d634580771b8a092c0ca807700ea1a2c1468ae1181e304444081b7180a1a84cdb91211e4a26a4b9d98fb1b7e630c19a8c0318262ff4cd1870f302e302a146c24b032a01dc03a828d258e06dc17c82d7065e3c94c7d833505950cbe35299f685f33b6c8909105097e67da16bcb0b07aa3332125c0770d16371403a81b72d41065634580771b8a065419c807700ea0cdc0db98fb1db6092c14692c7059759447868b0307aa32ba125d8fb15c229e414b8c1117fa5d24083939c836f01dca50419580ee1a2c6e2807500ee5a84a2798a70672297cc6797430d16223419b9925036e03ec2b980db175e170c5634077832a092c362807705961a2c17c82d730990be60ca824b00ee0b2c19d950105af1a14c66424b80ee01d40ca833904950b2e165999b2f090b2e03a8ae11606445478b82d920ae4b1cca48f0a849763ec78b424399665d249dd93c0832b666c03b97850cd24b1c268868504861afc3458075032a5ef403b926d2536666c445824a832b))) (q (ReplayFast.packedGroup 6 0x6a3c38e82e9174263cc209461f935e27540468a6f053221fc35193c10c3e4c4c5d3876b1752691c9c8513da6122e741e8887f011a29bc14c862b135e27544d48945110e106c21c913d17422eb435193c10c3e1cec9898ba70ed621645d4986530f22e8c5d598d329a22e7a89ec87f227944fe43f860114de44f614c862b135e230c893c45122430cdc5cd810703a704cc06bc06900e903468908a6f0c0221ec14c862b135e275437989ad126e235c514990b0e6e216442b87090d265cb43b5865b17062b345d799831a8e2b1c5cf91f700f20f240cf80d701a2074cbd283a307420b044f395b6a2431bcc300912114de0a6420d940310ae68e2890c08d158e0a5c19c8bad066a4482892cbad067229ba891c7fb10f60234cc18a6f08360a6441793a12aa94486d828b9aa23f154490e510f811a0ce4cbc48ed900623b2884c8812f61441e2e182972702075a882c2a51bad4406256808d014243fe02d8ddca1fb1b742ea50f99f4a090e0468339197632e45828243180d3b56a718ed485e71b3c17950f588a268c2876c29703aa235c4d686293502220463a50d7879e54aa37dc65f125624b449389cd0c8a279c37d90c18d2a1de285ed92732521c94c028721215f1ae4c9150ada3e204ba852c0a300e9427e2ea83a916e142661b396faa0ff0c9417f9234a0f3186c12f50638032007c04f449f87d2028a1d6c49f0b5d0b461d682d0a0bb0a4406d822e87735c1c1dc4781a4661e02298d2ff0a614106b37915e9fd756d42b5830b203e42326fcc08d06722b846088c031802304c5c18bfd181e302443e87a70ffa07ec0cf96088dab37e48c991731ff2436484e84630daa0fd47924159811a05627d9cef7227212fc8b049c78c362122042c085138e589276dc87f1db51b7636e83009e03475c9808ad6844f089ca9a8fb2844f3fac7c2822722a13b6e4408ccc9d432164bb34e4581762f22344c0f103770a749fc825681ff1a2407f406380c606ea049c3a701260a2a3b3d51d1b261bd46c84641811a0ce484f808d0672391231acc871962325c1b88c9e869b1d9c1a685d48acb08947ce42c78c8218d438141a98cf20b1a0bdc1a902f50ede1db98f126a9143e28785649c97451c82082dd1dd537fe7808b969aef4cd4a5940c59aee1a8c6ba40c3818a030cd2844eb815a13aa612d76917162f843518bde97131b3c6f945e9b5a62972206c6a31bfd0a866128b891db62e0a061c5e90a0902667ab97648127030c206963f364d0236725813d1c9602341508099030e024c6f197569c9702640c392911d4207ca5e9c36722c1026604c813d17a53806cd38df99bf2464432f918e9bf3196432d91929bef3fe41b791929be7197c381923724492f4e5e980749ac72034d424bd381320fa49674a1596e6562478548158f1e6b9a3dec7bd0c0237e23ded2271a3508462288074822738041a84099a0ba02641428111022653bc09c93448133205450a905d05422f4c0d68dd303e208440c6809901260a8422e833510c21ef49854bd3902a0264049905d142a4b1c150925916f25adc159818d1b860e542c486470c9607c4c42835b322e06bc8f587651c9658546ee8fa51d2a358a432c865143e2f8c2128bd290cb21946584a15a0c60a8440a813905160cd404992c71be6285492c8df7069e47ac221977933ca03226f9c2a102720a2c0d488a1142a0cd4049808d258e37dc1a78df30b1141d61eb99aa9be70acc3258df297f70db4ae643d787ae2fea831c27f20ba0a84abb925927f10f5ecfb97f307ad41868e290a7238643941f69146a0bb0fa492c881484cb2e6c5c18ba3175e09945cf45018bca1402827d2cb1c7940de43088672d125202819d3fb0666060cbf7456db5de15b280fd01f1d653d0e33196929d6f47aca7781f09d431144d724df98c062f2a6abc18d25ad344eab192ff0606204c2f54bfb98225fcc60248718df2692a42ad57b03e50846108955a8c6717ec636461f935a26bc4fb89d532321f622a9c72f2f15102e46b899527fe5aecbcf41eb8c0a304a006c00d12da3a82006c6330b1216340068337111a114422c8d130c3e0fbc1f1855333e2102c2b09351035e55a499c8091012e1d0c01184cb17e62964a658d571e8607ac30e4553a0661ac439f948f2b0219544388df91dce204ca0985530996686230fc00d1a26223419b8bfb32ca0fc4bb587c30c3e2152689c6b726812fee006888d0e0a40ca319c88533221886c7998f48aa7154cbe5856c8bbf497c1d499848acf1a3425542ad9a260d42006c72d066e0fa4006856703266aa42c6840b0c1a0ab435886b70caa1b2414f844104320fa41f5835d095a49b41b98d1530a22fd412b8ad70e7a14047d28e19314e177a156c4410326223426c84cf0e864ab402d871931ca49141568d568acf0e242b345a38c4218cc5fd45678ace1adc358888d001a11444a1858d0b12102c2b086550c3a49b42c494151dce168cb5b84d08acf00341f4888d31ea13642679a8f1d421d0c228955d255a4abc38c97f90769003644690330ace064cd548441053e16342c4873f0c1a00342a997fd2bee2fd22b3c88d20661adc35884510e7e0e24446894307ba0fac2c6948f2b02195475b8ee724da159a819c4d9099e016cb60502f90f618b27a2cc0d0bf2304a345c68b2d3d3866b0d98a28ad73d147c441ebb5de) (q (ReplayFast.packedGroup 6 0x56f45cf8721175e0f94cfe4721852e2e0c36b87192f3a2e8c4d688d72b7a2e7c6e584870e4253345d447198e322ebc5c183d510fe1b5c14b862d135a27dc3918bad0d4652cc42c98a88e471c645d7887f0dae0a5c31689af11862e0c1ea833914de01e4a5f94408e432e0c1ea887f0dae0a5c98997010d4601e48924719a5961c6238dd6b700e91c6600d88830dae17543db8ba91706288c5cf83c90f1e64742fa8719135a2654bef938902d2154496385888e331b5c14b86268daf006c2e185b70b822ebc5d48ba311064b2c3db85d48d031d2c0a58e6884e309bc135827129d9187e0d085bb29c917be5cf83c9170517ae083870f277114d60d085bb3191144e19a8a6e891f0f94cd1431da3ce2e6a0d1c4872999006e00d8baf03462e8c2df831d175a1c745d3833914de006c5d781a3174621fcb5f841380fa2e0a18ec01b175e068c5d1870710da62744f08985063a29bc2478ac7230a5e4c2099368891f0c74537801b175e1c1c0d18ba3313a2784462807b052a4ee492d81070bd50c7600d8baf0e0e068c5d1989d13b61a840468ac712062e0c03f83d505cd02ce084925b1f7e22f200dc1a3174602cc563808d14de0a6418e85f5091e2eb438e87190e3e1c6c5d38b9b00362ec443d98231fbe2ea43f0994e80371c6c38c886900366472247c86d0a265584247451381660fbc563448f81662b1c18e8707011a29bc14c8bb132162e9466581a317461e34a3e86930d0262a4cc785b3133e2ea218ec0b3158e023453781a317461c1c18e8bad2cbe1a945c1431d81662b1c18e8bb107de1cfc44444139752121ca65431d81662b1c0468a6f0e3a2e9c084871f17360a640d18ba30e0e21ecc339823090e6acc5d441a383462eb418e92fb175d068e39681a3063b0c742478ba7011a29bc084829922ba104c09841a3975e0c7424781a3174d123e43693910a690c760598ac6834702cc563808d14de04245d688810e0e068c2fa831d0d261cec9d789e10196261429f84db0a2624645d2431d811a405c19d41a381662b1c5c18881011a29bc14c87072576597ca2c8693202e2e6a059c48f175e1b5c5d6831d14de068c059431da24e44fa0d1c7210e4a2ebc431918903462ea42e0992317461ae4c0240b3975a2ebc14b870722a6465453791891752187c5d2847b01661c9c3919017331e1a4cba9831d2cbd02ce14b8bad175e454c8ca8a6f23122ea430f8ba510d221b45cd80b3271617d4a998ccb133e158473e40b391020a5c3838a29144e26a44d789b50bde4a4c46189d50e7602ccab95153a27e454a36bc48f175e0ce438e92fb22a5123e2e186d7175a1c742478ba68daf170c14b8707313e2e8c8ca8a6f324226bc36b88c3082652aa8cac2970e0e0ce48938bad175e2e0c2e186a33151464644093c7278114d65d485350e3a1ca45d691910f4a16d436b8a6f011a2b1cba489ad170627dc35183d5296546465d7922b14de02348938ac6a31316dc0d146d7a30a0a545d3872917361c745d6887d0dae5d228c2cac7174e1ca45cd871d175a21f4383886d0532627c5d19391175216d4be686d7a8b22e0a209c2990196042420985c30dae2b1a209c29922ba496c43f870729ae46142098ac6a30b032c8ac916584ca2e9236bc87f10d2218c383886d0b6a2ea497194cb0fc215842438bab2cb617dc6658ba508f64f3487d86d731c94576084870710da22f4461897f135e1504be69749090e16d456394cb1751456626d9414a2a706f45378ba702120a643838ba30b8201ecb5f925b10fe21ec45e88c3175e2ec44bf89af0f1e607429f8627174a03ec28980a31d0d44fe5c18339175a22043838ba3336e1a94b2e512786722eb444082970e0e21b48938ba9034216dcbce89af13aa1cec34998ed0f1a2ec41e0990b2fae2e9489ec069289d449e43191272d6e0254ad1992aa24f0ce45d6861f174a513c0ae941b0d262e9c2439287021e22d619a8b9a8c3f2204383886d32162ec4c7698150d262eac39d93bb3625068e14b88810e0e28a45139921312626a44d789b5252625fc46189d50e7619642f780b317361ca45d396bf29ae4da4a5580710a2a02b4b1288b501cd02ce32c8297089e041c4f592bf348204cc02586790d9e009c055807b0d5a270c900888f0166539c0d188dc8bdf26bc461807928b2496c2f5cb9b0e522e9a247c33914de21fcb5f841380f22e0a18ec86910c617d4ce98cca84cb2e0c43f87c7011a0a8c53782990bd62eb4446831d1762180489f862b08ba26b44d489af066e0f041f183e9126e27dc94988c3173609945cf8b9d305264e408387a717522e9c09997ad092a01a434984d6863b17ac5d6888d05464c2418e85f50bee2eac2098337091d104e18e85f7175617ac5d6808d14de0a6443f936f07c62ea4d5b85b5082618b2247cb9b173a02345378299170621fc5cf8a5b0576123c5d485b528da60a2247cb9f173a142404680fb0fc21584ab18ba106aa0cfc24745eb811a29bc14c8b830d4603445d89309063a2e742fa85f707a22eac989880b175215849b798152ac617bc2f585ab173e21b414092ff23f20ccc5cd431d863a2e0a209c9af118602345378299224d0c769848b9d07a221fc0468a6f053218ac4d49293135a24dc443913d356e0f8c5cf9a751746187c5d683371736041cc14993905762ea45d3831d073e) (ReplayFast.packedGroup 6 0x6c5d783ef00ea370c92c401b803613145d1401b9706022c18e8ac7011a29bc00d81d317620a6413280d1174a2ea42098bad27622e9c24a854d29a6675c08d4413835e185423d888705460234d5785290d6e12949be84f92cf653ac7d141d381160c74563808d14de006c0e9888d01a20a641328ba9174a06bc19b874317361adc2528107133e04cc5d588c3135e55520e9cb83063a2b1c045808d14de2eb414c93b101a22e9c5d498d332362e7c48d8b9a8117022c5d4831d158e035c06883ef175d03462da80d082fb06bc034998a81170c7456381af00d2662c0348075063a2b1c0f3818d08262e8c0be8bad01162ebc0d787e100d2023413288f7174a513c23d86b7001a4df43d0417d81162ebc2098ba3063a2b1c034808d14de074cab4817d174e144c243936912fe275c9e08b828a27104c5d181d3063a2b1c0349569344615dc268417d863a2b1c0c5817d00363b7c8b241d3863a0a8c563408b88262e8c18e8ac7035e0234537808b03a61edccc08487176253a45d38bab0a262eb49b4897f135235c2289c4130e462e8a209c31d158e02342098a6e898b16fc068439189ba4f620e9c7b700364c5a068c31d158e0234537829901a22eb40e98bb1205e26a44d7929311860e44262831d158e02345378b9b020e2e7c5c182bb327204cc5d3807d1746348c1679056898b034419b8bac87230c74563808d14de0a640e98bb1205e26bc46180d1175a0f8c89041d381a22eb418e8ac7011a29bc14c801b110a0e4415183e308ba0cdc5cd8107098a2ebcbe689af1186074a262c885144620dc3924391863a2b1c9848b9f170603445d68885063a2b1c0468a6f00362e741e18391175e5f344d689f7196e6a621c8c31d158e0a8c5c18b9f173a0f0c442801b07de660c19b84391736296c3478ba081a30e4440d80d1175e0c74563808d14de0a64bce89af13aa28a45138b83159a1a8cc5487d704ca4c24384870b0cbe49243b78b9c872303445d7831d158e02345378bb107222e743b98b830d461f5a1c8c35d176203445d7831d158e023453782992f3a26bc4ea8a29144e2e0c56686a30fae62a4377876d1e1a232c0c681732005034618e8ac7011a29bc14c979d135225144d788c3098a2e7c4d689370036660c20d80d1261210e45ce8ba129a22eacb6687b71752612c1e18b8281a30c74563808d14de0a64bce89a9128a26bc46184c5173e11344d689951762144c3d187b717524e24a128551090e03445d087fd0721034618e8ac7011a03445d2897f14de14d43fd8bab0be6136c27793d9174d14d6440801b13721c3c3868b9b29fe2e9a289cbb1063a2b1c44583ef011a29bc14c979d135225144d788c3098a2e7c4d68995003617543fc839124be2eac66591230ed669221c8c31d158e02345d880d1174a222ccc182a3089a266c4408ba108920e445d487af284a26e4243870f0e1a2e6c5d3884b09b613bc5d58ccb341d131618e8ac7011a29bc14c801b035a0f9c9ab833d098a0a8ccc1888b0836288c3fc83bb174211241fe837b04da522a262c7b9063a2b1c1f39560863b2e0c38c8bad0a6a2ec443d82970036144c5d7831d098a29bc0688079174a15045d3812111fe478426d8bab19961fec995826d273d150638c8bad0a6a2ec443d829702121c34b5f925b273e16dc45e8ccb175225fc2b087b70a82121c2d444c5866a0c762898baf098a2e8c38c8bad0a6a2ec414b8b9b0e1e642c5d2831d0d2650ec5cf85ef033e1c9c89e97d68e4f2e6c5c18513175e0c74349872714de50ec5cf82bb0e322eb429a8bb1052e1c3cc858ba5098a2e8c00d85b717525fa4a278ba7027a4564bba47278e322eb414b8079337250ec5cf431d8e322eb45cd870f17060a5c3938a6f00f26c04463831c8e4f1c645d6829717361c3c2898baf170613145d1801b31526c042db89d717524a4c24797e9173e4e645d3451397061c645d682970b861a8c2898b9b0e431c3cc54451397061c845cf97b70a251c8629a8bb10e322eb45c186a3052e170c1ea84c5174621ec3908069140e2ea48c881b90f8649a45d347218a6a2ec438c8bad1706170c39089ad13ee1f743b98b9d07ba01d2390c719175a648428944c58e322eb42628b83320222d2262ca6f00f614d45d8887b0e322eb4cdb89af13aa230c4d6896f0b822e0c35294af0e6e50e426289f902061bcc6954719867229bc5c180790e4214d45d882710e322e8a138c87b286209c4aaf47198e322ebc391c01b32791c8629a8bb110f61c645d7872317520f04b278ba3336e26bc461833914de01ec14b87208e470ce45378535176221ec14b85b70c5a26bc4618b8300f21c8619b831c8c3f0684390887b0b860a5c31689ad132a5e7c4fb88d70b321e9430f9701262626ec3ff952f00e2196c486814d13911c862e1807907aa5f5a38cc33914de2e0c29a8bb110f6170c14b862d135e230c03c83d5297e5f5a29ac29717061c645d1807f0e420ce45378535175e21fc1ea97492e7e1b5e4d7826f27ad14d6390888500361e3c29a8ba90f6e64acc7585d48a6b006c39086d70e322e0c3c78725173e1c8c5d182970a6a235446b8935135a189c2fa88451742612c5ce83eb088659a4c758e588e4b4a5cc758d468e471c845c1801b079e0f245ce8b9f253263ac94b472197061c645d186d7052e2eb4bce89ad11ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d2459f82eb2a9a62940d8894b16d62454279887116c513de43b83cb011a0cd437a86a309ee2c54567870f0e6a27844ec89b113a618146dc87d3106513de37a808d066a0f041508b13159230c4cd18b1a88270f4404683392e8a2c4459782a1164909ce0e2808d066a0504047809506722b8c57b8af515c22be4209827308e613dc1508ae889ef023457c8af7066a2b8c19c8af515c209cc572877308361bd40a08139011e0254598843705162b140dc8af1052618142da97c08827023419c8af515c61c3c57083c108ba217c43182a115d22cc420b82e90eee6b2457794732526275c9b542a18dea21f438784250ffa104a139c6f5088210d45628ad515d107161e08141038a0f541e983cd0b8609cc1509259066a0ce42d18c431832300c27b8c468b47023419c8dbf02a630f460b8c3909ef1bd4167c29736790a86c619039261d09ce0e285c307a60f541e082730542630cd188b86854309cc0e283d307aa023409e8335028204e4047809500d20ce415087fd10ee0b3c2d19745307e13dc60a45a390ee1ff41ea833506722e845ca801b170a13de37a870f08274f143e6882c859f106c2129745291a2e0a150c08d0672564c5cc949708820a2c76c9757033217d40b490ec84e707141ea83c104e6630c2e182a10846109c60942a1867207141ea83c104e6630c88483cd027a0cd40a08139011e025415082cf33460f341ea808d0672054c3998c38859f668c61e42a187e60f341ea83c1054231d461e8c1318d630840d893dd0f4a1c3c0118c5f2e4a31c4cbd8def09ee1824b0f85f08543112c1ea87fd0542303c5fe8c0b0e1e4e4a150c7fd03f60f543998c1d2476486ca284273811a04f40e283d5066a0f4c60a8339307e5d14147901b288a1ccc370937d2b250716046813d066a050409c80950672168c10c82cf07e60714ba2835134da60fc5b482a102de307c38782732b2665ac5cd427390361bd42248fec838b0b3c2d18219066a0f0419c98c3038a31cc60f8c1118ee1c3c37a88791a8209ca0e2c3c13186168c16783f3051e04f419a81410272023c04a8339079224842098d4b19a233bc0d882eb0e1e65ac6c984f31b3251cc49189b1173a0714bce441386720254047808d0272050409e83c1066a168c16798c3079224841f9828f0826054c64081b10e1e1d84c8580888ec3023419a813d1902054c16783f30b460f04047809509e63304087887903f6112c1e094db067a4e3c9178cc488270f2414783c10dea104c56a8cdc88271d841f981b108251d8637a887904323e9c48e93f301c233a2209c6f507e613cc209876095ab0baccfd492187e633346768da31a92108caa682eb0362252c48a892110e251cc6c884f31b2d0b3e19c82cf307e31cc1e48ba8859f168c04683c1028204e40478095059e0d442399a6d188a2cc4145819903722b54d3d959295ab05bc147808d00d25ebc0ea88d7135a36e2167c5a3051e086404683350782630c16783970792054c60f8c770dea1c3c6a093bc859f0f04c6185a3011a0cd404796b7174a2b541678153187634ec37a842f086a457c16d904695ab168c1e08335318636fc5d28ca30dea2e9c387828f0ec318149de44f3860a13ca0d8c021333e06c4738954110c22b52279c0231c1e13cc3b099a88b47023409e833507820ce42d18b9f34da0f245d48ba302a636fc6514ba99ab236fc6a44ba3866a168c0a0813d07822e7cd3683c9174e630c5d2808f012a1bd43878ba917a2110476c85f517452ea619a85a3027a0f045cf9a6d1b7e2e845eb4ba799be36fc66e4ba59ab636fc6a54ba3852e4ef25cfc33918e6311460f8b970e1e68c40ca8c77052e642c30b8c5c8b4704f419a83c1011e0ce42d18c73183e30445cb870f346231dc43c891d0bea38d42208297321617e4cd792e118dd168e09e8141011e0254d3685a3173e006a2d1c3c134da630c19a813d02822e7c2d1491d8e1e1bd413945a387e6023419c8bf9176e168cd088f6b05d61ff437a8311a78a0b6c188891d1b9d2e8604a808f027a05045cfd4972a212e7614795ba97374df462e482d8ffa21f4a3a89d7140a1cd43e8882c958f0a5cd1646558caa4bdc08c42d190ce21843a282d094df21841d48e1094b7222c1f29a5294530b5c19d4a278f225ce24e4c10712df21fc2df807d286d00ee142803b01f200cca09424782b602346eb82472db52436010801705ee36b21d2c373074a394a47bc225003522de1e0807482e708a40b948b583d24d520acc1591da50f863dc87ee849f093c0ac972081430f84cd0409f813e02340504889a58e14a23eec1cd097a4dda0f1c1e325591e8609c8d9a81cf02ac48588b7139a4bd4073842733391c9e0199741144204ec52b45b1aebe59442d84723853a0254047975688db5d242e19808848b11b412296548e332184d2346b786724292347c07b150117be2f795f706b117ce406977c8bdf399412f45eba066212a285c50b1ffa3fd42888fee8b533f5c2868fd48a832744d5e453f84ba081c0c04535ab2e2744cce44e5829a00a433b8965130e3c34479962f0abe1394085853e8a271a8c5ff44f986a22bf46488c8718f217ac54744c5852203649d644a5886a085a209c70d0e1e33aa18ec87b0c024d72132c25f044e006a0e9c03731f9003619c800c81a304f466b408b96f201d200dc31d158e) (q (ReplayFast.packedGroup 6 0x5ed2375c4631fa51b7600b8b468ad319843b44483853a4a521ecc87b35b1083e2128568836f2b840468a788237082c3069449288e13bc2418d7d10ce217c4348a6b041e21ec6d585510ac2046c55c8d6f0a9e0a6424381b7053647945ab41b79ade1544a1f81b705160f6493880ed16ae488c2cc85790fda35ea08dc27b287e046a32ac5d9133a5522328c2930c060384bdf92ba8c9b09b49e44635830e36ba318c28d060117c636b950e8aaf01e4a5f950e89ff155c64341ed83da006c7678a788183141406084fe8b5b0bac21186c6894b110425245a5854a014c0468dd532be5d3496386493615168e09988c73601159e3c986b90fe51596abe9a408aaf2a9406c8bbc8a930134adc958c8a8f14548d2451d8c02658a27bc7fb0bf24e9202fd3fb0306017c81944f389e64b3c1bf8389071a0e4c70492af00e913ce0c992ce895718d465744738fce18045bd4417882e68345c0441787aa0f2c5a143b190020d0c69c437b805e5b5218fc229062300c40bb92c924850bb696a94fd04ad0a8614d8e6b2a3e3ab496f42898536096c12f92df017208140198ea882330a2414d8a47011a07c40f9878d0fe64b9c04b91eb0676222c3fa864d0f6a0464cc74289811a0a6c14487e903e207cc04b91eb0d66291c31886b906761e1432a428985120a8435986b90536291c9d982ed011a0a6c04880972c5637a43d9865506750bb604b8091292e0a6c71342a187de4442144c3ef03e509962fb8d8e817f02fc19886dd0c45091e2a383310a91090e443809482c70dec12341538e92124207fc6630efd0256152845c811f15947fc405380a6023c1ee9258811f023402996b7258e133c09e81410272023c04a925907d6058c07f9743092a48446fe82b30b1219242d2828b2cae14b487c40ff80a6484492c816304860a2402983eb066a5adc96384cf2ca2114422d813d028204e404a83390e46099400d933d02a603fc159864b1c7e178cad242899bb6014a121c0531bb64b1c09e805302c64a6c92c83eb2d6e133c24a82430a5a4844b5b92c7099e050409c808f012a16240b085a50621058e0468053012a0acc32592111bfa4b1c0a0813902c605842f08e3082c75adc96384cf00a6114409e92111bfa050409c808f012a16240b085a500460a3470c41538a5a3e9464c8c7d0576301a072c22b0035014e963813d02a63dc409e815331c6014c14496b7095a03940b18d852c0a49645bc96c308be3b84017835d253e11d44ac895f124e2704150907d218640ec7f380ab21320bb416042a188be0c2c83d901d20ce0a9c33c874b054223ca0b1c163066a0d3a150c6eb0efd058e0a980e521ee0c3488d40e5827a054cb5b84ad01ca058c0568153066a1ddc8864163b1c604940b140e5b1c604940728163863e440a072c0ab20ed014e0a9808d027a050409c808f012a5adc09284ad00a65a340b180e505420ec40539a148763638c8818f71063f3b8469a42a1882636120b1c08d027a014cb46815331c6023cb5b852d02c60a84d64878d2b8a4452150cded0955058e04a808f011a04e40a081630046014cb46813d05125adcbaf849505422b74d09831f05ee599cb389234863f050409c90bb0c963752150c28b16620a84baf856707790a8685d95a70ca21d8c2d684aa80a7054c09e81410272023c04a805301ca0a840298153027a023c04a8f71223604e40a080e5221a1b342099667258e5ca487b911d22063f8c18688251be503960639a1480a704f40a9805331c6104cb3392d706fe446cc718f71063e14742b7911680a704f40a98413095a0494b5b8289223640d48858f71223241dc32c82a70cf21184029830b01561b3c1d880e51c4651fc70988b311760fcc4b288f312c6495c92a85571fc6678c8898e070ade440a209c37924b10ec6017802d22063f8c1bf92d6863f446c7b890f7223a3f8cb1691128623386c01142a1a2360ec47b84289812a09ce19a934d2811054eb5b83c102a609a66e29258838b64c461741538782054c0d8d8c324b1054e0e2808d066a0f040a0808f012a0ce4139815316fa2c7c5868b810e1e06c45a58b3104d211cc5a084350576117442f841705d20c7c94989d7140109a6046833916fa0cd458f8b0d170206c43998b4a836321e437a84250ffa0bac1884153811a09cc0e2813d066a0f040a08139011e0254b5b833907a20f2c0a98b7f16862ccc6df81b10b462ddc134844115be2d3443e8b0f0b6a0a4c9ee919116ce13cc5b74269961e2c845a682eb0d4616d41348b6f28e64a4c4eb93c084d30c141444153811a09cc0e2833506720a84ba2815315f62c2c6df844f0e1e2c042d187fd04d10a860468141078217c422e886310be21dc13983cb038a0cd404780950672104c5898b3f0e1e1bd435182a10e6a2cd44eb8b31082e4a4c174877728e66b2459d44138be209cc27b842f084a1ccc04681c5027a0cd40a0808f012a104ca468ace89ef09cc0e283350e66104c5d084f68e6736fc92c45f190ee09cc1e8808d038a0cd40a08139011e025419c85f1166210d421b828b2e8a11cc5888b2f352a2b2c0dc870f0d461cd44f089b135aa36e22f8c41b011a09cc0e283350672104c22084f702a62c0457d8b0b08961ff438785a304d309a458445a3866a0f04cd144f78796023409e83350782050409c808f012a0ce427b8b1d15b6) (ReplayFast.packedGroup 6 0x192496a824d1d2e5b3c25f88fd00e6258437b96b28223083483f838b0712402c412830d0cbe0dcc1ae81e31e6a3f0c736926d24d60a9c18c8fdd0c924b541268e97097e044403941e387160e2480588250cbe0d740f1828705c31dfc9b289f2850f0e2c1c4900b06ba078c0159b09041a209432f828724da49ac80a864925aa0fcc3bf89e713da249c4b096d92f124034ad78ffe850f0e2418681e30716402c412865f06ba1dfc4f689612d623cf20f1c30d041a0e2414381e32d6e49b473b41e387123a9479f813d03c649ac1269696850f083483f838b0712402c412830d06ba0a1c73b8f33006e19e4170801d17e6014c04f42e18556117c32f877f13ce27b44798deb12c21bb40028478850f08341c4926b017619241818e9f049b39b41938389027a60b410496731c52093466b420d87120e1410683091fd108361c48fd08223117c32f86f70dce5acc4ac895f11e6270486040eb9dca0c2475a40c59d4e3b447988d8b1e0d02e615280670172031496392cf056249640a18647309e3be2062cdfd01720314033809908a20cd4046833907d60f741b983d70d2e01fc78d90612466657a05cc339017103162288335011a031409e8286818b0ce405c88ed00cd02e636283eb0e09019e228833502220b841f5833508a202e49638111075649ac32480f101d604f417083dd2b7e37f404c83390d8a392c20a85290c2a4b1c05c833508a237f408883ab01d603c4935864901320b841ee95bf06721b1409e8e4b1ad20dcc7da803d1cda04dc1ae886507e6594cb68820d352e1fe4011827f00ce128c2c786c520c24e540628c25085e52c46be44158a4e141c424894a8757635470c42e1a59e1e32088cdfd258e07dc04c8335011a0ce458182e107ca1c8205cc099066a023419c80b9160632949638dfd03ee0b841ee83e5259e1c1483a40b9867202e4679845108b60cd46fe88431eae587c70c8451067202e46798dfd1092116c4218643066a3d5cb0f92c7013204f4967926d07d60f74adf8e4b0612428c85390970a1a5f2205cc09908a2116c19a82a5011a0ce40888017003a0084ba691052e1a296405c80bd075637f4157920f082a56d41f59a9710ca6b6c2538423234e353c6a884dd1a99129e61291c2822302641e08335054a023419c8111258e37f49088407094e1054967926d24d600f42ce83dd0c9247bc07e83ab0a06247410c90591e220b7490344a7854a0cd42288111011a101c4ce8e18880f1f8ccaf43ab8756101a088c451066a0444253803d01f9129e04693f9050f657c9198e1882230a0413f8451066a0a94437820515ae044470c8335027a4b3cb8683dd2b7e617a088c219011a4b1c6fe921132e206ec20a89d681330a9419c81110fee21743c0926b007a191c3248287130230146258c51013203f493d8c4904161bdcc188c4e81330ce4088898118a2301442e878124d6191c253801f054a0a1c96783eb026e0234cb887f71bfa114422d96c901320cbc438498190ba04443c0926d011a65c4476d2c716e51e06046811110ba65c419a87810fee37f4963921108a2116c15281bb02864fe4c27864713020ac242ec7f702224b1c2288335054a023442e88ed0b4a3754caf86492466140c7d28e19180d23b6963899d1e163864602485d8fee0444963845108b60cd4152808d067204dc09e8415259e49b4935803d1df20fac1ee86470c961cac6028c1b189631446298c3515d656fc43e819f10ba019c14581f9292e65ec5988b8b189e30fc147842311d921766298c350f4e306c38a844f180a09fc8f79a970f8a30fc2ea82eb0ff22174a3947f782224b1c2288335054a023400b801d00425d34157920f05664414b8683730c8e03ac05c80bd050e6a5c77c8c051716312461f84230fed04469638053317204424ebd00921ce45fc6c591c68223014c963925d054a014c0a1811127f2484422881bb066a26746fe92c708b626061f583dd06e6104470c801b1bf208ac4219adb0bea6a344c0499d9cda48d40a193f906e60444cf649678c2a1c8a4a5d3d510c91a5e04686971619247ebca891e92734b2c490c78f1c79240eba489ad13ee170c43f91690f4e6714a90484f8a6e31da34bc08d067204940db8b0b160e2bec57f93c113ae14e6949893514110b866538cad18f6325c1e4819f021e0aec29c927708c6247c4918903126e261417182e107460e74aa7942d0d2e213c3a782ab2b1a526c4b386cd11e924766b08d5d19c234f4b228d5f021e49dc49c954e918f484404a48b3860e006a438cc4b15d662cc5634721811a5a84390483383f24c0a416cacd1402306a15bc705056d1c860468339160632b463d83d7052e1c82400cdfd10911fa6b5087b719511f9e3828e550fdd1f3638783228f6b21f4d5a478da46a38623b4c807108d151e2b7914e8a2346942888547237915f60a5874b2ced151e8d2850d0a8e45f22adc36f02961d2c8fe4547a34a151c2bd856f238a15f48d9865f200e46dc2ad8f1b005216448a3959b06ba0e1474a848a8b2305341b795c12bd5156e284857d200e15bc8d9814d236e588c256857b238a014c26491970b22156c4f395eb2e5e451a3b1c5090c82023419c95188a8f151c7d645eb824217aa3b0c66f1eb90576029815c8e6b21b453747339bfa022a02ec05d33991c8e21c99c2875b1efc1d6420d841a))) (q (ReplayFast.packedGroup 6 0xfcc0fd9b0924d608cc32488e311be4b5449b88a3210a013c3174563800a5acc4af89c112c6234c4ac892706e60d7403390e70ac641b4c16907f1cda04942f1902c8c774b1c05d85092d6625744e6895912f20d741c58373070a001402a80730916380410c914b238e08a48e08527235252ec855982d20fe39b4092905b0bc70c64b7c448b8a1214b42458ff30062117cb5984bf12b2258c49388bb094e3e04864914b0556052c0bc90990bc60fcc97f8e192b924212253c95f1382258c4698959124e08947d880671ec5122e7219146858720943a5877f13ce0b0c4f442278f9e122a05dc38b23020dcc86a80050d7e1bec114838b00e60dcc1c480bb044e46348c7808f20aa149cd6f916b0cee41fc36a42278d7e1bec05d800504520e2c0398e010a122094113918b1f36414c2939171094e41fc84d42278df6209400282ab0e960e2c0398e010a120d7437586370c76089a375c6bf0df62094002874b01760e1439080050df608a41c580731c021424375852722f51bae002814b06ba1fdc38184630dd66b7c82547f78d9a425483f904a8e070aac38140bba2fe0014114838b00e63804284838506ba20943fb918b1f36149c8b884a7213602ec935864906060fcc50847f7904a1d2c0a582ab0452142433c872122f6149c8b684630d9a1c0eb00842324910b0e49389cd2132108c16146fb870a44c235fc005070a1c0a345c6a318a91a0e86882251ed1179633994748bc703340358012882310441ae88230d0243147b08507861a006a004c2ab32261a043a5800900521dfc7838efb1e0a27041f686cd1d6a191433c907f1d55089e37d877f213227a421189cd257101ce11386690d0a01cc1c585070bc5104601684108bc7089c342866907d61afa2b1c82506120fb45c490d4844f19a493582268a0f11ec00644a39dde3ca44128f26844f4b1c1134411805200c4740422787120e2c1b98385000a015433485e509460fac19c869307821344ca199d10d861a0c6f283dd07d2095c7858227179a2f84568850711f1089e12b83390ac6089ca92951535ce206419b8410844f089c2f185f5156a4c943d3868a8ac762cc5758c3518a6089c3d385628bc73bbc1128e8a882359d420844a387d6128a12bc29f04ad128e362852d0a66128c33486bf08b621cc2f1937d25891e36ce589fd2f1d128e2f2838506e6128a3c0d0e91dee44e48ab814b039a5872327c65f0cc644da251c411094614b22f2c989050219a402a85e50ca659842a684d13049179633485330a5a179414098ad2b526a3431196610c9e1b0cce7838b00191c867c98703844a44c2376c8250cbe6c6a36fc4c90c7e37ca34bc225005a052c3a583f5256e05da24fc3ed0ab645ca033c66302961d2cb07405587d216a402a80370566192496396b707160e2434b849f2e9a4404033959d30c11a5e1f486438b525adc96384ce8bc3163c2f045a9806e016ccb8851180a6026a02ac3e900a90eae3a5922880ab015409e96f30145015601b82b30c924b1c1d585110b52014c1f4809b255a015402b84590516190c69196608c870fa422c8037258e0acc32483ab0a2216a4029809b00ae0154145931b255a0cec77196608b53127c1ee8c97180a01a41e08339195a0fac19a83d7195e31ec17385391201144601b92c72d6e12b487f809e87570eac02980370566192496383e908b24ab498d8c930a223b1c76f96608b3b052c9bc4511870a38621d5d2c7070a127c19a83aa8a1b3bdc7728d8b1d91142e7a19a8a8a0f400453940858972013404244338cb610ca05cc459254e02e2219c82705c1093673a926a80e70fac3614005800a0e24804400587160e24805835d049a20940398433000a132632f877f26ca27e2002c00507123cea251d2ff0eee6614561443387124b1c7f84415ac6a661497f407387160e24805837309910016af1926d000a00f41c583892016093441280730cbe0dcc1ae84a3082a14442d482ab0e96141c05d91fb24d603f419c864904324b541f994b70866304c5218ccf12a21b94b6945078e96209432f835d0a0e3fbc7e6909507ea003caed89cb13ce4304c7445078a1a0fb47e7441589461054002838b0712402c126882500e60dcc1ae859d0a16140c283450b9f923f3c2858fcc8b3b00f41b9926b1c8232f4324931125a9128e1c5838535ce128a285c74b104a197c44c96068a0f0e241b98fd88a07209432f86cf333a272c007c979124e003a253c3f51c15128e28480050712128c803807307160e24805824d104a0dcc1ae84a709931d2c7ec44a78cbe1c0c4e789c11486290492487790d32304a251c6cd1ff5003e3a5800e882b105400295e30a5110561c2838b000a0e2412680732bc6212480588250a1632f2163c03d31b5001605e838b0712402c126882500e6197c1b9835d082a142429385251fb21d2c1f6877f13ce27a44e682c70e0618dc7e890051fe26c240028dea882b0dcc1c282a7049a0e2c1c4900b1fb20fb47e842a78dbe403c96a428780b6132404f424d870a0e247f4420db2b623ca0f1c6c30223003435f407387120e147f4820d07160e24805865f06e60d741868825258e41fc0398fc51e723f54736926d24d61d2c18c8ff70c924b541268e9d2d9e227447d4073841a41fc186838b0712402c32f837302221d2c79a8fc31cda49b493583191fba) (q (ReplayFast.packedGroup 6 0x131c4c38f211e4e16547874111870a01540758ef5071612b4002837307123cac11492c7018903ae963838b00aa0e140758ef70cbe05243a58db7095a0aac002837307120d741e08ee50a1a5a1422f8d9502f20b1c3e3895912c6257c4ad828f103e3e7c4c388d313820ffc3498669140e561c776893102e63acc36788f30ce204420b9c055070a05241c58ef70e960014772803106ba6c24778804f24da10c473f850f09d63ba2075c14900aa00141ae84a701d605ca153c4310a1e01cc77d4173904a197c1138e8681d70d7400284ad094e05243a58825058e05cc0278055070a0a9c10c8229087603ac2b783ed1d7d03ae0758f02858f00c428540eb88763ad4075855b058e3bea153c4a7095a05240028d8b2bc60026412865f0292013c02a8005070a0dcc1ae83ed1d6a49b41538008894f01541c58f1e887700f46c444018a360c42113c02d044a1a020b9c4ad02e64b1c1c5805506e61d54002814902960d747008227104a3c24018847726f2256421396fc844f0e2c02a83730eaa00140a4814b009e0d741138f091e4600c423b937912b225744938987139a0d1cb0583f50846172476296072c6a3c52113c38b00aa0dcc3aa8149000a0d741f6877f142227b41f989611b2a3bfc75a962d049a3a020b9c38b00aa0dcc3aa84ad000a0d749638227104a05ca113c0050292052c02a838b06ba3c243309379044a49b474941738cbe1dfc4f689611b2a3bfcb16926d1d01052602a83731d960dcc0a4804f095a588c87084bd21a905269638148800300a446888af000105260a480050052145c0b98373071643a40278385218a49b411382251ec1078e33480432bbd0526002802906e60e2c87485170cbe05cc3348055070a0d74237847712be26640a4840108761a1486581cd0b8e1f1c0f1443b8052197c23b895912ca11bc86392552b1640ac31c98ab0f8e134499f440186ba00141b9838b21d2145c014865f21c21f741b9838b21d2001428b865f08ee0d7420084a682930dcc1c2814921920dcc1c590e9000a145c1ae88250b6a4d9a0a4c373000a05cc0a4843b044a49b47b2443b86e60e1486544318bba58d2200d26d02e5052600280290a2e05cc3498373071643a41c2835d0782432c32f937902924ddc23b896311a648844a9882526ce142c3d295490c7e1d1c4c98991128e27d4a59843b06121004218451786e643bc1b98517258e436228bc373071643a4331800500aa0dcc7688173070a0d743ee926d0d05089e412865f1ec26b2c186853500e641ac20a90d282e70e2c1b98385000a0154113835d21d205cc28b92c721a9145e2f190c90cbe438c28b859c82e743cc8688ed121e243bc41387cf039a15c49ad8172844f0dcc1c590e900aa00141ae85e50b2243648798ed10ade196c01490eb044e43ba2c8c373071643a41c2800500aa179486a90c91d9643842b7859121bd17961b9838b21d20154002838506ba178c87390c921ca438441298d68bc7439425f8eca8b3b20949b3803133c6257c4e080ff0e8e25744e686ed0612258c46999dd12a608a49bb974930b610c21ffc74b01fe2074abf8877124e36343d38179033e362c147909903f6019c22f80af1de656dc2ce81db07fe23542f295c6815f362c0bc828f124e42640fd8d8d0e96052c155803108be280c2ce83ff0d9e23cc023878d0ce65d2a023c047015e223a2cec7a7089a067c0a582ab0062117c4a4894d128e24dc4fb8275137e18bcbc7810b0ce61cbc365831b0e2d158e0fd957127e6477c5059999008e09d2283c1cd005215f2245d5ff213108ce493909880e70c3436680ad25722744b8e404f809e01cc119805509b108ce23d804f8716122c119804f070a0e248c0914b238e578c7d8980d0a0d122e9638385046644c4002859d0052158c245865b0466013c1b9835d104a1a0486a459d846601549638efc8ac74b1c119917e891708cc039848b258e463a245c23300e6015424592c71e09122e00280290cbe013c039838506e60d748a390e5104a1a02119c04f00e614240028373046648944b188d3136643941b980050466013c284922512c6234c4d9835d00e60e2ccd3805509163b443ee90ee8917122c0028233009e1424912896311a626cc4ae89cd12be2704039838b334e11bc02a838506e60d7441286ed0efe15c4186863f359a1cb435186a11ec63b2c2b189c7065d122e0028233009e1424912896311a626cc1ae80730716669c02a838506e63b243ee90ca846701cc1c599a7000a11bc027805506e60d748748b230b3902ee18483f5016a0bca027c0730a120154002838506e60e2c1ae8219258e380405d848b009e08cc591916123a6678c114895912ba47444bc89cd0a4e46bca5d85e3216d08ce02783c106ba0e2c1b98385000a015403992c70176122c0658e0104321424912895f12ba27044e68233219e43cc376830920de178ec1683351cd908ce912895f1382258c4698959124e052c3a58d8d2132019cabf94f701fe457c7798877051e073441197192c1a6752027c35d07160dcc1c2800500aa4b1c05d8509009e3bac78f8ecb1e3a2094912874b1e85013e1ae838b06e60e14002805500e64b1c05d848b1c02142431d80052d66257c4e08959124e258c25f80cb0062117c10c838506e60d742b19149219238cc0a5817921321d2cabf828f037e) (ReplayFast.packedGroup 6 0x482416288f5014e5dca062cf4700e6412a05dc00101060e2c9638e0102920014004804f07120d741e088250e9600a40a582ab0d0215f43bf82e11c9a06fc4f389e91ba2249c4e68d8d21320fdc21180bb1f2a10c47c884630d9a63a447987311e1a19d433c96308177261c3a582ab08ca61ecac385c92c6a3e4436698e911e61cc47868679298902d6184830d1eb5020e041838b258e4602057d2c72325020e00280090292052c1c5835d08de020c8e781cd097a4cb4b0e8e0124da66b2041c0090716020c25e91ba81070e2c002804f02920024000835d0cc200a40a59379265a11dc10c8229044a07344ac91c91f7225e401e843b216202ecc6d91ac800300240028149029601541c2838b06ba00048b192c7227219840418fb302e2455a041c385071600048b192c722720154002837306ba020c9368f8d0a361e02041c38b070a00049639139001212f48ab400186ba0e14002814900120004963864f010644c43a580290296146c4fc84c929ee0c444ac895f103e249c4e08d8d213255fc057845f097e01bcca999992a51020e1c291488087158c84c4001870a00047c595e3070a00047c58e3902921d2c00280090052052c155804f00aa0d7489b864f08be010c8af8f5905c227cc6c58179315621dc4ac8219038e06fc3e48927087642643a9908f03f6158c0238607257a1b443398f4a80870e14000926d1f15000605a8669018a08640028009005205240a582ab009e0e141ae8f81007a010c0418485098e000489d812502ea118402680f71196029c4474083801205240028385226205e425e914280870e140048005039a450a000c6690052052c0218485098e12b40ba8001119a24bc4548d8d01060e5c0228687207d02d696380c50432197c0a4874b0012013c002838506ba044425680af1efa44d401e80fd27a20e1402780ff0d9e3df401e8005001200a40a4814b055644bc05a903d0d221c0407d813f260904460a48005001201541c2835d022262bc057411186ba0e140028055009e052400480c50432044432f874b1efa44d407f803d27a20e143678005001200a40a4814b055644bc05a9adf2079044671780fc81ff3df421d908081fb197c3a5802902960aac0578f7d226a03f421d86cf210102be32f874b0052142c6ca98ab103e20744ac896312b6234c05740fd9efa44b401e8461009a19dc477889f014e03f2062c04f070a031417486cf01fe0444b1191308223197c0a48005001200a41ae8681070a015406286cf0222135c17480ff0cbe208c89884ad02921d2c00280090052052c155838507160d749c28177072e232c46889ed2afe478c0f188f308ca086c8a8856f2299086eadb85471f6d078e014814b02ee23444f6874b270a3dbc0e695b7208a012c15f8af282234b1c06282e90d9e03fc1c2926d1ef902d623180b527c503fe32f81490e96001400482ab070a0dcc1c5835d08be26cc6c588cb11a212b425f88f313da19c4abf87c7293e4182062c1490e960014004802906ba0f0407f9385089a031207fc65f000a002401481490296013c1c2835d0d0205dc41188cb11a2249c4c389ed21320fcc07f80430cde121408895b703c60934845908d0ade131c84385952105078e3378043090a3e1c7c4856f098e3e0c2ca8f7e82230e14844824d1f0903fe1c28f7d049a4202075c5b531c1031632f874b0052052c155845f0fba644c4d98d8b270a0c4440f881d1196233c46884bf0dd2249c32289ed21321eb4abf97130fbe19f44fa8935128a5382054c03108be1d2c0a5851b099227e4a7b8311103e20744ac895f051e086c49389c11b1a4264abf819f28aa1e9c4a4894d128e24dc13a89bf074602a436582c080130e1400480551dd50026075804f018a00140a480550716002478f962306ba1d2c32f8825204600c4d84991307da089c07f82191d7e39ec4f6803d12c25e24c6d8eb8801303ac02780c52c4600140a4814b00aa0e141b9838b07120d7408881e30cbe2094153991300123c0c12f8410854f086421d8e8c83c73c2479690190cc20c7a088c0eb009e0314b1180050292052c02a838b06ba0444784866103c63a4c112840083c701541c580eb009e0314b118373049a47ec21d926d067252dc5918d06822303ac0a4835d0e96197c412811102e7279c3bf411181d6013c062962302920154002835d124e261c84c83f3049a0444740962d054e3bfa088c8250e9603fc264991313d2108c4e696071d0a58d421885c924263a22075c04f018a588c0a48055000a0e141c58f311dea3c1c0758ec3094e644c4d988271196233c7958927130e257c84c922507e609342879635086217249098f2081d70e2c02a8f31000a013c06296231e0e05243a583851dea0d741fa869721323a444978927007a23444f389b301fe0864114842f1e56156cc6d8f12818b05240278055000a0e141c5835d095a03ac7988ef50e9604440628ec307ea42644978927131a25844f38d951e0e15bc7908f270b2a592478781e31e5d03161c2805501d63bd4256804f000a0dcc1c58389094e03141ff81731e5d129e10c822508763a421ffc11102920e2c02a80eb1e621d2c1c28ef5000a0d74337856f24d63c847938e912c724d6cb24417382220e1402a80eb1dea12b4002814902960dcc1c5838906ba49b4748802d044a05dc06288cb0ade)))) (q (q (ReplayFast.packedGroup 6 0x29d45f686af17c90afea74856131a10a9e02d863c850f2cdc62a8c5118a60a9c53f8299057e0a7c1438c3f086e0b0495d89ad135e301449b89d5065e4daccdf992f105a216442b8c2718965cb46df81210ed61f4461a886f0332064c1d0833d02e90b0621b8209053e17d42fc825b189e061cab18579316620a48a14287857e0a9c53f829918aa2cdc14380cb058240bcaaa862b3166313c2fa987685831ff46298c511356274c1eb842524c26a9416087730882309a160c5f50bf2524462742bf854e29fc6288c55184a50ac60242ab867a1dac0b48174854f023457582973166314c6288c55166e0f5c197862d135e275419a882c850f3154628828718364fb4602428798aa1ff462882872f921bcc300833514fe50f42128c04850f0cd453f829918a23154143832f084a278ca968c4b27de313a143c6c507ae32c41438fad0e5204848f0854b0a4e32ac2fc91bc850f32b454a93af194d048e5068021024509361268cac84eb4b54298424d81b22f7a123c2952899056e046833a827f660c02ec13f07ce1ee402e815b048e5584224415b8546222c0d6935707ce21a40ad8a46848f0a8c445940f07ce288c3a2832d2812279417c405d8546222c0d6940f26ae0f9c20283bb05161d1402e415ba63a22e209fc1ad054655e205fc28f2f35023e0ad83750e6a023c3f580bf027e103c31188b9048e0e9c1df40bf811e1b6419497cf017d091e3f583750c4622e4406837502b61cd473988b90bbe0d32047c37502b61cd422c808f08b6091a047c3a701260a349b08327011e1d04cd240bf8fd60dd405f83e508b2231c1a987e50675091e8ee8e730e7e12d211bd89f0d423a82119d53d165108a6146962a844f1edca7442218ed63d5a10ece15310d00e601c82868437125c737420d85365d5a0f1c36f0a36209436f41c780024b5a0bac001072905ce00093d282e354043bb824682931494cb0413fac860c9400e82d121f902d605a90b9060e3f0207fcb9501b2303a07ec3d32eb503162278b50814f0004967408f866243f2041c7d1201501be23180ad112d019e3d387da80ab198418585412be9013eb2584bb2dad00460278011242200049678d14802300049678f9d08a244dc00080092422019c00890d920a201548c991830e923fe48c7963911a227b4b2491868023019c008909d08a244dc00083f5259e32141838f9c809f4844008909d08a244dc000804e80ab000402a4067a4223fe4228913700020d8c6fb90d900ab37ec00c9682809f4b3c7ce808f1165009622c8c928023461c00092cf08a244dc004918f20fe496490882af284241547838ff9011e00946fb804b05ba1304730400f80024962004c0010e0900163ad807d00fe299a000c00100224b1c8bf40018022003c33480830002001400480290292013c02a838507160d7423786630176029c19c80c5322615f41148221043a01ec03f806f15022a3403388490c16289caae8a8715161fe4270887f2655031602a800f0cd20044237835d000a052400480290002020c05d80a7067212b40a580c5125e23444d98175085e06f4c7d40c58002020c007866900220d740028149001200a405d84b3095a198c0a59099084e05dc46889ed2afe1f1c3618685233102ee3319610814f12b43608685046d004600786690292020c3a58001055600141ae865f104a029c39680bb13ce27b44b092c70022117c1639225095a1b9410640bb86ba052400080830cbe0eaa053c35d000a052400480830cbe00044128507001e4b1c0089913058649b494d401186ba00140a480090106197c00088250a0e003c936865f018a3e5a007c14901061d2c0008005001200a4027835d0176029c32f882501fa03fc07b800f0d02086421d9096801f209432f874b06120fd43679099001e24ac4e589e712161bf43bc82f30d2a004479241118672023457a40ff81fe03f40008083014e209405d81490e96013c02a800506ba0b1cc8983ed043210ec75d40ff8002020c05388250cbe05243a5800506ba03fc84c892702e503fe07e80bb000205241f983f5049a426a07ed5e30175029e05d95e3017600f40418149009e00141c58e0101fa03fc0538111213224bc46895fc822302ec0a480830e960004004800506ba0fcc1fa824d216a12fc07b84271b1503fe041800500020024014814902960aac1ae80ff00ce012c08889271b1a42641cb83f5027e0fcc126413fa142478c81341118052232c4ac817500de3652033c45f02960aac447889b1196279c496806681ff117c02684b32bb903f60028083029202ec07f9099124e0e2c70080010012013c1ae80fc81ff00040a483f307ea093484e40fd807a1d2c014814b1196279c0bb877f043208a4217843b231a4274c6d849e817702ec1ae8005029200240008083258e0e2c700917f01fa08940a59379062212fccd540fd8e9600a40a58fbd1f3a12fc219937908ee03dc110895910424fcc11940bb8002020c412838b258e38040a48055000a0d7405d8227104a1d2c7cd97ab058d02ee0008083104a0e2c9638e0102921d2c004800506ba02ec06280f707da3d4a07bc4bf058d0316412822680e7145403940bb87164b1c70080bb06ba00140418001061a20940a4822509160fccc89874b001200a40a582ab009e0e141b9841520fe568418c80c5009619e416e956b1462) (q (ReplayFast.packedGroup 6 0x2efc14b838314ea5e744d6893709162f9cc1483351769122e02f8bed090b0fac44587b7056d120644584530f6e17d413e878f134e3882229c6470c9242ba1c1c05f00ba2fac440838317d909f62fa827d057e158424d880e80bf017c569805d17d62fb42298335171a2ed4c808bd900a60c42229cbed1116017c5698a7508a616dc5f384658f6e6c0c3fa87970e09114e02e8beb00be2b4c2298bcf033e22045c683c916d9114e5f6873314b5017e02e8beb011a29d414c888117da017c21d8be708a62f94084870d027e01d45e78069012e024422681a70f5e496c9cf88bd0bea25fc45189b927b21fe42e984db21262fa2229c05f17da0174046833b0546222c0908729027e01d404b80912c56114c433924b121a17a2229c88b0fea37a433284cb0eb262b202fcbed33060a8c4458b8d011a29d414c805d17d622045ec990f1a3a2ed45f2950100be1edc218405d97da0ce453a829908a612045f28b8d01ae11945699983066e01745da8bcf020e0aecd538bd9353e2f9c8f385b3117a230c94989af06462144316446597da12045f29aa708a6035c19c8a7505322f642e084650c5a40bc313885117de17d419b801b176a041c8f388bd0e464a4c9f08bd488cb035c19c8a75135e230c23281328903114c06b833914ea0a645f6925b117a4a4c5c68481179e121409f8ad2890b2fb4229833914ea0a6492d88bd25262e342408bcf0f72230446b8109066e006c5da8715064651cc15c82eb2ebe0ef45ea8be7033236fc2db90d7177d120619c848114e9114e19c8a7517da0fbc1f28ad3179e2e3403c8453067229d414c871f0e3a2ed45f299392866496a229c33914ea2fb45c683ef15a601e41f28bcf0532114c2db85c117ce2f64c948be524b60ce453a88bd25261206c9c95ee88a72fb41f28bcf07de2b4c0cf833914ea2e3403c83c12a562364461845317b2091c232c1072bdd114e19c8a7517da2e341f78ad300f20f945e7819f078254ac46c88c30532496cd538be4886716d4c90440990b21cb4c488bed07aa170ca59438387820fbc1f28ad3179e2e3403c97a485cf0a5c11b4135859604d456942cb87aa2e3209acbd9026a2f645f586a10f8e0b2c5ec808d14ea0f8c5e79a7517190b4e4fe890505cd0b2e3629118826b023453a816717d604d4d8e8bbe82cf0a6419b8b8d13922ed209ad30917de21fc0468a750b7e55444d789d50d42102208ec43b17da024404b9351035e10cc1699327059616ac0e483e302ce132c09a922f023a3a541c183490db910ced048bcf08762fb45c683cb086510ee15181af07de6604b20931488672fb41518b8d011a29d4048809700d20a642198beb31224ec45f2849531a60b2c5e791f9176a04844258183114265ecb1a4433971a4d4419b9409176a10cccd18bcf057640d2219c3e924b11026da2801a84ef06343b240c784ee698202fc54b00be031c76a92ff081215120e4c2a3035a0722218c08d035e4a2497181f100b6288409a441596522bf437b8b2e8823321c68786f51a150ece4238799100d0ea685697cc86fb21fc2b2413b877e4b6a04ec4ad0672028c04e92d7259e1c14bd5409d800212b435b4033ae1600cc04e974102761f8a1bbc29910fe01e42e183d53152543ca41885b04de09aca764355a1ea271a0afc3772841048e1be902902be0efc1d983a90ebe0df43cd835502461e8403a435586fa20fc21c985482bf20ec3af837d106e55b421c886d06b2007c0af841108a20ef2091c83b0ebe0df421c88370246427c1ac815f070648c43af837d08720d64091883b106e427c00c879b08aa324c03a4123907e1054335875f06fa10e41ac80190862515c94e80212b5210ec97b883b02460d54828921d003e618c219815f09ae114ccc6443b8a5e1212219c431106e20ec439928288631d7c1be843906b20064335883b106e4ce41df909f08621214b1d84cd00e910c61aa87c12672288c23d86c32c75105621c875f06fa10146f8835888231d141694405888a18643af829f110e11743918377290a0d62200c12f07ff47c4c9043f789f2334c55299b11a150fb6046818704be687414495f30c7a4a421f3c5f30f0d0efe41d88370ba90eee23d90fa85ab203495a406180c20b521d5c99f14bd0e9e1519568873f037400d410d897604321cac66335164a844ad863924310e2e2b08a6a871300bc3309618870b247c4f54381870a0f541c0438589022d921bac18734c504e645b805306ea588c19a813900a604f414e8037013e015c02d87e310de2b5c6d08fa5221e378c70c4375878222dc09e808d0b4a16a492c997310c664921b9c60d2b950d4eb9b8c911a2e1be469b434d890e5092150c209086e096a106c187051103e614d808d3312024404b80f90419081e735820705410d060c3983885230a442ff41db80f60a544d689af11ae230c0ed826f048d0af601994b884971e9c22686a3053221f438693af27824ec46e0920b004e276c4f0806d126e27dc4c283410fb25eb49ec87750ede02b42e886d3057a227c1cf880483b30b24125407f80fe0f3c0ec4331883e5f92197c6f527790c7e14b81a10f4a21f4bce8d31288226b44d4804d13ee25fc0d087a5052e34c42cc887d2a464c4c4dd94410e921a6c01484e52e9d0c461089b1685c307ec1fe42d182de3fa2163c71d28c10b0e19698bc8583) (ReplayFast.packedGroup 6 0x79c14541899c2e0622101c8832ec506fe94989450165051e02992a681ef229c07b41298252051a054c30b20ce198c1b380a881ef2564cac80dd08e9010e3a5802f08be0d9c28c814b01ee36546c5820302f2256410f8877037e249c02140a98616380c0549066857321ec25985c12eee006c25e84c1094e0d7453c82b907ca2a6c3b986a708d90ae60de84ad31f621ec2538a79098e5d7c15c84c9153266dc35282e513591326446833734fe16c2263c1bd095a63ec43d9a37152d13062e084ad098112f62e084b3095a12f4260c0b9222912f6259887b094e2a4425981bd095a63ecbec44b3878a0f3c60083d3079e12cc25e82970b82304453c8bfd0672303c38798a90d2650ea25ec33514f112ce1e7887b0b8201ecbbf94392f8a26a44d780cb00362514461824704da09bc712816906be0da468a95571805129e2e081db2efd122ed0397e68903203cb2340e3999a038c64844539362555215ad235056a4b3c0048fea86eb407c82040b98002496496780b8817f05bc0cf87a7067e236c05f434583f6533a167c08d06722b845fe82cf181d06a609e80a28017249c900839905b60d1400581a8857b09cc046995683570dd415181ab0916114c15e801d0fc608e470f445386ea18f40d5437583560b5e04684f303e50af600b82bc83570dd415182d7330602349d3849703561b14c7e848083570a8c0fa928b03562854b11937f09150dd61ba84528917660c16b807508a602340e986c5258e3772240cd571bb9114e24580750902114a245c2a3011a06342454481894e632c04684a7054612040c680c6894f660cd5b84b3094d12d6c0c8dde89670a8c22e886105ae660cd5b84b5011a127c25944b59a1e2ef42178c86896712cc3b9842d14e62f6c6128bdf0b6a1f5a259cc5507a26c7c88a44a796b20d4224fc1af086216ba229c49f030e0a8c22e82d733061b14046849f1442418c43581f902d221d4d5b84a708a6397a253cd7f17c218149a3449f8546125e046848b83e6031c240c03714ad047e08f911088a70e4c42a44338fe6393a204c8a513e50ed6288809e84e700dc139931e873f385ca77438581b60e7a1c1c05d1d62006a192cecd064a29721a7d9351a6100163ad80050d1e2bb2173c29b030e55a2169c1af28cd0b2e14b85b910fe18b44d689952f3e235c3d293ff09725d9a160d947329909961328c590c0231c20a4c3e903e500fe01f81488543026404a429da292208c8a2428585021d7213ec2990b45026e01b9233069e28a404d424b853e0a82101c74b06ce62aa032c69100ca38ea0b3d1bf104a47020a9d7390e321fba0a8c0531bad04ae14e94852e1a14fc12f411da4e6047435c86b309f5047626c84d708fe5bfa067cd8731a60872059c1fb05d66c1a02fc1a1052a01ec059405d8036054c569805d00be2f9c2de8167067229d45c68079023a0a549ff88d5132255242a888d7135a236446197a7090e06843d287c7145628b416098e1256235b42fa810105022ed4095844f019e232443f977102a25a642e7874930f61a6434f8be9131e262c44882030c8a2fbc388947482a7059c19c824b00ba1f1c446827d0d26054c93782c082a701745c6827d0d3e1a643538167066e2ed419c824b14ea047402f8be70f4a28ac03682dd050a2f3c0d3954f070a24ec49a87150e22265c4fa9389284a054c3ff428580d2223415196c52a8d09f60b38337176a017443f824b171a017c5f38895179e09f4034926684fb017443f8b8d00be2f9c125811d0f4a0b4c3ef424b80be2f9c2da805c82cf017c5f3805d0b6a01743e38b8d31222fac08e805f17ce1e94a5989fb1362059c2198a7482cf2fac08e805d00be2f9c3d287c7171a6244a5989fb13620234ba48ad2823b059c08e8bce82cf01741e58b8c823b017408e8ad3171a0f445df8135831a072208ec2cb00b9017e02f8bd900ba047453a8339011a2fac09a82e715a5047602f805d023a04d40b38bd8823b017c5ec805d053208dc0b38bea80bf092c02f8a7500ba1f1c5c6811d15a6170c03c82c1092a646c9588bb5050a09f45e787c324d109f61ea87a733fe067c15d9796823b092c446811d05465b141d3424b80be29d402e87c7145628b45f5827d15a606bc08e82a3171a499c94481ef31222f3c1e083e923f22efc5da824b17ca1254090884b344622845aa85770bce1354cd2850484fb2fac02f8a7500ba1f1c5c6989106ed017e02e833917d6023456987c700be5d244d689f7171a10243da405f811a2b4c02e89e113625d2202ecbed00ba2fac1c1848b15a60a5c2db85c117ce2f6402f89e11362120495d405f893e2fb402e805f0706122c56985b717ce17045ec845300a60ed43db829717d6220439d869331da2fbc13e862b13560fac4e98497177d127e229838309162b4c2e08bd90b6e2f9c02e8beb0e0e1c34560449791161edc3f6876b3682006a1dac1b30f6e1ae43c9847f31da13541da800125d1114e5c6805d17d629d45f6838309162b4c2db8be70f6e17045ec8297110201e424b8be50e1a496c08488c5273e222c4f084530e7609f434998ec892f122c569807900ba2fac5f683830b6e2f9c3db85c117b20a5cc699811179e15442b08ae717d22ed4a218729262e2fba245c05f07de2fb21c1c38314ea122c0468ad2891701745f5805f17da0f945e78b8d07d6))) (q (ReplayFast.packedGroup 6 0x5f442fa820b1b020fec59482331632096414281910516099c8f697231671099e582813914ce00345b1800516ce06045a284250dea1ff4a1e85f5285601741198b19050a099c2398e7909b613f45a98b5c84cf2c140028b67001a2d8c09c8a672856017437a8181168a10943fe943d0bea11cc105829f25fe4ff4433885f10d2204c3c3830304ba4ab4108418184662c64582800516ce00345b1813914ce50ac02e826705ee0ad42fa824b032a57cc0c042b5960a00145b3800d16c604e4533942b00ba10dc15a9985067a08cc58c829f05321bd49c599bf337a0cbc4d68b2910ae1c3449b99311b7e5cb45ae8b65167204843e8966d033221ba15ac26704662c64582800516ce00345b1813914ce0a642399635065e1c342a58b5c84cf2c140028b67001a2d8c09c8a672856017437a9a9b08e666fccde8b2915da64c4cec4233960a00145b3800d16c604e4533942b00ba1bd4387949927da68e41748b45353611ca09cc33504660174582800516ce00345b18b1927da2d1421b8aed02721bd48a4911b08560004594425381d203bc08b82a5353621bcd13927523da1602119c00516ce00345b18b0502cb10bc14986050dea0cbc42b9a0282a71edcc0a4055b08a05d2002caed001a2d8c00286a30d4a2d940a98b4e800b001422c816516ca4c1c02a416580aa00345b1800507820f7459c8165066a2c6429c82bb12020b8a0b2ca67000a0f7459c9a75169e1e74119400582ca00142218054800b68c402e8293001a2d8c44088870486299c1298b6502a66c0c5a780052c7a643c68e951b163264d45ae4253801a090c5338887346201741498b6311021a8cc3c884310922d843fc85f53376611c6e0945909b62d742a58b18846700345b1815316ca299c3518887043a017455b887d07821144d6d884310922d843fc85f52cbe611c6e093130e1e136c5ae8b5f1d5e2c6210ec44531ed05963ce805482a7054c30c92cb1346111c02a41538f1e4b2c02e800d16c6413cb3f841b0bea2c149ef8a67013b014c108405580aa0274067d421109102765828b2900aa17d406792cf25ae221c382925928420abc38c8017013a0adc25884d90439033e443800d16c63924121805d14ce10a49ef409d910e3d5c686884280ab2c14576800d110e10e4222845108aa2d1402e805501b2299c19a8b1905d60272054c2fd15ae005c00e83b5311102760658e550e0a496496b95a10912494415782b1254e0b6400c872b1f964a7cb02907d14d202a202ac44500ba10e4228888716522bb40068b6300aa0cd407d8e550e0a496492882af0ae600641968e5314d20f84cec8f6680ab2d140fd841b16522c1458c82eb061e245c48888e7252625140df98a107f2099c5ae822d060a0d7c9678f50801b0ce4533809d001a106c21c8445168a017458280d9066e2c6408382eb037e2444187400d801a0ce4533872d066e2bb45828153019e4b5c9679259091248d435a856b02ca56d402a8374819f2c1404e800d019e2ca20a9c00d0e09033e20e8429168a08cc02e409d801a2ca45b3809d019e054c5768b0508561c1419b84ad0e5a01a496b92cf091248d435a95b50ad661041ba41658432036407d8705091215aa0a9c00d24b202745b3800d16520ce45338337160a10ac96b92cf246a1ad473f8ef51d6603640b240cf8672028c0028b67001a2ca40678b650ee602745b3800d16522c1421594211ded033e04e8339000a028c5b3800d1652033c14f805d085a3baa067c09d15da2d9c0068b29111a11741f28b05066e10ac15a409d880a11540a98b67001a2ca419c8a67160a094c02e80fb01b20274a7a8b4f16ba6a9c5b286e10ee6033c1f88f7a84a710dc5a28b0508362d9c21e85f50c1a2d84100838127521544963825287031ff40068b29134a266c4a78a0507fa4bf41c08b64887b379c0c8823b84760ce40eecc930421054e20d8b67001a054c14f8437160a2d140ee85f508e6082c967925104b11016006942087f75ad42f74381801a2ca4446838083bb1ff419c8a6705320034594888d29921dac3b98b6503ba0e0619e833f16720f9419b935883bb0ce4533829910f618a44d4894507f60bacbe1415396ce0174a898b051b7226ac946887b0672299c06c993f04da1592006c33914ce00340a9841b0886110421a8b0516ce017472d8b4482a7003419c8a6702a62d9443f83810a6e1e7402e8b0503ba036458b8b612a76108cb778b44870300045b3800d111a0ce45339925160a03ec1c0805c82a7003419c8a6732620fac3cb805d3646054c5828b67070303642178f8484675bbc20294b6801b2234006963d043a0facd68400d801a1cfc0008075087a132c5ae854d04f600340008075087a2d742659a190d765714cbb8b050672299c446992500ba036407d8aed066e1174cd18443070208cccf38f74801b2bb4446833914ce0a649378b5d087a0fac1ee8b652b8a2ce443f800d046618ac4d4929332725f0a006c88d08861e74006847f31de15bc24d8942887b0ce45338109111a6494582805d066e03644aa8b19303e2d9c17482eb087a2d12119c5f508e64dbc2b0849b2ac611d4119847f0f3e160a23ac4730902544a1f3c2eb08a24212199c887088a520498c825f1c6e0f9c199446db3060d42027c65d009d0b96826987522cd087e23e84ce83cf1ac4b8f41e183c2) (q (ReplayFast.packedGroup 6 0x2de967800124da00f419c80fb1be259ec07a8e57058e02dc93592c70c8e01d415a8a2105462284b09430389ba07f418199c90bb621444d089830a750c0e42688572ff666ea17ec29912dd0b8e20f834480170d8400542d9885a6b02166c6a306ed017e2dd805e858f1c7470742c190fa2aea01dc08d0075030e77380c2856b04f49574123824648fa14ac0090e350a1605c976e84f70e341c7900a84cf16f4205426388c21522073c30901cd08ee3988552807709ec01d41ad835a0eda11cc56708cd08ce09e8726845702e4051421588a23dd20f0d25900e9070675e8aa68287050c1c141bf870a2a6c0708a7682870e140708a8e811f1d9c65d4065982201940478d4118ee2e5c0a18c7306722a2c0c7c95528b609b4d7c89aa8287023c63b8065172e0594608408f9822050c04785f50e45057e9db94aa811f050c0478c7300ca2e5c0af8a8b27be10a41a8879d1ead057e0a18887054a10e404a80b901320cd40298117254e39149a1815f1ead050e622808f18e601945cb8c110286194462e4143910e18540328c45028637fc40580b3279a0ac20a1c065172e304421181fb011e442463993e727be4d1c4d58a8b02d24a3404693cf04ce032c221822a811f01945cb8c11028631bc047842906a202ce405860b2cd1023e0a18c6f06722a2c0478c5d182201945cb860335ea248c4a6818f26120cdc60f81070166311421c9a7d0429063e19c8a8b011e31746088065172e180c07d80d9031e3d340fd8c4508723e020c7c339151601945cb826d0212041c3c58c63183e62ccc8d97ae82870ce4545808f18ba30440328b970c0603640fe81431e9a041c160414380ca2e5c0fe83391516304406c82930852108c1a88c45261236fc57b8c3b033e2994160408f86722a2c0328b9718220364149808f18c60424a5588bf11864a344d7814318de37fccdd81fd3672189c42988eb045e10a40e0835126122bda0a1c339151601945cb8c1101b2023c63194ab117a0424442880b0c1e211c20d8723188a06fc160408f98220ce454588850e3a49bc19b8c1f0286650c0c78c6f1016023a0c7cc1100ca2e5c06c829328ba230c4d788bf251a22f44cd85ad30866ce462284db08362034a7c88fe82870cdc60f88850e3a0ce45458065172e036431085d5011e31bc2d68c4508726b1a047c60f058d0196608829f00ca31740478c7303c21bdc63b9a31031e023419a80990172045c57b8c1f00a60a5cd9e81432f5e03bc07491ef0e79063e0f08c77110e019462e8c11011e31cc37b818f14662a2c93f829901ba0a1463793bd257647cccde88570e161c244d489ab135e266c4be88c30a461484d2084bf25f2197401584e104da04144e185590bb1078660881e108560d44000806518ba180443d808f18e608cc046833515ee691460f423398222a2c06b91f4811f063c0479b2883c330440328c5d0df245240c7c06518ba304420d8437088a311463b87fd10f61be43009571141626c40bf8a8b011a2bdc14b81e682ff0a64a02406580ca31cc047888d324a4b3c0328c73011e68c4d94841b111a69fc6229925053e0cdc60f861706722a2c14c8c7702fe08ec12c417f8ffa30440fc820b28a231bc229894c80cb019463b9a31088a05fc0788cf682ff019463b84450c3668c444388810e5a0a7c19d817f031e5b1483c418f8676186ca4080f30472525c199832d059a17544038799138d05fe12e825b01e603b4c9d816907820a2c0f091ef15ee26ec6344065853e304437a8295183e0cd4545829900ca063c1318c11041205fa0c7c29918221bd406580f301da24944f18c6302422cf4145817f988a082c212952d18dd019614a8c1f066a2a2c14c8881053e304457b817f019603cc07689e32872318c629872902423b7ca80854b02ae081403284f10a4e096cbb6818282ff0a5460f833515160a6460886f50e5a0a7c15a832f337a47fccdf87070e1a106c212835118c63114a85817f031e3b7c1198c52856b0a7c2fa85f918de082ca48943f03b90a5660886f527da280462289e1041210dc4d8829515160234ab28af70bea0a5c95d42958e1e518cd1c80cb0bea0652142c6030bee2e5c3098c6e811f0ce4545808f18ba0a64446833708a2304460f80dd020e517445e88c3252626bc0f38c7724fe31bc2fb862b10a20c8417482eb291231120f3c87b30f9023e19b8c11183e023c62282b50c2e501c1f3408f811e0a1414a408f88a2079c30b820908a20cdc446824b032a6a5cc05808f0e85079e104888d2a0e51a4434881103ce1d0a160c337183d0aee4d689ab11ae4a340eb826b045d0a561e08af71bfa314c2e082bb0672549c6298a8b052a22340ed82710c4e31dcc3c8dfe85770ce4a938c53151609c41aa8c76847706441428617053e08ec4468c45053e304422e83f1066e5dac60f97af05d64224ac78f00856b1074212884f06a10a169bf888d31f24962119d8b3221255444d788c3046601eca1c8247019609bc71281691822097c06e86172f9108ce1198af484cf2bdca8b8b9684672bdc3508aea83032bd4544807b18a104e6160994b184d0476029811c801b1f8c1da4005800a2d9c0068b63160a1bd409c8a67285601740c08b450ffa1094a1e85f508e6082c6c092cf160a00145b3800d16c604e4533942b00ba0a7c37a8181168a10943fe943d08e6) (ReplayFast.packedGroup 6 0x12546d094a281c70a543db888b0fda1e5cc9940bf817e333c00d81bd10f6038c0cb8ccd30ba48ec4d688d7126e27dc0d983dd042106ce05f8ccf0036038c0cb8ccd247626a44a289ad13ee24dc46b81bd30ba21ec0d98211993654e43d399ff338a303a0d9c2ef245d065e3db879711162892071c01b017e333c0de8c91085a05bcc378ccd0366054c071845125d23fa2071cfe3032e01d205fc0bf1922038c441879107d66c0a071cccd017e324400d80e3193608444d4899b1b7e02cc6508cc703f6200c2fd911f0bb108462e19a7126de331a096c5c3135a69c40598cc681c70f342e18001222902fe00d816f02a6038c05f81bd025a61742e098ed195a5adc9658211124104b6c0a8cc7222a02e409692cb08a22482096c5fb051e3334d38910713520aec0cc897f019649a419a8cbf18fe51e49be8cb8817f05bc14781bd0f861edc64d8ccd1db661740cf9821017e441c3b58db31941038e0a9835d003606f4096841b083e32844068921063e1f0c071431f9532054c443801b025a106c20f8ca1101a248476d84a7195a06f4c2e8ccd02de0a3cc0a8cc70bf669c488382bb033207fc9948615279a1da20a9c3cf181d04b654c816f06ba06f40968cc702a6158490e80e2825b17ec2c58edb0f6e55842289145025a185465c42ef867a0d24aac8ca0859f52f449e80ea858b18aca1493c8825b660c6078b0b00f204b210ac2151f0d09661e883c3079e333464d813f1615091e216815c83ff0e1406c8cb883830b7c16e83a2834f0e0c0a181c082a3008400b82a502a1023ea8e808e813317d40d38099088a2004d1841f5aada0efa0eec3d300c902660d385090bea09941058d8101324b3cd5f41b788a2047614f820b2422096a04cc0990bea069c284826504160a7c08e80d1053e01d4908821104b5047614f820b292209640c881dc8133069c28485f504ca180408e84ad011a2be419c8c75146a28dc10581251b0230cc04c80652b26170cba8831f187a4dbc635411d811a2be414b833918ea31542e083b9367a0cd461040998416014c08e80990621069e7e38b93016650840d2c88730f1053e0fa81f101220e7a0a4c47b0c12502a037c88b07de08e202fc05f0c16053c53c805f0036304c0a48bff085a01bc0aec87b0c9a53ca0a4c01b1826516c4d788c313564a344d6893710f6053c53c805f1462182460381ed29e668a4531826d04de041408381030006300c034982b086a36fccc2816918020cf40a48ae1039605ac1d0839d0f5a0b120a7c05f00360a4c19c8c0f0c16304c19a8bfd0e1e642c037c609180d017e00d82930bea30340fe805f00de29e40db8339181e220430a8c07362626ac946814f02ba00045ff415da9be05bc20d982b0196051a0a7c2a5110e1174c61841b29be2ffa0a3c243054a02e40a380988163152c604406f824a017c00d8c0d03fa0a4c2fa8615180e07b407d806f109a214c43f888100ca303c3c780b124fa26844d2899b118623a44d4812f2ade4174313841b039a053a058c1fd09ba302438e8725180202c47a688eb0836067c0a7d98315c102c6083815c80df18546038c0d03fa0a4c5178a310bea283c31589a9135626bc4cd897d118604c409794ab020a041c081800318122ff4766854b1b4e136c7aa85d70a42506436798bf05dd017e606801b1826187443d87fb308e006c60984db029e21ec14985f50c5626bc461805f026253d40838c090a962ff202fc4db019650540a780b118161fec43d81fd052628bc2fa8c050b6618ac99589ad135e136c4ca88c300be2b84037813300d2069c9338c0082bb0cdc5fe406f84de041c0848bfd1812212c24385a1284a1e94600813f00c9017e149887b0c5626a44cd98830aaa26bc46189ab13a626b446b81fd0ff64cac2d994390342017c123807b01aa04140ea806f044a53720a7c0b1181617d453c834d034902c6284887b03fa0a4c2fa814f14f206dc0ae8c05016266dc4da99cb034b0d54600415d8672303c23d805309b205743498c090e1a598a058c339181e1fec43d81fd052628bc5188c05336e170499589b101620d5419a8c0117fa0b3c062810f0dc61bbc3d587ad28d5053e3fd887b029e041c0848bfd1812152c26d9846829f07fca2d84ad03fa0a4c5178a31135226bc4da899b1186620c9fb855109b64874600844d3396228c570814f034a65f460484e729ea496c06a889283ff049443d82930c5626bc9eb80691352266cc41855110f60a4c0ff98fb00ca0a8cab48169031a08c45ff41ff980a29e40ff90a515c20f0425341a7834e11341499a81349e26b40838109132a2ff4604993528490d360d387af0b1e11343fd829306720234607971b34ba6a041ec9a4f181226b43838101132a0d342a643558672303c09281b7066a2ff4227870f06aa019444587fb011a0f9404a841b091e5c6ccca876b14b50d5614b85c324760f644d487a50f4e266c6058c01223e620a044c339011a08ac3628d07077202243b3864107aa588ccb897d481130ce41eb83b91a0e023411586c506aa001465d85c5011a022488a435586721d8ca8e834587aa446214ec29d22950cb62da9523266a03aa190cc5706ce3fa2187c30f20163fa41b28fdc861f0c3c64190ce861f0d8c5e9430986ca140a182d53723424452163c30d11ed02de967800134d202da07ac5a9099d))))) (q (q (q (ReplayFast.packedGroup 6 0x1864067415382a6006c07e8ccd326232440378b0b017e330c14b85b7350226b446b893702b606e49ff83e5181e326c03c982915320cd463f415b803603f4666993102b632420a9c13f0c0232e207ec01b017e330c09f8cb900de2c2c14b887f01fa333cd328613088a331c2fb96e3065903f643f806f16160a5c05f8cc30b7a04fc65c81a1306e18044d689f701fa3244220815319360f34167910705560cb20a9c06f161604fc65c9837017e330c2de887f135a27dc07e8c91132a5e7c24389a91336180414b81a11b7e6a7465088630896054c66387832832080465f84db3512228a0a9c0bf198601bc58585bd10fe04fc65c9837135a27dc07e8c91353a217c4ca95490aa20dca09fc153199e04fc43f80bf19861e940378b0b0b6e0a5c2848a3d036a17d430b860931c2006c66389ad135261bc3fd81fd0caa235c4ca893713ee266c648979f27ee075c64d8dbf1942349c61894750cf638120ebc1fd0ff621fc3d285b7052e11341e6983b33fe54e46e69a9907b2165c16e831b0f2906d60ec8001036a054c667813f10fe02fc66187c700de2c2c2db8297192261bc3b982b901fa006cae9832d1ca23d040eb8cac83b306d40dc41d793f605a42fc848700d2265c66384d32a925f449c3975c836b04fc03781151615054e09f806f161604540a98cc70c2a04fc0378b0b017e330c0da869303ae0b2c65641d788f621fc2db829704ce26b4a4a801b053e1114a42847b2952647ca8193190a5203b476f8e0c836b04fc05f8cc300de2c2c14b931282a704fc43f80bf19861e940378b0b0b6e0a5c0d088870c2602cc00d8c9102de0f4cae8876b2ec504fe66681d9199e04fc65084391ac504fe0ec8ccf199a04fc0fa8c90827f333409f801b017e330c0378b0b0b6e0a5c0d0816f036a235c0a981d6836b333409f801b083e01bc585816f042221340ec8ccf11c625246d282e305c2331c64d833d101606d2108c1d9199e333409f801b111602fc661806f161616dc1088c910f1e086c2fd9763198d01fe0378b0b017e330c2db807f181d086e14b8629251e0cc2108cccd03b2333c0fac44310290766666813f003602fc661806f161616dc14b850910f636e430289a91356251494689d303460cc421387fd2ab2349c61899d528aa28643a5877d2c0649020d1c0bf198601bc58585b71b7226b446b888b034232840d18c9107d610d46df809519362a6460783c900f254aa0d1c0bf198601bc58585b702a65dda09fc88b0346328409f9a7e834764c4648806f1616068c0a981b980de2c2c05f8cc30b6e44520d1c1a3199e64c464880bf19860f041f28c9b21ba114430b811d198d068e0d199311922222c05f8cc334ca186c3c79a310c260b541f28cc71942436c64d41a3b262324420d9b190346333c30d80ce83471084650813f8c2e4844125406fab6601bc64883e9027e0f7c666413fab6604fc0e48c9a827f02fc66185b500de32441f481b9222901bead9808d153202fc661806f199a3b6c2da813f07c6326c0d181d91275068e05f8cc30b6a2a640d189fb03b326c4be641a3878252f419e952308a232d209fc0bf198601bc66685b506ba56cc0e48077222901be15195b3011a04fc1f7911103e607c40d1806f012e0cec7cc82fb23d5068e05f8cc3195a16cc0d141b3843662b20d1d11502b7096460740bfa58e02fa09dda3b14c502fe0d180bf161604ec30c815a827702fc58581a3011a2a6400d813b0c1618546638cb903fe07f40d987b71db660accdd8169135e230c0bec17d14c506ce00d80bf1616023454c81a3027618540ff80fb1972182c66381b3053206bc2d78487060632fc9c88cad1f5216fc2e68ccc8277006c0d980bf1616068c0ec8cc7042208c497185510276404c0b488490836369446f899b2fee10e4650413b817e2c2c0d785af090e4b8c0d987e1034602342bc813b03ea202496041f583461e3c6668799017e2c2c2348cad0b7e46d209dc78f1db61e743cc8a99053204ec0fa870728ae31fc65f81072cb508c60d1886110ce1f0c3db93cd19363334c0d94811082324409183c70e46328419f8451217d084600d81b3017e2c2c0468a9901f607fc7d541d9803602fc585808d153206bc1699a912fce1584d7d828104261efcb1b85830b0a1ea425494ef09ea40dc24e805b03fe1af4bd58cac836702fc58581a30bea056c00d86030bf632e466397e7133e5d4c3df84a882b706bc0c3829b02b607c41f193730665068e66781a3036506e61e58c0e8367006c05f8b0b054606cc66687b7356610ec1f78430836702fc58582a303661f0ca66921d07c607249338431099615e474a41b3981e02fc58587e10546333c0468a990532326cd3a8cad036636bc9448169031a476c0488c911eda0dc41188ca10832331a0d9c0bf1616023454c8c9b199e0fa46488773048e0dc465c8ca11b6a531c66341a3817e2c2c0468a99035e061c0d183ef07d20f8c6078ccd1922326c1b89a75194232b412584370c2e03e20d1c0bf16160a6c31a40bf817e2a640718ccd052e5d244d788c3181e0f542ab411587aa303a05fc0e3199a02fc05c8c0f07ae1b141a240bf81c602fc64d8ccd1206303a05fc05301c6333405f81b92e9226a44bf8211036632fc0d18c7f022a0764241421180a60cd463f81a332ea32fa0d1c1a3285906ce0298e5d3382) (q (ReplayFast.packedGroup 6 0x5f8c60740e181f63eaa04ec0990c32445c22880ce812b01940228a89037a170c04a8c5b01325f344d688d7013a60fc0708c5101460604c398f190c3224ca070c045012a019404e8c2f2ea230e454485c32f9a26a44bf8c5b01c2319c9b794cd31a631b42438c6109ba14f2070c09d307e01145448065037a442414c89bb2e2a24cc3b5821c813b000403285c3222a011454480650b860254be689ab251a316c04c829934ca2e5405980db18da0ea40fe81cb045d025630a8095345660fa04ac09508f6185404e879d015263bc1c3858c815301942e19114813b01140de8095013a2a2407f8047172a30bc2148045037a025404e8b9500ca24cc2e1910915120a644b38c4303f608b49479550813b11ec30a833b053e221c29b9a31088a0fc44b39485263263dc9608a690f3220244038275258502568848c51008a2a24253943934ca03fa022c095172a011463a8111008e10bc04e80a9362e019419a986f2476307461789a9128a55346218dbf18720f3487b40a9813a011463a8095172a011c217808d24223fa40008932813b011c04a8b95008a31d40548605012a03840228c75172a10bc074928d1356044404a8b95051e011463a9a810b82027462840e9811a025421a8933185e0cd40888b95051e011463a82a529be0b6411a826b03f231b4065881708a2115cc3782f900ca03a46dc9777135a0f1446b8c3903aa1ee41de8069311103a608885b71f1d038619a8c1d008a31d404a8b95085e04441478c430ffa55344a6894513622814228845710f61814d40923b105e16dc032876b3606319a054c047066a30740888095172a0a3c0228c7518b6026407080a9086a504462140a98132011463a8095172a0444617979111ca245418b4095812a10dc6218047008a0cd460e82eb015203c412a958f18b60ee404c90b28153025421b8c43008e0cd460e82eb008a0a9404680a901d20ee485440e9812a110492c89f0812b011463a82a50222023407e9b17008e0cd460e80e9012a03bc62180a9084a0bac83996cb307d03be30b8194812b03a407e8111362e01942e18297008e02540228c7518b60ee404c8fe118863454b9491d481d303f419a8c1d02226c5c03285c3052e011c04a885f008a31d407880e901de04dc62d83b9013260dc7f089a918864a4cb8482e9179251cc63040fd8172014c908804518ea023419a845b0542307402386890376045c1dc8e4504a66aec6214045910e01145ca8613088a68c430c8147017204ac15080f1093249d2022c0fd185e011c088842902de011412192111fd1011608880fd185e05bc0468451021a011403a410d88a203f461781111fc660fc1e28c390f721f9a085d1e10bf231b207ec0013185005600a801d059250ba069c5c301fa034c55e40fd8b86315403c81bd024a028c78b40d3817244541ea8c54815f1c3444094d6811319b4091405b93fe14047d2404f835a55d2022c035076a391c2ba4031806a487a012c037001e5adc3f992c71baa4964323864b004a014c19d864301220a8c0bd8dc70046011401881c9018e22843e2804f06520bdc1ad817508ae09dc2ea404f80a60cec6ea8647258e5adc0c1961280630a8c007803703be00c2022c135269d00c611486ab2d89009692c92c72d6e003c3f98037004a0af404f801d003e016c02b8031014606a419a98c301121e84296804523361ddc2d284ef050e0f5c05a929f094a0b6c82440458fe6473489496a13166614c03786f5082d00c615181ab2d86125a012d6b7004a0af4832800f01f900960578037055e5adc8e980012256009483282db017d0096012816904f6458c1bf90e92d6e474c02984f31f820164139907f031242e405a91cf2362241cb554025806e009490791d2804b034c1399065239e4b1c8c9900b006216a48d1867f006e0ed40228053263612b4086804f12b244ac4b28173004a124c32585e081fb474c18287f3225603ae16d806481a700dc90791d3001e44ac05f82db20ca07249a740bf860a01fe3f9806480df023419c936280a31dac3e98432808f03f410c813f008e2a640ff806f161602fc661821901f616dc7d44047808e0f040288053062201bc03f8b0a80a3011c0378b0b00a201fe08a8ccc80a304fc65c80fd0c0601bc585828f017e330c65685bb0c4e26a44a289ad11ae011c1e0888b362e0cd403f8c0f19220f243cb84431936333c1779358808f01bc58580fd051e04fc65c80bf1986068451f8a3d0b6e180c0a98051199e36e443d9263135a26a44d5816d02d6235c4a289d327fe034c66681a308961ff4693955928aa07ec2139215143255fc02389e681a70a3c2db8db9135a235c9ff89ab12fa26a44cd89f7132a498c0b5816d10f6180c3d295ed0eda1dc4aa4979f325a013425c867701d6157c4c7898b0026257c32280d308ee138c28f40eba7ee17f426f849080a3054c64880fd027e32e430180bf198601bc58585b7051e068451f8a3d103602cc66381fd036a333476d87a5065a03ac883812d2c9a26a40b6816b11ae265432d897f2e7a5e7c028877f009a12e44b489e709ba67240859a72836b054c648879d01fa04fc65c86030886221c05f8cc300de2c2c2db828f36222a6442186272596076c656415381fa04fc65c8603017e330c0378b0b0b6e06840b7938281fb006c07e8ccd3262054c667844502b7) (ReplayFast.packedGroup 6 0x37c8bf408b816e3e4c045917f0176037e18680de8177022c6fe9181001e3bf49088ff1001245f405d904d05ba00045ff836f01bf114489840bb8116000419b84888117022c8c09103016e1cb48bf81f7017645b47d281db066e491c0f089cb34d2249c00d80df0e4244c47f88825333604a20edc0b722fe3e4c19c830b212e01d419b809a81770cdc05d4129ac765ee44b88e8319a102ee0fb917f2302440c05b8f930e5a1ddc0f0909734d20c2c367801b01761bfc4e5892701be44c439083091fe25ca486a40dfad860de47f890d51b1a0e5c1cc95bf209902ee00d81f7230202dc7c983390a120e1406f81ed017644c4b6183791fe24b3486a40bba2fe460405b8f930672106c16388251fe22a74ccd897080870dac1b4918107263fc2008c0270782399c00890a9238640248e38761055202ac0949059074a439c1b380bb008504a66ca895b138a2564900845f004e0b7402596cf08123674af0888f020e04a20ecd3d929aa4e2a0ebd1150fe63a548db80eb20ad027e3e787f319a100d601a809f00b207940468a2120c6061c0ec8439110e075c305880b067621042bc956d1a2636b20c0c883030107660f281e9261d075e8318a571442085a0e2ceeb1d3e3c741638e8683772c9c5ff41b98e1e1e520dac6f30c0266f200ec01d002e0ed20d6c87f0fb24cd431540bd817a65a20c7c70d031d06a677e81cb1fe1068e387818f90fa1cea0c4d9db24b5060699787f082ff061c103417d8f4e0f343ed417b81d21c4a0acc299336e1b5c71241538c0247d20a3c0f302421ca477188ff040a149c12d413f90f61804a78413785d64f74bd181fb08462134a7d41358196508a096c84d10ae1cea095d20122fa4134b678efc824725f4418854a81cb097c0724119965e0f2467a4117885a0b42030c32b1ba60182085c3511bb22ffa05ac10b016a3e3208ad071060e3da2088d5ad25b23362086c3d32229042e05a909081ff0424386827c812f05647f4409595c22ffc60982b9180901160228a89012a31d404b80ef81d2011a04bc0ef0002025a054c5f90f75025e07f810b15ea025c054410b81fe2e5414f80ef0326025c03283e91b5e319c2da911481ff03bc5ca844101fe0a7c0c9809700ca011454483c102162bd46d78c670b6a07cc03483a8821701140778b95088203fc0c98047012e019404a8c751512170c1e68c391b7e310c2128fe903960ea207fc0ef008e2e540228a8901960374c388c5a81df2e5404b8065185e03bc1e983c715ea30e407ec187039103be023809518ea30bc215809700ca1dcc0228a89053203bc57a85c30b4e17e4636920d2e2a30e49b78c6681df011c04a8c75185e10ac5ca809700ca0114544818701de31b43fd817f18b6185c0e4824b18720dc462140ef812e019404a8c75185e1dcc5ca804515120a64105860d05a65c54633409d830e046204bc09518ea21ec0228a890532011c04e8c5b0772026406e81e701d226ac5ca891313a6025c18a94dd2ae20ba46369a9b18850276077826d013903be077809d813a31840228a89012a31d402380e9172a21ec14f80ff18a203f4b5f85c10b662bd463383ef0c6903fe30b809518ea0114544829908f6505c29480cb09b652ac45e88c312fe26bc29e9555090e31b4d5695052fa26bda04ec0451512025463a804701d22e5404e8617012a31d40228a890532314407e8133118626bcaaa902f18da16cc63384ef071503f6022806926fe0602077c095008a2a2463a8101020e042460e8c610e52042c0228a89021231840838c1d0e52040407791e118d903be04a8c7510f6011454482990c5626a44cd810918c2041c60e94a527e903a6302818e813b505c61192ce812f31d421581c4812b025404e81f5012e03a422280ce81d302543c78097108a310c5ca809d03ea30bc07485fb040631b2074c045151203fc5ca8047083a0a649e79281251a25344d58a5b0c5630e442682e2813b025c04e8c5b0132011404b809535d2660c05181811e3102760228a8918b6011c06e8099088a038204bc0950f1e011454485f50c2a18643058c5b172a31b40fe80970836110c21c93c935ea30bc621884d129a296c0774097808a186430a80fb012a2e545448c5b01b6660c49c8045014606047434095812a2bd49848045012a2bd404e80f1172a44240328a89185e0a8c07e80e9021a259c62181fb0222011c2288075067601a404880971d6e00847718c612d7e13142da81691b5e319a088cc43185e03a4d5b83e32582212461c959910160cfc31990cc821b0114544829918b6026406d82c481fb011404a8af5013a03c45ca910900ca2a2414c85f50c2a182c62d8c6d01b618ac0fe89ad135e61249e4982b13ee230c0b4836f0ffe05f463340f1830e18642228288813b025457a910900ca01145448c510b7e55444d48945013a316c30a9309185e03c40c3829b087e310cd18861307c6011c6368c39083a5342078c09515ea01140328c510b7e027462d9309185e2a248849551135e230c4d5928d05322e5415180e9008e03fcd9c837d075252ac636826d00d23184558822d04fe05a40f740ef85c630e2074c429181d027604a8af52612019462885bf012a2bd48848c2f013a0f041e38c39346269f45ca924d008d027661780450a1202640328c510b7e4424544809d172a036c070860b18da))) (q (ReplayFast.packedGroup 6 0x16e30c8bdf0c2a358409280db01f6001a028c3350172338c1218cad087204dc6a9403d807a02cc6be805b017602f408d8d6729ea11440288bde80b702cc6be887b00b600f414c8d6103ce18040ae89ab17be274c02884371aa6341cab8411b816635f401e812501de2f7c02880bd000e1c9c03a40bd819604a205dc609016635f401e8a4d149e046c9f58bdf02f6354a059c03d024a184c12680b3042665a400340b38166114430588910ac235bc2a8803d0c260934443880b35e621046bd8d9f0af216641d49aff16ad02ce405860b2581016e02d8d7d0c2602cc5ef8d0b0852011a02dc41b007a01440778bde80a300f410c820b0c1a6b8c08e8e491b022d5cd8c885f1a1635ecb2383d30c3e35ba01ecab9002f014c05c807480232f7caa58d7c8013016c00082b10c92014c05393f900a237f49088009008202f42378339024a0cd405c845104ae005c25681c51c32004401e851b017504ae3a68751137103ae228805b80ea014e02980b92d6e09a40d880eb00b6014c04680370b525ae4436997281d7016c02981412d6e023419a95750b522de4203997304fe21b4c4d81d680b74b1cb5b808d029a014c09e8141258e5adc0468339080e1694683805b2f92470a056c0ad04c502de35d96bc80e701cc14e409b819668f203fd5011811013e05b833706721cb4003829500fe03ac09592c7001600bc05e851b02a20e244ae89cd2482026c83b804f1c322de420996c3215641b4ac28fd0809f4b1c00585690c6e05640b19667009e09ca0b1d0a720ee408416d8e2a82a34b1c19c84ad02a105662b486370d9e429c83b90ab0fa21aa2095c07f00e903ae03f82952236470c0f0969d111a1d0c03a8b7905864684075905880ff0a5419b800700024b1c03f8dfd246a003c90882b100223c7203fcdfd2422001c963800b0a3600bc00083370e5a48d42288e190ef600f67e890ab03c64212003c295025611bc00384ad2f5637740ac808d32e1001e02882950e66398c03f87331f62058c14a80511cc63dc47d68007025600f416d92591e923ebc9a7827302ce3cec0bc93671ec620941bc8f8082cf5ca445a81e510c25b120b1c0511ee20d741b692511e75056614a812b08de12b4bd5815183a63772028c001052a3eb4003812b08de4844a10800f05620abc79d8fb11d0e5eac325801902b205e41cb83571ec5001e0038fa902a23dc43e9805082a305447d686691f5225b40b98f3b039a3a1a0a8c0071f521f3c3ea81511f6105660958d95081225647a48927074a36347b14007800e3ea20a6c4ad32e23772003c0071f6205340a8cf711bb63a1c0e696e11e75053600380519f62073c1c98f3a800f05347b881d11d0e073c79d81bd04e63d247b8812b0b5200c47d08f81095e0dac0038f6306fe4e5c028414d837a053474381cd24223cea0a6c12b08de08ac000938d01e904ae9638f9282534b1cbf541158416089c2358279287d00f601e8fac81cb2abc968804681bf2acc2fc8aac804310b42c5401f8042007c75b40d78336067444f40bd8cc2197414a91c2817700bcb6e40a19bc25cb204fc30d0229024e37b8e98811718249f440898b92150c2fd8b98810b1a843528064810301ec0ac40739052059a02ccfdb16650106963800a807b3dc416f8e868047116c22c840f064e0f74049401786760c04b7b81508017002c039804121aa00f404681250016005c8818e552302008c82683991b1a24bc49488af2412020477e96b70b5245f416d82e48047005c881804121aa0d7c0118f93005a05a401e808d011609cc77e988903520164042895701424d2a042c03d0046023413998891dfa002c72a91810082049400b910322fa3a0c16f865b00ca021405091e322cd016601e808d002e440c3828ae505be45f2020c03d00160de402083350911010600583790e0a45f4011803d082601047f880591dfa45d4c4481251f26005c881904d009602044539a8304c2560c56c917708060534ccc9096808301040b1403d801600f4039d6c31fe101660058379002e440c5fd8089230100f614a803c808702ac68c82f0807b005c881800b1caa46041b6808b06760c640118f93005a05a48be8e830cb600f477e81a905be019450983db1a8e459c49f91e3025500f60058e55230245f432d80171d06440c0118f93005a375492c841321aa682c96680648047002c00b808b24da00f40119741259e0acc19d864708821154cb480fb017a29642a580750466324cb3c821e80474b3c09e8efd24da45f40059915230202340118ff106f24354ae1917880470e34127400b802e440c0058f9324da45f40118ff109e604f477e82df07263a0cd8b80648047002c7c9926d22fa00f400b910302d2010c77e925916f205d4741807300ca0b6c826934f00b209cc1d7834b00460a8c52c4073b632660c15a4043802e035a005d17f22620c3400b9103008601cc04f8ff133365ba4b94839322fa3a0c32b90d523021d2c412877913ce25e40059595209a0bfc84b409f802e44c418680cb02d20b1c07280bb1dfa5adc5bc917d2302209430c809f22f102ee0b48017220601a40e591e915c20b7c14a917c80e7005c881870524b22ffc8be82df1df9005e000921122fe37f496782af05623fc48c08f93002e192405d845122620394039962d058e45b48bb86172d5102ee00092cf1f26) (q (ReplayFast.packedGroup 6 0xa2602786c4839b013c0e64287809e2f1a140c04f19e909f60278cfe84f7013c690411b809e046a13cc04f165d09de0278d2884eb013c69b4273809e345a138c04f1a5d09a6687847b1a35099e403950884c7198491c847884c332cc2158d108277180c09d4259820a04ca0eccb33035201e46194111854636bcd2d40178876005a073c1110d0a1a343fa40d7b396228cb1380d711f9009e36780ab004e021c44988a7115625e447980e707620bca04dc1d909b6026c48c42578b6e0754977859e84ab1a8c129d9b32f3a21646bb415f82be4da2127c5b50f4a34c41378228808718149c589ab13a64a344d48945136a21ec2259a212ab207eccea87fd31020334417874b293a085402188a2849b215ca584043820a010a121c0fb000d08f63c78e3d052a636211ad4ad0089007e00c801e8467198c5f8415390f6054a00bc3ef002d08c63b5832083c3061c0f040f7805603da07cc18701f108be00082b6845b01ec13841438a12050a059c187016611440538f7684530ffcd20400d803a129400641bf81f606fa111c29509b1087e3509898843b69acc9041bf834e001a01ac03500a504a60df805d19760364094421b8bf247fa05bca0f04da68f2046c08d18a9027605b809c80cf5d244d689f7126e170c43f83cd033e5e8403382ab2e65020e0418fe2842f54840cb4215889e041c46e421396b6084662a8079026d081e2b09afb00721622102c70d3139080e9b88c7880130024b9540518012014206fc00901bd039600480e4837700240dd4139801204e2085c009021507fe00483f683ef002427f41bf801206fa0a1c009028500fe004803e834f00240d341ed801207b20fac00909e507a60048f7283cb00246d841e3801237c20f0c0090479077e004967a83b70024cfa41d780124c6a0e9c00932d1074600498fa839f0024c7e40fb801203ea0e6c0090675072e0048a1c838b002450d41b180122a8a0d4c009156506760048aa4832f0024550419380122aaa0bdc00914c105e60048a7882eb00245404173801229ea0b7c00914d9059e0048a9c82c70024547415980122a6a0a8c009152105360048a928283002453e413f80122a7a09ec009150504de0048abc8253002455f412580122aa208dc009155d045e0048aa681df002453840eb80122a32070c0091559034e0048a86817b183408e40898112150c63840bb852a1fd2051c0b300a7014c05140b98f666804c5640b3a4b202cc00081aa816700dcb7680b308aa125a059c03103d206aa054d6a1190e327c65792a51955025e03c806e811b002453f8b8b01d23012037c5f12e91016e29482230a650156080826f2bd1014630b93f10e4e4dfa01ecd7f01a62d6a019c0dd027d005e15187b7093d004601e801700a22f7cba38cad00220f0405c80011572342c1268429014e0852008c011002e00ccc778051002200cc1218ab9049a6adc5ab8cad007a5d1c5ef80171a1610a40b780971f0d00ce6568011007a0144ba38bdf002e35f4217805500b600cc0d58ab91a162d5c12681171da63e1a02accad00a22f7c6be842f10f60044149803d2e8e005c6ba953b09ee032c1268cf306162ae48458053066a0a94c4492c7321218c2019c011006606ac5ab4033aeaa16dc0cb8d6e802301440758ab9049a011c0198d0b01d62ae401e8d7500a22f7c20d8da911ca230ca558d6711be266c4a280112e8e005c02a8d7d0e46354c40186c70b5a0b8c932941905d2338c69f833d09b60f8c91785ea80ab00f46ba805117be106c6d488df1336015400b93f709b62222019c01101d62ae420d803d1aea01445ef8017088635f443d82910ed64b1cbbc4011883600f46ba805117be07f45ab806f019637d46bd80330886065cbb08010806701bc0758033007a35d40288bdf0836032c6d4928d13562d5c1499747002e342cb90816f1d4611447f181d10c4d01be0758ab9007a0144ba38017049a3eaa02ac0091ac200f4028974717be005c55c80db01c1014600b803d1aea01bc6b08051011a061c55c8cad04960a646a9880307da106c22294051af9014600b8b5700aa01446a98209049648446c09b191a1635ecbaa810c80a3015400b805104be02a40539a308153005c02a803d1aea01bc6b085f71afa011c679842522b501565ab829700de00f46ba841b00a901465ab829700de00f46ba80a900a201562228d7d1a0e32b402a805b09ed02a60c98d0b083a011a028c1931a1600f46ba806f1ac217dc00b80512eaa4542037c06f1afa68c42229211014e6032037c06f195a0a7c00b8055030e49c41258d530152342c6c083e9018d02a60f883ef07c64aca037c05313e101565ab8297007a35d42fc87fb053e005c55c806f1a16064cc98844129825d546a980a9084a26a4a6489450ed60152037cb57007a35d42fc80170856169c6bd888b00de354c125921134fd01be5ab803d1aea17e421585a71af62ae400b805108a2028c0228079079e3b72028c3f306ba0a7c00b9485330e530c69f4017802e014202dc0b900a60c440374051807a35d40288d7d0ff621ec2fa8ab90532016c6b080bb33924cac6b384db0a96338c08380b281770a6413680b3827e0374023405b8c2e2f7c55c805101de35f2028c61917be18546b0805b157202345ab80b3107e20f4028806f0b6e35bc05c9b028167016c55c80b90485) (ReplayFast.packedGroup 6 0x98414f8121185221bc566819906a2660cd8c9987000a0f046789aa31e4a0e82039c81b018217d430087bd1b06082c08e9b19010a46e201dc0c1006e045c039816501de024c0bd83ed33060d440f485bf007609040bf819c807751ec01d8e2c8127030401b811700e6180437a81bd052e170c0ed809301420d44349876b111664aa039c60102ca03bc37a8625041e5abcc4c89ad135e06c442c870d0e1e24dc4ea8125027e048414f886f02e60664566835133066c64cc3817b0782065c0e097d6806f1bd40b2881b018200dc8a4842500e603bc0d882092372030c0bd81db0b860d4411a94168187185cc7f403782ca206c060803701de0674061817b018e032406cc5bf08d90326061817b0dea6264350846c818f17d4d7080de81871bd444099b7135e2754c73817280e7030401b803d0116185c039408bad02505a01bc6f5007a03048a480c3006e0d4470e808b053a209c3eb4037b6320a1401b40c381821bd48a48425030e022c2fa85f931fe092c1058cfc8117185c8df403d853200f45e586f50116030c2fa80c71782278c09a8b52818f00f45e5808b018617d437a80c127d62eec212914881872f2c440829927160cbca37870d17664fbc5e0408b807a2f2c37a8881053203045e29aab2aaa0cbc05099bd135a26bca37870d0ed61a4c4ca89d517662f045c386a5159a2ef41a8991b2a02660c6a38bc3090e2b2c6268bb8807b220406080d92856030c0458d3303fa17ec507937123e605a466d806918660764055803d2a8e660cc8d950119f20d44696848707961032045c0c3285613bc063808b1a05031e061942b286a4fbc66d40c3a856036444085091a4a038c08494a729564ebc0af949305761a4c243826900621352060c4510105028e492823e81231e3cbb1408f811e349410d8d1e811f1c3404889e1011e4dac699409191020a644d888c5130a18b431594ab24b64da49ec85f51b06032c25b84db12323422047c1090e1a220414c894d13c24dacc97873b1492292c68186f10dce112c1008803283a49944de830b0e9e19d4071815f11d619143e5859307361ec2042c2ad05a65752041c03100e9003603a800d00a501862b0822704fe17b202dc567023e08e432981b280af26444cd9a788073186c01f9452806f04e478e4031801a028a012c6a70109007e3879ace801f14a4cae8532801b2de400780312d6e00940e680370566192c92c8305258e007cd5488ad0072003415a8e5f1cc60c34412804718262c3c1668166807306346e38110803f003c01896b7039a00dc159864b0c8e496418287f3258e190c048818d1b8e0a8c0e4805b02c236bc3b297fd0f8a03ec731801f058e0ca45c88e5e80635adc00792c7006e0acc92c86470c96018407a400d806e0ed402b81d7258e00c422a8039001901860e687f300ca06346e382a32612031c0b08daf00c236f4bfe808f025203ec7bc8fbd05b63d3a02dcfe32016020c3e99010803f444406385892c5636bc00f856d019100fe22298f70c261114d18829f0182647c98c80c327ca00fc079921100b63f9476f40c3888a520498c8613110e0a7c79b80c304b9038e13a81a92356349206bc17b01b22b2a055c1a900fa30ca014c03d042600f45ad8011110204dc05596bf043a35ac1379441026e041c673872907820a64008979d135a2654014888b08ca35cc05d87a300a902ae01e8b5b0052038cb35403d814602ac16b803d0bea0d0428e8d65258e14ca055c3ef005100f601483ef026e0a6400892bb135e230c4d5928d289607cc5f18169142e32c201cc2071b7900a66bf803901ae6c7c01e921d0ac235e401480fd17c500e66bf8d430156350c6bf813700220a6462a89030d46246c5ad825319ce6c7c0c18069276235ac39481210a9a04dc008829904a66c7c0d78d430f4e0a9c0e78039031606146bc802917c65f741924185840e15843b585850bea06b20c1c1af026e00449488be3005235e4d7d848723c6060cce38d6a8307060c25081af05460e9c14694ee81af04dc0088d7f0532035c345825281af04dc0088d7f18aa0f441668d0f16b632c410880d717c6028c0c2421185460fa410884410355084609b829900222f8c5ee851d01b235940c68daf1ae66c7c1278229090e0404084988b1ad5035e09b80d9005235e4008888127ce4f7c8f99a3d135a106c50f842904de24dccc28d0f067a36fc6a1821116b6199c6bf966d01570f2c62a40298022220409b8a5314a217eccdd89ad135626bc4ca928d118632c406c93df142e47ccd1e8a1f085205a40348029020604146878dbf1a8608445ad86672a1a35fc0d79b1f1ae64e242aa93da80932204cdd89af13aa230c4d48945252626d40fe85fb0532113c3879a55020e08543e692bf34866bf4a2c95732cbe012433c80ab01aa196406b8026846b1edc076c0f301da09120dcc70d03710216042804481831854017c60b018218642bd857f0d9258d441f881b01f608d400d800700164094017851b04c508d641f8e1881831e6441a88390f1212a45fb80c0809f013c11a4011809e0042072c04f01c900d602780348233013c08c4045809e01120ffc04f03fd023e027808e804b013c0124047809e011a15dc04f08210ade02784148557013c1a942a5809e0ee2089c04f02250a8602783d6853b013cc4a4291809e641a147c04f307d)))) (q (q (ReplayFast.packedGroup 6 0x5cc9e09501024900ae00580070182001411e835100120a640159ad5324266c44d689af132a230c01982b7162200bc5968b2b0e520d443d281390072015406b81308067001c0608005047a00acd6a9921135a2654005835100121bdc03d82cd185200cc6158c2d2f3e121ca8080070182001411e9ad5001601a40ff870509a500ce0608005047a0d44003802b35aa002437b82cd185264844d789d5118602bca55818f09b6032c1dd829c8057002c00380c1000a08f41a880090dee1bc42c7802b324266c44d489af12fe230c4ea803300f60b340358c29006e30ac9b494ab344a063cbd4830b2b1a259407b92d7210241fc81e4037806e646c6134037800e0304002823d03fe125401c81712d46074c70c4033b3620d44588802f1656646c09c402f85324644572402b801601a400380c1000a08f400486f71c3a575423d82228017001c0608005047a0d4400486f700163874b7a85c32baa05ec14a8299355a05ec243849528ca2caa005c0070182001411e8351001605ec14b9749042e26bc4ea802f299a121c261802b033900be00580c1000a08f41a8800702f65d244d688d7052e002437b8117032607940d0855103aa05a430a92d70b0900ae0e68173001f646c9e0812480170304002823d06a20024cd8800f0751001e017802b037a0304002823d06a2002437b86f1000e66c400783a9045201a408292d700664a8c005403385321a8c03a83c104a5003e065830d096200c496b870520fe3bac8999147014a410a003c037006600ac002800701964df40fb4007800a00dc019800703be078c01d8615052a11ec007944e8077077c060823d14aa06bc30a9ae729024b8c2bc82a30c7a07ba01bc1bf0067002437b8033000a00ac0788d04805f00ac00280090dee03040ce8117005e03bc30d820c805f002437b8117005606740608005047a00bc0f493510c2a6b9c3cc8807258100be11e8351110235144d689f7356e0f8c0b983c1032e1a8cb8c402b8182001411e8351005e00dc0778293005608da01bc0090dee00bc08b8033818200144e3861b030e5a0412f402f8182001411e83510b7e1a8414c825300570f04d5b40058012001444080c1035260bc01e802b057600bc019829b006e03640d49921135e230c055812e806f60bc0d480cb061a0c2c12f936d0bea1844681938b1d8234ca019c2bb03522204599943900f60c340298eea805f06a40b4818701022cca015c00503520024c17803d0dee1bc406084ad0c2e11ec01785332a06002c065847112b200ac1068b3300b2170c85e83508057292c52481a9324266c411489af19b6040c08288c31dc604bc0a2802b111d00be004982f000a06a401e86170182349401980cb005e097c48c9ae30416064426d80af08d60162019c00503520424004982f007a185c06094ab045222f44bf820d27b22ccc02c84db0b86246411a8350805f00140d48009305e00f4065830d032a023a009c1091102026a004c0c1001217d40178033002608340028033035200dc14c9a2d1a4a624c42c99b119b62ccc017991b1a5a06841a74037806600145998009002600bc2fa80c10b8601641a887b7006e1edc08a94e90ac20afc03091d730221b6a01bcd8308f603b42994033818200242fa80ce805f0304017823d052a0a748e1402f800a06a4014802f06a21a842df8ce4805f002400980050052030461980ab0d4a660cd8c829504563cba009c005035200f43de4009800a030401799bd0012004c11e80290d4a30ca009c009005e0a74cde4009805e4e2c4d789d534721c34383885710b20a64440946f001200140608033006e08f41a88acd18520014004802f053222049c5946f3472216442b87070e1a00cc00980379102336c6928d1b27de646ca8081211a6634b424388ff1a62136c135932a806700bcd1c870d0e0e0a64440938b28de002400280c100660d4411e8cdb1a4a346c01e991b0242016447f91bf0a4e05fa019c02f271626bc4ea99bd00122b343e78c29238e004c045803c805f002400281a9022e004e30a91be801300140608013035208f41a88037033a00240658143005e62643518172805f170c0bf817a8013001400980c1035208f41a88037033a142401985510076170c0f4817b26a24b8cd1187e110da1c64a408495005e1e6400482670af6094201dc00500265abcbcc870d0e1e26ac0928123027d00de2df821e806703040028013035208f41a885090066038401b80ef007e00ecb5785c303d205ec0d780f880771c1c386870f024a04fc090854f090e12540c981e90b365e6201bc24d32d500ce00280130352142401980fb0c163eea019c03f2f05004e4408299271668e4cde80dd23ea26b44d489ab136a51bc42c88570e1a1c2c3849a3d128a266c489897d04da09bc0818105000614842918463097e197401b803b0bb213b48b7897b240a00cc47783430762004c3ab403bb5da25cc276403785520c4a009c65d097e118c01b803306260aa41fa8013007613b44bb8f9f138225641198d9502a900ee2ec855913ce08ca01bc97b13de13b411985d88067243c17a8312800b220406081650dea00dc01d829900e64e2c8ff9a39337a02844d689ab135e51bc21288590e1a1c2c384865b11ae24dc489897d13aa001406e81530066148c0818003097e0c4c2e582f4800b01745228cd519f6) (q (ReplayFast.packedGroup 6 0x36d49f593e9191a322c26d85b7015d005e37986e30dde4e2c4d589d3251a26a44cd897f1b4a36a43fd988327ee00b40b580cd25ca5b7c3a489e71f3e261c479888f09d215742469368802b0014005801b02c6001c019938b13564a344d4899b35e61e3c11e8c8f1eae106c6d28da9190a05a40d397f70c2a161a008c0050016006c445800915fa058c0038033271626bc4ea88c3135a265446b8299147228ec4408bff03761ce439b80a1002252bc09788590e161c24349869d0ed609bc08180d53256095c646400b911600140048afd02c6001c019938b135e27544618299110208640158c9517fe06ec097800b0e6e0284349876b001f351cc959b2b346e3232005c00502c6002457e800700664e2c4d788c3295e040c64a86ef0de60dec0204009800a0a8c004888b07de005c9638c8d0016003c00d809d290e321c0739271052a16cc1559374801f00140b1800b192a0024cc1841b02ba322415192c7002e0fbc445800700664e2c4d788c30532220403a80690266496c080826d191602ec9a3805b0f6602e40b4879334b5002e00483ef052a6ac2004c00502c6001c1a8800b191e00e464386a10b7e1f5c3b581a5000a002400d8351002a058c0038039190e1a842df87d70cbe00cc9c589af13aa0814645800b191e06f451c8a3b192a0aac3b688250c124fac277800f08924502004c027000a0d44003816300664e2c4d789d50072321c1028c8b0242002c64780150546002410582ab24e20a2a01cc027000a002c6478351002a00cc0b180070072002430682ab00264fbc6454039800a009c0058c8f06a2058c0038033271626bc4ea8bff0d464f0464593ef034e03ec14a8fac804f00140058c8f06a200540de8163000e00cc9c589af13aa26a44a29293053228e451d888118f2080c3879afd28b24afc4f581a33206032c33c804b0d366afc1c2802680170d440028163000e00cc9c589af13aa28e451d800b003600e463c9903009100e61a8800b000a006c0b1800700664e2c4d789d51352266c5ff86a3278204b464594a5358900560028163000e00cc9c589af13aa2b345ff400f8de61b8c007888111e223bc4589205002a53d4d1e810309d100569c589af13aa230c4d4897f05320354af28dc126d24f04ae7925a80170d440028163000e00cc9c589af13aa26ac4e989a91336251414c8187001232543fd882b0016106c21b952d25ca3214155876b0eda5fdca0c941d0c2e1544aa98c87313a640c38589de801700140048c950ff6061c1a882a302c6001c019938b135e27544d889a90532220401c8daf1c92323414188610f4a015c062855118f22ffc00586a3159a01dc3eb82ab002a551c3b58617301a554c31e40398012061c1a882a3000a058c0038033271626bc4ea83e317fe042c1608acd278205fc63c82ab028e322a004c619001100ce00285f5006600e401d803d36420026d18844507c60834004403d807600e4019800502c6001c3099ae3357e122c64a80cb050618041148c890202028a01dc03900660864002802b33060fbc04e8c9536425d640288601191100e6019829f043217d400281630532001c57e803900563254d9086010416322408a8c8d0b6e0684c9089ad135e235c46181bb025e075406593ca8073001457e8163000e00de1a882cd17fd00ce002801b1dae180c2fd8c8f000a322401b888701220d44c3c876b02c6001c01987d6806f001444398790f32024414183ab302900ce0028513000d00be0408c86805708f4222801a802301b412c400f8d2a1c2cb32400b800e00140b1825517fd0026002810a800f011c002c1cd000a046c0608045000e09cc0048351047a660c13a831d04f10026002811b000e09cc06e8045053203043e3887f001e09e4004828701d2180c13a862b347a47d4d5b89ad135609bc1e083e3126e4a3414097a30f4e070413e82210359002643f87c702360a640c38009135a26bc49b89f7118604bc098806904de551c14082e70f4e0f2c0e081130fbd002643f82990c5617d41f64007800a011408d82990182001c13d81090012002c1a8887f05fa00440078279005626bc461925b295601a417380e48057001408d8299018218ac2fa820d050e03a4cdd8275358609c2007c04505320a3c04b400b8236042414c823d330609d413c80e9009e0a1c4619b19135e555405e82708013001408d80c1001208f4cc1827504f20a44124400982360d44089887f2f9a5afc4d7806900f2230c13c94ab26fe0392003c005008a046c060800706a208f4cc1827504f221ec0748079050e661c08c822d346e0044c8d8276800f0014022811b0f8e001cc8d950104ee044c243854b0f4a5f346dd89ad04f2265415185a1284a066414083e3029d001e002804502360044c9a8dc8800b0304002823d06a2001c005802b02f65d244d789d5005e002409f8173001e04e2004c02f0182001411e8351000e00ac0bd9749135e27544d4897f2526170c14b80090dee045c227870f0582627401b8125285a51cc9da810f31420ba44b588a3106606c2017c0c1000a08f41a88007005605ecba489af13aa26a44bf9293135a26544d885c300121bdc08b81cb038a002c37386f11102064c0f281a10f4a5e7c243804d005e04fc227870f03460314c4e812b0d2a1fe44db84912fa625d4a39810f28ee03bcbd995aa805f) (ReplayFast.packedGroup 6 0x30dc007847b18822dc419f90f321b23404818400d8b860072005c007000217e4001816f002e034a000c007000600e414b8009095a0114000816f02f20a7c01686f5039a0c64005800d000a64c403285c3345a3f8482f813d0f2a0504090919f006636fc4378157092a018a006c0450dea0a5c215915b0c1a54b40694001800e000c01c8297001201149c589ab13a6000400d800d083610dc60187fd30da4b94603876b0c2e11ecb2c858c801b001c01c8009052e0004001801b003e300c3fe844b008a4e2c4d4897f135a265443c800d330e004c0328c0b2f3e1e9424389b90e1a01fc0e6400d800e00e400482970002000c00d801f18061ff4022938b135225144d68937132a26c443c84ad180200341e08023004e302ca1280410372553a013cc0100721214032806707e1008e001801b000e5a940329931017a0014d6b8c0c803f0a7c022938b135225fc1048027006609740b481e100ea0f04b4d8c0b002630040cf910700ca222c14a857f3255004e02294cd31a6121c9b48c08800301149c589af13aa66fc37a9b45000a0284349876b000202fa003c00300720a5c0158b99053e002c0038013188e0824013803304ba078490880748027304c0e6801301d601149c589af118626d41f9801f2956008a00fc3f318260734075801f24b6008e0118c64803f304c0758069024e01d4ce5845b187a6a74017401383f209b414f804501d622046099a3d0196037412e861718bd001e005800300562e6414f85f5001e311c225800703f2096c0fa825c801f009c0ca400b88a20032003c02b00062e6401c82970012001c007800b00c9003e015809918be17d4022888100062e6401c8009052a661cd8c8c3d078211eca2780692f4a5a3c11a85328017001407583d300de304c034802f00e9001e04c8c5f0bea0a7c02280eb110228d4c989a17321a01942e1974900ce26a44d78c3d12fe230cd4e88631dbe3194084925b26d24f649c788a300e2070c0cd8036800700ac00180191825000e01e800304320024256802b0072011400c805f03d628bc518800f001601149c589ab251a300c0038065003e001416c8c0d0026507c604401f87d60a546e24007808a61bc00380051b7e3002005d45b135e275446189a92526181443c870f003e6bf4d218107257e55cc19186590cf24bd44849209138a589c35683cd0f4e170c0054003800605d40748c0680070114001803d808a05940bc4009807a014c00c802b00720114046801b00be05e45178a31182607440f5809505722204a1c8081019605a40b582251d1a0024bf6403d803200ac602809532620042015c02b008668c40248445047a01940088613005600e401e803f039a01140178c0702f23034ba489a912fe0e44058402f814e00ba024c5370056010e0f6824280572504015403d80323012015c615007a019401c802b0b86033c2289114807b08f43c78451030100e600c8ae0806b061c019401da2aa1104228810d0009003e213800e800721ec01c94f30006041408180db29ea181405b82470532079c4d5897d135a265437981b5347202842918521003a215c3848d9512b2258c1ca89651f3e261c458876d13ba13b4043979f2f0e52c2012c4ad00320742010c005061e601c7ab8b70802300640088021004a011c00d8293046d009601888b6804300440108035095a009414480311e3500d60c38033095a00640238025051201a4aa3803500fa05340a883cb255600141f49118806b061caa380330032011c0128c0302f2300414c85bf2f3a4aac4d7800513aa4c24a86873724e20a92010c4ad00a6004401282890032074478d4011839a00f403284ad00325a8402382a12fea056415181af110201f407f8cc102420eb4450804300363a6c65d801108a212d40f88035000a5d640b48cd100423322008c01905420a240d5914708b60fa40088005085a3342021c0b3290d00f60e68019008e0064021806500320564440803d1a3a121ca808cc080870a640ac4041889a1ebc4de403d80fa546a01dc001000900e614c813a801f07ec43c860511c2003a01bc299045202b4129402f800a0a7ca1082b124a21924325803317ea0bb4d93802f0169006600c81cc804700b4c8240198106114400080a71bfa484415780051c32355400c83290e6a008a012c7c7004900d66d78035251100ce0138d14805f08c4017809f21a20c2c834402f84623d7c1b78f34805b41fc06080271c3100ae0029a6d03b9009e0538082803b12ec25f8400802f0a7c105860d036e01d406881d7003a2dd200ac42d228d004630a83b335cd003e004816b268d002e2279921336a26b44d4823b13ee480a003c00722d100269c589ab251a0a64021816d2691001e3d3844d271626ac4e989ad13ee24dc46b89a91102170c1e697a133fe5f7c0be978f0e96052c038869b2d9e23f447d88d1138224b40bb877f068e08ecd104005800e00140b1800915fa00dc002800915fa058c0038033271626bc46182991102002c00d8015192a004415580170376003c099812f24b61e4c3c28101044a322c0d9802e801f00140048007110206ec14a888b001e2bf200bc015000a325400882ab0016006c3e3800915fa058c0038033271626ac94689a9128a0a6451c8a3b002e323c0138c852ab24d240a599d5005a010a013c0050c12002457e8163000e))) (q (ReplayFast.packedGroup 3 0xec1ae83c1000e08f4004942100360a847ab9adb015100262288007047a000c00c845b00760d741f1942124a20a840104007800e0fbc00180290032116c228803b06ba50840e8822f0fd2128a003c0030052114401d801900360a8400a400587c60fbc01a84aa800700c40e384d8800301140038879000600e414b80090056000404c800b000a017400d808908f61bd40a48b8f03122a1414a96ba800b01140038001005600e4002993100ca170c96e85f51e8a082c6c04005800200ac00280171e8900160028007000217e404c85f5001212b40158039008a00b437a842b039a0034032888b052a50ec00b901704ca) (q (ReplayFast.packedGroup 2 0xc4000800308b2114401d835d014e00441f780251dd6508415892510c9600cca8f835919390006001845100760d7400c801107de00040128eeb008e1a9479780a71d1e49441638ea48007114401d835d000e056c00380030032114401d835d0052001492881d100663bac2108c9e800f000c00c845b08a2) (ReplayFast.packedGroup 0 0xc041852b0001000e01d80828003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40165 : (runProg 6 (evenMask 217) (s40165,get4 s40165 0) p40165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h82 h84 h86 h88 h96 h104 h106 h108 h118
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s40165 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3137 63),(R Z7150 u118 118),(R u1 Z3 1)⟩,⟨(R u15 Z634 15),Z3868,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1473,(R (R Z5195 u84 84) u86 86),Z1473,Z1473⟩,⟨(R u48 Z2362 48),Z6292,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z162,(R u63 (R u48 Z3272 48) 63),Z7434,Z162⟩,⟨(R u79 Z748 79),(R Z4775 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z1753 106),(R Z5325 u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2621 113),Z6721,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z300,Z3508,Z7644,Z300⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z4940 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1919,Z5530,Z1919,Z1919⟩,⟨Z2777,(R Z6843 u108 108),Z2777,Z2777⟩⟩,⟨⟨(R u106 Z492 106),Z3682,(R (R Z7753 u40 40) u104 104),(R u106 Z492 106)⟩,⟨(R u82 Z1323 82),Z5056,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u106 Z2182 106),Z5791,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2991 u42 42),(R (R Z6985 u40 40) u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3190,(R (R Z7300 u40 40) u104 104),(R u65 Z28 65)⟩,⟨Z683,Z4081,Z683,Z683⟩,⟨Z1507,(R Z5221 u84 84),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6460,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R Z191 u84 84),Z3326,(R Z7459 u118 118),(R Z191 u84 84)⟩,⟨(R u79 Z789 79),Z4813,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1809,(R Z5360 u86 86),Z1809,Z1809⟩,⟨Z2664,(R Z6743 u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u79 Z346 79),Z3540,(R Z7679 u108 108),(R u79 Z346 79)⟩,⟨(R Z1153 u24 24),Z4965,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1948 u40 40),Z5563,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2846 127),(R Z6872 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3738,(R Z7794 u118 118),(R u15 Z519 15)⟩,⟨Z1364,(R Z5076 u86 86),Z1364,Z1364⟩,⟨(R Z2214 u47 47),Z5862,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3013,(R (R Z7002 u40 40) u104 104),Z3013,Z3013⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z3224 u118 118),(R (R Z7346 u40 40) u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨Z706,(R Z4309 u86 86),Z706,Z706⟩,⟨(R u96 Z1538 96),(R Z5253 u84 84),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u49 Z2519 49),Z6540,(R u49 Z2519 49),(R u49 Z2519 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3394,Z7575,(R u65 Z233 65)⟩,⟨Z937,Z4889,Z937,Z937⟩,⟨Z1838,(R Z5395 u86 86),Z1838,Z1838⟩,⟨(R Z2696 u84 84),Z6790,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u88 Z396 88),Z3585,Z7708,(R u88 Z396 88)⟩,⟨Z1238,Z4989,Z1238,Z1238⟩,⟨(R (R Z2002 u40 40) u47 47),Z5615,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u88 Z2903 88),Z6919,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z569,Z3774,(R (R Z7829 u40 40) u104 104),Z569⟩,⟨Z1394,Z5107,Z1394,Z1394⟩,⟨(R u48 Z2260 48),Z6008,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3062 127),(R Z7036 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 Z3249 127),(R Z7391 u108 108),(R u65 Z128 65)⟩,⟨Z723,Z4737,Z723,Z723⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5289 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z267,Z3452,(R (R (R Z7613 u40 40) u104 104) u108 108),Z267⟩,⟨(R (R Z991 u18 18) u24 24),(R (R Z4921 u84 84) u86 86),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z1880,Z5464,Z1880,Z1880⟩,⟨(R Z2750 u118 118),(R Z6827 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3639,Z7731,(R u65 Z447 65)⟩,⟨Z1292,Z5024,Z1292,Z1292⟩,⟨(R u106 Z2110 106),Z5758,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2952 113),Z6961,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z594,Z3831,Z594,Z594⟩,⟨Z1424,Z5155,Z1424,Z1424⟩,⟨Z2328,Z6132,Z2328,Z2328⟩,⟨Z3097,Z7108,Z3097,Z3097⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3152 127),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u1 Z7 1)⟩,⟨(R u79 Z647 79),Z3875,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1481,(R (R Z5200 u84 84) u86 86),Z1481,Z1481⟩,⟨(R u106 Z2379 106),Z6312,(R u106 Z2379 106),(R u106 Z2379 106)⟩⟩,⟨⟨Z166,(R u127 Z3295 127),(R Z7439 u108 108),Z166⟩,⟨(R u79 Z755 79),(R Z4781 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1770,(R Z5331 u86 86),Z1770,Z1770⟩,⟨(R u113 Z2632 113),Z6725,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3519,(R Z7650 u118 118),(R u15 Z309 15)⟩,⟨Z1085,(R Z4946 u86 86),Z1085,Z1085⟩,⟨Z1924,Z5546,Z1924,Z1924⟩,⟨(R u63 Z2808 63),Z6847,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z499,Z3699,(R Z7762 u108 108),Z499⟩,⟨(R u82 Z1328 82),(R Z5061 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5806,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u106 Z2997 106),Z6989,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3197,Z7320,(R u1 Z37 1)⟩,⟨Z690,(R Z4127 u86 86),Z690,Z690⟩,⟨Z1517,(R Z5226 u84 84),Z1517,Z1517⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6476 u108 108),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩⟩,⟨⟨(R u1 Z195 1),Z3352,(R (R (R Z7472 u40 40) u104 104) u118 118),(R u1 Z195 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4818,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1815,(R Z5376 u86 86),Z1815,Z1815⟩,⟨Z2668,Z6764,Z2668,Z2668⟩⟩,⟨⟨Z364,Z3555,Z7686,Z364⟩,⟨(R u88 Z1159 88),Z4970,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5574,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2852 127),(R Z6877 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z539 79),Z3758,(R (R Z7802 u40 40) u104 104),(R u79 Z539 79)⟩,⟨Z1371,(R Z5082 u86 86),Z1371,Z1371⟩,⟨(R Z2236 u108 108),Z5930,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3030 63),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3228 u118 118),Z7352,(R u1 Z90 1)⟩,⟨Z710,Z4417,Z710,Z710⟩,⟨(R Z1551 u86 86),(R Z5268 u84 84),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2526 113),Z6556,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z244,Z3410,(R (R Z7581 u40 40) u104 104),Z244⟩,⟨Z960,Z4906,Z960,Z960⟩,⟨Z1848,(R Z5410 u86 86),Z1848,Z1848⟩,⟨Z2700,Z6807,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z411 1),Z3593,(R (R (R Z7716 u40 40) u104 104) u118 118),(R u1 Z411 1)⟩,⟨Z1262,Z4999,Z1262,Z1262⟩,⟨(R Z2025 u104 104),Z5650,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z6925 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z578,Z3800,(R Z7845 u108 108),Z578⟩,⟨Z1402,Z5113,Z1402,Z1402⟩,⟨Z2295,Z6040,Z2295,Z2295⟩,⟨Z3073,Z7069,Z3073,Z3073⟩⟩⟩,⟨⟨⟨Z141,(R u127 Z3254 127),Z7412,Z141⟩,⟨(R u15 Z729 15),Z4745,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5301 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨Z275,Z3458,(R (R Z7617 u40 40) u104 104),Z275⟩,⟨Z1023,(R Z4925 u84 84),Z1023,Z1023⟩,⟨Z1894,Z5479,Z1894,Z1894⟩,⟨Z2761,Z6831,Z2761,Z2761⟩⟩,⟨⟨Z459,Z3647,(R Z7736 u108 108),Z459⟩,⟨Z1300,Z5030,Z1300,Z1300⟩,⟨(R u106 Z2116 106),Z5766,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2958 113),(R Z6969 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z605,Z3845,Z605,Z605⟩,⟨(R u96 Z1432 96),Z5160,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2341,Z6168,Z2341,Z2341⟩,⟨Z3112,(R (R Z7121 u40 40) u104 104),Z3112,Z3112⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 Z3163 127),(R Z7164 u108 108),(R u1 Z14 1)⟩,⟨(R u79 Z658 79),Z3881,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1494 u95 95),(R (R Z5206 u84 84) u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2383,Z6412,Z2383,Z2383⟩⟩,⟨⟨Z176,Z3318,Z7443,Z176⟩,⟨(R u15 Z760 15),(R Z4786 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1788,(R Z5337 u86 86),Z1788,Z1788⟩,⟨(R u113 Z2636 113),(R Z6729 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3527,(R Z7665 u118 118),(R u79 Z328 79)⟩,⟨(R (R Z1098 u18 18) u24 24),Z4952,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z1932,Z5551,Z1932,Z1932⟩,⟨(R u63 Z2821 63),(R (R Z6856 u40 40) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u106 Z503 106),Z3716,Z7767,(R u106 Z503 106)⟩,⟨Z1333,(R Z5067 u84 84),Z1333,Z1333⟩,⟨Z2191,Z5814,Z2191,Z2191⟩,⟨Z3004,Z6993,Z3004,Z3004⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3201,(R Z7330 u118 118),(R u1 Z44 1)⟩,⟨Z694,(R (R Z4191 u84 84) u86 86),Z694,Z694⟩,⟨(R Z1523 u32 32),(R Z5233 u84 84),(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨(R u49 Z2510 49),Z6504,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3359,(R Z7482 u108 108),(R u1 Z207 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),Z4824,(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1821,(R Z5381 u86 86),Z1821,Z1821⟩,⟨Z2679,Z6781,Z2679,Z2679⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3561,(R (R Z7690 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨Z1171,Z4977,Z1171,Z1171⟩,⟨(R Z1975 u118 118),Z5579,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2870,(R Z6883 u118 118),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z550 79),Z3762,(R Z7817 u118 118),(R u79 Z550 79)⟩,⟨Z1382,(R Z5087 u86 86),Z1382,Z1382⟩,⟨Z2241,Z5968,Z2241,Z2241⟩,⟨Z3042,(R (R Z7021 u40 40) u104 104),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u63 Z3234 63),Z7358,(R u1 Z101 1)⟩,⟨Z715,Z4585,Z715,Z715⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5274 u84 84),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u113 Z2531 113),Z6580,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z251,Z3418,(R Z7586 u118 118),Z251⟩,⟨(R (R Z965 u81 81) u84 84),Z4911,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5417 u86 86),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u49 Z2713 49),(R Z6816 u118 118),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3598,(R Z7723 u108 108),(R u1 Z424 1)⟩,⟨Z1273,Z5013,Z1273,Z1273⟩,⟨Z2083,Z5667,Z2083,Z2083⟩,⟨(R u49 Z2929 49),Z6934,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z585,Z3817,Z7850,Z585⟩,⟨Z1409,Z5125,Z1409,Z1409⟩,⟨Z2303,Z6061,Z2303,Z2303⟩,⟨Z3086,(R (R Z7075 u40 40) u104 104),Z3086,Z3086⟩⟩⟩,⟨⟨⟨Z152,(R u127 Z3260 127),(R Z7421 u118 118),Z152⟩,⟨(R u15 Z736 15),Z4754,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1733 u42 42),(R Z5306 u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2594,(R Z6676 u108 108),Z2594,Z2594⟩⟩,⟨⟨Z288,Z3464,(R Z7628 u118 118),Z288⟩,⟨Z1046,(R Z4931 u84 84),Z1046,Z1046⟩,⟨Z1900,Z5512,Z1900,Z1900⟩,⟨Z2766,Z6835,Z2766,Z2766⟩⟩,⟨⟨(R Z481 u42 42),Z3656,Z7745,(R Z481 u42 42)⟩,⟨(R Z1310 u18 18),Z5042,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u106 Z2168 106),Z5777,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2976,(R (R Z6975 u40 40) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R Z614 u108 108),Z3854,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1444 u84 84),Z5178,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2345,Z6252,Z2345,Z2345⟩,⟨(R Z3120 u108 108),(R (R Z7130 u40 40) u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3175,(R Z7170 u118 118),(R u65 Z21 65)⟩,⟨Z671,Z3886,Z671,Z671⟩,⟨(R Z1499 u95 95),(R Z5210 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u106 Z2393 106),(R Z6432 u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩⟩,⟨⟨Z185,Z3322,(R Z7448 u108 108),Z185⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4796 u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1798,(R Z5343 u86 86),Z1798,Z1798⟩,⟨Z2656,Z6736,Z2656,Z2656⟩⟩,⟨⟨(R u79 Z340 79),Z3534,(R (R Z7670 u40 40) u104 104),(R u79 Z340 79)⟩,⟨Z1129,Z4957,Z1129,Z1129⟩,⟨Z1942,Z5557,Z1942,Z1942⟩,⟨(R u127 Z2834 127),(R (R Z6865 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z512,Z3729,(R (R (R Z7780 u40 40) u104 104) u118 118),Z512⟩,⟨Z1343,(R Z5072 u84 84),Z1343,Z1343⟩,⟨Z2204,Z5837,Z2204,Z2204⟩,⟨(R u106 Z3008 106),Z6997,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3215,Z7340,(R u65 Z65 65)⟩,⟨Z702,(R Z4257 u86 86),Z702,Z702⟩,⟨(R u96 Z1530 96),(R Z5244 u84 84),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2515 49),(R Z6525 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3378,(R Z7488 u118 118),(R u65 Z225 65)⟩,⟨Z917,Z4865,Z917,Z917⟩,⟨Z1828,(R Z5387 u86 86),Z1828,Z1828⟩,⟨Z2687,Z6785,Z2687,Z2687⟩⟩,⟨⟨(R u88 Z385 88),Z3577,Z7696,(R u88 Z385 88)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4982,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z1990,Z5586,Z1990,Z1990⟩,⟨(R (R Z2883 u24 24) u40 40),Z6891,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z557 79),Z3767,(R (R (R (R Z7825 u40 40) u104 104) u108 108) u118 118),(R u79 Z557 79)⟩,⟨(R Z1389 u95 95),Z5102,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2250,Z5988,Z2250,Z2250⟩,⟨(R u127 Z3051 127),(R Z7030 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 Z3241 63),(R (R (R Z7381 u40 40) u104 104) u118 118),(R u65 Z117 65)⟩,⟨Z719,Z4617,Z719,Z719⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5280 u84 84),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2542 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z261,Z3436,(R Z7595 u118 118),Z261⟩,⟨Z978,Z4916,Z978,Z978⟩,⟨(R (R Z1870 u104 104) u108 108),Z5429,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2739 113),(R (R Z6822 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3632,Z7727,(R u65 Z437 65)⟩,⟨(R Z1286 u81 81),Z5019,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2102,Z5705,Z2102,Z2102⟩,⟨(R u113 Z2940 113),Z6943,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z589,Z3827,Z589,Z589⟩,⟨Z1418,Z5148,Z1418,Z1418⟩,⟨(R Z2318 u47 47),Z6100,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3093,(R (R Z7100 u40 40) u104 104),Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z158,(R u63 Z3266 63),(R Z7429 u108 108),Z158⟩,⟨(R u79 Z743 79),(R (R Z4768 u84 84) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1737 u42 42),(R Z5313 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2598 49),Z6715,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3500,(R Z7638 u108 108),(R Z296 u86 86)⟩,⟨Z1064,(R Z4936 u84 84),Z1064,Z1064⟩,⟨Z1907,Z5520,Z1907,Z1907⟩,⟨Z2773,Z6839,Z2773,Z2773⟩⟩,⟨⟨(R Z485 u42 42),Z3668,(R (R (R Z7749 u40 40) u104 104) u108 108),(R Z485 u42 42)⟩,⟨(R u82 Z1319 82),Z5049,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u106 Z2172 106),Z5782,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2987,(R Z6980 u118 118),Z2987,Z2987⟩⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,⟨Z1468,Z5190,Z1468,Z1468⟩,⟨(R u48 Z2351 48),(R (R Z6268 u40 40) u104 104),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3124,(R Z7135 u118 118),Z3124,Z3124⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3140 63),(R (R (R Z7153 u40 40) u104 104) u108 108),(R u1 Z4 1)⟩,⟨Z643,Z3871,Z643,Z643⟩,⟨Z1478,(R (R Z5196 u84 84) u86 86),Z1478,Z1478⟩,⟨(R u48 Z2363 48),Z6301,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z163,(R u127 Z3291 127),Z7435,Z163⟩,⟨(R u79 Z750 79),(R Z4776 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z1756 106),(R Z5327 u86 86),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2622 113),Z6722,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3510,(R (R Z7645 u40 40) u104 104),(R u15 Z302 15)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z4942 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1920,Z5531,Z1920,Z1920⟩,⟨Z2778,Z6844,Z2778,Z2778⟩⟩,⟨⟨(R u106 Z495 106),Z3684,(R Z7757 u118 118),(R u106 Z495 106)⟩,⟨Z1324,(R (R Z5057 u84 84) u86 86),Z1324,Z1324⟩,⟨(R (R u106 Z2183 106) u108 108),Z5802,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z2992,Z6986,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3194,(R Z7302 u108 108),(R (R u65 Z34 65) u81 81)⟩,⟨Z684,Z4116,Z684,Z684⟩,⟨Z1508,(R Z5222 u84 84),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6464,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R Z192 u84 84),Z3327,(R (R Z7461 u40 40) u104 104),(R Z192 u84 84)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4814,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1812,(R Z5361 u86 86),Z1812,Z1812⟩,⟨Z2665,Z6744,Z2665,Z2665⟩⟩,⟨⟨Z349,Z3542,(R (R Z7680 u108 108) u118 118),Z349⟩,⟨(R Z1154 u24 24),Z4966,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1950 u40 40),Z5564,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2847 127),Z6873,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3739,(R Z7796 u118 118),(R u15 Z524 15)⟩,⟨Z1366,(R Z5078 u86 86),Z1366,Z1366⟩,⟨Z2229,Z5872,Z2229,Z2229⟩,⟨Z3018,Z7006,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z3225 u118 118),(R Z7348 u108 108),(R u82 (R u65 Z71 65) 82)⟩,⟨Z707,(R Z4311 u86 86),Z707,Z707⟩,⟨(R u96 Z1539 96),(R Z5255 u84 84),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u49 Z2522 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3395,(R Z7576 u118 118),(R u65 Z237 65)⟩,⟨Z938,Z4892,Z938,Z938⟩,⟨(R Z1843 u40 40),(R Z5405 u86 86),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2697 u84 84),(R Z6791 u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R Z401 u104 104),Z3587,(R (R (R Z7713 u40 40) u104 104) u108 108),(R Z401 u104 104)⟩,⟨Z1254,Z4990,Z1254,Z1254⟩,⟨Z2015,Z5616,Z2015,Z2015⟩,⟨(R (R Z2906 u104 104) u118 118),Z6920,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z573,Z3793,(R (R (R Z7830 u40 40) u104 104) u118 118),Z573⟩,⟨Z1396,Z5109,Z1396,Z1396⟩,⟨(R u48 Z2261 48),(R Z6012 u108 108),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3063 127),Z7055,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u127 Z3250 127),(R Z7395 u118 118),(R u65 Z129 65)⟩,⟨(R u15 Z726 15),Z4738,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5290 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),(R (R Z6640 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z269,Z3454,(R (R Z7614 u40 40) u104 104),Z269⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4922 u84 84),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1881,Z5470,Z1881,Z1881⟩,⟨Z2755,Z6828,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z449 65),Z3641,(R Z7732 u118 118),(R u65 Z449 65)⟩,⟨Z1294,Z5026,Z1294,Z1294⟩,⟨(R u106 Z2112 106),Z5759,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2953 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z599,Z3832,Z599,Z599⟩,⟨(R u96 Z1426 96),Z5156,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2329,Z6136,Z2329,Z2329⟩,⟨Z3099,(R (R Z7111 u40 40) u104 104),Z3099,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3153 127),(R (R Z7157 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z648 79),Z3878,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1482,(R (R Z5202 u84 84) u86 86),Z1482,Z1482⟩,⟨(R u106 Z2380 106),Z6348,(R u106 Z2380 106),(R u106 Z2380 106)⟩⟩,⟨⟨Z167,(R u127 (R u96 Z3297 96) 127),Z7440,Z167⟩,⟨(R (R u79 Z757 79) u95 95),(R Z4782 u84 84),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1783,(R Z5332 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2633 113),(R Z6726 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3521,(R (R Z7653 u40 40) u104 104),(R u15 Z315 15)⟩,⟨Z1086,(R Z4949 u86 86),Z1086,Z1086⟩,⟨Z1929,Z5548,Z1929,Z1929⟩,⟨(R u63 Z2811 63),(R (R Z6849 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u106 Z500 106),Z3703,Z7763,(R u106 Z500 106)⟩,⟨(R u82 Z1329 82),(R Z5063 u84 84),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u106 Z2187 106),Z5808,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2998,(R Z6990 u118 118),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3198,Z7321,(R u1 Z39 1)⟩,⟨Z691,Z4153,Z691,Z691⟩,⟨Z1518,(R Z5227 u84 84),Z1518,Z1518⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z6488 u118 118),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩⟩,⟨⟨(R u1 Z200 1),Z3353,(R (R Z7473 u40 40) u104 104),(R u1 Z200 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4820,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1817,(R Z5377 u86 86),Z1817,Z1817⟩,⟨Z2670,Z6769,Z2670,Z2670⟩⟩,⟨⟨(R Z374 u24 24),Z3557,(R Z7687 u118 118),(R Z374 u24 24)⟩,⟨(R u88 Z1161 88),Z4971,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z1972 u104 104),Z5575,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2855,(R Z6879 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z543 79),Z3759,(R (R Z7810 u108 108) u118 118),(R u79 Z543 79)⟩,⟨Z1375,(R Z5083 u86 86),Z1375,Z1375⟩,⟨(R Z2237 u108 108),(R Z5934 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3031 63),(R (R Z7018 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3229 u118 118),Z7354,(R u1 Z91 1)⟩,⟨Z711,Z4419,Z711,Z711⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5269 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z6568,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z247,Z3412,(R Z7583 u108 108),Z247⟩,⟨Z961,Z4907,Z961,Z961⟩,⟨Z1854,(R Z5411 u86 86),Z1854,Z1854⟩,⟨(R u49 Z2701 49),(R (R Z6811 u40 40) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3594,(R (R Z7717 u40 40) u104 104),(R u1 Z414 1)⟩,⟨Z1264,Z5000,Z1264,Z1264⟩,⟨(R Z2027 u104 104),Z5652,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6927 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z579,Z3810,(R (R Z7846 u108 108) u118 118),Z579⟩,⟨Z1403,Z5114,Z1403,Z1403⟩,⟨Z2300,Z6052,Z2300,Z2300⟩,⟨Z3079,Z7070,Z3079,Z3079⟩⟩⟩,⟨⟨⟨Z146,(R u127 Z3255 127),Z7413,Z146⟩,⟨(R u15 Z731 15),Z4749,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5302 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z277,Z3460,(R Z7621 u118 118),Z277⟩,⟨Z1025,(R Z4927 u84 84),Z1025,Z1025⟩,⟨Z1896,Z5486,Z1896,Z1896⟩,⟨Z2762,(R (R Z6832 u40 40) u104 104),Z2762,Z2762⟩⟩,⟨⟨Z460,Z3649,(R Z7739 u118 118),Z460⟩,⟨Z1301,Z5033,Z1301,Z1301⟩,⟨(R u106 Z2119 106),Z5767,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z2965,Z6971,Z2965,Z2965⟩⟩,⟨⟨Z608,Z3847,Z608,Z608⟩,⟨(R u96 Z1433 96),Z5162,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2342,Z6236,Z2342,Z2342⟩,⟨Z3115,(R Z7123 u108 108),Z3115,Z3115⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3164 127),(R (R Z7165 u108 108) u118 118),(R u1 Z18 1)⟩,⟨(R u79 Z659 79),Z3882,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1495 u95 95),(R (R Z5207 u84 84) u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2384,Z6416,Z2384,Z2384⟩⟩,⟨⟨Z178,Z3319,Z7444,Z178⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4787 u86 86),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1789,(R Z5338 u86 86),Z1789,Z1789⟩,⟨Z2647,Z6730,Z2647,Z2647⟩⟩,⟨⟨(R u79 Z331 79),Z3528,(R (R Z7667 u40 40) u104 104),(R u79 Z331 79)⟩,⟨(R (R Z1099 u18 18) u24 24),Z4953,(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z1933,Z5553,Z1933,Z1933⟩,⟨(R u63 Z2824 63),(R Z6861 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u106 Z504 106),Z3718,(R Z7768 u118 118),(R u106 Z504 106)⟩,⟨(R u82 Z1334 82),(R Z5068 u84 84),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2197,Z5816,Z2197,Z2197⟩,⟨(R u106 Z3005 106),(R (R Z6994 u40 40) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3203,Z7332,(R u65 Z62 65)⟩,⟨Z695,(R Z4245 u84 84),Z695,Z695⟩,⟨Z1525,(R Z5234 u84 84),Z1525,Z1525⟩,⟨(R u49 Z2511 49),(R (R Z6505 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3372,(R Z7484 u118 118),(R u1 Z211 1)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),Z4825,(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1822,(R Z5382 u86 86),Z1822,Z1822⟩,⟨Z2681,Z6782,Z2681,Z2681⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3563,(R Z7692 u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1181 u95 95),Z4978,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5580,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z2880 u40 40),Z6885,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z551 79),Z3763,(R (R Z7820 u40 40) u104 104),(R u79 Z551 79)⟩,⟨Z1383,Z5088,Z1383,Z1383⟩,⟨(R u48 Z2247 48),Z5980,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3045 127),(R Z7027 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 Z3236 63),Z7359,(R u1 Z104 1)⟩,⟨Z716,Z4587,Z716,Z716⟩,⟨(R u96 Z1644 96),(R Z5275 u84 84),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2534 113),(R Z6584 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z256,Z3420,Z7589,Z256⟩,⟨(R (R Z966 u81 81) u84 84),Z4912,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z1867 u104 104),Z5421,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2717 49),Z6817,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3604,(R Z7724 u108 108),(R u1 Z426 1)⟩,⟨(R Z1282 u81 81),Z5015,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2095,Z5669,Z2095,Z2095⟩,⟨(R u49 Z2930 49),Z6936,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z586,Z3820,(R Z7852 u118 118),Z586⟩,⟨Z1410,Z5128,Z1410,Z1410⟩,⟨Z2305,Z6064,Z2305,Z2305⟩,⟨Z3087,(R Z7077 u108 108),Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z153,(R u127 (R Z3263 u95 95) 127),Z7423,Z153⟩,⟨(R u15 Z738 15),Z4758,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1734 u42 42),(R Z5310 u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2595 49),(R Z6688 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z291,Z3465,(R Z7630 u118 118),Z291⟩,⟨Z1048,(R Z4932 u84 84),Z1048,Z1048⟩,⟨Z1901,Z5515,Z1901,Z1901⟩,⟨Z2767,Z6836,Z2767,Z2767⟩⟩,⟨⟨(R Z482 u42 42),Z3661,(R Z7746 u118 118),(R Z482 u42 42)⟩,⟨(R u82 Z1316 82),Z5044,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u106 Z2169 106),Z5778,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2978,(R Z6977 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R Z615 u108 108),Z3855,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1447,Z5181,Z1447,Z1447⟩,⟨Z2347,Z6256,Z2347,Z2347⟩,⟨(R Z3121 u108 108),(R Z7132 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3177,Z7171,(R u65 Z23 65)⟩,⟨Z676,Z3993,Z676,Z676⟩,⟨Z1500,(R Z5212 u84 84),Z1500,Z1500⟩,⟨Z2394,Z6448,Z2394,Z2394⟩⟩,⟨⟨(R Z188 u84 84),Z3323,Z7450,(R Z188 u84 84)⟩,⟨(R u79 Z785 79),(R Z4797 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1799,(R Z5349 u86 86),Z1799,Z1799⟩,⟨Z2658,Z6737,Z2658,Z2658⟩⟩,⟨⟨(R u79 Z341 79),Z3536,(R (R (R Z7671 u40 40) u104 104) u118 118),(R u79 Z341 79)⟩,⟨Z1148,Z4960,Z1148,Z1148⟩,⟨Z1943,Z5558,Z1943,Z1943⟩,⟨(R u127 Z2837 127),(R (R Z6866 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z513 15),Z3733,(R (R Z7781 u40 40) u104 104),(R u15 Z513 15)⟩,⟨Z1357,(R Z5073 u86 86),Z1357,Z1357⟩,⟨(R Z2210 u47 47),Z5854,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3009,Z6998,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3216,(R Z7341 u118 118),(R u65 Z66 65)⟩,⟨Z703,(R Z4259 u86 86),Z703,Z703⟩,⟨Z1532,(R Z5245 u84 84),Z1532,Z1532⟩,⟨(R u49 Z2516 49),(R Z6528 u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3380,Z7567,(R u65 Z226 65)⟩,⟨Z922,Z4866,Z922,Z922⟩,⟨Z1832,(R Z5388 u86 86),Z1832,Z1832⟩,⟨Z2690,(R (R Z6786 u40 40) u104 104),Z2690,Z2690⟩⟩,⟨⟨Z390,Z3578,(R (R Z7698 u40 40) u104 104),Z390⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4983,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R Z1998 u40 40) u47 47),Z5596,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6894 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z562,Z3769,(R (R (R Z7826 u40 40) u104 104) u108 108),Z562⟩,⟨(R Z1390 u95 95),Z5103,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2251,Z5992,Z2251,Z2251⟩,⟨(R u127 Z3056 127),(R Z7032 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u63 Z3245 63),(R (R Z7382 u40 40) u104 104),(R u65 Z118 65)⟩,⟨Z720,Z4733,Z720,Z720⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5282 u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2543 49),(R Z6612 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z262,Z3437,(R (R Z7598 u40 40) u104 104),Z262⟩,⟨Z979,Z4918,Z979,Z979⟩,⟨Z1871,Z5430,Z1871,Z1871⟩,⟨(R u113 Z2743 113),(R Z6824 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3633,(R Z7728 u118 118),(R u65 Z440 65)⟩,⟨(R Z1287 u81 81),Z5020,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2105 u42 42),Z5707,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2943 113),Z6945,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z590,Z3828,Z590,Z590⟩,⟨(R Z1420 u32 32),Z5151,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2319 u47 47),Z6108,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3094,(R Z7102 u108 108),Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z159,(R u63 (R u48 Z3267 48) 63),Z7431,Z159⟩,⟨(R u79 Z744 79),(R Z4770 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z1749 106),(R Z5317 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2606 49),Z6716,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R Z297 u86 86),Z3503,Z7640,(R Z297 u86 86)⟩,⟨Z1065,(R Z4937 u86 86),Z1065,Z1065⟩,⟨Z1911,Z5523,Z1911,Z1911⟩,⟨Z2774,Z6840,Z2774,Z2774⟩⟩,⟨⟨Z488,Z3670,(R (R Z7750 u40 40) u104 104),Z488⟩,⟨Z1320,Z5050,Z1320,Z1320⟩,⟨(R u106 Z2179 106),Z5786,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z2988 u42 42),Z6981,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z621 15),Z3863,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1469,Z5192,Z1469,Z1469⟩,⟨(R u48 Z2352 48),Z6272,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3127 63),(R (R Z7145 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3149,(R (R Z7154 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z645 79),Z3873,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1479,(R (R Z5198 u84 84) u86 86),Z1479,Z1479⟩,⟨(R u48 Z2364 48),Z6304,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z164,(R u127 Z3292 127),(R (R Z7437 u40 40) u104 104),Z164⟩,⟨(R u79 Z751 79),(R Z4778 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1761,(R Z5328 u86 86),Z1761,Z1761⟩,⟨(R u113 Z2623 113),Z6723,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3515,(R Z7647 u108 108),(R u15 Z305 15)⟩,⟨(R Z1075 u81 81),(R Z4943 u86 86),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1922,Z5542,Z1922,Z1922⟩,⟨Z2779,Z6845,Z2779,Z2779⟩⟩,⟨⟨Z497,Z3686,(R Z7760 u108 108),Z497⟩,⟨(R u82 Z1325 82),(R Z5058 u84 84),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R (R u106 Z2184 106) u108 108),Z5804,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u106 Z2994 106),(R Z6987 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩⟩,⟨⟨⟨Z35,Z3195,Z7304,Z35⟩,⟨Z688,(R Z4121 u84 84),Z688,Z688⟩,⟨Z1509,(R Z5223 u84 84),Z1509,Z1509⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R (R Z6468 u40 40) u104 104),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩⟩,⟨⟨(R Z193 u84 84),Z3328,(R (R (R Z7469 u40 40) u104 104) u108 108),(R Z193 u84 84)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4816,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1813,(R Z5373 u86 86),Z1813,Z1813⟩,⟨Z2666,Z6745,Z2666,Z2666⟩⟩,⟨⟨Z353,Z3543,(R Z7683 u118 118),Z353⟩,⟨(R u88 Z1156 88),Z4967,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1957,Z5565,Z1957,Z1957⟩,⟨(R u127 Z2849 127),(R Z6875 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z529 15),Z3741,(R (R Z7800 u40 40) u104 104),(R u15 Z529 15)⟩,⟨Z1369,(R Z5079 u86 86),Z1369,Z1369⟩,⟨Z2230,Z5874,Z2230,Z2230⟩,⟨(R u63 Z3024 63),(R (R Z7009 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨Z88,Z3226,Z7350,Z88⟩,⟨Z708,Z4387,Z708,Z708⟩,⟨(R u96 Z1542 96),(R Z5256 u84 84),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2524 49),Z6548,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3397,Z7578,(R u65 Z238 65)⟩,⟨Z940,(R Z4904 u84 84),Z940,Z940⟩,⟨(R Z1844 u40 40),(R Z5406 u86 86),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2698 u84 84),Z6792,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨Z406,Z3589,(R (R Z7714 u40 40) u104 104),Z406⟩,⟨Z1259,Z4993,Z1259,Z1259⟩,⟨Z2016,Z5623,Z2016,Z2016⟩,⟨Z2912,Z6921,Z2912,Z2912⟩⟩,⟨⟨Z575,Z3794,(R (R Z7831 u40 40) u104 104),Z575⟩,⟨Z1397,Z5110,Z1397,Z1397⟩,⟨Z2262,Z6016,Z2262,Z2262⟩,⟨Z3068,Z7058,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 Z3251 127),(R Z7397 u118 118),(R u65 Z130 65)⟩,⟨(R u15 Z727 15),Z4741,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5291 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),(R (R Z6644 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z270,Z3455,(R (R Z7615 u40 40) u104 104),Z270⟩,⟨(R Z995 u24 24),(R Z4923 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1885,Z5471,Z1885,Z1885⟩,⟨Z2756,Z6829,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z450 65),Z3642,Z7733,(R u65 Z450 65)⟩,⟨Z1295,Z5027,Z1295,Z1295⟩,⟨(R u106 Z2113 106),Z5760,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2955 113),(R Z6966 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z602,Z3837,Z602,Z602⟩,⟨(R u96 Z1427 96),Z5157,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2330,(R (R Z6144 u40 40) u104 104),Z2330,Z2330⟩,⟨Z3106,Z7115,Z3106,Z3106⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u127 Z3154 127),Z7160,(R u1 Z10 1)⟩,⟨(R u79 Z656 79),Z3879,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1490,(R (R Z5203 u84 84) u86 86),Z1490,Z1490⟩,⟨(R u106 Z2381 106),Z6404,(R u106 Z2381 106),(R u106 Z2381 106)⟩⟩,⟨⟨Z172,(R u127 (R u96 Z3299 96) 127),Z7441,Z172⟩,⟨Z758,(R Z4783 u84 84),Z758,Z758⟩,⟨Z1785,(R Z5334 u86 86),Z1785,Z1785⟩,⟨(R u113 Z2634 113),Z6727,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3524,(R (R Z7660 u40 40) u104 104),(R u15 Z318 15)⟩,⟨Z1096,(R Z4950 u86 86),Z1096,Z1096⟩,⟨Z1930,Z5549,Z1930,Z1930⟩,⟨(R u63 Z2814 63),(R Z6851 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u106 Z501 106),Z3704,(R Z7764 u118 118),(R u106 Z501 106)⟩,⟨(R u82 Z1331 82),(R Z5064 u84 84),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R (R u106 Z2188 106) u108 108),Z5809,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3002,Z6991,Z3002,Z3002⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3199,(R (R Z7325 u40 40) u104 104),(R u1 Z40 1)⟩,⟨Z692,Z4155,Z692,Z692⟩,⟨Z1519,(R Z5229 u84 84),Z1519,Z1519⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z6492,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩⟩,⟨⟨(R u1 Z201 1),Z3355,(R Z7480 u108 108),(R u1 Z201 1)⟩,⟨(R u82 Z910 82),Z4821,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1818,(R Z5379 u86 86),Z1818,Z1818⟩,⟨Z2671,(R Z6774 u108 108),Z2671,Z2671⟩⟩,⟨⟨(R Z375 u40 40),Z3559,Z7688,(R Z375 u40 40)⟩,⟨(R u88 Z1162 88),Z4973,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5576,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2859,Z6880,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z544 79),Z3760,(R Z7811 u108 108),(R u79 Z544 79)⟩,⟨Z1376,(R Z5085 u86 86),Z1376,Z1376⟩,⟨(R Z2238 u108 108),Z5956,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3036 63),(R (R Z7019 u40 40) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z3232 63),(R (R Z7355 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z712,Z4577,Z712,Z712⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5271 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z6572,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z249,Z3413,Z7584,Z249⟩,⟨Z962,Z4908,Z962,Z962⟩,⟨Z1860,(R Z5415 u86 86),Z1860,Z1860⟩,⟨(R u49 Z2706 49),Z6812,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3595,(R Z7718 u108 108),(R u1 Z415 1)⟩,⟨Z1265,Z5001,Z1265,Z1265⟩,⟨(R Z2028 u104 104),Z5663,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2926 49),Z6929,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z580,Z3813,(R Z7847 u108 108),Z580⟩,⟨Z1404,Z5117,Z1404,Z1404⟩,⟨Z2301,Z6056,Z2301,Z2301⟩,⟨Z3080,Z7072,Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z147,(R u127 Z3257 127),(R (R Z7416 u40 40) u104 104),Z147⟩,⟨(R u15 Z732 15),(R Z4751 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5304 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6656 u108 108),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨Z282,Z3462,(R Z7624 u108 108),Z282⟩,⟨Z1032,(R Z4928 u84 84),Z1032,Z1032⟩,⟨Z1897,Z5506,Z1897,Z1897⟩,⟨Z2763,Z6833,Z2763,Z2763⟩⟩,⟨⟨Z470,Z3651,(R (R Z7741 u40 40) u104 104),Z470⟩,⟨Z1304,Z5034,Z1304,Z1304⟩,⟨Z2135,Z5774,Z2135,Z2135⟩,⟨Z2966,Z6972,Z2966,Z2966⟩⟩,⟨⟨Z612,Z3848,Z612,Z612⟩,⟨Z1436,Z5163,Z1436,Z1436⟩,⟨Z2343,Z6244,Z2343,Z2343⟩,⟨(R Z3118 u108 108),(R Z7126 u118 118),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3165 127),Z7167,(R u65 Z19 65)⟩,⟨(R u79 Z660 79),Z3883,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1496 u95 95),(R Z5208 u84 84),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2391 106),(R (R Z6424 u40 40) u104 104),(R u106 Z2391 106),(R u106 Z2391 106)⟩⟩,⟨⟨Z180,Z3320,Z7445,Z180⟩,⟨(R u15 Z763 15),(R Z4789 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1796,(R Z5339 u86 86),Z1796,Z1796⟩,⟨Z2652,Z6733,Z2652,Z2652⟩⟩,⟨⟨(R u79 Z334 79),Z3531,(R (R (R Z7668 u40 40) u104 104) u108 108),(R u79 Z334 79)⟩,⟨(R Z1100 u24 24),Z4954,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z1934,Z5554,Z1934,Z1934⟩,⟨(R u63 Z2826 63),Z6862,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u106 Z505 106),Z3719,(R (R (R Z7777 u40 40) u104 104) u108 108),(R u106 Z505 106)⟩,⟨Z1337,(R Z5070 u84 84),Z1337,Z1337⟩,⟨Z2198,Z5826,Z2198,Z2198⟩,⟨Z3006,Z6995,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3209,(R (R Z7336 u40 40) u104 104),(R u65 Z63 65)⟩,⟨Z696,(R Z4249 u84 84),Z696,Z696⟩,⟨(R u96 Z1527 96),(R Z5237 u84 84),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u49 Z2512 49),Z6512,(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3373,(R Z7486 u118 118),(R u1 Z213 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z4828,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1826,(R Z5384 u86 86),Z1826,Z1826⟩,⟨Z2684,Z6783,Z2684,Z2684⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3572,Z7694,(R (R Z379 u24 24) u40 40)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4979,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z1977,Z5584,Z1977,Z1977⟩,⟨(R Z2881 u24 24),Z6888,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z555 79),Z3764,(R (R (R Z7823 u40 40) u104 104) u108 108),(R u79 Z555 79)⟩,⟨Z1387,Z5093,Z1387,Z1387⟩,⟨(R u48 Z2248 48),Z5984,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3049 127),(R Z7028 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u63 Z3237 63),(R Z7360 u118 118),(R u65 Z115 65)⟩,⟨Z717,Z4589,Z717,Z717⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5276 u84 84),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6588,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨Z258,Z3432,(R (R Z7590 u40 40) u104 104),Z258⟩,⟨(R (R Z967 u81 81) u84 84),Z4913,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z1868 u108 108),Z5422,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2719 49),Z6818,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z429,Z3613,(R (R Z7725 u108 108) u118 118),Z429⟩,⟨(R Z1283 u81 81),Z5016,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2096,Z5671,Z2096,Z2096⟩,⟨(R u49 Z2932 49),(R (R Z6939 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z587,Z3823,Z587,Z587⟩,⟨Z1414,Z5129,Z1414,Z1414⟩,⟨Z2312,Z6068,Z2312,Z2312⟩,⟨Z3091,Z7097,Z3091,Z3091⟩⟩⟩,⟨⟨⟨Z154,Z3264,Z7424,Z154⟩,⟨(R (R u15 Z741 15) u47 47),Z4759,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1735,(R Z5311 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2596 49),(R Z6712 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3467,Z7633,(R Z294 u86 86)⟩,⟨Z1049,(R Z4934 u84 84),Z1049,Z1049⟩,⟨Z1905,Z5518,Z1905,Z1905⟩,⟨Z2768,(R Z6837 u118 118),Z2768,Z2768⟩⟩,⟨⟨(R Z483 u42 42),Z3665,Z7747,(R Z483 u42 42)⟩,⟨Z1317,Z5045,Z1317,Z1317⟩,⟨(R u106 Z2170 106),Z5780,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2980,Z6978,Z2980,Z2980⟩⟩,⟨⟨(R Z616 u108 108),Z3858,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1452,Z5185,Z1452,Z1452⟩,⟨Z2348,Z6260,Z2348,Z2348⟩,⟨(R Z3122 u108 108),Z7133,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3182,Z7295,(R u65 Z24 65)⟩,⟨Z677,Z3995,Z677,Z677⟩,⟨Z1505,(R Z5219 u84 84),Z1505,Z1505⟩,⟨(R Z2398 u112 112),Z6452,(R Z2398 u112 112),(R Z2398 u112 112)⟩⟩,⟨⟨Z189,Z3324,(R Z7451 u118 118),Z189⟩,⟨(R u79 Z786 79),(R Z4798 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1800,(R Z5350 u86 86),Z1800,Z1800⟩,⟨Z2660,Z6738,Z2660,Z2660⟩⟩,⟨⟨(R u79 Z343 79),Z3538,(R (R Z7672 u40 40) u104 104),(R u79 Z343 79)⟩,⟨(R Z1150 u24 24),Z4963,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1944,Z5560,Z1944,Z1944⟩,⟨(R u127 Z2840 127),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z517 15),Z3735,(R Z7788 u108 108),(R u15 Z517 15)⟩,⟨Z1362,(R Z5074 u86 86),Z1362,Z1362⟩,⟨(R Z2211 u47 47),Z5855,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u106 Z3010 106),(R Z6999 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3219,Z7343,(R u82 (R u65 Z67 65) 82)⟩,⟨Z704,(R Z4301 u86 86),Z704,Z704⟩,⟨Z1533,(R Z5246 u84 84),Z1533,Z1533⟩,⟨(R u49 Z2517 49),Z6532,(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3392,Z7568,(R u65 Z227 65)⟩,⟨Z925,Z4867,Z925,Z925⟩,⟨Z1833,(R Z5389 u86 86),Z1833,Z1833⟩,⟨Z2694,(R Z6788 u108 108),Z2694,Z2694⟩⟩,⟨⟨(R u88 Z391 88),Z3579,Z7702,(R u88 Z391 88)⟩,⟨Z1235,Z4985,Z1235,Z1235⟩,⟨(R (R Z1999 u40 40) u47 47),Z5608,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6896 u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z565,Z3771,(R (R Z7827 u40 40) u104 104),Z565⟩,⟨(R Z1392 u95 95),Z5105,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2252,Z5996,Z2252,Z2252⟩,⟨(R u127 Z3057 127),(R Z7034 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u63 (R Z3247 u47 47) 63),(R Z7389 u108 108),(R u65 Z126 65)⟩,⟨Z721,(R Z4734 u84 84),Z721,Z721⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5283 u84 84),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2544 49),Z6628,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z263,Z3449,(R (R Z7605 u40 40) u104 104),Z263⟩,⟨Z980,Z4919,Z980,Z980⟩,⟨Z1873,Z5441,Z1873,Z1873⟩,⟨(R u113 Z2744 113),Z6825,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3635,Z7729,(R u65 Z441 65)⟩,⟨Z1288,Z5021,Z1288,Z1288⟩,⟨(R Z2107 u42 42),Z5753,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2946 113),Z6959,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z591,Z3829,Z591,Z591⟩,⟨(R u96 Z1421 96),Z5152,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2326,Z6120,Z2326,Z2326⟩,⟨Z3095,Z7104,Z3095,Z3095⟩⟩⟩,⟨⟨⟨Z160,(R u63 Z3269 63),(R Z7432 u118 118),Z160⟩,⟨(R u79 Z746 79),(R Z4772 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1750,(R Z5318 u86 86),Z1750,Z1750⟩,⟨(R u49 Z2607 49),Z6719,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R Z298 u86 86),Z3505,(R Z7641 u118 118),(R Z298 u86 86)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z4938 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1912,Z5527,Z1912,Z1912⟩,⟨Z2775,(R (R Z6841 u40 40) u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u106 Z489 106),Z3672,(R (R Z7751 u40 40) u104 104),(R u106 Z489 106)⟩,⟨Z1321,Z5054,Z1321,Z1321⟩,⟨(R u106 Z2180 106),Z5787,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z2989 u42 42),Z6982,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z622 15),Z3864,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1470,(R (R Z5193 u84 84) u86 86),Z1470,Z1470⟩,⟨Z2356,(R Z6276 u108 108),Z2356,Z2356⟩,⟨(R u63 Z3128 63),Z7148,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3151 127),(R (R Z7155 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z646 79),Z3874,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1480,(R (R Z5199 u84 84) u86 86),Z1480,Z1480⟩,⟨Z2368,Z6308,Z2368,Z2368⟩⟩,⟨⟨Z165,(R u127 (R u96 Z3294 96) 127),Z7438,Z165⟩,⟨(R u79 Z753 79),(R Z4779 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,(R Z5330 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2624 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3517,Z7649,(R u15 Z308 15)⟩,⟨Z1084,(R Z4944 u86 86),Z1084,Z1084⟩,⟨Z1923,Z5545,Z1923,Z1923⟩,⟨Z2806,(R Z6846 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u106 Z498 106),Z3697,(R (R Z7761 u108 108) u118 118),(R u106 Z498 106)⟩,⟨Z1326,(R Z5059 u84 84),Z1326,Z1326⟩,⟨(R (R u106 Z2185 106) u108 108),Z5805,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z2995,Z6988,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3196,(R Z7305 u118 118),(R u1 Z36 1)⟩,⟨Z689,(R Z4125 u86 86),Z689,Z689⟩,⟨Z1510,(R Z5225 u84 84),Z1510,Z1510⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z6472,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩⟩,⟨⟨Z194,Z3351,(R (R Z7471 u40 40) u104 104),Z194⟩,⟨(R u49 (R u1 Z827 1) 49),Z4817,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1814,(R Z5374 u86 86),Z1814,Z1814⟩,⟨Z2667,(R Z6746 u118 118),Z2667,Z2667⟩⟩,⟨⟨Z354,Z3553,(R Z7685 u118 118),Z354⟩,⟨(R u88 Z1158 88),Z4969,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1959,Z5572,Z1959,Z1959⟩,⟨(R u127 Z2850 127),(R (R Z6876 u108 108) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3756,(R (R (R Z7801 u40 40) u104 104) u118 118),(R u15 Z531 15)⟩,⟨Z1370,(R Z5080 u86 86),Z1370,Z1370⟩,⟨Z2235,Z5906,Z2235,Z2235⟩,⟨(R u63 Z3025 63),(R Z7011 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3227 u118 118),(R Z7351 u118 118),(R u1 Z89 1)⟩,⟨Z709,Z4416,Z709,Z709⟩,⟨Z1545,(R Z5257 u84 84),Z1545,Z1545⟩,⟨(R u113 Z2525 113),(R Z6552 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3399,Z7579,(R u65 Z239 65)⟩,⟨Z941,(R Z4905 u86 86),Z941,Z941⟩,⟨Z1847,(R Z5409 u86 86),Z1847,Z1847⟩,⟨(R Z2699 u84 84),Z6806,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u1 Z408 1),Z3591,(R (R Z7715 u40 40) u104 104),(R u1 Z408 1)⟩,⟨Z1260,Z4996,Z1260,Z1260⟩,⟨(R Z2024 u104 104),Z5641,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2917 49),Z6922,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z576,Z3799,(R (R (R Z7832 u40 40) u104 104) u118 118),Z576⟩,⟨Z1398,Z5112,Z1398,Z1398⟩,⟨(R Z2266 u42 42),Z6028,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3071,(R Z7063 u108 108),Z3071,Z3071⟩⟩⟩,⟨⟨⟨Z139,(R u127 Z3253 127),Z7411,Z139⟩,⟨(R u15 Z728 15),Z4742,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5300 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),(R (R (R Z6645 u40 40) u104 104) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z272,Z3456,(R (R (R Z7616 u40 40) u104 104) u118 118),Z272⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4924 u84 84),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1886,Z5472,Z1886,Z1886⟩,⟨Z2757,Z6830,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z452 65),Z3644,(R (R Z7734 u40 40) u104 104),(R u65 Z452 65)⟩,⟨Z1298,Z5028,Z1298,Z1298⟩,⟨(R u106 Z2115 106),Z5765,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2956 113),Z6968,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z603,Z3842,Z603,Z603⟩,⟨Z1430,Z5159,Z1430,Z1430⟩,⟨Z2339,(R Z6152 u108 108),Z2339,Z2339⟩,⟨Z3108,(R Z7116 u118 118),Z3108,Z3108⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3162 127),(R Z7163 u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z657 79),Z3880,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1491,(R (R Z5205 u84 84) u86 86),Z1491,Z1491⟩,⟨Z2382,Z6408,Z2382,Z2382⟩⟩,⟨⟨Z174,Z3317,(R Z7442 u118 118),Z174⟩,⟨(R u15 Z759 15),(R Z4785 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1786,(R Z5335 u86 86),Z1786,Z1786⟩,⟨(R u113 Z2635 113),Z6728,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3525,(R Z7662 u108 108),(R u15 Z320 15)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z4951 u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z1931,Z5550,Z1931,Z1931⟩,⟨(R u63 Z2815 63),(R Z6854 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z502,Z3706,(R Z7766 u118 118),Z502⟩,⟨(R u82 Z1332 82),(R Z5065 u84 84),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2189,Z5810,Z2189,Z2189⟩,⟨(R u106 Z3003 106),Z6992,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3200,(R Z7327 u108 108),(R u1 Z42 1)⟩,⟨Z693,(R (R Z4189 u84 84) u86 86),Z693,Z693⟩,⟨Z1520,(R Z5232 u84 84),Z1520,Z1520⟩,⟨(R u49 Z2509 49),Z6496,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3357,(R (R Z7481 u108 108) u118 118),(R u1 Z206 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),Z4823,(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1820,(R Z5380 u86 86),Z1820,Z1820⟩,⟨Z2678,(R Z6777 u118 118),Z2678,Z2678⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3560,Z7689,(R (R Z376 u24 24) u40 40)⟩,⟨Z1167,Z4976,Z1167,Z1167⟩,⟨(R (R Z1974 u104 104) u118 118),Z5578,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2860,(R Z6881 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z545 79),Z3761,Z7816,(R u79 Z545 79)⟩,⟨Z1381,(R Z5086 u86 86),Z1381,Z1381⟩,⟨(R Z2240 u108 108),Z5960,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3037 63),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u63 Z3233 63),(R Z7357 u108 108),(R u1 Z100 1)⟩,⟨Z714,Z4579,Z714,Z714⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5272 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z250,Z3417,Z7585,Z250⟩,⟨(R (R Z964 u81 81) u84 84),Z4909,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5416 u86 86),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u49 Z2707 49),(R Z6813 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3596,Z7720,(R u1 Z421 1)⟩,⟨Z1267,Z5012,Z1267,Z1267⟩,⟨Z2029,Z5664,Z2029,Z2029⟩,⟨(R u49 Z2927 49),(R Z6930 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z581,Z3814,(R (R Z7848 u108 108) u118 118),Z581⟩,⟨Z1408,Z5118,Z1408,Z1408⟩,⟨Z2302,Z6060,Z2302,Z2302⟩,⟨Z3085,Z7074,Z3085,Z3085⟩⟩⟩,⟨⟨⟨Z150,(R u127 Z3258 127),Z7420,Z150⟩,⟨(R u15 Z735 15),(R Z4752 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1712,(R Z5305 u84 84),Z1712,Z1712⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6672,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨Z284,Z3463,(R (R Z7625 u108 108) u118 118),Z284⟩,⟨Z1045,(R Z4929 u84 84),Z1045,Z1045⟩,⟨Z1899,Z5508,Z1899,Z1899⟩,⟨Z2764,(R Z6834 u108 108),Z2764,Z2764⟩⟩,⟨⟨Z471,Z3654,(R Z7743 u108 108),Z471⟩,⟨Z1307,Z5035,Z1307,Z1307⟩,⟨(R u106 Z2167 106),Z5776,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2969,Z6974,Z2969,Z2969⟩⟩,⟨⟨(R Z613 u108 108),Z3849,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u96 Z1439 96),Z5164,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2344,Z6248,Z2344,Z2344⟩,⟨Z3119,Z7129,Z3119,Z3119⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3166 127),(R Z7168 u118 118),(R u65 Z20 65)⟩,⟨Z669,Z3885,Z669,Z669⟩,⟨(R Z1497 u95 95),(R Z5209 u84 84),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u106 Z2392 106),Z6428,(R u106 Z2392 106),(R u106 Z2392 106)⟩⟩,⟨⟨Z182,Z3321,(R (R Z7446 u40 40) u104 104),Z182⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4793 u86 86),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1797,(R Z5342 u86 86),Z1797,Z1797⟩,⟨Z2654,Z6735,Z2654,Z2654⟩⟩,⟨⟨(R u79 Z335 79),Z3533,(R (R Z7669 u40 40) u104 104),(R u79 Z335 79)⟩,⟨(R (R Z1102 u18 18) u24 24),Z4956,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z1941,Z5556,Z1941,Z1941⟩,⟨Z2829,(R (R (R Z6864 u40 40) u104 104) u108 108),Z2829,Z2829⟩⟩,⟨⟨Z506,Z3722,(R (R Z7779 u40 40) u104 104),Z506⟩,⟨Z1341,(R Z5071 u84 84),Z1341,Z1341⟩,⟨Z2203,Z5835,Z2203,Z2203⟩,⟨(R u106 Z3007 106),(R Z6996 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3210,(R Z7338 u108 108),(R u82 (R u65 Z64 65) 82)⟩,⟨Z697,(R Z4251 u84 84),Z697,Z697⟩,⟨(R u96 Z1529 96),(R Z5242 u84 84),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2514 49),(R Z6516 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3375,Z7487,(R u65 Z221 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z4859,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1827,(R Z5385 u86 86),Z1827,Z1827⟩,⟨Z2685,Z6784,Z2685,Z2685⟩⟩,⟨⟨(R u88 Z382 88),Z3575,(R Z7695 u118 118),(R u88 Z382 88)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4981,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z1989,Z5585,Z1989,Z1989⟩,⟨(R (R Z2882 u24 24) u40 40),Z6889,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z556 79),Z3765,(R (R (R Z7824 u40 40) u104 104) u108 108),(R u79 Z556 79)⟩,⟨(R Z1388 u95 95),Z5100,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u48 Z2249 48),Z5985,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3050 127),(R (R Z7029 u108 108) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u63 Z3238 63),(R (R (R Z7378 u40 40) u104 104) u108 108),(R u65 Z116 65)⟩,⟨Z718,Z4613,Z718,Z718⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5279 u84 84),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨Z2541,Z6600,Z2541,Z2541⟩⟩,⟨⟨Z260,Z3434,(R Z7592 u108 108),Z260⟩,⟨(R Z969 u81 81),Z4915,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5425,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2738 113),Z6819,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3620,(R Z7726 u108 108),(R u65 Z434 65)⟩,⟨(R Z1285 u81 81),Z5018,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2099,Z5696,Z2099,Z2099⟩,⟨Z2935,(R Z6941 u108 108),Z2935,Z2935⟩⟩,⟨⟨Z588,Z3826,Z588,Z588⟩,⟨(R Z1416 u32 32),Z5136,(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨(R Z2317 u47 47),(R (R Z6076 u40 40) u104 104),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3092,Z7099,Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z155,(R u63 Z3265 63),(R (R Z7427 u40 40) u104 104),Z155⟩,⟨(R u79 Z742 79),Z4766,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1736 u42 42),(R Z5312 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2597 49),Z6713,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z295,Z3498,(R (R Z7636 u40 40) u104 104),Z295⟩,⟨Z1063,(R Z4935 u84 84),Z1063,Z1063⟩,⟨Z1906,Z5519,Z1906,Z1906⟩,⟨Z2769,Z6838,Z2769,Z2769⟩⟩,⟨⟨(R Z484 u42 42),Z3666,(R (R Z7748 u40 40) u104 104),(R Z484 u42 42)⟩,⟨Z1318,Z5046,Z1318,Z1318⟩,⟨(R u106 Z2171 106),Z5781,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z2986 u42 42),Z6979,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z617 u108 108),Z3860,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1454,Z5186,Z1454,Z1454⟩,⟨(R u48 Z2350 48),Z6264,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3123 u108 108),Z7134,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3188,Z7296,(R u65 Z25 65)⟩,⟨Z682,(R Z4060 u86 86),Z682,Z682⟩,⟨Z1506,(R Z5220 u84 84),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6456,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R Z190 u84 84),Z3325,Z7458,(R Z190 u84 84)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4799,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1808,(R Z5353 u86 86),Z1808,Z1808⟩,⟨Z2662,(R (R Z6741 u40 40) u104 104),Z2662,Z2662⟩⟩,⟨⟨(R u79 Z344 79),Z3539,(R Z7676 u118 118),(R u79 Z344 79)⟩,⟨(R Z1151 u24 24),Z4964,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z1946 u40 40),Z5561,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z2841 127),(R (R Z6868 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3737,(R (R Z7789 u108 108) u118 118),(R u15 Z518 15)⟩,⟨Z1363,(R Z5075 u86 86),Z1363,Z1363⟩,⟨(R Z2212 u47 47),Z5860,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u106 Z3011 106),Z7000,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3222,Z7344,(R u65 Z68 65)⟩,⟨Z705,(R Z4303 u86 86),Z705,Z705⟩,⟨Z1536,(R Z5248 u84 84),Z1536,Z1536⟩,⟨(R u49 Z2518 49),Z6536,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3393,Z7574,(R u65 Z232 65)⟩,⟨Z926,Z4874,Z926,Z926⟩,⟨Z1834,(R Z5394 u86 86),Z1834,Z1834⟩,⟨(R Z2695 u84 84),Z6789,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u88 Z393 88),Z3581,(R (R Z7705 u40 40) u104 104),(R u88 Z393 88)⟩,⟨Z1236,Z4988,Z1236,Z1236⟩,⟨(R (R Z2001 u40 40) u47 47),Z5614,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u88 Z2892 88),Z6898,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z567,Z3773,(R (R (R Z7828 u40 40) u104 104) u118 118),Z567⟩,⟨(R Z1393 u95 95),Z5106,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u48 Z2259 48),(R (R Z6004 u40 40) u104 104),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3061 127),Z7035,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 Z3248 127),(R (R Z7390 u108 108) u118 118),(R u65 Z127 65)⟩,⟨Z722,(R Z4735 u86 86),Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5284 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),(R (R Z6632 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z265,Z3451,(R (R Z7612 u40 40) u104 104),Z265⟩,⟨Z990,Z4920,Z990,Z990⟩,⟨Z1879,Z5452,Z1879,Z1879⟩,⟨(R u113 Z2745 113),Z6826,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3637,(R Z7730 u118 118),(R u65 Z446 65)⟩,⟨Z1291,Z5023,Z1291,Z1291⟩,⟨(R Z2108 u42 42),Z5755,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2947 113),Z6960,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z593,Z3830,Z593,Z593⟩,⟨Z1423,Z5154,Z1423,Z1423⟩,⟨Z2327,Z6128,Z2327,Z2327⟩,⟨Z3096,Z7107,Z3096,Z3096⟩⟩⟩,⟨⟨⟨Z161,(R u63 (R u48 Z3270 48) 63),Z7433,Z161⟩,⟨(R u79 Z747 79),(R Z4774 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z1752 106),(R Z5324 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2610 49),Z6720,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z299 u86 86),Z3506,Z7642,(R Z299 u86 86)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z4939 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1918,Z5529,Z1918,Z1918⟩,⟨Z2776,Z6842,Z2776,Z2776⟩⟩,⟨⟨Z491,Z3680,(R (R (R Z7752 u40 40) u104 104) u118 118),Z491⟩,⟨(R u82 Z1322 82),Z5055,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u106 Z2181 106),Z5788,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z2990 u42 42),Z6983,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z630 15),Z3866,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1471,(R (R Z5194 u84 84) u86 86),Z1471,Z1471⟩,⟨Z2358,Z6280,Z2358,Z2358⟩,⟨(R u63 Z3136 63),Z7149,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40165 ok40165)
