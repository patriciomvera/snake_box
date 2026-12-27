import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s39002 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 14764703780) (lf 57349)) (node (lf 1564815) (lf 1135001675037114412) (lf 1564815) (lf 1564815)) (node (lf 14832722117) (lf 6346436651858344083484) (lf 14832722117) (lf 14832722117)) (node (lf 16040943787) (lf 1135024762163822678) (lf 16040943787) (lf 16040943787))) (node (node (lf 9740061023700435124228) (lf 3391835) (lf 127556905664586) (lf 9740061023700435124228)) (node (lf 15637749897) (lf 1135014321366990912) (lf 15637749897) (lf 15637749897)) (node (lf 1744981) (lf 9297933724652820332584) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837160) (lf 127550328922132) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956871) (lf 102265520676922) (lf 9731956871) (lf 9731956871)) (node (lf 16577388711) (lf 9297843639466133225488) (lf 16577388711) (lf 16577388711)) (node (lf 138003542139083) (lf 9150449846254446313516) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 129749620613170) (lf 16846250171) (lf 16846250171))) (node (node (lf 13745439023113) (lf 1134996726496591896) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441222253865320480) (lf 8043483061248158040088) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1876069) (lf 927841585239539766) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 76968230027276) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 3473723) (lf 107763280150566) (lf 1597575)) (node (lf 10805780625) (lf 1080959575597277230) (lf 10805780625) (lf 10805780625)) (node (lf 1695823) (lf 7822194192156302082076) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314358828) (lf 9127321608) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 2885787659) (lf 3309923) (lf 15570206824) (lf 2885787659)) (node (lf 129205167055019) (lf 116554675683363) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045637) (lf 864783493874843688) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867093) (lf 127550328922148) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035389081661512728584) (lf 878301992559493136) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 2039961) (lf 8855193839290336739344) (lf 2039961) (lf 2039961)) (node (lf 53332555767837) (lf 981879283209945132) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050861) (lf 1044943972181205062) (lf 17249050861) (lf 17249050861))) (node (node (lf 10537361547) (lf 107212853477404) (lf 10537361547) (lf 10537361547)) (node (lf 1459221259480481796) (lf 7600833261072361553944) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274567) (lf 8855365002464456196160) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 765688910251900940) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 115460130095146) (lf 4630683653)) (node (lf 10773348921001831055364) (lf 1135007172595253302) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1071978770998018190) (lf 837755299040804892) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211023) (lf 76972189581324) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 990907374527807570) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 1117010366271782998) (lf 130303739125901) (lf 130303739125901)) (node (lf 65426781003847) (lf 963862685677174824) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130803) (lf 891817740988891178) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570224147) (lf 1080971122617221136) (lf 5570224147) (lf 5570224147)) (node (lf 12953542829) (lf 8855220860888101011472) (lf 12953542829) (lf 12953542829)) (node (lf 794719) (lf 9297996778346138517550) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 1044956066809110620) (lf 2105583) (lf 2105583))) (node (node (lf 10478164982626875817996) (lf 927833893154439208) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13893165191) (lf 7822257240352062128152) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 7896161339924160348238) (lf 1908841) (lf 1908841)) (node (lf 3375385) (lf 11140382740) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208302727) (lf 3178833) (lf 108864805060676) (lf 11208302727)) (node (lf 8486322024707362447522) (lf 954870336271843392) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438020455122562727954) (lf 981870487116922908) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8855513644349823500462) (lf 122604942688268) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 95117487743109) (lf 3375485) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664227982) (lf 1117024662070427760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120868889) (lf 7822203208151649861676) (lf 8120868889) (lf 8120868889)) (node (lf 17249018089) (lf 14966997074) (lf 17249018089) (lf 17249018089))) (node (node (lf 1677910035) (lf 864780748853870616) (lf 1677910035) (lf 1677910035)) (node (lf 2072749) (lf 954842292282884112) (lf 2072749) (lf 2072749)) (node (lf 106994141370981130044981282) (lf 963865984212058158) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 990866690986508296) (lf 8658067553) (lf 8658067553))) (node (node (lf 778263) (lf 878304193461829676) (lf 778263) (lf 778263)) (node (lf 50033081278475) (lf 954846690329395224) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712081641) (lf 8855401042256591503444) (lf 16712081641) (lf 16712081641)) (node (lf 3227941) (lf 990907372917112852) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 90119) (lf 3506479) (lf 129749620244516) (lf 90119)) (node (lf 2214830105) (lf 864786790262095907) (lf 2214830105) (lf 2214830105)) (node (lf 14832722061) (lf 7600815248872875294748) (lf 14832722061) (lf 14832722061)) (node (lf 9224444023324234301610) (lf 1135026961187078234) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 92918464454791) (lf 3178845) (lf 14764703824) (lf 92918464454791)) (node (lf 58827026571307) (lf 981897979403911246) (lf 58827026571307) (lf 58827026571307)) (node (lf 51132995625029) (lf 8855220874082240544808) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753663525096) (lf 122606686879780) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 13892706443) (lf 10939531331) (lf 13892706443) (lf 13892706443)) (node (lf 1499289) (lf 7084252365015470014480) (lf 1499289) (lf 1499289)) (node (lf 8191345281055680184474) (lf 8855364991469339918380) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084845) (lf 1004411581708681284) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10330320810210796666888) (lf 878296495806578716) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1597507) (lf 6346436649659320827928) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 864793389479493690) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 990868890009632780) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3375425) (lf 120957419880486) (lf 1335443)) (node (lf 1335331) (lf 837769597188259894) (lf 1335331) (lf 1335331)) (node (lf 100949364644900102929465414) (lf 8855211860285916020764) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726061) (lf 891817738707189768) (lf 15906726061) (lf 15906726061))) (node (node (lf 5033385995) (lf 3539303) (lf 990899676335702084) (lf 5033385995)) (node (lf 8633913990596238000266) (lf 1080980466318344227) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510330785989) (lf 7822347321140702724136) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724936103172250681428) (lf 11140587558) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 720655664502898824) (lf 878307490117713936) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16711491737) (lf 7084324422609508073488) (lf 16711491737) (lf 16711491737)) (node (lf 12839492372788973043740) (lf 1116987273641721900) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056891) (lf 1004418179181199434) (lf 1056891) (lf 1056891))) (node (node (lf 14698111123) (lf 1116999920441557020) (lf 14698111123) (lf 14698111123)) (node (lf 1876165) (lf 774702705234247704) (lf 1876165) (lf 1876165)) (node (lf 6912794663) (lf 954868680561950784) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 111060070252556) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 11409457194) (lf 13221601413)) (node (lf 56628003282983) (lf 927848738104918074) (lf 56628003282983) (lf 56628003282983)) (node (lf 62127843434513) (lf 7822347314543632957468) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927759) (lf 9396019212) (lf 7449927759) (lf 7449927759))) (node (node (lf 24740152582149) (lf 3482023) (lf 24740152582149) (lf 24740152582149)) (node (lf 61026049810471) (lf 119859854442586) (lf 61026049810471) (lf 61026049810471)) (node (lf 999917328870719638) (lf 981877084186689576) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880279) (lf 1826866) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 1135014318145765392) (lf 14161240211) (lf 14161240211)) (node (lf 1532061) (lf 7600923328666862616592) (lf 1532061) (lf 1532061)) (node (lf 1827035) (lf 9150449847353957941294) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 630578715964833800) (lf 2056431) (lf 2056431))) (node (node (lf 10805813389) (lf 92365419511843) (lf 10805813389) (lf 10805813389)) (node (lf 15637995717) (lf 864774697781821464) (lf 15637995717) (lf 15637995717)) (node (lf 13282160193960349040680) (lf 9150539936938691559502) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391773) (lf 409620) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3293521) (lf 127556503011396) (lf 11208417415)) (node (lf 1384489) (lf 981891934036115520) (lf 1384489) (lf 1384489)) (node (lf 133605361361107) (lf 1134992876326617116) (lf 133605361361107) (lf 133605361361107)) (node (lf 62129722695761) (lf 1826836) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537246853) (lf 3506557) (lf 10537246853) (lf 10537246853)) (node (lf 63225878437907) (lf 1135043458626453624) (lf 63225878437907) (lf 63225878437907)) (node (lf 1549304248956256280) (lf 8855220876281263800364) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8389615675) (lf 15570821224) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691175943) (lf 954852741401444376) (lf 3691175943) (lf 3691175943)) (node (lf 1564735) (lf 963849491537641488) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 981880382721572910) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 7231889363602151653384) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319067) (lf 927848737165393964) (lf 1319067) (lf 1319067)) (node (lf 12175328519691862294538) (lf 963853889584152600) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9150666052579048063144) (lf 8855419056655101018196) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3162407) (lf 91264834125860) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 127550328799268) (lf 1106053)) (node (lf 2214797329) (lf 927837191689322542) (lf 2214797329) (lf 2214797329)) (node (lf 15906414733) (lf 756690505747988508) (lf 15906414733) (lf 15906414733)) (node (lf 68727060930661) (lf 122609103093823) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731907717) (lf 3375457) (lf 120960372670546) (lf 9731907717)) (node (lf 58827831894059) (lf 1080977173353726030) (lf 58827831894059) (lf 58827831894059)) (node (lf 46734814781461) (lf 819747497601056808) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679219) (lf 1826852) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 734172510832263184) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12282306713) (lf 8855139796094808195088) (lf 12282306713) (lf 12282306713)) (node (lf 1810525) (lf 8043735273822407524396) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 1004418178778546244) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269787) (lf 864780749122306076) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 7822176175558769311768) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 954865382027067450) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 76971182948364) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3506497) (lf 1044926379995037734) (lf 872488965)) (node (lf 417827) (lf 954863187500105782) (lf 417827) (lf 417827)) (node (lf 100949364644899552838074382) (lf 7084333436405832597532) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091565) (lf 105012487913480) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403029131) (lf 3260777) (lf 8707908145663846449220) (lf 10403029131)) (node (lf 59926403964965) (lf 1117009266760155220) (lf 59926403964965) (lf 59926403964965)) (node (lf 14765695172) (lf 9150512894450206359592) (lf 14765695172) (lf 14765695172)) (node (lf 2023543) (lf 1004410480183771174) (lf 2023543) (lf 2023543))) (node (node (lf 87970662170760) (lf 954870333050617872) (lf 87970662170760) (lf 87970662170760)) (node (lf 67623924949035) (lf 8855211853688846254096) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353243) (lf 9298276000423524368428) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 122609640030288) (lf 1007727) (lf 1007727))) (node (node (lf 8043618171440365453450) (lf 774711505823563816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14295801989) (lf 7084333434206809341976) (lf 14295801989) (lf 14295801989)) (node (lf 15638257863) (lf 963875879816708160) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 129751768203276) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1543577607) (lf 3244363) (lf 8707854088174666743850) (lf 1543577607)) (node (lf 88859811084653856798556166) (lf 102265520914490) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1513271052884099088) (lf 7896161312436369653788) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194343) (lf 909804096918732812) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887652990688889487364) (lf 3277173) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11142328850567594819598) (lf 1117012567442522202) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510272597) (lf 1080956277062631464) (lf 6510272597) (lf 6510272597)) (node (lf 16577650871) (lf 14966882372) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 774702701744513048) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980074653) (lf 8855301925681393827856) (lf 16980074653) (lf 16980074653)) (node (lf 8657838161) (lf 8855364992568851546158) (lf 8657838161) (lf 8657838161)) (node (lf 2023647) (lf 7453115184498247565320) (lf 2023647) (lf 2023647))) (node (node (lf 990879889489084556) (lf 1080956280485314600) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15570878660) (lf 7822347312344609701912) (lf 15570878660) (lf 15570878660)) (node (lf 136905372803303) (lf 9150548944137946316878) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359007) (lf 655380) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3277139) (lf 115462009143366) (lf 1122313)) (node (lf 57727112224777) (lf 107215269396544) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410953375891) (lf 7084324435803647606824) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577380161132323242088) (lf 122608700391444) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 7084234350616960499728) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 819749696624312364) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255135803) (lf 15838576735) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429659287) (lf 981874339165716504) (lf 14429659287) (lf 14429659287)) (node (lf 516143) (lf 1116971880478933008) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 1135002771931267118) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 111059801817096) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826977) (lf 981891932693938220) (lf 1826977) (lf 1826977)) (node (lf 13893197963) (lf 981868288093667352) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 1117009263874277460) (lf 7315742763) (lf 7315742763)) (node (lf 3424553) (lf 945849385739436068) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 127551134302244) (lf 1597573)) (node (lf 6509830161) (lf 95668451147822) (lf 6509830161) (lf 6509830161)) (node (lf 129755929673868) (lf 6420241642551826022428) (lf 129755929673868) (lf 129755929673868)) (node (lf 13429788193594314408036) (lf 74773166325768) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11342585993) (lf 3514795) (lf 127558113624156) (lf 11342585993)) (node (lf 96218878664843) (lf 1135020368882270286) (lf 96218878664843) (lf 96218878664843)) (node (lf 6241820693) (lf 7600923341861002149928) (lf 6241820693) (lf 6241820693)) (node (lf 16577880275) (lf 111057050353700) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361898505) (lf 774708755769425936) (lf 44531361898505) (lf 44531361898505)) (node (lf 1581209) (lf 7600815242275805528080) (lf 1581209) (lf 1581209)) (node (lf 68725718605909) (lf 9298113870836938735660) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020088513050675347548) (lf 122608834707526) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6107127827) (lf 954870333855924252) (lf 6107127827) (lf 6107127827)) (node (lf 1728707) (lf 9150341748868272947224) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 1080966172667281466) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 93467883945996) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 107763548586026) (lf 1409392645)) (node (lf 55528357437477) (lf 107214598307894) (lf 55528357437477) (lf 55528357437477)) (node (lf 131405532684431) (lf 783712103512260636) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484269) (lf 1062954524547579912) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624270987) (lf 3244397) (lf 1044950569250865232) (lf 13624270987)) (node (lf 1351139264859291684) (lf 117658683703382) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 5839151127) (lf 954855486422417448) (lf 5839151127) (lf 5839151127)) (node (lf 7986896983) (lf 1044926379995160614) (lf 7986896983) (lf 7986896983))) (node (node (lf 1812111379) (lf 981891930814890000) (lf 1812111379) (lf 1812111379)) (node (lf 12550758555) (lf 7822203192758487072784) (lf 12550758555) (lf 12550758555)) (node (lf 14832803997) (lf 8043618181331607306286) (lf 14832803997) (lf 14832803997)) (node (lf 909407) (lf 14966227024) (lf 909407) (lf 909407))) (node (node (lf 51129237020685) (lf 819747502097350696) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736546106338197510) (lf 8855220865286147522584) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781959) (lf 1116998268757999680) (lf 16577781959) (lf 16577781959)) (node (lf 3195157) (lf 294932) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764852231) (lf 3359055) (lf 14764703794) (lf 4764852231)) (node (lf 127005338443943) (lf 1135009371618508858) (lf 127005338443943) (lf 127005338443943)) (node (lf 63227757748243) (lf 9150539909450900865052) (lf 63227757748243) (lf 63227757748243)) (node (lf 16040943791) (lf 945832893937762316) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940491) (lf 3424633) (lf 9731940491) (lf 9731940491)) (node (lf 131403384938639) (lf 136350381572192) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510272537) (lf 9298239969427482083368) (lf 6510272537) (lf 6510272537)) (node (lf 8121147497) (lf 14966931530) (lf 8121147497) (lf 8121147497))) (node (node (lf 10182981044251920580612) (lf 783715955561054232) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953428125) (lf 9150512881256066826256) (lf 12953428125) (lf 12953428125)) (node (lf 942181) (lf 954858784957300782) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 882780298318872584) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221207) (lf 783720897659125804) (lf 221207) (lf 221207)) (node (lf 15570878600) (lf 9150512885654113337368) (lf 15570878600) (lf 15570878600)) (node (lf 136905372803301) (lf 9150666037728258162766) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490079) (lf 950292) (lf 3490079) (lf 3490079)))) (node (node (node (lf 22541129293829) (lf 3227993) (lf 13288505414) (lf 22541129293829)) (node (lf 1333122667058069512) (lf 1080971125838446656) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 8043744303020015894674) (lf 8043555127638289121320) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577380161132188991568) (lf 12818448404) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3154239499) (lf 89620667195420) (lf 3154239499) (lf 3154239499)) (node (lf 65424633159703) (lf 8043465042451602014224) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825607806998102042) (lf 9150422824656682041388) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980598971) (lf 122608834625586) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 1080953530968047640) (lf 14429642887) (lf 14429642887)) (node (lf 1564847) (lf 6346382606463792283672) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 7084387493895012302902) (lf 1925283) (lf 1925283)) (node (lf 17249018049) (lf 129751499767816) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826971) (lf 1116987273641295907) (lf 1826971) (lf 1826971)) (node (lf 129207314800843) (lf 1116976278525444120) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846266603) (lf 9298276022413756923988) (lf 16846266603) (lf 16846266603)) (node (lf 3326251) (lf 13288128548) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90117) (lf 3408175) (lf 15570108452) (lf 90117)) (node (lf 1826959) (lf 1135014320024813612) (lf 1826959) (lf 1826959)) (node (lf 15906463941) (lf 6420223628153316507676) (lf 15906463941) (lf 15906463941)) (node (lf 16846250187) (lf 9150666042126304673878) (lf 16846250187) (lf 16846250187))) (node (node (lf 9740061028098481635332) (lf 3440987) (lf 129755928952906) (lf 9740061028098481635332)) (node (lf 127554691580040) (lf 954876381639639118) (lf 127554691580040) (lf 127554691580040)) (node (lf 6241820755) (lf 7822203205952626606120) (lf 6241820755) (lf 6241820755)) (node (lf 132507124990184) (lf 129749620613140) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745239183) (lf 107215269134371) (lf 11745239183) (lf 11745239183)) (node (lf 1107989974220062870) (lf 6198808649475800924176) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 121510733373595) (lf 7822347323339725979692) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 14966226994) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910037) (lf 756694358065217564) (lf 1677910037) (lf 1677910037)) (node (lf 1441222253865320480) (lf 702645111196188696) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315726437) (lf 954863183003811894) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 9395404812) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3506491) (lf 108862791794726) (lf 1204363)) (node (lf 12953329817) (lf 1116988376039227438) (lf 12953329817) (lf 12953329817)) (node (lf 44535523139655) (lf 7895981168451274506268) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091627) (lf 12818907144) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5033271307) (lf 3342691) (lf 15838642284) (lf 5033271307)) (node (lf 6862972516324592599178) (lf 116559172075604) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132995510293) (lf 8855301938875533361192) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329300565) (lf 129749620613156) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10035389081661512712200) (lf 837759150552727568) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 12953395353) (lf 9150341744470226436112) (lf 12953395353) (lf 12953395353)) (node (lf 68725987057693) (lf 8855419034664868462636) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050845) (lf 122608835002438) (lf 17249050845) (lf 17249050845))) (node (node (lf 12550643867) (lf 1080953531236483100) (lf 12550643867) (lf 12550643867)) (node (lf 11953940565910645915652) (lf 7822194189957278826520) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 9150512907644345892928) (lf 7047274535) (lf 7047274535)) (node (lf 3260685) (lf 9395650572) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 120957688315946) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 864793393975787578) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8781650092016033906830) (lf 7822284264148849655836) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 860280996711710732) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (node (lf 15906218125) (lf 1117010368419266646) (lf 15906218125) (lf 15906218125)) (node (lf 103367511432038389123694614) (lf 8855401018067335692328) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130791) (lf 105014769614890) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 1116982327450206224) (lf 5570453523) (lf 5570453523)) (node (lf 12953542813) (lf 9150368766067990708240) (lf 12953542813) (lf 12953542813)) (node (lf 778331) (lf 7822284274044454305838) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 122610311397468) (lf 2105567) (lf 2105567))) (node (node (lf 10537361549) (lf 954855490918711336) (lf 10537361549) (lf 10537361549)) (node (lf 15503909063) (lf 837753100017549336) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642343) (lf 8043735292514105196622) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408153) (lf 882796790993436692) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355786375) (lf 3211601) (lf 111063828348996) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 963875884313002048) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410953392339) (lf 9298140883638609985564) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974385) (lf 14965571604) (lf 1974385) (lf 1974385))) (node (node (lf 9731940485) (lf 3391869) (lf 9731940485) (lf 9731940485)) (node (lf 8781505959233624260750) (lf 1135039058432458864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8120967193) (lf 7895990184446622285868) (lf 8120967193) (lf 8120967193)) (node (lf 140754200477928) (lf 14764728412) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1677910023) (lf 878307490654584856) (lf 1677910023) (lf 1677910023)) (node (lf 2072733) (lf 8855391997673941401616) (lf 2072733) (lf 2072733)) (node (lf 1892581) (lf 8855401021365870575662) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 91268592222216) (lf 8658067521) (lf 8658067521))) (node (node (lf 516111) (lf 864785697394393132) (lf 516111) (lf 516111)) (node (lf 12175328519692063694914) (lf 8855392002071987912728) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136905372803241) (lf 9150548947436481200212) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260709) (lf 115456506216468) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155655) (lf 3522863) (lf 1044942872669356068) (lf 155655)) (node (lf 2214830097) (lf 864786796906020910) (lf 2214830097) (lf 2214830097)) (node (lf 15906463885) (lf 7822176177757792567324) (lf 15906463885) (lf 15906463885)) (node (lf 1941613) (lf 1117024657037197408) (lf 1941613) (lf 1941613))) (node (node (lf 9731907719) (lf 3244381) (lf 15570108496) (lf 9731907719)) (node (lf 32438613270539) (lf 113260637192270) (lf 32438613270539) (lf 32438613270539)) (node (lf 64327672045651) (lf 9150368779262130241576) (lf 64327672045651) (lf 64327672045651)) (node (lf 1990771) (lf 516132) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 138549404860483) (lf 11745222791) (lf 11745222791)) (node (lf 2039991) (lf 7600761199080276983824) (lf 2039991) (lf 2039991)) (node (lf 9224371956933029675162) (lf 9150512896649229615148) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019293) (lf 909834889686761540) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10268893321) (lf 783715955829489692) (lf 10268893321) (lf 10268893321)) (node (lf 565315) (lf 6420223625954293252120) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 8855301948771138011194) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 765688905285795852) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3408193) (lf 127554489745446) (lf 1597587)) (node (lf 303139) (lf 864791194952532022) (lf 303139) (lf 303139)) (node (lf 100948774286038799349235726) (lf 9150359765465805717532) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091621) (lf 1004411577682149384) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5033517067) (lf 3178857) (lf 1044942872669454404) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 1080980469741125716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120960574963908) (lf 8043708250025619996712) (lf 120960574963908) (lf 120960574963908)) (node (lf 13724918087124272316500) (lf 12819152934) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 720655664502898824) (lf 927831143100301328) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1116998272919339160) (lf 7600833256674315042832) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 14832853205) (lf 1135001672419639340) (lf 14832853205) (lf 14832853205)) (node (lf 1056879) (lf 990902975072010314) (lf 1056879) (lf 1056879))) (node (node (lf 12550627467) (lf 1134996726765027356) (lf 12550627467) (lf 12550627467)) (node (lf 1613957) (lf 8855211858086892765208) (lf 1613957) (lf 1613957)) (node (lf 108203214782563847118569510) (lf 8855392024062220468288) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3408145) (lf 9395896332) (lf 3408145) (lf 3408145)))) (node (node (node (lf 107761535877253) (lf 3342663) (lf 7453367404769078444074) (lf 107761535877253)) (node (lf 30239321546759) (lf 954865386523361338) (lf 30239321546759) (lf 30239321546759)) (node (lf 62128917192721) (lf 8043708243428550230044) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449927727) (lf 882810539720867852) (lf 7449927727) (lf 7449927727))) (node (node (lf 24740957921293) (lf 3506545) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142112669538808283150) (lf 1080983768276009050) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1108007568553951382) (lf 8855419032465845207080) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880247) (lf 13153894463) (lf 16577880247) (lf 16577880247))) (node (node (lf 115459056910483) (lf 734172511369134104) (lf 115459056910483) (lf 115459056910483)) (node (lf 2072763) (lf 7822284257551779889168) (lf 2072763) (lf 2072763)) (node (lf 1827031) (lf 9298023799943902789678) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 630578717038575624) (lf 2056415) (lf 2056415))) (node (node (lf 121506840682637) (lf 92369916264488) (lf 121506840682637) (lf 121506840682637)) (node (lf 13356277897) (lf 8855301930079440338968) (lf 13356277897) (lf 13356277897)) (node (lf 13282196222757368004648) (lf 9298113889528636407886) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3473693) (lf 13153894420) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3342673) (lf 129755526299716) (lf 13355901063)) (node (lf 22542605918217) (lf 105559559241763) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410819158163) (lf 6420241649148895789096) (lf 120410819158163) (lf 120410819158163)) (node (lf 70926084186193) (lf 6375751700) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 11610988677) (lf 3539325) (lf 11610988677) (lf 11610988677)) (node (lf 11289920815357227327522) (lf 5756068777307456864272) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1794139) (lf 9150368781461153497132) (lf 1794139) (lf 1794139)) (node (lf 8255332443) (lf 15570108511) (lf 8255332443) (lf 8255332443))) (node (node (lf 5838921751) (lf 954870333587488792) (lf 5838921751) (lf 5838921751)) (node (lf 532543) (lf 9150548910053085855760) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 8855419035764380090414) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 9127215112) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319063) (lf 954857689941966892) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 8855401009271242670104) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 9150566961834990714964) (lf 1925227) (lf 1925227)) (node (lf 3309863) (lf 11408850980) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3326259) (lf 129749620490276) (lf 1138821)) (node (lf 4362346521) (lf 954858789453594670) (lf 4362346521) (lf 4362346521)) (node (lf 15906611341) (lf 8855193845887406506012) (lf 15906611341) (lf 15906611341)) (node (lf 62129722662957) (lf 860264503768612872) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10268778629) (lf 3408225) (lf 127557442535506) (lf 10268778629)) (node (lf 90068884478223274941366282) (lf 1117005968225271886) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158293) (lf 8043618178033072422952) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896947) (lf 14965686308) (lf 7986896947) (lf 7986896947))) (node (node (lf 1187857) (lf 878287698908119056) (lf 1187857) (lf 1187857)) (node (lf 16711606441) (lf 6346436645261274316816) (lf 16711606441) (lf 16711606441)) (node (lf 53332555817045) (lf 954857685445673004) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020102025499227619436) (lf 1044942872669577284) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3959660571) (lf 878307490923020316) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 7895963151853741735960) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 8855392020763685584954) (lf 7852564517) (lf 7852564517)) (node (lf 3178761) (lf 990868890009763852) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1062940778772955174) (lf 1409359877)) (node (lf 1368227) (lf 963870386754863158) (lf 1368227) (lf 1368227)) (node (lf 131405532717255) (lf 7822203199355556839452) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175177901) (lf 945830694914506760) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476770955) (lf 3309929) (lf 1044942873474957380) (lf 11476770955)) (node (lf 59926403964941) (lf 1117009268907638868) (lf 59926403964941) (lf 59926403964941)) (node (lf 1761367) (lf 9298086847040151207976) (lf 1761367) (lf 1761367)) (node (lf 8121147507) (lf 1004411579695415334) (lf 8121147507) (lf 8121147507))) (node (node (lf 87970662154376) (lf 963859940119330832) (lf 87970662154376) (lf 87970662154376)) (node (lf 11585104751532957909034) (lf 9150359758868735950864) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832853149) (lf 7822239238048180518958) (lf 14832853149) (lf 14832853149)) (node (lf 1007711) (lf 120959097602128) (lf 1007711) (lf 1007711))) (node (node (lf 1286173) (lf 774711499381112872) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 7822203197156533583896) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 8855401031261475225664) (lf 15638257831) (lf 15638257831)) (node (lf 3522833) (lf 9396191244) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3260747) (lf 13153894450) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 107214866743354) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1513271053890756624) (lf 8043735265026314502172) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175194319) (lf 105012756348940) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887652997285959254020) (lf 3309941) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 96218744414351) (lf 1135026963804553306) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120885333) (lf 1116985074618466344) (lf 8120885333) (lf 8120885333)) (node (lf 9150697582724241866934) (lf 13289119814) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182728842672787832836) (lf 774708756306296856) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1581229) (lf 9150449830861283524624) (lf 1581229) (lf 1581229)) (node (lf 106390194929471084095471648) (lf 9298086850338686091310) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023615) (lf 8707493781512778776584) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 1116985077504344104) (lf 270363) (lf 270363)) (node (lf 13289160840) (lf 7896134288639582126104) (lf 13289160840) (lf 13289160840)) (node (lf 16175145191) (lf 981897974907617358) (lf 16175145191) (lf 16175145191)) (node (lf 3408159) (lf 14764703764) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13745036271623) (lf 3424599) (lf 120959567364166) (lf 13745036271623)) (node (lf 1333088032240467976) (lf 1080969471201902627) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 133605092909203) (lf 7600833269868454576168) (lf 133605092909203) (lf 133605092909203)) (node (lf 13577312605488510992464) (lf 108858027065364) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1140973575) (lf 3506559) (lf 1140973575) (lf 1140973575)) (node (lf 30239992635415) (lf 7600743184681767469072) (lf 30239992635415) (lf 30239992635415)) (node (lf 104575551798932480008470554) (lf 8855256905078282829868) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599027) (lf 1564788) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159251) (lf 981891931351760920) (lf 12282159251) (lf 12282159251)) (node (lf 1581247) (lf 1134986279256850448) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 9150666020136072118318) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 9127460872) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269911) (lf 94568939520044) (lf 1269911) (lf 1269911)) (node (lf 15772377291) (lf 9150566928849641881624) (lf 15772377291) (lf 15772377291)) (node (lf 7449960491) (lf 1135023662652194900) (lf 7449960491) (lf 7449960491)) (node (lf 3457321) (lf 990885382684229668) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 129750157590564) (lf 1138823)) (node (lf 6510092321) (lf 107214061436974) (lf 6510092321) (lf 6510092321)) (node (lf 129757137682572) (lf 6715389547731715719196) (lf 129757137682572) (lf 129757137682572)) (node (lf 13429734148749317144620) (lf 122604673597448) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11342651529) (lf 3539297) (lf 129757136912476) (lf 11342651529)) (node (lf 129204361732267) (lf 963886879429279828) (lf 129204361732267) (lf 129204361732267)) (node (lf 7852433477) (lf 7822284270745919422504) (lf 7852433477) (lf 7852433477)) (node (lf 16846315731) (lf 14965932068) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361882121) (lf 878296495001272336) (lf 44531361882121) (lf 44531361882121)) (node (lf 2040001) (lf 7822176171160722800656) (lf 2040001) (lf 2040001)) (node (lf 51133398294557) (lf 963864884700430380) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025498824900700) (lf 1004418178912763974) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 3959644171) (lf 963859940924637212) (lf 3959644171) (lf 3959644171)) (node (lf 1613893) (lf 6420241640352802766872) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1116994970223116346) (lf 15906676933) (lf 15906676933)) (node (lf 3440907) (lf 765688905822715916) (lf 3440907) (lf 3440907)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 108863060230186) (lf 2483134469)) (node (lf 10773096719422698307588) (lf 1080963977066709046) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1071978770998051014) (lf 8855220867485170778140) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9298240007368016167084) (lf 1062924286098661384) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11476885643) (lf 3260781) (lf 1062964968028782672) (lf 11476885643)) (node (lf 1351139264859291660) (lf 117660831187030) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 7986667591) (lf 8855392010868080934952) (lf 7986667591) (lf 7986667591)) (node (lf 7986896951) (lf 122606687518758) (lf 7986896951) (lf 7986896951))) (node (node (lf 3422724115) (lf 89619862126608) (lf 3422724115) (lf 3422724115)) (node (lf 16845856939) (lf 7895990169053459496976) (lf 16845856939) (lf 16845856939)) (node (lf 16980353181) (lf 837765194645454894) (lf 16980353181) (lf 16980353181)) (node (lf 115457138689183988937637950) (lf 1044950569250971730) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10477894764999764770828) (lf 837761900606865448) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12027736550504384708614) (lf 9150368770466037219352) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 1135012667535917120) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 107756703219732) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3457359) (lf 15570108466) (lf 4765048839)) (node (lf 100617059360903) (lf 927847087293972544) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020456222141603906) (lf 9298113862040845713436) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911055) (lf 1004418175020449804) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246859) (lf 3449251) (lf 10537246859) (lf 10537246859)) (node (lf 855780147877691534) (lf 136352529055840) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8120885273) (lf 9298275998224501112872) (lf 8120885273) (lf 8120885273)) (node (lf 8121131113) (lf 1564752) (lf 8121131113) (lf 8121131113))) (node (node (lf 10182981046450943836164) (lf 819744752580083736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980123821) (lf 9298086833846011674640) (lf 16980123821) (lf 16980123821)) (node (lf 876647) (lf 8855392014166615818286) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 9127100424) (lf 2105473) (lf 2105473))) (node (node (lf 221199) (lf 819749701120606252) (lf 221199) (lf 221199)) (node (lf 15570862216) (lf 9298086838244058185752) (lf 15570862216) (lf 15570862216)) (node (lf 16175145189) (lf 9298239990318203011150) (lf 16175145189) (lf 16175145189)) (node (lf 3522847) (lf 945863679390810132) (lf 3522847) (lf 3522847)))) (node (node (node (lf 22541666230281) (lf 3277145) (lf 13556645962) (lf 22541666230281)) (node (lf 11342766217) (lf 1116998271643877440) (lf 11342766217) (lf 11342766217)) (node (lf 8929188018558074372242) (lf 774711501327269928) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107241) (lf 14965932052) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3154239495) (lf 92369916026920) (lf 3154239495) (lf 3154239495)) (node (lf 11437512784544503578646) (lf 684626314640162832) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510733439179) (lf 7822284272944942678060) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 14965932082) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429905047) (lf 1080971123154092056) (lf 14429905047) (lf 14429905047)) (node (lf 1581121) (lf 6420169582758764707864) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 7822257256844736544822) (lf 1990851) (lf 1990851)) (node (lf 17248952513) (lf 9127755784) (lf 17248952513) (lf 17248952513))) (node (node (lf 1237135) (lf 1116987276527599660) (lf 1237135) (lf 1237135)) (node (lf 120410416439435) (lf 1134990677303361560) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726091) (lf 981902372954128470) (lf 15906726091) (lf 15906726091)) (node (lf 3375405) (lf 13556596772) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 155653) (lf 3440943) (lf 15838576676) (lf 155653)) (node (lf 8191210140627507527822) (lf 819750800632234030) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13624713357) (lf 6715371533333206204444) (lf 13624713357) (lf 13624713357)) (node (lf 16846250155) (lf 9298276023513268551766) (lf 16846250155) (lf 16846250155))) (node (node (lf 9740061028098951421958) (lf 3490139) (lf 13556940874) (lf 9740061028098951421958)) (node (lf 1400875) (lf 963883580894396494) (lf 1400875) (lf 1400875)) (node (lf 7852433491) (lf 8043564134837543878696) (lf 7852433491) (lf 7852433491)) (node (lf 140753663541484) (lf 129757338238996) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892722831) (lf 105564055560256) (lf 13892722831) (lf 13892722831)) (node (lf 1581239) (lf 6346382602065745772560) (lf 1581239) (lf 1581239)) (node (lf 138003407855819) (lf 8043708252224643252268) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 891820491177246788) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1677910025) (lf 878294296783290396) (lf 1677910025) (lf 1677910025)) (node (lf 1581217) (lf 9150287705672744402968) (lf 1581217) (lf 1581217)) (node (lf 7852597349) (lf 8855392018564662329398) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 882782497342128140) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3522875) (lf 111061815083046) (lf 1335435)) (node (lf 12953329809) (lf 1116999921649516590) (lf 12953329809) (lf 12953329809)) (node (lf 61028331806795) (lf 8043555121041219354652) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175177963) (lf 14966390792) (lf 16175177963) (lf 16175177963))) (node (node (lf 2885804043) (lf 3424615) (lf 8707773037675025088580) (lf 2885804043)) (node (lf 8633913991695816810658) (lf 116554675683395) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327672045589) (lf 9150449844055423057960) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676557187077582389332) (lf 129757338239012) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 79724190736521) (lf 878304191582781456) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711688361) (lf 9297915697060171284496) (lf 16711688361) (lf 16711688361)) (node (lf 68725718556701) (lf 9298140892434703007788) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980484317) (lf 111063492853834) (lf 16980484317) (lf 16980484317))) (node (node (lf 14698127515) (lf 1080971123422527516) (lf 14698127515) (lf 14698127515)) (node (lf 11953940565910645915652) (lf 7895981166252251250712) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798663) (lf 7896161332227578953792) (lf 7986798663) (lf 7986798663)) (node (lf 3293453) (lf 107761535320076) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 127554758180906) (lf 9463472261)) (node (lf 1368103) (lf 878307492936286266) (lf 1368103) (lf 1368103)) (node (lf 62128917192783) (lf 864776896805077020) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449960527) (lf 765688908842614796) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944059559947) (lf 3408241) (lf 15944059559947) (lf 15944059559947)) (node (lf 129753983303820) (lf 1135024764781297750) (lf 129753983303820) (lf 129753983303820)) (node (lf 135804116164807) (lf 9150548923247225389096) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130775) (lf 93464864358442) (lf 16712130775) (lf 16712130775))) (node (node (lf 82814444134824463330082835) (lf 1116999919636250640) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16980123835) (lf 9297942718657935556624) (lf 16980123835) (lf 16980123835)) (node (lf 778327) (lf 864786792409727022) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 1062977062656868447) (lf 2105535) (lf 2105535))) (node (node (lf 121506572230797) (lf 963862690173468712) (lf 121506572230797) (lf 121506572230797)) (node (lf 14430036103) (lf 7822284261949826400280) (lf 14430036103) (lf 14430036103)) (node (lf 66528037642281) (lf 954876377143345230) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424537) (lf 91267250044948) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 3244369) (lf 13153992772) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 963877535526600768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605092925651) (lf 1080949679992864796) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129856946281) (lf 1564692) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537279629) (lf 3416479) (lf 10537279629) (lf 10537279629)) (node (lf 32439284424723) (lf 1135039060579942512) (lf 32439284424723) (lf 32439284424723)) (node (lf 1549304248956272724) (lf 8043564137036567134252) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2056315) (lf 14967079004) (lf 2056315) (lf 2056315))) (node (node (lf 3691192343) (lf 927831143637172248) (lf 3691192343) (lf 3691192343)) (node (lf 16979959965) (lf 9150539902853831098384) (lf 16979959965) (lf 16979959965)) (node (lf 1925349) (lf 9150548926545760272430) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 747672310303211528) (lf 8658034801) (lf 8658034801))) (node (node (lf 778255) (lf 878307491996762156) (lf 778255) (lf 778255)) (node (lf 12175256455500754599946) (lf 9150539907251877609496) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175145129) (lf 9298122900026426048596) (lf 16175145129) (lf 16175145129)) (node (lf 3309861) (lf 120954064437268) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 1062957271447273508) (lf 155659)) (node (lf 4362346525) (lf 864786790463569966) (lf 4362346525) (lf 4362346525)) (node (lf 15906611397) (lf 7895963154052764991516) (lf 15906611397) (lf 15906611397)) (node (lf 68727060930667) (lf 1135039055815114848) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10268778631) (lf 3277149) (lf 15838576720) (lf 10268778631)) (node (lf 58827831877675) (lf 113262784675918) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132995624981) (lf 9297942731852075089960) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986913395) (lf 1564708) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892706439) (lf 734170311808974864) (lf 13892706439) (lf 13892706439)) (node (lf 12953510057) (lf 7822122127965194256400) (lf 12953510057) (lf 12953510057)) (node (lf 9224371956933029609626) (lf 9298086849239174463532) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558125) (lf 107764957970500) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10805780617) (lf 819744752848519196) (lf 10805780617) (lf 10805780617)) (node (lf 581699) (lf 7084306412609045069848) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 7822347331036307374138) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 9395535884) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 129753513033766) (lf 7158066364012550996100)) (node (lf 319523) (lf 878307492667850806) (lf 319523) (lf 319523)) (node (lf 100949364644900102929465358) (lf 9297933718055750565916) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 909832137216704520) (lf 16175177957) (lf 16175177957))) (node (node (lf 80396297311661228071944203) (lf 3211625) (lf 1062957271447371844) (lf 80396297311661228071944203)) (node (lf 1417261) (lf 1080980466318344259) (lf 1417261) (lf 1417261)) (node (lf 14295908548) (lf 927833888658145320) (lf 14295908548) (lf 14295908548)) (node (lf 13724936101522781798484) (lf 14966636582) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 79724123619464) (lf 927848735286345744) (lf 79724123619464) (lf 79724123619464)) (node (lf 1531963) (lf 7822194185559232315408) (lf 1531963) (lf 1531963)) (node (lf 139103053766869) (lf 9150666019036560490540) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056863) (lf 1044946171204460618) (lf 1056863) (lf 1056863))) (node (node (lf 14698111115) (lf 1135014318951071772) (lf 14698111115) (lf 14698111115)) (node (lf 14295801989) (lf 9150359763266782461976) (lf 14295801989) (lf 14295801989)) (node (lf 16040927463) (lf 9150539929242110165056) (lf 16040927463) (lf 16040927463)) (node (lf 3440913) (lf 120955675049996) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1105927) (lf 3162443) (lf 8117450191423830261802) (lf 1105927)) (node (lf 56628540153895) (lf 963872585778118714) (lf 56628540153895) (lf 56628540153895)) (node (lf 1513271053890756686) (lf 927827291588378652) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7449731119) (lf 891817738975625228) (lf 7449731119) (lf 7449731119))) (node (node (lf 24740957888517) (lf 3539313) (lf 24740957888517) (lf 24740957888517)) (node (lf 11142328850567594852390) (lf 1080983770423492698) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1108007568553853078) (lf 9150566937645734903848) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781975) (lf 13154902084) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944596496403) (lf 878287699444989976) (lf 15944596496403) (lf 15944596496403)) (node (lf 12550774941) (lf 7896071233846752313360) (lf 12550774941) (lf 12550774941)) (node (lf 1827023) (lf 7822347324439237607470) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 6272523563778688778248) (lf 2056383) (lf 2056383))) (node (node (lf 14832378013) (lf 92365419733032) (lf 14832378013) (lf 14832378013)) (node (lf 15637995657) (lf 9150449835259330035736) (lf 15637995657) (lf 15637995657)) (node (lf 13282196226605860044840) (lf 963883576398102606) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3490077) (lf 13288128532) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3162451) (lf 13154287684) (lf 13356032135)) (node (lf 57727112241189) (lf 105564055797824) (lf 57727112241189) (lf 57727112241189)) (node (lf 133604958691475) (lf 6715389554328785485864) (lf 133604958691475) (lf 133604958691475)) (node (lf 70926084153425) (lf 14965686292) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 11611119757) (lf 3359103) (lf 11611119757) (lf 11611119757)) (node (lf 11289920813158002606098) (lf 6198790635077291409424) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398278219) (lf 9297942734051098345516) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332411) (lf 15571083368) (lf 8255332411) (lf 8255332411))) (node (node (lf 10268893331) (lf 963859940656201752) (lf 10268893331) (lf 10268893331)) (node (lf 516155) (lf 981863890047156240) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 1080959575597514798) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 107761266884616) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319055) (lf 963864889196724268) (lf 1319055) (lf 1319055)) (node (lf 14698537163) (lf 9150548914451132366872) (lf 14698537163) (lf 14698537163)) (node (lf 8255283307) (lf 9298140914424935563348) (lf 8255283307) (lf 8255283307)) (node (lf 3326247) (lf 909820588183601188) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1062970465587003428) (lf 1204357)) (node (lf 6509830169) (lf 963865988708352046) (lf 6509830169) (lf 6509830169)) (node (lf 129757137682628) (lf 9150341751067296202780) (lf 129757137682628) (lf 129757137682628)) (node (lf 68727060930605) (lf 630578720997998600) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11342520453) (lf 3473761) (lf 129756465823826) (lf 11342520453)) (node (lf 90068884532266470469812234) (lf 1117005970372755534) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6241820741) (lf 837761896110571560) (lf 6241820741) (lf 6241820741)) (node (lf 8255332403) (lf 122608700391460) (lf 8255332403) (lf 8255332403))) (node (node (lf 9346855575561) (lf 756694357259911184) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711606425) (lf 6420223621556246741008) (lf 16711606425) (lf 16711606425)) (node (lf 68725987057755) (lf 8855392013067104190508) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619420) (lf 122608700784708) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6107144219) (lf 927831143905607708) (lf 6107144219) (lf 6107144219)) (node (lf 1630403) (lf 756688306724732952) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 963872581281824826) (lf 6778560549) (lf 6778560549)) (node (lf 3211529) (lf 6272640659568023879692) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 990883185271996454) (lf 2483101701)) (node (lf 1400995) (lf 981884785264377910) (lf 1400995) (lf 1400995)) (node (lf 113813078204559) (lf 7895990175650529263644) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484325) (lf 990866691188293640) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 3178861) (lf 1062957271984472132) (lf 13624254603)) (node (lf 59926403915789) (lf 1135023665269669972) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839151175) (lf 7896161319033439420456) (lf 5839151175) (lf 5839151175)) (node (lf 8121147479) (lf 1004418176765280294) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 963877532305375248) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909018) (lf 6862972500923845558288) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053766813) (lf 7084387489496965791790) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 129757338239056) (lf 974959) (lf 974959))) (node (node (lf 15944730714125) (lf 878296496611885096) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736550504854511682) (lf 7895990173451506008088) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911047) (lf 981890278326222912) (lf 16040911047) (lf 16040911047)) (node (lf 3490067) (lf 1062926485121794060) (lf 3490067) (lf 3490067)))) (node (node (node (lf 4764803079) (lf 3293515) (lf 13556596786) (lf 4764803079)) (node (lf 88859811120685952352403462) (lf 1080966176089964602) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728595) (lf 954848889352650780) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 76972189941772) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720907) (lf 3342709) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971431) (lf 131952334995552) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167513) (lf 1134999473396383784) (lf 5839167513) (lf 5839167513)) (node (lf 2039929) (lf 14966898758) (lf 2039929) (lf 2039929))) (node (node (lf 83418980732527781374738436) (lf 774702703288090648) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1581213) (lf 7822347307946563190800) (lf 1581213) (lf 1581213)) (node (lf 843877) (lf 7896161322331974303790) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 74769206771720) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 1134999476013858856) (lf 270351) (lf 270351)) (node (lf 127556637982856) (lf 927825092565123096) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712016103) (lf 1117005965339394126) (lf 16712016103) (lf 16712016103)) (node (lf 3440927) (lf 15570108436) (lf 3440927) (lf 3440927)))) (node (node (node (lf 22541129293831) (lf 3178841) (lf 127556637229126) (lf 22541129293831)) (node (lf 1333122667058085924) (lf 1080969474624847936) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 133605361344659) (lf 7822194198753371848744) (lf 133605361344659) (lf 133605361344659)) (node (lf 13577380161132323242064) (lf 111057050353684) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3154255887) (lf 3539327) (lf 3154255887) (lf 3154255887)) (node (lf 65424633258023) (lf 7822104113566684741648) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 9150404810258172526636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 950367) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 89620398997528) (lf 14429642899) (lf 14429642899)) (node (lf 1564859) (lf 9150666003643397701648) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 9298239972726016966702) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 120955406614536) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269903) (lf 107213927219244) (lf 1269903) (lf 1269903)) (node (lf 14698504331) (lf 9298140881439586730008) (lf 14698504331) (lf 14698504331)) (node (lf 7181262891) (lf 9150666041026793046100) (lf 7181262891) (lf 7181262891)) (node (lf 3162411) (lf 409636) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 93469628776486) (lf 1204359)) (node (lf 10805813401) (lf 1080959575597105187) (lf 10805813401) (lf 10805813401)) (node (lf 1062970471896088716) (lf 7084324429206577840156) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13429788193594314407980) (lf 1004393985495842824) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 6198790635083801870468) (lf 3162467) (lf 14764900444) (lf 6198790635083801870468)) (node (lf 129205167038635) (lf 963886881576763476) (lf 129205167038635) (lf 129205167038635)) (node (lf 5704818709) (lf 7896071247040891846696) (lf 5704818709) (lf 5704818709)) (node (lf 137455464243410) (lf 122609640030244) (lf 137455464243410) (lf 137455464243410))) (node (node (lf 10035172900632860393480) (lf 783715955024183312) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1384601) (lf 8043537100045640073232) (lf 1384601) (lf 1384601)) (node (lf 68725718605853) (lf 8855401020266358947884) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599021) (lf 990900776048754758) (lf 16980599021) (lf 16980599021))) (node (node (lf 6107389979) (lf 981874339434151964) (lf 6107389979) (lf 6107389979)) (node (lf 1459221260487139394) (lf 6715389545532692463640) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 129757943210180) (lf 7822347334334842257472) (lf 129757943210180) (lf 129757943210180)) (node (lf 3178765) (lf 765688907835981836) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 111062083518506) (lf 4630618117)) (node (lf 10773348923201055662114) (lf 1080971125167358006) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 999912930287337614) (lf 9150368772665060474908) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1957999) (lf 76972189450252) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3309933) (lf 127551134302288) (lf 13624369291)) (node (lf 11611234445) (lf 1080981569252753494) (lf 11611234445) (lf 11611234445)) (node (lf 5839052823) (lf 9150539916047970631720) (lf 5839052823) (lf 5839052823)) (node (lf 7986798647) (lf 12819185706) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 107212048171024) (lf 5570207763) (lf 5570207763)) (node (lf 1126004372998013082) (lf 8043564121643404345360) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1135028616763703452) (lf 8855274920576303972398) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105595) (lf 1062972121699680338) (lf 2105595) (lf 2105595))) (node (node (lf 85837127537679366701088780) (lf 864783498371137576) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14430101703) (lf 9297942723055982067736) (lf 14430101703) (lf 14430101703)) (node (lf 15503777959) (lf 9150666030031676768320) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 120952453365780) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597689991) (lf 3490127) (lf 15838576690) (lf 9597689991)) (node (lf 127005875364007) (lf 927848738507571264) (lf 127005875364007) (lf 127005875364007)) (node (lf 102157552558725185994768402) (lf 963856088607408156) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911023) (lf 990868890211549196) (lf 16040911023) (lf 16040911023))) (node (node (lf 11610988683) (lf 3187075) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176664260774) (lf 138549404860512) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8120967253) (lf 6862972516317008347180) (lf 8120967253) (lf 8120967253)) (node (lf 13872528070710259515496) (lf 778320) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182981046451145187332) (lf 878301993096364056) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16980123805) (lf 7896161305839299887120) (lf 16980123805) (lf 16980123805)) (node (lf 942183) (lf 9150539919346505515054) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 882780298319003656) (lf 8658067577) (lf 8658067577))) (node (node (lf 778267) (lf 878301994438541356) (lf 778267) (lf 778267)) (node (lf 1663051) (lf 7896161310237346398232) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 8043744303011894837332) (lf 16712016101) (lf 16712016101)) (node (lf 3178789) (lf 990899676335603732) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79790579942186610048679940) (lf 3342681) (lf 115462277578826) (lf 79790579942186610048679940)) (node (lf 15637749927) (lf 1116999922857476160) (lf 15637749927) (lf 15637749927)) (node (lf 8929206032956583854226) (lf 8855211866882985787432) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141303419347177) (lf 115455096930324) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5301985295) (lf 94568939282476) (lf 5301985295) (lf 5301985295)) (node (lf 11437512784544503480342) (lf 8855121781696298680336) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 138003542139091) (lf 864785692898099244) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 122609640030258) (lf 16846315707) (lf 16846315707))) (node (node (lf 7896026202252887867526) (lf 1116982327987077144) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 175926223028256) (lf 7084252369413516525592) (lf 175926223028256) (lf 175926223028256)) (node (lf 1990819) (lf 837769592691966006) (lf 1990819) (lf 1990819)) (node (lf 1157563659344281792) (lf 1044909887320621064) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1564823) (lf 1116987273641484332) (lf 1564823) (lf 1564823)) (node (lf 129207314768011) (lf 9150666008041444212760) (lf 129207314768011) (lf 129207314768011)) (node (lf 15906726059) (lf 1080981565830070358) (lf 15906726059) (lf 15906726059)) (node (lf 3391789) (lf 655396) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 548869) (lf 3457327) (lf 950308) (lf 548869)) (node (lf 1318945) (lf 837765199141748782) (lf 1318945) (lf 1318945)) (node (lf 15906611403) (lf 7084306414808068325404) (lf 15906611403) (lf 15906611403)) (node (lf 15772246187) (lf 1080983764853325914) (lf 15772246187) (lf 15772246187))) (node (node (lf 9740061028098951421956) (lf 3539291) (lf 14093533264) (lf 9740061028098951421956)) (node (lf 32438747504683) (lf 963883583041880142) (lf 32438747504683) (lf 32438747504683)) (node (lf 5704933397) (lf 783718700582027304) (lf 5704933397) (lf 5704933397)) (node (lf 140753663541480) (lf 14966226964) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745222795) (lf 119857706909763) (lf 11745222795) (lf 11745222795)) (node (lf 1499305) (lf 6420169578360718196752) (lf 1499305) (lf 1499305)) (node (lf 9224371956933029675210) (lf 927836087681400876) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 891820484734795844) (lf 2072701) (lf 2072701))) (node (node (lf 1677893641) (lf 774708756574732316) (lf 1677893641) (lf 1677893641)) (node (lf 2105537) (lf 9297861658262689251352) (lf 2105537) (lf 2105537)) (node (lf 7047258181) (lf 981884780768084022) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 909804095509004300) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3350935) (lf 11140726822) (lf 1597579)) (node (lf 864779649611399312) (lf 1135002774548742190) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 44535523139599) (lf 774704904257503260) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980484331) (lf 882810539452432392) (lf 16980484331) (lf 16980484331))) (node (node (lf 2885902347) (lf 3506535) (lf 945863679390908484) (lf 2885902347)) (node (lf 8633859947400709554314) (lf 116561319559252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327135043605) (lf 9298023796645367906344) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250681444) (lf 14966226980) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88520417976457) (lf 864780748316999696) (lf 88520417976457) (lf 88520417976457)) (node (lf 16711688345) (lf 6420241635954756255760) (lf 16711688345) (lf 16711688345)) (node (lf 12839492374438441861204) (lf 1080958476085887020) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153060609606910172) (lf 122609103142986) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12550627475) (lf 1116982328255512604) (lf 12550627475) (lf 12550627475)) (node (lf 1745093) (lf 8043555118842196099096) (lf 1745093) (lf 1745093)) (node (lf 7986798631) (lf 8043735284817523802176) (lf 7986798631) (lf 7986798631)) (node (lf 3326221) (lf 108861046964236) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221568645) (lf 3227975) (lf 129753781469226) (lf 13221568645)) (node (lf 30239724216359) (lf 927843788759089210) (lf 30239724216359) (lf 30239724216359)) (node (lf 53331750412305) (lf 8855301932278463594524) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449960495) (lf 12818939916) (lf 7449960495) (lf 7449960495))) (node (node (lf 15944059559941) (lf 3457393) (lf 15944059559941) (lf 15944059559941)) (node (lf 1433647) (lf 119857706958938) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951430) (lf 9298122875837170237480) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130743) (lf 1564722) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 1134996725959720976) (lf 14161207443) (lf 14161207443)) (node (lf 1532077) (lf 8855274904083629555728) (lf 1532077) (lf 1532077)) (node (lf 778319) (lf 8855301942174068244526) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 129757338304620) (lf 2056439) (lf 2056439))) (node (node (lf 14832345243) (lf 981877088682983464) (lf 14832345243) (lf 14832345243)) (node (lf 8486466157489704943750) (lf 7896071238244798824472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 8855392031758801862734) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375389) (lf 11408850964) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3260753) (lf 120959433146436) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 981890282822516800) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211795902611) (lf 1116978477548699676) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129856946257) (lf 778260) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11611021453) (lf 3441021) (lf 11611021453) (lf 11611021453)) (node (lf 63225878470707) (lf 1135043456478969976) (lf 63225878470707) (lf 63225878470707)) (node (lf 1549291054145634328) (lf 783720899605282860) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389615707) (lf 15570108479) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838675991) (lf 927848735823216664) (lf 5838675991) (lf 5838675991)) (node (lf 1135012671697289372) (lf 9298113855443775946768) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1990885) (lf 9298122879135705120814) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 93467615510536) (lf 8658034785) (lf 8658034785))) (node (node (lf 86441664369572614215221262) (lf 927836092177694764) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328513094792527882) (lf 9298113859841822457880) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712016041) (lf 981901273442500692) (lf 16712016041) (lf 16712016041)) (node (lf 3326245) (lf 11140382756) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 107759924707364) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 878307492130979886) (lf 6509830173) (lf 6509830173)) (node (lf 14832672909) (lf 8043537106642709839900) (lf 14832672909) (lf 14832672909)) (node (lf 62129722712109) (lf 1135043453861691488) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11342520455) (lf 3318163) (lf 950352) (lf 11342520455)) (node (lf 32438747488267) (lf 1080977171206242382) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327135158341) (lf 6863008542915004121128) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 778276) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 878285499884830736) (lf 13892968591) (lf 13892968591)) (node (lf 16711688375) (lf 702640713149677584) (lf 16711688375) (lf 16711688375)) (node (lf 9224371956382669815962) (lf 7896161321232462676012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 945863680263340100) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87971199107208) (lf 837759151358033948) (lf 87971199107208) (lf 87971199107208)) (node (lf 614467) (lf 7600815246673852039192) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 8043735281518988918842) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 76969169682444) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3473729) (lf 11141021734) (lf 1089541)) (node (lf 352291) (lf 927841589735833654) (lf 352291) (lf 352291)) (node (lf 100949364644900102929432590) (lf 6862972507520915324956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980517101) (lf 909801897895477256) (lf 16980517101) (lf 16980517101))) (node (node (lf 9597722763) (lf 3228009) (lf 945863681672626244) (lf 9597722763)) (node (lf 24741897609229) (lf 1080980471888609364) (lf 24741897609229) (lf 24741897609229)) (node (lf 120960574963908) (lf 8855364989270316662824) (lf 120960574963908) (lf 120960574963908)) (node (lf 13724936103172250566740) (lf 122606686978086) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 87970662170764) (lf 954852740864573456) (lf 87970662170764) (lf 87970662170764)) (node (lf 32439015923739) (lf 774698307187736592) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733455517) (lf 9298239971626505338924) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007735) (lf 122609103437898) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 774711497837576227) (lf 14698373275) (lf 14698373275)) (node (lf 15369674949) (lf 9297933715856727310360) (lf 15369674949) (lf 15369674949)) (node (lf 16577798375) (lf 9298113881832055013440) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 127552744914956) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3195211) (lf 1062942977796210730) (lf 1006706695)) (node (lf 56628540137479) (lf 981886984287633466) (lf 56628540137479) (lf 56628540137479)) (node (lf 1513262256791076880) (lf 8855364982673246896156) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175194347) (lf 909832137485139980) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887580933094851559428) (lf 3178869) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11142328850567594852366) (lf 1117012565295038554) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 9298140890235679752232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 13154115652) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944596496389) (lf 756694357796782104) (lf 15944596496389) (lf 15944596496389)) (node (lf 16980074669) (lf 864770299735310352) (lf 16980074669) (lf 16980074669)) (node (lf 6510321745) (lf 927837187193028654) (lf 6510321745) (lf 6510321745)) (node (lf 2023663) (lf 76974940848136) (lf 2023663) (lf 2023663))) (node (node (lf 14832345229) (lf 107213658783784) (lf 14832345229) (lf 14832345229)) (node (lf 15637979273) (lf 9298023787849274884120) (lf 15637979273) (lf 15637979273)) (node (lf 13282196226605860028456) (lf 8855401038958056620110) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3522845) (lf 13556596756) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3195219) (lf 13288210502) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 105559559266368) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361377491) (lf 6862963506918730334248) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991999184976) (lf 107758515421204) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11289920815357025861650) (lf 6346364587667236257808) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626206978123) (lf 7822239236948668891180) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255266875) (lf 15839256684) (lf 8255266875) (lf 8255266875))) (node (node (lf 10268893319) (lf 963877532842246168) (lf 10268893319) (lf 10268893319)) (node (lf 516151) (lf 9298140877041540218896) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 1116988373153349678) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 108860778528776) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564833) (lf 981879287706239020) (lf 1564833) (lf 1564833)) (node (lf 15772278987) (lf 9298122867041077215256) (lf 15772278987) (lf 15772278987)) (node (lf 7315742795) (lf 1080980466318442580) (lf 7315742795) (lf 7315742795)) (node (lf 3375401) (lf 93463857414180) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 1062977062656868388) (lf 1335429)) (node (lf 4362346513) (lf 981880387217866798) (lf 4362346513) (lf 4362346513)) (node (lf 120959836651660) (lf 9297915703657241051164) (lf 120959836651660) (lf 120959836651660)) (node (lf 68726792429613) (lf 74773166194696) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10268844169) (lf 3490145) (lf 14093811794) (lf 10268844169)) (node (lf 102816082665643) (lf 1135020366734786638) (lf 102816082665643) (lf 102816082665643)) (node (lf 7852499029) (lf 9150422822457658785832) (lf 7852499029) (lf 7852499029)) (node (lf 7718199347) (lf 122608834625572) (lf 7718199347) (lf 7718199347))) (node (node (lf 44531361898509) (lf 878294295977984016) (lf 44531361898509) (lf 44531361898509)) (node (lf 1581225) (lf 7084306408210998558736) (lf 1581225) (lf 1581225)) (node (lf 53332555816989) (lf 9150539918246993887276) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227553884) (lf 909835982755938374) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3959644179) (lf 954852741669879836) (lf 3959644179) (lf 3959644179)) (node (lf 1663171) (lf 8855193843688383250456) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 9150566947541339553850) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 91268860657676) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 11408916522) (lf 4630585349)) (node (lf 24741763391493) (lf 100066497658934) (lf 24741763391493) (lf 24741763391493)) (node (lf 131405532717199) (lf 8043564128240474112028) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906676909) (lf 1044909887320743944) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 3195245) (lf 990907372917112912) (lf 11476787339)) (node (lf 1351104630041640972) (lf 1135023667417153620) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7986667603) (lf 8043735271623384268840) (lf 7986667603) (lf 7986667603)) (node (lf 8121147447) (lf 1004423674323501094) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 981874338628845584) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957843482) (lf 7600842263873569800208) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16980353237) (lf 7822257252446690033710) (lf 16980353237) (lf 16980353237)) (node (lf 974943) (lf 12818743376) (lf 974943) (lf 974943))) (node (node (lf 51129237069837) (lf 783718705078321192) (lf 51129237069837) (lf 51129237069837)) (node (lf 12027664488512300269574) (lf 783709904489005080) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911015) (lf 1080969471202164800) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 8707854071681992327180) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617368583) (lf 3342667) (lf 655410) (lf 2617368583)) (node (lf 96218610196615) (lf 1116994973108994106) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033618231379) (lf 8855392004271011168284) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943823) (lf 122604942393356) (lf 16040943823) (lf 16040943823))) (node (node (lf 95117487743115) (lf 3252619) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384971407) (lf 131954482479200) (lf 131403384971407) (lf 131403384971407)) (node (lf 8120967255) (lf 9150666016837537234984) (lf 8120967255) (lf 8120967255)) (node (lf 8121147509) (lf 13557555274) (lf 8121147509) (lf 8121147509))) (node (node (lf 10182981046451145187346) (lf 878296495538143256) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 2072769) (lf 8043708236831480463376) (lf 2072769) (lf 2072769)) (node (lf 876645) (lf 8043735274921919152174) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 9126969352) (lf 1958079) (lf 1958079))) (node (node (lf 778273) (lf 783720904101576748) (lf 778273) (lf 778273)) (node (lf 127556637982856) (lf 8855364980474223640600) (lf 127556637982856) (lf 127556637982856)) (node (lf 15638257833) (lf 1135020364117311566) (lf 15638257833) (lf 15638257833)) (node (lf 3473695) (lf 15838576660) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13745036271621) (lf 3211609) (lf 129755660517446) (lf 13745036271621)) (node (lf 1333122667058085896) (lf 1080969471201927232) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 8929206034056162730178) (lf 7895981175048344272936) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13577380161132323209296) (lf 122609103093780) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301739535) (lf 89619861889040) (lf 5301739535) (lf 5301739535)) (node (lf 65424633258007) (lf 7895891089861657165840) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357895706) (lf 837764095133827116) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 1826932) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159239) (lf 107212585041944) (lf 12282159239) (lf 12282159239)) (node (lf 1564855) (lf 9298239956233342550032) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 9298276001523035996206) (lf 1925315) (lf 1925315)) (node (lf 17249018097) (lf 127552476479496) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564827) (lf 1080958479508570156) (lf 1564827) (lf 1564827)) (node (lf 15772246155) (lf 1080947480969609240) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 9298239993616737894484) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 13153894436) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 11140481062) (lf 1335431)) (node (lf 10805813393) (lf 1080959579020197934) (lf 10805813393) (lf 10805813393)) (node (lf 129757137633420) (lf 7600833263271384809500) (lf 129757137633420) (lf 129757137633420)) (node (lf 13429788191944845590572) (lf 860280996443275272) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1138699) (lf 3260771) (lf 129757942218856) (lf 1138699)) (node (lf 102816082649227) (lf 981901280086278228) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852433429) (lf 8043645199630836695080) (lf 7852433429) (lf 7852433429)) (node (lf 68727597867109) (lf 120952655151140) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035389081661512728588) (lf 819744752043212816) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 2039977) (lf 756683908678221840) (lf 2039977) (lf 2039977)) (node (lf 68725987057749) (lf 9150548925446248644652) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599005) (lf 1004423676470984774) (lf 16980599005) (lf 16980599005))) (node (node (lf 10537361555) (lf 89620667432988) (lf 10537361555) (lf 10537361555)) (node (lf 1459212463387459588) (lf 7084324427007554584600) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1892455) (lf 927847082797678656) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 8117333081340843999244) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 11409162282) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 1116999922186387510) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1071978770998050958) (lf 7822239228152575868956) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584211047) (lf 122604941901836) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624500363) (lf 3342701) (lf 129750157590608) (lf 13624500363)) (node (lf 15906218155) (lf 1080981571400237142) (lf 15906218155) (lf 15906218155)) (node (lf 7986667543) (lf 9298113868637915480104) (lf 7986667543) (lf 7986667543)) (node (lf 7986667575) (lf 14966669354) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422740499) (lf 1080953530431176720) (lf 3422740499) (lf 3422740499)) (node (lf 1581243) (lf 783705506442493968) (lf 1581243) (lf 1581243)) (node (lf 1826911) (lf 9150422825756193669166) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 122609640308818) (lf 2105591) (lf 2105591))) (node (node (lf 10478164982626875818004) (lf 878307491728326696) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15503843527) (lf 7822239225953552613400) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 9298239982621621616704) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326229) (lf 129749620129812) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134560903) (lf 3539279) (lf 950322) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 954868685058244672) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102158438002440724053245970) (lf 9150548916650155622428) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040714415) (lf 1044912086343999500) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 138551552344160) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510256153) (lf 7084333445201925619756) (lf 6510256153) (lf 6510256153)) (node (lf 16712130793) (lf 1826896) (lf 16712130793) (lf 16712130793))) (node (node (lf 1237015) (lf 837759151089598488) (lf 1237015) (lf 1237015)) (node (lf 1417373) (lf 8043735258429244735504) (lf 1417373) (lf 1417373)) (node (lf 942187) (lf 9298113871936450363438) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 74772159692808) (lf 8658067569) (lf 8658067569))) (node (node (lf 188431) (lf 837764099630121004) (lf 188431) (lf 188431)) (node (lf 58829979639883) (lf 8043735262827291246616) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638241449) (lf 963886874932985940) (lf 15638241449) (lf 15638241449)) (node (lf 3195173) (lf 107759924707348) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9739988966106397196292) (lf 3359067) (lf 120959835799626) (lf 9739988966106397196292)) (node (lf 128104447402121) (lf 1135012670153392192) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929206034056095482002) (lf 9150359772062875484200) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011731837160) (lf 120952655151124) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956875) (lf 95668450910254) (lf 9731956875) (lf 9731956875)) (node (lf 12282290327) (lf 9150269686876188377104) (lf 12282290327) (lf 12282290327)) (node (lf 121510733439131) (lf 8855301941074556616748) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 127550328922162) (lf 16846250203) (lf 16846250203))) (node (node (lf 1253401) (lf 1116999920173121560) (lf 1253401) (lf 1253401)) (node (lf 175930450911294) (lf 7822122132363240767512) (lf 175930450911294) (lf 175930450911294)) (node (lf 8929278100447367282850) (lf 864791190456238134) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 1062924286098538504) (lf 3162371) (lf 3162371))) (node (node (lf 1826967) (lf 1116999921515298860) (lf 1826967) (lf 1826967)) (node (lf 8634058124478159274122) (lf 9298275989428408090648) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 1117010363385905238) (lf 16040943819) (lf 16040943819)) (node (lf 3457325) (lf 14093533220) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p39002 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x992130c23304c1099e1198266855308d4154447f873211fa23cc39908f1097e119825e899f152c26744cd8a961332265c54b09950aae11a82aa878f0e541e3447d873211f2263c54b098d13262a584c8a44b194c86b450f8a92143a285c5490a1514262a485088a1b152428651ff872a47fa8e3c399238d46f611a91bca223152c888461d84661872911c6550d0d488609d82ed231a056a90fc131243b0194131521b9f72061c7ad47c591b61f1290cc2871fd50b7e12f82650b6e0b7a90bd0d904ca16cc1eb521585b6042c081809c8fa71f4c0f3521382b648468d283a28f7b223c3de81588fe3236c3f851d782e2475c0c7481791b6205a907d10105d9483632a8680a417088409852098d560e8c903c83f11a5481609d91dc8fdf45ac3f75203a352234a900c6230c5615fa899c06122650b663ac82d9040947fe03685bd078d47f6085810700590e8e1c583a2a3f715c40108262a3f3121424f849b1fb53f0e24f849b1f8547de1bc8103220947d60b891d8a3e708348f8c193037d47be107889b037e1f3e41a87cea3db0674378845709e947ae26e84d31b6147a626e84d31981479e27084dd09a62fa28f2c6510c9e15fa46cc8db11b1478e2d985e8a3c304cc41b51df8e7e1d1c39351dd871601040ac91a50745476e1cc8393095947662a586cd078613328ebc54b21b2472436684cca12f41b47ec8491212d47563b99145238a15fa8e9c3970c0e15fa8e8c5f10142158414988a30ff3209c3fc51cf8032008404e51cda38a47228e5c01d013947260308264a38f15242a58476a38b16ec2db875885db08c417651458ee6451223dc39908f5470e4598797911e1e5a87dc2330b660982400d0fb1001470607a82d0a37f169c34982f50ac2094c3c888a2a37b181c05f82a885c30de417051bb8b0e172a852c5f10bea42928dcc2dd236f197432c857e873f0e2c1cf51b5845e028414a51b38ebe1c528d6c171099543a61c785f521d246b28d8c03d074946be0f481f3031d46b611780ab05290e962c683a4907f223c41f51aba21a05628d4c88f0f79469e1c581b9222a450c8d2c8410f7f209c3df51a38aca159c38250d98b7a43628d0c7490e960ef421d519f8c860dc407a82cea33b238c47288c4a337040c09751998ec2430a8cbc6430c2a19d21c0c763070146562a0876b0896154a8c9c38b0b1a0e828c8d0f70fb9463e348849f02760564176918d82661eda8c5c6f30ee21d628c4c3950a9a152c1e351878dbe1b843ac5185830e127c0ac518381560a4a406c691093e04ec356910105dd04ce46e880c825b04cc0f6812ca303061c7e5517f844245f6082812aa16b45f42c9858f216945f6806858b201d45ee7fb826b20410bee1b782faa2f300dc1d0807f22ef1e5441c50c386d6430a8bac037074145ce1ca8067021e0f1a8b8c4d109b22f9a8b7c02d033e08128a5c36b0ed6452c8a8916d905245ae4778800a2d307bc100812aa2cf061c8b2cfb904d63f028b1c8930f9323943e451618ed61504320842f0cee457e87d88588de71bd4379857ea2bb08940818130a2b73ff4813826b1ee545662ff866084c708cc13150d9846643628abc26b202545560ca84f6a2a7190c33b51518c86091c168443f8a9a043c21f514f8df611a4285514d9062225e44c8896a2970dbc86151498de2067419a514786ea1c048a2c64f0eb1449e2b091270c3d450e253813b02b545062c48240a27f16a402d83baa27b09ac89dc23f2273020489bc7df0f2b237c3ca51358caa1a12899c06d07ad44c637c8758a25f1dcc393512d91721f82895c5c107b544a6018811b01a1449e45a88dd1139449638784a50d594466115803b2231448e33491218bde186a88fc339040944761d0861f223720ec45cc8d71171445e0e4812701dd1fd688b87f48f131e2446886aca2330ad4121511791ba20da88ac5910082129c1d251138b26090a888c6d102f6132a887c15b221b1f8c3ddc8c10f75442e0f3888111ca1f4a884c0d3109b213446e879ca20f194c34251058caa0b82344c6f70a15188605980ee8c3b16cc13e82ff00d209922abc6210aae1872341c6830e821a22881c5ef0c3d440640688dd119d10fe32f843ea1ff0de416f50ed8a9a197c2214007800e000c87647ed8a9a10fa3c8c7910fd921264478848a1fb1cec33b88ed21f723bc461484391ba21323c0c781108543e642188dd11553fb62f885ef1fd943de46e87f4a1eb211442750eb8be243aa825c5f10bde412a438c78910e143ce00380010b420ee2456c5cb0f071e0c45650f18b961574352480f8f12203a422c783108943be36d8fb2a1db17bc1f350eb916a187a874c3e70f1a1fda873c61f21cb213446e88b490ab1d7c33b42db86f20b6a3c6c78d10a91fa646e87e8a1c722543d7c8c90f5d43860ba81790059437e0bb8173005905be0b7816d0059437607a8120a1b71a142cb8686a1b301b413250d78a920fb421f41e383c6076c37483370e2e435640d88ef11c10e0e1b58382a1a7032c08e50d19f320ad482350cf9f1a40141598feaa19b0ad47d950cb89be13742688bec96bb2d945b084d716b908fe115823ea1934174334905aa18f019403482049f030e2c24e839e9e93431c7a48031006a3e027a4d0c71eaa00ec7a450c7806600e401f8f4aa18b15f42bd808f012a00b2861c21b0701) (ReplayFast.packedGroup 6 0x1c0c28752e581324572934c20f0896032c8ca9269112a076c3d7811e81c3038406b802ca5c718cc34152e18dd2064c1b685230ec2083c2a088911126206c3e488a7066e0cd40df81c10e2e1c548aa80a10be21a4409d861b116a43dc09987d905260bb435e864b113d4b7e225914ca4c3190493052dd81ea49d61c19275023d4b6e37e92d6a5b3040409852d7834e0cf296ac64325a749e44668674a5a321fc3e352cf835e1432966c7c90fa54b2e31992c98bca1a0a475c7170f9f1f3c47552c7813204b2962c5e5234d4b0e08281309f3b0ad47ce52c1833a1bc419b52bf84d6047295ec1c12482047a95dc3a707a54ae61d384aaa56f067427b52b583da07ec0c752b3812e482a958c3bf0afd4abe0308262a55b194c0829107025e102c3f652ab85624072954d2390aa54a9e2d98262a54b49d41c152a3834a1432950c4630a0d4a7e320842ca53b07d4095529b832a147494cc6e709ed4a5e07b8641024209c433b529587da14328bfc09722fd4a4e2c782b522324a46896861ea4d3083c934528f843a0742946c3f101814a2e1f6843ea4a31ba44798643050e230c8b5881b24a20b3a944c0e5025d078e374871703c623848b582cea50f232c33b5285835e1c0c2865283877a10f2940c151037d49fe1de844124fb1d3c2664679850a43fa339c6790e5619ca93dc20f0aa549e610692778eda0e0a93ac7b1106149ce08190fea4e31ffc417526f8ede0e0a936c6350e4d49ae0dc8fd4a4d346548b181c0a4cf18bc8835265832a0702931c103249545363b78383229a154a930c0f70859497e4548676a4bb064c0e0525b873a496690386aea4af1ca41c148cd9066233292ac77f106d1f0e3e487c2a4a73dec3878f78a4a3076c19b44578dce115c27a524f8aa6493644b88caa497195487f52498cbe43fa923c64d05a147e62d991c8a12f47e484b52459eda126c7bd52438242485e90b8676a4831ebc3e5523f90e220f291ec8a50f0d48ee37384f4a33b467438b52398e2e48de4538892a46b46548718120a46709bc801523181ca0742917c05d00be0812916c78b0fa948ae2cb85e8a453079c4505227823e19d490bc7b3119947b63298440a3af006c04e51d58b2248228e8c8a50ac147362cb91e2a383194c33f51bf877a13328dcc0f70241469e3298686a32f3fdc2c89006a31f0acc7b351858c6644d28c1c041241145e64548674a2eb195416e5161904a226a8aac7150b161c5a8a2c23323a90b661bc82d8a28708bc8e8511d87164472878c58521e10b7e11982dea28308cc90b513d8466475a892c22d237d445e1bc91b8a22708cc8e6480d84622032874c231231d434e1c591789f0300d489e48f580664612479c75f232d23c62c5912491df11148b048ed8416434a472c54323d91bd637a914491c702ac87448df86e247021c0c36b07010e961c583a491bb0e2c8ba48db8082469a46bc5f5230523463bd86849193150c8aa48c7807e444a460c22b228122660229116911f01048a1423b845608ea167c371059d0a561178294852708bc14943eb871e0faa442c21721b9154e2a08552876b0e341da43bb871a0eea17ec36f05f9094e116825284a308b41284255845a0952168c37105a10b2e1b882ca87cf0e3c1f3433386da0cca166c371059909061158240847b08ac11e42438456090a177c23105dd0bae11882ea86ff0dac1bf437d86d60df21d0c38b074120d60208f80873b0e2c1ce445f8722117a1dbc38d076d0ee61c683b888b70e4422d445d87221172279c54309e513de2a184f6885b151c21647b5906a1ed2419c8351065209641a8824903320d440c480b906a202a3d9c8350f65079e44c81e6828b22640a247cd91321f3242ec89910b9209e44c88848f6322643d8400f904e003a3f3c8270fcd1e9e41387a68f33209c3cc4813904e204a3c5c88f0f1521a644788688f4b223c3d248a99192231a42dc8c910b5201e46488068fff23243ff47f391921fca44ec8db113921ce46d8872914f2394471488191ca220240ec8e510391ff647287fc913f23bc44f478f91de1e3a43fc8ef10fd21664778858903723bc40d481591de2052452c8c111a12236460888c90f7230443d488b91ae222a432c8d710c9214646b88508f43235c3d0487791be21da431c8df10c51f6646e87d88eff23743bf486d91ba21b239dc8f10e75228e47a873a914323cc39d489f91da1cea2d5c8a90b55227645285aa8fb7229c2d54561913e15823ecc89d0ac11f5e45185608fab22842b041e78fb2079a3e8c7d703cd1ed63ed81e68f371f540f3478f8fa2079a0a2c7b5028902b63cd80ac801f1e3c007478b8f16003a3c3c787001d1e163c2800e8eff1dfc007433586da0cd219bc36d066d13e62a184f889eb150c27a44c38a8a130a215c547085510c62a384308853151c214442f8a8e10ba1f2c38f07c90fa61c783e887c70e3c1f1446187221182344c5490d11472611991c8a35b152c8d651d3846a474a8cac2192329430e3b790c2a33708948cd51158716445288cc58f223145261b69148a27f0e3489f514f8a92453a882c37922090b761bc82dc85c70de417144438a9a110a151c23505450a9e11a82a6854b08d415245078a92141a1ffc39707fd10f62a6843c8877153421d44418a9a1102181c377060511de1cc8476867b0dd419e42658466)) (q (ReplayFast.packedGroup 6 0x51ba996c589265a2302a3cc593048151de26d84e316d151d65b58aff09b22dc2a39d137047d51c62a380fd03cd50ee09d943aa8df1a44a2c546d86ee0de4a35c5bd00da099aa34c5e10dc5519e2b6801b04cd51963ee87e50fc2210c3d288b907ce0344224861aa8af16540219456a6974d2c0df5463a68e090aa30c5a10769517e05585f507d1517639281cf06cd516e41f83a2a8b31b6c24f86aaa8af5104121545586c20d8c60e5453847651463d080d0a89f202c451544d86ea0de4a1e531586ea0de498a544ba4060562a24c15924061aaaa23c0a101a51e863d087e0a88b51041205443918251063f2943f907e0e82a1ec0b3054550ee0ac910d118150e62d0943780aa0eeaa1ac03f02b24434120543384861aaca18c8a50fc550be34886aaa85b0f34266542b86ee0de4a14c06104bd509e3218674a84b0db4374889ea847205441454218eda507e10b9274a83b010c1ce92f1a5e208faa0dc23504660b72a0cc473099d505e3748716a6ef00b48fe9376a82b00fc11d541383da1fb29c1c60b0d090f5e2e0938307ad50463058418a66703f4999540f82e2063aa06c73f28171d3c34040b9817202bc20c54098106501e89b8240a80b014c01b8083280745dc1cf5401876617041ea53ff835e1c0c28553fd81fe040401653fba54a23b29fcc1930dd20cd29fbc7610a2a154a9a4c219088e4d229fac6bf02d60bf2972c287262d197608192e50cba45729f9c52303814fc640b881ea7df11145d053ed8a4632fa9f5c59507454b9618292e49c0b138c26c8e04a5cb4b948cd80b302060cfc1a992f9055215b48e4915ca7d3147428d8df2a6f7083c9bd53e782ca4f9635b82fca7c73ebc15a9002a7c3136c2708ddea7bf4f7c692851718594f7e28a852318494f760bd84ce970f14545c353db8dce4aa2866d007219a428a9ecc149028e08129ebc463098d197687f82db0cba0c5c18291c89ecb04343298f64a7ab06941f9850ca1b71cf437e870121b615fa9e9cdc9088e2d926d1c4471b454f465ff851517e5067e29c9301033e00b29afc76b0c2a1b9c28a8716a4df0a9c32b935e9bb303940964b75843620a49374b5996b2382c5ba84471bb12d665ac844b089237525accb71088a2d629e7c65f021e1102903c5910742481c35253cd855e3a32946c10925194f2e1e583c905054e360b5938ca5830a1c96053c9866e4f0c1c153c784360a1c378819d24de4f1619b93c3903a20aa9e0c0b327794efe04c8130a77b17f415347ff8c860a1c15d87fb0ffe45ac41782cf03aa49da9ddd16d059d4ee637892b6a76f0a1c15d87fb0ffe45ac41782cf0e560e0a9dac217233e1db48b5882907054ece0658f8ca6f7064c3788517066e4dec0e052b1874e14dc37b83ed252a49b4283841503ea11a431392b108794cee44f933aa76303dc1058447275f4c6c871d0e3023d4eb6085825b05c11f463e8811ea757011407753a988c6132a9d3c05304a54e3e32f938ea74b0b6c9d1c1fb06054e8630282a883b3076419b539f8dce1c5a9ced37b037d46ce28f91b290b7216c44a419f833e07429cdc16703cd48de0bd84cca36746cc91b9194a73305c426653978a3e45e20f1c28703c54e561429248a5531d849545393a3fa0b829c5d38b08c61d1c285539187320e5c284538f821e0b829bcc287233e4de419b538d8d7e0bea9c5c4630a12132c1fa90e0a71310fc8de9248a70f0fd40d6850ca7030fb49c052278ebe082c30a80cb244d4e160d48204a70701c409053818e7a1d049bfc50d26fb07d43f647cf8f9e07029bdc7cd10454de640e880291d7064c37488eb038145e630a844b0ec2465491c88950e6245e29bbc29921fd4dd60b891bea6e7065427a537183ea14323c6c42f085a16843c683e8a6df065c19a4297852e49260879248a6db03449b5c7a710814da642083a0a6cf1e2c3fb53658f0620e29b1d22f01394d860fa8130a6bf181c3f652958dee4a529aec6310d094d6e41381950dce079c25c84f4a6b30f0421e5357a1f64d5686c83d8a29b086c8a652cf854e0a8c30392ce9ecb0f042204f5f9efa3d7c1368f64a6a746f420a41bd82a206f29a8c88111254d3e03d8120a69b0e0c0e0934b8f9a20c29a4c0f7023d4d1e97883a2a68b03dc91353438ee618c489a534182c60584176880f0f0d4cfe0cf81a100594cf627a84850e211f463d787d0a677230c33a532f8c8603d442f88590f66202c461932ea673190c07a8891112a45ac3d788a9265f467c997811e917f1e9c45f53378ec649d299ac6c90eb14cce326842ca6631934167532f856619d2996c5cb26571e0c3ef53298fba4c9e34887d88f1b1e343ea532588c6142c3a384caa6471dfc3ee8242a64303d43219226a63f082c970931aa63b03d408f531b8a461d842a95319912a22a43d7889122d603d4321915311be09bc090531783261ba419b53158bfa0a92989c763261d4c463bd8686a61f0e0c38b930d914e20aa985c77324cd4c261438336a60f0e9c1ed5305a44a0fb408681090a1211ac016479f81a6172c3c1879ea607069494a530181d2074291cc76b2472465297fc5e523814bf61ee842ca5f7032c97752d38eda4b4a97cc2db05c2196415452f79ffa4bd62ca92f380860e7412092f18fce2102977c0f5050e047c8cf92eda2d61ea2975c0fd085d4ba62919268a5cf) (q (ReplayFast.packedGroup 6 0x1ab43558209032a2e1c17782ed0a3a13d40b28883110e205c41287b527ce015c98b547b8a96152426d947aa9ab1a443565109a2120fa2a69c789107953462228de88f47034c3d187bb02b9533e2a48c5b1bda145c6f9511d8b1a4472a66c5490a9a532e05f860707fd4f4600d80eea4eb046c2118af297eb15345f08bd1088a2f8a5f8c26b28092f6e0ac8bcfa4061ab25c2c54917e6145c1b18b84970315245c081f103f2153428a93d117b61d9c0e880c301ca0d545808bcf088e086407b927497032e04a658bf10a462fd2a65c5170a3a2feaa2ec83528ba2102998c0fd266152fea5f8552a99318bc34054c790ee20e29ddc0fd0c9a4eeaa62c76d0c82085c22494c3a4be0e0aa60c76b08964654a5fd24d0ced52f63b6837ea4bf497c41754bba61a1c52a5cd473010d38c642087991c62524aa3fc7bf02b54d1617882ec9c6320e43c188410f3220dc3c085a11c6251fc02a85c9010219041089344a96f1d8438d547798b6314e28a8c52a61f1d8c373930e9cf3163473c4b878d2a1ba41774b8197022e1c5c151318ee644c28c6c13b0d2205648c682eea6cb4d942e4529d83d24a72a3ad47728e951662c2945884a3016c12854b5856a231aa32c0a30bde5192a59c7bb0f45502e3bb940b0dc5529e36d84e4a94b1bdc283549f854e15b4131532b8b06392c995823ea9230b141a382aaa91b028c068548b814651b2a3fc5a100aa0ee2a36c5ef07cd387e2d08e1ea8c717c415991b4a74f168c9d3545d8f7e0562a2dd1ab22314f7636893dca88b0f1c03183daa1cf028c2f790e707cd4d1e91f83a29c73010c9f5428d8ede154a145ce471d1a3b34145828d09620b0c1ba837328b90a362408eef051a165402193471c72090a145c28b1d99510e2c9869104824a4617681330fb90a2e746828b1c8d35ee1c0878f105134de948824085170a2c24e8e649a6708349a6428b85163af4146c2bd28990a2e7638e651de604ec2ca80430716384c116837506f21a449a388c704820ab4699824b049a091c69b828b051a48b2699c37506ee0de46bd8d33050e33baa20c7e7048511860a18460a81316540218242a66f0ac4978c5951e6f010ca3144618d2e1182799d47111413c960c380829e1b165402183a09e1717c430f4f0585de204c3eb40a58ed20e0a02bc22d014a015c0074ec3842e4cda760c2ed28b62042755c5f10c3539e61d1911b0c35394e029826b2811393e02194449c9b1a2c3554e318b4201542e4808108920ee2714c23d1c4f44b430d4e1f80aa52f2709ce8d294e16247098e291c4e387c202840f296a38c411f87e10fbe22e43c18e4d1c963c9479991030e1e3cda726ce29296e387e755946d1c62387c7694e31a94e3a34755826904e238c270fd4a71c3e389c7098e8d0b1208fc3ef87831db6392e2d08e438cd2172270fceef1c8e38a4201840d1c4e384c74694a70b123aac70f942b04d208fc3ee87e510861e947218ebd288e39e40508eab28da3b4c7278ed69c873aac15f94669c3f389c7098e8d294e16241ba83791c4609c4a3f823f0fca1e94a4780d11c3e027ca4f4e1f9c4e384c74694a70b123aaca368e431d82387c761805504e2046c89d4e279c4e38a271cc2b11d7938b604091c30b91389e1cd8e8d1d5638e47138e4c9c5338a47168e471c733aac15694671d1a0abc75e4e2d9c263a34a5385890486384c74694a70b121f9441f83a11d9938a67668e291c263a34a5385891c5a09c497894ba9c5b38a47098e8d294e16247558e2d047e09a4718d42b1c4538b674694a70b125102714ce131d563b34714942b04d23a34a538589288538a67098ecd1d560ab4a338e8d294e1624a3683a1106e210c7258e291c3e0ac471c840b1c5a38c40558e4f8bea108c1f34e4b90821f9c7098e8d294e09c44604e139d1a010c01d8e131c9a392c7664e4d9d560ab4a338e8d1c860ac4a524e4b9d1a010c7558e2788221014a4594a49c273a3401a803b0086529c2c48eab1c26392c42587e7047a09a4a1594910822389a725ceab294e3a3401a948d0076010c000946d1c9a3c14725840b1e1652f47864e4d9d56529c7468035291a00ec000946d0822100c7268e53297a393a709ceab294e3a3401a948d0076010c2c48e13285609a411e87df0f06391ca5994b89c273a3401a803b0086529c755946d1c4e384c7148e39080a38c40038e2ca923524470954bd88460ee2a5dce8d006a0e82879c40507a9001e211800721ea43caa5ccecd296f104477754b59d5651b476954b38b0617243348edaa96316842e454af81a622fc88154ad884617d43ce884307cd52ae87a83e6a9531fdc3d29446a94f3ba4755837706f209f487d54a59d560ab4a338ecd1dde3af420882af1c8d528e8bb83a2a94300dc1d191770101527e2fe82aaa93b510411f549b90921f523fac7f50741519e1ba837706f20a94a3382a28f37205c3cd5499a84e200446f5497907a1a4445286aaa92b129c902549380aa020aa48c27b2855523e05080d0a91b51b41bb83790b3e168413380611c51522e3a683750eae0ddc1bc82ad291615b4304826700360a8aa45c37506f20ab415882a51d79522630380bf0555521e01a88c0a86350c44785485a6561722a41c5f10fb152062fa83e69cf33ccc0dc8e78a8ff046c76d547d827651bc90188f4a8f7138c6fd546f8b0a) (ReplayFast.packedGroup 6 0x56ee01a8053280f501c04055b9864e30aaadbc13b11e956d625392f09c0747fc8b982da97fb382c5fe84d91c052c665908b192b67111458f55b180d209928f0d1e105d956be1d7859caaff02c4abf55ad839e1052ad5cb972b5332ec26f8cd0ab4f119c01655a58a621c9aaccd59917fa37d426f8e0a979b2f346dc84df1b59568e0d7833cab4301b4131559fa2ee021aabdc0692af555ce0839572a7cf1da410993e6ab3b542c1b3559b9b42111c6db5599ab322fdc26e8be2ab33138c2708deeaaef07d4abb82daab2f14ac23184aaab2b1e4c040559389c6349aac8c6b702ca48a2ac7c61d04095636030805f06054f4600893d0ab170ea42ce55899752135c5d2558789c6136c68d5585a1b20f4aac1cbad1a52136468f55818f2e1fdaabfc1c301dd55f63f58849227d55ee17f8264aaf300dc88e542389b644fa9f3d3e728460e0a7aec0331eb93b06348813b1d8155de19c80bb25f155d619c82a8aae702cc16d55718a7212c2ab7c1fb0251470e8e18080aadb008c077556b8a6e1c9aab4cc7b1712136463b5565806e5592ab3c4471a115596040917711b9558e08182da8cdf2254454866eaac30b54330555f8206557610f813090e3028c438555b8d224752aacc13305dd555e8de8418aaab1a4409d82eeaaa74d941d045c98b461722aa8c13b05d901f601a807c90e308c44384e298b1e38a2a2dc03b28b54fee10b93faa6ef506c9bb50db8e92436a8a1c2b3228554ce3649532a65700ec99546a58b161a92aa7c58725e5390e2c18e42aa9b00f41d053db8a2a4f6aa0ec595283950ee01f943aa933190ca4c554ba7c6427a9f9c20f27e54b563b692d4a5bb085c96e5113a856444aaa4c49b2a6d547e2d6951e97f3479c5fc55138432544aa81c5172a05551e01f8240a2630dd489854b5845652d2725c5831c95448e2c19122a8ab0d5ca2a547186e251c2aa2c21d031d4fa628b93e8a60314e4980526d8a6e49b2aa1c21726394b7e10c92dea2a30dc48a85539856654e29d3c26f274d50663649418a7ab14cc9ea5541841a0e0298dc20f26354a562989294a60714cc98151b1871646c246bc22f11ad231e11588c6a7830b049e0553f820a47b2a9ec31706cd54ee0f481f5025d068e0d1833c9e6f16542518f36aa7302842f88292aa6f16441d15535a5f20a8aa99c57d0af6438401683c5099954c61f88109087948de3689236aa5716b42d78758a473148c91c452f8a5e54aaa97c6b705f554b605980af21fd216e2a9885b085d54ae2319526aa531a0c208812caa4f069428555258e9e1d2434e91e4aa431beca90552383e607ac0e85521834a11bc299850aaa3f17dc2cb857e80cf019c102551d81ee111c215551b81fa19342185519843e0404102551786160c7c13050cb8276443a03ec26b28e601f26ffce1304d6388a4b7c54d020a08124b6c96d12de15fa560cac109b22b625fcd0cb17f2432c26a8dfeaa2b195c2bf551381ea112c8719194a69b083c3b7934caa2318543af8674aa1f03dc2248641085d543605982a8aa171d043a48726aa131dc437153858a924e12a83c6412981541671f849f1cc1540e0ca94dcaa03083c0df54ed8432111c9fb54dd841e0702a42c20d24b90bb634882eca8ef04f409d8efca87f002c8ee5345996a135c65c510f807e443c120532b856a4caa907cca91972111465d5209a8ee31528c8cc09088a30428c4cdc71bde111c5b15183874e37127a1c13b0d22483ca374ef98456231c8c888d69d633ac475a4eb7a87e204275ac49d093e3c52758ceb1081a103c2008eb5093e3cbc7308f47056a53b275ac49f1d4d3ace42487e49d63126424f8f429d13152c2a491889c3b387476a4e2ba90a090270ec54d0a9647fc7564bf38a9a53746f88be5012e4f4a5c2c3a709592e062d085a31d6a3aec5c08eb11df23a225c0ce691c3a16842d18ebb0db61d442e087430dc63ad42cf8e2b1d662e042548be4970315245f98bf91d6e2e145c04eb383fe07c40c7831d06120f2c8e48eb29c5738742d085a31d761b6c75a85550aba1aac46991a91c5604f478d8e889df31b6c2aa855d2411387673485a10b463aec36d8eb50aaa157435588cf0266167c0c38e1d23063ac41e58eb31df253fc09d9344a3071b6c2aa855d23053c6e01f81589d6b16842d18ebb093e39a2715c54b0a9a3ad48ff8f1a9c3b152c2a68e2b23fe3872904c0432411521e1389486a9ff09ec8e44e898a96153474454fd88223a52a7dc0b3054d53e62a4854d016a0ffaa7bd44507a153d645585c6a9e722ac3c0913e8d4b1c3c3524f8180a63e02a78c6db0b0a4822a77c42329b1537ea6f8838a9db160c79c8ebb224653ae21188b51086522aa41d4830fb93a5e2fe82a89d13168c2d08e8923fe3a5a742c40d1d0953a636d94e79bd637c428b8c589e130e9c6f14eb18a9615342d185a11d6247fc7844871871e11840a18870a9cb13c427792289e3f135c6ee4ebb8a96153475d91ff1e453ade2a5854d0b46168475b91ff1e3d4da601e80d30f4e4da2a71c5fd0c7553862c4803b048511862768460a9bf1e0c2e3547f873e51fc42054dda9ba152c6f184d91be153762a593e189c64f82a6dc4df1b81536602d85a90771535e2718dd090e321c43c3518988f2471c00e856f2311220e3c2882590a2522a02bc6910f7e16441c5888f0276)))) (q (q (ReplayFast.packedGroup 6 0x41b424f8fcaad7700d412087e50f2e20fc04381871fae464c8c056b7a4663ddcb5b8f5aa4675aec9198fe6ad7709c4135902aad73061c7e956b784e209b47b156b59ef23d6c1588f66a66f4cdc7b356b3a11a0ac481f56af84e2501ab25d06925e2400a8fdd61d03d21d5c098896f0206594203ec05300f945163ab87490eaa1d3c8fd9144a063270c4e584dd13a540463b594be9ed357541954f5f9ebe3da413782711fd13da6808826b20613d3604c8f6902592a6e5fc8a9a9e973d341588f4aa77f18041a582a49ed302643a093bf0e921c9c7b4840f04fa0f6aacfc2d52c813da61b0831f0506592c9df950b277e0d84b08956b0226103c20482690e0e0c74ae196af2d4e567c1588f690bde40f2acfcf5b1f723fdc0c3959ead5f3de481680532d5d501e01a940695372ac455184d71535567e46e80372b3d5ac602084a723a95abe83590a30b225592b56c05500a6408ab25c10301b2592a7b4d6ab2d5208f41588f68ad571f943f0883f11723c3430f82b12071514e05082af28a53d6601f8f58ad53163c12056a78b1a42d2ab5c7490e8255aab52cffd056a3eaab4ec74f2c065a7426356a3ad36570ab50d08d207e3ff4b4fc2b12b853be61588ef8ad3b11bc8db569ba0064114158909ead3340e41588ff6ad2f3fe4158903a970718043304b7d97062df2b4ac81b2581497e3b6925f24f15a368b59330acaf064c69948219042201c9984bcd979a58e6b1c968c96fb2df4b2b5693a7b211e2b45c28726615a0e5c180a52d053f767f0848f1fb9599e0ca85172a014efe9df81030c720264096841101b20f6cb25c34b04fa4be29dfc31d0c5e0264b0c812d08224efcb1096672a3e0f6a9dfc5f70c5e586431a8099060e04b42058105087a0f04b1e95c1277e081c31c834b082607a43a4850d01c6036420880c3062e182c14185c10bce2ff45fc964b005215f423f84ab13d727ac52f564b8c7a5454b2593e12d155a463a4874f0d395a36b468bc8a88704eca21568f8eda19d2926d24d0ce55a3626e8bc4ad1736b4b1c8bc4ad1300ec99656878eda19c26f1cde309b22f92b42c3ed08794f863b6867123cf233493b4bdda7c2479c5ee8be0ab8b0364ae247a1855e1e824f5c9eb1556284c3ff8a4aad072e0c86192771c155a061ca839307a559fe14c80d705892e0e5be8213041a2e0ab3ec0e7083159ee37381950a3a13d28b0d31b22c24c5aae0c5b52b81581eafa9606acd31d5c3aa8601055659a405b8204acf314b439356778c665952129c05b04a54a062929280ac6758cc98b5675a3b215fab35c7692cd559ce30588ea9613084c1048b08ace30724113549d8b2a5272a39d473010559be295847f0959582e3a7960b2a29359626c8d64acdb138c26d8d60a8eb05fca3a566b8eba36eab34c0bb2cb1599e2b985790cc158661ca961897fb2ff4b34966717ed59a627184db1bf9599e26b8beaaccb16d41e35619872e5864b31c105087959863b387691b6d597e080806ea27700d489d5139806a44e411d565d80d258f2b2dc46709952df610d820f042a2df2b2cc601055555be0f5956eaca3158cb2855f9ac0657e2b0ec1eb2c39595e5e482091889595611a82c4aca7039c09656518aca1982b27cdb127ea35fab26c58d2ac9592e3a4874f2c9315ec34e846d005958662b89618ac7b1d5c3a487550e8258f2b23c7570eaa591605880af0409590e02480eeaaef1d5c3aa82d505ae55da88fc7570eaa58b4aef911eac831804153563f81760812b1ed1c504cd2f7626b8bdcab4f0e641c984aaa6c30e64ad341e983d24d82b1dc1f5067958e627184e11b5158de11a8a672b46290ab1ac52b0a0d57462e095d0ac0307acb005633a1aa505ab18c15f06054efe08293beac5f1024096514f835e453a642c515190958b630082a48217006c08592f8a29f14ac8a753a5846a08cc9d2562b825a58a620883daac4f1d043a79468ac4b11bc34e562388261a0ab10c56f0aea1982b0fc0e50a7254ec0e8560183f604baafbc4650995570eafb8bad2b8634a2afbd5f72c02344ab0ec1fb0261586e0f98688ac3315dc3305617874e12c2b0ac46907da141ab09c5f70c75584630094faac1f238438a560d8b5a17a2b05c3bd2be1545632d9514ac131d043a785e70dc5581eb01857ea2df05bc8b756058e921d3c232869cac070e641ca84c6ac0357dcae18ba2abff254c4ab857eabfb27ec4ff857e93eb27cc4fa857eabf708d41199562abf3438426655f789c213745d455f588ca46b2af9c33f18dd57c623284c6abdf119488855ed834a0742af5c6a10e2957a60888204abcf083c58455e58a621432af1c59b07b5578604b812cabbf02dc15355dda5ca064c40e87d286671ba419955db8bb6575aaecc5db0d05487e957921e8a6b14d495147c38f860622aebc62d0d0557560bd8302aae755cc97c55d38e821d3c37155d180e20a0a8f7d1ef0aa52cae22584451655573e10a8211163d573626c8cc4a96f229ca5b5289843e4a22a97c1652a5d572e107925caaef55dc10255c98b424cb2ae3c4d91bc1470e02a91c32961571607190deab87137c2718d16a97300d4a5c55c1877a1982128c8ab0fd20942a4ec04329393da601a80431ed109462d48250ab0f561cac155bf910220aa947c539251d56f62228c7a8f4300eca4787a1047d1f3e0ca87cf273d) (q (ReplayFast.packedGroup 6 0x5bec5fe87f32dd63fbcb0c47f3a32e4294b2890c90cd21a448fd90028b5b0d843a7804d0b5a0f3ca8487f3012e27aca858f4d06ae5b9c20796008b5b56bc36a89eb2b0a16b41a587f30e0e465cab993bf22b24294b28849b24b55946b5d9006a14b465c8528ff6aae7040cab9955705b556be7a6958506ae0d2c02687f3012e5834b73965103d607ecb7855858e9e54243f9804d0116025c7a683572dce0cac0bd966507a11fce3a0804d0116025c4f5950b1e9a1d243aa91132dbe0bc418587f3079e5614b5196a12d7e5beaac2c393046656bcac247f39e9a1d2402687410eaa444c185830513d65b7c12280972a1601c4b7e85c1079a58341b192370ace55ac29896a108ee425c90782770fe620bcb418bccadff1fc441656fd93d65b7c7a68749009a1d043aa911305e20c2cb7d80972ad65a8cb5f96a0adf73f5c84f905d1e86428ab78c12f2ae7040cab956d99fae41ac92c90a2ad57062c10249eb86ae27aab0cccd31982136c5ca55c7888a37242718bd0ab0b12a4ac25563877a48da79bc4db1ba927ae31c89ea9d6f571c6f749eb8e4a3adc02680971e9a1c1c3a7834b06c627ac19586d52a1216b41e683cf1e6d40d66d48c430a2e369a79bc4b10bee558cb168661232e598c20596ab2c325bb479b839d25e220f445290352de1586684e8fd324b2419aab1c1032ac655cc8de841693d73adc185874f060607ec178834b0c163d3431a960d2c025be4061957308225bb4b0c84b113d6571275bc7251e9a1d2402687410eaa444c1858f4d0e9201343a0875522260bc42db922b2df2025c1b18b7d01165b3432f96df0c1618f475b83cb074e48dcacc8bcd17f24f84b6c95992df65bf275bc6351e9a013404596cd0cbe1d243a0875522260bc42db8233012217dc1e8919709620e548ff91b72b0a11cca9980d91d6e5aaab7ed6fd07960e9c91b8bf9241d5bf625896ed241d5be6b7c9098adf7153c2e28df0adf3427482c8f431fa55bde03096ccadeb07cc285488b8a4e222c41d4e4f8b2a393aaded5bd18f95bce27d869ca4b3164402084a724b15bbe7d7826d1f2d3cdeb778fca9d6f1c1c31a857f0d163adcb768f371f063f2c7e382af25e13cde01f96ef07423cdc41e88a50d5a5bc682482af1f655bbe81c8fa5055e06e461056edadda3f642508fcaaddb1294251906c9d6f41647d6909d20ce3f4c09d82ed00763adab75cffd211609b481356e98a42146c66456e7adca0caa827cf91209d5b963a78302992706540c98c928253040c09456e38b6e0982ae3d5c717c62fae2688beaab8f137cae3524f8ed6493c33a55cdab9a2e6426b8b92ab9b138cae6556189aa3302337c76b0cde154a7f7d14d171a138c6524f9d8b6e55827c8cf9105623e727c8cf9105663fbab70c58900aa501ab6fc2d5277d5b7686782b121a15b6e8c7909ea8b731ec5c484e318fd463e7bc82712009455e09d945a9e97463c7a55033a066455c7bf55bdab7a31cab6ad6d524ed5b6631e9599179a5a0cb6ac8cd2d1d52060559480a183121c24c90c09fc3127c24b84851fc15aae7c68ff71fea3ee480388db20010136026812cad3f144c6075259a4b20e82916c05b245945165558a83088a2a8a80ccd151a2611146814ef98b2240624bcc979157a136456a404d81ce5b64b6a804d1df25b6432a96110226451292ac221031d4516383969e809b3d3477c96d92bb21954b0887070e921d048a296cd0d1601343939197081247ec7ad8ff71fea3ee47fd8feb11ba0e2c01b8231027602ac92a51fba14a5aec8fd84a70d5a229441e8f0ca14b40e47e5906b20da429415896ab118d5b663178ef981ce3be2b6bc13d0922477289bd2f11ed93f1601a807f226e090a77ccef91f8a5b563a48741081e1c9ab69c593214556163a4874f2d9a1a748db4ef986963be47e295850e0e044c06c96d32c225a7e8cb969f2d7a127424d96bb1f7156167a695850b6e3d341ed830b0bd15b4e08192f8a66f3de499b8f5aada3007413250178b1a161c80b50b18b12163c2ca90b0ad9f040c90f56cd8b6e098ab65d0a3094e3f5a7e2cef91e9a1c1c089841108260f6c1e985ad0bd21b5418590d91f8a3d6c7b692451ef63daca1fc0432ab53f168cb943f11ba20f445290351f8a401aa1fcff72b7640827e2c0370b2a56ec7e2503589361aba7e2cfc5206a1254a1f56c984da4cb2b63c03723a9465e8cb85930b2a41b277cc3611df15b163cc807eab7709acadd4ef987523be2b61c6691ef15afe33495989df33be41e951fb80863f5c7e78fc70bde47eab5dc043214641242f891fb8562447277cc6350b3a17742b2834b2a1a16042b18f4d022647ec1108ef92b4257045fc969fad3e3d6c7dc8ff7006e50fab4fd69f1ef24cde99b8f6cad3f5aec01a917b04d650fc7e04ef98c6a16748fd8221040e17742b2834b2a1a1d043a48727058e558c204806d2d3e3de47ad8f7b1ee23d9c77c8f56ad3f1604089969f1f723fdc8038033093e50fab4fc5650e821d243938409069654342c08113006a5a7c24096bf074621043f38243287e3f5cb60c2b11f8d50fe1d188410f32061ca1f807ead7f41ac831906d20723be47e5569f806a16742e08565069654341ab856b0ad2160431e969f01b2038c1d0802d108204d43df87e7048656645e693e10562412447a8fc6ad3f41acb4f9038ad7b) (ReplayFast.packedGroup 6 0x21d443c878110862194a30844f1c9202b408d8f17079638ba70bc10d005938560f984ca903f127c70b4819893e39fa3edc865108d1eb62a385430a8a15046fd83bd1ba51cde33485470a82113443587e7290d1cce2a385412e6e1134396c863109d16ae3bb970a87cb21ec45842eb8a8a1504a5341e58b42518436d878129e907762a385410cd207742264075875201d20f0c3bd2a7d077643587e7223101d67678ef500ea16040a241d7908e1e04428883707ca000c1d041458a8a150424d86db073a531c27240ad8a8e150cb9a40759dea075c77585970f5a20dc420872d10861f9c03a8e3b1c325cdc71784091c2a52d470b40759072218c41b88430a8e15047789737089e113408d80751c82102474c4075815a01d472740ad907a21ec2a28541015a129c727807b09cd02b641b803710821e647358e83010609ac733881f0a8a1e042a383b70fce08ac099838b0b021ce439b873303ba078405694090562183c19b87d905d616ac40c82fc815b15143c08547076e1f9c42197370b023a8c1c5940904561ce439b81dd03c20794158860f015a1f643bf81450fb539ae7358e8380f6393a735c5450f02151c1db822b0b0200dc3f3879907161ce439b808304d62274a04860f0fb2399e3488e6a85d71a4417547ad8b02237471d8e190086464a396c49b107a223477882551dc5075e0eb8ef48a4f018c1e841d78b02075c41b849b0739075e0eb8e8e84ab150c2a0973883af1cb4b8d972100863c3442087e7107a223445287bf0fd201c42c087390a8607740eb81e50a823a0c08e87ad0f521eac3f8881722d61f2475082cf1dfe18547278e67094e496429386ad03821574348815b000a54bc005825504ed3bfe78688410fce231c7334ea185625022741d4b51ccd1cb6038873903ca1cb4750971b1e1a5c8442087bf0fce3bfc2cb8e83118e19c446587b111da223c7804eff9d423c3442087e70f7e01c4740873903ca1cb4463867111961ec4476888f1dfd3a8e247923e9d433a8c750523f874648fc22dc5430a8a1a3c22d4ea38b2e3a8ab9cc70f0a4d11762a28541030e121c273845d10da21d2b9bc5470a8617bc1f154618a8e1514a30573581460f9222ec5430a8a04f422e567587260ea4b3a571b8a8e1504786971b089d5c862a385412e41029e87b80a7052a065c3bf43e98bde0fa28acc3c922b15cce29192deae631dac2a9572fac5a52243f6572d86ee1b1c3ac572b8d621d3c17e824505c1431e32a815c84cf431c13357298d9a13329d0c33b27415c8e32a91052e460b72a19c59328654e760c9939d262d563eac79104820f006c083826522095c9e34d86990eb15c9636487590d36133ab91c10705515c86786971b08995c7e2d98264a1ab435419b571d88a65c6e432883aae33082c06581c0ac2b1becb0a57178bc219fa923c0fd248d5c56326824711bd5c4e0df87c910560df2b88c6c30d8215fab87c641089219d2952c21725495c3610b80f70eda19042249242ae171b1437157098d8a5c1e1de91bf03f61102426d48d109a522ab82c21700f64a969528120ae0717542ee86f2ae031dc439356fd877a4f3a8a9c5c50eca03d48a9880122a15bc636284cc810f11d42874085810e000404256ed8bf60ffab73c5b90eb15b7e08d8fb2adb346bc0e856bda83600b48fe806105c15aee11982e2ad4f085cb6a56a3872e0e4c20e56a1842e0e0aa27c54706e21934a2782d0ad3f00fc120910da21a054ab41c217254a0472b35d6ed20ce42742538fd2acc3158c2b6863aaca31124a105091a0ce42442488fd2abef082c06587ceabeb17e431d55f18e921cf434053c98ba6176c37945d98e921cf434245d18bb2174437941d5850e1db432195f1059e07540ed93c8abe3200c8b5881d10520cdc0e99276ab5f4cc4999885d101105762f181578eee1a1a002c15d000a055aad0c5970ada17e48c385e8a97f1dac10794bea4d749ac7d74a9f872a2a7aac4c2d52ded561e3b587611b7d5616664958399aa147460855738a425a7aab5cfaf2a930abc8224f9d8c023e7280bc595202d539630596a6a8331d9cb354b0984222c229eac6c92bed4efe3b29660a7171b24af852eb8c9a4baa9adc0372a9114d637b8534a6831b24afa53058b7a568292dc175283147ee37f93d487af19a41eb50d18a865392867c54326b53c161188f04a09f4e449c5501382ca4d027a6d3912609378eac195872b112b067da95c2953f16d42bf4a9b8c32266688d839c809b404c4cc804c92fb378c6f8443388662b044be4433886625d426d8ab88867138c26b896c809b10cc02680971e9a1954b7b83570d0658042f096e69333404c1b184330caa542c02680971e9a5bdc1ab874f0d06178419596e71ed255ac5fc80c316fa2a6c5e6837d106214c4ae287cd154e2a7ca818998a02718bc2194fb5a19e5b7486882af1f613e46136902c93d73e448278fb5055e404a2d6c4ff036110ce4f5950b009a16b41b0843307964566200966288673d3402685ad0cbe5bdc04b89eb2a161c1c3a793bf08660f34b31835708125804b7391bf0daa5b64b6e8fef2ad642965d18d1309b2343a7f7d6bd093612747ec4cef99de091c6704ba589a2137c5d247f38afe57fc4fa84d913d910ce2d6865f13d64efc7a6804d2dee025ca8585110e0e1d3c1ab83d12a120ef4219832b05e2))) (q (ReplayFast.packedGroup 6 0x3a6604c96529d070c5c1a98ba3177e2e4418d833f0cba2f945e08bb30d6e076612381d89d035b8c87d86869cff112c926919483b31ba414381d903b6077c19b93f105f939f615180b72c7d076614386e9059620144018817103a076417e4e7589c64c6c739c35717cd39be12380f50c86237c97681209cd7082c97d48678b1e219a733c5c504ed397e20b96ed083d397630a930e9cb3161c77c486780760ad44334e518ada15942f44e498ae215a42f44e418ae615ac2f44e3d846a5aea71bd11121b138ce15f93149c5f084c10b8afa9c3308bc050877e9c2f52cc0ac4d87845a48b26c0c3cf1dd921d69b688dc90df146c9b9484da3ca1a1a40fc531270d06b60d68d80903305c4aa2443587da10d23d6d30d070510d621d84350fd91cce1f683bd10f111761f6937e88b7505401f813b23550fee1f6841487f31b148df43ad877a38ea0ebc3971c5d051e1de91ec828b1d0439f9706815b1784343407580ea05147f74075828a02b40a385450a8201d40eb83bd07fa377a0ebc075015a15142a08e3b1bbe051c0a283fc80eb0514056814700ea15142a0839903ae116c55c8ddf08d2545421d84fb0961075e1cc80ad028e01d42a28541077a0efc55c8ddf05d611a4a8a857f07f21fb40fa852b0a190516056814700ea15142a0839303ae051422e83bd07822ae46ef846b08d20eb4016951507f604243f6445d872615142a0845b1572377c2358469075a12a4a8a887908820fec70b445b88de118c55187ac828b15142a080ad028a075c77a845b08ba0f2471d83a71bbd116e2a3854507960f3c9e78f211e76116c4378845076a44fc2cf8eb90d4709ec95741d7828a3bd435181d7079e3902351cef5028e02b41f681451ca20f2421d843d0e9e07ec084810d237e02b41c9814700ea15142a08ab92a2a11d41d5802c87c70ef49ba874f0875075e77a8147015a0fb40a285450a8221d420781d7090a3cec71983c922b2046c71d8b6883af121472c40ad828e051403a85470a8a15046e68a8b151a075c3518e191b8a1ccc6c385470a822a3454580750a8a37340a38ef5028a1a8c0eb8e191b8a207c2a3854100ea05140a385451b9a2a2c54681d70d46206470c8dc51dea127c24b82eb1c9211bc2bf85eb0e660f242a180ad1e563c7402a83b7108e21441f140ad8a8e151435188190e660f242078e3d1ce639d4056805521ea0eda399c5470a8201d40a281470a8a37345458a8d03ae1a8c40c8e191b8a3bd471b8f2d092e3d04207840d1cbe14c47a2811b0062375c39986151099392628781f309920f24720c4851e75386623183ad1c820f2422ece371e76117474048198d46151c2a08819230536060d4802c9033051c0a28ef51b02121440c8f3a9b0301d42a38541151a2a2c2a28dcd028e36042378d8707e615fa6c3c5450a82151c6e691f50baa39245ea4d8180ea051c35183c90a8e15045468a8b0a8a373426383f303b9206627d849710311a8e2a38541028e1a8c7f78dc48d4715042a385452b2e37320ebc5470a8215146e68147028a01d477a8e5d2b2e075a1fec52b0955075e77a8075028a051c72e85470a8237146c383cd1c3215142a085471b9a051c6e28ef500ea051472e8a8b0a7e48dc1e88d810d46075c04a8cad23f2125c7e18819048e353c73583792d3a375c35091871ba9075e77a8075028e151c2a08dc5028a39741e886a30a8a37342378a8d1516399c0f9817121c22f540eb850d07fa15fc2ea8e4989c23752351c5470a822a3454586f705d6375c2ea8e4883af15142a085471b9a371473381711dea01d40a281471cba0f4491b84fb1cd6375c35086a31baa17542f395b10a66151c2a08bd51b8a3bd42a28c4d02a23f0c7378e751ce6075c89f4e6b8a62051a733cef500ea05140a38e5d07a215142a085471b9a2a3454584cd2de207746ea86a11bae0fcc2988627082939762a38541151a2a2c2a28dcd07960f3c0238e411b8a394624f8e809c931a846ea4e4188c64e2c9eb84c90e8e1b340f990e10afe0ff42874dfb87e658d23d6d515087611041fc81fb2e5215fa21ac1f5086a143a0a3c5470a8615142a081471bf6374c3d68e3b8992131c0fd874f088138d610f917c9b0f126c78941478a82150c56385471ba615146fd839900ea1eb40a38de72c1611040fd8e34828f01d477a84810a82150c2a38dd30f5a4f3c6b485451bf648dc6c38ac7073254c471a81fb028e43840bc844108fa0eacb1e83d3218a33241238fc29c6b5ca48df874f0d9210ec717c3ef0afd386670c8f0f094e39f270cc48f092639ba43cc43b087a1d249b848758a0e14243a4937c90cf519488c4865835e4b9a39bc5310a0d0bae37d86ff0afd095632987ec83cb041422041dd8b5e1b242bf41459dea21d40a286690a8e15040ee873304aa079439b946105d6211a39bcf0708023c5a12ac6690a8e15042268867111a125c12a41e58b0a079478e42eb90ca11320eecef510ea051433485470a821134433887b05d6125c43c83cb03ba38d439b8e9e83bb3bd443a86690a8e150422681450e66219c43d8879081e100474c81dd1ca121e6175849f1cdd05162c2814483af151c2a181d690eb21d477a8585028a3b3a43acef1082210342018ef50a8e150443a84971cba3cac056884f108a218ca30844f1e3a046c1e58e3490eb3bd42a3854105d6) (q (ReplayFast.packedGroup 6 0x14441aa8913041e5d3c49684450aa6224c45387c9112e22443208547058e0e24bb58917061a248477f86b71292228429886f1127148b63b5851106aa244c107974f125a11142a988970c82151cbb4976b122e0c349168920aed71714a5f576987320e5c43289390dce5d9e1a28948ae83123c1aa9740aeb75d6c56d876b15c15d6e3b2876715ad5d06247802700325d041a980eea30b1dec8c24a91888e112c548575389b22532a52c39707325292ba8d2e126354d0e81b8fa3055e3fd2247c48f0caa5d4a85bc77f0f26020a854c39507321adc35a8a2d27ba2992247d75312525d3c52e8393072e29c42239343082a08641c983990c1618cc31789e515021d84ba88893114e5d6c4c9939114d214543738711215242dc2479765895e2982badc5232eb55d4698d93f72ea15d8e9c88a68a6875d3c52e89292ea629c422382190a224d0c30586330c5e279454087610aa6224c453975b132614cc9cf8a68aeb708643b0855311261f241cb83992e3257dcb9b819114d21b942875343a6865d4cbad97178eee5c5abadc53b150229c4494974f14ba111c29c8a612eb629f29a1d74f14ba24a4ba98a7107260e5c4c9976308324d0c06193b115015d8e013839300320e5c0778418aec30e541cc975f82e21322baec0712d015d6e350908eaeb31b14b015753aea65a02babc73714d15d4e53c89292e9e297422480f700e25d4c5408a710e6e29a410c81210f5e22548ca85110a26569c5304737872e0e6437b8736aea729e4ba7975314b95d3e32f974eaea701c4ba98a70aeab2914373886514d15d4e07b8449043204843d78895232a53b498d85112ea329a49c88992ae9f0e541cb810f08855d362f083d4ae970a1cba357498ca610ea9c8c1a527215d1e9a492ed26615d1627184d92e8a2acc3628a9cae8b1364b018a9ca1db043c876574381ca5d061c98397082d16ae2f085aaabdb43649c75585843a57b29e1d31727865502ab9d5732b0914163ac85052e795cfe20387ecae7b5c9c23e573b8a620ffab9cccef18e95cde29192a9841e4aa2b9ac0bd07fd5cbe28284aea09f14ac82754b78a460e04a5b882aae4317dc2fc8758abd35914af4571d8c6e18a42bf571ba36e15fc2fe90feaca31374b2857078e7a1a72b5dd33f043e081409780d521bd5a7627d853cacdf101c258565b8bee17f493956519722138c65e563f893a4bc2ab3cb312ace349ab1ad3a1070e1d62b0cd3891c6d5756657844719a11a262988688ab9b137c6fe5593893a4bd2858c17525cd405e362965aa01b42c480b900d0b06402aa97d52d275553d6ac98baaa993119c25654c7ab9a5862a59c4dd09a233122dcc5b90d8a0f1aa54c5370961529e3bb9487ac4e1a1aa30c3490c414db62fe936ca8931644a4a51598aea4562a0ac395078657bc2bf53f380820e82239c395078605d423953f18d220bba239c4cb08e615fa9e2c5870b46554a9bfc7730d0d4df6b3784b0a6e75c741ce4bc5886a2f129b8c73f0e9e1a1a9b6ce97054a02dc17042c18bfa0b0431d4bd7888e2f5a9a8d08b0db6423a99ac6532cc94c3608182e0a5fb041412a52fb82e24b9e36284caa55b1bac4375267841e145c2a9524d8bfa0b04a86523f8eee1784911520d8c5e1dcc906522d86de1adc4505211a42200128fcc6d12ba9469ea549462a3070ef40f251598536445a22cc05507221e043bf8459287138de71b91fea18b099487d806521fd3f0e0fd81ed0126063a3cdc1650f3654ba7a2c51d0f9d3d0615181092e5d3cee15794569e5b04cc116869102761f643bf824f05d93cae418885d0892190407b92fd01ee1124418882f0f6222a408f970f1e43030c305841a9e3b152c99a4f178ee618bc89a46818ee618bc3404f13860a0992787c10325113c1e06193f29e031124b6a4eff9036148c3748193262e5094a0b915527e61aec35e91428d0317943404ef98d1e04f4a244ef5835211ac2844ef1820a49fc1de956f07a63bae20296629dc70dbc0b287b49d3f126424b8fd89d0737bc6e2844916c139ce0f781fd031d2f9634f86110e212f063b181950a3a34ca5dfc0f72ca12e8e365830289ef154c9a884f691d749e40c993c4886b10d45f2877911d62f8c7398e9f17462ecc32a94c897473a0c57a8bc117220d4c5d1835516fe032c5f0843517ca3b8c5e893490f5245acb8a830f177d3b8e74f8e7311d62f8c21a8be50ef218bc8e04e9f9ce63a0c57a835317460d545bf80cb17c223ac5f1843517ca1de45f393b1234e2f4273ac7fd100539ce4758be3086a17845f24bc1886a0c945f249698e5e0cd2475ce9f1d0623ac57a44359d062bd421a8be306a62e8c475c35516fe2f849748e72886b10d47418af506aa2dfc1a98ba30196082c4758bd101ee047c21a835516fe1ebc44a8e7517c123ae3bd84351d062bd41aa8b7f06a62e8c065820b17c21d9c73a88950f5e4c745d9928b220e2f7c305862f27d257dc5f344359d062bd41aa8b7f06a62e8c065820b06e625a44b58ee317ce1d747758be30ef62f84291844717a2153432991072bb61a1c30586250ba623acafb857f17822f7c37e972708693bae7418eeb15e93b8e7418af51dc62f8c775c44b17c13b8e3ba8ee324ce2f42771ce8315ea111c5f04ecfacc248aa751c22525593a0e1828e829d430ef4b314e839d0639ca74fc3531745) (ReplayFast.packedGroup 6 0xe6484b4461808616549a3846087d744043554389801e215c1f5430d845600ec051932280330c9c00c42538c86190454a974f144906f62d48252804f182cb6e401994e2150400c830d15020084507837107260e5c1fe8a5d01fa1c4425b80271326083c4f488c9082a1064532853701865d841c48a61037a258a013c737004e0e4c29d80e51cbd12de1868a81004e00641fe873714d229c41c985110a2e12dc72f48c994e2232426c89628e230c34540873714d206540ce87111325232600c84bf812e5a021fec395072e598a1c4c39507324f74bb088e8803329c41868a8107fa529453483890186008400c8a79141e24a407a821911c2544c08f85170f52264c8b580ed233e2794143871087fb0e24061801914f224a40108a0f0a22544c538438994e2006453c89290042283c25f85112a260c3454083890a6229a21c4c9290042006453c88e10432283c3218511249e0ff43b5919526720c34a60858321ce22448b588df0b46467c2f8887f1502240c1c4853b224e264c37588c88e230d4452244bf803229e41868a8107260e64a5296a314d2182c52485132ec90ff649488e10432006453c876b0042283c32180f5061a2a0448183890a22493c8ca94c110b6224444a93390b0616848b5885910fe1ebc8cf929f024202842fa8031224e187c29d85310a6e22d44c98a6914c211649564019861a2a041c983970c5e1064494830d1502006401384bf14e2238429d899304160ff45308021141e03d406180ef0056297496589bf023e1ea48b5971509ba28b454c86c714f912fe1868a810c5e27c21fec30d150218bc1c9839713590c361fe871114e20c344c985110a2a5d8a1fec3fd0c1629c41c9839711c212fc49448e18896111c53c802b14b91c4653887610042283c388892901ea08642a988950f5e2384061811e91c30ff4305891a8e230ff43058393072e12fe20c830d096f03944c9448f896e13d21fec3fd14c2429cad343fd94e20c344c990a7272229a428a83fd097e1d842a0848f0042283c1b88f131142227c44b882711c2154c38881d3090a13d2789cf1314e1429e288848f14e21d848548711061a264c29c8a6107fa0e4c1cc849b090a429a854c30d132614e453084bf14e21d842a0848f0042283c1b888e1113e3c4e3588a9989a2580c53243fd897e0ff453c8a710ec215041868993091e0084507837107260e541cb802b14ba111c49480e5082e144438b88e1113e42a453e88c58bc20f421feca711532144452483fd0042283c3218761061a264c24785330a7229a45308675249e232c46281d3104e229c99e4a9994e20c344c9939114d21454524830d2e86264a1fec395072e11141fe4a498042283c321892914070864225924e93e30e4c1cb8414861b0c3453848e9945a05944b1448f872e0e643749754861b0c342478a7c897f00845078395072e18f4326843b14b9123e26b84e314ca5d844b1430d891e0084507837114e215043b0820f0a465d64532830d14d2065437390cf119623a452e864d114212dc25f910b09e923a61c98395072e598c1e8843b125217042f0863d14f2112c33b448f8042283c1ca839701ea03f449483fdacc62972186c30d07260e641fe430d94c229c4268975914c900ae1ca83972e9100860158021061a197454088e9148a1ba44c9848f14f25d3c52e89f101ce29c422291612e6e0a1430582c493e300ac010830d0cba0d9c474c02b00420c3432e8a81091e29e43af89930ad215dc1c983970732219453481950a3a0d1c4f2863b0c2a4e7c47487cd0832030ca6e8a70891f008432e8a71020648fc53e92b309c6258a015c30d0042123c39b8345004e15dc1ad82a924e61d5408192f9044a0de4015857103620814abd827b0261123ebab830d132629c428b820f091e5d3c52e89e98c1618bc53c8641088a493a247c393072e123c53089ad8a6e1052247c91b018629c418689930a42083cba78a5d07260e5c20a853114d2540c3e4889309ba29f491f8a79088a5cc2186cf0f0043123cba0830d004126160778fb4804300841aa89a1062e26144d68319129926b60bf8393072a09a427191cf2e9a26a24c4c211269d00861ab80210a220d544d689a506a626848bc898893c31d944eec0f7089219042e29242922f0c04132430d891e5d0448b830c936b030c92e495789c6136454a9759150d0c361a9802104165d3c2bd85690aee15c452489e91406151c07b89b5061a27744fa84472636226c4f08ee30646255a4f0c397073206540c989f110ca27824dac0211492280c2bd85690aee15c44fa89b52e9e27a407b820b088e4c6c44a87af024201ec18c8956949306cc013801901de008410585112e9e0e541cb80cb14922a3407b8fa91f4e108c08f833f0f56294c3e4925c9493032c0d98027003203bc10585110aee249454c8761067e0aa452496731f69249606584471f55246e1c983970831245e1ab848e91cb4904a8141bda59a06f2010c93d11ca25048c288e512820d5401080270aee15c400c891b01de0cfcb9182a91f6a1c94a9e8f1291cb0d54489820f2e9e24b4288876b088a154c448889310fe1f244538917128a0d4c48d88e5124a0e641cb886512724d7cbb348e58ed6083c2888399032606fc91689490a6214dc49c893102a2239448792fb126948b630a9416922f48b4492836d0ed6))))) (q (q (q (ReplayFast.packedGroup 6 0x14744744973818659524b4c96905f525ae18d896b063225624b6c52314311f0e10487c323e125ae51184e3143123860d788e092cf28643b887731446287c4b389b7063a138c4ac49678dee1d043b88a2312ba11745084963809a460a2bdc2690af525762e289408e371dbc952437f8ec60dfa38cc71b0e521c624abc5952b7525362d9827f2391252600c87472e0654224a2d19f1cea0aea4a0c21b088a1904337493da3d24d1249cc5951cb124d674f8fd2926309b4a1d492d918e00fc88649298d8616fa492c76329760dfa056c777015924862d48d869227146c29285211c11243e107820d04162d3a470c2350e060cf2462c20d0416249a3e7c5230e2d1c460a291c08cdf1db4a61457b84ca3d7a2bbc44b264115c63bb94688ad320bc1be44bf857a4e8225bc0cb09570a1c7cc448f906649da22bc36b032a35ea1fec0f5259a5c621ccc04d0d09074e0e990d48043151c0104397842649da1c9c44b0ce904a63b9935c80570a1c30a904680431934799401987260e6400c80212ec200ac25b84ab0cdd00ae00c839907260084bb089772eb22b6c27084ab0e210086010832123b600ac22b8129154d0e563208f008253115c516402b872e2aea010c02115760064ad38a2480430064ad381288033008400c832107260e544f840198042244c487801909b225ec24789ad07fa00ac3208445144a14441c98395147e0f442e094be8033244c487897709b62b6c4d6802115ae25dc489890f144a006406185110af615a42bb8571147e082429b852b01ce2b7c47089f50ebe18543e740219226243c0108993091e25dc26d8ada891f135c26c897e80572a344ab896680430e4c1ca88c5097e244c4878019018624844928021091e135c22b85370a722ba44d4802b27622a52247c913121e1514288848f15b6286c26986b501ea00ac5538a8d0a6e14e4295864d15be2684564875d0dce082c86788a0924b244c4878511042e249456d84d300562a9c54685370a7214ac07b8adf134226fc56449259226243c8ed84569243244c487893d09ae2512489d759072a580c3a7873f00320e4c20983d107a61a141408e48921f243c1c98399157612b4094490f9576476c19083968cdf5d144b5445789a2135c5594397953a137456141298af615a42bb8571144a2a7426f896c803300641c98395072e04a422b84d109ae13641e88419005617843198a9512fe2acc4ff95e10a72251449289a888af04a400c85110af615a42bb83930ae20e541cb83d108320f4c2f0860b0c5e18cc56d8adf13ea134c26d875d154e25dc29c852b012e268456495f7127904a61c9839508ae04a41e8453b82d61e3a247c36b06e2008450d4457803214441c98395072e2b5c26884d709b22abc570897b0a6e14e4295831515ca26945668a3d0ec2083c0ca86e706de05ac20c83d30c16025c4a08457091e2a4222bc6e72551094e3b686768253094c0948a1b06e2170400c8393072a0e5c20c84572cc62a3407e866f119614ea337c3950a220e4c1e98097144a25dc51f85370a56082456f90cf159114ee305866f121d115e305866f0b820e4c1ca8397127a03d41e9807108ae1124546843d087607d40fd874f0e9214ec461890f8ce21d7c3928ade8a770e5c1cc850f159203d41b8866f0a8a45ac8cf82d1050a091419e830314a628e437886bf22a2227c4e785e72eb5115e288867311961ec4413812103a6082c4d0853b0a7214cc5078aa708ae2b22094c2530b820e4c1cb974f00422a3420c860b121e04a449e975d2e19243e33785c112ee084c9f0466f8c82190c546974f1435094e2e080190a220e4c1cb82530cde504473f466f8ed6136426b84d10a8a14441ca8397121e251449883150a6e14e429589211292244c49c836f02d61afc10786e7032a19bc496848f887a10ec078863d091d19be3b584450c822912129c5c1003213642888393072a0e5c1fe83d30832025c3058a2512ce28fc107866e80330064bac976104a624a449a8977129a137429c896a926b138427187110a722682494cadb12fe25cc4d44253872a580c3a78397073213240fd844303e61d1c287895d06de1ac4bb097590a2224a44f489352eb6258c56d8ad1152a2ba457082530a821b9c2228a459142225c933496384120e541cb844306de138c5648a8d15ae2b7c2a181950c821b9cac8889f01fa20a44b18a1a926b5d841ca839909920e4c1e9893507a127a61c98395072e25dc4b3820f07a60f4420c85c10c1619bc4bd89358bca58048e7466f888a19043374929aec25d64494897712fe14dc26e896a925314dc494871080332aec8ed8a9d0a2215ec2b485770ae2137c26e896d158600644f48a872d02025c49a8447229928fe29c9753134114ee29d89a0945b134c56d4a25944a2a9c26c896a944b134426a8976941f2b7c2688ab693e30f441e9809b1c9127a61ca839713d2598c49a49e9a5be00ac55f41298442025c09449e5a6965a824dfc36b219e22024d6c393072a0f4c1e885e7239d264e1c98395118922064189540891f150c0f387d311422204247497389be14e4ba24963814a00824aec39507325d84bac93dd12ba28fc2718a3892535d6427084df15b5246e1358f6a920708340ca81be91d31b9c3b1871491c325cc26c8ac89193028c15785f505291cde0658d328e235d1455344b78726) (q (ReplayFast.packedGroup 6 0xbe40f349fb8ec65a84aa08910866b0cd450383368593000c1b88307063a0c7c4ed895313f61adc9f382c9113d287e19095fc94372144a404a198d6258c250bca590a2a293a50ad0e30aa5284e2a2939a941f08349894a0b931e032c4914a07852244922f9c0c30be528164c084e315cd27fe2be856b0af208cc2b991f906120c2c21949f18ed6190490b934893d70ab40128235002e26124d2c4bb1265268607696548007000c4ff89a52bf62684505844713d624fa4d2c9ff134a000c4f88233046a57eca0d9175122a18f449f8317046a249c10d8a05123240fc7fe82b12da928164938361128e25641af891093e327c408989a5000608cc11a9175140a26f42b580250af208d400b835506a60d5c07789b10c763ed2502c9ff13e20c5c18e831f12c2138c53d49f193fe08640898541000616ac11982350ede281c507896b21862814a0d82db0e9e18f407893a513e228ba508c30713b5283e50589eb01ee0864119823528360b6c3a7863d0e9207d40fd93a514761dbc1b590c3229a20c4288885d085e10b41d983dd099a143455e8acb0d7e05ac8684a07800627fc5038233046a506c8ba82db0e9258ec52a4a0b8b5608cc11a9175151d281e3b782190b5645348618a05148e238454485170a2a26541a88a96940b144479549ff800616ac54589a5139627ac56a86410a8e08cc11a95fb28360b6c49d89a10e9e1d2407881f5274a0cf451b8a5113e20c5c53649f186de08cc11a876d042e415c81f9027065e0cc619882f305ea48a24f5c233046a45d24d2c003046608d48ba89a48d3f505c987869e93d30e9c20c49dd804a15e420c973b083d275e3588302935b1d8cb5049a5800616acafd89d7134a268449f8447151d269611982692dd6390418d89d7000608d411982db01e257ec4d2893f14ea1dbc8ad8071254926964eb876b04665bac2e08003046a0b6c07895fb04d2005c8ad8071242a269495289ac93af000cafd82690b5608cc11a801715162b5449d89a122b63ff481396eb00e248541368e41064e5c3453649cf94da258426c8a62936f18f433749ad800616ac4938a5b14da1dac10c832113ba29ea4d4c0f72549269600185ab127624ac4a089269343000c2d589a112cf259c49d49a1800616ac4c9c44b08922a2a4c5c919089627ca4bfc0c3283d25b63b696a1105e22a441887b1042e08cc224864123724a5c92f826f1fd125ae96f914d12cf111449549598a464532466d687119a52f20d1c235034524763b6891d13562b4c0ca8d32923b18544c38bc113dd23fe4c189d1137a26c44ea89c7041a39723eac0cb17810e5610b83948d3f24dc47089228b57043c32f8e3c8007286400189590faa137c50981238a6e585a001c5ab0006275c4b58a0b11fe262c50f9279105e22a40918a190d3e182c3fb8a1122fe2474065844b1f5516ae3ea81230006275c4b58a0b046a18bc4f58a190a9e430c418882712ce14dc50984dd09a2288c2d58a1492cf1f5431787730246106c77291df0e4e542c1ee91310dca1bdc50392b7142d23fe1b187d48ff33eac1578ffc8fef1904222968e8d3f000c34f89d68fab1fdc09187d5142e14cc50c87f91426137cac289588ff31f5450b87f70a66585a3eaca270faa289c4b58a0b0ec61fe41c1882b114e20c441387f7261e23a430588ff0692281a47fca270dce1fdc091819d256e48ec1ee8485083614e450948798a72585a3fbc00312d6282c4c58a2706ce238450b851d0ff21fdc305930e8fef000c4eb81230d3f08d47da4123800625ac091869f0fee1af647083668d3f25ac5058a190d3e048c50c898b0d7a030c4b58a0b2a06285c37b853112ce1c9a091c36312d6282c072891d039e1af406187f9144e1fdc3b196a110621ec450c934914220fb4981873d0e92048c33f887907921052091c00313ae25ac5058763123a5a8441788a910621ec41198a1f0c2a4e5c2258fd7200a40b482e81230ce609ac0c3943a8ff325ac505821b14311fde5138a1712d6282c06187f71782262a3fbca1712d6282c3b1857d0052073c072891d14325a8428a882b114e23a4b0b8a1308fa3f823eac51514311af6061800312d6282c30586bd144e1d8c3ea898b06ce08344708f45142d1f564b58a0b0d7a289c3b1856b0af2000c31d840b0c16030c072891d14325a84418882b0f62229c9a48a110ca61fb4078941f0692281c2a794168d7b1af41b1898a8d7b25ac505862f143e104420980c324f220c43e68a192a06285c4708a072b9614842588a128007000c1b08a268007000c319835f131625ac5058347140e064c50c85232caa030c9a6469f8f9220ac86145f38c165952127c3a7083d09362f091c080070d84513896b14160d7c4c5820d070220bc4548829103620c43e6882d11b2287c3b682ad11fe08a41198347140e064c9fc9317049e256418e8309064226dc7208a051446171417282e70d6e1b74350869f0be6000c31f824d1d725092001c7d50fae46a43fc8293000602840ac81ba8be717cc3068670849f08cc1278a0523f20c2c50a84db1445093e4b58a0b041a0e04414881b262e4fe437481931056229c41887cd105a205c3b688ff04520b94173816512fe053c4b681c10e2e4554050953922861fdc35e878b049e0bf24bfc96b141608341c088310f9a064c9408a1323e625ee288961692ef) (ReplayFast.packedGroup 6 0x28ac4b2c23323f2298c4e784d7062a29ea3c8c761000608cc861914d25ba20c4414851f0a2a030c3d8885d22d622140de8a89150628bc0d2928f23f2259426c8a84837b01c4001823326664bac998924728be215c3c8915b0379178e001823314da1d8cb5088310f622214038915b146e0c1c4e542f780060dc417b8a6d15161d8c2a3864d25ba5a84418882910561ec442e916b114e221499993312e2a01c44e585e314a20d340d188e113e61b9456382b3113e4e7c2788a228bc708cca1286b715b2178c14142f7800603d43b082f72186453496e88311052147c28a80c30f6221748b5888500e200c493d8a8915060694947896509c65c1454989c10bc64c1a93dd33325d64cc4923971528be215c4278799108a524c26c913e85ef08640018a5b05ee290c1a688e113c6299c9fb93db112222548b587af26620acc9a442f78006193451287610432150407a8371046608d493d8a7b063e26f41239715203a407c19782f6a4f7000c3268a250ec215041b886b711460d7c405968b13c5268631989a0862708cc8fc831314c6135c53d4979927e49ec4d1897906aa29d24bccad5151e4a4457187610006430c8a692dd1062144428f8515018621745558acb266606941ee8509251e118c4bc529180060d741a8836514ea29544fb90c3050e4eea93dc003127e03d456a8a8f24f62b8c9488a750ede430c8a6921d25ba20c4288852113ee030c42e863915564ccc1ee9297874e1072948c00306b60d144fb8a552503032cba5527ba762148c065914d13ee0d4c53a4a1186ce2384001837113de261c50089e713c6150c37381952a8219343b18829113e288c508525f850626c24c9d16b05664cc24b3c99312cd49469288922a4874944528524180064c7497787b114b2232c47951fd82de063a37dc6fb08ea549a852c533034a47f25fcc5970c752e968528ba51752135468d497d97ba2fe44be406780d6019a91ac5dd0baa15fa918c51d2bed48b63b5927aa43b032ca0f5217a2160742900c0bf0c0e0a9a8fec21f246147be086802ca3cb4e0480951db867a0814169921c8a5b118c9d4852d2c35473e0ca923b2b7e55028e0c195041e13da8dbc44b043248d28c5c4492b654616000800b02b145fea4d83b8a2f34ffc20488648b9f036409545cdaafa06f22aac5cf0aaa1732792c0331e4916d62da96e680330064b8d516f80325aea8acc0192e3944c600c9392a23f00648ac42eb80320baa0eec01903b906b600c81ac909b0064426511780325af2885c019267d439e00c97028ba300642e850e380325c42870c01927911fce00c87f2a1bf0064ae250db8032582a86ac0192a29434600c9524a19f0064a8f50c180324dda854c01927f9067e00c819ea14f00648db50478032436a809c0192561038600c80e09fd300649004f4d803247927a1c019222d3cce00c918a8de700643794f2b8032437a0b7c01902dd3c4e00c90e0805b0064016457f803215fa4b4c82d1052205c40d89689e0b00641bc952d22de4eaa75cd53b01811a6e34d84fd08fd155e387855690930fac803849f1f710fae1f58eb904663f021f5c2332d6e000c78282471e2600fc13683eb20b64284aa885931022212441f913f074641d41e590689e27400c7fa8f43200d0fae01f826d20b6428434890e92aa2164c26d83ea9e0b000c11982351fce40ac80f901d205e00fc348813b28de1b6c73a88cf050e5562780c233046a3b76822826d203910ce2be856b0af215cc2194ec5874e0f4275ccfb904da3f52751c34f06ca263a73fc03f1ceb1a44a194e5f82761a449484e5d86a6249a562c3571401284e001837104660d841af8353148229644d58947161229fc8fc819301ea0df45628a131061396672a836114820c244c0424d8eee093272ac57d0ad615e42b989db061257fa701c003050e28a4717834911c20cfc4c68a351c0628aa724c58d21a538f651b891f088e28ba717ca2906962902704c13b0d223c1247cc8f9120a2f044834e03841a14745e082b3261d28ee51b8a2f088a28ea6ffcae129ed361e2be802926f935ee1238a44849f14e41274a8195021062574c7490d0d1186244846095cb1d8ca0b42538c86094a570c1052e7d2b7e3bd8ea295b71bdcb3c4a95aaee2a5256bcdff1d192b4637b95e4959b1dec89a4ac9843638ba0d4c21724ed021e0d480868d831b04a844ac38ede561a55fc52b2c2912fe05984be957b01d476e4abb80ea3b1255cc0751ca92ade00c82c7000647f202bc54300ad2ace10791ee955f08c48094aa78a563d3254ec03b28a52a661049280952b180488f4a9184e25b82546c49f21812a1e9248e029503107c29983fe94fb0a1c1a48a5094f308d4538d6b31ff929a611a87f98ff240fa532c35513c5287e00c823323f227b44f9857d0ad615e42b987f309ae287a530c62f1f69297608287ec82cf08cc0b28167137247e44e24975846647e455c8167061225d2529c2471ec52926362950885ef202440381e705ee1cea522d0c3147f45b41684a3d9486064c4c84a198a82000c1b882330ede430c418882903ce286444f48018c861dac8cf8801072528e64c8852314d928b65368927088e296a0e9c6e90ec6505c0e99312944f28b42918a26945b267428a899e944f14745634a258dca1b9c3749636944720a48b5883106e203d410b88df140f))) (q (ReplayFast.packedGroup 6 0x1dac00183350aee03d4321867511961ec40908031118645ac42e924f0a464f6ca4c8541055a0d6429a8631284a543c93d84bb0b990cd619a86150c16000c2919513018603d48db80710c8653042e082190ed64c6c98c82332caa497a19ac6150006190c07a876b0c621b64943800301ea190c10c86d910120b448cf860d0c2218543b5854104661704359885f0f66048408f807104de014c19a828311f51ace00180f50c861b6440482d1233e183430886150ed615041b8822924c2543c1c780ab00b61acc13783352692544c3d485150e16227c3c686bb0d721732359c0031012467c93080ab071e03d432182d10b46170430686110ed615041b88229236e147c28a870b07d6517c3c688a1109e1acc45643359046000c1b88229006209bc8d394470dd21e7445080a706691b6630686150432225c3d8885d27ee048408f803124c2028c8844631932a296c1ac89e68687184430a8643043203d43b5854106e220c441488970f6245ac2a98121023e467c168870b006209bc05085a30686227a2d3c00301a6190c0c280f50ed615041b897332d4e50844b590c3148a1854308870b106220a4417889f0f6245ac45485a7110a467c129803104de02841a1c6d90f3d061600180d30c8624ec07a8631030a29b456e96a72842182c30a80c32caa27ca0c2c631030a034c0018add133e0d641a1924313e518c60c2863106ba267a318c93b01a6061400180f50c8608d4536899f2d4e50841b2860b01863ed44f945f380060d641a19251123106160c2893a8a8f064c00180fd0a8e08cc4628927070620c4414947122d650940af82d10d620be4181891e830b0614069820b0c6217cc06592408be717cc4f9463181a606142f986310416000c07a86f9023e1ea48b5919f06ae278c1438a428df3032c4f94631800603d43b6921d13e517ce1a98a6d01a6178e00180f50c865a9c2f99420830b0d1c4f980d3030a0bdc00180f5019650841a5833f14fd0bde0d98003004a08d400b8947069e0d140778919124e009c96a418591c2034c17b834703090bde383832d0006034c32180f5244e0d1c3c8851d11c206cc33189e7067e28444f1896d11fd06163af8003126e2464373851d0c2a467447940d392f2061406982f70bc60d1c52845e38a6a178c1a983471485178e8a685230a2e14842f18a59149e292c3b9863115b5178e470834f15a514d64c78ea311c20d044d58991144e453217bc2f701a606144bc85e30f5614d44c8898f229a2384513834b135514d610c80030a6a1e44065931d0f5e2254417931b218629fc52186f92c6d14d628b8535229a278a3d5c00301ea27cc528899f14da032c470820b243a4c74563875b0ec61eac0ca8add0f921be40e0862f0a221c9a2f1c2f701a6061400185e313e629444cf80cb11c20d14105931d158e2b743d58195144e20863e497188bc700940c2801701de0bdc06982350432178c4c3898f11c20d144ce89ab004e4f6a2f1c2190006178c3c880cb263a1ebc44a931b10420d5c52c482191c20d14569479193be23844f745e38a6a0cfc4ef45358432000c06588e526390bde0698185122224ec49188e1126e145c19f914d124d034e0c2800306e2034c29a8911125624ec107819305ee151c07e89272186453441885110a46145c290885d03ce251c49b892f26664bac25e86f707ba4a84499453581a60d4c29a80d3055a06144bc8791104218cc2f1482184522644482931f14fd1e461b080d28bc7000c3b7897325b914d6069853506c22b7229ac0d3151606144cf835314da064c001864d0a8e27ec2f187631052288ca1242f786f63972069c025030a005c07780030a6a0bdc0cc80d313e6267c2d2c28710424b92069c0030452034c143898711fa4c7a069c00322c24cc406988088a6b06140018911125624ec48c820f03260a1cad7933107ba2024401889710ba51c440e92eb26121ca437286f10aa624dc2888521097a141c497846312650bde0c2800305ee2a2c4f9899f050e082c065933125da4c7217bc00301ea00940c2801701de0bdc29a899514b6279c3b7921c8a6b000c29a898713c61dbc861914d25ba287c41888290a2e031c4ed87b110ba45ac93d88848a6b000c14397472662032c8b58b7513210bde0018357033226ac9408a008333000c11a8995096e279a0c2c3550309034e001864d0dd21d8410c854101ea0dc444b87b110ba53b49a491b926664bac018805501a60bdc25d88a31016066217bd13f07761694a2740d3871e028c00182291096211c3d3800f10a2034c0cb945f10424c220c2c97900060614495893b124e151c326876f2186453441888290a22217499992eb07ba06f44a3851f0a2a24bc49b81a511c214244918463134a50920dec00306a20d9429a892312324f1c49b418580060bdc3c8818515ba2a2c1a8836514a227cc14395af26620f744018535103a4b045634185800608d43b792dd0186061454b836514c2279a0c2c0030ede4b7486188310f622214018882922d621748a6864d26664bac9989247014606142778199a4f606f20c2c055071e01c4861883310521dbc10c8541000603d41b88229114612ec89f884b108e003c428945f03321e3c50c8a2302be0614aa2895a8f23000c52d8a7f06a20d9452189e3050e56bc99883dd100614d440e92c114cd0bde17b85e30f22) (q (ReplayFast.packedGroup 6 0x34e28e91ce800306640698001030a2a3c2238ad483330664001818501ea009400b81a306960d841b180ef037a265452d8a4713ce082c0c980cb276e182c4ee8a8b269a14841d38a82837b0614000844713e6294451681850002111c10b8003037a0a1c3949331100620749848193133d068e0cc81850002068c1a4835f05f2000c0c2833514b6291c4f389ad1052206c9608a89151614cc000800313ce0a1c11a854f20850326001828701ea26b4414916b059e191c325863d10360ccc41588a70ffa1ba43b18217045209a42f2867f0c164edc15c87130192164c9949478866b00040c28447145a27cc52882170ec606f20d1c1850002068c4ca8447133d068e0c2800103460be654b844715b9068e0c280010332068c22382f9066a23841a38345106227ec000819914590d1610587cd068a278c53380cb0a3a49921a2ca1101962f045634335a5960d9a0d1c18505f24b2c0d142f9830a0be41a38335132a291c54b8a5b135a064c41887cd0c6659547838a8a866b06140008447133e0614000844715ba061410582f9068e0cd40008447000627ec418882922d629444e581932e2a51c44ba8e3c866b28b400042f9830a0004012801701de068c22389f30346111c1b388e1133e00942bc83ff000603d403a801f046615cc11a820b01963e647d18f971f52108c7d383c723f2380c12382f3137a275422b89c683470d9c47089e7132a2a5c52d87d5151106660c28025002e0d541a9833f01de06641a9802506aa005c077833f030a00040018235088e27cc52884b7133d06660cc8a46830b000c4958185128e068c1bd82f91222397419f89190b4a248a17cc3550347034c49f82f913420be44938185128e24ac069893f0346086c49d41a39232249c3b181bd124623840d189370e7a1d2419a851512750cd64938763070620ac45393830d3d0be64938185128e24ac0018911118a0be448c836711c227ec49b88290a3a2f044c9930e85f3061449583471222251c4938763000619342a38922830b034c49f80250af21dcc0c2892f0c5e14dc1d3841515b60ffa0c2c357000224ac49d80d3127e18bc51682f9030a248a17cc21b0ede18bc0de891906ca2444290819312e634ca0dec003050e4eec1c14185804a08d400b8351069e261448c40d392ce0006001837101a6190c0c285410ed60cd40de80f5043206dc00096a72842430c5228831105220bc3d8916b115222148cf82530062014c2f882b30b06168c137861f116a22f445b90f70fd21e5c3d2878328c64e9c04194470b96064c198879a836f086407a876b0a82190c42f8859265e202c3d988c3233e0b44090811f284e19dc02980310be2160c137861f116a22f487b87e90f2e1e94a3193a70106511c0c98ee28003034c19a81bd068a061410c80030ed6150432192612a1e06dc2948001249e13bc27883e88003000c29a83df07c20e3c07a8229000246548db95132a0e224401880550b06168443f861f224e22d437580a708b213d2000c0030a6a145c277851309e20d7410c800301ea0ecc3b585410006190c1b88233000219dc87e88cb11861ac425d947122d6057c17c82d0800317042c185a107d6440c45a88bd116e1e043d28783288e172c00084d7077514d61f0821901ea1dac321919f2e8e20248b588970f62230c9338121284e19dc0188583295d14a627583dd030a06f410c80d30ed61504001857d005208d499c85530a2213bc28984f109da0d7406183e9056a182c1598ff1252e11f21f4c3b30006190c1b88233293219d499d88cb0d6212eca38815f05f30be418184cd14650d7610c800301ea1dac2a0864306e24d244f887d10f52170425e916b113e0fac16882f90b9906de0de80d3066a0d1493081850432000c07a876b0c8606dc40488cb233e0b44a1386770b4617042c1835d28be0fa4429884f26720ac444687830aa6212429484dd0b950d7600180f50c862024168950f00b6467c93080ab0ed6232ca1386770b060e3c1ae83e99e164394a2f435d8366000c321876b119619dc2c185c10be22024168854106e200941148017055a0acc15880ef0f1a3e3c4248695224a22821a2c003152e296c1ad835d068a279c4ca8e6b148d06de10c800301ea1ec408f81b7152e296c1ad835d13ce032c4ca41b7843203d43d8811f02421dac44b85530a820dc4930950f014614d425e84d103ce06dc294888910860fa4a2f88008a6b03d43218535118645ac8cf82d128be43d489f45358c86509c33b83e921ea50e20dec335128e06f41ab892685ef118c26441bd866a251c49581850006034c321896b2186086cb6a8831105220bc42e916b11524ccc998825307ba160c0de891105ee145c491945f050e210c875433581a606143b585410006190c1b88335125614d44b590c304365b5428f85150e1620c4414892f126e227c42e86b125d60ecc25d93d7126514d600189270be6244498d8895115223cc72e8918866b034c0c2876b0006190c33180f50432169c19a8675249e15dc9ed88cb1186147c3d8885d22d6048401886310a6a09a44c483eb22a23904187832712b518c60018a5b12ca49ec5154535830a0864069876b0006169c19a857701ea190c33a88cb0f62048401888c322d62174061924f0a464f6c38386630ad615e411a85350c763ed40018631143e49ec4ed45358432) (ReplayFast.packedGroup 6 0x5948b581e70e720b3a0aec15d00ee000c07a80730002009400b819706ae0d2c1b180ef06a20eec4c3898f050e0ff4b50882922d6206c16792c10e622674984819125290ff61b18769063e269a1efc28701ea202441883de877701cc03b815d032e0d5c1a58363004a005c077835103360eec1fe883106f90ff61ab8363033600043d883fd13ee1db493c882f1152262c001864301ea08cc33b95d102410ff63298680877701cc03b815d032e0d5c1a58363004a005c0778351033600041dd845910620ff40c88195252a293a22cd0c314a10ff6065800301ea0dc43e687b1037623b4aa1807503ce060418e895e8777032c0ae819706c6009400b80ef000608d425543518336000c07a8371046608d41998a3d1322290c065828706ba39147cd8f9503ce0bcc1838a2a8337085c1058990832f01dc0cb8217041629fc1aa89aa832f057403b819714b223841a4833f15a626ac50080cb14fe0df441887cd2a062b720cbc15d00ee280400180f500e6000414383510322064c0cd819d032e26ac569835514fe0eec3d487af22d620bc1efc2cf0e565a821ddc35514fe000c143890b01ea08a456e90c3105220ac8b587fd05960eec9db811d056e00d402984ba877715f401480c307da4c0c2998509082e0e9c8d0847a86a3000c14380f5046a0d7455d800306e2079c1a8830714810d7600182871012208c198c2cf0e624c220aec077000603d4039800106e20d7c1a38361068629644d582170326057c5718653157a057457387692d4220c40f3833106a3059418e898086630d1c1568a131cb1057e0c98217000603d41b882330c861db493c8831105245ac40d88df233e0d44569854322921bc40f38331113e057c4eb8a4086a31db4001864307da2b7422592df25ba5a9c2888f2086870d4c1b08a7e86672b144f140c986be299203bc07300ee0322189c52312750be637487cf1275032649d831f12860c74271890c80ef01cc06492cb06260324156800108420d7c1a3807714ea268c52a82170ec60e0c0c986e9106220ac3e688a705f22b2c1f68ad50a465374a8087cf0e2a030c24f860b155614ac20d42f98ec60e0c41588a71062209c374851d17824a6c98991552242439417c407781920c4c1a3835f00ee263c521973314a101de0648073062601da17cd481291658ca03bc75f0006190c1af82f9066620244118831233e237c93b807714d90cce1af82f90006190c07a8897068649dc1998a3e868729b451c919486670d7c17c86e90ebe000c32180f506e249dc4198335133e064c199807503ce0d744ba8a36866b20bc454875f0c86112cb999427068619da189c353019301cc18b80c88593190c30a81e2819301cc383800106260b24064836711c2289a064c3490a22000c19a890913e629b452880c9042e1d8c1c1938110525a5456343358e0e145419a8a6713de285c48380c9063a1ddc4b884e3159d0cd6288938125890b26039831300020cd416488e10a660fb49c081a52606142437283bb06a2278a1ddc001042e4c4c305910686a3000c2be8029046a290c14391a11fe611ec72783a720990b26329800301ea0dc416489e306a228945368a6706921504521819d2612208c41381e7277248ec1ee84b908760ef453142c9859227bc4838349149e03240a28777063a10ca164c2170ec60e0c414881b0ca6000c2a186e7261e182c1a485e52e2e0eec960819d05920cda1ddca5114ae135c3888a4c866b00043298707004a005c077836705f2238419a8991133e2674987860b0bca5c5c38889a709ae266a19ac70706ce238411a83350e521b9451286e7067a27bc0c88736866b1c1c1b388e105f2000c1b8833501962ae41dd8a6d14ce1d840ca923113fe0ff43058a2b0bca05ac3888a6287770be411a876326261cdc3058191067a1cf497f43358e0e0d9c47082f9000603d44f189ef2626182c4df833513d90c4e383856b0af208d431d83131f6a27ac53c80c3039e06cc00180f5046a0eec53a8ad50692085c52a8287276e3f1c7f590372086185c09d851f221d0eee0018615089629f44a24313800615f42b585790ae627dc4f186430ebe085c93b8831105e225c454898b13ea509c33b931b0685059e06593ae80ef150400180f506e20d7c1a983471322290c51e831327f20cc4515407382ce01dc03989d482cf0eec4d88003046a05fc0b38983069226ec1438fc71fd640dc09d969f0b2641220b3c07713aa0eec4d8891501960c641ef4077877626c448a8003004a08d400b834b06c626ec07784b7130501ce48a894f0422059c00f8017013a0eec4d8800301ea23ec1b88229046a11644c18355069226f44dd8abd135a0a1c418882b1ece40fc7f581e70ffa046c03980770336065c15d84bb8f161f94b544459922a08440b383bb1362000c07a8371004a005c0d980cb01de2ae41ef833f2bba26ea1efc1b30e0e26f41b38bc111c2271a1ddc003122a03d4000837106be0d841a98347130627544de89bb118a55040c988311052209c1dd83df129e059c1f4cabd0f1d0f7e001837106120f8c4dc89c50a8a14ea1ddc3dd07da4a6c4e3436580062454123891e86bb281c4514351843229b21a7c6f72b490d164a9807b13610cd62f2871086672b5449d85e314d90be610c820b133d06f61f6841a8347086408f41998ed619da0c2c0f5236d)))) (q (q (ReplayFast.packedGroup 6 0x4fe9829236823b138426f8dd4819303242f0811d17b2135c5e9411d89b2535a064cdcd17aa178479b4079874e37ca03bc13d0922117a039c59109421c3ca6983a4804f1b6c1ce8017907a20e4452878321e100060398003052201dc119802700020d4c1a3835f14b22404521898f2a8220a48b580171452091c80f8fe711be40bc7e085930c96191c7044017846647e4184830b149a257c26d8a568003009c03c8001002e0cfc18c895e800301e40008073046608d480e8feb206e09ac78082391ece0f3c81c9049292a3f1a00bc00100e6000c1488269003e08cc00b80c901860abc7f382471c0629a4184811b05950326000815f00060a2403c802700ee032409f811d02b9057e039800304d2007c1198017203e3fd4123891b032e380a0aec0790002009c0398003004a08cc00b8f8301de0d247e0895f048e0c24701413f80f2009c0398025002e04fc1a480ef1f6504fe001823312be0c245148247205d047609d8073000600941148233002e1a441778811102646a408e80ef039e06cc0a98005046e1294800411d9f1a3e5c11c82490fad0326480890b11c20d2447c40798002009c0398003052209a400f8233046a005c0bf807b013a3d9c7b58f5b1ec60a2411c82b1055e09247bc8f4f1ef63d5c2058e09071e3dc2000c02700060a4407a80770002108411a88fd1402277c3c88349067e150c4c3819b13c62f0428e81950ec627ec22b80c5018e2794418882b104e229c94d923b12ee238c249868f206e2abc8c6402780e6000c148807704d2009411a8017065a01e401381b306ce03bc25b80c906320d12064c00300e6009c03c8017036601dc196836704d2007c11980c9048e3d8c18c809c819308d40018291004e009403c8017036603bc25b8077065a0d9c18289da804f01e40398003052209a400f8233046a005c09f802701920a1c80e8f67048e02741848319145503260648986804f01cc1488079027e000c07a8217004e030c08e87af0f6220bc1ef89ad02b904fe001823500f604fc123826b2432395209fc003046608d480e901f1fce0a1c09f402780f201cc0018269003e08cc11a8017004e407480f8fe71ec60a1c04e817f027f04fc72a402780f201cc0018269003e08d400b8247004e3fac7ad8287013a05fc72a402780e6000c1238291042e01e403b8269003e08d400b837d106220a440d8027013a3d9c7b58287065e0d42013c32d06f60d9c001823502fe0c2472a8a41050e009c96081d3146a1444ac2407980e6000c14880f500ee0ab41a9835f033601e44d5899113f620b441888290fe21ec48b5815f023a030cb2a860b0c66268c32193e105a21704136884882bf000c119923300f617044a58309131a091c13a901f027f40bc7e082e5125901e6148835306be066c039800301ea00042108371045208cc0c9815f0686241417c80c31472497495e87c70f961f2403a881b10fe1ebc3e9931727f2047409f828f00a201ec03c878512c22144184948114564a6c1238a6707da409217cc15f2caa182c1a98343144a0a443198a75247229b20afc29106a60d7c0cd807300060be4b2a860b02be1ba498985230a4a0fac2e0863315aa190c9f0415f85f2595414880770002057c3198ae285f3064c148835306be066c00180770002030c16182f902be2b8c883875b15ba34cc2a792dc85f3030c0c9807300060a4407a837104521d8c4fd8ec31a6620c441480750a4614943e687b110361e3c0dd811d262e4fe409f803300a201ec14781590f6e24243bf429180ee251c1488e5d068e0d7c3b189fb12462444418882b041a1f3445382f90c165954061831324b90a461488077128e000c0128235002e2464143892311c20d2419f8937122203bc49386e70a3a009c507429180e609a400f8233046a005c199407786c201dc03982690006007c1198235002e0d2c1b18987131e0a1c80e8feb048e09ac148898c832f0c2404e407783660d841ab834b118a01dc0c98a3d1246065c3d7856880ef01cc1348003003e08cc11a801706c20d2c03b891912460a1c199d01d1fd60d941358291861202747b340778e0e0d841ab834b00ee1ec401281b3002e03bc03982690006007c119823501ea065c25b833305223f9c1238e5502fe01ec165c09d1eb50a461b0870702ba20a48b5800301ea08cc1a882cb11be0a44321929313ee18bc8164351800603d43d883710466091c1358e5513b604848fc8075273627b2199cf8d257e3e5a0cbc00301ea00940d9801701de01cc11989df14164ecc476826b1f2d01de001883100ee03d40ae835d06fa290a0aec37d066501de4188823000624644938197124501ce001807702ba251c1ab834b06c60d84493892312222464106819300e6208c4188197a4ae4c22039c7cd0006065c07c80fb03be057403b894706ae0d8448c836312220d2c4918193050e249c1068025002e03bc47b8073045208d4183837d123e20ac4b487fd05ca0b9c1a88f8b038206ec7d082bb007e48f4478435182ba01dc4a3834b12460d8448c83631222064c0018357124e08341be882910364c2437792c1126e01cc183891f032e077c4b482e501f203ec14388f7000210841148235019a0e241f6903c832f057403b894706ae0d8448c836312220d2c491819300060a1c493820d00e60dc41ae831d060e0df4486891f1052) (q (ReplayFast.packedGroup 6 0x127c5f9457388b23b440fc8ee50802103c79e8f291cb6219c74e44599da207e477284011e723cd4793858b0bde15cc22c8f308ae73b4479c81f107963c6425a84851b023b4479c87430a961d442e086db0dc63c2222cc1f107963c641c681f91dca12a473d84591df60f3c1188eed17024744a2c4549a8a25382277c44b195912ee88c803b28a1120e0f8854b0a9a37046e284d909ae2f441908bf288ff43e4a774203a9de108c412884683e307c471241ff8d2e0bba0f8c20303e2120423f41f183fe152c0f8818f12f911fe23f84ef040612ec2a584830b9a2fb2241c5491d4e1734241454983f23b942548f3f1d4e3a1c09e84b5006a061c2b944ef88fe07e4772854909b613bc2548f3f1d4e3a1c09e84b5006a15ce0ac8ebb0f721e542b944ef88fe152426d84ee8a9312ec2a5854917d217360c38e868a93138c1d384ef9d4e120e78a8e870b2a120c8ee44bb83fe07c40c7447f88fe080c0ff854b03e2063c2e64487830e512223fc2031d9207e4772854b03fe07c40c7897d095211fc0c38e6888ff39a4a248ed0876f159c2f442038e861d44185831f04060edc37185590d1612ec348868f0baa39b40c386171dfa152c2a4847f2da23aba101ce6904060c8436a8187090e178475385e30c8e3ce2243c7430ea21b8a101c481064207e47728e69030e121c75a840f2a0a07e4772840f0802080c0f8854d09de3cbc79c812b24e90ede36a81f91dca1d0c3a886e30ae218c41db849f0802103c7318e3f1cf639dc4338e84876f0f242ea8321076e3a6c73181870c8f0e9c5fa43b7863e0c2c36a81f91dca1d54101854b0a9200d42c986ab119e23543c087e7048209ac76a8edf1d5a0154a8b826521fe0074a668ed908460edc25a8ee1095211e2318c6312d8e3a542f1c0350bc518c675a8e871d6a126c73845e39dee178c3488ec88c3f046c5484617806a394a2f9c6250d09178e76891d51ded17365c2897c8b4f0e9c4be4577856a52722b9c03500a609ac041456995f62bdc26b8afe8a8f52cc669454585623c2a2a1c04128b914fe2d883c68a7709c4a2145358a2a303a294c04124211426020947e8a0312d489f44f9807650ca278c11b10e913062c994d489771a4474941f992f607e2241c13b1e050ff604d897c8727175c2bf434584523712197cc5518a2135c62c41f9868a14443a587430a9615242a68727065e5bb4201802308f207e41c98f3f09123c521c9c48b07f907e63a1874b0a220d14393832f0a9a102c1ee860b0c5e080c0f8854903f2379c6e18de9072604bc5af41f983f21d0c3a58511068a1c9c3178639065e0f742a6840b0906080c0f885171b8a344c26082290975130610181f11cae032c25dc12f16c1120e305820303e2153462a8c4918ae0e4c0978b0c868b07e41a284f1299d0d162a48913068a144c28c8c68868b15244898c630a3e3182197c1f9065e12ec1a284830982146c27c4345868a3cba27cc5490a9a312c2908dd28907108c241849709df3cfc7448f22898315242a68c4d0a26312a25dcf39068b1294734432f8c1607e42a4854d09e2533c31784bb065e31546248c57088a1904189835720690cbe0fc84f1299e18bc30585490a9a0cbc28b820f1b860d146f486412daa40d42a4854b1bba136426b8bdf064e37aa197c1f909e2533c31786390c1615246f38def1a2613bc2a68dc50c821d541018357069636a46c881d525a623ac6ac8423050a0cba25dc1f909e2533c31786390eaa080c2a5853f0a92153470884bb1a260d5c1a58c551b8a379c6ef8def1b5236440ca864124f21db437888eb106220a40ea8285104e227c6ac84f909820cba278c1f90a9213c46298c5489e31524291851d1bcd12ee31784bb0a2e0d1479344bb8c5e07e42a68c571892111479343938c8211143b5926122be0e4a25cc4471b3912de3878df28923014485b445f9bba13645ef44579be645c46f243bb807e5b221a1c54b0a9204d409e84791e7d07e61a18457063a0c247348ef708be14440fc81f103a2039400080e901b647f41a483bb03fe1164248814b0957023401643439cd21d0c3a886e30daa06cc24c845f09563a9c01f815b0f7620f41a193eb1e290d0e28881f903e20744072875508223ce4b8b854f068512ae22f84990a2207e40f881d103661164255815b11ea010401f8e1b079e3a52255c7bb235220f446991150d561a942c994fd1d491246156854b0a9211dc23c8e890ade15d400e826529f2543476a8ed91d7e3a44756838d0bea02ac2c9803f1241117e2a58549026a11e4a3b44598d161a3c34891c71df9115e2a5897c87fb128478843bb87760ff422b851906be0d8c695445787fa15241af8d2087fb0eec2a4835f06c60d921ddc54907760d7c68843bb87760d8c1af8d1887bf135c6fc43bb8a2a0d7c68943899a32145468843658a3e144c692435d9b96111c5b3435196be147c5b743458a921534a688dc286871534741433388923712197c2e3048a3872189c21b2da90be6280972e85cb171446642cb8ebe18543e742918c4a18b42bf428f8a9201343b886f70e4e1d64144c6270c6a438a11cc4d9088a536a11bc013003602ec04e818d2d5508a622384491bdd074e02293628337066c5d984e31ab9066e26e84df1775057e0af9651197a065e26f8b9882bf2e5466984e1197105761b9877b2e4d) (ReplayFast.packedGroup 6 0x13224fac4e313a527c6a99847324b527be5c684d919391bf638086fd24691bd61b980b32c221bd24f6c08b25b127ae5db966d1add278e2bf90a902ba052a4b8cc950dd233524a5c0e50c5e0d9c2cb85d30af2252c045897093bf16442ca94e5203524de19e86fd126d27769f489131bcd276e35584ac93af0f3c20c419f81fe067a4e7c29f0cc1271e145864a928f16c4b94454b86ea151c2a5894693831d4c0fe84cc937318240ee457981c6252c2bc48f1a20223c24d0c747134126ae88093f0920b241436c49a7a77a241c98a80ff0409269687186e293471c2c31d49a18c121b2a4cfc7032b45267620c841f07e614f24cdd3bd0bfa577c11b4995aafe1c424c9c0452afe074a4c8c5bf0afd263e1d38342931b18d431386ca8af30364072802d25ae0d9a2b5c5790ad618ea4c5c37703e607ecb0086ef2782260a4c2c62101660d241514983867a0d9a4c0c3f10fd925ee39e8ae892f34294382493da3fe0f6225ac93d096925d6034825e8e570dcc1c38547067e1caa4b9c747060525c60f4833c8e471c7c3914267a8ce07b4aef856d04cd25b6365854692d701341b348ed803623b2479c09d008e0f4206fc0df11e5042e030810a92d30c2c3be45bb858e000c1bc854705c21b2c2dd826492cf1954163800306f21ddc871854692cb0c042a34961844e0cac17f82048947128c244495b829600b24a5c5f9128f1bf42bf48ed802223b2366cf1d0d9a15fa22cc459178a369426c8da888b3116426f84d51b612516a30924c86a30d44289851516cd250e10a8af0927f0a7c016493ba5b60cf449bc7010afd24ce96d833d0e0611da1f2c4e507ca1552497cb55088a2d82496c2eb2c4913ee27d94ca8e471c8c2a3492b8a6e1072493c1cf0c41248eb4e8418923f073ca974919a37a106a367cdf11bf2148c62c46cb8d9e1b2c2bf4917858e000c1bc829f067205bc1024569a8ea15a248ac2eb122306b4286490d8da6151a485d36d05b9242619d8546920f0ce405d8e96920b0ce410249018e3a1c842a346598cb20d24154420183de080409848fd816e044247dd201083123e65e7815a816302c407748f78b76245a479c26522163cac10248ed803a445a472cca509ae3272471c46708e214f2470c27d23c520d60c3883522ee0212465c0b30c0e46f48bc83fe918b0cb474b47db8fb611420bec17d04091e569ad86db0f2a20e245ed0e30a99005e36d849b002e4d6a45acba3065522b62c39552914306340c586b0911f06340c58204911b0894097488b860e51aa444c0530b4638b243ad621219d21b6885820490bf1bcc393485785d61f42429d6a5211921460d6850a909f01342a6482583de0804097429d853a1822283c2eb0a0d207639f874f0d091e8e844907b0f463eaa3a6c74d0a19204eb4b90769023400482182b12135200e2c99546900322e42ab47e99e2613223ebc03b29191f5606c802c87ef0fdc01644bb856a12ea1c8c38d072241c22f9c64f0be51f4e16291d308351f4630183fe8f1b091c3c647a3814606e401c87a28f9f0bac28644bb814612ea3e5c0391c2e52323dbc1ad07ea03023d9cff31f260acc80a47ab825e54ec0a590a88f3f192c016479b8356069c01647958f0615523c8c17302951e3e110810304091e3613b96ff21851ab60ee95f885df118c6fd406980d2019410241b5888a2bea02cc591007a1a441c6813b094e4454a248759106e20f410491d5036a04cc452955105de1ab40b286e90eba1c5cb1988a71c3201643e944f1806e13c23c2c59524091d66253888f234a54da244c75909123f8c2508fda891312242458fde8eb33f747f247558ca61fb421f95de8ea316cc4a6867d208e15fc36585468e97043c8f647438176081239cd007214209c47bd43d785aa596211ec58f0479066622380f704321ebc45483d703311cae8d195f4801f003c8ed415d801e0572033c00f00cd1ca6007936283a7003c0e945b5801e16d211bc00f046d1c4e0078f048e23003caf4470b801e5c82282c00f0a091be6007973c8deb003cb1a46ef801e45ba36cc00f1cf91aee00796928d73003cb9246b3801e563a358c00f2c891aae007972684cf003c13346a5801e568234fc00f2e591a0600795188cef003ca95464b801e4f62323c00f245d0b6600782d88c63003c37a45e3801e47122e6c00f222515ce00791868a9b003c799454b801e451a2a3c00f0eb108160078204896b151c65e4485843e587a241c75d2bd511665e484d1178d0d0e1a184591972136465a445989be55821a1cb91172613445ca42ed887e49ba13fc54f11160e7203bd2012509015e2ad83e6801f39a477b80771d92003c2c88041094e0e8c41e88a5106e04cc4208691289204ec17696b106de015ca3d4077801e164402084a7074620dc436868f2dae01dc26d96b084634dac88a41f9807a47520f8c06104fe4a9a007c1f91dca3b4420681f11da20f3c0078231090a116476881f10e861d4477686e30db60e9c5f94231801e116476881f91dca10040f883cb0eaa1d0c2a5854d1e463d1c79784b508460f3c776867f0cd2373a007c4591da207e47728401081e07c41e585731e463d1c7308f2f1e7e0e3421180a30952522c2418e871e060f3c1a18857007208c4776800f00b63ac22b9c4591da207c40fc8ee50e861d442b984a9079e3bb473486e30db6))) (q (ReplayFast.packedGroup 6 0xd9c2bf829f0d3a0f4488b847308da25f23c7c201145e17e698283d08aa33ecc80382af2091078e048820126e20324312862f2bae182c51782ad0cc617e431e86510caa194c195888d067e577c52787f9232e044c1e894451fde0e7441c886308a6153c2a8878f000628141f581e313751e3e23990a88ea32124b7782af1e0117e651782010b774c441954579a1b20f42219cf2b2a5a262a12dd6ef1f1908062f0825b0632080212dc43301ca03241008225086628fc12d8131020228bc8ae92a72c3a07a433d85970226104407184130c4a16ecb3585d313c6585c4cb8aa30a462ad212dc0c9079a0f3c022859701b2104c312966b096210d44be86ad1546138c55842018866039406482ad145e10cc51f825b012e07a4100961d0f1e482c08092a727820884961840b01e2165c0898367065a104420992850ba615e400183090b76289c54b89d51c5e29fc56e864d1af516ee8338f752002255c814425b8866039412d4485a2f63db212dca3f0866032415683670bf207a4b0e825b090a252c19e823312e5096e06484330cfa189433d8597145e4f0425f810323ee16ec12d832a8bf30ab41b380c90b2e18942fc85d3011612144ff85788bf30dd433d8597046a4f043a891f6890b28bc1954433abc2257c24285d3019217e43a3888d0cf604b41e696012a76165c04884cd0866278a4afc0c9055a5804242919b044a269c096867d104a19dc04880970cf60f3c52787f9111a28fca9d85970c16198c089833f1fde465c312839d13c620e4001886308a2114c326854f0aa228140f18a5709c6257a242ca3f2c0204b45178a4124c607c45258a5509092966181832a890b0324517867d0cf604b44128547012e0cac368848512f9292e517812d147e290493181f12c0254ec5258a5592e657841954a4f9f4a3fdc157903894970ab44c14a41ac02290406482ad043e3c3c4d34a418192165c2fe8235145e04b4412867b0cfa0ab41b3833b0a8e1b2c04b832a947f18bc064c0c90d05144e2898c6280d701ac0b883c691c71624add48d18c9612b2465d2ab1fcd22b602185a304da22b2382c589006a1c12444cf2b02de0caa137c26f111121ae91b85a68f371e6c1b3470584e2470a281c3ff0a06107a2cac0bd035a0ffa064c5e10e0a401406483cd07921c147bc906b0b2a044c78688410f7e3f5c24e81870fb74614869472d88461144396948081931c1483b8a3f200a2074846953f0cc6044c3ed83cf1ef2587401a8055099a1014841842308a20324435817f2d891f6e38282ad147e401484685db0ba6198c089906b1e1a20e443184510846420c3ed88d11196498a234c46908de25f2468c2ad145e28fc2ec85d303e2292c90088d08fb71c1484681130cc60ab48028f0d1072218c2288423210616548fb920114811c163828a2f0fb64c1408192b3103a28fc32a952d24c60f2411985db0ba6238c30391d3081212c407189f112f9238e3828a2f0fb64c1489a8773079a557c51f86552a5a01b41e482330ba64bf41e38e3701c61054471802c9197232ca6591bd23a6040c8a7846f256625f23edc7db0e0a28bc93185d3149607c41568a3f0bb223460f480e50732260a3edc70511a228fc05983cf147e0124119881d2c3a57e43ed48d18e0a0f4c1568a3f0166567c46882451c2608cc2e98a2f024e04940f888ed14aa207406f950d0c620d9a382c705079e0f24b0e881d099a1f6e1d3925512f91c163ed870514b2044c7f38a3900a659342c68a5a8fb7296451c8a59149e16343ed8a41947e198c0898409102212542a793728fb71c1452c8a4f1fda3facb5a83cd14811c1652c8a3914b2044c38282b114b21f6c1e68f668fb728fc52c82b1203a293c3318f0d022620e4431845310261f6c2a7903d08122042530c3c50059296e8b390d28fb753bc21187da94b328fc15691f72c22234411a944d016650f452a8a2f103a58741819255065529564688a3f145e01140938125012e022c01681a7040a3cac1954a4f94e23ff451f82ad23ee53ec2f58a4f02263dcc813826b00a659348324a4f816608d40618045024e04941e6808b1ffa4194813906f005a08ac786858f071616a44e388370fb2415c34b908694833f9c4098a411ff5293606c816f21be0caa525c225243d291e2fa8a409487267c1b344a18b1a12843878a9a948302ac21194ab29dd1c16158901d1472014c135964c8c07180c38248db91b60162490c38d124128fe2f082ad025a3ed411a88252c02176451f83cd012e022c04895d90ba648dc4be8a410e7e1dec3b9830303e2040c377836705420a7cb24857e948344d434281f12dc928fe156812d1f6a25348fb89d7a402275a51ece471dde0ad47464a39ad3241aa51bcebd1dde0ac4746469b8d3612b205dc0bb05520a9c0d38655222d28d6a94809914590eee2d183ba92db0ab498a8a328c47188c31586f312d90e663b9839894673af49e68e46945f4b1c9648099082228b62f283da945701047dc4a299f460ad482e4a258b1e5b4a511d6b91ee920367fe908d1fa2423c82b90890b261c3c4064a199ffa4bcc8324a17867e3a5a509c3790126063455b86b2932701148eb8992942307ec30e82e0941f18740c74a0b817655d2503d3a322091beea9680e9082a44c430383ff0df6474a4c9c899132528061a4935293f718242bf44c988ce) (q (ReplayFast.packedGroup 6 0x176415e8a83081214f404389fa95073fbc8cb8a8325e247747dc4a83a0ce41b48359065096f153c25b4a7f8bb212c4256840908da0af44fd4a7dac8e1ac43a2868493f7006400089fa94f30b143418a79079e28ba11bc0b7046d29e634183cd0a06023404983cf0bb6174c00c80010caa1d2c860802302da29e488f9175220a15fc0fa814b08ea0ffc53dc2bd083129e6281868314eb0c244a6450386a61a0c28185e10655140e1a986830a0607c41e7881d003229d41bb82c52ce20c0c02281f30e5129d651780452b1a0272531d37d12f928be1a38961a9121062281c683079e0f342f0881d003219544768acd0e9602740098045058a0a6c281910503f613344a9c6cd12f9140e476809d008a0b1414d837905a6004c1af850312c11e4683690531fee39fc7e545038a061062366c41907fe128e295841e8033006407384a28d8f00b48548eb88947006497186cd12a628bc3639601103a0c0c2d9953b00324abc931829914c659541e784a30f220f342ed93cf0afe11d41ff967c89475804363881d145e0c0c2d980190f1e4abc93182990122445a246c48d094642ba536c6ab0995299e36484c694c7006414d9262917f523445f9120915b4284803902f115a41b2520d6051e991b1e51786cd012e1b1a283c6ab0a0d28d678984ca93f73d344fd49e39eea40a4135900088e700a4239498b8032039cb3b469b8d3612c24a9c63300311b1e00c86c70ebb0d4c19546cdaca60062363c0190bc24b8a315c62b0ee63fa43798f1c81931b342a3401980320324363827b04fa0c4490581030eb91b1e00c80c912a616cc36349538032032404b86c70b7a254a064c019019209ec13e8a348ebb51ac4a940c98032299c3bb830b063e48fc740401993161d7418e801901921d7404b8a6318f5262e3ae85e10d06578420889e28c470ddc3b986230d091d7606480190eba0c2c183945a8ebb47dc4c585e50032032463585e10eb9262e4c58a4106160264533c0190192516a520d1f7013200640648c6b294e1d7600c80c906561d7456f8c728ebb032400c8b8918da05941b88c7f06561adc19f835706aa31bc6408c010dd21d74104819300411b1e11096cf25650066363961d24aa006250fc6552dc51b1e04b80188733438ca8441e19f7209b47e040198732006432a8a412c3a1b1c0f082692dca5b34008801b143d295e2ed857e94831b1c0f08a5702f6290252bc0190caa09a4b7b874f0606078200cc019025a038c06c86c7143e0782526d30507a5287e0648a1f1482570c91b83c526c2444200cc0190d8e078406483cd1499254ea9483d4803300644c544338142295a00cc09101161a0c00c80c92622254c9b8897b03c210cc2de80c90d8e09a452d40198192254c36381e104d2299c048808b06ee4abc08186ef0d06596c93180bb262203241b3829f005a3cac0a595d7003211b4ae1495392a60fac26f89f294cf02449b881e114aa03643404a55ac020c0a219c30308665802363c1e10d8e15c20f0c0c914ca07843bd865d06ae2b7c19f8a6714aa174c2ed8a752c3a032452095c327aa29b253ac5d30bb60f340648a412b864e2c536c5f32bfa138caff4a5594ca078452a931094cf34a46788d2b1a0e339c67b86b70eba03f412386e9289d295632886830192378cae1960509020fac14841e194ca07840648b9f1a02138c67e43998c5e0e620f0ca6714ca03241348de32b86078452a95fb020647dc86c938b1d8a176c2e980192b6220742664a6794ca299a534ccf1048e339a533c0c9175234a467893e7048a091c8fb8ce694cb1ddc2f0948694ab430c414916b14aa138c5328b9a94ab33ac67a824714a929965d089a71739298e63f822109ae503c63b49b98e8e26e252dc32b149b48dc6f14a4b9496293469484d31a35293652684d11a3d292e68b8a4b1a2526664cc861a94af00ec2a44a5599d6491c685479ba2161e6a2f1ce130bc5293626e8a4b89ae343a301d7350409141672f824285f3151c28286ab05f2180a09fc13f23f129060648de2947f14646904a278b7a47248ff8e370afe5054237853c8e9b0f0c1e2891483ef07dc3a64a05a7da302a4fac1f301823caa340cf2b060516e61e885b90dc5067e1f589c28257039410f91692ade4a740958681033d27be7e090212d6240ba100cbdf17c214545f340c981920804a5341d99bbe37cc6c88d831ab21afc0ec49e3812e0f6a4e5c9ef194105f6323817c934f091c92349978a42147c60b49799942334c64a8c110ed2595a38cc97906cd0dfe3b1837f1056229c9cf871915ca365c3508d8e81930324100898baa520f6a4afc6b92e5215fa4a5c58729be0e72264cf132bf25ca4364829084bb05d426441e3a216069c1b341ab8182442c0d583668193025c0f180d9024a049c0228201145e09741198061285600b432580c926221e3e32a96f68193036401680c901ca18bc51782ad06ce069c526814a84bb03240f1841301b210440928127008a0804aeb825d2622022c1b98a2f2cd61e3c1f5894f13ea272a3c7c02d0c96434212ec0c903c647dc9e080e504024dc44bd862f145e0ab41b3833d03e629620f1d5e12c0208049b881e307960e9c266897c83c758041009371145e078c12e86552dee0c0a12ec1e301225804100937112f60324312862f2bae0ab4988830304661e3c9318f0f04ba) (ReplayFast.packedGroup 6 0x56e0ad832b13fe0ddc0b9898d0e33013448041738656021cb3081730e9e1b442d3897d1bfe585a0b9c0872cc21df419583770e1618ec2b3859b0e3225f49be961702e653dc203830315c210fcb7b47198ace0cacac683771ed204fc39495890a8e0cec38c472982060ddc9398749012254ec377898282b70cac533808705e2465c7f7872902b6296c6f195c300c60ef4b0b809d28b614440178991158a17145ac8d01229a34a2562d0a120d23f54760905a932353d46964729865627fc1bb860b131a1c941b189012c2e2df431e959912fa2f340af813f2dfa0b945ac96d482b70cac533891f06ee021c3be815b29c6266c9d089071d2e159c1a482270e52005453186d102f60b647b4415b810e0cac5338fef232e247c1bf8991149e1d3c2fb961300820e84ac68567106e210404e90f702661efc00a815b14c5299e1e5886a93230dfc19591971fde293c1ce8041106e210487b81330f7e26441808abb0bf317e48038a598d223fd24c8c08706fe293c0208fef0efa247c19583772b1a151c385809d002a056c464c69b12f9056e1959237077a056c0d983671486299c19683ff200e421482488c91f65161e3bb858720423fdc1dd8fca8eef15742d189ee8b0f161ca6f83a28993293c3c8446f8eee3e347478ff706bb3a2c7fa8ff91f72236c80340878032247c04386fb11f618b4312897b26e20d7426488fb294e11ba4b3cd13165a111c681484d949e5ac41bf47779576418483490211f4a168413696888beb59acb9c89ee88df021c237840311f60f441ae808708de100c203899123f212c44be446f86ba23ec9b8897b010e1bec312862d0032247c23784c9a77a19544b39105262207ec52c446f91f64dc40438019123e000423783cb008e0e9c264897d0eee1b8a237c46f11f6529a237c35d010e18b447d8019000211bc195877b109a1a2c4c88a830bea2aee4eb94568beb08ac834906120c6408481c90650b120e342d0842300b617d48bf499191f6006437d808706ba0cac9888653000218b43bd884d00c60274b32802f0d1617e4b0295c28bf3293c1bf89d7093a401ca78900288df0d74043846f0ca610ec3f683bf03f62e8c148446f86ba0064043862d11f6247c00085f91e9a2e8c2378f2a8bf30d7447d9371010e18943168019123e00042fc809d1e56018c5d189908bf323ec1ae846f802a00441e891f9078e25f42b7937c86bb23ec9b8897b010e1bec00c891f28561e3c030835d0a8e02749de8777008e17e423796fd2cde25f2237c08708de17e600c8061013a011c47d878f123e1bec043835d277a0b4c74b86250c5e18b400084170fda17e41e846f5857a1bd255cc51723812a9e4c58aa6924f0af4493426785a6099a43ac67b10e91d6602087588a8b163c2a241b7889606da2e7c0ff0b9d2ad62b2911e8dff27947a142ef8dfe0bba148c98b05212ac6224926095373c044244907857e241a54bc175202d262e4c5800093cb57ec00045e3848a178a105c20b13c926fe28e89be861b0e3c186402186e20082549c4931df1029e11780a68d670de43594a91841e52da53fc76517c929f610e96d88d4b17dc35245f98692289a1aec01900c202741d588fb06ba49242fc435d810e0d74237c01900c202741d588fb123e5bb423783d094f34bc4284813b1fe9056e0ad813b268511be00c80010b7a47fc71b846f05210d763c7835d087629d621f930486bb0064030809d07560d7420b4a6785e255449a1437f9f723f1c1578f8286bb144400c8061013a0eac47d878f0d0e1ddc98880870c4a576c31786fb0c1600041e885bd23fe436451382912a4250541a48fef2b861fe45e6837f06ba37ca4ebca4f1c9e5bbc1578edc91f700641e783cd0ba61784043867b0cfa000414889d706e605744ed88fa93af0cac1bb9237132b276c4be48fb94ce25f237dc633010d07160e581c503a5180e7fc8fe714fe3fea043c0190002021c37d8773220e1a1489a875711f6024c0468603031a062c53e871122164eaa301c68311f6023437d87730d0a193c3ab9135220e0f3c00c818d0316106420f853114f2180a48fc01323ad1bee34186fb13ae030c1e6881d11f64e640468093010e0f3c2ed85d30bc20064000818d03160a2c53e8995275600b432981cf087648041f7857f25b60c242588fef149629c44088713896a153c0ec46fb93ae1a0c1e688fb011a024c04383cf0bb6174c3a5865500320004a97821d0e261a0c48f8a7505a61bea4ebc8fb0632275a53cc0b90221275e3418a79079a207447d9399011a024c04385e10bb20064000879b13ae3ed44c1928f1495275e04389d70d0529e6341881d11f602340498087079e176c2e985d900320004566879b0316284c53c8a7594ea45d2547cff720d60ad47d24a8b9f723f5c15a8f8294f3052c0008a790692555a53cc367054215fc2368a7891f71a0c04383cf003223ec544c0c30516264a47dc683010e0f342ed85e10032000447d8fb514b61dec3428f4d150b378c9c595c291f71a0c04383cf079a23ec34185db0ba620742ec874b0832474ca6596f3083d021e1b0808694f3107c491869d133a15fa281c6912285021e34183cf0bb6174c2818093011a29e40c6818b010d26662c68fed13312a0e7fc8ffb1fce3ff453fca471fd5021e00c800101860a2c358802d06be29fc09a817f055a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27488b874f2b1905ce0ad8173279e11bc19543b78ade0eda237c91f010e119e1e892371ca2254a0b9c32b05e2056c03183cd079602748068fef005e2b140b9872908671b1c2c342319f6a2b843fc86db0cd234b20b9c06311ee0f2c7f783cd02b6403419582f1013a00bc562859d05f22794043841f04620d7c1a38361058a1df414d958902e508c648f8379010e08c49d095890a8e1c8c3be42319f6a49243fc89d716b100f6b25803d1f4a40e40508548807b4bc47c690071fd63ee401e8231291d056e0ad830b09ca1b5421983cd079e25342fc443388ce0f2c0ad846f0616139436a8113055a0afc16f840308d22a0c2fd8f9708664072233c4e502b611bc089830b0daa0f4486c82bf08cd11be23783cd079e13940ad830b129a1b542fc41f98d823e3480381f91fed1b06a2b8fa509f241b22fcc2ad057e3fbc51384c9080e296a237c4e5057e11bc2fc806111e517e60ad830b0daa43642fc46a798aa314426c8b7e8beb3a7c49a849f21390cce225833288df1394156815b0daa182c2fc846f080611a454185fb1f8240bc24f85f48bf7168c13683bb265a00ec7c145f59f8240bc73f901e8b9740a484c826d200116e60d9854d949e14a41bf44e5810e13941e683cf02b60c2c4a685b90dbe153441287188a9b021c27283cd079e056c185894d0b72247c45684e5079e15347468ecd1466515a2a6c08709ca165c1e683cf02b62b84185894d0b7200042ea8707232e1b7c36a86a50a9a48d434586a711a620fc2e5809d242a017443a843d080e2134b3785f48b972b848cb802f07423fbc7d28ff7149e13e22dcc5970c76538c2fd86a51466289a2c0c5670c7513960ad84e50ee216042e5808b009a4c3436082350bfa480452e89a50b3616e2360c15b09ca16042e5960102261b5423383cb2de2263c02689292c025bc42cd86270d821dc44d287510fe5172e272891f0b9622b61a58e968b9700040ad84e50b021dc42e5859b0c4e26922e5c15b0daa17e41e845818ee2018447b86e289cb021cb30815b0616472427294e30b02166c45686d51fde161e2c387770b9622cc41f839d1f4a5a247fb48ad82b60c2c8e489fe86bb2b2c4568a9d06ba3e3254ed6ef04da408c7e0902f1d52236c80f49ff8daa1b1e5658fef0b0e0e7441e88a50c0609b4803942f1fe9180e7e0902f28de407a272c0872cc2056c18591c909ca024404596012a76044c2b586d508ce166c1e58403081a0e9c31d89152de21b1c2ba84770295119e56f84671f4a3fdc81c89ff1539119e55d8f8d007a119a272c0870c06538c2cd84e507a12b2e4ff906889cb021c30194e30b361604b30815b0616472448f93bd271e3a5c18d860b00e2018c1e3809d2ba612cc01782e11fde03c41a48b7d0f563fbc18d86d509ca161a3d5c4ef143113967f784e52dd5161e8019069214250fc82d44e58daa161c4ff83a1107a21ec272854f236e11145a48b5516b64c3c258852b16ad180e043966102b60c2c8e486d50bf20f440238403074e02742348a8300be5bc45d287ab068517e603183cb013a00bc233cae11fde132455d8a5923a9056e0ad8357010e119c1a98ece88cf056c1a9815b0bf219741829429010e0d5cb30822506e654ecb00896f025e03fc9de856b0122119c4be90a915960d540a584712dda14f420b83cb0c0611a4ae1815f0f575bbc13682af2039119e09790a92c020e9ca7b84670f552b8680390491f663cec8364adf9f5e400caa485ae8ff31fe45674addabf225f250bcc4f1622111c63244ef9632575458c918b09dd17e60ad891f142e17e256dd0d508812b6685382e095a72b4c56acfa500723f2a569d457158d2b3e7fe945720c91ca67f78728958f00f47c64729958e1ca250bc353142d17e60ad835702b60c141a980872cc2472476785f91595275eae189910db612044eb4acb8ff25baca2d45f982b60c141a980872cc247247678acb0c76584c2ba85fb010e17e41e583a7087611a40af95990b8a2d62565c15b060a0d4c043966123923b3c2b3859b0bf30be404383d100c6298c04e83bd005e2d641a98fef0bf216bcab38ac78db6275e2e2906d2a9e401a2fcc9d70bf129e6a2b839d200e47847fa4a5ba8ae296a2a4cfa51f963fdc01c854894b73e347dc8ff7200206e453c4a55a0ca415c84787591fa1289e541945720c2418c8109065148e40e24ffd02104da3fda464c7591fe922b682d90691faa3b9c7d7907511b642822d7d06928ae400a02cd4571d16401c7c68fb91fea01647fc42dfa8560184a14810305bd056e043832b02b648ac2d785b314aa0cac0ad808724560be42d991f90ade0f3c53147298b0e1b6c45646378b8a2d942248dc888d341d4815908b208a291c840430d82760c3217cc0152395056e0ad834706c20d7c19589ff05f2299c19589ff0c6e18a436582bf010e11a4b0083d106061b3e98285bd150d11a619589ff0c6e18a4365836106be0afc178860b246e3da409f85bd249249cc7f79159144e18f4b0296f92b322f340af82e50d9d0be619586370c521b2cac680870efa0ab4178891f044e02745338015005e05cc17c8f6917fa531c531868b1fde465c56285c50f224bc48ea900685f31d2431b86290d960bfc2f196f705b245640d884690d3905ce19586cb06ee151c4648f690d960ddc91b9111027e5bf417c8a27082d) (ReplayFast.packedGroup 6 0xac016864b099e102425785052b32057c219c4332dd51416b4d85ae899f0dcc0938125008a0364045802d0c96105426784ad12f9133e1b9864b1e264e14256853c8057006400187f313a226c44dd802b13a911860f180910cba0c14a14835706e6001c092812701160064022840b0ad60364209802d2cd6192c257897d06e6192c00c83570ad6465c32e8f13270a133c3a78a5d2b32167456585052006416c840909308c242622ced20f143114168cb85c50d8d133e1c383730e161cacae084ce83c7024400380e70122022c1958377000e049409380450ca247e406c87d70b3a1ddc4448681005a1414102873f0e8e078c20487268eef1ddc3f9cacb07d62a6c42496cb0562515a282c32b06ee2224340802d040a14143a3874f0d96069ca1e86088faf0cac209966b0fae0fac3bb47d786ee2224340802d040a26340f1465186ee08cc17f88f7040a06b43cd804d0e320d2c3918415237a43fc98292af0ada19423d5c0e5000d1dde4e9894f09b627123a8d079205e412452390848ca3105422097348b7f19442df448da5ee4192048c007008a0242244d09109121294246472989b23552043c0871d6d1bbe93590988db3315c586844b18a91b0623892e68d3732e465d844b1635119e15684668c0f04bc56a460384da40ba2fdce75203d06d657e81b515e517e621e843b279e07b40fd966889cb1394596403da32e3fbc01e4587a32e00f2293d27d12bd141632e88b515b10166021805888df3acc89f42aba812016411d4273abda4f3a0add249237a43b2097c043158d0246293809c810f021c5f58bf6810f1354ae64059807600fc7c2403d8f224bc41d19007292e3fd2003c15b007a1b5404882ad058a0d1c23783cb079e011cae982ab022615e4043930d02fa522402c86690b0614142ad85ef000e3fea043c03d0daa0244156815b08de15e41e583cf2ba60b141a380470556044cb2a812f06be0c6c185808700e209148e4859f16fa0e9c22c834306fa20b43f8827704e6289400384010bea3adc35386691f62426c0dc8fd6800f001c3f287df0f4a1e0c2e386691f621f5c8414007a9c2090c7d38fb1000e3ea2155c91f05f2027488b806129120aac0be85eb00b2141433485799fa23ff484790570a93127c73f45058b06186c45d88b7114a1e0c30185a30b8d13267e884a5211d11be8cb8fef08de1e449788f8d200a401c7fa9497236111be8cb8a8b219a2a3c88a883d114a50bc5148ff482fb427c7eb9005077640b2097c6c52de257e4b00891e812300f40ad808701220f2c1e7817d2c025bc409783a706862e94b75954b070a3adc219c66906bb3e44802412f81220f2c01e817d2c025bc41e7808b008e0c6c18586d502b6021c11988f728520b7ca848103025e087c1b3832d053e00b409a83a706ba2e941c2ca8b093e43321aecba51d6e214c866954b0b0a43244d5942e82fb02441e583cf007a574c023831b02b6247c17c809d222e017cb78817d03f30e9c5d2417d813a0174030805f1f6a28f41c2890502170d241134091807a0c6c18586d502b6021c237810b079a17542ee86df2a7658044128fef099a07e40488ba508322a2c8668a8f23a61a2cb584091846a17541e68091011612b40be802308da4e8491a86010ae505f611a802d215205f434d80bf043e15ccb31896b0c02273a085c03d06161b540ad8abd06ba15e4219810a88df00f40ad891f06161b5455e84fb08660d7408585d50bba1b7c7f7841903f24e8490091d3237a181c9c7869d06920d2c11841f99f6a132457081f928ae29621aec853159d042e237919702160d74459883f1e1a55347c6435d8eee465c8dd85c70cd20d72219c3cd086513ee4a6857889cb344c2258d14870b247c04e805d2a690a8e3a787490d3a4352118c41f0d9a248a085d06b1fee3e948308acb265500f601e810b054608c43ae42a3807a1394b00882507960f3c085815b05460cfc1c286d91f6a3b14ae144e5807a011c1e5815b123e0be404e805f00c20174151837306aa0d4c19f83852a6a191c7da81b10b4e0bdcae142a3807a042c1958231827e169a02cd00321163ebc4339080807b042c0ad84e506a60cfc1c28059010e3fbc08983732a76580444686d912de03fc7da803d2b863944366405982b6139419f810b06a6247c1518fb515a62b841829429232e2af4118841f079a144402c906b1fee414c8309021207208ac1218691071a16a4a414059a8ae01647c68ff51fd63ee47fc8fe70d2204ec05085f1124113960ad832b0216139451782c489cb04fc0ad8de30832119e9008fb48463056c23783d100c64c1404e8433005e1ca20b9c41909f6107a085c10b0cba0cac533810b0cba0cac1788091011627940ad919702e60ab4b3f8ad3005a04d4118945714f2401c2538fb88463465c8368ff720a614147e54173821602441bc89e50cba0cac081808b0dde056c0438173079a0edc9e7923708ce008c531417382b6107c19582f1010e11bcb7d8549046210cc47b95890e4625a44848366821705cc1a9833f0216027402384e48a93275c36d90cc88673fbc8cb843289cb05cc1a9833f27120c140ad84e5123e021c1e88e51129a0aa497c8fb505ba07ec93e8de289cb465c182815b010e018c1e690d9013a3fbc01787ab0d8e1ca4237d54b0b5d05ce195846f008e05ca237c2f9123e)) (q (ReplayFast.packedGroup 6 0x263e5e08de6931b47eca90857e8d7305c435c40b780ce081405b802c8e8702dc3a149699d9a393c7464015802a55b2446c41f111a10624afc0e901b605ba4a9cc27160a111c60f494f9eb63d9c1578f4e917717c445d494780320004520493b9f06046c7e84935a0ca393c7fe4905920a31ea494c01b27a21b32490c5f11cf1247688d83a0921307ec4fa4905888e31ca47fc40913f523ee076824e8a6b148c29a48f397de2fec26b8bfe9197251c2bf81dd14d922ee2c78e27048522d6355847691132d744448b6909a62dc2456c0eb0095119623284ac911b0fb429e4875888e21d426e84d11ba1222626e84d116d521d69e9844709ae37020d8c01d036121ae20783da909b47c4af9484982e248dcb94826484a7479c129482587921062406c6151be51fe670c87dc8fe744dc7ad47e993b60a423ebcba927de2eaa3eac441021a4a9a3d5c59923c51e7e32f810f05c51e4697a8f5a8f1b16cc86240b5816a1f423bbc5470b6a1b4a2d6c01b003a16b403341b1803606c4034475da2e22fba3a2d06d1f964634829472b8016150a37ecf791eb60ad47a746fb806e01fa363c3ab01c6012a357ce0f09b63802354d1df09991a762388a608d2f19046e245598d5e1564354465187ba0382309ca7523fd16c62d8922a8c1318543af923088bb14ac22e4433874e10ca2d8c5b107a516a603492a68b3b18549f087312625160606595028a27040caef4505a1aa10ea280ccd308962c8a25cd27707064efc70542019226147c289408b8402136404544afa37a10fa230c5750b0110ce29b841e87773714a8d8d5884632a0411843918b1209b417cc5a31c550b7e5a584b91b5107be23081d383a62dcc2248dd683a711142258b5a839b380426a8bfa83971b1402687711292151a0e2ccfb229a344a0cfc79b1305049e36d83ba80b3016412140e1832a13ca06bc3bf03ad022e6f285151bb9017e521853c805707340e38204800f00ac02f800701860f3c145405f800e017c04580e70001022e015808b00be0f3c7f786d5055a02763c8858725e228aa045c08b01c2001c093802b11f6017c15683cf12fa3fbc0f681eb24fe2b3c8c495c71d05022e015805f000e074c07083cd008a25f404e80d70c12022a04ec02b11f60edc02f83cd079e0be404e40e181c2001c093802b00be0f3c25881cb06a6089a0bec1b508962f5a070c00700be00ac1e781d311a223ec1db83cd0139022e04580e0813b298c91b875c80bf00ac00383cd079e1704038819f00be05f404e8fef06360c2c0018a5f13862a8c3c68a3082fb07f4709944d2de22e9476d8ed31d7a28dc523840b1dad02760158007079e0b7c1c8808b000e074c015819f0baa1774022831b01b20394016864b0dbe1b8442783670f361bf449d85470d3a429cb08405f80560f3c003805f03de049c48f93ab038a12c202fc00700560f3c0cf88fb090210cc02f817d024a234404e83cd06360c2c43c80030afa08d49be84b12b2e144420484130a6e23fc21e8a83144e5acc51d824708d3232c81644338daa3b3474680431de6556c763405f800e05f4092808b00be00aa04ec02b079e001c02282330139067e0158007079e067c16fc1271511067e003804500560f3447d8e41072203640cf81d3011600b432587e905be25f21c8c02b000e0f3c54442ffa46e25f20e9c1f5024a074a16fc00702fa0494045802b11f6390402fc3cf008a017a0bec02b000e247c9d5853902f9067e1b98377065505f61e784b0813b50ac03081f1013a040c02fc8d10fa900ae015831b05fe017c00380e700561b540be8e131cca3ba41dd8e8c82fb0f2c015805f000e0494093808b00320b7c36a804501b20e9c208840f02fa0e4401685f5033d0e4632590b107222e9421980870c26183c801902b20ea424c82d822b0a0216a434b949a834f069c49d42ff80be001c073800701860a2c01582ff00be0494093808b05be1b54022919708d2036425786c7068512be6c3879f095911a67f78125024e022c00c804501861b1406c8469033e00b44e38a3488d31b14a8486d5018612c454b95970a22104c016817d0fe626f448e89d085ff1eac02f40638cd23f5a02fc2ff000e011404e806307a200ac16f8405074e104437d8007008a0274031805f2de20af42348433868610cc04343eb8392070c10242ff805614143a987450dc50b7e0158007008a018404e82ff0ef20c3c2e684bf05bd0bfe003804500c202740738007008a018404e802b05fe0f4400c82450466030c03888f706160b7c8e49509050a02cc2b696612bf20aa41968349074e103c5be845906862e940439277105a20ac3f887fd04ee0aec334880c85ff049409380612856011486c82ff260a08cc3588205005a069c0a49618805700ac2ce8007095e0494093808b0796011432883a7081e40c42fa83ea8ca30dcc06c85a7005a182632587e88b3b00ac1e5856b90d60caa257c02b095e001c022809d00be247c00083cb0ad6101420882bd074e2b742d387470e9e1b2430496748ad70dcc282c993000d12be00384af0055133e3a789a0895f0cac1bb8045013a018402f800113260c0c15e82c3080a1d3c1d489a088c32ddc70684471bb5078e020921281231d3c986402b8122001c073809103c61974182942906ae0dcc0038125024e022c00c8045067e0d54a1e846101b2) (q (ReplayFast.packedGroup 6 0xd1449743938b2e0e4a3a6c65f0ddf18a44c046cb97a237142718dc88cb70ef45ac4637a0ce3f4c3ac90588c530f045ae4509aace2cac59784491a0d141e50b89bd0896285c51789bc868b112c1a244f99fb2417c09d8fd90a1241b2278ca310fd9009e2c2849b004d12ae13e827b07b50b5e16b95de888749c415d4311a14e43fa16ec09309550b6e39f875284530864af341fda2e647fc17141a1877e196c21d40c1834203020fbc56f03ee141a02cc03d081a18a4208840303fa270c185831f0daa0ab430582290bea0afc7a485790daa00041d3923507921a2c02c8a8328661d4202cc5c10f1a14ec31e8058845300f420681fd06be18e44e1830b063e574c2fa82bf05b64d5416e41fd807a10340fe822909e20f2c1e78411080605fc000859b055a0d7c2fa8311074e1a6c36c82bf088618dc37744438dfe1414541875104b61a2c36584f885b70e9c1ec8ab714b508a631c81fd007a10343be841114fa4ad473982bf0c52100c278817f0002166c156860b061217d43a6922b239a58341e48ae7074e19dc16d8443134a27d44448311045246246e286e524711d3653e83a707561d32365cad50db61d422decc11182a135c606453ba1b243b451b44f1863a07f2264c4c921110c467e8908f211212943d1430d84fa09ec188843f14da13c20fec001007a166c20184110c5207f419586cb057e0c3418183ab12110c360fe8007007a0cac1af84030dfe1eac2088f4905e218e4206859b055a182c1d383ab0b7a0c3454d8a870c3e1294502926b03723d3c7c6853b1f4516f600085bd00da5be448a85f5140a297c28e89f48dff10fc9828a668df328c42ebd0d50fd913c621d843d00ca58f20fec4f1007a0eac1d386290c72103420180010b364f2c15f8b6b0bae456437f800112fa077455d84cd24b624b426395310efa07f433086f88dff1bfc4be4b6ba7960e9c09385f50ea22b5436d8ac79bea2d942258df08c3f3eb484c90011eea187c839430d9ee641bc02a830c9537428480390791ef6187c7d9430da1163f44847907b1f563ff482b858506192a1e7ab8f831faa3f3430f8fb889e309ec13e83d9007a0eac1d386290c72103420884030002166c30585bd22b20afc2de800100da245413e827b055a0d7c278843f150e1b242398ac7179a17d454d81ef140a297c22a80d296d33f448478f731ffa409c2c98b67830e185a093cfd1211e3ff48458127204d2b56840902b208a291c83a4ac7a6a215e254ecf671f32046c81f4a759eea046c7d64871a1de3eba3a6c3d900020c2486c96b7096a0ef43a684ef158e4222245c48b10e10d461a88ad490e33dcc7fe906f2112415c83d8fab210e00d402a88708917423c844848b210d1fe67bd805badbe423a02cc2df119a462201eca9d007a0a044e191cd079a0ab430582c3057e29d47f7919715a6181c7d28ff720c240e47e5905300b20e3402d813b0ff12c667f789ff15a62c649788b6693ff27fc49c900f0b0a402a5b3c5291f71270e18f89c296bf11ac0a54b5d946211025adcfb91c9e3f2a5abcee904da3a324c0c02d146226025aad06d25e2401a5a4d0691faa4284a24905a947728ec5a84a9d85862a7258cd06920da3fdc0938fca953b0ab415f85879fde181c5708a610b0e1b6c54e4b0ba0d252748014a89ab322a245e64af781322b3e04b8006870f0e1c3be4ac7aae6276a530cfb925e23f2a278c88b050500f615684f10daa0b0c01e44f1858613c22d8cff71eda460430b44f187b60ab415f85b104d23fbc8cb8acf158e298405084f095e746047b64ae9a00e40bc1358f7a95cf07749cc4abb83ba27c24f5c9eb15ce2aec5dd4ae793d659b46b24ae5a2ce3d5a571c4dd09c206d22fcd4890bf128ee51d8b4e807b3d2401e4adfa56a0b82544cac92da91e8630e82d90b5113c63d084f11fed1e86a0e8a890f4113c62788f5a8c6f18dc8c44ab7a60a5ada4cbc99713b51bfe37f925b156e0b6a56acad516c12b767d18f8328923e9256cccdb19a6148c60a4ad596e614645b64ad39fce4bc48104ac7a07250747f54ac5a0024bc48334abb89ae138c5da4aa3a2e60b8253aca7528ae3e347458e8f1fea3ee446d8ff8953b400cada9068953700b48608ab701821d3c70a4a97a8ae29e2544c11b1ed92a0601b80411ea929e67fb906904e23db253ad00728ae41b2445c88b260929b6141831128d5299e21e843b021a5b32531cbb700f6321a530cf8d283a3e9252fcdc316be369c1ca8de894b732fc65c8cbb1636326cb998c0a94b32adc87f4a4fa00252748334a41a00242641388f74947711142258b48946f4c1412f96e300ca110a519c4491b3d06d60da8bd508922fda518c10923dd28be2228b0a945316c41ed4a198cee48aa502cc5718862c341ca8c4893ff24e42c98589216527d66d78df71b960e545b349ab9b8a35641f689aa93b7281465c44cb82e2132c4e2c73f1389275e888897c8a4f091486c8e13099a1cfc29349d58b8a19ca4e7cc690a3231824e2c7470e9e03224d2c6d91349270e1908006937b285c587844918991d4e3a3874f0ea603223cfd3cf21b21e7a4ddc309000d26ae3cf90d921d9269662c8c57187e30cc5869153181516d62da857e87bf37941ef8df2923b112c26884df15ed186e48e861a934331540658b608a1f0bac28749938a4a30420b3c21902cd) (ReplayFast.packedGroup 6 0x11b47b2802c8293128ca6589e8824f1a0c08ec029023a0a044ff839304f601c413480590c160c5c18f8fef078e05241fe86db024e345c6d68b651bea1db49fd839501ea37249c78d5c824f00a4134811d07260c7c7f783c705020ff436d837f04f63b1432d8126872704740148269050209ec1bf8663063e10e47f789ff0966102c1fe83c707260ef436d93d307c90e4e1fe840720c20e4c810443986fe00a408e828107a20f0c240866304d20ff44ff83c70db615544588291114a3932209d56b2005102e845902720ca3ff42d1893926ca38e2203c93925ea3fe41c98fe687fb400c97a9068878f41b497a9006872753cca58437f80520c7c08e837f07fa00a21bfc029063e00a408e828113fe120404d826900b212c42098de3029215a40658faf1f1a553c7d24369868a2da20b6d2f51fea5354803411d823a00a418e816d063e0f4c2558fef16d20d141de897c823b52a4014831d02da0c7c02c966108c20c1c18b82690c1600043be83db07a60e4c2ef90cf12d21c2c48684c5077a12b408e427f9476566c2258a3283bb1ff415d41a18432250a0b6ca2d005102de05b906682bb1e447b6414982923fdc7e590cb20a5052697a88c9200d02de97a9000805300a44e18029061605241e990d9064217840d080010dbe1b840b690e70e0e165c36a8fef016e151c0ae868b13de52a40ee8363232e2da42d89691044e0d1434d83bd0872278c35d84eb04fd077601481490dc21b7c392816c83430c6c014416d8bc2165c36a805913463b347798e23093616449ad883d114a50bc763415d8e1616d20a4c029064228ba05bcecd1de6496473240b18d1e481a014c02900b200040a487410e921d5c50c80b71376001c2e6818d0316023404983d1024e3fbc0ae94a9068a139434d8439077a0814444910b0162297c36c415d80b2052401480b7000e0c647f787410e921d5c50c89bb0b9a049c1e88093011a062c0c6800102ba0d1421c879b0409057618c818b031a05fc3a480010962104c54a879b080d052601480590c1602dc4dd800702fe024c7f78abd029213eca54872106961c741b1936d121626940ae83cd14320da41458ecd1de63b1c76988db1cc905767f7800107a2049c1a284e5077a1bbc4448015019607720a4c02900b202dc00383191fde024c4dd96611d9e4724093815d02da01640148ecf07a259848e4846100021df41a284e50d364e3c1de86ef0cb21b4c23b8a3d0292151c27e81d90a9e172a0b6c05900523b3c05b8007063205fc5a489bb2cc2472409383d113fe3fbc049808d0c160004258887908260d9c303832d0e8a0e74420883d0f7e21ec0b6938f0dde196409a815906fd05b61e381ef09de14245ac85070966096c06584e70db62a4451d415d8052016405b800706323b3c4dd96612392049c7f78093011a062c00084ad0f36052c3778344816f00a4514406b8e9e47e41818177266900a6317862d02ba0164000806b000e024c046879b031606340bf89bb09f602dc0618413125e102c14584b122ea1ac4388802d01de3fbc0d083e32e9200a40d983cd163229543898636816f26ec27d862d0c4a01640008007012602343cd818b02fe02dc2e9867d0cf60a440b68e33046e1aac4ad416d800245d449b8367232e3fbc0d988790a9a31d46778ad2816f26ec27d80590002001c049808d0f36062c0c6817f0cc60f444ff937112f63fbc3038b49080e38cc32c8a95016e05b409a8473065a2a8c3a2859f1296477436d8fd8880f3fbc4ff89830b72161a0b6c2371d2d05760358319000d01ae0ae83db00d605c433d867d0b2e000473985f3119501ae0ae831907b6016418483d321b2174c33d8aa30cfa1e340008e73235e101c10e818f02da01ac4af804b0ddd101e33d867d0b2e0d9c823854b126e1ddc34c93c12402101c20b478d9ce61fa2244cb2f09ba2cca0eecadd15c105761ed867b0cfa174c2cb8059000226543c691f906560d54312829103ba1194496815d0a7a12241e983bd2b86057c48489e2932b0f6c33d867d0ba629b41bb899494db19ec33e832b06e626564ca82908f1b165c122957b0f1a384c465478d848a384c2fe870b06021e32533c0af0221296e52d906c8c6f18dc84e4a5f8196096a1bfc37f14c1296e7e5905328863fda464d2f511923ee24cbc011003a18a24c9c9971326335251ecb571c2528de04691fc80b318cc1a98058807b18cc01e4a2f800e0f6a445c27b111609f41ec4a178c3e4222502ca75211123f616988fc93ef14fc1e949dd8402153c4ee4407880e143c29e49f58a4a141a4f8c4dd09a63172005c7970016020a0d3c2db2c0d00a601481a6821b04349ac46c182ea1b024b6c96d1479099e0fa826693a3279455a49cf95ee594a16bc60105ad26ee18389ba937f000400c8aaa937b000400c89f69373000400c89d0843f1d8477f41ab803606aa06fc21f01bd06663208198801f0ddc00745678ace27c21bac375001d266e1069712928b1d3c4dc4659a62a266a24ac6592c8109fe24a827e851f14c41474933841a26fa497c2bd128905260a48932921b1184afa877d121908069048201139d24261a8920927d2032c6e18ded2762379a3d1cb1b163e137c5764753999a145c66947519a56348428e8c26823b0474365cb5915c60d1208ed59915121904365811d17b213745ea4345a312)))) (q (q (ReplayFast.packedGroup 6 0x1d0431e874f130e135c26e8c23184246b49cc934108c60ecc217885b10b24f7c46183a724da19d42ff8a9e8e2f03dc31e874f0f52216421784e30766135c5bc9399184519d631e892b0c1618bc33a8c288e27308400c8c29130e1c5c2228c1f2ba6177486d87128e2f08543898c2115ee0064614863d260e3bc495d85c1183e0ecc33788ef183a03f48ae8c188e174c1c26f8c208df71d243a085110e4e4f7a377cc270df61c2c3778c2908962c1404b91830e262de2385c403074e30843858097160a112c614971709ba30aa385c3a71842137c5bc46fb984e297421d8b05089630a41de86ef18460e9c2688c208ddf309c00c89530e162de432986ef0bc230ac38b83cd2a6210ec1f787248ddf194c00c83db07a2026c1de86ef0df51c964c385e10bb630ac38b8093079a1ab4377471787a60ef4377470b8032254c613870b0bca0f441de871389b2308a385c6530e16308cb84871189c630aa385c6530032135c37dcc2b00525c5a377c4d71845022604b8089000d1a7604b92c70d391b4e04b800702611aa64fb83da8d4b025c34ec00702590a562f882948d2f1a945fc465b8ec61c5a32cc5dd2e15193e4c989da86ff193c6088cd51982118c1bf464f8c9e148c28b8cc708c6333a327cc0d182e118c29a45df87ba2ac22e6c03b047d16f601a9472822317f43aa405d80ba044211ac2351eed16e682d8f6b04e23fd22dacfb91faa09c47ab44fb86020982267cf8d1e9e09c47d743e5a1b225d40f996f0873b5b2c83542c18602133a153d38f0cbe259211ac1871fa9081e39f970682db1814153405f862e081c2f389cf040e09f42e080970032017c3058597258e07a4072841102da52a47f78bcd12fa56645b48ef1119a571c34b416d858257d44c1405fa58e081c13e8269012e006402f87072c3a08d42a594a907a625f4acc83bd1fde2da4ae38be115e60e7441e88a502d908d620783c90d52169a02fc0e501c603644e7820704fa09a404b836709f60f4c1f284090b6a017c29e897d046a1a7443245b5865a044c24085b487cb025c00c966b0962570c4be89352b320f9477895c7101913eeb0e81e901ca025c00c8405081e0e9c1e485a72cc6566426687470e9e17d45b48983261a571c14284fa8b6b05745ad80331fde2d6c41a81870e8916c6ae18a49174915fe2aa88b30f2e21a404284df08a50a86059926e840f081c4458282840f04b4435812d2c5204b42d680c30506095c12c81030262081caaf961d03d22794b298317063e09a404b801901b2038c016813502960a841a5804d271249cc14291bd0a1a10e498385f50afe406427e837d10561ff415d82b72d7e3ddc2d88fd48aff422484794e921150a8609685ad2abe07a44f2801906ce260c3be82a105aa1aacac5857e80ef01dc4cf45b1830e50d22d6c749097e49ca2c8c09700321f5a2c3c58b0b064282110c34f0fa21c9a04bc097044258740c745698baa2e0c2b944ab80a612aa2a6c753182912be257879e8a7f14fc290851f185913f627e8da88a97277c85a406d846601b4016453f9a56149461344fd9b3a11146d544fb9b5237146f78c551ab24eec93c44cf9f3a151a262c03728061bea255c6fb006e528a251c517269911962c894d288c316242c28583203510e651290050b06400a205d3df0ea1068656481a0880f2b2421c8211169d0f9e83590a320ba1d647eb43e5a0d60e7e97a900486ff14742918cc8834f07c45264173a1c257c2093c87906fe12b42588309063a1184203811d000252a409385d30bb60d9c0b9808d01261e6c49b862107ca27a20b9d4a906ce0cb42ed85d3095a05fc2408001256a46bc1e9893721b205cc9e88409124e02cc176802f0a7e12cc0d385eb232e2da43a2839f106e210441e88430f7e21ec273846507ce0f1ca028b5b231a407a1f3d16508164774223800d02760f9c82a44659ed63d5ca248f7a88171f6c8b2417393d205cc025846487ef45947ab437f90f2118408e86830bca001c1e985e10656176c2e98407000212c4a54836706fe57bc09f83c5282a53241fb8701054223fa1bfc40708c212c429584ad023a1a0c2f2800707a6178419585db0002378c1bf801527a210249be853f0c26102c2ba875486ff176c2e9804b13d20dfc7da44659eca0f921fbc04b07ee27a2230c461023a1dec09385db08c911de5348c7a88cb251c342446186aa04743bd8319062e101c0038685220e0f4c3278929266910e656481a1179101aeb66806a8817133c18181fb02ee095429f4407880e0af42058309080e000408e86830bb6174c25683470872023404983e5083110e608e86830bca4ad41e990d9220a2582205c35f023a1a0c2f280010bb60d4c532832b068e0ddc00383d3080e174c25684b1115a089c2d68a7b07cb474c05f83e4880f000408e86830bb60d4c2f284ad09620b14061835f068e0a2c2038309081613ec1e6818d0316023402291750d6200b44e3846d08121414088440b823a000434185db06a60b141af834701860a2c203830902fe174c2f28a650bb212c428882ad0cc612041e990d901d60374295840923fa27ec1038465081612142de8c9303821f24415897921862392205d2f11332406c80494491f7d101e34185db0ba617942ec84ad0962000400383d301d60374204822713f616b41f2c46d00590dfe8e980bf2996) (q (ReplayFast.packedGroup 6 0xc4600c8596846709942b782330ac60c4412f422984362df404b8228843f150410f41ab802606aa06fc23301bd1d5e13e87a08973430c25c45278466149a3aac11310e915f600d87b68acf15f42b34629802218a235cc65323ea0f8c1de9375028a27041f786b905b60a442ed940c8ea32e2404b8b128e570fb452e47258a464c6c0ef91611126182c14287c9136a0b12379c841231a1f9c7fa905d296a3e8a2cbcaf7139e165ca71834b249a04b22cbc5972bc51986143937a85931d7c16440c98c6a1bcc06445f78bee198238dc46708311c4e13480068e233ddc08d908a8a7f00a429f8d190a46344a316c21d242d15c6126862d0c4a438c2b845c79a0618546e5402f805e03bc7a445a18a9e19a46324519868a07bc28f851906a2374c2248e06801b00e41d088410f7e4da40068154876b19a42119123076a22da226c0a30062046c02b9594876b1684422878310c60ed42e384d70899154620986db0aa11c2e0fa81ed03a10ee6a09921680af210c3c080550846015c1dc46fb881e426a377c281000d1bb60fb86848d57104408e467fa0023eb415a909a86cb0d9451f8d2a85d31bb4174936e8cfb273c02c467b800a480ca17402b843a025c0008093011a062c015921680970eac0254675aa8a18ae04b800112bd0b5e21d82d70879186ead6841889f72bdc98344c7830e2a4a245c641088a0c4a1c9c7470e7e178c27d41f780320e4c1e483cf0ba6178430d867d0cf6165c00083a70c5e1894206840308220a440fb86ab098e122c31585a714fa2772315ca051111131e4e284c68c3717842f2837706e600641c9832b079e39ca2e8c0530226593227bc27b000d13164dd94fe87cb1e9489443258e56131217bc58d0c35088e450891e83bf1ba4b9b41d794624a0a0ccc43b0fda0f2c95a415b80a609ac2de4147874e194c1de83d108764e2c2ed85d303ad049e0ed81170381048600c8126815b3fd448d901e813309f447b402989ee02645bc8097160a048460e81471852085c0cc9277105a1fc40568c2b06520c540148c0118361704b868277183e0914123938f183102b604c8b79012e2c140908c1d042e051c614927710621ec43b68199184e088c26b89a90e22308cb7e8c1e8053309c04c8b79062a306c0908097028e0ca40568b05183a085c614927710621ec441688170eda066401482230e3645344d4871101e2077c60f837905c25cac86c85472a12056c38193de815b02645bc83e50e7e309c0908c1d028e30a43b6809916f2025c58281990446135c4d480ad1845051e33a8121183a066404c8b79012e2c140148987184e1dbc38d914d135203c42888c1f028e30ac91293df26fe18bc2e8912e828f309c26b81471845048604c8b792b7202645bc832302420d5c61642ef84ba3f0c518412186e6066404c8b79012e2c14014898705ee19d43bd8c2709ae08646118171268247641488acd0cfe30642ed88cb01ea0bbc0908c250f5e22549fb42f7980202645bc8199012e2c146148c270432088c4f084d7183e308cab196fd1836454c60c4199984e02645bc81991846135c1f2422381322de404b86ef1609066604c8b79064a4e643a384f702e20bdc4e081991852309c33a91d900e2063c1118c1d0052261c8a6851127be18ac897432581322de40cc8c29184e19d427b817123b24d040388097160a0ecc1de8c1f031e088c60e90c3229a20c428887b110ba4d24a8e80c307ba0a4420d4199864a30ac04c8b7909ee01c4a07876501322de40b88097160a07b41118c1d184e06a4418882f10ba066493f8c1e833322a404c8b79012e2c14a87970f07660e9c0cc44f7984213dc61346ef8cea112c61444f781322de426e83e5864230aa192c0990df502b69ba8c1e8133309c0568c2901322c142258725064a13dc60e432587ca1c4c1928c2a813302643898c2a81330f942f380990e16309a1f2cc270e4a0f9460e86ef09ef453426f84d90a224f7c6108c2308c64ae21f2cc01015a30a46138725185a1d8410a80290e2630ac1f28751160a112c03d8755183e043c3f690d707ba30949ef86e709ee076c8db4755984e02b4614844b0e4a085407b8641237246dc26c84df0f524f7c6118c2110b2118c362842f0766131a3a8c3e5044a1b4e08186d287cb3064600871318561d44582830f1836091c61386ef044a0dcc26c8c2307ca409a3a9c3dd13d11d460568c29184e0854225807b1cde0c3c60d46ef815a30a46138029088a1bbc60f40ad80521c4c0568c2a8ceb006433a474582fe001a392c7251802309c014898709c613646158c230ee22524362869f0a8e306c1bc8e13048e3062392cc2709c613646158c230bce292238bc691027623e2388d0dd183119d601486ef12a517fe1bd945480531d3c3888c29005215c46154029805219d404b8953184e307c2ff8b048e23309c38880290cea307c04b8b05089217fe07b82190e2e17fc08f46758e9e4dd433a47118e2230aa014c02916f11c4601486fb86422de2014cc270e261c946148c2b09be308431e8711160a136461183a72ba617042f39597298200a437d47258e26589c615471389c6309a388c7130e2119d661186530cbe309c26b8c2b0cea2c1404b8b790e27137c3894675985630a460c80f509b22de41948c01064e30748a58315183517fe10c80c301ee138c5bc87670e92) (ReplayFast.packedGroup 6 0x128e145867688c70a2c32544538516191a212c28b0c6110861458546840b0a2c102435d832a128a192d3a908c65bd216bcde91bee36ac5e08c56840308049f489131bda148c6f342bf8a46083c98d916324b909b6145857284470a2c10e886c83c31b149d4400d857e001400690032d360784111963f1595096e331809704b5088e00296b704d20f2c83a82bf001a5a6c80190452056078400396eb148e420411184050589088e34180970446096e2108508844709bc01f94d92882212a006c2bf000a411481596b7001a41a41e590752dd6291c2019080801b09a4b5b8007012e0e6c08e400584da09a4b5b8007012e01c40bf81e1057e001412d82d7159627fc08e8039074620ec45c883d10f621043d3883721ee088c0508fb506ba0034a9c8eab01a203d42e291b709d109b6192800504b6078421285cb03725adc1e582bf0446028401c96eb08062a0c157826d288e408ca569024884b1034192c005057e0b141ae8fb505ae5bac3418669074e345216bc1e1000a096c01c82bf04465adc24e84991596172c1e5840d08025bac7da835d0cd222ec541400583c2001424e8499084a2b2a111d01d04da3faa002c28b04d25adc0038097044607840bf8005159627fc8ee8529027606cc9d582ad25e23fd2002c28b04d25adc0038097044600140d996430586103cb75835d0d06172c2a78669074e37ba002c28b04d25adc0038097044607840bf80050f7221dc16b96430586103cb75835d0d0616842e542d784d25adc003817f039e172cb75854f09d21b6c16b42bf8516078413496b7000e025c0bf823705ae127c1928045057e1b6c15e89272756172c0d980050f7221dc274854f2dd5109620785ca857f0a2c0f09003007e0b5c2c996b7064a01141348007093e025c11b817f057e427c493905b0b961c3c3b34325851609a4b5b800703c20b5c24f8097046e05fc12d8039064a109415fd05b057e23148c64425864a400c12d82692d6e001c0f082d7093e05fc212909e864b078412d803904d25adc00382d7093e05fc36d858508a60d741928ff5285e04eca25445385160b5c0f0825b007209a4b5b800702fe127c04b8237057e3a5c196918d1fea09b480f4425a2ae416a192c26d056a17ea16bd0070c06428215bc6db152507860f08fd481af035c2eb400d83720032115d3cf24020b5a0b6c653279e1f5209ec58d0fea235a092caf707960472080c51d0dce0654106883110561f3441388a71206070494c84f50cb604f430a87ca81ff304c0658c7c81030e9cae140558516006404082ad00aa144c0818125020a03fc0b6805f051615942b685690bd1020602a8125018602047fe9005200619a407f810302020ab41928285020a006438282b705061fec644968d195d0206137822b01fe040c0928101055a015419285130bd648041428abd020a006408980811c423de47bb8f731ee219a41c787051ed60a0c7b18c89195e168c2e49331084a22ac45988af10161f6443488b90d2a1a4c22986190ec2228a137c58f0b12427a040c2ad00aa144c2b681ed04de1cb404080530cda40b2040c08104dd1cb6156812502261cb438295bb204d1cb633480ff020604041568325012e00643828283260e56aa382c5130ada07b4336426f81fe040c0928101055a015419285130ada07b41378053205619b63ac830704cd0c96134949f2d6d09be08994068103044cb574055824a040c08980c314e25ad43eb83252d3609bc982881300aa1cb401a82710b121c14040866d0cd21e4c71887811c3e420c786840514711cb609287d7020609bc982881314e20c94b4d8113200a3fac334872d21e63fea137c1252d6a29c4192969b022611a442290050cd2160c13780331f71211608988e2864b0a2c3eb81252d6a29c408181ed03ea044c2d4846900a60c941e48813080a2a0c01a826b01021e4c3c094ef207a0ac48414325824a5ad43eb8a390516040c0f681f50b52044c4228187093a0c92422cfb912ae3f023ebc28b024a017a0d1c0f503451e862c9800a86ef0e3c051888286e700c43eb428b9de63a34732859306ee0dcc24f87a11dd20a2c40187e50fc646a44528ec7027650bca1a88f50daa05fc711828106550a2e14583cf15ad1e867468e65007e384c13688c10fc62294a378ec6807b00f4162428b8516030c7328ecd1d1a25b43d092f082a704ec0a94835946210f2406cfb1023642323f6c019012e2e5a3f4c041094e11923edc49f030e00cc3b347d78cd2046c45f47d18d2248822a1c1350a851f161d381208f6f2f8c5e88bc512822f823d4c20d01490ed62c183b48f431274766467b8db619ea0abc1f702ad119623295368f232b3c1114379a60a4a9c1ea42d18c860b42188c0971786310410480191b322944156831b1b1249dc416882b102e1ff4185831f1afa32540b2896b06ce1e443d08245048e09ac69d837902060b8c0e582850622365415b80c309aa10cc6c847a194a2384c9fa81cb1b291e4604b8bc3041200646cc9277105a1f140c48151024636423c6c24704ed15be2b7830904c9113602a844c8eef477ca84400b807e200ca1a800b0fc91d9e09d869117b515f6012857c8acf15d42b347598da6487a314c2130705051e4c58146803f007c31445cf95ee0f6a2cbcaf71de1101e0b692ce83430684203456380ca23f22a0caf70b9d))) (q (ReplayFast.packedGroup 6 0x353435c84d71aa9022e32e80751ab62ce46ac844b1ab6022c6a180751ab2357459c84d71aaa06a441788a901621fdc33989d51a9a170464183bd01a7026c1ec40b19ab602c46708d5d0c1618546af80d30b8a0c7464140b186be02c206ac17f0cb9034e03a8b391ab6022c6a181a91062225c0698511232a3562069c0751672356c0458d43298a35346ae8d5909ae35548ef9374816330cc03a808b1a86356c59c8d592e660d846af408b9ab20d5c6af83531ab601d459c8ce125d20d5461940058b82001203ac9cf0d2a13f42d880751906006465d8097172232e410992771062225c0458cbf0eda040c9448c0b016232a490784e30916499c65e860b196e1dc41a740b1812e5bf41a1408b9972025c5c88213003232ec38383810c2a122c0588ca880eb16c427e8695012e034c03a808b1ab22f846f983970c2a20ac41787fd115203546e286412d0e0b946f885c12ba6040c06f80c30d49037e33c82ba81ab025c5f0839710561ff46f9861502062bdc9e7843f0cbe0efc1e083dd02ea315471a80c301aa037c15d828505c505d604b8be1072e20c44138df325361cac6f3408b80ea025c27e85b101a62bdc125808b01622ecc271961d1aba0fe439440b19056229c04b96fd08ae4d7c945845e811713f4069808b0b62025c03a824b105e22a441588a71062225c0018af7051e02c498d8be71b96115c27189411bf217041ec83c507860c2c2bd40b182061db457b8097088a171c6e58bd105964d7c29194170e62571c11c8dc31b1a5a1c36086c502ea17041e283db075600b406c829f0af9022e03a84fd0b62034c0dd828f020602c4045428f9abe353430a848a83772bdc08281bb2aba30ca0ddd6fd0375092e3b6862923322f9a0ddc097043e1a9a045c1030376092c04b828f2dfa4534395808a851f122c10f8c488497040c31e865f01620c4c0ddc6152512316a058c4452512312203ac0750376000c873804d04d901d60588075043e06ec00184fd0d2a16c4069876d06d6025c17d824b1ab22f846ef839710520c2c6c186bf051e379c2578dc50c82227c378834b0621092e17d80b103761a5406984450852025c18584af04963702257c34b095d10a621485b085f729240dd40b18376000c0e581bb0006013405890e704d902c60588af7127a3d7a058c5b101a60bec27e809700061a5c0dd80b10cde1704294865f0b9d14a60828af714ba11041f783bf0a520ea41ed40b1820a1dc436a870715ee18f43328a5d08821cac1f783bf0b9614a42ee83a91efa42f485c80b121550bee27e80d3012e000c34b81bb24ee20bc45487710daa1c1c57b96d50ce60bec31e85c1020a297422083bf0a82172c1f785290c6a0ea47bf90bb217e42b4058c037016115060828441077e265c3b88af70dee1a7c2bd42fb8d2e5b543208dc11b8a092e26c8bd0843f2bdc6ec41bb95ee376427e837b012e1a5400c85b101a61a5c25c882f115220c43e6882d0fe21c1c3b6821f0b8a2f7419595630da21edc2718c551b8a1904338860f1ed20d2c1228d9104ee09d40c98187252606ea10fc21f09fa025c00180d31aba25f46f88af72dfa37244a084450b824534a7383db07b21bdc1d583c5270e1aea10fc51109fa034c10f80971be245344be89632b8d087e27e837b012e1a541958bdd009a1b442a3417980aa04c2069c019012e021c00c80030e3237bc04b95990d8a05d41e2830b003237dc6ad81032512315c29184fd218620c43e6837b0006034c4cd91f32cce06446c98de90e061b040bc893f1305034e57b84fd012e00645f18d8502ca356c081928918ae148c36a85b1218620ac45388310f9a20a41098aad1552000c0c3814f029a05e4069809f01b2092c39787352626087c7a5829f1b25092e861882b114e20b440b876f05fa0bec125877f0f0e233c4078b87124a4554a17417995ee1b1a069c6c5005a28d4360845501a637a20bacaf7099a0f4c0f5817902ea0eac2a0802c8e33025c00c8705ab32072c04346bb805a11c442846978436084c5f045b189fa338400c80970206344c2d892890a7e45345d296fd203116c604b80190d2e344c68a8d03128217042d84697812e5bf45d2469595ee017a2e7cd590853025c5d9872909fa00646ad876d012e2ecc1098383105e22a4418885d112e2bdc00183d90b9e165c1d983c5075635343208445085e54448a6842901e2357c28883dd251225244888c3324ce355a32ec19b1ab113f6001865d0d2a0c6c6a18103003236ac04b8bc51b52116410a96fd0396367427e8daf0c824a2462185230d2e1ac630a924e8cbb025c5e286b10cba138c6ac46b1812e58e234bc9cf19f51a566d6865d1ab91a4e168916d24f119de6058cb91936256465f466da7a637c232dcb0d1892111c62a41c592ce0712325d5c32732292a323c58f1a6d0a2e5468fe11fb1032614580c88c630a2c3c846198516223a015c28b0055180e14587428bf70a2c34b405f8516017a153c28b054d0b0614582c08bd70a2c50c45d785161d5a265c28b0995172e14588b48b530a2c2d441b1851606c22e4c28b11a1168614589a283970a2c0e543eb85160faa2b9c28b109d15b614589008ad30a2c38c454785161c8a06fc28b01bd14a614588bc80d30a2c034428f85160a3a033c28b00cd08de14582368a270a2c35d44f585161ac2274c28b12dd) (q (ReplayFast.packedGroup 6 0x85c2144089817202f410240118036004444c80892afe114a220c7690eca33fa214c7630f5a23a2078c0f103cd0e2698296e308810da62248dfc85ff141c0a8817c85f3423c7e882f920ca0da47b9818705fd0da61b48269000e05fc17c906505fe3f421b4c2f91fa2127c24642f99fa23ff41b4826910061f948d482f91ee623d409d905685f33ff42c98fd106d209a401f849f079e422c36d82f886d3415c7fe85931fa2127c09d83690f7646a43f188d31006231ca17946f0daa422c1e780690b32456c42981f723c50da67e88ffd093e23d478d87451ee50d960c3849f0a810bfea24905685f323043f188a5285e415a165c5b70bed0a8e15184f0836b01bc50281b4846308a44878c44836b1224596417d82fa06d20e9c3ed07c506c60218a808083010401f8f5c831f05c4992414ba862200a072c2b51ff5002615a80088117047420683a7082207dc331808b001a02be7d69099200240a42c4803b05f1022e006864e80df0d941c48d1280d30f3c03480190116017c720859901b2025c00c83c9009201bc2d3408b80d216641d383cf0dbe179c2ea840f01ca10140c783c90092587400c85f500ea0b1ca8b965f16d2451490789150ae627744f1406f8d5a57e436f8e5080d301bc18e859900920f24000806905860af420280dd015e01bc2f385a680df01a41af8405057a0d841618001031e0f3c1e480490b320e9c20780dd011602bc03785e106420d0c043915b13c6074c4fa834480df166402483c9000201a416182bd06be10141d380dd015e022c1e7818f081e0d840a5816f256a01bc25a915b13c6080448885f50bb20d120a5c59900920f24000806905860af420280dd0b4e02be4a295f881170f24045971f061648dc057408b8b320e9c2d9806906be0d4c2078347055a0004032814b0daa1784190822703620bac3709517058e17d4045857882970f24024806905860af406e80010f56207492595f921f602be18485a680d30124abf80af039e0d540e4834905960e9c1e784050002063c1e480490822036c8fe8231029601a4b8f830b05fd08c6a868231287a3944195881d0d66158c50342cb882202bc0e781b3031e0e9c2fa85e504d20d1416540af831e0f3c20783a7015e179413e85f506d102be05783a7081e10449e8964300921884202957f0002063c1e783c90b32052c2d992a7126e5674a96414b8bea2da44b388110296153c65c40afac8602bc1d3841127a201243108405079e0f2418b831b06320c14119815f0296570a0c7c49500020f3c1e480490b3210a41b0835f080a10ec41a843d0a0a1d3c3a087490546496c23a81f503da07ec236840f031e08042eb89e30a8510a624a800107924f3c1e780490b3255fc4c2840508765d2441a843d0a0a1d3c3a087490546104400a925b03da07ec236840f2a8a17d421485d709ca052c2a1c5a70bce0d0a273d3cf0bf112561e48eea85c30c2cb8f423181664e84310849504d9052eb5a846904d62a0a094c6550bca001c476854309ce0f3432a8a1103ee150c094874b0ba6008c1e784c505c245d44e881f5057a08c40a54543879e48fc2e685430242292a2a1c5e5000e00640fb86550126174c1e785432a5a03bc2629175124e28022a1c5e5000e024c89a8773079e0c640bf865511da00640008a8f15161e6c24e85431425173e19682e3151e2a2c86686f30745173632a8a1103ee2074a1645cb8326079c41183368b8f0dbc1b5836d1af116ee19380068b634df423d457d9c3e108c50d884687cb07dc34343318dda1a1a17ec24711be1cd417e40098236163c2e6913b0fca00241f2428783260a1c198457ba1b65c222abd4eb224515062c28271001514a636d803f10064cb43f1855d114a516227ec2330019139e04990c08993287c2dd445b830e116a257d0a30562412224bc7e30abe1e22245c0351eb1117e1f78504885f178c131442d803200047a6442994e22e921e1d3891e810f0655e9228877f2af477141e7957a079a189cabd0f690c4655e873a85f72af445142e595622efc1ee80c3252d0b8e1718a2b1fed0b8e021803f1f950a0e2f2828285973ff482b8fd109922894865428f929a283a130c3cf031d092e20e8239a37a3ed2108c355005106ee4af95448353139c43e87bf0f324614792419b8e1e125c26041758022006c51b40df807e4434121408b80ea000c1a282a704e5000e0018d430636022a001c0df1766356439480df176601d459c8d590422022c00186c502ea45340cd8d4d07f20ef40fd91ed1ab606a46af87711292542421085c1136d06a628a96851aad066e3b780751672037c5d9808b01ee5c1418f8c8282eb022c03a8b390896111c6ad8d4d0ca65c22081d3050019037e190808a81ab1784a05408b8116350c06a8319176502c6206811c811735640cd80751672022c6ae80030162022c03a831d218620c442e87b1105a23646418d5d0ed2198c59c8003229a144426b8d5523ea1ae46a680f713524d2403880c301be0ab402c841b07ba10b421587350c920ecca1b923707b2211c13085c111721b742ab903281bf01d459c90c310621ec4001808b1aba135c6aa86b91a9a4d240618769135201c407b914d10ba338490e8c3301be07dc42940dfa3ea022c03a8b3900061ae41ed83d91a9a0ea41d980f7131a10bc6ab863d0a2a4dfc6af40b1888e) (ReplayFast.packedGroup 6 0x3454130c3a70fe5083e18a8baa828f0474069c0590002166c201810d087a10ec28281ed03f604243a7863d0cae584c1d383ab005a496c0a3830d04c20e6400680d30969051e2d3860b2a12170404388cd06ae1162093c353028e0d84093414780b223ec1d3844b041e0f7420a8ca1182214ac0a38cc8841f112c02c88fb0cc60e9c2778ca118220504664816906c233520b4d5412b7e4a6a0a3c3a713d210540618537178233520a0c52b07f5049e02c88fb024e0f7458b8b03041a198c27783ed163a2c5c5818b252536123c4434127962e016447d8b03074e27a420a80c30a6e14ac5928bc11639047e1f68ea081ab035408f852b18ea31ec0938b130896241463e83ed2e920ef42688c76824f31d463d811309be1d4208fcc7b0a22047c8a68c70823f035429880d5023e14ac63a411f805231ec640931b11261f2408f8b13135e26cc093833f18de1ba4970849f2365049e10785111099047e06a802918f6083c288811300321d4463e922d11261f242958c7502a2213206ac11f01aa1d44093853718e9049e26f8c7a81ab035463d85f918f903560a08c75023e31e40148c7b041e1444317814718e21dbc1c1914d1062137406a8126828f0d5c08f41418a6e047e63c802918f626c4640853d0ec21b9c0a08c77028e047c0b48ab8823f00a46408147028231dc63d89b1023e05a6225890518fa15c426b8116823f0f740a38c7b0ec2083c2888553112a1ebc0b4811f276203d4639843f18d505a61ee80c30a2231ec10787610aa6226c419954118e227a430581df2be5051e0a08c7718f613643a8414198f6083c28881411626006463e8c7b074e2bdc1ed85970b8231ccade8641202105060a080f501ee31acb7e8c72828331ec0a0931b232a24140a38c7c8283065463d820f135e26cc4488895113621fc3d7967b253611541ee911118da0dbc1df83e9171205040b483e318e624141f093b12372031c85b402b8056073c0ba443384d213f2133c097000205bc046805d044508861848d7e805700ac6d4821d06920d8c18e8309064236246dd8ca11afe36e437486a128321adc0ba85110906239c8f588d9227a001436e402b8a7208740e881f5005629f20ddc775044105d613381bb012e0004025821d02ea18b41b18309036605fc19088790d56118420a83cf0866427c2c285f51fae19ec82e443387960f3c25082f91faa42642a784328943026c04b85f505f2128429d9749001a1a6a230c21d02ea012c04b80010c5a21e4355826706c606cc202846089431b6c3364461acd60f9c31b84b705f1099e0dd81b304ce17d485083cf09f1099e1af80970002012c10e81750c5a0c240bf8fd901b605bc0168223026a1aac82f846104ce40bc2fa8931200d118623081b302fe401c20b80de8377025c000804b043a05d40dd862c8097024c02580930ce905d604b800102e9063e0d2818e89171ecc2a082b1056a3e7a22ec3f1083110ce252870f00f1105e2579006876312842af807286ff026c2a1429d8e020a720d1c44b034505b62f2816c861b0c3437f40438d92159a00fc0430915007600e801e83570b8c52d4025804a06aa064c62701910dee01984c685930dfc32742a186f612e2105c5ab0e99065e1f686fe83070fb477a8abf21aa1be422e83b105d6105420b80eb2cc1045e6698183032e082c08b416782ce4c6c0ed88211125082e0cb8cdb0306305410582a119ae00645918c7f01964ec421942a1832e336c0c18c15041631fc3b08ad9041e173430a8501088a089465886d315ee04148be82a11916030c1648f45192e267c666420b86a6065c0c18117994a175c0c1819715b2336c60a81170bc633320cbc34b0bee335c0c18c15041632f4290819718fe49a4591809702bd065e0c18c15041632f429085f719ae065c5919195113620cc1ad90c31949065e1058cbd012e065a105c183182a325c2fb8cd7041e274c29b8605194a430c30088311646209c1d3854d0c1e32c422286410415183e29b91e48a9b060c60a8ccd0a9a0d749dc80c307ba105a302cc9706c231fc2fb8cd7030630544e9877505f21404222822519621b4c57b9013191645f466680c30cc118062fb8cd70bf3112c17c45f786c200645918183182a31fc065930b19624d243d7882f21860d5c65241838bee060c66b45f7843e140417c443399620f963bd83e48417025c652866f02be170427d41838f8a0d54652836319b632f4669851f00322c8c4e9914d09be111c5cc84b50d7232c2093c7cd00322c8c6698447196218bc1b5821913a6065448181272a06079c061818308662e6435c84b4822f06543b78019164608645e0914d0852082c2238117093e32c44998cbd028e33122f1ccd300322c8c8a684471962194c1f69225087607d41de84b5298e3f0c55345d799ae336c6528c1519a62b64b998b23012e4534a6384450b2e32c2213c8972636209c3e682092cce065494d8183084e079a2e6c20f0a46185435887312e6d05e60bc812c8a5b1b1429645b781960aea2bccfa91e9e3ebc7d38fb3099e1614a5890f91c3d15ce059964287cb194c1f291068a87179c1ed45419f6e0abc82844f18c02181413644958a4a4e72246c9490a6e5c02244c5d314ad11b63b882890841114e229803f00763e22229cf9300723ef2143c0391f19042e8b5881b050d02f619f810a8173))))) (q (q (q (ReplayFast.packedGroup 6 0x10341d387cf040202ba051c0190002067a021c025060e019400c808b05f204741d383ab081a009413d85e512f6100c208859b0002028c12c8257087e0a4448a8201142e47fc0218413053e54f2051d46b0c3e08049c384071485022e317806480df134c1b4406585f2009418f81cb063a047403283a70d960ef40a34065804a0c7418f85a70239018617189ff05e21ce453c83a30b7220dc09995510b69009601282f880b32c0c58f8523164900960e5811d004a0f240fb83a7081a034c144402581160d5408680252ba6055a012c08b023a1044206810d0c5e1c2c312840300ca072c02c8061024a0092030c065039601649de811d074e04340458411081a00041d5840300de01840518267103212d2051c11d074e0434317808b082210342018065039601644bd92a326e2548c3318007065606d41819305014615e2037c65301610186086808b00ca072c02c811d00020e9c1d5840308221034317862512f60034951930500c22904267806f014604961a482a480c3001c030862c821b022c03281cb00b204742cd800108060d8c31d96612c2647ec1d383ab0822103405884ef0a3200349578a40816304341dc408b823a103420183a708220194058862f024a193c800909920fe114c2c4808b260a057c83981570846045c37f8ca909ba32b2045c1cb0c5e022a0afc663260a1e3c8398f75140a470a092c0b10c5e01940e58059023a103420183a70822003498281250f1e5b3452084cf003614fcb2080a2824b01940e58059001a0474058862f081a100c1d3931106ce4a141008a41137650a2058c0650396016408e840d074e02c42778507068a00341c982cb0ada59840f786a30a4a2902058c1cb023a103420183a70dfe00342fa869a80cb0abc05881cb00b20474000897b241a10441d5840d024a492c8ba81f503da019490b8982824b0abc092920d023a072c02c84110806189420683ab074e19540ab937112f602c42cd89070a1a057c045836704020a7c30f861308e601b20afd20d036607440f6821d220a1324178815f1e92133c52087390b720d4408d8f57094a1f42209d24b03ea07b40e88982824b0474206811d074e04949e780b1000e0234049818d055e19540e5805900021aac3178157242e022c2fa89670cda15441b38563122d0abe0e5811d080610fc1d3840d051317d41a240a3929e104c0518ffb1ff215f47f5412d896259ac03a40a3929e0abc0968a9d023a0be41578031081a100c821903d0146118482283c92076108c02b844d0f3a218413580cf08a2113c80e86630a42473414485fa88c309c42a78b1e88b311248dc42fb8cce1c2417d438984e6097e12f8065071102c618d84590ef60c6431781f7244604742088355062e0c140039357001a02c222cc11d081a0e9c18c81cb05f204742d385f5068a0ef4069428983960e9c00083450512034c1e4950887f70e9c6f340b1800e006498380b105f2193c53a87a281ff0fec5cb80ff2b510fee66880ff19761374190811682570e9c0a040ff8256328c1a980fe825703fc0918cd9025633441fd84ef00b20e9c47d81411826332c440843d8f9a209ca81929b0877030c3a943fb81fe0fec1af8c1287f7048c66c895919a103fe091818f02562c846688cd901fe059c43c8c1282cf148c0b340ff87f633440918cd902562c8427783a70282332c43c8c1301fe540c3e3887f2cf611542564427891a0fee1d3811c825704ac6518353031e04ac6518225012e001c0e5817887c3053c8aa88be825733443f684e3022e0f84661809719a2430c41895ab0b2e32bc66881cb012e001c1b587ed13720e9c095848d18263364acb842719950f863f684d919a10a36106851705190f66b618f76873314448a6437f8c624eaa08ec1cb02390da64be809711121d541b48dcc86df27c463384d118bd0c560448418861b19a417c42ef8756010cb3a420fa88a0f620e5c1cb15ee58aa0e5caf70032017c0e589cf0bf5072e00c8af700be1c8438e85eb0dbe15a20c7c1cb1756063c68e84d91a4d035e06b8ada8397349c0c78d1d0642135c696418f831e072c693418f874e349c0c781cb9a2a0bbc10783211755063ea54820f175634bc0e585110a46147c28a80291a2a063c69142ef89ba34b20e5c20f1756072c18c8cfe841f349c177830d041e349c362831b062a179c2ee8cff0396087c63e817f166201ec00383631a5e168492943158e7a1d04136430d9a4e0c3426f8d14861b1b1437186c52a1234bc693820f0e7a1de42978cff1a4614540e5420f8052083c697830d19fe349c29181ca861b05fc18d8990841f00a4186820f1a4e137c68a852d1a46145c0e5430d9a4e0bbe2718d2c841f0d5c67f41cb8396347426c8bab012e2cc41078cf302d6134468a84d71a5a086c3b78383229a20b44148509102e45ac1d3837f18fa09cc17e8ce8839726f40e58d2d1322137404b81711a2a453428483bd05de49fa0e5c6c50396345426f8bab012e4dd4284914c839726f48a6830d0bba15ec284809703950c3627d8509077a3b120e5cbab09be34544c8821b0ede26f41c1914d1062072c1868d2e83971b144a4877103965424136865921b61422186cbab06d60c3457b89bd02560e9c2cb80292b2e34242138d22861b2cc428497092c120c32107c4d709b2083c696430d98fa2eac003807b09be) (q (ReplayFast.packedGroup 6 0xd2402b834b1be5015e62a8b611b52004c383954110561ff41a38d130c2a18242db8de7050a1c0c0d7898280872d849bc8d128027004c6f080af0115004e0578df5008637dc02b8be301760d4c0098c57008637dc6f7852300ae2f8c0578df51b5655048a68831015601946f4405782fe02bcacc4043815e016c1ab8dab1bea004c62b87a9106221740218b63137e015c6f78065229a37a426b85110dee37840b881d3270e028c6e380a701ee01d404383c50d75016e06080ff00862f8c02d83571b5502be0578dab019e032405780be819302bc6d58def00862d8c0098c5702ce03ea060c31f018102ee0098c57031e010c5b18def02ce02ec0648dab0f9220ac4d640c1863a5662045cdf509ae37ba032cdef112e010c0098c57051a145c0ca80cd0689004e17c8def0116010c1a280d31b5601945f180c1021614cc0098de91a2a0d346c983210219019606980431b56016c03280fe817f034c6d5401380862d8c2998de90dce0ab41a282190a2226fc05d821d1b56466498988310c16209c0e38013017e10641ee93b9022102fe1568401033210fcb208fb48027004c011810908ba4a3405f81d70752144c151410b839e030207ec2191429030606083551b5503066f7876f00862d8c1b180c101fa042c6f48dc72b0a03dc4bf40c186c637dc6f78043068a03041908de9021a04461a48d92821b14546fa804316c606740668831135903066f7810b064203046fa410b86c637bc3b7804316c626fc07e8de92b0a030c4af83eb25ba043c00140fd9bee010c5b1821927ee226c419919881a7034c18f80ff00862d8c1938be300f616ec1a2830f1b0a09cc001825f14a503ee1a98d1481a756641a980ba819f0d5c6fb40af80860c845f1805b015d023e0b883f880af37d40218345011e37bc26b805707c63782066c82709ae37841de83e32ebe0f7422a84f2811f010c1b18c5716c60d5c6d58def0ede14442988de9032a1cdc04740bb81760d5462b40bb9bde153c0c78def064e37d405d80c980862d8c6f785811bd2030605584d71bc102ee3e3887f00860d141938df509ae37841de8e3b01560f8c22a86511bd102c60b397508157010c0e98344810f021c0218b630126551462b8523243a37dc68a863901d61072053c04316c6074c6e380f707ba10ac1d980a701260f4a053c171099a1d1c1fa89bf0d7602341e940a3a3ea05c44df83ab075226341758c57270e1aec29182ef078a37dc1f98074810f1dbc6f74057937e135c6f0817123ea49fc8df8145086e1d1c02b40758a6247d456881f30dee133439f874f00af03243934043814e010c0518df6808736ac03a8113012e2f8c15680871bd21d8c109838310621f34413882b114e015c37387630426065428e81691782010c1f081be81470d8403ac08700e9027e026872a810f025c04f808680eb025c4df821f0e0a37a462b81951b56063c03a809717c6084c1b88aa91bee0b5c1c081690a3a03344188829261e1f348b582b3037e4cc40a6837702c603ec0f3409f81462bdcb17809e814701d408f8dc701fa193404b80a71b56028c68a8e9901fe37bcacc830b148a091c6c240a3812e2f8c0538dab042601d408f8dc7015614c46fb83811052028cacc40af863e03fa055c0a71b5601d408f8dc701fa42949428c571bde364c861810b1051029e11281cb15ee05e44e78d14813f42943998dc7013e36ac04b8be318ae082403a8def2b321dbc6d583831052028e18f830b22d603fc4d38d84813f429462b87331b8e01d41ab8df706a60cfc0c785a51b2502560bc818e811f0d8468a406582fe0c7cacc405b96c601ec10b8def218620b441887f10f62019402d408b86c637da032cb6300f605fcacc80872e120fe4ab196fd2cba361400180050f19016e5b18dc7068a46e202bc35f18ad0086010806906be0d8416182bd00ae198c2a582ad2cd60b8c5308b5500b6090cada87e120ce20048354057808a001c03482ad01ba05fc57b80010a96023420a82f9005a12c42fa8135068a29848ee83ed0402419a010c40901ce0b0c034854b06be0d4c15e82ad05f201940108057058e022c0d89457200a3fac09e8ffa80af0be40f893050362515c7ad8feb1ff63fe41d080ab00ae20da010c021079a289a010c38b05f2152c0d894571eb640147f590071ff63f9c46e8fed045e02ac09e911d00a620dc17b870d0e12029c3bf88432902112472495651612058412480210d1a1f62032c2c300d2152c15e82ad1fee41ac81c906300ca412c45d80ab04861f7487b8843052652041638449084641841e693051eda3e04810408b8b661312032c06905c5016e15690051fd624847fb404382d259ec276930e804b009418e8043011e0474208805b00ca1894206870b0182022ca91801900020bbc2d3408f88060472045c31f0049016e02d867d00ca189415283490085016e08e867d00860d8c0d9802500ca179400c82690c16100c045808f063a0c5c4bd81a105f21894208840d25461c2c1d3910524960d2413d828505523d240da809f0bea19b416f80a510561ff415d82b9012a3dec84e805b06a102562c982410fca1e9406786db0e21023e20181112491022e03290c70049010e0328633004a0c5c08e808b0806019400c84110b36000401285e50cc609a44bd937100860a0c9e5808f012a16fc05185fd0176) (ReplayFast.packedGroup 6 0x25c04a809f065601541a5804d0e0e0bc40128af7003202d41808547020a01a4728854b05c659aca86811301f6038c99b40fb804a40140e3906a81c7038c02b80fb1fed038e821903701c6412202bc2b100ae1512089cfc71f723f5c1588a60820b009457b96db0e7229042dc85b501c71a444789550816b2bdc0068ae9015a01a434884850fd20fda04fc69d01ce1a7436a805515ee0c2c04f80691fde0b8c1e990d915d21214aad80ac813f1a7402a830b012a2bdc00690d903aa10142078a41013e0d9c9428ec50401027e18590d903aa103c0128776812b1a740738af7044a457404f81e90b52015404a89e3081e1214b0e84e905f200940bc859128ae486a04fc69d012a2bdc8ae822500aa2bdc4f68a41001a103c1bc40958a22027c05a869d01b20d6c04a8af7044a0094b0e81e902f213a40148d210a36344c1d381bb082902d63ba8025069d027e57b8225004a05e405a809f0d3a039c29f40b58d3a039c205409f812a089457b961d03d204c434e80e701c627cc5af90a8812b2bdc112809f25862bdc112869d004a006407380950d3a039c57b8225004a02d40bc8028816b0be42228af7044a009429181791a19027e57b8225004a00641ad8095044a2bdc961869d05f2038c222835b044a009457b81e9026205e44f38029013e42a428b8d0508d61a2204fc2f900324064290802880ab1a7407381d105f2006407f869d013e46440e5805515ee07a405a8405074e103c568920f02a25ba47e940b5813e015457b8097009a02d419582f10356393c7ad8fb901f7401c05bc4871fe902d60128af70ee20d3c05a842104da1b14361820e816b009438f80b4813f1a7407380d9004a2bdc082809f01aa102420782ed0dfe5ad451c8469232e044a04fc0fb0d3a015404f804d033259ac65c8cb71816145c05b40fb80aa1a740268a5d080a52a202ac0970d3a039c0a0801901fe030c01282f919aa305c6408ca7088a01541ae8cb3199e5a140d083bd01f5050634e80e7012e07045be87070322193c08e8511003203fc34e80c305f21af40a091910a46076c1428a428283009400c8183075e05020e0c225139e07020d0c0250255064634e802505f22bdc00c819101660684112915d139e4804b208a5d0399068634e80e70342006407f82f90d3a030c0c88285012e2df40ed84450cd2075a0d0c01901fe0be434e80c303220a1404b8b7d03b61114059875f004a06846038c7119323d1402a82ed07da327a0d0c69d0186430c41581dd0341076e3838ca118f6047c221838083231a74073819103a308940e0c01901fe0be40e08445004a2bdcb0e81e902f213a463941c195ee0894012817918f50646383869d0186025c5be81d1194230441c088310f9a52140e08c95032206546648703068e260a0e8c69d0e0e006407f82f901ce111406181db148607420edc59700321a7407f82f901ce111457b809703ae0d0c2e0930683af025c5be801901fe06842ce89cb0b2e32620eacaf707a907466558c0919662f0464c411d823a333c29a8cc8839b05e4ade41cb803203fc17c8097171e11145ca412586da04920e3ce3910821efc97a8269004a417409d8f1b02fe001c0dfc1871ef106f61d3801282e70d840b941b5832a363a0b9c0250ee60d8c00c817305f2103c9e885370e0e06d42f285db037a3c5c95391070d0a0b8c216868b1fde050c242846515d106f60da85e506c600641bf406b804a1a1489a806a836b588c0b9c025003200040b9912e816b105405a841e8353156c71440e188aa03820d2c3a70d99068600c82f9012e56f42cb9568833f427c850870f2131044e08980530ba20e74a50419d8cd24f120ccc40514b9058e3b9834e82c30ab47da8a8f1516433415484a70b9d057e01292c8802f005c30a879482af00943414147834a078482781eb2601050e65c8ca9088e2c6a037c34516b2000403784e115ce05f209ec16102c61e2a092c19303cd047e63d861519a9047627595830a6a145c60b41119b0637144d38cb8821b11e4145410ba00a428c84f85291fad04264798e050d5d03ee22b81cd09be1d72069d38f2921033e3b684411a0103360a181fe81931e04a1140c18b1e090a05fc0a126ce54e205dc187035102be4be831d096902ae0128fb4814f007c12140a38dee207a045c36f065d021e10b821b165d01d6b608fb880cb2a2c0c386fc80b7085c1068b10808301047dd4057a25a090a021c04306c6016a021c05b00ae3644009831b1b522d846f989ad10621ec41908be10086076c0ce8de700ca14cc012831f00ea262465c40658eda030cb41807b063e32e2021c0571b2237cc18d805b0dd236a45b089ad1052206c19b828500260d7c68980430c2a000c1ca806480eb06f41994065a492371202dcc5500ae364418d8da900262d8493c88291036016c6f99317050a085c03a80650a7901d618d8da916c2015c6c8801300b60d9c1568c5524f220a440d8df3262e0a149fc882b114e064c10b86d5063e0c2c19089c300ca32e46c18be11bce08044cd807b05ce25dc0a794331ec10196414916b10621ec44168817063e0c2c1908cb91b062f840b2807b05fa11644d5405b863636a400980571b222d8462a81930eda00041b08d1313421cdc5df85111b8a016cb80860b08da1ffc32f800280b7004c37281d511d64e5400140578636))) (q (ReplayFast.packedGroup 6 0x55c2f082df004a0f4c19580670242174c00e8173053e0d9c354806b1ed205ec3a0800f03e606bc1ba406782ae0b7c09085e1003a0be40af80250cc603b402580db01d2007c19581f707a6186c0e781c303920d241f591bd00ce0bdc32a966b03c60b2a16fc06902ad0b0e5748485015a45948b3944885731b6c2aa41b983721c3c38b4295979200ac62242919b72368c02a428f84d22c2a141c6d705f5041e38784a5020d04f61df83e9274e04f43f541b78c8603d43b582192a1e216c29181b684ab17c40508031010642dc3c990f70fb20ba414a424184825c0205fc523232a224c45387c91122206c44d844b0ec20db4a0b93f9032649743749161018a1c543488aaf011602fc1f440f38a2e4b7a05fc0f3017d093653181a6849300944fd40cf8cc6033a0ecc56503b108e6012881c84630094566421d804a1762103c025124507d6a14935683b315d41874175857a0c02083c58f2232125c949406f80960874190881902ea55141af92b50c56009443c85330a26292c21c954b219a2a2c37e86db06ca0dec7ff404b8642009410e8309063a01bc2e9801d103a0be40ba804b03ea0f3c1e4806906be20641248349020e076424083850c9507661b188790596050c0ec875502f107d617c801d004a04847f781cf06920d7c20c8239059501be0fa831d076e39440ba806f1fde0be443c81cf004a0d7c38d82c280df0f3c1e48599256a0be414892bb00dd07d618e8309043a0a3c0fa83cf0b32583456f41f5843a0c24147938f1fde0be4ab88288808308bc020416d8a2e49a2020c229008208c20b0c183089636a2031c0631fa9035e1d588ac81974f3c133408b86e203d4189401d82da4c2c16f80d702da05fc012824d0ca6007404580930572008c0658683079e0f34ba481210a960fbc5258161081205d2065c16d0632035c01280cb23da08ac0fa85d91305032e04583cd02ad022e04582830241022e0b692b523da0ccc012824d02da035c5258179256a09541ee83190ca63fbc1ef82070116032c86b833906861604968929a86873c7c6f54339931e36a2103d54500960fc40b740d782ae0d0c06b8025259205b4329801d06c215bc10340d78bb605b495a80d6840f194c00e8343067222b415c8121004a0ab41af9107040e11d4100853d13c6293a1a1c339004a4b240ab812106c20d7c010888c86730a0c1e78156850705b495a833323d905b60ab85e5004a09341f2832b02da0484ab1897c82db1794012824d07ca0cac1e4806923da05b40fd8ba305050cce1e481568507176c193830f07de20920f1c1b307ce152c52c8fb5082e28e409a81cf1fde0ec40f18fd2801f17940f985d905060d9c29e95c30402003c19c881084970ab412541b18b8e05e4045875503623a7c19e83331b36134c6ca433d9c1e134c70043338dd24c5c24a881b093e583a0d8c0791bbe37146c88d8301ee1ba40b585ca813f3d241b3832d0c9605e486686fd1516046c24f918d1f45018e03182f88083085c04f401f8362007c020405785c63fdc02b903885ff59ac56242dd807e015a000c00105b9051e00081468033006417f41438032050a037c01900dd021e00c808680b7006402d40438032010a02cc01900b10cbe0008426838b00640e242ef80020bba093c019024d0c9e0008488861f000422f4307803215ca05ec019017908c600c8230860300644c242f78032299a176c0190cd90bae00c865a85cf006456342238002088a06bc00101ad0b7e00086b8805f006401742db80021a0202ec01900b90b5e000885e859700644b3427f803209fa161c01909c90b0600c85628577000457342b9800226020bec01902f90ace00c891c855f000426542a980020b6a00ac01900290a96000850e854700042ca429f80324f42149c01905bd07be00c81ee8523000456d428d80321b62145c0190d350a2600c83448507000431142738002215a133c01909dd096600086ac84af000491a4237803208da124c00123f909060008948845f0064487422780321422112c00105d506b600081ac843f000486d420f8032573a106c00121a1082600c93aa83ff00645ac41f780023caa0b7c00102dd03be00c80ee83e7006411341f180322bd20f6c01915f907ae00c8b34805b000401641e980322c4a0f2c0191629078600c8b0283bb006458b41db80322cba0ebc01915dd075600c8b2883a3006459941cd80322d1a0e5c0191679071e00c8b068383006459341bb80322d120d3c019167d068600c8b3683330064580419180322c6a0c1c019169505e600c8888828300645a8413180322c7a096c0191675041600c8b428207006457d40e780322bfa071c0191649036600c8b10816b0064575409f80322c3a04bc01916ed025600c8b4081230064578407780322d3202fc019169d015600c8b52809b006457c40018002006610f8af700be025c04a809f06561a7457b801901ce01343be961d03d201542d682a713060b04048830280ab1a7403b840f00aa02d408181d4816b1a7404a8097013e0cac02680e700ee103c57b81e92c3a0d9c00c8e5129f60cf40d3897280ef2bdc34e8095012e027c195804d03d25874073836701b20bc402a8025003204140348e51082a02d403b94fb07fe0cf43a48973260a079205ac097012a027c34e805506560bc40828069058e04b2026c69d01ce) (q (ReplayFast.packedGroup 6 0x22e225876b24ce225445487af1122206c8b5889b032a145c10c83710c8603d404582d1233e068c0c29319284e530402885a30142031c2c1813d04a908760c781c10896339a106cf4f004a00cc7bd8867020e10047b841079eae3dd47ad81071e9d032e7bd8f57222a3db2007c00f01950066007801880b7003c02d4207801e2382009c00f0025010e007804281ff003c07f418f801e063a102c00f0f6d080600782e683ff003c13f41fd801e0e1a0bec00f02f907de00782a083df003c0f741f3801e0a320f6c00f0515078e0078288839b003c13341c9801e089a0e2c00f1ca1070e0078ac2837f003c7ce41bd801e2ff20d8c00f277d06be00781fe835b003c2f4419f801e1df20bdc00f03d905e600781cc82ef003c6a34175801e2ee20b9c00f1b4105ae0078d5082c7003c6b14141801e050206cc00f01b1057e0078c4682b3003c6de4157801e36da0a1c00f1b1504a60078d72812f003c04b4095801e0252090c00f1a7904460078d6c821b003c61d410b801e29ca07dc00f14ed03ae0078a2081d3003c50e40db801e2f2a06bc00f1b6503360078dbe8193003c6ba40ab801e35aa04fc647293a17bc83140899f5e00940198583010a3ecc438849f1f1a00fc7d1813b285e234c46a91a90fce0564401817f09ee0032042cfaf1e9e3e341b28fb28093003c20783a700920be42fa82888093012420780888093103c00782f9009200940198587074e101421f85f50026018c042900305ba05d48224089804a00cc02e819e810b0094036c669006501ae7bd870f1ee90176007840f05f217d433481bc8067008c7eb839d01f50076011906b200a00748c78e4e804701ac00e900500ba5b6c84f8fd71ef200cc46087e523521e5c792808500464612035c01d037e3f5a02ecfd7003a3de40c3800f00ba426c7eb90a3144a16642e0801d1ef200cc30b902d093e09f447086d506422a4c84a840109521bfc3db405d801e3f5c8518a250b3200747bc84a50f42185c17c8269205a153c8f183a70085008e24c86fb101900767eb8023000e017484f801d079641dc13484f7200a40b401f806b11825724269846e80d73f5c0119005007e13dc816800700ba427c00e83cb20ee09a482e88c12b9224c406487dc803b3f5c011906b093a007202ec269079e4014ac9906a8047008c0bf8fd7200a41ac24e878520b9008e00783cf213e026c17c83212146042c36d800d13760e240ff401d800e09a41cf400f82ae01b417c800f004a176c2e985e101ae05fc3e2831900460c9c11c842500ba0f241e79399003a1f4c04f401d8bb6008c2168327004a017420080d706320be400783c900da010411c8425079e1f149cc85d302fe00742f08309013e0a7410e8249050a17cc3ad81b080bb008c1938239084a1f14036800f004a2672011c0d7003a003c012857500460f3c046818b0126063420c82a3011204a402e4023819a15d406b85db01560f2415d83190bc20be400e802323d60a42011c0250156176c2e9802301ae01ac8d780db0d32003c1e487c5019a0e142f0864b058a0a1418c857505760be400e81790eaa0cf403680410ec60c241a381b081b708942858401054903362ba80d7004601ac2ed80ab07920aec03683190f8a178417c801d02be0a4c17583df2a8205e43aa882d1052377c40b916b061204446c1800327ea19541228ade8157008c03585750d16035c18c87c50bc2174c2ed806d05f2007400780250832107c1e9820707ba0ecc157854b212e0a4c17582ed07be55040bc8755105a20c44148ddf154a2a846e28873102e217440d86b501ee0eec218865503fa19243228309050a15846c19317101e4e340b580cd0985008e2ba80d70bb6003c01280db0046106c20c851107920aec05580e90f8a178452540e9801e00941c240ab8f8a0be400e82cb003a035c17c87c506320a4c2f082ed0ed201b417581790eaa1cdc0ca83fa8047036c2ba80d706321f142e985db003a003c01294cb00461dcc16b8511080202ac7f781c48047035c00e83ff0046532c18c87c50bb601b400780250a7a080420f848b0792071415d810c81b70074007802501b6532c16240db8f8a01b4007802508360d8429e40d78f8a057c00380d702be036c2f082f9001e009419582f11e92019486686fd070a2a2c0f890e902363e8a06bc5e101ae570a06dc0d70bc2176c007877b0462036c1e4833f066258b421680ab1509036e01287c506ae1dec2ed806d001e107c103820d0661035e1a9806d03e6057c2f083610f8a001c012832b003a003c162834701ae036c0bb817b0b4e1aa206dc239003a003c01283030c060b041eb820501b6106ca659489275a06b206dc06d0a7a13fc4eb406d82ae012c03683c90bc2057c1aa856a80db01b401281570bc2003c20c801d083e14cca65824f06be2b02036c04b02ad01ae012816280cf00ec01f8f8680bb017430c400f82ae003c0af8631000e012c0108208801f1f140078355001e0d4c007823104721bd40af801d05f200940ab831900ce050c21a85d3053e0b2c13191672d69019e0ab80691fdd003e00782df02420f4c0bf801d05f2057c7f78309028643645748485015a0b0ca248f56801f057c0ab85e105be0f4c1958067024200740b98239001e0ab406e80eb057a0b6c0368e370d9e11c429e820105fd003e11c821d02be) (ReplayFast.packedGroup 6 0xacc4138065010a0eb2070c0bd012202ec02680bf016a03840cc802502d210ec5e040e7817a039c070819881cf05ec04880bf0176013405a80e702025502073c0bf012202ec02680e716fa0394350842881cb02ec02680bf016a145c08140bd801602f2070c00b06c2075a05dc0bb01c205ec012810302fa0fb409581f109ba0acc03280e681c3040c1b08199017e02d44ac8353012102fe005835f03ad02f61a981d68177002c0eb40b7816e053455940b981da561205bd19511261f2410c80bf029e47c2059c89b10660e0a056c5c30c7e52fa051c5ed0dce1bac893408587ba038203cc3bd04ba00041e94075ae12051432c821e80cb0fe40fd928280c3037422e405daa8220cc3b6836b0a3a4c3c14180b880af0e9c100404581ba0c5200cc2f9001600640c7402f801601b40c7402780320be200dc00b031d00660369068802b1c3c01f814b0abe191a008c01903c5002e01280111fde002c008840f0be9004600580330022015c00a80e5081e0be41d380a30026288c30a854f00f10056013801b002228e483486ef15e60052013c02700360e6c13483fd0bce0044377803300ae0be41e9802f0c2a06f425983bd035e00440be84e302ba02ec5ad402f82120ef40f7402780660ab40088057004e03fc30a80e30bf2047a013c011000e0e6c005803300ae009c03a84172d6a121c0c380a30962102417c817d0dfe02b2013c01100360e6c003802700160b8c05984bf005a00bc15686d504da095cacf868b23aa2ba2017c01b0022001c013800b055a015c0fe802d2a1a282ca7d84bf000e0d2419f80bd053e0cac03282a723f21aa2016c4f10389005600582ad0066004402b80a3010a12c4256801508120be41e9817d087e0ef4a7d85750b61009e11a8b488037002c01980110b82017400d802704d20034003913300c24502013c2e3074a20e43c183c70db6009a00dc0111fee3f2c83683651eda001c1348528802f0c34009401180160ab400b80450316063427a80ef039e0394b35800b002e0ab4022818b031a13d407780e505c6073c012803302fe00447fb8fcb0b1e12c4836801b20a500461568017031a062c0058045002213d4016813501de073c0d98025006605fc1cd858d05c60e8c420883d0f7e22940aa8fb91fa63f640cd8fc8802f002c09e802f055a002c0128033256a19d414f96b5082e28e47f780172d3605fc18480b7280a11a42d9827d04c902de0bf8269046611a48b28bf1016d005e2e0801700c210ca017c00b0cea0ab4183912b02fe002c33a82ad060e2d247f780b3005e0a7c1908309063a07148a094fb2a1a4e3c19682f9039a2ba405682c3231a3d5a072c3cf009102662c581b88037004c30a876680170094005832100160c6408980e5151e04bc866849b001605fc0198099055a012c1b3832d1516463400d40e580160c647da800b01320ab407281130b32012c1b3833b09460c740d6411380664f8c005817f219a2a2c1c2801b28de04ec04488d300721ef2072c19f01331c1c0128033219a162c04c8a8f01ca1b6caa583cf0dfa006c3ed8a8a81cb015c0128033219a162c0bf870715160e142ac88d3003646a409d87671e360a1a04cc0250066433424d812f0b160e8c41e88a50e0e535400d40278aaa1854013408580ae3fbcab880a28017002c54790cd0936021401980990dfa4d6c41e88a501ca0ad42608fa281cb3fd40058a8f0066433404280990dfa4d6c41e88a509361634a6a4099a19a001c3778269004e552a042c00b151e04bc0198615219a126c1d288390f06021400386ef04d20ae4aa5408580162a3c01990cd0dfa2a2c243801a80cb09f430e809905b210ba00dcff5056a3e8a005c2ad01ca3ed4019800b00360be4aa586690dfa0194134811302360214545411382f60e9c00984e10afd019617c8033055a3ed4072800b0036552c33486fd01fe133c08d806502f5006e2cc827d0792081c11581bf04da4e8400d82e08017015c01980e505f21bf409190cd0b16044c15a8f9704d62a2c1c280650015048e01983c92796552c006866901fd044e7f38f8d05f23ed401982ad04563fe41018ffb080219fc38781ee81cb00cc00383cf079613dc134954b05f2044c0728467058e068c15a8ff902463f9a0d1cfa71f2e048e1288e4a81cb03947d4411385f2044c15a8fa71f2e11fc725411385f23e347fc82031fcd028e5f386150025015e1a580a300ae0094156813d12323ed2051c057004a068c01282ad00ae0d2c9a98057004a0ab41b18123002a028c01982e32d32204420b80730d161a3c23d82048147015c1568363024659ac00a8025006612cc08982e32d32204420b83a500e620dc2ae868b0d1e1e0410281b508fa028c104411380ae0ab41b181232cd6005401280330e0e0b8cb4c8811082e044c1d28073107a1a2c34788a50ab2081423e80a3041207ccb5a42059ffe0ac482041f3830e1b6c1de8204836b5ad4a1b881283470d2c125413d80d2012202bc13d081e14dc17c80571fde078a02bc13d018614c429b82f90a220094019836300ae07cc009866b06ae0d2c0b09657036a34ca02bc13d081e00940d180330e0e0ab41a594e50786015c2538416834700cc1568fb905620d2c1e18fc6827b14dc0128fb505f20d8c156834b0786078c00c8a8a814320a440d88310f622214aa1825525a9)))) (q (q (ReplayFast.packedGroup 6 0x8744ec9195015a2244449881b114e02ac19f8cdc8157148c3b086e9057e45840ef93f90e2a29fc28140a582524ba4675408f8896023a03bc095014a136426f807702590176134805c814b111422581a0812f103c1e8408f888e05aa02ec05d00f30d4c03c40858432085402640798016339c005818f0bf20702034c44b01090176005808f00d2017417c844b043a0d7c0e3405d80d2017403c8003065e004c0478025012e17e40dd40a3a1864b7c5df88310a22030c42e85df252d025e4ac97332a821114418843d034204ac0e5406980ba01e4001832f074e004c047800b19ce069c6b8821706be30e4aa08831105e1ec4413885d1152025c6a7844908b2543c03480712801025e012812b00ab01546b44079801601e4673835f00f230e404b8007176e09340a88f56812f0c8402e407980ba01e419084df009901e62fc808e80bb023c02e807909ba17e4082407980ba004c0478025001601ec0d38d6f042e171405294c5105a353c3f884d305f235840308007049a399c1ec8279048a0044a2b848480c30ef40ec953102e20bbc7f7405d811e0094009800b00f6000c1d3806119ce069c6b782170b8a53146a7835f02560be461c8d6900ba52a46b8406180c20cac09f89ea80c3004c047800b00c20414675835f187a5ccc1b08d7680c3004c10d807b014a023c4ae800302fe0e9c012800b05f2112c10e81a106be04ac0309617038e072c03c85370202135c6b3408f8016063c0888095004a004c17c844702d6023c049c35f0219023e02f807f86c2032202fd5411062017c001843d025602aa02fc095042e137c02f84d102ea02ac0e9816280f7321c03d8c8d06c2023a03dc0930026079407f844b00fe045c2718b8b011e2564601807b190a4532049c353011d01fe03f808f801631aa03fc08f06b2023c1ad807f1919023e0058c6b0026079407f844b010a32344ac835f180502160128399048101fe0f280ff0896300c4ac801302ce0d4c635407780ea000a035c12705f101a6320885480cb0aa4266401185f216640088207004a0f241e7806900ca00cc3fc858b00d601dc200810680d7046c49d8f8d16ce3e5a032c3cf0792009403285990022081c03482c5068e139c142836106be0d4c7a482ad00de00cc0f7860d0c2201acb56808502fe0c747e2807f035a3fe47f390071fea1e4c2cf838d045a4c9a035c077080201aa042c04d2d5a02148b391391f1901be06c8179012e4f0c0a04011874e00942f385d500ca0f241e7832100d201bc1af808f2a2e0042047c3c9279e00942f380330baa1b5403282ad0b320f3c190806906be0b1414c808f00220b5413682730126046c02681871f7212ec7e74093841a3d6a047cf8d1f063ecc2a48fa2810b046c0269167030e00247dc40779e9e3dbc7b182031ee100460e6817d00222b92037c2c5068e139a032c3c90b320be400581c9075654c40ec825900ca0c840fc40658792166417c800b07560724a9881d9074e0964525405faa8220c441387cd0a4a1b9c2148903092621ba017c35f0057002c015832b005e0be2021c065175d00be0e495631bc500ae0258025005600bc17c402b9faa002c0c780cf0026021c1c18831004a00cc0bf81b306d6161c0379003012602340c580df044604e409b80f08027017c0218077043202140e1802b001602e408580fb031e033400984df0a3e134406d80d7011e07fc0b98553112a1ebc8dc80711032057c05880a28173010c2fc807680bf00ac190804300ee017c05c85f901b502e603b804309b217e406b405f80be01d4015407785f200ac021814103fe02e40b0807500ee1364190804c8173137c26880ba810b002c05c80848177013404780768173010c00582f908960d840c7408586c2075203dc5330171010e021805f83fe0be2021c05f00560214021807b06422f22021c00b19fa00ac1b08dbb017608bc02f8085017a010c29283211792054405f8d7f02ca06243e187c11b1245ac40a82fd052e351205fc4d52ac636c205ec02b0642001c240800b04c102ee0058cfd06be311202ad67b08aa2e12015c2f9005605640ab81ff00aa138c06d405582ae002c0c7802500aa004c1d3806100f2135c06b40a3868e050a02ac4dd02ad00ae015844b00aa028c05bc4e30099028e015844b00aa002c0ea81ff004a028c26e818281470e9c030807909ae01da015c1ff00564e3c0ff8389061202da015c05f0176046405b802b008205fc14a8db9036202142e28a6f14d607fc012800b1a8a00cc1b88643017a091412f819711be558c6da88051012201c6d881950fe21ad40f38275062212f42c7889d014502f66a2864300be02ec08d8071016e02146dc800b19fa07fc05e8f9711be0374402881715d202fc0b083a700f20c24b2740bf801633f435083611b7502f60428d4501c202da05dc0b700be02146dc80bb017a351405f80e1848e088205fc6431cce1fbc46f40bd831a024c0ff96fd279e043c1058db10796134c2e48160817736e404285c51eee071405b8db901760ea41d383c91b520aec8f540bb801649143f940b79b7207fc5e484db1b62558c19540b5822a0fa40c08137092102460c9875f0896148c05b408581fe07742fc8ca080cb34c42718d2a809b040c05e809101ca453408180e103e2039c05e809101ca02ec02680bf016a05ec0be90c31062) (q (ReplayFast.packedGroup 6 0xae24f845a804f09a433481a91c85006607a80f901a100567a9946d1ea1003e836801520cd00367b680018002003c00d80011c9e003c18e817f138600c404680ff03160094006802707960ea41d380af10922744032400f801a0004005800f004a270c72780810031003e007800d0092003c1d3802513860b141a383cb09ce00ac17c402d85f20094137800b00c601b401f808928ca4202015c1e3035e13840be400f8002393c02a8025001a009c0008e4f001609ec171828f07224082006c001001a0a0402a400d8002026c002c17f05f20f34190800f00610006000805904d20094015823700760034002802d05f23fbc069814903c500f61b0835f00dd00ee002824504d200ec009800b000201c41af8fef00be2d5436d809c8057000402c803d000b009413480330076002c0c7805900021c4c303818d002601c41848321018200ac3ee87e500521e0441f9279105a1fc440b8047001a00141e682f904ee096c8c994d920c1011e0c78269048a44f47338d1f27ea33d201dc3190e250006389831904d200443898001001a0c240fa400180220004006401da2321f948d487dd026600ecaaa815303260cdc98b85ed2525000602c8713004a011c17c83cb279e091402e808d001600440bf8071058a0a64169829b02de0004111818d0c32118c151826f00c2007403383b510ce3e9a033c067210a41f415b8fce80c309a4009805f84ee5bfc02d405d8016072202cc269000e0174006818b00b24764262405984d20174006805f004a09bc3188007000204d40bf80490bea016202fc0970812184a02dc37d297a016a02ec2690c62001c000813500223fbc00880250a9605fc02cc2e30016090c8d58a6080ab017c02a80590016084202ac05d00aa002c640805f86a6016202ac05900aa0d4c00581e880ab016402a80ff0016017c63d89af13660244af9405f80aa083c02c80ff05f20734225812719720544030800300d203d402f406983260d0464a40618682492464a82850929017e07f82f9024e112c65c8055041e01641b88a990f8e0fa40b283051921016602a800b00ba03fc02f805918f6018408b84e100d632e2030c05d00aa017c02c80131822002c63d8213061632440b2834719aa5504418813101fe25c464a88eb024a0a1407a80f700061e7c65640598026084c07f92771062225c02c919509b2144416492b90c9d016600980ff04261db4005805903d2137c2a981270321017e00580ff05f2017c225835f03d1017e005835f18f501761b1802501fe0d5c005801300ba0d843b8834f18f600a463c80f303d1017602a811709c6002c1b08c7a80ab03fc02685f9172900c600d835f00c2006c0188117002603fc001805d09ba015407181e10322049c4ac4055808203fc009876d0166465408e96a1066a015460b405d8062010400d867d0066045c00980ff0016000c09889c9139a304402f812700b901861b0801a80bf03d43b682532d42160c2e193b50d264a9402980a080bb0be40f681cd022e01848f4401b8016006c18e81e90bf231ea018c00306a6017407f800b18f626bc4d981e904320d5c0188c8080bb0c8c02e83530006002c00d804d0eea00945d4895112aa17fc1a7808b174d01761a98003063a013400d800b17522ebc4a88955010a00c6108844b0ed603d41b88523263600c40c280fd1122064c06380c5016a2aca018c64301ea280c0c29513232a1834018889122d60b441678053236a5604041405581fe112c8ca84d70a220b2466387332ebe32cc1d981b68007000c03c805f00aa02e41a3805c80bf000c03c80cc80bb002c02f4055800601e46a24003815a000c02e807b176d000e02e817f00f6002c673800306c201fa001c05d02fe01ec034808f072e20c4413885d00ea30e4270800300aa069c0128069025614ac03b407580ba05fc03d8074811f35bc05b80a480ff02946b8407b817a029202ec05d063e01ea03bc2e51a9d01d6005835f19cd01a600d807f0036024c04a8025011e044202fc05f00f2352c052805d00f60ca45de80bb09be000c06481bb004a029405180751aa5017e0558025014a01e403480b100ee025407480eb02ee043402f975080ef01e4034805d00f601dc05f8a09141a30c40488329176102fe02e807b2e664b7c288851f0a2a000c61b80bf06522dea05fc05d00f6136461a86c5064a179c39e970a80ef01e41148069038e1c9405f8077009902fe02e832900f502c61af80ab814a01e402e807b19da070410e80b9229a02c428f85150052000c672814719c6136419480aa814b02fc05240bb89b2359a034c0691a7e030c69d40699a7601a46a080cf024207ac1a9835f1a6a5ccc6174069804a1dc41a7806906c630ba034cd3b03d601a405d835b19b901a669a812103d601a469d40cf80163372052c0a51aed03361b080b8817b03341b080bc819b138c1b080aa818702fc05bc0c30bf202da061c361003502fe05284e3015a2ef205dc12102da34e2052c0a5016f041405680b6814b02ec052835f017b002c67540bb815a0294271835f015502e60058cde815b017418e807a8157002c5cd40a5814a17e408640a5804a02940558177011f256402fc05f011d02ae05280b12e6635242258a0d0a4602b48ca88911036224c45380ab068e34d2058c00b031e5ccc66f40a580160d4c0528523031e) (ReplayFast.packedGroup 5 0xbe202ac67d006600042c180270902061c1d3803b23ba04ec015405182fe000401a82f90056008ca24803b0db6127c02b404f800200d4015802328fa009a018c2c70061011e163847680074e3c001403fa79e000a000c001200500f60008278807700047fb4037800209d201ac0011f7100b60009000805700047fa402780023d6a011c001200d007e0008f8c803b00047f3401b80023fe200cc0011ff5005601b80730e1e157cabc400f863e0c8402a400d894a0262004c31706320152000c0250066163c00580010012004400a40098012002c0008a97027a00cc0068011001600047f792f114c2414c7d28af322ad003600580011e9200cc00480c10fca20fc006800f04e2032a006c009000200342dc873900163d2401980c10fc622940c7819b148210040164009801a002400d8054801b00241a98013068e0d7c0058001144a016c414881b001a04f400ac0a70fca46a441f80cb1fde4bc45308b552b6e414a006c033001600041628285001a3fbc9788a6116aa2bcc829801d1f49003e00585ae801b002c512800d00023d2412187e3114a0b14142803300221ce42dc84cf0336290420082f9005a083408d803c801b002402a800f001a03b41a9834706120c842a5800b0002007c11f87e5107e0052006c00f001201540bf80ff001600041af8353068e0c2419082ab0a96004c3f2883f001900560048013001201540bf80ff00160004006d4bd019620b441488170019003e09e80110012015400082c506c20d7c1a9834706120c847a4826f0026003c14c829b002a002402a83ab07520e9c0b78527096900569c78009022e01540e683ab074e05bc33b82ef23d1003e14280032912002c11f87e50f4a1f74421800901fe190c02a817f00024ed402d882922d60b3c1669331003203e403e8014801b056c1b58009022e16f4a5c804f00a2085c9f283e9191e064c6024009804e00041348023003e5aa43f2883f1e1a008c006800904d20004011801f2d521f9441f858f11b90026004803504fa00ac13480010046007cb5487e111721f7418e831705f2002c000801f0b1e414c8368ecb0356003c81082f305ea073c2048f8116fa418c04f8119071e17bc89087090e1a3cb433380a9078100d6000802307b5003e005800e8013002401a82690002008c00f96a90fca20fc2c793f2806b09a42bb8f82801300040118f6d006a09a400482f8806b008c7d2402b80463f2a013c0250065008e0128023004e00ac00080111eed00ae134800b047a1f8c452802700023d5c7b5946f1ef5009e0128023002209a4013800b1faa416c01590a0804f002c134803504761f7c3c1802705f1))) (q (ReplayFast.packedGroup 4 0xe400e8091007d0016005804a8007006400885c10036002c0258013004a014401992770076152c011882d10621fc444b849b001e00bc0028027002a00b40278037048a00ac0bf830909564654a62800d0006007a015c01b00160114195956300920be2002c01b0016012c009805124ee20b43f880190b8201c4003803d0009003e00c8011003600ec011849b0016012c009805124ee20b43f885c10daa003c01e96c70d2200aa006c00d008d010e006804280a30034043404f801a0352025c00d031d00a60068028809300340e44045801a378a020c00d03b500fe0068bac8073003467c4035801a0742018c00d13f9008600689f8803f0034683401d801a34a200dc2690032004413e82810076008c00e802726b6014c42087991e4a00d200cc00d004a002c0c7800100da0be2006c3530032270c00680190dde012c0088fef05f201040c5867d031a01141408013079a01c42e081c5003600fc0f180210349006e0bf803103ee20b43f8803c8033003400880178076008c01a802b090e009a006c00d1386013a006c035001a014433e80330076000424e8016801b19f401980010b060ab40248023003e00d40158039001a00b4200801905f2155c1b9801b0796009a028c67d00660004028803500aa001c27b8269003a0e9c01d82e3033a) (q (ReplayFast.packedGroup 1 0xc18c800300160d5c000831b008500060058003000a0d54014833f001e003418b8009000e171400b80110001003e18d8002801b002c00280210062) (ReplayFast.packedGroup 0 0x30632002c0008041009a003c27180348003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39002 : (runProg 6 (evenMask 217) (s39002,get4 s39002 0) p39002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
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
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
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
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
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
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6237 := (m.poolC false [18, 23] [30] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h44 h88 h90 h92 h94 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1325 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u122 := (R u94 (R u92 (R u90 Z1327 90) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39002 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,(R (R (R Z7211 u24 24) u82 82) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z754 79),Z4310,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1955 102),Z5057,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2739 113),(R Z5859 u112 112),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3735,(R (R Z7543 u24 24) u88 88),(R Z164 u36 36)⟩,⟨(R u92 Z1016 92),Z4552,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2136,Z5207,Z2136,Z2136⟩,⟨(R Z2907 u88 88),(R Z6159 u74 74),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z331 79),Z3927,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u92 Z1376 92),Z4750,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2329,Z5371,Z2329,Z2329⟩,⟨(R u127 Z3165 127),(R Z6443 u89 89),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z567,Z4118,Z567,Z567⟩,⟨(R (R Z1629 u28 28) u30 30),Z4916,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨Z2541,(R Z5628 u112 112),Z2541,Z2541⟩,⟨Z3318,(R (R Z6884 u74 74) u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3594,(R (R Z7310 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z789 79),Z4359,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1977,Z5081,Z1977,Z1977⟩,⟨(R Z2779 u38 38),(R (R Z5973 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3773,(R (R (R Z7565 u24 24) u88 88) u122 122),(R u1 Z200 1)⟩,⟨Z1064,(R Z4657 u112 112),Z1064,Z1064⟩,⟨Z2153,(R Z5264 u112 112),Z2153,Z2153⟩,⟨Z2977,(R Z6223 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R Z378 u24 24),Z4000,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z4781,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨Z2361,(R Z5408 u112 112),Z2361,Z2361⟩,⟨(R u94 Z3218 94),Z6591,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4176 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z4944,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2597 49),Z5729,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3375,(R Z6945 u122 122),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R (R Z7405 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R Z888 u26 26),Z4466,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2028 u104 104),(R Z5134 u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2814 63),(R Z6035 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z244,Z3823,(R Z7839 u122 122),Z244⟩,⟨Z1112,Z4686,Z1112,Z1112⟩,⟨Z2203,(R Z5299 u112 112),Z2203,Z2203⟩,⟨(R u127 Z3045 127),Z6314,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4040,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u94 Z1528 94),Z4810,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5453,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),Z6691,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4222,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u100 Z1798 100),Z4995,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2647,Z5817,Z2647,Z2647⟩,⟨Z3432,(R (R (R Z7054 u24 24) u74 74) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3689,(R (R Z7522 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z965,Z4528,Z965,Z965⟩,⟨Z2108,(R Z5183 u112 112),Z2108,Z2108⟩,⟨Z2855,(R Z6100 u122 122),Z2855,Z2855⟩⟩,⟨⟨Z285,Z3873,Z285,Z285⟩,⟨(R Z1180 u88 88),Z4724,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2258 44),Z5320,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u92 Z3115 92),(R (R Z6380 u24 24) u88 88),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u15 Z513 15),Z4078,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R Z4885 u112 112),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u49 Z2524 49),(R Z5495 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R Z6760 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4268,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1886,(R Z5038 u112 112),Z1886,Z1886⟩,⟨(R u100 Z2690 100),Z5840,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3491,(R Z7159 u74 74),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3542,(R (R Z7225 u82 82) u89 89),(R u1 Z8 1)⟩,⟨(R u15 Z759 15),Z4325,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1959 102),Z5065,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2750,(R Z5865 u112 112),Z2750,Z2750⟩⟩,⟨⟨Z173,Z3742,(R (R (R Z7548 u24 24) u88 88) u104 104),Z173⟩,⟨Z1027,Z4630,Z1027,Z1027⟩,⟨Z2141,Z5219,Z2141,Z2141⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6172 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3959 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z4757,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2343,Z5394,Z2343,Z2343⟩,⟨Z3182,Z6536,Z3182,Z3182⟩⟩,⟨⟨(R Z586 u28 28),Z4128,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1659,Z4921,Z1659,Z1659⟩,⟨(R u49 Z2545 49),(R Z5659 u112 112),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,(R Z6897 u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R (R Z7316 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z811,Z4422,Z811,Z811⟩,⟨Z1998,Z5085,Z1998,Z1998⟩,⟨(R u102 Z2789 102),Z5994,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u1 Z212 1),Z3792,(R Z7750 u104 104),(R u1 Z212 1)⟩,⟨Z1074,Z4661,Z1074,Z1074⟩,⟨Z2167,Z5285,Z2167,Z2167⟩,⟨(R Z2988 u26 26),(R (R Z6237 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z400 u88 88),Z4008,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u92 Z1440 92),Z4788,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R Z2373 u38 38),(R Z5413 u112 112),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3232 63),Z6608,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4184,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z4948 u112 112),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2610 49),(R Z5734 u112 112),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3392,(R (R Z6951 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R (R (R Z7410 u24 24) u88 88) u122 122),(R u65 Z68 65)⟩,⟨Z924,Z4484,Z924,Z924⟩,⟨Z2040,Z5165,Z2040,Z2040⟩,⟨(R u63 Z2823 63),(R (R Z6047 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z259,Z3830,Z259,Z259⟩,⟨Z1142,(R Z4696 u112 112),Z1142,Z1142⟩,⟨(R Z2237 u108 108),(R Z5303 u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3056 127),(R (R (R Z6352 u24 24) u88 88) u89 89),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4048,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z4851,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5462,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6713 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4237 u112 112),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u100 Z1847 100),(R Z5008 u112 112),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2670 u36 36),Z5821,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3452,(R (R (R (R Z7082 u24 24) u74 74) u88 88) u89 89),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3694,(R (R Z7528 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z970,Z4536,Z970,Z970⟩,⟨Z2115,(R Z5189 u112 112),Z2115,Z2115⟩,⟨Z2871,(R (R (R Z6116 u24 24) u74 74) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u102 Z291 102),Z3878,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1254,Z4732,Z1254,Z1254⟩,⟨(R u44 (R Z2268 u36 36) 44),Z5324,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u63 Z3128 63),(R (R Z6390 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4094,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1553,(R Z4890 u112 112),Z1553,Z1553⟩,⟨(R u113 Z2528 113),(R Z5499 u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),Z6783,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4284,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1896 u38 38),(R Z5043 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2695,Z5844,Z2695,Z2695⟩,⟨Z3498,(R (R Z7181 u82 82) u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R (R Z7275 u82 82) u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),Z4338,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1969 102),(R Z5069 u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2764,Z5922,Z2764,Z2764⟩⟩,⟨⟨(R u100 Z180 100),Z3758,(R (R Z7553 u24 24) u88 88),(R u100 Z180 100)⟩,⟨Z1038,Z4640,Z1038,Z1038⟩,⟨Z2145,(R Z5243 u112 112),Z2145,Z2145⟩,⟨(R u49 Z2921 49),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z349,Z3978,Z349,Z349⟩,⟨(R u92 Z1428 92),Z4765,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨Z2348,Z5398,Z2348,Z2348⟩,⟨Z3198,Z6548,Z3198,Z3198⟩⟩,⟨⟨Z618,Z4146,Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4930,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),(R Z5689 u112 112),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,(R (R Z6910 u82 82) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R Z7380 u104 104),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4442,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2003,Z5091,Z2003,Z2003⟩,⟨Z2794,(R Z6002 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z225 65),Z3797,Z7766,(R u65 Z225 65)⟩,⟨Z1083,Z4666,Z1083,Z1083⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),Z5290,(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,⟨Z3018,Z6256,Z3018,Z3018⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4024,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1465,Z4796,Z1465,Z1465⟩,⟨(R u102 Z2382 102),Z5417,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3238 63),(R Z6632 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z669,Z4190,Z669,Z669⟩,⟨(R u102 Z1756 102),Z4955,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2623 113),(R Z5739 u112 112),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3397,(R (R Z6957 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3665,Z7484,(R u1 Z90 1)⟩,⟨Z940,(R Z4498 u112 112),Z940,Z940⟩,⟨(R (R Z2053 u36 36) u38 38),Z5172,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2837 127),Z6071,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3847,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1154 u24 24),Z4704,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2243 44),(R Z5307 u112 112),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3063 127),(R (R Z6364 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z472,Z4057,Z472,Z472⟩,⟨(R u94 Z1536 94),Z4856,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u44 Z2471 44),Z5485,(R u44 Z2471 44),(R u44 Z2471 44)⟩,⟨(R u127 Z3258 127),Z6723,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z719 u74 74),Z4242,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5029,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2678,Z5826,Z2678,Z2678⟩,⟨Z3460,(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3703,(R (R Z7533 u24 24) u88 88),Z141⟩,⟨Z986,(R Z4540 u112 112),Z986,Z986⟩,⟨Z2122,Z5197,Z2122,Z2122⟩,⟨(R Z2881 u24 24),(R Z6132 u74 74),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨Z1341,Z4740,Z1341,Z1341⟩,⟨Z2304,(R Z5348 u112 112),Z2304,Z2304⟩,⟨(R u63 Z3140 63),(R (R Z6395 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4102,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4899 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),(R Z5505 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),(R (R Z6798 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4296,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1901 102),(R Z5047 u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2707 49),(R Z5848 u112 112),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3510,(R Z7196 u82 82),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R (R Z7291 u82 82) u122 122),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),(R Z4354 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5073,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2774 u38 38),(R Z5963 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u100 Z186 100),Z3763,(R (R Z7561 u24 24) u88 88),(R u100 Z186 100)⟩,⟨Z1052,Z4648,Z1052,Z1052⟩,⟨(R u44 Z2149 44),Z5260,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2952 113),(R Z6203 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z360,Z3986,Z360,Z360⟩,⟨(R u92 (R u90 Z1432 90) 92),Z4776,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2354,Z5402,Z2354,Z2354⟩,⟨(R Z3202 u30 30),(R Z6576 u104 104),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z631 15),Z4164,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4935,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2570 113),(R Z5702 u112 112),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3359,(R (R Z6932 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R (R Z7401 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z877,(R Z4456 u112 112),Z877,Z877⟩,⟨Z2022,(R Z5098 u112 112),Z2022,Z2022⟩,⟨(R u102 Z2799 102),Z6022,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3813,(R Z7820 u104 104),(R u65 Z233 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4678 u112 112),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u44 Z2193 44),(R Z5294 u112 112),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3030 63),Z6283,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4032,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1481 94),Z4806,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u102 Z2392 102),Z5449,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3244 63),(R (R Z6652 u104 104) u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z689,Z4202,Z689,Z689⟩,⟨(R Z1788 u36 36),Z4963,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2634 113),(R Z5748 u112 112),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3413,(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3680,(R (R (R Z7497 u24 24) u88 88) u89 89),(R u1 Z101 1)⟩,⟨Z950,Z4510,Z950,Z950⟩,⟨Z2099,Z5176,Z2099,Z2099⟩,⟨(R u127 Z2847 127),Z6079,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z277 102),Z3860,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1174,(R Z4714 u112 112),Z1174,Z1174⟩,⟨(R u44 Z2249 44),Z5311,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u44 Z3079 44),(R (R Z6372 u24 24) u88 88),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R Z483 u26 26),Z4062,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u94 Z1540 94),Z4881,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u49 Z2511 49),(R Z5490 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),(R Z6738 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4255,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5034,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z2684,Z5835,Z2684,Z2684⟩,⟨Z3465,(R (R (R (R Z7094 u24 24) u74 74) u88 88) u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z153,Z3727,(R (R (R Z7538 u24 24) u88 88) u122 122),Z153⟩,⟨(R (R Z996 u24 24) u28 28),Z4544,(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z2131,Z5203,Z2131,Z2131⟩,⟨(R Z2885 u24 24),(R (R Z6142 u74 74) u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z314 15),Z3903,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1361,Z4746,Z1361,Z1361⟩,⟨Z2321,Z5361,Z2321,Z2321⟩,⟨(R u127 Z3154 127),(R Z6416 u89 89),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4110,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4905,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),Z5587,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3297 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4305,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1911,(R Z5052 u112 112),Z1911,Z1911⟩,⟨(R u113 Z2731 113),Z5852,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3525,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3538,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),Z4312,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1956 102),Z5058,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2743 113),Z5860,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3737,(R (R Z7544 u24 24) u88 88),(R Z165 u36 36)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4622,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u44 Z2137 44),Z5215,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6163 u74 74),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3930,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1393 u89 89),Z4751,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2330,Z5390,Z2330,Z2330⟩,⟨(R u127 Z3166 127),(R (R Z6448 u89 89) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u44 Z569 44),Z4122,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z4917 u112 112),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2542 49),(R Z5634 u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R (R (R Z6887 u24 24) u74 74) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,(R (R Z7311 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z790 79),Z4362,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1978,Z5082,Z1978,Z1978⟩,⟨Z2781,(R (R Z5974 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z201 1),Z3774,(R (R (R Z7566 u24 24) u88 88) u122 122),(R u1 Z201 1)⟩,⟨Z1070,(R Z4658 u112 112),Z1070,Z1070⟩,⟨Z2154,Z5265,Z2154,Z2154⟩,⟨Z2982,(R Z6227 u82 82),Z2982,Z2982⟩⟩,⟨⟨(R Z379 u24 24),Z4002,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u92 Z1437 92),Z4782,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨Z2364,Z5409,Z2364,Z2364⟩,⟨(R u94 Z3219 94),(R Z6600 u122 122),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z647 79),Z4178,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1736 u36 36),Z4945,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2598 49),Z5730,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3376,(R (R (R Z6946 u24 24) u88 88) u89 89),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R (R Z7407 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R Z889 u26 26),Z4470,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2029,Z5141,Z2029,Z2029⟩,⟨(R u63 Z2815 63),Z6042,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z247,Z3826,Z247,Z247⟩,⟨(R u94 Z1122 94),Z4688,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2215,Z5300,Z2215,Z2215⟩,⟨(R u127 Z3049 127),(R Z6322 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4042,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1529 94),Z4811,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5457,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6700 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4226,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u100 Z1799 100),(R Z4998 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2652,Z5818,Z2652,Z2652⟩,⟨Z3433,(R Z7058 u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3690,(R (R Z7523 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z966,Z4530,Z966,Z966⟩,⟨Z2110,Z5186,Z2110,Z2110⟩,⟨Z2859,(R (R Z6104 u74 74) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u102 Z286 102),Z3874,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1181,Z4726,Z1181,Z1181⟩,⟨(R u44 Z2261 44),Z5321,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z6387 u24 24) u88 88),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z517 15),Z4080,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z4886,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2525 113),Z5496,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R (R Z6765 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4270,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1892 u38 38),Z5039,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2691,Z5841,Z2691,Z2691⟩,⟨Z3493,(R (R Z7162 u74 74) u122 122),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3543,(R Z7254 u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),Z4326,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1960 102),Z5066,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2753,(R Z5869 u112 112),Z2753,Z2753⟩⟩,⟨⟨(R u100 Z174 100),Z3745,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u100 Z174 100)⟩,⟨Z1031,(R Z4634 u112 112),Z1031,Z1031⟩,⟨Z2142,Z5220,Z2142,Z2142⟩,⟨Z2912,(R (R (R Z6177 u24 24) u82 82) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z343 79),Z3971,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z4760,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2344,Z5395,Z2344,Z2344⟩,⟨Z3185,Z6538,Z3185,Z3185⟩⟩,⟨⟨(R u92 Z599 92),Z4130,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4922,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z5660,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R Z6902 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R (R Z7317 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4426,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1999,Z5086,Z1999,Z1999⟩,⟨Z2790,Z5996,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z213 1),Z3793,(R Z7751 u104 104),(R u1 Z213 1)⟩,⟨Z1075,Z4662,Z1075,Z1075⟩,⟨(R (R Z2183 u108 108) u122 122),Z5287,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R Z2989 u26 26),(R (R Z6238 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z401 u104 104),Z4018,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u92 Z1445 92),Z4791,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u102 Z2379 102),(R Z5414 u112 112),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3234 63),Z6615,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4186,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z4949,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2619,Z5735,Z2619,Z2619⟩,⟨Z3393,(R (R (R Z6952 u24 24) u88 88) u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3651,Z7445,(R (R Z87 u74 74) u82 82)⟩,⟨Z925,Z4486,Z925,Z925⟩,⟨Z2050,Z5167,Z2050,Z2050⟩,⟨(R u63 Z2824 63),Z6062,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z261,Z3831,Z261,Z261⟩,⟨(R Z1150 u24 24),Z4698,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2238 u108 108),Z5304,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3057 127),(R (R Z6361 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4050,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z4852,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5463,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6714 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z712,(R Z4238 u112 112),Z712,Z712⟩,⟨(R u100 Z1848 100),Z5009,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2671 u36 36),Z5822,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3455,(R (R (R Z7085 u24 24) u74 74) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3696,(R (R Z7529 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z973,(R Z4537 u112 112),Z973,Z973⟩,⟨Z2116,Z5193,Z2116,Z2116⟩,⟨Z2873,(R (R Z6119 u74 74) u89 89),Z2873,Z2873⟩⟩,⟨⟨(R u102 Z292 102),Z3879,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1257 u26 26),Z4733,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2295,Z5325,Z2295,Z2295⟩,⟨(R u63 Z3136 63),(R (R Z6391 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4096,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4892,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),Z5500,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z6793 u24 24) u88 88) u89 89),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4286,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1897,Z5044,Z1897,Z1897⟩,⟨Z2700,Z5845,Z2700,Z2700⟩,⟨Z3505,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3561,(R (R Z7276 u82 82) u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),Z4342,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1970 102),Z5070,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2766,Z5954,Z2766,Z2766⟩⟩,⟨⟨(R u100 Z182 100),Z3759,(R (R Z7554 u24 24) u88 88),(R u100 Z182 100)⟩,⟨Z1046,Z4642,Z1046,Z1046⟩,⟨Z2146,Z5253,Z2146,Z2146⟩,⟨(R u49 Z2927 49),(R (R Z6184 u82 82) u89 89),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z353,Z3980,Z353,Z353⟩,⟨(R u92 Z1429 92),Z4768,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2349,(R Z5399 u112 112),Z2349,Z2349⟩,⟨(R Z3199 u30 30),Z6559,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z621 15),Z4148,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4931,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),Z5690,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3351,(R Z6913 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R Z7381 u104 104),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4446,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,Z5095,Z2015,Z2015⟩,⟨(R u102 Z2795 102),Z6007,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3799,(R Z7767 u122 122),(R u65 Z226 65)⟩,⟨Z1086,Z4668,Z1086,Z1086⟩,⟨Z2189,Z5291,Z2189,Z2189⟩,⟨(R u63 Z3019 63),Z6260,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4026,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1469 u30 30),Z4797,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u102 Z2383 102),Z5436,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3239 63),(R Z6638 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z671,Z4191,Z671,Z671⟩,⟨Z1765,Z4959,Z1765,Z1765⟩,⟨(R u113 Z2624 113),Z5740,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3399,(R (R (R Z6958 u24 24) u88 88) u122 122),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3666,(R (R (R Z7491 u24 24) u88 88) u89 89),(R u1 Z91 1)⟩,⟨Z941,(R Z4500 u112 112),Z941,Z941⟩,⟨(R (R Z2056 u36 36) u38 38),Z5173,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z2840 127),(R Z6074 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3848,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1167,Z4706,Z1167,Z1167⟩,⟨(R u44 Z2245 44),(R Z5308 u112 112),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3068,(R (R Z6366 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R Z480 u26 26),Z4058,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u94 (R u90 Z1537 90) 94),Z4857,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨Z2478,Z5487,Z2478,Z2478⟩,⟨(R u127 Z3259 127),Z6729,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4246,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5030,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u100 Z2679 100),(R Z5828 u112 112),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3462,(R (R (R Z7091 u24 24) u74 74) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z146,Z3719,(R (R Z7535 u24 24) u88 88),Z146⟩,⟨(R (R Z991 u24 24) u28 28),Z4541,(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨Z2125,Z5200,Z2125,Z2125⟩,⟨(R Z2882 u24 24),(R Z6135 u74 74),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u15 Z305 15),Z3885,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1355,Z4743,Z1355,Z1355⟩,⟨Z2317,Z5349,Z2317,Z2317⟩,⟨(R u127 Z3151 127),(R (R (R Z6398 u24 24) u88 88) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4104,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4900 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),Z5506,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3292 127),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4298 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1905 102),Z5049,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2713 49),(R Z5849 u112 112),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3512,(R Z7198 u82 82),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R (R Z7292 u82 82) u122 122),(R u65 Z24 65)⟩,⟨(R u15 Z768 15),(R Z4356 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5075,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z2776 u38 38),(R Z5964 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u100 Z187 100),Z3764,(R (R Z7562 u24 24) u88 88),(R u100 Z187 100)⟩,⟨Z1053,Z4650,Z1053,Z1053⟩,⟨(R u44 Z2150 44),Z5261,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2955 113),(R (R Z6208 u82 82) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z366,Z3988,Z366,Z366⟩,⟨(R u92 (R u90 Z1433 90) 92),Z4777,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2355,(R Z5404 u112 112),Z2355,Z2355⟩,⟨(R Z3203 u30 30),Z6580,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z632 15),Z4166,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1712,Z4937,Z1712,Z1712⟩,⟨(R u113 Z2573 113),(R Z5703 u112 112),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3365,(R Z6933 u89 89),Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R (R Z7402 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R Z885 u26 26),Z4458,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z2024 u104 104),Z5099,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2801,Z6023,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z237 65),Z3814,(R Z7821 u104 104),(R u65 Z237 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4680 u112 112),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u44 Z2197 44),Z5295,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3031 63),(R Z6292 u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4034 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1482 94),Z4807,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u102 Z2394 102),(R Z5450 u112 112),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3247 63),Z6663,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4206,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1789 u36 36),Z4964,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2635 113),(R Z5749 u112 112),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,(R (R Z7043 u74 74) u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,(R (R (R Z7498 u24 24) u88 88) u89 89),(R u1 Z104 1)⟩,⟨Z960,Z4522,Z960,Z960⟩,⟨Z2104,Z5177,Z2104,Z2104⟩,⟨(R u127 Z2849 127),Z6080,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3861,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1176 u88 88),(R Z4716 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2252 44),Z5312,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u44 Z3085 44),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z484 u26 26),Z4070,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u94 Z1541 94),Z4882,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u49 Z2514 49),Z5491,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,(R (R (R Z6750 u24 24) u82 82) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z732 15),Z4262,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5035,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u100 Z2685 100),Z5836,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3467,(R Z7131 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z158,Z3729,(R (R (R Z7539 u24 24) u88 88) u104 104),Z158⟩,⟨(R u92 Z1004 92),Z4546,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2133,(R Z5204 u112 112),Z2133,Z2133⟩,⟨Z2886,(R (R Z6144 u74 74) u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z317 15),Z3907,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1364 u28 28),(R Z4747 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2326,Z5366,Z2326,Z2326⟩,⟨(R u127 Z3162 127),(R (R Z6424 u89 89) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4112,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1606,Z4906,Z1606,Z1606⟩,⟨(R u113 Z2537 113),Z5591,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3299 127),(R (R (R Z6805 u24 24) u88 88) u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4306,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1912,(R Z5053 u112 112),Z1912,Z1912⟩,⟨(R u113 Z2732 113),(R Z5853 u112 112),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3527,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3539,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),Z4318,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1957 102),Z5060,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2744 113),Z5862,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3739,(R (R (R Z7545 u24 24) u88 88) u122 122),(R Z166 u36 36)⟩,⟨Z1023,Z4626,Z1023,Z1023⟩,⟨(R u44 Z2139 44),Z5217,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6164 u74 74),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3931,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z4752,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2338,Z5392,Z2338,Z2338⟩,⟨Z3175,Z6534,Z3175,Z3175⟩⟩,⟨⟨(R u44 Z574 44),Z4124,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u94 (R u92 Z1644 92) 94),Z4919,(R u94 (R u92 Z1644 92) 94),(R u94 (R u92 Z1644 92) 94)⟩,⟨(R u49 Z2543 49),Z5635,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3321,(R Z6891 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R (R Z7312 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z792 79),Z4364,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1980,Z5083,Z1980,Z1980⟩,⟨(R u102 Z2782 102),(R (R Z5976 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u1 Z206 1),Z3787,Z7746,(R u1 Z206 1)⟩,⟨Z1071,(R Z4659 u112 112),Z1071,Z1071⟩,⟨Z2155,Z5266,Z2155,Z2155⟩,⟨Z2986,(R Z6228 u82 82),Z2986,Z2986⟩⟩,⟨⟨Z380,Z4004,Z380,Z380⟩,⟨(R u92 Z1438 92),Z4783,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2367,Z5411,Z2367,Z2367⟩,⟨(R u94 Z3223 94),(R Z6602 u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z648 79),Z4180,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1737 u38 38),Z4946,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2608 49),Z5732,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3378,(R (R Z6949 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R (R Z7408 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z917,Z4472,Z917,Z917⟩,⟨Z2038,(R Z5144 u112 112),Z2038,Z2038⟩,⟨(R u63 Z2820 63),Z6043,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z249,Z3827,Z249,Z249⟩,⟨(R (R Z1125 u82 82) u88 88),Z4690,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2229,Z5301,Z2229,Z2229⟩,⟨(R u127 Z3050 127),(R Z6323 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z429,Z4044,Z429,Z429⟩,⟨(R u94 Z1530 94),Z4812,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5460 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),Z6703,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z706,Z4230,Z706,Z706⟩,⟨(R u100 Z1800 100),Z5005,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2665,(R Z5819 u112 112),Z2665,Z2665⟩,⟨Z3434,(R (R Z7067 u74 74) u122 122),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u65 Z126 65)⟩,⟨Z967,Z4532,Z967,Z967⟩,⟨Z2112,(R Z5187 u112 112),Z2112,Z2112⟩,⟨Z2860,(R (R (R Z6114 u24 24) u74 74) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u102 Z288 102),Z3875,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1247,Z4728,Z1247,Z1247⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5322,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3124,(R (R Z6388 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z518 15),Z4090,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1546 94),Z4887,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2526 113),Z5497,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R Z6772 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4272,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1893 u38 38),Z5040,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u100 Z2692 100),Z5842,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3495,(R (R Z7169 u74 74) u122 122),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,(R Z7255 u82 82),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),Z4327,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1967 102),Z5067,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2755,(R Z5870 u112 112),Z2755,Z2755⟩⟩,⟨⟨(R u100 Z176 100),Z3746,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u100 Z176 100)⟩,⟨Z1032,(R Z4636 u112 112),Z1032,Z1032⟩,⟨Z2143,Z5221,Z2143,Z2143⟩,⟨(R u49 Z2914 49),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3974,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 Z1425 92),Z4761,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2345,Z5396,Z2345,Z2345⟩,⟨Z3188,(R Z6542 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u92 Z608 92),Z4138,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4926,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),Z5680,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R (R Z7318 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4428,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2001,Z5087,Z2001,Z2001⟩,⟨(R u102 Z2791 102),Z5998,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z218,Z3794,(R Z7752 u104 104),Z218⟩,⟨Z1076,Z4663,Z1076,Z1076⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),(R Z5288 u112 112),(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,⟨(R Z2990 u26 26),(R (R Z6240 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4020,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1447,Z4792,Z1447,Z1447⟩,⟨Z2380,Z5415,Z2380,Z2380⟩,⟨(R u63 Z3235 63),Z6619,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4188,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1753 100),Z4950,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2621 113),Z5736,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3394,(R (R Z6955 u24 24) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z88,Z3661,Z7449,Z88⟩,⟨Z926,Z4490,Z926,Z926⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5168 u112 112),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),Z6066,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z264,Z3832,Z264,Z264⟩,⟨(R Z1151 u24 24),Z4700,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2240 u108 108),Z5305,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z6362 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z460,Z4052,Z460,Z460⟩,⟨(R u94 Z1534 94),Z4853,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5481,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),Z6716,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4239 u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u100 Z1854 100),Z5010,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2672 u36 36),(R Z5824 u112 112),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3456,(R (R (R Z7086 u24 24) u74 74) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3697,(R (R (R Z7530 u24 24) u88 88) u122 122),(R u65 Z130 65)⟩,⟨Z974,(R Z4538 u112 112),Z974,Z974⟩,⟨Z2119,Z5195,Z2119,Z2119⟩,⟨Z2876,(R (R Z6120 u74 74) u89 89),Z2876,Z2876⟩⟩,⟨⟨(R u102 Z293 102),Z3880,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1259 u26 26),Z4734,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2300,Z5326,Z2300,Z2300⟩,⟨(R u63 Z3137 63),(R (R Z6392 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4098,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4894 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),(R Z5503 u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R (R Z6796 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4290,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1899 102),Z5045,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2705 49),Z5846,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3506,(R Z7194 u82 82),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R Z7288 u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),Z4346,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5071,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2768,Z5955,Z2768,Z2768⟩⟩,⟨⟨(R u100 Z183 100),Z3761,(R (R Z7555 u24 24) u88 88),(R u100 Z183 100)⟩,⟨Z1048,Z4644,Z1048,Z1048⟩,⟨(R u44 Z2147 44),(R Z5254 u112 112),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u49 Z2930 49),(R Z6196 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z354,Z3982,Z354,Z354⟩,⟨(R u92 Z1430 92),Z4769,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2351,Z5400,Z2351,Z2351⟩,⟨(R Z3200 u30 30),(R Z6568 u122 122),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z622 15),Z4158,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4933 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),(R Z5694 u112 112),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3352,Z6917,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R Z7394 u122 122),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4450,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,Z5096,Z2016,Z2016⟩,⟨(R u102 Z2796 102),Z6015,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3810,(R Z7768 u122 122),(R u65 Z227 65)⟩,⟨Z1095,Z4670,Z1095,Z1095⟩,⟨(R u44 Z2191 44),Z5292,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3024 63),Z6272,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z406,Z4028,Z406,Z406⟩,⟨(R Z1470 u30 30),Z4801,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2384,Z5443,Z2384,Z2384⟩,⟨(R u63 Z3241 63),(R Z6648 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z676,Z4192,Z676,Z676⟩,⟨(R Z1786 u36 36),Z4960,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2632 113),(R Z5743 u112 112),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3408,(R Z7020 u104 104),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R (R (R Z7493 u24 24) u88 88) u89 89),(R u1 Z92 1)⟩,⟨Z943,Z4502,Z943,Z943⟩,⟨Z2083,(R Z5174 u112 112),Z2083,Z2083⟩,⟨(R u127 Z2841 127),(R Z6075 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z275,Z3849,Z275,Z275⟩,⟨Z1168,(R Z4710 u112 112),Z1168,Z1168⟩,⟨(R u44 Z2246 44),(R Z5309 u112 112),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3071,(R (R Z6368 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z481,Z4059,Z481,Z481⟩,⟨(R u94 (R u90 Z1538 90) 94),Z4876,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2509 49),Z5488,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R (R Z6731 u74 74) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4250,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5032 u112 112),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u100 Z2681 100),(R Z5833 u112 112),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3463,(R (R (R Z7092 u24 24) u74 74) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z147,Z3725,(R (R Z7536 u24 24) u88 88),Z147⟩,⟨(R (R Z992 u24 24) u28 28),Z4542,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2128,Z5201,Z2128,Z2128⟩,⟨(R Z2883 u24 24),(R Z6139 u74 74),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),Z3886,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1356,Z4744,Z1356,Z1356⟩,⟨Z2318,Z5350,Z2318,Z2318⟩,⟨(R u127 Z3152 127),(R (R (R Z6399 u24 24) u88 88) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4106 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4901,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z5507,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3294 127),(R (R Z6802 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4300 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1906 102),Z5050,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2719 49),Z5850,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3517,(R (R (R (R Z7202 u24 24) u82 82) u88 88) u89 89),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R (R Z7293 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z785 79),Z4357,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1975 102),Z5077,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2777 u38 38),Z5968,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z188,Z3765,(R (R (R Z7563 u24 24) u88 88) u122 122),Z188⟩,⟨Z1058,Z4652,Z1058,Z1058⟩,⟨(R u44 Z2151 44),Z5262,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z2961 u89 89) u122 122),(R Z6212 u82 82),(R (R Z2961 u89 89) u122 122),(R (R Z2961 u89 89) u122 122)⟩⟩,⟨⟨(R Z374 u24 24),Z3990,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z4779,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2358,Z5405,Z2358,Z2358⟩,⟨(R u94 Z3212 94),Z6587,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z634 15),Z4170,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z4939,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2593 u82 82) u122 122),Z5725,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3372,(R Z6939 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R (R Z7403 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R Z886 u26 26),Z4460,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z2025 u104 104),Z5100,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2806,(R Z6031 u74 74),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3816,(R (R Z7831 u104 104) u122 122),(R u65 Z238 65)⟩,⟨(R u94 Z1110 94),Z4682,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u44 Z2198 44),Z5296,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3036 63),(R (R Z6294 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4036 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1499 u89 89),Z4808,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R Z2397 u112 112),Z5451,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3248 127),Z6668,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z693,Z4210,Z693,Z693⟩,⟨(R u100 Z1796 100),Z4965,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2636 113),Z5750,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,(R (R Z7049 u74 74) u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3686,(R (R (R Z7499 u24 24) u88 88) u89 89),(R u65 Z115 65)⟩,⟨Z961,Z4524,Z961,Z961⟩,⟨Z2105,(R Z5179 u112 112),Z2105,Z2105⟩,⟨(R u127 Z2850 127),Z6087,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z283 102),Z3866,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1177 u88 88),(R Z4718 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2254 44),Z5315,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3093 u28 28),(R (R (R Z6375 u24 24) u88 88) u104 104),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R Z485 u26 26),Z4072,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u94 Z1542 94),Z4883,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2515 49),Z5492,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R Z6754 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4264,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1871,Z5036,Z1871,Z1871⟩,⟨(R u100 Z2687 100),Z5838,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3488,(R Z7133 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z162,Z3732,(R (R Z7540 u24 24) u88 88),Z162⟩,⟨(R u92 Z1005 92),Z4548,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2134,Z5205,Z2134,Z2134⟩,⟨Z2896,(R Z6147 u74 74),Z2896,Z2896⟩⟩,⟨⟨(R u15 Z320 15),Z3911,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1366 u28 28),Z4748,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2327,(R Z5369 u112 112),Z2327,Z2327⟩,⟨(R u127 Z3163 127),(R Z6428 u89 89),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z562,Z4114,Z562,Z562⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z4910,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2538 113),(R Z5594 u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R Z3316 u112 112),(R Z6866 u104 104),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z752 79),Z4307,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1917,Z5054,Z1917,Z1917⟩,⟨(R u113 Z2733 113),(R Z5857 u112 112),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3528,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3540,(R (R (R (R Z7214 u24 24) u82 82) u88 88) u122 122),(R u1 Z7 1)⟩,⟨Z758,Z4322,Z758,Z758⟩,⟨(R u102 Z1958 102),Z5062,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2745 113),(R Z5863 u112 112),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3741,(R (R (R Z7546 u24 24) u88 88) u104 104),(R Z167 u36 36)⟩,⟨Z1025,Z4628,Z1025,Z1025⟩,⟨(R u44 Z2140 44),(R Z5218 u112 112),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6168 u74 74) u122 122),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3955,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z4753,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2342,(R Z5393 u112 112),Z2342,Z2342⟩,⟨Z3177,Z6535,Z3177,Z3177⟩⟩,⟨⟨(R u44 Z580 44),Z4126,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u94 (R u92 Z1645 92) 94),Z4920,(R u94 (R u92 Z1645 92) 94),(R u94 (R u92 Z1645 92) 94)⟩,⟨(R u49 Z2544 49),(R Z5643 u112 112),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3323,(R Z6893 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u65 Z30 65)⟩,⟨(R Z810 u112 112),Z4366,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1981,(R Z5084 u112 112),Z1981,Z1981⟩,⟨(R u102 Z2787 102),Z5990,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z211 1),Z3791,(R Z7748 u104 104),(R u1 Z211 1)⟩,⟨Z1072,(R Z4660 u112 112),Z1072,Z1072⟩,⟨Z2156,Z5267,Z2156,Z2156⟩,⟨(R Z2987 u26 26),(R (R Z6232 u82 82) u122 122),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z390,Z4006,Z390,Z390⟩,⟨(R u92 Z1439 92),Z4784,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R Z2369 u38 38),(R Z5412 u112 112),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3224 u122 122),(R Z6604 u104 104),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z656 79),Z4182,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 (R u100 Z1749 100) 102),Z4947,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u49 Z2609 49),Z5733,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3380,(R (R Z6950 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R (R Z7409 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z922,Z4482,Z922,Z922⟩,⟨Z2039,Z5145,Z2039,Z2039⟩,⟨(R u63 Z2821 63),(R (R Z6046 u24 24) u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z258,Z3829,Z258,Z258⟩,⟨Z1129,(R Z4694 u112 112),Z1129,Z1129⟩,⟨(R Z2236 u108 108),Z5302,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3051 127),(R (R (R Z6350 u24 24) u88 88) u89 89),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4046,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z4846,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5461,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),(R Z6712 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4234,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1817,Z5006,Z1817,Z1817⟩,⟨(R Z2668 u36 36),Z5820,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3451,(R (R (R Z7068 u24 24) u74 74) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3692,(R (R Z7527 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z969,Z4534,Z969,Z969⟩,⟨Z2113,(R Z5188 u112 112),Z2113,Z2113⟩,⟨Z2862,(R (R (R Z6115 u24 24) u74 74) u88 88),Z2862,Z2862⟩⟩,⟨⟨(R u102 Z289 102),Z3876,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1248,Z4730,Z1248,Z1248⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z5323 u112 112),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3127 63),(R (R Z6389 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4092,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1550 94),Z4888,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2527 113),Z5498,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R (R Z6779 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4282,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1894 u38 38),Z5041,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u100 Z2693 100),(R Z5843 u112 112),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3496,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,(R (R Z7256 u82 82) u122 122),(R u1 Z18 1)⟩,⟨(R u15 Z762 15),Z4328,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1968 102),Z5068,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2757,(R Z5871 u112 112),Z2757,Z2757⟩⟩,⟨⟨(R u100 Z177 100),Z3756,(R (R (R (R Z7551 u24 24) u88 88) u104 104) u122 122),(R u100 Z177 100)⟩,⟨Z1037,Z4638,Z1037,Z1037⟩,⟨Z2144,Z5235,Z2144,Z2144⟩,⟨(R u49 Z2920 49),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3976,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 Z1427 92),(R Z4764 u112 112),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2347,Z5397,Z2347,Z2347⟩,⟨Z3194,Z6547,Z3194,Z3194⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4142,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4929,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),Z5688,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3327,(R (R Z6904 u82 82) u89 89),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3617,(R (R (R Z7319 u24 24) u88 88) u122 122),Z35⟩,⟨(R u49 (R u1 Z830 1) 49),Z4438,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2002,Z5090,Z2002,Z2002⟩,⟨(R u102 Z2793 102),Z5999,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3795,(R Z7758 u122 122),(R u65 Z221 65)⟩,⟨Z1082,Z4664,Z1082,Z1082⟩,⟨(R (R Z2187 u74 74) u122 122),Z5289,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R Z2991 u26 26),(R Z6244 u89 89),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4022,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1464,(R Z4795 u112 112),Z1464,Z1464⟩,⟨Z2381,Z5416,Z2381,Z2381⟩,⟨(R u63 Z3237 63),(R Z6628 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4189,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1755 102),Z4951,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2622 113),Z5737,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3395,(R (R Z6956 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3663,(R Z7472 u104 104),(R u1 Z89 1)⟩,⟨Z937,Z4494,Z937,Z937⟩,⟨(R (R Z2052 u36 36) u38 38),Z5169,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),Z6070,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3842,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1153 u24 24),Z4702,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,Z5306,Z2241,Z2241⟩,⟨(R u127 Z3062 127),(R (R Z6363 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z470,Z4054,Z470,Z470⟩,⟨(R u94 Z1535 94),(R Z4855 u112 112),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u44 Z2465 44),(R Z5484 u112 112),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3257 127),(R (R Z6717 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4240 u112 112),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u100 Z1860 100),Z5011,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2673 u36 36),Z5825,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3458,(R (R (R Z7087 u24 24) u74 74) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3699,(R (R (R Z7532 u24 24) u88 88) u104 104),Z139⟩,⟨Z980,(R Z4539 u112 112),Z980,Z980⟩,⟨Z2121,Z5196,Z2121,Z2121⟩,⟨Z2880,(R Z6131 u74 74),Z2880,Z2880⟩⟩,⟨⟨Z294,Z3881,Z294,Z294⟩,⟨(R Z1260 u26 26),Z4735,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2303,Z5345,Z2303,Z2303⟩,⟨(R u63 Z3139 63),(R (R Z6394 u24 24) u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4100,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4897,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),(R Z5504 u112 112),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),(R (R Z6797 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4294,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1900 102),Z5046,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2706 49),(R Z5847 u112 112),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3508,(R (R Z7195 u82 82) u104 104),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R Z7290 u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),Z4350,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5072,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2771,(R Z5959 u74 74),Z2771,Z2771⟩⟩,⟨⟨(R u100 Z185 100),Z3762,(R (R (R Z7556 u24 24) u88 88) u122 122),(R u100 Z185 100)⟩,⟨Z1051,Z4646,Z1051,Z1051⟩,⟨(R u44 Z2148 44),Z5256,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u49 Z2932 49),(R Z6200 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z357,Z3984,Z357,Z357⟩,⟨(R u92 (R u90 Z1431 90) 92),Z4773,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2352,Z5401,Z2352,Z2352⟩,⟨(R Z3201 u30 30),Z6571,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z630 15),Z4162,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4934,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2568 113),Z5700,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3357,(R (R Z6918 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R (R (R Z7398 u24 24) u88 88) u89 89),(R u1 Z39 1)⟩,⟨Z876,(R Z4454 u112 112),Z876,Z876⟩,⟨Z2019,Z5097,Z2019,Z2019⟩,⟨(R u102 Z2798 102),Z6019,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3811,(R Z7819 u104 104),(R u65 Z232 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z4672,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u44 Z2192 44),Z5293,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u63 Z3025 63),Z6280,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4030,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1471 u30 30),Z4805,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u102 Z2391 102),Z5447,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3242 63),(R (R Z6650 u104 104) u122 122),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z680,Z4194,Z680,Z680⟩,⟨(R Z1787 u36 36),(R Z4962 u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2633 113),(R Z5747 u112 112),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,Z7032,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3670,(R (R (R (R Z7494 u24 24) u88 88) u89 89) u104 104),(R u1 Z100 1)⟩,⟨Z949,Z4506,Z949,Z949⟩,⟨Z2084,Z5175,Z2084,Z2084⟩,⟨(R u127 Z2846 127),(R Z6076 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z276,Z3854,Z276,Z276⟩,⟨Z1171,(R Z4712 u112 112),Z1171,Z1171⟩,⟨(R u44 Z2248 44),Z5310,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3074 44),(R (R Z6370 u24 24) u88 88),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R Z482 u26 26),Z4060,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z4878,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2510 49),Z5489,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4254,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5033,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u100 Z2683 100),(R Z5834 u112 112),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3464,(R (R (R Z7093 u24 24) u74 74) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z152,Z3726,(R (R Z7537 u24 24) u88 88),Z152⟩,⟨(R (R Z995 u24 24) u28 28),Z4543,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2130,Z5202,Z2130,Z2130⟩,⟨(R Z2884 u24 24),(R Z6140 u74 74),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),Z3895,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1357,Z4745,Z1357,Z1357⟩,⟨Z2319,(R Z5359 u112 112),Z2319,Z2319⟩,⟨(R u127 Z3153 127),(R (R (R Z6400 u24 24) u88 88) u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4108 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4902,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),Z5508,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3295 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4302,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1907 102),(R Z5051 u112 112),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2727 113),Z5851,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3524,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R (R (R Z7307 u24 24) u88 88) u89 89),(R u65 Z26 65)⟩,⟨(R u79 Z786 79),Z4358,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5080,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z2778 u38 38),Z5970,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z194,Z3771,(R (R Z7564 u24 24) u88 88),Z194⟩,⟨Z1063,Z4656,Z1063,Z1063⟩,⟨(R u44 Z2152 44),Z5263,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2976,(R Z6219 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R Z377 u24 24),Z3998,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z4780 u112 112),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2360,Z5406,Z2360,Z2360⟩,⟨(R u94 Z3213 94),Z6588,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4174 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z4941,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2594,(R Z5728 u112 112),Z2594,Z2594⟩,⟨Z3373,Z6942,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u1 Z43 1)⟩,⟨Z887,Z4464,Z887,Z887⟩,⟨(R Z2027 u104 104),Z5120,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2811 63),(R Z6032 u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3817,(R (R Z7832 u104 104) u122 122),(R u65 Z239 65)⟩,⟨(R u94 Z1111 94),Z4684,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u44 Z2199 44),Z5297,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u63 Z3037 63),(R (R Z6296 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4038,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z4809 u112 112),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨Z2401,Z5452,Z2401,Z2401⟩,⟨(R u127 Z3249 127),(R Z6672 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4212,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u100 Z1797 100),Z4984,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2645,Z5751,Z2645,Z2645⟩,⟨Z3420,(R (R Z7051 u74 74) u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3688,(R (R (R (R Z7500 u24 24) u88 88) u89 89) u122 122),(R u65 Z116 65)⟩,⟨Z964,Z4526,Z964,Z964⟩,⟨Z2107,Z5181,Z2107,Z2107⟩,⟨(R u127 Z2852 127),Z6091,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z284,Z3868,Z284,Z284⟩,⟨(R Z1179 u88 88),(R Z4720 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2255 44),Z5316,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u92 Z3106 92),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z512,Z4074,Z512,Z512⟩,⟨(R u94 (R u90 Z1543 90) 94),Z4884,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u49 Z2518 49),Z5493,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R (R Z6757 u82 82) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4266,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1885,Z5037,Z1885,Z1885⟩,⟨(R u100 Z2689 100),(R Z5839 u112 112),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3489,(R (R Z7136 u74 74) u122 122),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3733,(R (R Z7542 u24 24) u88 88),(R Z163 u36 36)⟩,⟨Z1006,Z4550,Z1006,Z1006⟩,⟨Z2135,Z5206,Z2135,Z2135⟩,⟨(R Z2906 u104 104),(R Z6155 u74 74),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3915,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u92 Z1375 92),Z4749,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2328,Z5370,Z2328,Z2328⟩,⟨(R u127 Z3164 127),(R Z6439 u89 89),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z565,Z4116,Z565,Z565⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),Z4914,(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2540 113),(R Z5604 u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,(R Z6867 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z753 79),Z4308,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1923,Z5056,Z1923,Z1923⟩,⟨(R u113 Z2738 113),(R Z5858 u112 112),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3531,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39002 ok39002)
