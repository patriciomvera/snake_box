import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s15386 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008906378532192310) (lf 57349) (lf 57349)) (node (lf 1597507) (lf 828752495416639524) (lf 1597507) (lf 1597507)) (lf 16040943791) (lf 10939367440)) (node (node (lf 1761431) (lf 1062972116733624328) (lf 1761431) (lf 1761431)) (node (lf 12322920488879339945998) (lf 882803389405626418) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 136905775554793) (lf 119859854393396)) (node (node (lf 58827831894059) (lf 1004418177973239864) (lf 58827831894059) (lf 58827831894059)) (node (lf 53332555767885) (lf 1099008059235991644) (lf 53332555767885) (lf 53332555767885)) (lf 8657838145) (lf 138549404860492)) (node (node (lf 1499191) (lf 7453223270889304653832) (lf 1499191) (lf 1499191)) (lf 15638257831) (lf 3162439) (lf 5637767208))) (node (node (node (lf 9597689991) (lf 9150593972437638709312) (lf 9597689991) (lf 9597689991)) (node (lf 15302435010) (lf 909817290588504100) (lf 15302435010) (lf 15302435010)) (lf 1974509) (lf 109964249595944)) (node (node (lf 1564823) (lf 105014367027236) (lf 1564823) (lf 1564823)) (node (lf 50033618214931) (lf 8560181064089500958776) (lf 50033618214931) (lf 50033618214931)) (lf 16980599003) (lf 981884785264377910)) (node (node (lf 1417387) (lf 129755190755388) (lf 1417387) (lf 1417387)) (lf 17181712606) (lf 3285391) (lf 1008926174237950042)) (node (node (lf 66524816023607) (lf 6789167505832317108232) (lf 66524816023607) (lf 66524816023607)) (lf 132506789388489) (lf 3408225) (lf 1116987273641361452))) (node (node (node (lf 13422895238) (lf 1008923970718318668) (lf 13422895238) (lf 13422895238)) (node (lf 40136939708425) (lf 801731999043043366) (lf 40136939708425) (lf 40136939708425)) (lf 68727597867093) (lf 837764099630121004)) (node (node (lf 29140078370853) (lf 1004410480183771174) (lf 29140078370853) (lf 29140078370853)) (node (lf 48934106587207) (lf 1098989367538040892) (lf 48934106587207) (lf 48934106587207)) (lf 140754468946156) (lf 1116994973108994106)) (node (node (lf 16174669997) (lf 1044943978019749958) (lf 16174669997) (lf 16174669997)) (lf 1892515) (lf 3227941) (lf 837764092583575592)) (node (node (lf 67624059232299) (lf 8560172030501967134728) (lf 67624059232299) (lf 67624059232299)) (lf 16040943819) (lf 3178861) (lf 864791188308672564))) (node (node (node (lf 11745222791) (lf 860277697908342792) (lf 11745222791) (lf 11745222791)) (node (lf 50033081294923) (lf 801734196187250730) (lf 50033081294923) (lf 50033081294923)) (lf 8121147447) (lf 95668451049518)) (node (node (lf 1035923583015338118) (lf 1004411579963850794) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 66526426865737) (lf 1044942872669519940) (lf 66526426865737) (lf 66526426865737)) (lf 2023647) (lf 1080971125838446656)) (node (node (lf 133603213631667) (lf 12818546776) (lf 133603213631667) (lf 133603213631667)) (lf 15906709733) (lf 3359035) (lf 136347495333928)) (node (node (lf 95509714830349899919687724) (lf 747687702123823140) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 139104396091621) (lf 3539325) (lf 119852807913524)))) (node (node (node (node (lf 1335431) (lf 7379562422871689527354) (lf 1335431) (lf 1335431)) (node (lf 680003) (lf 9002839860469435924516) (lf 680003) (lf 680003)) (lf 1974385) (lf 123158389325840)) (node (node (lf 1515671) (lf 860285396368900132) (lf 1515671) (lf 1515671)) (node (lf 8781650092016033906830) (lf 1062947375842787378) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136905641238713) (lf 136350381572148)) (node (node (lf 102815948431499) (lf 1044940129259290680) (lf 102815948431499) (lf 102815948431499)) (lf 794719) (lf 17249050817) (lf 117660831105108)) (node (node (lf 93696104730989123407855638) (lf 8560027915313891016712) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16577781927) (lf 3162443) (lf 117653516222504))) (node (node (node (lf 11208351879) (lf 1117002666804412488) (lf 11208351879) (lf 11208351879)) (node (lf 98531217785703672605851654) (lf 90166128214052) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7852679251) (lf 13086916648)) (node (node (lf 6509830161) (lf 1044940127917113380) (lf 6509830161) (lf 6509830161)) (node (lf 133055269986498) (lf 101161244491832) (lf 133055269986498) (lf 133055269986498)) (lf 16846250203) (lf 1080971125167358006)) (node (node (lf 15906218149) (lf 1004418178778546244) (lf 15906218149) (lf 15906218149)) (lf 942187) (lf 3482023) (lf 1080987066810892384)) (node (node (lf 66524279119913) (lf 7231952413996934955016) (lf 66524279119913) (lf 66524279119913)) (lf 1080992019110461640) (lf 3514795) (lf 981879282807177260))) (node (node (node (lf 1400971) (lf 963883575726997582) (lf 1400971) (lf 1400971)) (node (lf 57730333745221) (lf 8560118003799113007142) (lf 57730333745221) (lf 57730333745221)) (lf 112434528969722038816768052) (lf 107213927120940)) (node (node (lf 88255274378863047984037892) (lf 105014501244966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 999917328870719638) (lf 127550328864828) (lf 999917328870719638) (lf 999917328870719638)) (lf 974959) (lf 107215269232704)) (node (node (lf 131954281660588) (lf 1099000917913403462) (lf 131954281660588) (lf 131954281660588)) (lf 1990819) (lf 3162407) (lf 1008900880973791272)) (node (node (lf 1126004372998078634) (lf 909801897425715208) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1941613) (lf 3457393) (lf 900825483422728244))) (node (node (node (lf 1224996691971784712) (lf 860285394489851912) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 99740291233316286277107722) (lf 801734198334734378) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16712130803) (lf 1080959579020197934)) (node (node (lf 22542605918217) (lf 1004403883919212594) (lf 22542605918217) (lf 22542605918217)) (node (lf 104576584825608357357961242) (lf 9003074065242245660740) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1827007) (lf 109964249694280)) (node (node (lf 133053390676130) (lf 129757338239064) (lf 133053390676130) (lf 133053390676130)) (lf 16443613413) (lf 3350935) (lf 100061195714600)) (node (node (lf 516151) (lf 8560036937906308562980) (lf 516151) (lf 516151)) (lf 9298240007368016167084) (lf 3539327) (lf 1008923970718318644)))) (node (node (node (node (lf 106663500660870) (lf 1135009369000935482) (lf 106663500660870) (lf 106663500660870)) (node (lf 1728707) (lf 1062939679261163556) (lf 1728707) (lf 1728707)) (lf 1657395039200723048) (lf 138551552344080)) (node (node (lf 6107389979) (lf 105014366797860) (lf 6107389979) (lf 6107389979)) (node (lf 16175079625) (lf 101160975827000) (lf 16175079625) (lf 16175079625)) (lf 1153058410315186360) (lf 837769597188259894)) (node (node (lf 8633859947400709554314) (lf 108864469516348) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1843423) (lf 17248952545) (lf 136352529055828)) (node (node (lf 9076653869361651925142) (lf 6789149491433807593480) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 62129454243881) (lf 3408207) (lf 1008923970718318632))) (node (node (node (lf 13356032135) (lf 9150593976835685220424) (lf 13356032135) (lf 13356032135)) (node (lf 8486466157489772093634) (lf 1044925280483508260) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16846332147) (lf 123158389325864)) (node (node (lf 319523) (lf 860285396503117862) (lf 319523) (lf 319523)) (node (lf 48933972369477) (lf 909834881834975292) (lf 48933972369477) (lf 48933972369477)) (lf 68727329366077) (lf 900822190994817082)) (node (node (lf 11142328850567594852390) (lf 1044957722250641476) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1892581) (lf 3375377) (lf 1135030262339436640)) (node (node (lf 136902151184567) (lf 882780298319200264) (lf 136902151184567) (lf 136902151184567)) (lf 1925227) (lf 3228003) (lf 1116987273641623596))) (node (node (node (lf 1417355) (lf 1135024762163740756) (lf 1417355) (lf 1417355)) (node (lf 13490512069) (lf 1098969576328626214) (lf 13490512069) (lf 13490512069)) (lf 1135043461982863588) (lf 95668450787374)) (node (node (lf 125355869642914) (lf 1062954526560845862) (lf 125355869642914) (lf 125355869642914)) (node (lf 53332287348821) (lf 134148203970620) (lf 53332287348821) (lf 53332287348821)) (lf 2105583) (lf 107215269298240)) (node (node (lf 16107700396) (lf 1044946177043005514) (lf 16107700396) (lf 16107700396)) (lf 7315726437) (lf 3440943) (lf 105557411659816)) (node (node (lf 35738222026797) (lf 1044909887320686600) (lf 35738222026797) (lf 35738222026797)) (lf 110016824881924623630630988) (lf 3277173) (lf 1135017065582231604))) (node (node (node (lf 149535729000456) (lf 891817738707189768) (lf 149535729000456) (lf 149535729000456)) (node (lf 1053962173196812426) (lf 1062942977796276266) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16577880247) (lf 102265520603188)) (node (node (lf 57727112241161) (lf 105015306551346) (lf 57727112241161) (lf 57727112241161)) (node (lf 137453853434058) (lf 945866978596896842) (lf 137453853434058) (lf 137453853434058)) (lf 8658067569) (lf 1135017068199903304)) (node (node (lf 64325255864371) (lf 129757338239068) (lf 64325255864371) (lf 64325255864371)) (lf 16443547813) (lf 3506497) (lf 105558753935400)) (node (node (lf 1564855) (lf 765702100633337892) (lf 1564855) (lf 1564855)) (lf 1957999) (lf 95668450738192) (lf 1135030259721961524)))) (node (node (node (node (lf 1105927) (lf 9298059838636526469184) (lf 1105927) (lf 1105927)) (node (lf 97926681115943859833552900) (lf 882795692824231972) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1974511) (lf 100066497314856)) (node (node (lf 221199) (lf 1004411579561197604) (lf 221199) (lf 221199)) (node (lf 16107962574) (lf 882806687940509752) (lf 16107962574) (lf 16107962574)) (lf 8389615675) (lf 100066497495094)) (node (node (lf 59926403964965) (lf 12818513980) (lf 59926403964965) (lf 59926403964965)) (lf 12986944728738600517664) (lf 3187075) (lf 1008923977362178134)) (node (node (lf 35737953558581) (lf 747672311108517896) (lf 35737953558581) (lf 35737953558581)) (lf 108807751456828358694338600) (lf 3391835) (lf 1135030259721961512))) (node (node (node (lf 22541129293829) (lf 123151745450060) (lf 22541129293829) (lf 22541129293829)) (node (lf 8486466157489704943750) (lf 6567806593440074252326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16309182643) (lf 138549404860456)) (node (node (lf 1368227) (lf 1004403883113906214) (lf 1368227) (lf 1368227)) (node (lf 64327135158341) (lf 1098986069003108412) (lf 64327135158341) (lf 64327135158341)) (lf 139105067245805) (lf 107214866645050)) (node (node (lf 11745452175) (lf 1004413780866187334) (lf 11745452175) (lf 11745452175)) (lf 1876131) (lf 3473695) (lf 1135043456478969976)) (node (node (lf 1531963) (lf 7453367386077380771848) (lf 1531963) (lf 1531963)) (lf 16040960235) (lf 3178857) (lf 819750793317351470))) (node (node (node (lf 5301739535) (lf 1135030259721961556) (lf 5301739535) (lf 5301739535)) (node (lf 13490495625) (lf 1098969576328855590) (lf 13490495625) (lf 13490495625)) (lf 138554908754148) (lf 864786796906020910)) (node (node (lf 88859811084653856798556166) (lf 860285396771553322) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 66526963769431) (lf 8560181070686570725444) (lf 66526963769431) (lf 66526963769431)) (lf 2056431) (lf 981891934036115520)) (node (node (lf 63225878454323) (lf 122609640079442) (lf 63225878454323) (lf 63225878454323)) (lf 7315693605) (lf 3424567) (lf 5637570600)) (node (node (lf 68723570860077) (lf 9003056017858387312648) (lf 68723570860077) (lf 68723570860077)) (lf 110016824868412175078228012) (lf 3539321) (lf 136347495530548))) (node (node (node (lf 3691175955) (lf 105012488011784) (lf 3691175955) (lf 3691175955)) (node (lf 59929625469003) (lf 97862440943666) (lf 59929625469003) (lf 59929625469003)) (lf 66528306077753) (lf 113262784528436)) (node (node (lf 57728185999369) (lf 105015708975160) (lf 57728185999369) (lf 57728185999369)) (node (lf 68725987057755) (lf 9003074072938827055186) (lf 68725987057755) (lf 68725987057755)) (lf 8658034785) (lf 117660831105100)) (node (node (lf 33538930286629) (lf 6272631650169745866760) (lf 33538930286629) (lf 33538930286629)) (lf 7047274567) (lf 3195205) (lf 963880277192015912)) (node (node (lf 96718788228421268288241696) (lf 801730899531415588) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16175194347) (lf 100066497314832) (lf 7379562420672666271798))))) (node (node (node (node (node (lf 90119) (lf 1116992771199762486) (lf 90119) (lf 90119)) (node (lf 565315) (lf 828752497295687716) (lf 565315) (lf 565315)) (lf 16040911055) (lf 119857706909712)) (node (node (lf 12282159239) (lf 860278799299035172) (lf 12282159239) (lf 12282159239)) (node (lf 13893198023) (lf 891810588660383794) (lf 13893198023) (lf 13893198023)) (lf 136905775554745) (lf 123156241842228)) (node (node (lf 90068884478223274941366282) (lf 105015709204536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 68725987057749) (lf 17249050873) (lf 1008919577168183374)) (node (node (lf 65424767508519) (lf 7748371176069194350600) (lf 65424767508519) (lf 65424767508519)) (lf 16040911047) (lf 3211591) (lf 119852807847976))) (node (node (node (lf 10134560903) (lf 963880277192114248) (lf 10134560903) (lf 10134560903)) (node (lf 1630279) (lf 945846087607533604) (lf 1630279) (lf 1630279)) (lf 1974505) (lf 10939367464)) (node (node (lf 1826967) (lf 122606553071652) (lf 1826967) (lf 1826967)) (node (lf 102158438002440724053245970) (lf 909828285704781880) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16980598971) (lf 1008906383028650038)) (node (node (lf 11611234469) (lf 891820491177246788) (lf 11611234469) (lf 11611234469)) (lf 843877) (lf 3293443) (lf 1008926176385433690)) (node (node (lf 66524279136297) (lf 765686707470549000) (lf 66524279136297) (lf 66524279136297)) (lf 136904835899593) (lf 3440993) (lf 6863008545114027376684))) (node (node (node (lf 1138699) (lf 1008926169741606988) (lf 1138699) (lf 1138699)) (node (lf 57730333745223) (lf 8560090982201348735014) (lf 57730333745223) (lf 57730333745223)) (lf 68727597867061) (lf 864785697394393132)) (node (node (lf 29139809902597) (lf 1004411579695415334) (lf 29139809902597) (lf 29139809902597)) (node (lf 103367511432038939215052822) (lf 115454627168316) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 139105000128748) (lf 1135009371618508858)) (node (node (lf 16174817455) (lf 1044957722384859206) (lf 16174817455) (lf 16174817455)) (lf 1925315) (lf 3260709) (lf 864785690750451752)) (node (node (lf 94905178124558541550665754) (lf 891787498916200456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16846250187) (lf 3244397) (lf 1116992771199516724))) (node (node (node (lf 13892706439) (lf 860278797419986952) (lf 13892706439) (lf 13892706439)) (node (lf 58829174317131) (lf 7231925411090868355114) (lf 58829174317131) (lf 58829174317131)) (lf 7986896951) (lf 981880387217866798)) (node (node (lf 1035927981061849222) (lf 105014769680426) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 66526963769417) (lf 1062957271447437380) (lf 66526963769417) (lf 66526963769417)) (lf 2023615) (lf 1116999922857476160)) (node (node (lf 102266796662946) (lf 14966030424) (lf 102266796662946) (lf 102266796662946)) (lf 16443580645) (lf 3506491) (lf 138546787024936)) (node (node (lf 11658900734477227950124) (lf 7748380198661611896868) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 139104396091565) (lf 3359103) (lf 123151745450036)))) (node (node (node (node (lf 1597575) (lf 864793388674187322) (lf 1597575) (lf 1597575)) (node (lf 1614019) (lf 90165859549220) (lf 1614019) (lf 1614019)) (lf 13577380161132323242088) (lf 131952334995472)) (node (node (lf 12416376969) (lf 1004400584444756004) (lf 12416376969) (lf 12416376969)) (node (lf 15101190345) (lf 1098976173398622258) (lf 15101190345) (lf 15101190345)) (lf 1153058410315284712) (lf 136352529055796)) (node (node (lf 129205167038635) (lf 1062972119954849848) (lf 129205167038635) (lf 129205167038635)) (lf 778331) (lf 17249018097) (lf 119859854393428)) (node (node (lf 101717107957927) (lf 8707601867903835865096) (lf 101717107957927) (lf 101717107957927)) (lf 15503777959) (lf 3293515) (lf 123151745450024))) (node (node (node (lf 13355835527) (lf 1135017065582329928) (lf 13355835527) (lf 13355835527)) (node (lf 98531217821732469624815622) (lf 1044925280483475492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7852679219) (lf 117660831105064)) (node (node (lf 6510092321) (lf 1062954526426628132) (lf 6510092321) (lf 6510092321)) (node (lf 133055538421954) (lf 1044936275599753272) (lf 133055538421954) (lf 133055538421954)) (lf 16846250171) (lf 1135007172595253302)) (node (node (lf 1941677) (lf 122608700555332) (lf 1941677) (lf 1941677)) (lf 942147) (lf 3211529) (lf 1080987068958376032)) (node (node (lf 66524816023593) (lf 828737104132898824) (lf 66524816023593) (lf 66524816023593)) (lf 1117020816129425608) (lf 3539297) (lf 1008900880974053420))) (node (node (node (lf 1663115) (lf 981902372551442516) (lf 1663115) (lf 1663115)) (node (lf 48933166948361) (lf 8707691956389057855526) (lf 48933166948361) (lf 48933166948361)) (lf 112434676543674628493180980) (lf 1008900885470511148)) (node (node (lf 88255274414891845003001860) (lf 122606687289382) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1108007568553951382) (lf 129749620555836) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 115457138689183988937637950) (lf 927847087293972544)) (node (node (lf 16107552940) (lf 1004418179181199434) (lf 16107552940) (lf 16107552940)) (lf 1597603) (lf 3162411) (lf 95661001654312)) (node (node (lf 137451705688242) (lf 8560199052099731406856) (lf 137451705688242) (lf 137451705688242)) (lf 62129722712141) (lf 3482023) (lf 1116998268757737524))) (node (node (node (lf 149534722342920) (lf 105012487749640) (lf 149534722342920) (lf 149534722342920)) (node (lf 1053962173398212802) (lf 828755793951522858) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16712130791) (lf 1116988376039227438)) (node (node (lf 57727112241189) (lf 882810542271004722) (lf 57727112241189) (lf 57727112241189)) (node (lf 104576584825608357357895706) (lf 1044943972181147718) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445859000902036996286) (lf 963880284506996808)) (node (node (lf 1089973376620322978) (lf 134153237332056) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 15906676933) (lf 3375425) (lf 1116992771199516712)) (node (node (lf 516143) (lf 8707610890496253411364) (lf 516143) (lf 516143)) (lf 1080994218402152620) (lf 109964249595939) (lf 1117010363385823284)))) (node (node (node (node (lf 2483101701) (lf 900825484228100160) (lf 2483101701) (lf 2483101701)) (node (lf 46734412161093) (lf 1098968476816998436) (lf 46734412161093) (lf 46734412161093)) (lf 1657395039200706664) (lf 94568939094056)) (node (node (lf 270359) (lf 882810541331480612) (lf 270359) (lf 270359)) (node (lf 131956429406408) (lf 1098979471933276216) (lf 131956429406408) (lf 131956429406408)) (lf 1153058410180968632) (lf 864791194952532022)) (node (node (lf 8633913991695749628042) (lf 122608834625596) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1827035) (lf 17248952513) (lf 138551552344148)) (node (node (lf 9076653869361651826838) (lf 747672308961034248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 66528037642281) (lf 3490127) (lf 1117010363385823272))) (node (node (node (lf 7305658333200028598407) (lf 9298276015816687157320) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7896134315035445444742) (lf 1098968476817260580) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16443662547) (lf 131952334995496)) (node (node (lf 352291) (lf 801731999512805414) (lf 352291) (lf 352291)) (node (lf 64327403610195) (lf 107758045659196) (lf 64327403610195) (lf 64327403610195)) (lf 68727329235005) (lf 900827140340645946)) (node (node (lf 11142328850567594852366) (lf 1062957277017636932) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1925349) (lf 3457297) (lf 1135030264486920288)) (node (node (lf 16711622839) (lf 74772696760328) (lf 16711622839) (lf 16711622839)) (lf 7315742795) (lf 3260771) (lf 8265105209906579554348))) (node (node (node (lf 1409162) (lf 1008926169741606996) (lf 1409162) (lf 1409162)) (node (lf 110514274869385) (lf 7748515307749944885286) (lf 110514274869385) (lf 110514274869385)) (lf 1135043461982863588) (lf 107214061076526)) (node (node (lf 125355869642914) (lf 1062972118746890278) (lf 125355869642914) (lf 125355869642914)) (node (lf 48934106603593) (lf 7453376426261984362564) (lf 48934106603593) (lf 48934106603593)) (lf 2105567) (lf 963875884313002048)) (node (node (lf 1466419) (lf 1044957722653294666) (lf 1466419) (lf 1466419)) (lf 7047258181) (lf 3457327) (lf 109955995041832)) (node (node (lf 68723839311931) (lf 1098953083654438920) (lf 68723839311931) (lf 68723839311931)) (lf 110016824881924623630630956) (lf 3342709) (lf 5637767220))) (node (node (node (lf 3422740499) (lf 1004411577682149384) (lf 3422740499) (lf 3422740499)) (node (lf 8634058124478159274122) (lf 828760191998033970) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577650871) (lf 105564055535668)) (node (node (lf 31338833158153) (lf 122607492595762) (lf 31338833158153) (lf 31338833158153)) (node (lf 1126021967331868874) (lf 115454895652946) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 8658067553) (lf 1135017070347386952)) (node (node (lf 33538661834789) (lf 1062977068226936936) (lf 33538661834789) (lf 33538661834789)) (lf 15369543845) (lf 3522881) (lf 1116998268757737512)) (node (node (lf 1564847) (lf 765702102512386084) (lf 1564847) (lf 1564847)) (lf 7584211023) (lf 107214061027344) (lf 1117024657037197364)))) (node (node (node (node (lf 2617319431) (lf 963875879145603136) (lf 2617319431) (lf 2617319431)) (node (lf 13423386818) (lf 8560172045895129923620) (lf 13423386818) (lf 13423386818)) (lf 16175177961) (lf 102265520603176)) (node (node (lf 188431) (lf 909832139095752740) (lf 188431) (lf 188431)) (node (lf 131956429406408) (lf 882806688208945208) (lf 131956429406408) (lf 131956429406408)) (lf 8255135803) (lf 927841589735833654)) (node (node (lf 59927477723179) (lf 14965997628) (lf 59927477723179) (lf 59927477723179)) (lf 106390194929471084095537184) (lf 3219847) (lf 1080981571400237142)) (node (node (lf 31339772813353) (lf 8560036922513145774088) (lf 31339772813353) (lf 31339772813353)) (lf 108807751488355205353373736) (lf 3490139) (lf 1135043453861691432))) (node (node (node (lf 40134926016521) (lf 136347495596108) (lf 40134926016521) (lf 40134926016521)) (node (lf 1646665) (lf 765703200144965670) (lf 1646665) (lf 1646665)) (lf 2007157) (lf 783720904101576748)) (node (node (lf 1400995) (lf 105014501015590) (lf 1400995) (lf 1400995)) (node (lf 51133264076869) (lf 111056580591676) (lf 51133264076869) (lf 51133264076869)) (lf 1153060609606975724) (lf 981886984287633466)) (node (node (lf 11745419407) (lf 1004418178912763974) (lf 11745419407) (lf 11745419407)) (lf 1925351) (lf 3490079) (lf 1135043458626453624)) (node (node (lf 33539064487979) (lf 7748515291257270468616) (lf 33539064487979) (lf 33539064487979)) (lf 16846266603) (lf 3211625) (lf 837765192095268910))) (node (node (node (lf 5301985295) (lf 1135043453861691476) (lf 5301985295) (lf 5301985295)) (node (lf 15638012041) (lf 1044926379995136038) (lf 15638012041) (lf 15638012041)) (lf 138555110105316) (lf 878307492130979886)) (node (node (lf 88859811120682653817520134) (lf 105014769451050) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 66526426882121) (lf 945863679793578052) (lf 66526426882121) (lf 66526426882121)) (lf 2056415) (lf 1008911880586788928)) (node (node (lf 63225610002451) (lf 122609640112210) (lf 63225610002451) (lf 63225610002451)) (lf 7852564549) (lf 3473719) (lf 117653515960360)) (node (node (lf 35738221977645) (lf 6272640672762163413028) (lf 35738221977645) (lf 35738221977645)) (lf 110016824881924623227781164) (lf 3187075) (lf 138546787221556))) (node (node (node (lf 3691175943) (lf 122604674056200) (lf 3691175943) (lf 3691175943)) (node (lf 59929625468997) (lf 97862709379122) (lf 59929625468997) (lf 59929625468997)) (lf 66527500640313) (lf 13086916660)) (node (node (lf 1400875) (lf 1004410481391730744) (lf 1400875) (lf 1400875)) (node (lf 51133398294605) (lf 134148203970648) (lf 51133398294605) (lf 51133398294605)) (lf 8658034753) (lf 119859854393420)) (node (node (lf 64325524332597) (lf 6567779555349635563528) (lf 64325524332597) (lf 64325524332597)) (lf 7047274535) (lf 3227973) (lf 1008916274136809512)) (node (node (lf 11806492703664705601568) (lf 801730899799851044) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16175194343) (lf 102265520603152) (lf 864791189650931766))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9150548930943806783542) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 581699) (lf 8560118002699601379364) (lf 581699) (lf 581699)) (lf 16040911023) (lf 119859854393360)) (node (node (lf 14429905047) (lf 1004393987374891044) (lf 14429905047) (lf 14429905047)) (node (lf 13893197967) (lf 909824987169898546) (lf 13893197967) (lf 13893197967)) (lf 141303956283625) (lf 123158389325876)) (node (node (lf 90068884532266470469812234) (lf 122607895248952) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 68725987057741) (lf 17249050865) (lf 1008919579315667022)) (node (node (lf 93694038668630720082395158) (lf 738665111585325064) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16040911015) (lf 3293511) (lf 123151745384488))) (node (node (node (lf 11208302727) (lf 981894675970031688) (lf 11208302727) (lf 11208302727)) (node (lf 47834058006599) (lf 945846087875969060) (lf 47834058006599) (lf 47834058006599)) (lf 2105585) (lf 13086851112)) (node (node (lf 122058542596238) (lf 105014367060004) (lf 122058542596238) (lf 122058542596238)) (node (lf 1089990970954113218) (lf 945857082723811384) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16846315739) (lf 1008913531129298998)) (node (node (lf 15906218155) (lf 1004411581708681284) (lf 15906218155) (lf 15906218155)) (lf 876645) (lf 3318163) (lf 1117012567442522202)) (node (node (lf 35737953542185) (lf 801715506368626696) (lf 35737953542185) (lf 35737953542185)) (lf 136905372803273) (lf 3473761) (lf 837764094328520748))) (node (node (node (lf 5033517067) (lf 1135026961187029068) (lf 5033517067) (lf 5033517067)) (node (lf 48933166964745) (lf 9002812839971183280166) (lf 48933166964745) (lf 48933166964745)) (lf 66528305913909) (lf 900827139401121836)) (node (node (lf 55528894308389) (lf 1004413778718703654) (lf 55528894308389) (lf 55528894308389)) (node (lf 118211661586583) (lf 1098993765584617532) (lf 118211661586583) (lf 118211661586583)) (lf 140754468897004) (lf 900827140743299136)) (node (node (lf 16174817453) (lf 1062958376529264710) (lf 16174817453) (lf 16174817453)) (lf 1925283) (lf 3309861) (lf 94563100622888)) (node (node (lf 94905178124558541550600218) (lf 8560181037701221892104) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15772246187) (lf 3285391) (lf 900822184887795764))) (node (node (node (lf 13892968591) (lf 1004393985495842824) (lf 13892968591) (lf 13892968591)) (node (lf 50033081278475) (lf 7453286339975785627690) (lf 50033081278475) (lf 50033081278475)) (lf 7986798647) (lf 1008901984982138926)) (node (node (lf 8486322024707295297670) (lf 122606955757610) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1794139) (lf 1098986069003272260) (lf 1794139) (lf 1794139)) (lf 1958111) (lf 1135012670153392192)) (node (node (lf 1089973376620322978) (lf 127558314950744) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 15638241477) (lf 3244349) (lf 864791188308672552)) (node (node (lf 532543) (lf 747687704002871332) (lf 532543) (lf 532543)) (lf 139104127590573) (lf 3383707) (lf 136347495596084)))) (node (node (node (node (lf 1335435) (lf 9298059835337991585850) (lf 1335435) (lf 1335435)) (node (lf 1630403) (lf 90166127984676) (lf 1630403) (lf 1630403)) (lf 1657386792662171752) (lf 136350381572112)) (node (node (lf 1515657) (lf 860288694903832612) (lf 1515657) (lf 1515657)) (node (lf 16174932169) (lf 1098976173398655026) (lf 16174932169) (lf 16174932169)) (lf 1153058410315284664) (lf 138549404860468)) (node (node (lf 6862972516324592599178) (lf 107764957872188) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 778327) (lf 17249018081) (lf 123158389325908)) (node (node (lf 7010591510958326464662) (lf 9002749773083725561864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9076870068535266164902) (lf 3391821) (lf 136347495596072))) (node (node (node (lf 11208417415) (lf 8265105225299742343240) (lf 11208417415) (lf 11208417415)) (node (lf 118211393167559) (lf 1062939679261392932) (lf 118211393167559) (lf 118211393167559)) (lf 7718199347) (lf 119857706909736)) (node (node (lf 1335331) (lf 1062972118612672548) (lf 1335331) (lf 1335331)) (node (lf 1089990970954113218) (lf 1062950674377670712) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16846119099) (lf 864793393975787578)) (node (node (lf 15906218149) (lf 122608700588100) (lf 15906218149) (lf 15906218149)) (lf 942115) (lf 3293449) (lf 1117015863829921888)) (node (node (lf 11511308769138242404392) (lf 8560117987306438590472) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 1117024664621465800) (lf 3162467) (lf 963864884029325356))) (node (node (node (lf 11476787339) (lf 1008923970718318676) (lf 11476787339) (lf 11476787339)) (node (lf 57729259970569) (lf 1044926379994873894) (lf 57729259970569) (lf 57729259970569)) (lf 139104933028083) (lf 1116987276527599660)) (node (node (lf 88255274414894044026257412) (lf 122606687322150) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1108007568553853078) (lf 134148203937852) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2105595) (lf 927848738507571264)) (node (node (lf 131954281660588) (lf 122609103208522) (lf 131954281660588) (lf 131954281660588)) (lf 8929278100447367282850) (lf 3309867) (lf 100059182432296)) (node (node (lf 137451705688234) (lf 945830694444744712) (lf 137451705688234) (lf 137451705688234)) (lf 68727060930637) (lf 3506545) (lf 109956800512052))) (node (node (node (lf 149535729000462) (lf 882810539452432392) (lf 149535729000462) (lf 149535729000462)) (node (lf 981897982089117834) (lf 828755795830571050) (lf 981897982089117834) (lf 981897982089117834)) (lf 16712130775) (lf 1135002774548742190)) (node (node (lf 31338833174537) (lf 891817741525762098) (lf 31338833174537) (lf 31338833174537)) (node (lf 122060489244874) (lf 1098987168514900038) (lf 122060489244874) (lf 122060489244874)) (lf 2105473) (lf 981894683016511560)) (node (node (lf 33538930286643) (lf 127558314950748) (lf 33538930286643) (lf 33538930286643)) (lf 15906676901) (lf 3440961) (lf 900822184887795752)) (node (node (lf 1581247) (lf 9002758795676143108132) (lf 1581247) (lf 1581247)) (lf 1135039063399415980) (lf 10939367491) (lf 1117012562409111604)))) (node (node (node (node (lf 4630585349) (lf 7896107289032050409536) (lf 4630585349) (lf 4630585349)) (node (lf 97926681079912863791333380) (lf 7305793448880598712356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16175194349) (lf 95668450738216)) (node (node (lf 270351) (lf 1004410480049553444) (lf 270351) (lf 270351)) (node (lf 15034073288) (lf 7305793459875714990136) (lf 15034073288) (lf 15034073288)) (lf 2056315) (lf 878307492667850806)) (node (node (lf 1417261) (lf 122609103093820) (lf 1417261) (lf 1417261)) (lf 1827031) (lf 17248821441) (lf 981902377450422358)) (node (node (lf 9076653868811560468630) (lf 7453232278088559411208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 62129453998121) (lf 3277139) (lf 1008926169741606952))) (node (node (node (lf 1122313) (lf 117653516222540) (lf 1122313) (lf 1122313)) (node (lf 8486430125394151096454) (lf 8707908128071660404772) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16443662515) (lf 131954482479144)) (node (node (lf 417827) (lf 1004400584578973734) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 107758314094652) (lf 51132995625029) (lf 51132995625029)) (lf 68726792364093) (lf 102265520750650)) (node (node (lf 11142328850567594819598) (lf 1062972120760156228) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1990885) (lf 3490065) (lf 1117024662070427760)) (node (node (lf 16711688377) (lf 1044909887320457224) (lf 16711688377) (lf 16711688377)) (lf 7315742763) (lf 3309923) (lf 9150548925446248644652))) (node (node (node (lf 1171471) (lf 1135026961187029076) (lf 1171471) (lf 1171471)) (node (lf 13490512009) (lf 945847187387596838) (lf 13490512009) (lf 13490512009)) (lf 138555110105330) (lf 819750800632234030)) (node (node (lf 1368103) (lf 1098983323579875366) (lf 1368103) (lf 1368103)) (node (lf 66526426882133) (lf 891820484265033796) (lf 66526426882133) (lf 66526426882133)) (lf 2105535) (lf 963877535526600768)) (node (node (lf 32439284441139) (lf 1062972121162809418) (lf 32439284441139) (lf 32439284441139)) (lf 7047258149) (lf 3506479) (lf 5100699688)) (node (node (lf 33539064504365) (lf 1044909887320719368) (lf 33539064504365) (lf 33539064504365)) (lf 110016382146554406048989228) (lf 3252619) (lf 119852807847988))) (node (node (node (lf 5570453523) (lf 909832137216704520) (lf 5570453523) (lf 5570453523)) (node (lf 51132458688581) (lf 828760193877082162) (lf 51132458688581) (lf 51132458688581)) (lf 2039929) (lf 109964249595956)) (node (node (lf 57728185999397) (lf 1044940128856637490) (lf 57728185999397) (lf 57728185999397)) (node (lf 53332555817045) (lf 1062964968028831826) (lf 53332555817045) (lf 53332555817045)) (lf 8658067521) (lf 10939433036)) (node (node (lf 64325524299827) (lf 1099005865245966440) (lf 64325524299827) (lf 64325524299827)) (lf 9003074085041038983332) (lf 3547567) (lf 109956263641128)) (node (node (lf 1581121) (lf 6789203550022498926628) (lf 1581121) (lf 1581121)) (lf 7584210991) (lf 10939170832) (lf 1135043453861691444)))) (node (node (node (node (lf 4764803079) (lf 1116998268757901376) (lf 4764803079) (lf 4764803079)) (node (lf 125357748953282) (lf 891802892078989348) (lf 125357748953282) (lf 125357748953282)) (lf 16175177961) (lf 105564055535656)) (node (node (lf 86441664369572614215221262) (lf 1004413778584485924) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16107962568) (lf 8560172056890246201400) (lf 16107962568) (lf 16107962568)) (lf 16980599027) (lf 107214598209590)) (node (node (lf 59927477723173) (lf 14966030396) (lf 59927477723173) (lf 59927477723173)) (lf 12987084341976450695200) (lf 3227907) (lf 1117010368419266646)) (node (node (lf 66524279136309) (lf 8707610875103090622472) (lf 66524279136309) (lf 66524279136309)) (lf 132506789404873) (lf 3318163) (lf 6862972516317008347180))) (node (node (node (lf 9740205152082650513412) (lf 138546787287116) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 48933166964805) (lf 801731997163995174) (lf 48933166964805) (lf 48933166964805)) (lf 66528306159701) (lf 94568939159596)) (node (node (lf 1466531) (lf 122606687060006) (lf 1466531) (lf 1466531)) (node (lf 64327403610181) (lf 111056849027132) (lf 64327403610181) (lf 64327403610181)) (lf 1153060609606975724) (lf 1008908582051905594)) (node (node (lf 8781505959233624260750) (lf 122608834773062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1990887) (lf 3178789) (lf 136347495333904)) (node (node (lf 33539064487963) (lf 882780299661443080) (lf 33539064487963) (lf 33539064487963)) (lf 15906726091) (lf 3309929) (lf 1116988373152989230))) (node (node (node (lf 11745222795) (lf 8265123247394833252438) (lf 11745222795) (lf 11745222795)) (node (lf 1044945627757707400) (lf 8707908129171172032550) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2023543) (lf 900815593925050414)) (node (node (lf 819750800901554310) (lf 882810541734133802) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53332287332425) (lf 8707809066472044118084) (lf 53332287332425) (lf 53332287332425)) (lf 2056383) (lf 1008913531800387648)) (node (node (lf 63225878437907) (lf 1044957723190165586) (lf 63225878437907) (lf 63225878437907)) (lf 7852564517) (lf 3522871) (lf 119852807651368)) (node (node (lf 68723839311925) (lf 6567788577942053109796) (lf 68723839311925) (lf 68723839311925)) (lf 139104396091627) (lf 3219847) (lf 1117005965339246644))) (node (node (node (lf 1237127) (lf 1044940126038065160) (lf 1237127) (lf 1237127)) (node (lf 1495254456089550922) (lf 1044932977064640562) (lf 1495254456089550922) (lf 1495254456089550922)) (lf 113643749955258445950812216) (lf 117660831105076)) (node (node (lf 32438747504683) (lf 1004411580903374904) (lf 32438747504683) (lf 32438747504683)) (node (lf 68725718605909) (lf 1099005860212703320) (lf 68725718605909) (lf 68725718605909)) (lf 8657969249) (lf 123156241842252)) (node (node (lf 64325255864357) (lf 6789140484234552836104) (lf 64325255864357) (lf 64325255864357)) (lf 6912794663) (lf 3293509) (lf 1117002666804314152)) (node (node (lf 11806492703664705568800) (lf 8560090981101837107236) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16175194287) (lf 105564055535632) (lf 9150449851752004452406))))) (node (node (node (node (node (lf 1138823) (lf 9150593966940080570422) (lf 1138823) (lf 1138823)) (node (lf 614467) (lf 8707691955289546227748) (lf 614467) (lf 614467)) (lf 16040714415) (lf 123156241842192)) (node (node (lf 1237129) (lf 860280998322323492) (lf 1237129) (lf 1237129)) (node (lf 13893165199) (lf 1044932977064869938) (lf 13893165199) (lf 13893165199)) (lf 141303956283577) (lf 131952334995508)) (node (node (lf 102816082665643) (lf 122607895281720) (lf 102816082665643) (lf 102816082665643)) (lf 68725718556749) (lf 17249050849) (lf 1080977171206242382)) (node (node (lf 93696104730989123407855654) (lf 738665111853760520) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16577781959) (lf 3342663) (lf 138546787221544))) (node (node (node (lf 13355786375) (lf 1008916274136907848) (lf 13355786375) (lf 13355786375)) (node (lf 56630151028807) (lf 8560235096289913225252) (lf 56630151028807) (lf 56630151028807)) (lf 1990771) (lf 113260637044776)) (node (node (lf 4362346513) (lf 122606553104420) (lf 4362346513) (lf 4362346513)) (node (lf 119861130453186) (lf 945857082992246840) (lf 119861130453186) (lf 119861130453186)) (lf 16846315707) (lf 1080963977066709046)) (node (node (lf 1417381) (lf 1004413780731969604) (lf 1417381) (lf 1417381)) (lf 876647) (lf 3350935) (lf 1135026965952036954)) (node (node (lf 66524816023605) (lf 9002812823478508863496) (lf 66524816023605) (lf 66524816023605)) (lf 1117024664621465828) (lf 3490145) (lf 94563637755948))) (node (node (node (lf 1171595) (lf 1135030259721961548) (lf 1171595) (lf 1171595)) (node (lf 57729259986953) (lf 828753596807315494) (lf 57729259986953) (lf 57729259986953)) (lf 68727329169461) (lf 107213927055404)) (node (node (lf 88255274414894044227608610) (lf 1004418176765280294) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1108007568553951430) (lf 6174736444) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1056879) (lf 105564055633984)) (node (node (lf 12886327468) (lf 1062972120894373958) (lf 12886327468) (lf 12886327468)) (lf 1990851) (lf 3326245) (lf 94563637493800)) (node (node (lf 104466155454634) (lf 9002902895471056437256) (lf 104466155454634) (lf 104466155454634)) (lf 9224444023324234301610) (lf 3375473) (lf 1116994970222805044))) (node (node (node (lf 927837190347636870) (lf 860280996443275272) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 99740291179273090748661770) (lf 7748434245155675324458) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7986667575) (lf 1008913530592428078)) (node (node (lf 31338833174565) (lf 1044940128319766570) (lf 31338833174565) (lf 31338833174565)) (node (lf 51133398278219) (lf 1044942872669552708) (lf 51133398278219) (lf 51133398278219)) (lf 1958079) (lf 1135014321366990912)) (node (node (lf 133053122240674) (lf 129755190755416) (lf 133053122240674) (lf 133053122240674)) (lf 15638241445) (lf 3277117) (lf 900819985864507432)) (node (node (lf 516155) (lf 747687704271306788) (lf 516155) (lf 516155)) (lf 1135039063399416036) (lf 3473791) (lf 138546787287092)))) (node (node (node (node (lf 1597579) (lf 1008908577555447866) (lf 1597579) (lf 1597579)) (node (lf 1663171) (lf 1044925280483246116) (lf 1663171) (lf 1663171)) (lf 1657395039200723052) (lf 138549404860432)) (node (node (lf 12349259912) (lf 1004403882979688484) (lf 12349259912) (lf 12349259912)) (node (lf 16175079631) (lf 9003056040948131495986) (lf 16175079631) (lf 16175079631)) (lf 1121531563521933496) (lf 138551552344116)) (node (node (lf 8633913991695816810658) (lf 122608700391484) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 778319) (lf 17249018049) (lf 131954482479188)) (node (node (lf 9076653869361651925158) (lf 6567788562548890320904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1908841) (lf 3359055) (lf 138546787287080))) (node (node (node (lf 13355901063) (lf 9150548940839411433544) (lf 13355901063) (lf 13355901063)) (node (lf 113812943986823) (lf 1098968476817227812) (lf 113812943986823) (lf 113812943986823)) (lf 16577896691) (lf 123156241842216)) (node (node (lf 303139) (lf 860280998456541222) (lf 303139) (lf 303139)) (node (lf 51133264076883) (lf 1098979471933505592) (lf 51133264076883) (lf 51133264076883)) (lf 2072701) (lf 878307492936286266)) (node (node (lf 1433647) (lf 1044942878508122180) (lf 1433647) (lf 1433647)) (lf 106994141370981130044981282) (lf 3326217) (lf 1117015865977405536)) (node (node (lf 12953526455) (lf 8707691939896383438856) (lf 12953526455) (lf 12953526455)) (lf 1117024664621449416) (lf 3195235) (lf 1008900880974118956))) (node (node (node (lf 13624500363) (lf 1117010363385823316) (lf 13624500363) (lf 13624500363)) (node (lf 57730333745161) (lf 1062940778772791334) (lf 57730333745161) (lf 57730333745161)) (lf 139104933028069) (lf 1135001675037114412)) (node (node (lf 11544076450) (lf 1044940128051331110) (lf 11544076450) (lf 11544076450)) (node (lf 9076798001593970114710) (lf 129749620588604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105591) (lf 105564055699520)) (node (node (lf 16107700398) (lf 122609103241290) (lf 16107700398) (lf 16107700398)) (lf 1876069) (lf 3359023) (lf 102258474123304)) (node (node (lf 35738222026805) (lf 945830694713180168) (lf 35738222026805) (lf 35738222026805)) (lf 62129722466349) (lf 3539313) (lf 1117002666804314164))) (node (node (node (lf 1224996691971784712) (lf 1004410478170505224) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1053955576127045770) (lf 93464394432554) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16712130743) (lf 100066497314868)) (node (node (lf 57728185999399) (lf 1004411580500721714) (lf 57728185999399) (lf 57728185999399)) (node (lf 137453853434066) (lf 9003056051943247773766) (lf 137453853434066) (lf 137453853434066)) (lf 8658067577) (lf 1008916280780783688)) (node (node (lf 31339638579237) (lf 129755190755420) (lf 31339638579237) (lf 31339638579237)) (lf 16443547845) (lf 3473729) (lf 900825483422728232)) (node (node (lf 1564859) (lf 6789167521225479897124) (lf 1564859) (lf 1564859)) (lf 1135039063399366828) (lf 10939072528) (lf 1117015860944044084)))) (node (node (node (node (lf 4630814725) (lf 9150485886046581620800) (lf 4630814725) (lf 4630814725)) (node (lf 97926681115941660810297348) (lf 7748515306650433257508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16175194345) (lf 10939170856)) (node (node (lf 221207) (lf 891817740586237988) (lf 221207) (lf 221207)) (node (lf 16107815112) (lf 7748515317645549535288) (lf 16107815112) (lf 16107815112)) (lf 8389615707) (lf 900827140072210486)) (node (node (lf 33538124898341) (lf 122609640030268) (lf 33538124898341) (lf 33538124898341)) (lf 1827023) (lf 3162371) (lf 981902379597906006)) (node (node (lf 1515577) (lf 747672310840082440) (lf 1515577) (lf 1515577)) (lf 108807456308923179341512744) (lf 3424599) (lf 1117015860944044072))) (node (node (node (lf 22541129293831) (lf 119852807913548) (lf 22541129293831) (lf 22541129293831)) (node (lf 8486466154191170060422) (lf 9003056033251550101540) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16846315699) (lf 136350381572136)) (node (node (lf 1351843) (lf 860288695038050342) (lf 1351843) (lf 1351843)) (node (lf 64327672045651) (lf 1044942872669356092) (lf 64327672045651) (lf 64327672045651)) (lf 114852675792889672121417788) (lf 927843788759089210)) (node (node (lf 11745452199) (lf 909835989198389318) (lf 11745452199) (lf 11745452199)) (lf 1876163) (lf 3522833) (lf 1135039058432458864)) (node (node (lf 136352328261814) (lf 7305793433487435923464) (lf 136352328261814) (lf 136352328261814)) (lf 7181262891) (lf 3342691) (lf 9150593961442522431532))) (node (node (node (lf 3154255887) (lf 1117015860944044116) (lf 3154255887) (lf 3154255887)) (node (lf 15638012101) (lf 1044926379995103270) (lf 15638012101) (lf 15638012101)) (lf 136355885498596) (lf 837765199141748782)) (node (node (lf 30239724216359) (lf 1099000915765919782) (lf 30239724216359) (lf 30239724216359)) (node (lf 53332287348809) (lf 891820484533469252) (lf 53332287348809) (lf 53332287348809)) (lf 2056439) (lf 981890282822516800)) (node (node (lf 63225610018867) (lf 115461539430482) (lf 63225610018867) (lf 63225610018867)) (lf 7315693637) (lf 3162419) (lf 113254932578344)) (node (node (lf 68723570860085) (lf 8707908112678497615880) (lf 68723570860085) (lf 68723570860085)) (lf 110016824881924623630434348) (lf 3449251) (lf 123151745384500))) (node (node (node (lf 1237015) (lf 1004413776705437704) (lf 1237015) (lf 1237015)) (node (lf 59928551710789) (lf 9002839868166017318962) (lf 59928551710789) (lf 59928551710789)) (lf 66528306077785) (lf 13086851124)) (node (node (lf 57727112224777) (lf 1062954527366152242) (lf 57727112224777) (lf 57727112224777)) (node (lf 53332555817037) (lf 1098993765584699474) (lf 53332555817037) (lf 53332555817037)) (lf 8658034801) (lf 13086916684)) (node (node (lf 64324987412517) (lf 6125057697579801018376) (lf 64324987412517) (lf 64324987412517)) (lf 1892455) (lf 3178821) (lf 109956800512040)) (node (node (lf 11806208975238779568160) (lf 801730897652367396) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7449731119) (lf 13086654480) (lf 837769591349788726)))) (node (node (node (node (lf 4765048839) (lf 9150548936441364922432) (lf 4765048839) (lf 4765048839)) (node (lf 125357748953282) (lf 8560181053094384680996) (lf 125357748953282) (lf 125357748953282)) (lf 17248952557) (lf 107215269134376)) (node (node (lf 1237135) (lf 1004418176631062564) (lf 1237135) (lf 1237135)) (node (lf 50033618231379) (lf 891813887195267128) (lf 50033618231379) (lf 50033618231379)) (lf 16980599019) (lf 963877534855512118)) (node (node (lf 11611234469) (lf 127556167467068) (lf 11611234469) (lf 11611234469)) (lf 12987084341976450662432) (lf 3252619) (lf 1135024766928781398)) (node (node (lf 35737953558569) (lf 9002758780282980319240) (lf 35737953558569) (lf 35737953558569)) (lf 136904835915977) (lf 3375457) (lf 819749693805723692))) (node (node (node (lf 13490004103) (lf 981902372551442508) (lf 13490004103) (lf 13490004103)) (node (lf 57729259987013) (lf 7453286337776762372134) (lf 57729259987013) (lf 57729259987013)) (lf 68727329415221) (lf 819749701120606252)) (node (node (lf 1351717) (lf 882810541465698342) (lf 1351717) (lf 1351717)) (node (lf 64327672045637) (lf 1062960569982206012) (lf 64327672045637) (lf 64327672045637)) (lf 140754468946164) (lf 1080966176089964602)) (node (node (lf 12953444525) (lf 122608834805830) (lf 12953444525) (lf 12953444525)) (lf 1892547) (lf 3195173) (lf 94561490010152)) (node (node (lf 33539064422427) (lf 882780299929878536) (lf 33539064422427) (lf 33539064422427)) (lf 15906726059) (lf 3342697) (lf 837769590141796404))) (node (node (node (lf 13892706443) (lf 9150593984532266614870) (lf 13892706443) (lf 13892706443)) (node (lf 1663051) (lf 9003056034351061729318) (lf 1663051) (lf 1663051)) (lf 8121147479) (lf 95668450983982)) (node (node (lf 1035927981531652258) (lf 891817740988891178) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 66526963769429) (lf 107758314258500) (lf 66526963769429) (lf 66526963769429)) (lf 2023663) (lf 1080969474624847936)) (node (node (lf 92487031319405306755432466) (lf 1062972121699680338) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 6778560549) (lf 3326265) (lf 123151745187880)) (node (node (lf 68723570810925) (lf 6789149506826970382372) (lf 68723570810925) (lf 68723570810925)) (lf 139104127639725) (lf 3416479) (lf 117653516222516))) (node (node (node (lf 1499287) (lf 1062954524547579912) (lf 1499287) (lf 1499287)) (node (lf 1695823) (lf 1098976173398392882) (lf 1695823) (lf 1695823)) (lf 113643749955258445145505848) (lf 119857706909748)) (node (node (lf 32438747488267) (lf 1004413779926663224) (lf 32438747488267) (lf 32438747488267)) (node (lf 68725718605901) (lf 1099008059235991640) (lf 68725718605901) (lf 68725718605901)) (lf 8657969217) (lf 123158389325900)) (node (node (lf 64325524299813) (lf 738665109706276872) (lf 64325524299813) (lf 64325524299813)) (lf 15638257863) (lf 3342661) (lf 1135017065582231592)) (node (node (lf 140750441922744) (lf 9002812838871671652388) (lf 140750441922744) (lf 140750441922744)) (lf 16040943823) (lf 107215269134352) (lf 9150485880549023481910))))))
set_option maxRecDepth 524288 in
private def p15386 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2ca455640b1940610fc5574043869e0ce419a838f02062abc02189ab0506089c5518207019e280c05780f70652291c1bd801b01922a641ba824d058a14642a480db030202c40658177167502c6126853f0a3616ec09580b08193010c4d58329148e006c1bd80cf140603dc0578283044e2a8c0818aaf069e0ce419a836b155a0ecc06489f50a7a150454885190a3e12c40bf85490b5a15942e183d301b2036c59c8409025e06042158a7502d6053c0dc81f503c103261b58aad008626ac1948a4700360dec0678a0301ee02bc14183390666045408c8b2314da0324088853d025e14642a480d88657007401e4329808626ac0678a0301ee0a0c1a7832906d62ab419589f50a82147c2e182271546040c5578b25162a2aa2195c3390666045408c8b23162229b2194c0431356033c50180f7015e0a0c0818aaf069e2cbc02189ab1532093414182271546081c1a785450a4a15f45908214858b02bc29e85770b72032c10b8445073102c6058837b01e2006c06c8b33072d047e24984cf091d033e162834f008626ac14182271546081c1b98a99049a0db45568277023e0ce406742c586da2ab40818b25155d0a0e00a80130b822a62113c04b066e0ccc1138205153e0a0c13742278096010c4d5834f066e0ccc1138a9906e60dac5018aad01ee09bc1628b2d13e90b1629e85190b022c741418247153d099e00c803c823f045408f83d9076a29b2113c103155e012c02189ab049a089c2bb85190b020cdc1998b26844f0d3c10b821b857e2aa205fc0f713e9010e481804304362a62021c903058a040c55780bf085629d419683291206010c1a78339066a0124536822704ee2ab41b68b351406099c5488b310a7a14642a58105037205a2133c1171521089e4818103155e02fc2148aa506560ca4021834f066e0cd41138b1f0aee14642c4826905ca0aaa05fc267017e2ab41b58a991206012c5518b2184ea2aa2133c0bf155a0dac54c820306da280c05789030086001c1a78337066224141138b1f0aee14642c485ad009601245518a6d076e0cbc134826706f60b9413f8a4706f22a7c11c8339066e0cd419880e305560f6a05fc903069e02fc501837315322cac1138b1f0aee146416283b3120602fc501837315322cac1018043000e0d3c2c485ad04ce09fc59e8a9f06f20cbc0598b20967b0cdc198825504692cee0b38a74817f0f244818103071e02fc1ba821b84b2086a59cc20707660cba59bc11500a52cc6057817f022e0332481c90316612cd61b6836b1406005c54c490380460084481890501490f6610a83d90af617562ea85c2966704bc204814a965f10fc06540c981620d3c1b9836b14062ab407580c88b830dcc501410386d22ab408185c102060dc4501836f1532005c1a78b2f13ea03ac07b8a4713560094598c339066e0042597c37114060da45968aac81930324596c11d1521040e1b88a0306de2a6400b820306d22ab41a78b2b02060854113c23b044d040e1b88a0306d22ab45918043000e0dbc54c8017015e0d3c19c83310aee15f428c85250a9615144fa80eb148e038409b812f020629b2595c277058917062a285250afa0dc4501836f1532005c101834f0b820854594c27b15512c9e1378b1d84fe0a0c54f8379003a08a22e0c36f15320d8c5558339066e08fc1268a9f1356009c008443f82fe2a42113c227058b012c55142278b82080c1a783310086003c00382c50aee15ec2be85190a3e14942c485ad0b86151458e8aab06ce0d841b18a03155a2abc0578b2307660f640668267087e09fc1978235044e2a7a58ec007049a01044d545c19206241458e42c584060d3c1988043001e001c1628aaf06d20d8c1b88aad1556280c1d9823f16462a7c11a827f04ce162428c853d0b822c6e4fa839507a90b16101834f0432240c48282b9154a0b1454f824116350b16007833505520cc40038903120a08d4162805f01492c962588a9096470464590c04914d9086e007821a963f080c4818905042a2c7600a8b1b93562c660238485810e02921edc473010a0b2a1ebc481090a13aa192c3db064a0f5a58bc08901492c561d9827907b12c4e0248b11826e0442587c317080e0a22262c20b0435130e26184cd09892c1602880b9160a0042509c0bd14252c3609387728b0b16742c24b0b8bca171a584c5db0b112b1628c858084430dac1104103876a040a2cac37301a302dc09380d08abf020405245278a4e157a290c5210b292b061bc82289573146c2dd45838a36160a54bc36701a5087e105821e84af082c110421d86ca082c12b821c9527082c1b782208ffb108c1d44773816e033a2c5c5250b15034e05b80d28ed701c4299c5a507df172c29943ed87de0ccc1f64083810600423b2c07d002114a601880e283f707940fd445b89fa0c2c02b80a9063a11562d285290a6601b20d4c45b066a11520cec19d034e06640d2876a833b06743fe819b0ee506760ce81a90ec929fe53f82af05762a5a53fca99056a2a92509c43502cd282603f808e93ff08fc1268249138527d605780c882db05b45048a93142605bc53f416d93ea05ec0b6817913fd2a4e0b8817d13ed29de108820f04162ae45608ac515a209d4539c2e70df5282653989f5941205d40bf89f4941328240b98a7694e72804539817715252c1e0148b05805a0292581c0ab03f1) (q (ReplayFast.packedGroup 6 0x127c2d2831d098e13cc09987f501f603f42c087c684fb0c1417b87f506d61fb2116c09b0e7a1fbc054814502821f2c3b087bd0a02015c3ec8b2b063a07942cf85a5093e0fbc037803b01da1f3c09a828d0825026e3f78b0505320a740a58065080e1f643d087f30fca0f3c39e84fd015214ac2d185a10b4a165c2c683ef0b8a09f4036840f04be026c2648289044608b43f585d7058514de29b806c960b1a2c58581f305320c5c203806502422c1409e4b1f899e135c2604b0b8f7a1fbc3f984fd0e7a02a43b08b1f161614aa0fdc4f503a607ea595c30505ee1fd43f68b298a0a0f8c1b543f784c20fdc1404b27957214fa592c06d0ba214d41f985cd0fba103414583950f9d2c8e02b83f50ba12c8602b806c963f16942e283ef0b3e127c02b83f506ca04d4078806e963b0efc087455f862a157a58ac58f0502097c13087ed162712841784b11814e07ea585c7e50fb1178e05585e29607151c2bf4aeb8936098417541938106064a560c4ad05e52a4602b81fb83f62a44036441387ee1f72206c413098e1032551c4ff03f52a4629a85708fcb0c043f2476b8a0207ea2f1c5010bc517a62e284108b9f15cc2e745e78436173204fc09f011d14ce299806e8bcb01643ee45e383f615c410d831c8bbf02a43b5831c8047008401180a4800b001429c45db86c20e9a2ebc2d10fc91746036840f0a6e173a2e5c43902d10b161ad82c488b70bdc22d45bb81722a8a2d3c1f10b4d0a0e12385ba83cb079414145c983de2a42174c30b05d1159600a8564826b07ac09a454183ca150228dc2030a3516a61028ac08b3b0d7459840d9815e03620f0c50103c1166e05d8b1283fb07940fe413383d604ca18ec309063908ae102822a830f07a40c3418583d20612098c1eb0261032e05780ca818f02bc06340cd815e03320afc0b502bd15d60f28b0283f307940fc41f783ca07da10ac203042908661018218854708241514229840a08a2175c30b05d50a0618782808ae715d42b9455d8aea157229bc5750a6d02762d4809c8b2716a42c945698b52166a29ac5a90a69151e2b485468a5f15a429740058b3a00122e2c5cb0b91154e2e585528b2f175c2cb45998bbe16622c6c5df0b1916ce2f285b28b1f17942c745618bca15822dbc5c50ba1159e2e285668b5b176c2d645178bb6145a265c5e7099516d62f484ca8b67178c265432f8b660cba2d8c5b1065d16be2d7832e8b5b16b4197453b8b6e0cba29cc5b5065d027629d809c8a4714e404e40058a46001228ec51d0009145e28b80048387079c0e141c583ce0712161c30d058509a6103826886330c2418c4139817604e2110c20b04410c6e055831a839307bc0e441ff83da07fa2e0c1ef0b8114ae054852a82d714040b540b3876e02ca28cc20f0a310ab621c82ac8653083c19440db83ce036a247c20f091d04f60f9813c85130c5c144410d81760432088c0bb0221043e05d810e84e7083c139426d841e09b2135c20f04d5063e0f8818e832707c40c9419583e206520e3c1ef038d038e05c80e281bf02e406f40e5817203920b1c0bd02c5059e05e816694db084415642a784220a9a06ec0b901b908de1068236859f0c5416742cd862a0b32165c315059506460f8819082cb02f40b24169817a05a2089c0bb022508e61068238846b083411a4231841a08c2119c20d046509be107826e84e3083c13842ab84220aaa163c315058d0b2618a82c886430c4419042f386260bca177c31305dd0bb618982ec85e30c4c1784061841a0182481c1b314d904b61b6812c854b0844152434b8696240a56ac37101a10f6e18a83da954710fc071838104b915662eb85589523041c0e341398272013408843e187ba0f841a6406180620e2c11c405d80c2017400842178406085a53ac33f00160382536c1f108de01fc0c8431b8612140418d42e98122126c14f82e88393128c0e4431f86120c7a1fdc2df05aa1e421fcc3fb07f20d320c6c1f100fe06321b9c37301a5285e28283e3097904b609680d292070cfc00580e28bbb0c442838320839707bc0e545c38b860ad41578a188b87288c15d8a16854b0c4c18a82a487130e241c284ea8b83128c0e541ff8a1207fa154c211055116ee1bc801d073200f42de852d8b3a14b22d3c07f0325162605c838101bd153e585854e826b015c09a41cd83de07322c0c1ef09460732202c353073110062028401069915f62be8ae1048e2b522bec24d04822baa2b2c24d06a6085a082c4d7099a1242059c0b3008a04122abc59d0af910fe1c5843e8a9707b428a81fe8a93015c22a454189ea07e2295c30909fa0c72294c051160a00a40084525841a0c5c18a82388a3f176c2ab418983d206220b5c1e502d5146e00a82148a33012c136449f8bca153a24ec081011d124e24f849d0699038605c80e0891f012c137443f817214a21ecc1ed03fd0f4e1b18489074d0dae25084c086cb0fd4208432d87ea035c09a4329809609c2141c309015605ac18e82278ae2086e2d485a683c307a40cf816b815607f2081c07f035e023a06dc49b0122070a06cc3550195033e29f80c98bba14aa021c34f00862aac1b38a0306c22ab41b18aaf06ca2a6400b80c9152202bc0bf811d019903262a285250afa010c55583651532080c1b38a03002e0d8c557834f0192086c10c40c980862aac1b28a9906c2) (ReplayFast.packedGroup 6 0xf613f8228803300f40ad80190b6621b200cc01902af16cc43f4019821a0062087c5b310e9006600b84490b6600644388ac5047e15dc10a827b10f10396086820301ca02d42d78583003311240f881f301ba037c2d98019000e0cec438887504de08fc13f85a8821b005c10180e5016a097c13b83b3021a05640ab85390a7616c42ab85470baa2c6c10a40e5889207c40f9837706f203940128870821b13740f784e703e207cc08a810f06760f1c07280070219056613b8017089203342a28557042a08fc2d9887082af07bc0f8815902ae1fda087c1ef03e6045408c810f0b66219a0adc03d0b66218201ec44903de07c40f9803d01ee037406f8893112e22ac00c800706760ddc00a824d0226221c06c889b04de09fc2d48ac50aee1db428d40d9876a080c05a81ef03e209dc02282150aee16b428b815d02b61fda01ec449007a248c44b8945002e09343b0893704ee08542bf854701b205cc4884761849a005c22481f303da1cf446f811913ea151429f852d157208b40f881f3072e0ddc13380e4807b1d8444988ab002a091c00e876d007a08523b6c27b1149033e00a80ce829b004c1bc824703e607b42bf85790a8e2ae44fa8397022a10240a6476180261a243b080cf01b227d40b9811911b5033e123801d019d1d860098247003a033c06c817312411cf60f781f3078a013c0894689809207bc0f98121021900f62bf852f0079179606789f48bbf04a40f881f304ae174619880de8b13004c0bb80d8891b2c9c1cb40cf819e00f223cc42d0b5911260f881f3071600c4072440583e207cc2c4439b83e607b4210812b02990a4e211829286c707bc0f9836286cf07bc0f98b1c86bb10d40b2435b848e0de400e822a829308fc1bc8404825307bc0f885d106b6220c0a484d503e2138c0f6835d11aa05dc3e0874d025222dc0d5848d013504a60f881ed06b6220c1ae88d502ee0d9c08a842b025206dc2f2808d119211d443180130f42033422485b70a850d761ad8883025207c40f981ed06ba05bc39e88b7036e023423a848910c6233c00985df073627d408a8146873707cc0f6839a86bb0d741b3c1f103e605243dc81ef0f7e1e7c07e88af06c70124086435d829222ec0f881ef0f7e06ec09088ae86b72b5446a81ef03e207b40b18479116203440b88367116e0d3e2f281b6825304a446a835d06b60d8a094c12911060d7c54988be82530d3c2ca80d3117e0d5c09488d086c7220c2ca88be82930d8c04681488baf033408a85d383e607b40a34149919207c40f683630ec2220c34484750bae07bc0f988630026058c458876d119e122446a835d08561e8422485d30a8e033408a842302911e8615e821d117d1db63b08883002623240f6868908ea175c0f98355049e03dc06c839b8a7e2ae4116839a86c71a2426a84e3091a22dc3b0888306c603d446781f303da1dae211814e86c7175c34480a109aa138c248808f06c6096c3a9821f0eb222fc10987548ec32b542eb84788d13175c0f881ed013606dc45b81a103461d4223cc8d503e207b40688367119e179404d81b708f222da2f2c4d509c6122a2ebc4d503e2138c0f6868b11621a242eb873d11062b5446a8171116e03442f281b68e7b1a2c45881f103da05bc0bb88b711aa06dc04684891192218c12788ce8d131a2c4588689110605cc45d46898d1622c426a81f109c607b456a88d502e222dc06881b70746122a2ebc68b1162175c0f781f103da20243b68199116e06dc04686888d1707bc0f881628d13218c2ef888309aa138c56a80d10bcb0d9c24545df81ee05dc467848911a9175e0f781f102aa17460b188b08b6707c40f985a3804a03722a0c1dd0a8116860f384990b65167e2cf87c903a61f122cfc1d703ba20222ccc4ff1621165e58189f48b23084436486cd0daa1b64368829f04c20bec578452186de087a166c0810642133c166432f8a420cba2c6c2490809152628683208a4713cc17c831c8a2b0fcc2074507809202ec00842cf810a0b3a23ec45f08f913b60f780a4877f058c0b6411180920efc08844c981561daa1d7c43508ad0eb61d68331075d064e0c9806c8957055406d4495810a0b32209c08105991036108820f05d9042e255810b03990f3e0118010872b293c0748a1086e30dc406942c386c6115a145c549063909f62cc85a0845b10240a741339606085a04dc09b0266060e21283208267026c39e8133014e03ec3e54133813604cc276832082671f643f9809b0e7a04cc3d083cf045a01643ee828b0f9e1d841ca803b030508b639e87f30fb204cc3d083cf01362c943b041338fb21fcc04d873d0ec204cc02c87dd05161f3c1ca803b04fa0f340c1c40d0b9a14d4038413382661ef409f87cb0ec207cc04d83110e7a060c14580650f9e00ec03783ef0ade07f40cf87c300fe02920c1c7d90fe61cf43ee83f3045904ce3ec87f301361cf409981830f95064e1f7852283070fd402b81eb0d161a24028812b0ba201b41e6853107de1fd424f856f0a0e0dac260813503fa1fb426b849501aa065c18585b30306064c3e1427d8bba1fd2116c5d100da0f342988b150fe9050e2cc85908267026c07dc5150641026e39e87ef0152026c2128421045a1e843ec827d01f61ef40a187cb0ec2140418e85df0b4a00ec1f787cf00da0a342f240fb8152015c036853107de))) (q (ReplayFast.packedGroup 6 0xf141c88153095a097c2f380f506aa02bc273852504120f140b2838f009e238410c8925091e24e41db82670a7210a42d6853d1226045c063426789a613841b78491075d08660a984ad04be179c07a8355002e032c29f8ab902a612b412f85e701ea0d540b28311062e0a6414a840904760e5a027c153095a097c2f380f506aa139c29283c51186009405c80490022082c4928017019615142ab804f04320ac429d404f809e24e413a893e82a70f144618025014613840a9808d0322038a0b2c37706f60de40b282670e820f145868589064e0c8c256432786ee0dec1bc82670e820f1412f83d10bcd097e1e2825e84cf099c07b832684cf0dec1bc852d1186099c2568165161a16240b985e88a5b0dec1bc8267095a059418a831700c22c342c4832382e6244a133c0350146023c1bc837b06462c342ec85890b52004c2c385391426062c46182670a8a27d408e85e884cf0ddc29682668b0f2c342c4837b06f205942c2c17f0e7912b618a83170ec10f460b28379161a16241c8c179122505961bc837b02ca14ea1b6c0f701950c9e586858882cb0de41bd81650a7211dc270838f09a6122c1b6876d161a1624046878d01ee1d0212fc8c3004a097a0b2ca930b0a09241b68323064e0c4418984ad161a17642c485a9002e05943f187e10b0e09ec1c882f90af617541e8436d86f20dec3cf853906da2a4c29282b10b091e7e1bc837b05661e7621d85248edb0de41bd853b087614943b682b10566161454985388edb0dec1bc85e7071e2c342c480f50a7611ec27084d309221e320b2c017049205923b0c8ef00c222d2292c315062e231c030893a84cf0c5418b82310a4a08ec1334741862a0c5c439806110c9161e1918313062e085413b85190b0d1cf648985e9862a0c5c03088bc8bcf0c5418b88fd00c222e22c4c315062e16222efc1250b35101618a831708090b3e15a8275059d1766188831708420a622e8c313062e09aa2d9c311062e0a522d8c243047e24aa2d7c95505ce257a2d4c315062e0dec1bc85a8817f0d5405f45a9928e0184469458986f60de418dc88500c22262113c0ab0a0207f4113831a8b0f0c5418b837b06f2231403089388b0b0c5418b837b06f2160e4608061124914ee18a83171196018449e4539862a0c5c46b8061129112b618a831706f60de44668061127d0df60c58a1283b70d7c0ed4229803e0df411443c5804e1492129c315062e094a157c2af08762572157c48f12a612b4188831312da0b9c4b282af0582214c4a182d7104a094441b82751261094e0138253046509ce0978146809f0c4c18b804f078a09ca28fc33304ad139e18a8313055912b61888315062612b44b684e710ba0bec42044e792da0c54189830105ea20fa256c4ad06260c5442583171092098441a44ad92a6123e18983170a31112e1888317053110f627f83f3014e10f40fe444989fa14ac2f38410887b17a42b7443b862a0c4c153436d88660a92156c2110559034e1b680d2877b0ef41354405804e08ca1e5c4ad03990ed6285849087370a3c137435d89420bca167c2e7106d0b1621083ea84ff0cec070401d86f2091c00e822884bf062c071422d81020b22101c473059d076e00b80cc821304240e3415f80ea05cc0af81db019907ee00c81f103da03ac07481b7011a122443e41db8a3e14f20b8c5730bb1056e3dd815b0f7d05763458893112222240f881ed02ba22840b881db02aa073c3fd41db912622840b8889109ba07bc26a81ed1016076c0ee87a5102204ac2604171857622920aec1ef11221a2c4448689110e06ec0f887bf003207cc3dd815b81ae1d3a0acc79d01ae1d020abc057029b029c0fd41498256014a094c1f303da044e0938146821f0ed41ea4007800e014a086c1f303da053a072c1bb11b9006609484050252006409381f103e6174406940198bbe006406cc0d906aa0d4c44940d9925e0d7c45440198252177c1cd8018819f12cc225403d833e200a00cc019007a1a2c06c80cf115205dc47a40cf8d1610ec0f881ed019e22240b8834f1119033e345844903e207cc0bb80cf11d90366449817711d500f622481f303da00f4491892f11260de42d9886d048e03dc00980cb0a7e2ae41168396807b0064224815b0856056401e8897128a036412680f70ec2162449b854504ee155c28d40d98892251408680e5021e0ed439e88de807b056401e88ab02ae005c11f80f7029a085c15f896e807b056411f8379085602d410181ef03e207cc0a485b310c2007400a80dd01be001c19d8113110e0ed406c85391136161401e826e829310ac0f781f103e6052407b80dd01be16cc072800706760ed4089886682b705740ad88f482bb056c0ae41658266032a0adc1ef03e207cc0b24149802e02bc11f83790406032c16285450a7e155c55c8217042a05241cb843d079616b200cc1ef03e207cc00c815b02ba05960b2833d01bd057622481f103e623ac4768889019f23dc06e815d0676005c0f781f3000e0094089886911b203dc067811913e905760f881f301bd056e0f781f112ea0d7447a4019803224bc0acc8a912e616cc43e84491282090400e801703e207cc0ac895101be07bc0f9833b06ee036447380490225056622489410482007400b873d11ce0464224894103e207cc06f81590b0e151c0668173123d056619d8377091e) (q (ReplayFast.packedGroup 6 0x9c21d9c2310766111e1c384ea86f30de4223453d8b3e14f22a2c1f300ba0292223c09b0f1a111c3cd4541817204f229ec819039e2032205c2fd053e2bda175c43314d9070e1f981c2850303ec0a8418986620cec1f44027804e010204bc56d0ad615642b080970311000e00182ae813309841f984f1079a0bfc24b840b0b9a15a42c982eb01320a0229dcafd048e2bb21c5c78d05a61e4a018c38b006114e6107859088f714e423d883105a220ba294c5290a76068c0d587f88a771ffc0cf881688f714e416f847a8a73209c41482d9104514b60d0876889f7067c0d5880689df13ec27780f701d2296a1c2c38501bd14a63b7877d03421d9a293c76f02a61dea292c527140e14944c545278a4e1494073899c8a4f26bc0748a4a8a4b03cc07689ea8a4727444cb80eb1309139e2738a5d146a03a44eb44e789ce262c075899c89cf03dc27341c39546173c0e144fb9332261c07589d489df28c407889e68267076c1af80170265139e4f580f1146912562568495131225dc077897c892b125407a80e71335125624a89ac895b12b407c80ed01e627a2256c4ad13be03c450244ad81ee03a4524449581d6264223fc47f136a25fc075899288ff11fc50780f113c111fe07480f7149911f616d82e10e1111ee16a882c88f326ac50180e9148d11de5238aab01e226aa224c77d0eee0b7c3bd443986a20d5c570442d8eca023a214c11715950af615e8ae315d20acc56e42bd88520ac415e8af888532bfc15c8af4855710e41554403934204644be41c389fe103a083c1070399025e04b81c2834f154c2ad4171888613bc05381a70a8205c423e431f81560c7a117c22f00650ffe25a81e2818f2c9c06343f7953e2aac11f8a9883f313ec0fc432d89f60cb21e8c3d10492093c4d843d1956e092c4da43b3870608c21c8c39107660b6c16a8812878b011c05243b3902e0b4c40e4391903e2054170881a80ef01dc0ca41ad880606b2163c211041a0b1a1bec06701490de622284430f1d0ad6419882b088a1f420a1c2b50286016a1bbc44701350db622184410eb10216042819486a7134426f848a864f15f4193432f802e165c10a40e1805a038a018c03101c10cb60fc817108fd0c9e4e889ff13790c8e13b851a8637012402942e9817214a20afc42d02bd018617a8060856f029c54841818152060202dc05b07ed0ad60488aea8547029c590428383d60cb210ac35f042902fe00980be84fb04842cd42678a0215d2088c1250221085600b821484c711cc24a425f88c20622111c02f046500ae01580a48433006407580e7121108161c48b0701c507960f2827b04ee2af20f2cab504f22ac20e5c985134a05cc4d941ad87fe0d320c0c05708aa14aa0a9c50103c9032e281848a816b0bdc295407587e61122030c2d105d209f418c40258152148a00ecac50b5a098c00e400395260094102816506260c5c2d8815306a62c342ec843b00060184451896912b223cc0578017085a01d42d68577042a09dc28c894c80eb0ec41d985d112990186001838f087600942d885d9161a054c1a98205044605942d9825d091e01840578017019615dc2bc8ab9011a01d407a890111fe23a448583b308f101d60b28311062a16341fd821880c30814445889f115a227405a82c1085a01d415883b300c1032e10b82b10576256a027c4db0395000e01285b102a62c342ec804f1426062c21d80cb06a605942478181111e240448588ff002e0b0415883b304ee085c2bb8ac5161208ac001826905ce241a0c0c025071e054c58685b10bb210ec0278a130316032c27084d30922060418a847b013606b444f82c10562213a0d6c47b06a60594188801701ea05e42c685bd0b7e155c2938217035a0aec2f1879681970d4c4518969120a123c00b80f5129a09dc10a857f0a8e032c0bc891a8433059418883150b1a08263c482d90f15054e4958025161a225421d892905820d5449580250b62088c1888315071e054c437825d01ee004c416882305be0a0a0a9c92b09a60c54270838f011a124447d847b01ea1e4a027c8cb009e230424788c5004a0c5418988cd057610ec46382c105ce212a027c8cd091e231411088d304f2134c270838f04ae0cd41b782a50916235c02788c7056620ea030c32f0545013e46b8477119500960128b0d062a0c5c18d40258f3a00943a0801306aa02bc0b2820904ce14e4214804f118601842d6853d056901861d885d104be24e2027c2670a72082402780250e820c5418b806104320adc2a285570aca08840a942b7804a1d040098355056b16141b6421984ce14e42148209004a1d040098355015e059446982b50b5a14f410c80be856b0ec41d985d11189099e10482671526054a133c04f004a1d0400983550aca17642bf854706da02fc10c83230e790866469811d0e79054e18a83170b05013e18a831708761494027806102a6249415a893e82a710ec2928317062a013c0308a930a720adc49f404f887614940278539056614ea027c43b0a4a2a4c46082b511990096133891304ce013c19d81531132174449c835511860094020823b04b224942ec8017128e047413b82150afe151c10c89f4864705cc0bc84ad06fa179a133c2550809097e1db83b311c2177c4a3421981ea02342f34153809e0cc4068404f878a013c5868898809f054c256825f0bce) (ReplayFast.packedGroup 6 0x1be10782110d662b04376402580de00920f3c1e70e5e13f439a41e789ee13e4395407589ce13bc25a847e80df04fc007805280d7084c5698225045a1b52012c025001e050402940258c3e091c36685ff00de009437086e709e21b241e685150b9a14d40354025804a17fc105820d00761b1403a825d013315240ad4075848e0a62037c20f042201bc1ae86d880df009437085ff048e1b34105820d00de00ec36285dd0dba09741c7809900e901be17286e1048e1b3402c820d00de1b741668538804b1b842ff82470d9a0164005803500820094373806f0bba1b72037c0810db202a403783ef0b4a14ac04cc2f50da10206107821106b9009637082470d9a0fcc187820d041e084427880810db22b0435781e70932026401284cb0dc6117422f84130da90266278809881031b8412386cd09e20fcc24b8081004a02662e286c9079a103a040c6e10016003c3718393013208c2012c4f1006a091c36683f3061e08441338081004a1b540d9869503d2119c2654247880e091a012c4f10422020436a830d006a083c1f980250dba0c4412d86c904fa041424883cd0aa6117428a86950b8e17140f485a109961abc24b8ac10db1009602c80a900de0fbc2d2802505e7103436c4267841e084426684d10a1a140c12386dd0dce1b34054805900de0fbc2d2802505e61b62123c20d041e01941444125830602541338247024a0d6c196c20b04220cb21adc347066e1162196caf315be0ae457d42c9841a0844116426784220b7417082d30e5e020438c41258842141426184c109b2091c11d800b041a083c14a828900ca2b542118a75008213bc0928624848f1034123872305f61bfa123c40d06020bd437d4125842604920bec30705f61c9a092c20b041a2b9c4df824715ad025604a867a812f01945874095868e0cdc04a84590e261034385809703be077432486d10dee051417f810f0e1e033c1e684411601025e1a38337012a116420680970e1a15242208a76812f0d1c19b809508b21c4c206870b0416083c17c8ad10882025c56781e50ded025e27982f9092e0f2409684b7141a17840be857304ce033c3684095868e0cdc1a1809508ae130c04b84a3039a12fc092850507d5025e19b8347012a115c2618711041a084435c8169025a05b404680890bba0b24386870908be0b640e580970d3a05545458a7902fe27e204bc197035e1b4431481cf01560cb407b8a0a812b10343858347012a1a740b385c10d72126c0aa8211019e020436885490e1206640e7870d08ce025c1334095868e002c48181690946073404a811086af0e942ad433b88920cec3cb82e10f150cee17182dd0f190cbe0d7818c85970ee41dd84ea85830f141be42bf82fa05e456642938a06124213fc50308b109f626f84d10921078e16f82d10f25057e1c3846d047104de26781948103020423682ca8253068c3e0408588e6021208bc4230759044623783a2819f143c2b240cd9232033405f80cf0b2a2282067c0cd017e2a4c0f781f102c623c40b984dd09aa25ac1908961097e12cc3f387f106021f6a066c0cd12ce04b409488a10d1623c448c80cd12ce033c1b4801706be07cc08888e30376045c0af895708661162094c8a10d1623c448c8173002e0d7c066896703e612bc08885d711c6150c0dd81170ace078a067c96b11422464066896703e60444471868b11e210ac0bb801706be16742a185b7026e033c4b040cd819a1a2c47840cd819a04a445040cd8d12238c1ab8017023209f406685430ace24644b081bb07fd09f60b98918826f0afc4b04095826e09fc13e406b80d6025403841898312176a098c3f501ae0a4c0984149962605241b54293834e061a129c36d0ec508c636486c7002108ae19d8333074d056e19f8337074d05661a08339074d043e1a1833707cd039605d8540817f04a4449801903de07c40f9810f017e24340b9815a817f043c0728121017d043e0f781f102c623aa072c0e50d1623ac1b180be81cb043c00c81ef03e603940ac410f83e207bc3d180e5921a04a4449811d022e24cc1b388dc817f0394486400180022c344534001889600041ac835512e2107415740018812043c49682310526000410e82ae8003043c496856902ca0e5c2dc85bf158a151c4fa80bf000221ec129843b127e256c11582c112c50a4e188831704760a52118c37f021e0874496410f8ad20d7c149887b0462112c204835b080a146c197857b01d21754466841d12e2043c1ea88e5076209f2202c313062e14644a7841b04ee25c21adc44b08120a4c43d823106be15a4157837f02ca123405f429386be005c2b48293055e0dfc0b289f50a7e2ae41ad83970812112a1adc23b047e101449f429386220c5c12d829284830b041ad423184760c5418b824d04820abc118893e8ad3247408e85d912e10dfe15780f501ee241c046887a84630dfc1184565836a0f62254c1b5029d09c6138834c894b1294254834c882b1054275455b8a1611b42454149809605222abc547017d06b6226844f0359154e0f8846f09d50dde0068052856b0ad41bb87cd088620a2220c4410e261cec222868e88830ddc38884430cf50dde220837688630e04071442f886210bc275454f88d611a41a643a38366169a1cfc3a507690d961cf83a3092509561c984f700ae0d942a78282804f09540134271801a)))) (q (q (ReplayFast.packedGroup 6 0x4f4229805502da17d42cc86728103019404080b701720344046847e81a30ce41a08549074d020631385ef0c3a020405381c280cb019420380e4807700ec068814680e30a44020403b821e01c432f803b07c619b4183866080770ce408781530cca01c4148821f0cba0d14006828f04de197c2f88009016e02e421180410c2a139c01d827904f626e20a9c071021e197c18282f70cda2ca43314071821e17c40c1866501a219640538501063a16941f7810f016e02e40a980710c2a065c21184ac82b72b44506817714f504ce1a4833908b1043e0a780d1817a02e4068832f0ca9034606780d10192195c05e80b70ca218540aa810f0cd2051431d80c113ed043e06486570cd6055430a80d1017a10241c9815914f9034606880c90cae0d2405e8339021e19440ea863b028a19a430a80cf035e19ac0ac86550726055422b8a8e821f1944064865703ae07fc33640d18ca2033c33084450cd5032605e80bb038d02ce26783d8813303c407b89e4812b0fec10440818c4618cc1e6863880df03c44f1406b8c3617ec01d86b0808b18e4307803b0de100d6005805f00c60042012c1b503fd00561808152801f100c4d7400b8016003c59b8014803f144c1ec400b8592007c2a4800b0e32103438b870905ea009434f862b0cfa066c01a81b502a601aa01ac20b04222a9c1588a9a804b18ac0888a75004a19f40d28152801715242068095066e082c10882d10e461a1414f863101a2002c0d9811114ea00940d28a7f154d002e318800b067e084435280e3033600d45538a2514aa023407489ce806b082c10882bb0b8629fc529808d01d226ea00fc01f008a10341a383370422115c04a82d50e5e1c942ee873b0882102a00fc71d068e0cdc1058211006a1c2423e87190dd61774148871f08a2007a022c2d105b21c4201ac70905be1c7200fc71b021e1be41e682bc802f11bc0c7401582b6005c11d80150016010200bc015002e011401a806f003e2b1a037c40d00de0bdc180870a80df103403786090c0a177417f861080df00d4206806f02fa020407d832100d6133c28682c70e221c4c0b8870881031ccc17f872280df10342ee872305f6025201ac40d0d0217dc01a82ff05ee1a3c2ee8684806b01bc00a8035068e0cdc1058adf010204cc342832d0bba1162040c0a90a660c62037c05900de19e41238652808b01141058ab304222b0c0408acd05721bda040c347066e11641088ac3041e2aec563808114e501be02b85f6808b005c02280150416084456d82150afe151c0ed8179011a2a92022c0170cee05e40bf8015068e0cdc107808d05921bdc55786f908b20a7c58986fa803f05e40468aa8802f005c323801f024227ca00fc017041e28841a3801f0a9a02cc0dc816913f206ec505401f841e28841db80450422288c2c5826905ce28a200bc20f1442082c50c82751451005604c833704160cfc10680150ffa0c9a00ac099041619d40ad8015137a286400b86210416030407b864503962b8200bc20b0cea0d1c34b8167150205dc0aa8ae5003e1aca00ac09902b619d41a38015002e1a5c0b389f902aa1acc50589f902ea007c51740178132056c00a80170cea01bc06481a50c410326081806a80df056c50182111446083c5108675019218840c581cf02de0b9c037418b866e0cfc012806b14ea06c44f283ab01e228aa0b7c67503ba089c37985dd0ddd03260ad8a0a802b02640ad8017002a19d40b7818b019205cc0f086450c4203dc0e58ac883c30304310418b8132056c00a801702de19d431080c101ee03cc074864503962aac0c58a5683970cdc19f83a90756050453a8110819319d419b833f0192030407b80e90c8a2a1c52083a9028229d2064c20d01922a0a0b7c347041a059c0b78a8303960326195820f150a0d7c19b83430a5e03242bf853f064627d454481150589072e074834b148105be33a817302ee2b3434b867502aa1acc1a38167003f0d1c19b85c108b1005e04c8675068e005c0b381ca802f261400b89ab06be005404c867503960264106821104061bac10789c9139a270c2f583470402062c0b489970372007c03782a1053e085c2bb8ac50a2e099411440178422273404c8675068e08340b789a502ce05a410181b90dd601bc14f86e8802b005400b898482b70cdc0684099841a082c12e842301320834105825d0846056c106820b04ba108c0f3872b0a020c7c2d5857302d6065c31a81e114121aa20f3c20d0416097421181f509fe079c067806a83eb084c304823103ea1824106820b04ba108c1c7814f0c62091c382843d034a1a12118c20d041609741c7802500d6199c1fa80570c6210442e3849f0506040c3524213841a082c12e842309fa084c18f815b80d6033c0ad421389fa0834105825d071e108c2d283ef0b8a10441f883f5041a083c14c8247051217cc02a8212845b108c0a8422589ae12f2092c2f7028501ae012814f0016003c118800f00a61b44107806b0dce2c4c36c83e305f601ac3738505004a196c09284c10d8a128c357828d02861b32109c0a900d901ae109806b0dba0be4179421380d61b7427980250cb617fc0f4c0570152115418e406b881a1b6436486d103d20a3c3668261052201aa0f4c6c9095e1b8408783cd0da212bc1a383370416084422c82bc80d71b24366820b041a083c108806b0d89) (q (ReplayFast.packedGroup 6 0x14282803b025e0154032869301ae051c1f1836b0d8e1b5c03b85dd0db501de01d805701520bdc03681330a62131c24f813480cb0154062805b000a01141a480bd067202e403f81110ce606540ea84d70c86115c50b405580b602f405c81cf00aa065c0c6806480e3065c0228505007602f400480b701721254210807100820dac146818d0d421a8c34c81250d35015603a803b00aa03240b5405580b6073c03a803b00aa19bc06b82a3014e14c41f7849f0ade04d426381fc80ab001402d81d100ea03140228349017a0ce40068345017202ec0428077051e0a44137821f162629b402a81bf037a29a45338a63059e299203bc0450a0a192c1f1836b00aa02443904055817a02e40428055007604bc0a380a7008a0f8c01d8057008a07ac05e80b9163e01dc0c94075818a016c2fe81cf0be9016e06280bd017601140e480750d8217ec002803b025e1ab40a380178076011428280bd017607241f1806b06d61ad429883ef0d76163c2b7861b002e05ac35e828f00b61ada00bc0bd0172065c0cf80170d2101d605e80bb008a07242fd80c50d5a029c061861b035601d40fe40c5800a05141bb40c3808a02f405d81c909f2177435e400582b20014049c03b017a02ec02281c90bf61afc30d816f0d22095406786c0800b01140ac81ff021e0014319809302de1a9a049c03b017a02dc05c834102aa035c4ee817f148a0f4c52180f7011a263a002c159008a07fc087803b017a02dc05c8341000a17bc0b785f902aa035c4ee817f148a0f4c0688a42800b00ec02281590a120524087800502de01ee350869908b617743514005801600ec02b834906820ce41a28271008a07fc0cb81550262024c002862d0c46116c03cc5dd0c5d00160aa803b03d602f405b80ad017202ec06b8283116628e44ee8a3f0aa2155408080ff037e031406182070ab202740c3807b00f211942318004812700ec02b804503fe065c049813f01ae0a0c0d38184827f033c31b413180760fd40f584f708c204c40a6813f0b6a024c2ae825e829b00ec18582550c5904c601d849b038204c4316413f88c213dc01d805707ea07ac29b85b4821f00ec2fa868702b2185c0b7866f04aa033c04d40d18726033c30640c98ae214d415140ab8baa1472040c11506ed01d62b8853500d70a8c01d4055861a0c2c38a4045819200ec02a80450c72186c0ab85ee808b05c4211842100aa01ac05b8339017202041488071043e01d42738701008a09dc13c89be810303240408731021e05f40554081807613d404080ab02fa0c1415b8600815702ac2f1405580aa18743728171027e01d605b80b900e2108403a406b8192015401d812f016e02e4068818100d61874372814f00e204ac03ac42300e901ae0c58055007604bc0068345029e0e6c038814d0522108c0cd806b03a601120cdc0b7017226044ca80eb1395062e0c58055007604bc05b80b90c72053c0c7c071084611fa0c5c055007604bc0a784f500e200ec05b80b908460adc23f85ee830301540bbc273007504de03f819481a30324068813702ee1cc40e986bc82ef04dc0bb817d82fa0c1436181cf0d1905f638081d30d6905de09b80ab8a0202ac01d817703a60a2c2fd417780760a2c307417180aa056601d812f029d053631c81d30c3504de02a8136827f1b6c279813f0265034602a80d1026f1b9436d8137027f0c14363413780aa1b942798133807607a42fe40d181a21cc4087c50100760adc30740d181920344040830506061bd2040c081007503f605b80b907290346064803b0bc6020635e81570c0d01660aa8a3c80ab03440a2813f00aa183c39b80cf00761ce412a816f0d55015609f80fd01a2051402a83390682043c05e80bb00b21a1c0eb81c70d7d015609f80fd01a203ec099808100aa04dc02c408180760fd427980b70172015c0548b2300da0f2429a80750b9a020209fc0d1028a03ec099803b0bde18cc31c8181060a188a07ec0d1028a0d2405e80b70672033c0b7845301fa04fc30b40fd86720d2422980bd016e04fc07e85f4827f02340b640fd80761a1c09f809a81a300ec097814b0a2603440a6861281a302f405d80d102b205bc07e81c702a505be05e80b9065d03f601d80b7017202ec07e8a3b13e2039c06b80c114d606bc3374159817a02e4064861b02b20cbc30c4159807602f405d80fd14c2055430b4153807602dc05c86710d22030406b89e0829b00ec1a480bd016e0ce405c864f019e0f6432684530c7a06bc221863f01ae2914528817313d901560a2805480e3002403840d1817a02ec0e380d0827f09543374137817a02ec2fa81d7038e17ea099c73102661a0c05e80bb03ae071c35e41338c5e02e4099864b028a1ca409b80cf0e5a05641c98a4c826f18bc01d80bd0172035c19786a2826718bc01d80bd016e02ec0e386bd01fa27c40608682821f033c1d340e581da2792068c0d10c7a19c40ec868c81a303440eb81df0c81034632781d50d85019630b819f0cdd016605b80b908fd015606781588077015401d806500b20a62040c38f0821016602c803a80ab00ec02a805982820dda02ac377027e019406485dd00aa182c38386df0d7e1cdc02c814c80ab02f405b80b900aa0204099816d011215241908137036d0206339868d03a619c202ac08106420d2405e80b7067202e405d84d10a1a) (ReplayFast.packedGroup 6 0x7442b413180ae04c2041c2dd05c6020a021c04304ae0fda091c06d024612e404e4157874200da05ec0bd058504ce25181328133148c04c8a5701d228aa0aac15502ae1edc16a87b282af055c16887b482ab1ec40aa87ae81cf280c55580f71355037e07980e7132d02a606a80df003202a20abc2df02ab0b643d641258eaa1d3c3ab875f0e9604943ae402b833a00aa0a1c1430232047451d415382a625e408d897e82a7046408e89a2829b10a4538414993de046c500414393b6046c4f0413f8ea61dbc0cc8766826b1de43bb82d10ef504a651580f9130900ae015809b035604a2099c505097904c61e38036825b012c144412380da122a04ac001046d013e04a804e805b00b406e4111822228541218a1a8223092411e8a1e821f00e404941018786027207fca93023d03f624184870139036e5158a19047e2872045c08b0181035e045809281a70304029400b80160bc2011c0870046034a03fc1f100fe024a069c00501820042068c017027900b6016802901250326137826d07860bba015c19d0e9a026c0d08750800300040154073800201ca03bc00100ed031600082c081870004165406b800201aa060c001078902f6000842e817300041d940b78002154a05ac001090902be0008204815b0004276405b8002016a011c001004502a6000838880ab000402a40a780020f5a052c0011631028e0008b16813b0004275409380020292027c04f0f190246000802b0469020e16b884e81030b7c16a87e880eb1f8c16c87de80b30cd41d3400382461dca000c0030001013e0f18796807b06ac01e401d85b62132004c2d910b5000e26d84d306220c5c001808309820f8c14c400381260c4400e87d70006136c26980090976020a004c313062a0bac1b8800306220c4c00e809310861eac18b85190b5e027408e891505ce245a001c311003a024c3d5844b06260c5c1de8091015204b4027880f03aa000c2198221014d000e18886fd00060204400400386d213a426d80a309a613840c8819501aa01d400180590011020618887ab101e0554040888a81530c4c18b83bd0622007404988430f560c5415680d30102027644e82e7113d0246048808281270c4c00e80a900f60c5c04980ad0ee610ec28c809c815b136c2698221152612ea049c09305ea1ea406087828127024c3d340ab8f0e0be43c140a98faa0bd43e940a78626245448782cf122d020e00e8311062601ec0418842813b0c4c44f8895059e2272049c0c10f01024626d84d3097d020e42382fd107101ee03d830305ea2112040c0c10f0901ee41e82f9106d0076225831106260c5c204808104d6007421182af0842255403d8351052a08ec1288259129a24e443b808301ee165444e4083855e05941cb85b9158a090421d894a803b16cc2108423055e09d413c893504b2220400e80f70105007613c8275126a09444a38259110225a42118409055e0074041c595115900760b2823b06aa00741cb84270b722b1412082a512bd007610380af06aa0e5c00e85b88103108427284db091e01e41e3407b84f609e4493407982420c6a012c219004901de20f8414805700bc015407581aa0e241c0800280e70e0c223400b80161292038c00b06c901b6005854e80d7002c2a24069801606b2032c00b08590186005850680bb002c200405b80160f3a02cc00b07c1015e00583f880ab002c17440458016124a020c00b010500e600587648023002c008403780160d32012c019115203bc4464017801604bc01d805c801b018c11740098912114a002c081002e184c012800d000a002405b80b908460a34020847e802f005c0128037001a0a3c30381450db6029c01d80570c5e001403682b70a620fbc263849f0ade04d40fb80d7084601c201bc045004a14141f1836b028a0014030803705ee00e42f185fc80730bdc0128145002e001401d80bd017202a42f180550c3a021403b80d70d2500de00b8005008a009428283e306d60514030849b01220c2420484af007607ac05686010d8e17b43118057015213242b8856b0a6a02742b0806901b6071401c803701fa01cc07f80ab064900360128005008a00ec006834504de2c4c1bb814500b20184032860100b61b1a032c017000a00ec09282f70bc61b2a030c03b0dae180c02dc501056d016605b8377004a01141f18345001a09bc58980050172016c03080590c5a063c3904061804a001405b80b90c4e063c381405b816e009400280b90dfa063c311405984c2001455f833904ae0792012c025002e001401d80bd017218cc343805900b61a9a02cc16f02b100960ac816f008a056401d80610a12052403d815900c2016401d804500ca185c12a80250135019600b8005008a00ec05e80b902aa12ac51e856301ae086c31180b500f1016602281590a12052400b8005007602f405c862d01ae016433f4061802e0564002803b017a02e42f7816f0bea17e402dc0d700b1005e05e80bb008a072402d861b002e1904002816f02a5016e0bb8017817a02ec02281c90bf6001402d81450d5a186c053806b002e0fbc360856f035607e202dc0bb017a01140e4803b0bf6015c00286bf0b32024c356400580b6001403081cf0c2d018600280c50c39015602a86db0da601843674055808a00ec0068345051e1b1c13786cb16261b5c0a182fb0d9d001603a80c5008a))) (q (q (ReplayFast.packedGroup 6 0x24a012c0050081006605d804c8027048409c4011821a108c26a84dd0ba604ac00884bd03e607b408981ef03e2138c24580b1005600941df80e111f1004656a801100b607c450980190ba60454050803f08ea2a4c0ae80d9016e07ec009887d10d221ac1bd8173018d02860508011811a004202dc1f303da016c24480bf029e138c016839f0a4102fe02d84890021016e02d803f0021016e050803f83e2284c00c80d509c607b405f4011810e001456a805b0ba604340288011007e108c066405b8182016a03ac07502a103c6095814a815702ac3cc82ff0f0902ae17b80aa81d3001404f40ad809206d404480ad002e051c0908049036602ba024c1ef00b602940248a09015d01260f7804900b7001402d8064815f02bc0e3408b86b2004a042c08b00a501c60db82030b960212034c12b1526130a02cc12b0846130c08685dd00b200142408503053a0a6403880690139006e26782248027006c0748012817300fc01c80c48107021c03540678642144414b401d803a11ec04180b88027004c2f240218042019a077c24b047a2712076c0ed0486093c4e340ed95de09144ec40cd819a044401281a90bba0cea02cc059058503ae08f829308b1039e277812480e701cc11b40b3835e02cc2d340c981920bb2037ca2700de260a072c0e50fc61fc418387d681cb03943e983030fb5039618083050fcd03863a7876303a61d42063c355018e0e6206ec2f7060a2152005c00b066a0aa2057c167015e058a02ac0d50032015204bc407053100c6018847e805310fc04b802881b714ec4e940b183e20d3a020c1610081027e028801080170aa4153833d001501060848040812302440bf89d901d2297a048c17f01ee03ac4cf40318162027c0ba809113ba03c44fe4029806203741c28029051102fe09b81b681730b84169885e816f02fc066824b049221f2058c47f013e025204dc08501360f6a057c437039901060208194813f05cc0bf89a701ee2a3a04dc09b0555007600e847a81370f2c2e5408f811e056a04ac98d146e03c44f64091931a05d44bd408f82ca28cc0b98a8c803b020c00e400990a2002442c408186f2094c04d402d884200b203ac147083204f202fc0010126024402f8010809b0004049804d0021018623580ae80870404194403d808e04b2016c03d0006050406a8019013e01fc016403d8846000c0a2803d0a16044408f827d020a124405b846d01022b5424a806105220a3c05c813f064e108c08f8ad501b6142c248846d04fa041405b804307a20b4c0bc875a80c3108c285849108da09f42358105016e044403a8061027e025419340618846142c248846d08d604440304081807a142c211849108da11ac088800308120384058854900eb01d4030c25d0002054a01ec003028a108c20480610522020424e809f051e01fc047852904460c9c1c8803d02b20b841c5403d807a067c0d582d31009020600180e1010202c43be8777093a0b543bc406180060514030800308461024070809f014202c42af804e816302c400140e1822a03b455589ab155a291c54c837b024e10e412683971406155c2df40b1824e1252040c081153a093c4d440818492092c4d6407581c204d2030ca090055003e04d808100e9000e001854b03060542001c00f02a21084001400f8006007c0ff83ec8007000c0078150800707fc3b9809f0142157c00180cf0352013c030873f02f602c2030c0f301c9010e3b4877103321d6200ac24f136d003e04f8061001e028400a811f04fa0414021801f0301005604f80610142000c504855f009e1dcc00f80e500561d143a48743002a1d1a070c0e10f220b4c3c540e185ae0b743c440a18142023a057c4d708d204c2030c0bb00920d8c087400f8846054400784d107b1003e0798103011e01f42188423013e04f40a540038006174c007811f020a0dc424a80439412023c057817101c1003e11680cf00071dcc00780030989003e50485d30006003c077814700c204ec073843f0abe03d4021847a81eb14a401e82dd05c213ec41040ef800a000c2e98103003e018421f802d00ca012c04b829a80c3003c3b98494801f045c001ca090006018421f825d011e095c19880e08007003c0a8806100061252030c22d001f040c047807d001e018407380ed06e616ea030ca970862037a007c0cf093a055400787730206007c00285d3092a10fc0168065009605aa007c00f152e023c03e81030862108c07780610286149203ac075013503be115836103fe0fa2007c42301de023c03e810308622a5c29280f30292003a079c08f00fa0182077c11b0311037e06f847881db11dc07680f3132d03b607780ed13a103ce07c80ed14ad039e073812901ea03ca072c0e5029a047408c8a6e81cb0394516400388321094001805307b2011c0c0c13d028d054e12e828d0471050e0a180ed02a505260a180e9029103ce07989d0823707fc0a840e593e6046c50540df81be03944c2417b857e282c0bd8a2e82fb167c29e87d082470f7c091411189c6135424840db8222036a0bbc46f091505c6198833d04fd010e0b8804282030f04080417182e22a7411e8aa082e3090c1248a9482470f94091416f89ae13342454059867a01620b5c0970531048e281812282630014098403d807a1fec0d1881c82cb05fc0ba89fa82b31e342968770803b) (ReplayFast.packedGroup 5 0x34200dc0ed01b500562388024802304cc00885c080270e740ab40078a96007c14e40038026142c00184230282048409381450042065c0038029003605dc0b780a9039a009c14784c5002a008c016401580460052016c17d08fe025a00dc0070842108c00d4029800e108421180290037006c0654029851a000c211814100260014028802904de0ccc05a80368053000c028800706ae0a4414681270242108c0a080130a1600a412c8177091605bc05481cd08d203a40b3807d00660aa4033802d01ca039a016c08f00620102014c0070006049c09084210846142c1ba80610915001e0108003084605040098029051a0144549800704b900a60108003004e03a403180928043108c00980210052008c12e40218846047c29080230059001e01080b68007108c01d80390026000c14a803d00a5000e2858007002600fc0018037005e0c6c198817700a6038c02381b500e900fe01f8052807700e4009841706a609f402d8045005f09741b780368053087407f402780720a52009c013051a00ec000839f0112029c02640138846142c00983b50a920a54143809280270014235802f09ae11b40394011886a05a42c080110666004c03f8a1280230ebc22780110972001401383dd00da01da013c503002212e40148027000a02ac058811a80530044226844f005203c201dc00102bd00a6097803b00b900460088005089a113c58f802900b203aa014c1ff0006020c0a340118912001400884a9011201aa013c0a3010900460258011008a02fa008c44f000a113402b804b0156120c210850b028206cc01480270b460042014c5490366142c210800500ae00a405e80368053001405e84a100860044014829480970414227844d0a16001402b809d08d6108403c81310096008c032402f805e017a053c141014d019e1768285019100e605d80670522001402880390056005c07d814e810f02240438002817f0134044800280cf02ec03380bd800203a200ac015064d02ee0c1828080cf019c19084d1000a00d40158005007a00e200ac015049203ba00ac015048a090c4e04015802a2b6205cc001046500de12b825c80232c7c1c68011006d02de00880d6816b004405c4073802201ca058c0110245010e00880428033004400c405f8022017a055c01101f90006008800080ef004403b40a780220312052c0110169028e00880a6813b004404e40a18022157a020c04101561e5204bc5270efe1dd4182877a812700440514085802202f203dc3fd012d01162e980848083010403d4037806e011406184c080b7106414e404d8022034a020c30101b9008e0088022807f0044052402b8022)) (q (ReplayFast.packedGroup 3 0x7c3b58013161a00940118005013e0004001807d001a0144095823b0022045401c806504ba00dc010807100d20ccc19a800b0011004e03c8039029e005c03d813c80232c340128055015a00b4013814f004a108400881a9009206dc0028093006a0224046810b022a00e400a80190552002411d80b9003a1dac00d8099010100260d48005005e004c018800f009e11fc2738091012a12c400482b300dd00c60d4809900530204014402f83520ad400e80288033098c00c809a805b012401281af024202ba014ca2f13a62bfc0458a58804f009400b81070b9201fc2538166804b021c026402184ba147c137401f87fa) (ReplayFast.packedGroup 2 0x25025600140018035004a00040a280390531000e0088001000602cc0b18025019e2c3408a8039014a024c05081ff000e06a411d816d001e037c014400380aa0092000c02500aa00040128039000a027c03e802b006a0a52000c0790026)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15386 : (runProg 6 (evenMask 217) (s15386,get4 s15386 0) p15386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h70 h74 h76 h78 h84 h88 h94 h102 h104 h106 h108
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u72 := (R u104 (R u88 (R u70 Z395 70) 88) 104)
  have u73 := (R u78 (R u76 (R u74 Z486 74) 76) 78)
  have u90 := (R u78 (R u76 (R u74 Z497 74) 76) 78)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u77 := (R u78 (R u74 (R u70 Z702 70) 74) 78)
  have u80 := (R u78 (R u74 (R u70 Z708 70) 74) 78)
  have u110 := (R u78 (R u74 (R u70 Z715 70) 74) 78)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s15386 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5621 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1659,(R Z7227 u94 94),Z1659,Z1659⟩,(R u127 Z2847 127),(R (R Z4014 u72 72) u102 102)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z6024,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z2001 u40 40),(R Z7592 u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3099,(R Z4404 u90 90)⟩,⟨⟨Z1038,Z6472,Z1038,Z1038⟩,⟨Z2359,(R Z7851 u110 110),Z2359,Z2359⟩,(R u63 Z3274 63),(R Z4618 u102 102)⟩,⟨⟨Z1341,Z6756,Z1341,Z1341⟩,(R u113 Z2624 113),Z3642,(R (R (R Z5278 u84 84) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5748,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u106 106),(R Z7267 u108 108),(R (R (R Z1763 u66 66) u102 102) u106 106),(R (R (R Z1763 u66 66) u102 102) u106 106)⟩,(R u104 (R u88 Z2901 88) 104),(R Z4216 u84 84)⟩,⟨⟨(R u79 Z752 79),(R Z6214 u108 108),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2096,Z7657,Z2096,Z2096⟩,(R u127 Z3153 127),Z4450⟩,⟨⟨(R u88 (R u70 Z1105 70) 88),(R Z6526 u94 94),(R u88 (R u70 Z1105 70) 88),(R u88 (R u70 Z1105 70) 88)⟩,(R (R (R Z2503 u80 80) u108 108) u110 110),Z3324,Z4694⟩,⟨⟨Z1401,Z6781,Z1401,Z1401⟩,Z2685,Z3759,(R Z5338 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u72 72) u84 84),(R Z5803 u102 102),(R (R (R Z190 u66 66) u72 72) u84 84),(R (R (R Z190 u66 66) u72 72) u84 84)⟩,⟨Z1822,(R Z7327 u108 108),Z1822,Z1822⟩,Z2977,Z4266⟩,⟨⟨Z875,Z6256,Z875,Z875⟩,⟨Z2191,(R Z7711 u94 94),Z2191,Z2191⟩,(R (R Z3227 u94 94) u110 110),Z4506⟩,⟨⟨(R u88 Z1212 88),Z6590,(R u88 Z1212 88),(R u88 Z1212 88)⟩,(R u113 Z2533 113),Z3491,(R Z5196 u84 84)⟩,⟨⟨Z1456,Z6845,Z1456,Z1456⟩,(R u113 Z2738 113),Z3810,(R Z5510 u90 90)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z5962,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1873,(R Z7412 u94 94),Z1873,Z1873⟩,(R u63 Z3025 63),(R Z4342 u106 106)⟩,⟨⟨(R Z966 u84 84),Z6316,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2256,(R Z7760 u108 108),Z2256,Z2256⟩,(R u127 Z3258 127),Z4544⟩,⟨⟨Z1274,(R (R Z6674 u108 108) u110 110),Z1274,Z1274⟩,(R u113 Z2568 113),Z3589,(R (R Z5233 u84 84) u90 90)⟩,⟨⟨Z1522,(R Z7177 u94 94),Z1522,Z1522⟩,Z2790,Z3879,(R (R Z5567 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5653,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7237,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2859,(R Z4036 u72 72)⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z6182,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z2029,(R Z7625 u108 108),Z2029,Z2029⟩,Z3112,(R Z4414 u90 90)⟩,⟨⟨Z1057,Z6482,Z1057,Z1057⟩,(R u63 (R u15 Z2411 15) 63),(R u127 Z3294 127),(R Z4652 u106 106)⟩,⟨⟨Z1364,Z6761,Z1364,Z1364⟩,(R u113 Z2635 113),Z3661,(R (R Z5292 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5772 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1788,(R (R Z7283 u108 108) u110 110),Z1788,Z1788⟩,(R u49 Z2920 49),(R (R Z4228 u84 84) u106 106)⟩,⟨⟨(R u15 Z767 15),Z6222,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2133 u73 73) u106 106),(R (R Z7678 u108 108) u110 110),(R (R Z2133 u73 73) u106 106),(R (R Z2133 u73 73) u106 106)⟩,(R u127 Z3164 127),Z4460⟩,⟨⟨(R u88 Z1115 88),Z6548,(R u88 Z1115 88),(R u88 Z1115 88)⟩,(R u49 Z2518 49),Z3335,Z4710⟩,⟨⟨Z1409,Z6819,Z1409,Z1409⟩,(R Z2696 u84 84),Z3763,(R Z5385 u102 102)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z5817 u106 106),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1832,Z7340,Z1832,Z1832⟩,Z2989,(R Z4288 u106 106)⟩,⟨⟨Z887,(R Z6274 u108 108),Z887,Z887⟩,⟨(R Z2237 u108 108),(R (R Z7724 u94 94) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3241 63),(R Z4520 u102 102)⟩,⟨⟨(R u88 (R Z1230 u84 84) 88),Z6600,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,(R u113 Z2538 113),Z3498,(R Z5204 u84 84)⟩,⟨⟨(R Z1495 u94 94),(R Z6858 u108 108),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2753,Z3829,(R Z5532 u90 90)⟩⟩,⟨⟨⟨(R (R Z374 u6 6) u24 24),Z5978,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1896,(R Z7419 u110 110),Z1896,Z1896⟩,(R u127 Z3045 127),Z4358⟩,⟨⟨Z973,Z6404,Z973,Z973⟩,⟨Z2318,Z7768,Z2318,Z2318⟩,(R u127 Z3262 127),(R Z4564 u106 106)⟩,⟨⟨(R (R Z1286 u73 73) u90 90),(R Z6684 u108 108),(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,(R u113 Z2572 113),Z3613,(R (R Z5240 u84 84) u106 106)⟩,⟨⟨(R u63 (R u15 Z1572 15) 63),Z7185,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2801,Z3886,(R Z5573 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z5692 u106 106),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7246 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2884 u24 24) u40 40),(R Z4048 u72 72)⟩,⟨⟨(R u15 Z634 15),(R Z6190 u94 94),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 Z2073 104),(R (R Z7638 u94 94) u108 108),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R Z3122 u108 108),Z4422⟩,⟨⟨Z1072,(R Z6498 u94 94),Z1072,Z1072⟩,(R u127 (R u79 Z2437 79) 127),(R u127 Z3298 127),(R Z4668 u106 106)⟩,⟨⟨Z1390,Z6767,Z1390,Z1390⟩,Z2654,Z3682,(R Z5299 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5784,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1812,(R Z7287 u110 110),Z1812,Z1812⟩,(R u113 Z2943 113),(R Z4240 u84 84)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6242,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2138,(R Z7689 u94 94),Z2138,Z2138⟩,Z3195,Z4474⟩,⟨⟨(R Z1151 u24 24),Z6560,(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u113 Z2525 113),Z3392,Z4718⟩,⟨⟨Z1427,(R Z6829 u94 94),Z1427,Z1427⟩,Z2700,Z3769,(R Z5401 u106 106)⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),(R Z5842 u106 106),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u104 Z1845 104),(R Z7352 u94 94),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R Z3012 u106 106),(R Z4314 u90 90)⟩,⟨⟨(R (R Z913 u66 66) u84 84),Z6286,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z2243,(R (R Z7729 u94 94) u110 110),Z2243,Z2243⟩,(R u127 Z3250 127),(R Z4528 u106 106)⟩,⟨⟨(R u88 (R (R Z1234 u72 72) u84 84) 88),Z6618,(R u88 (R (R Z1234 u72 72) u84 84) 88),(R u88 (R (R Z1234 u72 72) u84 84) 88)⟩,(R u49 Z2542 49),Z3539,(R (R Z5224 u84 84) u90 90)⟩,⟨⟨Z1502,(R Z6875 u108 108),Z1502,Z1502⟩,Z2774,Z3847,(R Z5550 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z5994,(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨(R Z1922 u102 102),(R Z7481 u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z3057 127),(R Z4374 u90 90)⟩,⟨⟨Z980,(R Z6430 u108 108),Z980,Z980⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z7804 u110 110),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,(R u63 Z3266 63),Z4586⟩,⟨⟨Z1292,(R Z6696 u110 110),Z1292,Z1292⟩,(R u113 Z2576 113),Z3618,(R (R Z5261 u84 84) u106 106)⟩,⟨⟨(R u127 (R u79 Z1598 79) 127),(R Z7191 u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2806,(R Z3990 u72 72),(R Z5583 u90 90)⟩⟩⟩,⟨⟨⟨⟨Z88,Z5716,Z88,Z88⟩,⟨Z1737,(R Z7252 u108 108),Z1737,Z1737⟩,(R u104 (R u88 Z2895 88) 104),(R Z4202 u84 84)⟩,⟨⟨(R u15 Z732 15),Z6200,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R (R Z2080 u72 72) u102 102) 104),(R Z7647 u108 108),(R u104 (R (R Z2080 u72 72) u102 102) 104),(R u104 (R (R Z2080 u72 72) u102 102) 104)⟩,(R u63 Z3128 63),(R Z4434 u102 102)⟩,⟨⟨Z1083,(R (R Z6514 u94 94) u108 108),Z1083,Z1083⟩,(R Z2476 u40 40),Z3318,Z4680⟩,⟨⟨Z1395,(R Z6775 u110 110),Z1395,Z1395⟩,Z2671,Z3735,(R Z5309 u84 84)⟩⟩,⟨⟨⟨Z153,(R (R Z5798 u102 102) u106 106),Z153,Z153⟩,⟨Z1817,Z7294,Z1817,Z1817⟩,(R u113 Z2958 113),(R Z4250 u84 84)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6248,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2144,(R Z7696 u94 94),Z2144,Z2144⟩,Z3208,(R Z4488 u106 106)⟩,⟨⟨(R u88 Z1158 88),Z6572,(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u113 Z2529 113),Z3464,Z4730⟩,⟨⟨Z1447,Z6840,Z1447,Z1447⟩,(R u113 Z2727 113),Z3793,(R Z5418 u90 90)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5849 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u104 Z1857 104),(R Z7391 u108 108),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R (R Z3016 u90 90) u106 106),Z4326⟩,⟨⟨Z940,Z6298,Z940,Z940⟩,⟨Z2248,Z7738,Z2248,Z2248⟩,(R u127 Z3254 127),Z4536⟩,⟨⟨Z1242,(R Z6656 u108 108),Z1242,Z1242⟩,(R u49 Z2548 49),Z3575,(R (R (R Z5228 u84 84) u90 90) u106 106)⟩,⟨⟨Z1509,Z6882,Z1509,Z1509⟩,Z2778,Z3864,(R (R Z5557 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u15 Z524 15),(R Z6014 u110 110),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1932,(R (R Z7583 u94 94) u108 108),Z1932,Z1932⟩,Z3086,(R Z4392 u90 90)⟩,⟨⟨Z990,(R Z6450 u94 94),Z990,Z990⟩,⟨Z2351,Z7842,Z2351,Z2351⟩,(R u63 Z3270 63),(R Z4600 u102 102)⟩,⟨⟨Z1299,Z6749,Z1299,Z1299⟩,(R u49 Z2597 49),Z3633,(R Z5271 u84 84)⟩,⟨⟨Z1629,(R Z7222 u108 108),Z1629,Z1629⟩,(R u127 Z2834 127),(R Z3998 u72 72),Z5598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5636 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7233 u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z2849 127),(R Z4030 u72 72)⟩,⟨⟨(R u79 Z555 79),Z6170,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u104 Z2004 104),(R Z7600 u108 108),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3101,(R Z4406 u90 90)⟩,⟨⟨Z1046,(R Z6474 u108 108),Z1046,Z1046⟩,Z2360,(R u127 Z3291 127),Z4634⟩,⟨⟨Z1350,Z6758,Z1350,Z1350⟩,(R u113 Z2632 113),Z3644,(R (R Z5280 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5768 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1765,(R Z7278 u108 108),Z1765,Z1765⟩,(R u104 (R u88 Z2904 88) 104),(R (R Z4218 u84 84) u102 102)⟩,⟨⟨(R u79 Z753 79),(R Z6216 u108 108),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2107,(R Z7662 u108 108),Z2107,Z2107⟩,(R u127 Z3154 127),Z4454⟩,⟨⟨(R u70 Z1108 70),Z6534,(R u70 Z1108 70),(R u70 Z1108 70)⟩,(R u49 Z2509 49),Z3325,Z4696⟩,⟨⟨Z1403,(R Z6782 u94 94),Z1403,Z1403⟩,Z2687,Z3760,Z5340⟩⟩,⟨⟨⟨Z194,(R Z5807 u102 102),Z194,Z194⟩,⟨Z1826,Z7329,Z1826,Z1826⟩,Z2978,Z4270⟩,⟨⟨Z878,Z6260,Z878,Z878⟩,⟨Z2214,(R (R Z7718 u94 94) u108 108),Z2214,Z2214⟩,(R (R Z3228 u94 94) u110 110),Z4510⟩,⟨⟨(R u88 Z1217 88),Z6592,(R u88 Z1217 88),(R u88 Z1217 88)⟩,(R u113 Z2535 113),Z3493,(R Z5197 u84 84)⟩,⟨⟨Z1470,(R Z6851 u108 108),Z1470,Z1470⟩,(R u113 Z2743 113),Z3813,(R Z5519 u90 90)⟩⟩,⟨⟨⟨(R u79 Z344 79),Z5966,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1874,Z7413,Z1874,Z1874⟩,(R u63 Z3031 63),Z4350⟩,⟨⟨(R Z967 u84 84),(R Z6330 u108 108),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2259,(R Z7761 u108 108),Z2259,Z2259⟩,(R u127 Z3259 127),Z4548⟩,⟨⟨(R (R Z1282 u73 73) u90 90),(R (R Z6676 u108 108) u110 110),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,(R u113 Z2569 113),Z3595,(R (R Z5234 u84 84) u90 90)⟩,⟨⟨(R Z1525 u14 14),Z7182,(R Z1525 u14 14),(R Z1525 u14 14)⟩,Z2794,Z3880,(R (R Z5568 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5656 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7243 u94 94) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2880 u40 40),(R Z4038 u72 72)⟩,⟨⟨(R u76 Z599 76),Z6184,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u104 Z2061 104),(R Z7626 u108 108),(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R Z3118 u108 108),(R Z4416 u90 90)⟩,⟨⟨Z1058,Z6488,Z1058,Z1058⟩,(R u63 (R u15 Z2417 15) 63),(R u127 Z3295 127),(R Z4656 u106 106)⟩,⟨⟨Z1369,Z6762,Z1369,Z1369⟩,(R u113 Z2636 113),Z3668,(R (R Z5294 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5773 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1789,(R Z7284 u108 108),Z1789,Z1789⟩,(R u49 Z2921 49),(R Z4232 u84 84)⟩,⟨⟨(R u15 Z768 15),Z6226,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2134 u73 73) u106 106),(R Z7679 u108 108),(R (R Z2134 u73 73) u106 106),(R (R Z2134 u73 73) u106 106)⟩,(R u127 Z3165 127),Z4466⟩,⟨⟨(R u88 (R u70 Z1118 70) 88),(R Z6552 u108 108),(R u88 (R u70 Z1118 70) 88),(R u88 (R u70 Z1118 70) 88)⟩,(R u49 Z2521 49),Z3352,Z4712⟩,⟨⟨Z1412,(R Z6824 u108 108),Z1412,Z1412⟩,(R Z2697 u84 84),Z3764,(R Z5386 u102 102)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z5838 u106 106),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1833,Z7341,Z1833,Z1833⟩,Z2990,Z4298⟩,⟨⟨Z888,(R Z6276 u108 108),Z888,Z888⟩,⟨(R Z2238 u108 108),(R (R Z7725 u94 94) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3247 63),Z4522⟩,⟨⟨(R u88 (R (R Z1231 u72 72) u84 84) 88),Z6608,(R u88 (R (R Z1231 u72 72) u84 84) 88),(R u88 (R (R Z1231 u72 72) u84 84) 88)⟩,(R u113 Z2539 113),Z3517,(R (R Z5208 u84 84) u90 90)⟩,⟨⟨(R (R Z1496 u77 77) u94 94),Z6860,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,Z2756,Z3830,(R Z5540 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),(R Z5986 u94 94),(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨(R Z1918 u102 102),(R Z7423 u94 94),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z3049 127),Z4362⟩,⟨⟨Z974,Z6410,Z974,Z974⟩,⟨Z2319,(R Z7788 u108 108),Z2319,Z2319⟩,(R u127 Z3263 127),Z4568⟩,⟨⟨(R Z1287 u73 73),(R Z6686 u108 108),(R Z1287 u73 73),(R Z1287 u73 73)⟩,(R u113 Z2573 113),Z3614,(R Z5245 u84 84)⟩,⟨⟨(R u63 (R u15 Z1573 15) 63),Z7186,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2802 u102 102),Z3934,(R Z5575 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5710 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1723,(R Z7247 u94 94),Z1723,Z1723⟩,(R (R Z2885 u24 24) u40 40),(R Z4190 u84 84)⟩,⟨⟨(R u15 Z727 15),Z6194,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z7642 u94 94),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,(R Z3123 u108 108),Z4426⟩,⟨⟨Z1075,(R Z6500 u94 94),Z1075,Z1075⟩,(R u127 (R u79 Z2443 79) 127),(R u127 Z3299 127),(R Z4672 u106 106)⟩,⟨⟨Z1392,(R Z6768 u94 94),Z1392,Z1392⟩,Z2665,Z3686,(R Z5301 u84 84)⟩⟩,⟨⟨⟨Z139,Z5788,Z139,Z139⟩,⟨Z1813,(R Z7289 u110 110),Z1813,Z1813⟩,(R u113 Z2946 113),(R Z4242 u84 84)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6243,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2139,(R (R Z7692 u94 94) u108 108),Z2139,Z2139⟩,Z3196,Z4476⟩,⟨⟨(R Z1153 u24 24),Z6562,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2526 113),Z3395,Z4720⟩,⟨⟨(R u76 Z1430 76),(R (R Z6834 u94 94) u108 108),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u49 Z2706 49),Z3771,Z5404⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u66 66) 70) u72 72) u102 102),(R Z5843 u106 106),(R (R (R u70 (R Z296 u66 66) 70) u72 72) u102 102),(R (R (R u70 (R Z296 u66 66) 70) u72 72) u102 102)⟩,⟨Z1848,Z7356,Z1848,Z1848⟩,(R Z3013 u90 90),(R Z4316 u90 90)⟩,⟨⟨(R (R Z915 u66 66) u90 90),Z6288,(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z2244,Z7733,Z2244,Z2244⟩,(R u127 Z3251 127),Z4530⟩,⟨⟨Z1235,Z6620,Z1235,Z1235⟩,(R u49 Z2544 49),Z3540,(R (R Z5225 u84 84) u90 90)⟩,⟨⟨Z1504,(R Z6877 u108 108),Z1504,Z1504⟩,Z2775,Z3849,(R (R (R Z5552 u90 90) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z420 1),Z5996,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1923,(R Z7567 u94 94),Z1923,Z1923⟩,(R u127 Z3063 127),(R Z4378 u90 90)⟩,⟨⟨Z984,(R Z6432 u108 108),Z984,Z984⟩,⟨(R Z2347 u77 77),(R (R Z7833 u108 108) u110 110),(R Z2347 u77 77),(R Z2347 u77 77)⟩,(R u63 Z3267 63),Z4588⟩,⟨⟨Z1293,Z6702,Z1293,Z1293⟩,(R u113 Z2577 113),Z3619,(R Z5266 u84 84)⟩,⟨⟨(R u127 (R u79 Z1599 79) 127),(R Z7197 u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u63 Z2814 63),(R Z3992 u72 72),(R Z5584 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z5732 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1760 u66 66) u102 102) u106 106),Z7254,(R (R (R Z1760 u66 66) u102 102) u106 106),(R (R (R Z1760 u66 66) u102 102) u106 106)⟩,(R u104 Z2897 104),(R Z4206 u84 84)⟩,⟨⟨(R u15 Z735 15),Z6202,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R Z2081 u72 72) 104),(R Z7648 u110 110),(R u104 (R Z2081 u72 72) 104),(R u104 (R Z2081 u72 72) 104)⟩,(R u63 Z3140 63),Z4438⟩,⟨⟨Z1085,(R (R Z6516 u94 94) u108 108),Z1085,Z1085⟩,Z2477,Z3320,Z4684⟩,⟨⟨Z1396,Z6776,Z1396,Z1396⟩,Z2673,Z3739,(R Z5312 u84 84)⟩⟩,⟨⟨⟨Z160,(R (R Z5800 u102 102) u106 106),Z160,Z160⟩,⟨Z1818,(R Z7296 u94 94),Z1818,Z1818⟩,Z2965,Z4254⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6250 u94 94),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2147,(R (R Z7707 u94 94) u108 108),Z2147,Z2147⟩,(R Z3224 u110 110),Z4494⟩,⟨⟨(R u88 Z1161 88),Z6580,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u113 Z2530 113),Z3465,Z4732⟩,⟨⟨Z1452,Z6842,Z1452,Z1452⟩,(R u113 Z2731 113),Z3794,(R Z5419 u90 90)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5852 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u104 Z1863 104),(R Z7392 u110 110),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R (R Z3017 u90 90) u106 106),Z4328⟩,⟨⟨Z941,(R Z6306 u94 94),Z941,Z941⟩,⟨Z2250,(R Z7754 u108 108),Z2250,Z2250⟩,(R u127 Z3255 127),Z4538⟩,⟨⟨Z1251,(R Z6660 u110 110),Z1251,Z1251⟩,(R u49 Z2549 49),Z3577,(R (R Z5229 u84 84) u90 90)⟩,⟨⟨Z1511,Z7173,Z1511,Z1511⟩,Z2779,Z3866,(R (R Z5558 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u15 Z529 15),(R Z6016 u110 110),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1941,(R (R Z7584 u94 94) u110 110),Z1941,Z1941⟩,Z3091,(R (R Z4396 u90 90) u106 106)⟩,⟨⟨Z1023,Z6456,Z1023,Z1023⟩,⟨Z2353,(R (R Z7845 u108 108) u110 110),Z2353,Z2353⟩,(R u63 Z3271 63),(R Z4604 u102 102)⟩,⟨⟨Z1301,Z6751,Z1301,Z1301⟩,(R u49 Z2598 49),Z3635,(R Z5273 u84 84)⟩,⟨⟨(R Z1630 u24 24),(R Z7223 u110 110),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u127 Z2837 127),(R Z4002 u72 72),(R Z5601 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7235,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2850 127),(R Z4032 u72 72)⟩,⟨⟨(R u79 Z557 79),Z6172,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 Z2007 104),(R Z7607 u108 108),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3108,(R Z4408 u90 90)⟩,⟨⟨Z1048,(R Z6476 u108 108),Z1048,Z1048⟩,Z2362,(R u127 Z3292 127),Z4636⟩,⟨⟨Z1362,(R Z6759 u108 108),Z1362,Z1362⟩,(R u113 Z2633 113),Z3649,(R (R Z5281 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5769 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1770,(R Z7279 u110 110),Z1770,Z1770⟩,(R u104 (R u88 Z2905 88) 104),(R (R Z4220 u84 84) u102 102)⟩,⟨⟨(R (R u79 (R Z757 u77 77) 79) u80 80),(R Z6218 u110 110),(R (R u79 (R Z757 u77 77) 79) u80 80),(R (R u79 (R Z757 u77 77) 79) u80 80)⟩,⟨(R Z2130 u106 106),(R Z7673 u108 108),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3162 127),Z4456⟩,⟨⟨(R u70 Z1112 70),Z6536,(R u70 Z1112 70),(R u70 Z1112 70)⟩,(R u49 Z2510 49),Z3326,Z4704⟩,⟨⟨Z1405,(R Z6813 u108 108),Z1405,Z1405⟩,Z2690,Z3761,(R Z5356 u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5810 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1827,Z7331,Z1827,Z1827⟩,Z2981,Z4276⟩,⟨⟨Z879,Z6264,Z879,Z879⟩,⟨Z2230,(R Z7722 u94 94),Z2230,Z2230⟩,(R (R Z3229 u94 94) u110 110),Z4516⟩,⟨⟨(R u88 Z1223 88),Z6594,(R u88 Z1223 88),(R u88 Z1223 88)⟩,(R u113 Z2536 113),Z3495,(R (R Z5199 u84 84) u102 102)⟩,⟨⟨Z1471,Z6853,Z1471,Z1471⟩,(R u113 Z2745 113),Z3823,(R Z5522 u90 90)⟩⟩,⟨⟨⟨(R u79 Z346 79),Z5968,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1886,Z7415,Z1886,Z1886⟩,(R u63 Z3036 63),Z4354⟩,⟨⟨Z969,(R Z6336 u110 110),Z969,Z969⟩,⟨Z2295,(R Z7762 u108 108),Z2295,Z2295⟩,(R u127 Z3260 127),Z4550⟩,⟨⟨(R Z1283 u90 90),(R Z6680 u108 108),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u113 Z2570 113),Z3601,(R Z5236 u84 84)⟩,⟨⟨(R u63 (R u15 Z1563 15) 63),(R Z7183 u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2797,Z3881,(R (R Z5570 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5671,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7244 u94 94) u110 110),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2882 u24 24) u40 40),(R Z4042 u72 72)⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z6186,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R u104 Z2062 104),(R Z7629 u110 110),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R Z3120 u108 108),(R Z4418 u90 90)⟩,⟨⟨Z1070,(R Z6494 u94 94),Z1070,Z1070⟩,(R u63 (R u15 Z2420 15) 63),(R u127 Z3296 127),(R Z4660 u106 106)⟩,⟨⟨Z1388,Z6763,Z1388,Z1388⟩,Z2645,Z3672,(R (R Z5296 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5775,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1796,(R Z7285 u108 108),Z1796,Z1796⟩,(R u49 Z2932 49),(R Z4234 u84 84)⟩,⟨⟨Z811,Z6228,Z811,Z811⟩,⟨(R Z2135 u73 73),(R Z7680 u108 108),(R Z2135 u73 73),(R Z2135 u73 73)⟩,(R u127 Z3166 127),Z4470⟩,⟨⟨(R u70 Z1121 70),(R Z6556 u110 110),(R u70 Z1121 70),(R u70 Z1121 70)⟩,(R u49 Z2522 49),Z3357,Z4714⟩,⟨⟨(R Z1419 u12 12),Z6826,(R Z1419 u12 12),(R Z1419 u12 12)⟩,(R Z2698 u84 84),Z3765,(R Z5397 u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5839 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1834,(R Z7350 u94 94),Z1834,Z1834⟩,Z2992,Z4306⟩,⟨⟨Z889,(R Z6280 u110 110),Z889,Z889⟩,⟨(R Z2240 u108 108),(R (R Z7726 u94 94) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3248 127),Z4524⟩,⟨⟨(R u88 (R Z1232 u72 72) 88),(R Z6612 u108 108),(R u88 (R Z1232 u72 72) 88),(R u88 (R Z1232 u72 72) 88)⟩,(R u113 Z2540 113),Z3524,(R (R Z5222 u84 84) u90 90)⟩,⟨⟨(R (R Z1497 u77 77) u94 94),(R Z6869 u108 108),(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,Z2767,Z3831,(R (R Z5544 u90 90) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z5990,(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨(R Z1919 u102 102),(R Z7429 u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z3050 127),Z4366⟩,⟨⟨Z978,Z6414,Z978,Z978⟩,⟨(R (R Z2343 u77 77) u110 110),(R Z7790 u108 108),(R (R Z2343 u77 77) u110 110),(R (R Z2343 u77 77) u110 110)⟩,Z3264,Z4572⟩,⟨⟨Z1289,(R Z6692 u110 110),Z1289,Z1289⟩,(R u113 Z2574 113),Z3616,(R Z5248 u84 84)⟩,⟨⟨(R u127 (R u79 Z1589 79) 127),Z7187,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2803 u102 102),(R Z3939 u102 102),(R Z5579 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5711,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1735,Z7248,Z1735,Z1735⟩,(R u88 Z2889 88),(R Z4194 u84 84)⟩,⟨⟨(R u15 Z728 15),Z6196,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),Z7643,(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,Z3124,Z4428⟩,⟨⟨Z1076,(R Z6504 u94 94),Z1076,Z1076⟩,(R u127 (R u79 Z2446 79) 127),(R u127 Z3300 127),Z4674⟩,⟨⟨Z1393,Z6771,Z1393,Z1393⟩,Z2666,Z3703,(R Z5303 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5796 u102 102) u106 106),Z141,Z141⟩,⟨Z1814,Z7290,Z1814,Z1814⟩,(R u113 Z2947 113),(R Z4244 u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6244,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2141,(R (R Z7693 u94 94) u110 110),Z2141,Z2141⟩,Z3197,(R Z4478 u102 102)⟩,⟨⟨(R Z1154 u24 24),Z6564,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2527 113),Z3397,Z4724⟩,⟨⟨(R u76 Z1439 76),(R Z6836 u94 94),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u49 Z2707 49),Z3773,Z5406⟩⟩,⟨⟨⟨Z300,(R Z5846 u106 106),Z300,Z300⟩,⟨(R u104 Z1851 104),(R Z7384 u110 110),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R (R Z3014 u90 90) u106 106),Z4318⟩,⟨⟨Z917,Z6290,Z917,Z917⟩,⟨Z2245,(R Z7736 u108 108),Z2245,Z2245⟩,(R u127 Z3252 127),Z4532⟩,⟨⟨Z1236,Z6624,Z1236,Z1236⟩,(R u49 Z2545 49),Z3542,(R (R (R Z5226 u84 84) u90 90) u102 102)⟩,⟨⟨Z1505,(R Z6878 u110 110),Z1505,Z1505⟩,Z2776,Z3854,(R (R Z5554 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z426 1),Z5998,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1929,(R Z7573 u108 108),Z1929,Z1929⟩,Z3071,(R Z4384 u90 90)⟩,⟨⟨Z985,Z6438,Z985,Z985⟩,⟨Z2349,(R Z7835 u108 108),Z2349,Z2349⟩,(R u63 Z3268 63),(R (R Z4594 u102 102) u106 106)⟩,⟨⟨Z1295,Z6706,Z1295,Z1295⟩,Z2593,Z3620,(R (R Z5268 u84 84) u102 102)⟩,⟨⟨Z1606,Z7215,Z1606,Z1606⟩,(R u63 Z2815 63),(R (R Z3994 u72 72) u90 90),(R Z5586 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z5736 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1761 u66 66) u102 102),(R Z7260 u108 108),(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,(R u88 Z2898 88),(R Z4210 u84 84)⟩,⟨⟨(R u15 Z741 15),Z6204,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R (R Z2082 u72 72) u102 102) 104),Z7649,(R u104 (R (R Z2082 u72 72) u102 102) 104),(R u104 (R (R Z2082 u72 72) u102 102) 104)⟩,(R u127 Z3151 127),(R Z4444 u106 106)⟩,⟨⟨Z1094,(R (R Z6520 u94 94) u110 110),Z1094,Z1094⟩,(R Z2478 u40 40),Z3321,Z4688⟩,⟨⟨Z1398,Z6777,Z1398,Z1398⟩,Z2679,Z3756,Z5315⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5801 u102 102) u106 106),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1820,(R Z7321 u94 94),Z1820,Z1820⟩,Z2968,(R Z4258 u90 90)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6252 u94 94),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2150,(R (R Z7708 u94 94) u110 110),Z2150,Z2150⟩,(R Z3225 u94 94),Z4498⟩,⟨⟨Z1181,(R Z6584 u108 108),Z1181,Z1181⟩,(R u113 Z2531 113),Z3488,(R (R Z4824 u72 72) u90 90)⟩,⟨⟨Z1453,(R Z6843 u108 108),Z1453,Z1453⟩,(R u113 Z2732 113),Z3799,(R Z5429 u90 90)⟩⟩,⟨⟨⟨(R u79 Z340 79),Z5853,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1868 u108 108),Z7395,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3018,Z4330⟩,⟨⟨(R Z964 u84 84),Z6310,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2253,Z7757,Z2253,Z2253⟩,(R u127 Z3256 127),Z4540⟩,⟨⟨Z1254,Z6664,Z1254,Z1254⟩,(R u49 Z2550 49),Z3579,(R (R Z5230 u84 84) u90 90)⟩,⟨⟨Z1513,Z7175,Z1513,Z1513⟩,Z2781,Z3868,(R Z5564 u90 90)⟩⟩,⟨⟨⟨(R u79 (R u76 Z543 76) 79),Z6018,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1948 u6 6) u40 40),(R Z7585 u94 94),(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,Z3094,(R Z4400 u90 90)⟩,⟨⟨Z1025,Z6460,Z1025,Z1025⟩,⟨Z2354,(R Z7847 u108 108),Z2354,Z2354⟩,(R u63 Z3272 63),(R Z4606 u102 102)⟩,⟨⟨Z1303,Z6752,Z1303,Z1303⟩,(R u49 Z2610 49),Z3639,(R Z5275 u84 84)⟩,⟨⟨(R Z1631 u24 24),Z7224,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u127 Z2841 127),(R Z4006 u72 72),Z5606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5648,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7236,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2852 127),(R Z4034 u72 72)⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z6174,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u104 Z2010 104),(R Z7624 u108 108),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3110,(R Z4410 u90 90)⟩,⟨⟨Z1051,(R Z6480 u110 110),Z1051,Z1051⟩,Z2365,(R u127 Z3293 127),Z4638⟩,⟨⟨Z1363,(R Z6760 u110 110),Z1363,Z1363⟩,(R u113 Z2634 113),Z3651,(R (R Z5284 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5770 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1771,Z7280,Z1771,Z1771⟩,Z2912,(R Z4222 u84 84)⟩,⟨⟨(R u15 Z766 15),(R Z6220 u110 110),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2131 u73 73) u106 106),(R Z7674 u110 110),(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,(R u127 Z3163 127),Z4458⟩,⟨⟨(R u88 (R u70 Z1114 70) 88),Z6540,(R u88 (R u70 Z1114 70) 88),(R u88 (R u70 Z1114 70) 88)⟩,(R u49 Z2514 49),Z3328,Z4708⟩,⟨⟨Z1407,Z6817,Z1407,Z1407⟩,(R Z2695 u84 84),Z3762,(R (R Z5383 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z5813 u102 102),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1828,(R Z7338 u108 108),Z1828,Z1828⟩,Z2984,(R Z4280 u102 102)⟩,⟨⟨Z886,Z6272,Z886,Z886⟩,⟨(R Z2236 u108 108),(R (R (R Z7723 u94 94) u108 108) u110 110),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3234 63),(R Z4518 u102 102)⟩,⟨⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),Z6596,(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,(R u113 Z2537 113),Z3496,(R (R Z5201 u84 84) u106 106)⟩,⟨⟨(R (R Z1494 u77 77) u94 94),Z6855,(R (R Z1494 u77 77) u94 94),(R (R Z1494 u77 77) u94 94)⟩,Z2750,Z3826,(R Z5530 u90 90)⟩⟩,⟨⟨⟨(R Z349 u72 72),Z5970,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1894,Z7417,Z1894,Z1894⟩,(R u63 Z3037 63),Z4356⟩,⟨⟨Z972,Z6338,Z972,Z972⟩,⟨Z2300,(R Z7763 u110 110),Z2300,Z2300⟩,(R u127 Z3261 127),Z4552⟩,⟨⟨(R (R Z1285 u73 73) u90 90),(R Z6682 u108 108),(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,(R u113 Z2571 113),Z3602,(R Z5237 u84 84)⟩,⟨⟨(R u63 (R u15 Z1569 15) 63),(R Z7184 u110 110),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2800 u102 102),Z3884,(R (R Z5571 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5676 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7245 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2883 u24 24) u40 40),(R Z4046 u72 72)⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z6188,(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R u104 Z2064 104),Z7631,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R Z3121 u108 108),(R Z4420 u90 90)⟩,⟨⟨Z1071,(R Z6496 u94 94),Z1071,Z1071⟩,(R u63 (R u15 Z2421 15) 63),(R u127 Z3297 127),(R Z4664 u106 106)⟩,⟨⟨Z1389,Z6766,Z1389,Z1389⟩,Z2647,Z3680,(R (R Z5297 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5777,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1798,(R Z7286 u108 108),Z1798,Z1798⟩,(R u113 Z2940 113),(R Z4238 u84 84)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6234,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2137,(R Z7681 u108 108),Z2137,Z2137⟩,Z3177,Z4472⟩,⟨⟨Z1129,Z6558,Z1129,Z1129⟩,(R u49 Z2524 49),Z3359,Z4716⟩,⟨⟨(R u76 Z1426 76),Z6827,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R Z2699 u84 84),Z3767,(R Z5399 u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5841 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1838,(R Z7351 u94 94),Z1838,Z1838⟩,Z3002,Z4310⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),Z6282,(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨Z2241,(R (R Z7728 u94 94) u110 110),Z2241,Z2241⟩,(R u127 Z3249 127),(R Z4526 u106 106)⟩,⟨⟨(R u88 (R (R Z1233 u72 72) u84 84) 88),(R Z6616 u110 110),(R u88 (R (R Z1233 u72 72) u84 84) 88),(R u88 (R (R Z1233 u72 72) u84 84) 88)⟩,Z2541,Z3536,(R (R Z5223 u84 84) u90 90)⟩,⟨⟨Z1501,(R Z6870 u110 110),Z1501,Z1501⟩,Z2769,Z3832,(R Z5549 u90 90)⟩⟩,⟨⟨⟨(R (R Z378 u24 24) u40 40),Z5992,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1920 u102 102),(R (R Z7439 u94 94) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3051 127),(R Z4370 u90 90)⟩,⟨⟨Z979,Z6416,Z979,Z979⟩,⟨(R (R Z2344 u77 77) u110 110),Z7795,(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,(R u63 Z3265 63),Z4576⟩,⟨⟨Z1290,(R Z6694 u110 110),Z1290,Z1290⟩,(R u113 Z2575 113),Z3617,(R Z5258 u84 84)⟩,⟨⟨(R u127 (R u79 Z1595 79) 127),Z7190,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2805 u102 102),(R (R Z3982 u72 72) u84 84),(R Z5582 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5715,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1736,Z7251,Z1736,Z1736⟩,(R u104 Z2891 104),(R (R Z4198 u84 84) u90 90)⟩,⟨⟨(R u15 Z731 15),Z6198,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),Z7646,(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,(R u63 Z3127 63),Z4432⟩,⟨⟨Z1081,(R Z6512 u94 94),Z1081,Z1081⟩,(R u127 (R u79 Z2447 79) 127),Z3317,Z4676⟩,⟨⟨Z1394,(R Z6774 u108 108),Z1394,Z1394⟩,Z2670,Z3719,(R Z5308 u84 84)⟩⟩,⟨⟨⟨Z147,(R (R Z5797 u102 102) u106 106),Z147,Z147⟩,⟨Z1815,Z7291,Z1815,Z1815⟩,(R u113 Z2956 113),(R Z4246 u84 84)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6246,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2142,(R Z7694 u94 94),Z2142,Z2142⟩,Z3201,Z4482⟩,⟨⟨(R u88 Z1156 88),Z6570,(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u113 Z2528 113),Z3399,Z4726⟩,⟨⟨(R (R Z1442 u84 84) u90 90),Z6839,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u49 Z2719 49),Z3774,Z5413⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5848 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u104 Z1856 104),(R Z7389 u108 108),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R (R Z3015 u90 90) u106 106),Z4322⟩,⟨⟨Z922,Z6292,Z922,Z922⟩,⟨Z2247,(R Z7737 u110 110),Z2247,Z2247⟩,(R u127 Z3253 127),Z4534⟩,⟨⟨Z1239,(R Z6654 u108 108),Z1239,Z1239⟩,(R u49 Z2547 49),Z3553,(R (R Z5227 u84 84) u90 90)⟩,⟨⟨Z1507,Z6881,Z1507,Z1507⟩,Z2777,Z3861,(R (R Z5555 u90 90) u102 102)⟩⟩,⟨⟨⟨Z512,Z6000,Z512,Z512⟩,⟨Z1930,Z7577,Z1930,Z1930⟩,Z3085,(R (R Z4388 u90 90) u102 102)⟩,⟨⟨Z986,Z6442,Z986,Z986⟩,⟨Z2350,(R Z7839 u110 110),Z2350,Z2350⟩,(R u63 Z3269 63),(R (R Z4596 u102 102) u106 106)⟩,⟨⟨Z1297,Z6748,Z1297,Z1297⟩,Z2594,Z3632,(R (R Z5270 u84 84) u106 106)⟩,⟨⟨(R Z1627 u24 24),(R Z7216 u94 94),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u63 Z2826 63),(R (R Z3996 u72 72) u90 90),(R Z5589 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z5741,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1762 u66 66) u106 106),Z7262,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R u88 Z2900 88),(R Z4212 u84 84)⟩,⟨⟨(R u79 Z751 79),Z6212,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2084,(R Z7655 u108 108),Z2084,Z2084⟩,(R u127 Z3152 127),Z4448⟩,⟨⟨(R u88 Z1103 88),(R Z6522 u94 94),(R u88 Z1103 88),(R u88 Z1103 88)⟩,(R Z2479 u40 40),Z3322,Z4692⟩,⟨⟨Z1399,Z6778,Z1399,Z1399⟩,Z2681,Z3758,(R Z5327 u90 90)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z5802 u102 102),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1821,Z7324,Z1821,Z1821⟩,Z2972,Z4262⟩,⟨⟨Z864,Z6254,Z864,Z864⟩,⟨Z2153,(R Z7710 u94 94),Z2153,Z2153⟩,(R (R Z3226 u94 94) u110 110),Z4502⟩,⟨⟨(R u88 Z1210 88),(R Z6588 u110 110),(R u88 Z1210 88),(R u88 Z1210 88)⟩,(R u113 Z2532 113),Z3489,(R (R Z5194 u84 84) u90 90)⟩,⟨⟨Z1455,(R Z6844 u110 110),Z1455,Z1455⟩,(R u113 Z2733 113),Z3800,(R Z5509 u90 90)⟩⟩,⟨⟨⟨(R u79 Z341 79),Z5858,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1871,Z7396,Z1871,Z1871⟩,(R u63 Z3024 63),(R Z4334 u102 102)⟩,⟨⟨(R Z965 u84 84),Z6314,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2254,(R (R Z7759 u108 108) u110 110),Z2254,Z2254⟩,(R u127 Z3257 127),Z4542⟩,⟨⟨Z1260,Z6668,Z1260,Z1260⟩,(R u49 Z2551 49),Z3587,(R (R Z5231 u84 84) u90 90)⟩,⟨⟨Z1518,Z7176,Z1518,Z1518⟩,Z2788,Z3875,(R (R Z5566 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u79 (R u76 Z544 76) 79),Z6022,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1977,(R Z7587 u94 94),Z1977,Z1977⟩,Z3096,(R Z4402 u90 90)⟩,⟨⟨Z1037,Z6464,Z1037,Z1037⟩,⟨Z2356,(R Z7848 u108 108),Z2356,Z2356⟩,(R u63 Z3273 63),(R Z4608 u102 102)⟩,⟨⟨Z1306,(R Z6753 u94 94),Z1306,Z1306⟩,(R u113 Z2623 113),Z3641,(R Z5276 u84 84)⟩,⟨⟨(R (R Z1655 u80 80) u94 94),Z7226,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u127 Z2846 127),(R Z4008 u72 72),Z5615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15386 ok15386)
