import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s35050 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 8117396136133673811988) (lf 57349)) (node (lf 188431) (lf 83566373568528) (lf 188431) (lf 188431)) (node (lf 127008023060679) (lf 119852807749684) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257865) (lf 860288695038050342) (lf 15638257865) (lf 15638257865))) (node (node (lf 1122313) (lf 3211625) (lf 8560172045895129923620) (lf 1122313)) (node (lf 1515685) (lf 6862891440528599253016) (lf 1515685) (lf 1515685)) (node (lf 12322848423038629232654) (lf 963880277192015936) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577880275) (lf 1044940129527726140) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971768328) (lf 963859940656201752) (lf 7305757431078695960632) (lf 1224996691971768328)) (node (lf 33538661834773) (lf 9150593950447406153752) (lf 33538661834773) (lf 33538661834773)) (node (lf 991305) (lf 630578720997998600) (lf 991305) (lf 991305)) (node (lf 14020102025499227553852) (lf 6789068426640514777096) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 101715094446217) (lf 136352529055796) (lf 101715094446217) (lf 101715094446217)) (node (lf 102816351084699) (lf 102258474123310) (lf 102816351084699) (lf 102816351084699)) (node (lf 827459) (lf 1044912086343999500) (lf 827459) (lf 827459)) (node (lf 3293443) (lf 7231862344203410636812) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597573) (lf 3506497) (lf 8117459186528457113620) (lf 1597573)) (node (lf 1564815) (lf 981870486713761808) (lf 1564815) (lf 1564815)) (node (lf 7047028805) (lf 1008923970718318644) (lf 7047028805) (lf 7047028805)) (node (lf 15906726091) (lf 1062954526560845862) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490135177) (lf 3252619) (lf 7305712385186817523750) (lf 13490135177)) (node (lf 15771984011) (lf 1116976278525034520) (lf 15771984011) (lf 15771984011)) (node (lf 15034073288) (lf 123152819290176) (lf 15034073288) (lf 15034073288)) (node (lf 7986896983) (lf 1044957722250641476) (lf 7986896983) (lf 7986896983))) (node (node (lf 7748434236364146507923) (lf 963877533110681628) (lf 7453367414664683094076) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 85766202359836) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439131) (lf 1004406080123928584) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513899808129212) (lf 8707601867903835865096) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537361547) (lf 109964249595968) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311925) (lf 102262098051118) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925315) (lf 1004406080929234964) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 8707628891700623392780) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630618117) (lf 3260747) (lf 6789167521225479897124) (lf 4630618117)) (node (lf 1335331) (lf 109955995041808) (lf 1335331) (lf 1335331)) (node (lf 50033081278475) (lf 927841584031465526) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980484331) (lf 882803389875388466) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624369291) (lf 10939293712) (lf 6936777505910978658346) (lf 13624369291)) (node (lf 1062952877562298508) (lf 819738702581776408) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 679957) (lf 8265123239698251857992) (lf 679957) (lf 679957)) (node (lf 8121032761) (lf 990902981514461258) (lf 8121032761) (lf 8121032761))) (node (node (lf 85772108734596) (lf 117658683621422) (lf 8707755023276515573828) (lf 85772108734596)) (node (lf 1515577) (lf 837755300114546716) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 1062924286098661384) (lf 6510321693) (lf 6510321693)) (node (lf 2056439) (lf 7231952413996934955016) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 138546787123235) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 1117005965339246638) (lf 1564859) (lf 1564859)) (node (lf 1876165) (lf 1044916484390510612) (lf 1876165) (lf 1876165)) (node (lf 3490079) (lf 6125057704176870785044) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543577607) (lf 3178845) (lf 7453313358275015016484) (lf 1543577607)) (node (lf 1876133) (lf 136347495432208) (lf 1876133) (lf 1876133)) (node (lf 1663117) (lf 1008908577555349562) (lf 1663117) (lf 1663117)) (node (lf 16040911055) (lf 1004411580903374904) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973579) (lf 13086752784) (lf 8560118010396182773810) (lf 1140973579)) (node (lf 92487031319406406334308386) (lf 8265042148516679974936) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1108007568553951382) (lf 9298167932724164952142) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255135803) (lf 1062970471157170268) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 13086752820) (lf 14429905047) (lf 14429905047)) (node (lf 16711622809) (lf 9298059818845317169180) (lf 16711622809) (lf 16711622809)) (node (lf 794719) (lf 1004406080392364044) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 7748515291257270468616) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386137229) (lf 1008923977362178134) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 963870381587218484) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 882795693293994020) (lf 16040911015) (lf 16040911015)) (node (lf 3309867) (lf 7748380189865518874644) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548869) (lf 3326265) (lf 7305757411287486660628) (lf 548869)) (node (lf 1319067) (lf 900803493189845008) (lf 1319067) (lf 1319067)) (node (lf 8486466157489772093634) (lf 138546787123252) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712016073) (lf 1004410480183771174) (lf 16712016073) (lf 16712016073))) (node (node (lf 40133315338245) (lf 3178861) (lf 8707755005684329529380) (lf 40133315338245)) (node (lf 15637717129) (lf 7895909108658213191704) (lf 15637717129) (lf 15637717129)) (node (lf 16040714443) (lf 1117002666804314176) (lf 16040714443) (lf 16040714443)) (node (lf 16309182643) (lf 1004411581708681284) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 89620399128600) (lf 8707709980683172020280) (lf 5570207763)) (node (lf 31339638464533) (lf 9298275989428408090648) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510157849) (lf 1004384089891045384) (lf 6510157849) (lf 6510157849)) (node (lf 14020102025498287898684) (lf 7453151213295266594824) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 828746454143238280) (lf 100066497396790) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150620029098) (lf 123151745187886) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942115) (lf 860277698713649172) (lf 942115) (lf 942115)) (node (lf 3383707) (lf 8707601870102859120652) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3195205) (lf 8560235087493820203028) (lf 1204363)) (node (lf 4362346525) (lf 3490037776) (lf 4362346525) (lf 4362346525)) (node (lf 13490512069) (lf 1008926169741606964) (lf 13490512069) (lf 13490512069)) (node (lf 16846250187) (lf 882810541734133802) (lf 16846250187) (lf 16846250187))) (node (node (lf 1812045835) (lf 3219847) (lf 8117396146029278461990) (lf 1812045835)) (node (lf 1400973) (lf 83567179104280) (lf 1400973) (lf 1400973)) (node (lf 63227757748243) (lf 138546787516480) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130791) (lf 909835989198389318) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004497941) (lf 89620667564060) (lf 8707746011679214305340) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 1008892084880834588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 891817738707189768) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 6789167505832317108232) (lf 1007735) (lf 1007735))) (node (node (lf 14698111123) (lf 113262784528448) (lf 14698111123) (lf 14698111123)) (node (lf 11658900734477227950108) (lf 113254932676654) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1876069) (lf 891817739512496148) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 7231952416195958210572) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3408207) (lf 7453250307880231714852) (lf 9463472261)) (node (lf 417827) (lf 123151745187856) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 1116992771199598646) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484325) (lf 909832140035276850) (lf 16980484325) (lf 16980484325))) (node (node (lf 15944059559947) (lf 10939293760) (lf 7231952432688632627242) (lf 15944059559947)) (node (lf 11142328850567594852390) (lf 8264979098121896673304) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 761925) (lf 1008916275210747976) (lf 761925) (lf 761925)) (node (lf 17249018089) (lf 1044946171204460618) (lf 17249018089) (lf 17249018089))) (node (node (lf 3691192343) (lf 123151745310766) (lf 8707908145663846449220) (lf 3691192343)) (node (lf 35737953558553) (lf 927827290380304412) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305051) (lf 1004384090159480844) (lf 15101305051) (lf 15101305051)) (node (lf 2023663) (lf 8117396129536604045320) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280084) (lf 927851479636181059) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 1135024762163740718) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449944167) (lf 1062972117538930708) (lf 7449944167) (lf 7449944167)) (node (lf 3227941) (lf 6936714443421567451156) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 8707691955289546227748) (lf 2617434119)) (node (lf 10846928735012479320070) (lf 1117002666804314128) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14832722061) (lf 8265042167208377647162) (lf 14832722061) (lf 14832722061)) (node (lf 1657395039200723052) (lf 945860937456959544) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154239499) (lf 10939662352) (lf 7748479285549995622450) (lf 3154239499)) (node (lf 102816619585683) (lf 8043708241229526974488) (lf 102816619585683) (lf 102816619585683)) (node (lf 712777) (lf 1008926170815397978) (lf 712777) (lf 712777)) (node (lf 16980598971) (lf 1062977062656868447) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910025) (lf 109964249595956) (lf 1677910025) (lf 1677910025)) (node (lf 67624059232307) (lf 9298086840443081441308) (lf 67624059232307) (lf 67624059232307)) (node (lf 1843423) (lf 891817738975625228) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 8560181037701221892104) (lf 8657969217) (lf 8657969217))) (node (node (lf 6936696433977169445004) (lf 1008926169741606979) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13490495621) (lf 1116992771199516724) (lf 13490495621) (lf 13490495621)) (node (lf 9076870068535266164902) (lf 909832139095752740) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457327) (lf 7231889370199221420052) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548871) (lf 3506491) (lf 8560136008302017871892) (lf 548871)) (node (lf 1826977) (lf 1008889885857349648) (lf 1826977) (lf 1826977)) (node (lf 8486466157489704943750) (lf 109958679560244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 909818390569893926) (lf 7315742795) (lf 7315742795))) (node (node (lf 9740205143286557491204) (lf 3342701) (lf 8707809048879858073636) (lf 9740205143286557491204)) (node (lf 1044936279761125512) (lf 9150287705672744402968) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16040714383) (lf 1117005965339246656) (lf 16040714383) (lf 16040714383)) (node (lf 138555110080740) (lf 945863686705791044) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 10134659219) (lf 837759151358033948) (lf 8117450199120411656248) (lf 10134659219)) (node (lf 11363446580124630417428) (lf 900805692213280796) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1794139) (lf 860280996443275272) (lf 1794139) (lf 1794139)) (node (lf 139105067049149) (lf 8707529810309797806088) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1946378259) (lf 102265520652346) (lf 1946378259) (lf 1946378259)) (node (lf 1548349) (lf 963870381587218478) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 1004393986301149204) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 7231871351402665394188) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 6936723459416915230756) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 113254932529168) (lf 6509830169) (lf 6509830169)) (node (lf 128106595147913) (lf 1117015860944044084) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 1004423674591936554) (lf 1941613) (lf 1941613))) (node (node (lf 5033517067) (lf 3506557) (lf 7748479278952925855782) (lf 5033517067)) (node (lf 15906349227) (lf 1008889885857579032) (lf 15906349227) (lf 15906349227)) (node (lf 133605361344659) (lf 8265069196502723313736) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880247) (lf 990900776048754758) (lf 16577880247) (lf 16577880247))) (node (node (lf 83417800140907063963435012) (lf 4295344163) (lf 8707773033276978577468) (lf 83417800140907063963435012)) (node (lf 100617327796375) (lf 6863008536317934354460) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 945860934235734024) (lf 1810525) (lf 1810525)) (node (lf 974943) (lf 6936777487219280986120) (lf 974943) (lf 974943))) (node (node (lf 8043618171440365453450) (lf 119859854393408) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 7516717102) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 909808494965243924) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 8117414146134136815628) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3227987) (lf 7231925407792333471780) (lf 10000375941)) (node (lf 1466531) (lf 100059853537296) (lf 1466531) (lf 1466531)) (node (lf 13893197963) (lf 9298059833138968330294) (lf 13893197963) (lf 13893197963)) (node (lf 7584211051) (lf 1044940128856637490) (lf 7584211051) (lf 7584211051))) (node (node (lf 1206980094371930122) (lf 83567380201488) (lf 7305793452179133595690) (lf 1206980094371930122)) (node (lf 1466419) (lf 963853888912883736) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1135017065582559304) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 990907379560972370) (lf 2056315) (lf 2056315))) (node (node (lf 10268893331) (lf 136347495456814) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023605) (lf 85769423683612) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853149) (lf 1004393985764278284) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 7305757404690416893960) (lf 1958079) (lf 1958079))) (node (node (lf 86322065875085) (lf 1008916280780783688) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 1117015860944044078) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 860285396368900132) (lf 7986798663) (lf 7986798663)) (node (lf 3162407) (lf 7748371182666264117268) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 7748479277853414228004) (lf 11208302727)) (node (lf 15503646887) (lf 1135024762163740688) (lf 15503646887) (lf 15503646887)) (node (lf 1941725) (lf 8265069188806141919290) (lf 1941725) (lf 1941725)) (node (lf 7986896947) (lf 1062954527768805432) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706439) (lf 89620398587928) (lf 7305793456577180106802) (lf 13892706439)) (node (lf 1089973376620322978) (lf 9298086838244058185752) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8120967255) (lf 1117015860944175200) (lf 8120967255) (lf 8120967255)) (node (lf 16846250171) (lf 6789032397843495747592) (lf 16846250171) (lf 16846250171))) (node (node (lf 2214797321) (lf 123151745187875) (lf 2214797321) (lf 2214797321)) (node (lf 67623924949035) (lf 981870488190664732) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843297) (lf 909804096918732812) (lf 1843297) (lf 1843297)) (node (lf 17249018081) (lf 6124985642184786214924) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117414155484147122316) (lf 123156241973344) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 47834058006599) (lf 963872580610506804) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642341) (lf 990896932388569124) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227955) (lf 7231925398996240449556) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 7748515297854340235284) (lf 1106053)) (node (lf 1826971) (lf 85764994203664) (lf 1826971) (lf 1826971)) (node (lf 40136939708425) (lf 981897974504865844) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255266859) (lf 990896932522786854) (lf 8255266859) (lf 8255266859))) (node (node (lf 13490004103) (lf 3457393) (lf 7231889380094826070054) (lf 13490004103)) (node (lf 10994736874783047434250) (lf 900803493190025240) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1695945) (lf 1135024762163740736) (lf 1695945) (lf 1695945)) (node (lf 16913465572) (lf 990899676537126980) (lf 16913465572) (lf 16913465572))) (node (node (lf 12013723795) (lf 107212853215260) (lf 8117513249515194957880) (lf 12013723795)) (node (lf 31339772796967) (lf 1116978477548290076) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 1004400582565707784) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224522429) (lf 7305649318299359805448) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3959644179) (lf 1008908582051905594) (lf 3959644179) (lf 3959644179)) (node (lf 33539064504349) (lf 102258876825646) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990887) (lf 1004400583371014164) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 6789167508031340363788) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 7748380198661611896868) (lf 2483101701)) (node (lf 10805813401) (lf 138546786975760) (lf 10805813401) (lf 10805813401)) (node (lf 15638012041) (lf 1135043453861691444) (lf 15638012041) (lf 15638012041)) (node (lf 1639371844329750628) (lf 860288695843356722) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13624254603) (lf 3408255) (lf 8117450189224807006246) (lf 13624254603)) (node (lf 1548429) (lf 819738699360550936) (lf 1548429) (lf 1548429)) (node (lf 1089990970752647314) (lf 8265105225299742343240) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9150697582724241866934) (lf 1062972120894373958) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 702645114753925252) (lf 109955994992675) (lf 8560280145480326545468) (lf 702645114753925252)) (node (lf 9076653869361651925158) (lf 837755296893321244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369947) (lf 1004423672310235144) (lf 8389369947) (lf 8389369947)) (node (lf 2105591) (lf 8117369107938839773192) (lf 2105591) (lf 2105591))) (node (node (lf 51129237069837) (lf 13087146048) (lf 51129237069837) (lf 51129237069837)) (node (lf 532543) (lf 1008916274136809518) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 990896931314827284) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 8707745985290935238668) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221798021) (lf 3293529) (lf 8707664933691781955620) (lf 13221798021)) (node (lf 1315106069256880132) (lf 1135009369000722448) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8634058124478159274122) (lf 1116992771199991862) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960495) (lf 882806686598291512) (lf 7449960495) (lf 7449960495))) (node (node (lf 10537246859) (lf 4496719888) (lf 6936804531906789441586) (lf 10537246859)) (node (lf 63225878454323) (lf 1116976278525181976) (lf 63225878454323) (lf 63225878454323)) (node (lf 135804116164807) (lf 9298122896727891165262) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 1044957723190165586) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 102265520603188) (lf 12282159251) (lf 12282159251)) (node (lf 11511308769138242404376) (lf 8043681221830785957916) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 139103322218653) (lf 1004400582834143244) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067577) (lf 8560136001704948105224) (lf 8658067577) (lf 8658067577))) (node (node (lf 88521223348365) (lf 981897979403911246) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 1135043453861691438) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 860290893927120932) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 6567788569145960087572) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3228003) (lf 7305793448880598712356) (lf 11208417415)) (node (lf 1515687) (lf 1135030259721961488) (lf 1515687) (lf 1515687)) (node (lf 15906414733) (lf 9150593969139103825978) (lf 15906414733) (lf 15906414733)) (node (lf 2023667) (lf 1004410481660166204) (lf 2023667) (lf 2023667))) (node (node (lf 10035172900632860393480) (lf 83567178965016) (lf 8560199075189475590194) (lf 10035172900632860393480)) (node (lf 33538930286643) (lf 8265123213309972791320) (lf 33538930286643) (lf 33538930286643)) (node (lf 8120885273) (lf 105013293342740) (lf 8120885273) (lf 8120885273)) (node (lf 68727732019293) (lf 8559919828922833928200) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 101715094462613) (lf 7516741684) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558541550600218) (lf 9298167905236374257692) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564941984) (lf 990896930777956364) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195139) (lf 8559955859918876213260) (lf 3195139) (lf 3195139))) (node (node (lf 778273) (lf 136350381572208) (lf 778273) (lf 778273)) (node (lf 98531217821732469624815622) (lf 1135009369000722484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196226605860044872) (lf 1062954526426628132) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3424565) (lf 6936804515414115024916) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3178809) (lf 8560117993903508357140) (lf 90117)) (node (lf 516111) (lf 819738698689216528) (lf 516111) (lf 516111)) (node (lf 118210990497927) (lf 123151745286196) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835899593) (lf 860290894061338662) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13745036271623) (lf 3228009) (lf 8707745998485074772004) (lf 13745036271623)) (node (lf 1351817) (lf 702645109048705048) (lf 1351817) (lf 1351817)) (node (lf 12322920488879339945998) (lf 981894675969933376) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 1062952873400983612) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 963877532842246168) (lf 7748479288848530505784) (lf 1204243)) (node (lf 29140480991253) (lf 9298167903037351002136) (lf 29140480991253) (lf 29140480991253)) (node (lf 598041) (lf 1004379691844468744) (lf 598041) (lf 598041)) (node (lf 14020102025499227422780) (lf 6936642379230459625480) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 6789122479188201341064) (lf 138546787024931) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001260109995) (lf 4295393326) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 1062954524816015372) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 7305649320498383061004) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138823) (lf 3522881) (lf 8560181044298291658772) (lf 1138823)) (node (lf 8191210140627507527822) (lf 1008892084880637968) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 4899512329) (lf 117655261069364) (lf 4899512329) (lf 4899512329)) (node (lf 15906726059) (lf 1062972118746890278) (lf 15906726059) (lf 15906726059))) (node (node (lf 900803497552822404) (lf 3449251) (lf 8560090982201348735014) (lf 900803497552822404)) (node (lf 1053944578863022218) (lf 1134990677302951960) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6107619411) (lf 1117015860944044096) (lf 6107619411) (lf 6107619411)) (node (lf 7986896951) (lf 1062957277017636932) (lf 7986896951) (lf 7986896951))) (node (node (lf 1220629) (lf 981874339434151964) (lf 7748515319844572790844) (lf 1220629)) (node (lf 65424633258023) (lf 900805692213329948) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855819) (lf 882810539452432392) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056891) (lf 6567788562548890320904) (lf 1056891) (lf 1056891))) (node (node (lf 12550643867) (lf 113254932676643) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311901) (lf 1116994970222805038) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 882810540257738772) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 7231925394598193938444) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483200005) (lf 3293515) (lf 6936741473815424745508) (lf 2483200005)) (node (lf 303139) (lf 113254932578320) (lf 303139) (lf 303139)) (node (lf 12175328519692063694914) (lf 981884780365217846) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484331) (lf 1004410480989077554) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624500363) (lf 89620667195420) (lf 7231925411090868355114) (lf 13624500363)) (node (lf 25841409253391) (lf 9150404799263056248856) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241804357) (lf 981894677446475848) (lf 6241804357) (lf 6241804357)) (node (lf 13872528070710259417144) (lf 990902975072010314) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1237015) (lf 119857706909742) (lf 8117513256112264724548) (lf 1237015)) (node (lf 35737953558581) (lf 9150422815860589019164) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057693) (lf 1062972116733624328) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 7305739390291907379208) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569869) (lf 138549404860480) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564855) (lf 1135020364117164078) (lf 1564855) (lf 1564855)) (node (lf 1876133) (lf 1044957719029415956) (lf 1876133) (lf 1876133)) (node (lf 3522847) (lf 6272631656766815633428) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3293533) (lf 7748461263454904713252) (lf 2617319431)) (node (lf 1368103) (lf 138546787123216) (lf 1368103) (lf 1368103)) (node (lf 14832722117) (lf 102262098100282) (lf 14832722117) (lf 14832722117)) (node (lf 131407344877774) (lf 909832140437930040) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1140973575) (lf 113260637044752) (lf 8707691962986127622194) (lf 1140973575)) (node (lf 92487031301390908245950482) (lf 900803495874592792) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553853078) (lf 8265123247394833252438) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599027) (lf 1062970465587028060) (lf 16980599027) (lf 16980599027))) (node (node (lf 1253401) (lf 109955995041827) (lf 1253401) (lf 1253401)) (node (lf 136351858475160) (lf 7896134290838605381660) (lf 136351858475160) (lf 136351858475160)) (node (lf 778331) (lf 882810539720867852) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 8117450172732132589576) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572181645) (lf 117658683834454) (lf 121506572181645) (lf 121506572181645)) (node (lf 6778593349) (lf 981884780365135924) (lf 6778593349) (lf 6778593349)) (node (lf 16577781959) (lf 1004410480049553444) (lf 16577781959) (lf 16577781959)) (node (lf 3326251) (lf 8560036929110215540756) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 90119) (lf 3359035) (lf 7453331363877431509012) (lf 90119)) (node (lf 1319063) (lf 927825091356721168) (lf 1319063) (lf 1319063)) (node (lf 7896134315035445444742) (lf 927851479636181044) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129425608) (lf 891817740720455718) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 40133852274697) (lf 3195245) (lf 8560199067492894195748) (lf 40133852274697)) (node (lf 1515657) (lf 8043483061248158040088) (lf 1515657) (lf 1515657)) (node (lf 13893197967) (lf 1135017065582231616) (lf 13893197967) (lf 13893197967)) (node (lf 16980582643) (lf 909834889686761540) (lf 16980582643) (lf 16980582643))) (node (node (lf 3422740499) (lf 1116999920173121560) (lf 7305793459875714990136) (lf 3422740499)) (node (lf 33538661720085) (lf 85765397004316) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120967193) (lf 860277697908342792) (lf 8120967193) (lf 8120967193)) (node (lf 16980599021) (lf 7748299118475156291592) (lf 16980599021) (lf 16980599021))) (node (node (lf 828750302635278472) (lf 963870386754863158) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9224227824150620029082) (lf 7516618798) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106994141370981130044981282) (lf 738671709124853780) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 6272640659568023879692) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3227973) (lf 8560280123490093989908) (lf 1597579)) (node (lf 6509830173) (lf 102258474074128) (lf 6509830173) (lf 6509830173)) (node (lf 110514274869385) (lf 1117012562409111604) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250155) (lf 882798991828877354) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3375485) (lf 7231970444888118886438) (lf 2885787659)) (node (lf 1941675) (lf 900803493190074392) (lf 1941675) (lf 1941675)) (node (lf 102158438020456222074355730) (lf 1135043453861691456) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130775) (lf 1004413780866187334) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946361877) (lf 10939170862) (lf 8117459208518689669180) (lf 1946361877)) (node (lf 93696104730989123407757334) (lf 85769423585308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 1004411577682149384) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 6936741458422261956616) (lf 1007727) (lf 1007727))) (node (node (lf 12550627467) (lf 117658683621440) (lf 12550627467) (lf 12550627467)) (node (lf 11658900736126696718364) (lf 117653516058670) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7315726437) (lf 891794096455729172) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 8117396131735627300876) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 8560054952304818077732) (lf 10000343173)) (node (lf 1351843) (lf 7516618768) (lf 1351843) (lf 1351843)) (node (lf 99740291233317385788735498) (lf 1135007169977516086) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941733) (lf 1004418177570586674) (lf 1941733) (lf 1941733))) (node (node (lf 15944059559941) (lf 113260637044803) (lf 8117414162626811232298) (lf 15944059559941)) (node (lf 11142328850567594852366) (lf 9297996766251510611992) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 761877) (lf 9150593976835685220424) (lf 761877) (lf 761877)) (node (lf 17249018041) (lf 1062960575552520266) (lf 17249018041) (lf 17249018041))) (node (node (lf 5838675991) (lf 10939662382) (lf 8707908146763358076998) (lf 5838675991)) (node (lf 66524816023607) (lf 963856087936139292) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218715) (lf 860277698176778252) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 8560117987306438590472) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280076) (lf 963880284506996808) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601568) (lf 1008926169741606958) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986815079) (lf 860278799299035172) (lf 7986815079) (lf 7986815079)) (node (lf 3260709) (lf 7231862348601457147924) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 7231970443788607258660) (lf 4765048839)) (node (lf 10847144907794593103878) (lf 1135017065582231568) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1810629) (lf 900822187572265018) (lf 1810629) (lf 1810629)) (node (lf 1657395039200723048) (lf 1004418177973239864) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3154239495) (lf 138549404860432) (lf 8117414167024857743410) (lf 3154239495)) (node (lf 133603213631667) (lf 8265069170114444247064) (lf 133603213631667) (lf 133603213631667)) (node (lf 991319) (lf 9150593986731289870426) (lf 991319) (lf 991319)) (node (lf 16846315739) (lf 5460866824533992112136) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759285257) (lf 113260637044788) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064422427) (lf 8265105201110486532124) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827035) (lf 891789698409218060) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 8707754990291166740488) (lf 8657838145) (lf 8657838145))) (node (node (lf 8117288054694580748428) (lf 1008926176385433690) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15369543813) (lf 1135007169977434164) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 909817291058266148) (lf 1908841) (lf 1908841)) (node (lf 3506479) (lf 7453250299084138692628) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 155659) (lf 3178813) (lf 8707709960891962720276) (lf 155659)) (node (lf 1269911) (lf 83570400100368) (lf 1269911) (lf 1269911)) (node (lf 1646665) (lf 1117002666804314164) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 1004413778718703654) (lf 7315742763) (lf 7315742763))) (node (node (lf 9740205143287027277828) (lf 3285391) (lf 8560280132286187012132) (lf 9740205143287027277828)) (node (lf 1400875) (lf 9297861658262689251352) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 1135020364117164096) (lf 131405532717255) (lf 131405532717255)) (node (lf 16913465586) (lf 945863680263340100) (lf 16913465586) (lf 16913465586))) (node (node (lf 10403094675) (lf 85766202220572) (lf 8560172056890246201400) (lf 10403094675)) (node (lf 11363464594523139899412) (lf 927827290380156956) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 51133398278219) (lf 765686709819359240) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050861) (lf 6789140484234552836104) (lf 17249050861) (lf 17249050861))) (node (node (lf 1946378251) (lf 927843788759089210) (lf 1946378251) (lf 1946378251)) (node (lf 35738222026805) (lf 1008906378532012078) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876163) (lf 860280997248581652) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 7453232280287582666764) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3211591) (lf 7231871364596804927524) (lf 1089541)) (node (lf 4362346513) (lf 119852807602192) (lf 4362346513) (lf 4362346513)) (node (lf 15638012101) (lf 1135030259721961524) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930667) (lf 1044940128319766570) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9597722763) (lf 3539325) (lf 8560136018197622521894) (lf 9597722763)) (node (lf 1548453) (lf 83570400329752) (lf 1548453) (lf 1548453)) (node (lf 1089990970954113218) (lf 927851481917931592) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 1004423676470984774) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321931657363) (lf 10939269166) (lf 8117513251714218213436) (lf 86321931657363)) (node (lf 135801968418983) (lf 819740898383806492) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321755) (lf 1004418174752014344) (lf 6510321755) (lf 6510321755)) (node (lf 909407) (lf 7231925392399170682888) (lf 909407) (lf 909407))) (node (node (lf 1286173) (lf 123156241842240) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 136347495432238) (lf 16980091037) (lf 16980091037)) (node (lf 7315693605) (lf 1004413777510744084) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 8560136003903971360780) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221601413) (lf 3277139) (lf 7305712384087305895972) (lf 13221601413)) (node (lf 1351717) (lf 900819985864507408) (lf 1351717) (lf 1351717)) (node (lf 15772377291) (lf 8265069186607118663734) (lf 15772377291) (lf 15772377291)) (node (lf 7584211047) (lf 1062972119552196658) (lf 7584211047) (lf 7584211047))) (node (node (lf 1206980094170578948) (lf 89620666875920) (lf 7748515309948968140842) (lf 1206980094170578948)) (node (lf 32439284441139) (lf 981868287690801176) (lf 32439284441139) (lf 32439284441139)) (node (lf 5839151175) (lf 9298276015816687157320) (lf 5839151175) (lf 5839151175)) (node (lf 8389615731) (lf 990907373118521426) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268893319) (lf 138546786975779) (lf 10268893319) (lf 10268893319)) (node (lf 66524279119897) (lf 1116978477548437532) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053766813) (lf 860280996711710732) (lf 139103053766813) (lf 139103053766813)) (node (lf 1827007) (lf 7453331357280361742344) (lf 1827007) (lf 1827007))) (node (node (lf 103914386186389) (lf 109962102440008) (lf 103914386186389) (lf 103914386186389)) (node (lf 581699) (lf 1135030259721961518) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 1004400584444756004) (lf 7986798631) (lf 7986798631)) (node (lf 3211559) (lf 8117306064141126238228) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 8117414159328276348964) (lf 13355786375)) (node (lf 1035927981061849222) (lf 1008926169741606928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1810573) (lf 8265123232001670463546) (lf 1810573) (lf 1810573)) (node (lf 8255332435) (lf 1062972119954849848) (lf 8255332435) (lf 8255332435))) (node (node (lf 113259295359110) (lf 83566373658648) (lf 8560172053591711318066) (lf 113259295359110)) (node (lf 1089971177395601554) (lf 8265105198911463276568) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510272537) (lf 1135030259722092640) (lf 6510272537) (lf 6510272537)) (node (lf 16846119099) (lf 6936606350433440595976) (lf 16846119099) (lf 16846119099))) (node (node (lf 3825410057) (lf 123156241842228) (lf 3825410057) (lf 3825410057)) (node (lf 67623924883483) (lf 9298140883638609985564) (lf 67623924883483) (lf 67623924883483)) (node (lf 12987084341976450695200) (lf 945860934504169484) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304157634784) (lf 6789068428839538032652) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 8117414157133615890572) (lf 1117015863829921888) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217821735768226848834) (lf 1008908577555300404) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642313) (lf 990882084351082532) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277107) (lf 7305712375291212873748) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 8117450179329202356244) (lf 1138821)) (node (lf 1237135) (lf 85765396856848) (lf 1237135) (lf 1237135)) (node (lf 7047028807) (lf 1008919572671742004) (lf 7047028807) (lf 7047028807)) (node (lf 7181262891) (lf 1004423674323501094) (lf 7181262891) (lf 7181262891))) (node (node (lf 10268778629) (lf 3482023) (lf 6789203551122010554406) (lf 10268778629)) (node (lf 10994736881380117200906) (lf 927825091356901400) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1843407) (lf 119854284357696) (lf 1843407) (lf 1843407)) (node (lf 2023543) (lf 1004423676336767044) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 900809546141335580) (lf 8707809059874974351416) (lf 12013756563)) (node (lf 31339772698647) (lf 1134992876326207516) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357895706) (lf 860288693024784392) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980484317) (lf 7748371176069194350600) (lf 16980484317) (lf 16980484317))) (node (node (lf 6107127827) (lf 102265521045562) (lf 6107127827) (lf 6107127827)) (node (lf 68723570860085) (lf 900822184887795758) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892547) (lf 1004403881905946644) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 7231889365801174908940) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 8117315080136474017828) (lf 4630585349)) (node (lf 15100813469) (lf 100059182432272) (lf 15100813469) (lf 15100813469)) (node (lf 1044945627757707400) (lf 837769590544482358) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1639378441600868458) (lf 1004403883919212594) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 11476787339) (lf 3473791) (lf 8560172046994641551398) (lf 11476787339)) (node (lf 1941693) (lf 7379517368183718068248) (lf 1941693) (lf 1941693)) (node (lf 8929206034056095482002) (lf 963880278936961096) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 945866985240674378) (lf 2039929) (lf 2039929))) (node (node (lf 85772108734610) (lf 109962102112302) (lf 8707854098070271393852) (lf 85772108734610)) (node (lf 9076653869361651925142) (lf 7379535384781250838556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869853) (lf 1044940126038065160) (lf 6241869853) (lf 6241869853)) (node (lf 2105583) (lf 8560090965708674318344) (lf 2105583) (lf 2105583))) (node (node (lf 18143888187405) (lf 136347495432227) (lf 18143888187405) (lf 18143888187405)) (node (lf 516155) (lf 1117002666804314158) (lf 516155) (lf 516155)) (node (lf 15638241445) (lf 990873288258060308) (lf 15638241445) (lf 15638241445)) (node (lf 3408159) (lf 8560199054298754662412) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 6936804524210208047140) (lf 7231862348606289805445)) (node (lf 10773348927598900822020) (lf 109955995140112) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663173) (lf 9298276005921082507318) (lf 1663173) (lf 1663173)) (node (lf 7449927727) (lf 882810542673657912) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537246853) (lf 100066497314832) (lf 7231952437086679138354) (lf 10537246853)) (node (lf 32439284424723) (lf 1134990677303099416) (lf 32439284424723) (lf 32439284424723)) (node (lf 118211661586583) (lf 8265123242996786741326) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255332443) (lf 1062972121699680338) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429642899) (lf 102259078152244) (lf 14429642899) (lf 14429642899)) (node (lf 12416639129) (lf 8265042150715703230492) (lf 12416639129) (lf 12416639129)) (node (lf 16980353181) (lf 860288693293219852) (lf 16980353181) (lf 16980353181)) (node (lf 8658067569) (lf 8707709954294892953608) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914654638229) (lf 1008919577168183374) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630403) (lf 837769590141796404) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 846766896274964516) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 6936723450620822208532) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 7453367401470543560740) (lf 13355901063)) (node (lf 1368201) (lf 702645107840745496) (lf 1368201) (lf 1368201)) (node (lf 1062970471896088716) (lf 9298167921729048674362) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2056435) (lf 909830485197799484) (lf 2056435) (lf 2056435))) (node (node (lf 1224988445433233416) (lf 89620398735384) (lf 8560235103986494619698) (lf 1224988445433233416)) (node (lf 31339638579237) (lf 981868289167409176) (lf 31339638579237) (lf 31339638579237)) (node (lf 794697) (lf 105014367084580) (lf 794697) (lf 794697)) (node (lf 68727732019261) (lf 6051198663690790535176) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 101715094462601) (lf 136347495333923) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916399648939) (lf 1134992876326748188) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 990868890211549196) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 6125057699778824273932) (lf 3219847) (lf 3219847))) (node (node (lf 221207) (lf 138549404860528) (lf 221207) (lf 221207)) (node (lf 98531217821735768159698950) (lf 109955995140148) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860028488) (lf 1062972118612672548) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3506485) (lf 7231952420594004721684) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 155653) (lf 3211577) (lf 8707691946493453205524) (lf 155653)) (node (lf 778255) (lf 837753097467133968) (lf 778255) (lf 778255)) (node (lf 127008023109831) (lf 7516717108) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016101) (lf 882810541465698342) (lf 16712016101) (lf 16712016101))) (node (node (lf 40133315338247) (lf 3309929) (lf 8117459195324550135844) (lf 40133315338247)) (node (lf 1908901) (lf 7379400274593406222360) (lf 1908901) (lf 1908901)) (node (lf 12322920488879339913230) (lf 1008916274136809536) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 891820491177246788) (lf 16846315731) (lf 16846315731))) (node (node (lf 1543675923) (lf 1008895936929988632) (lf 8117414170323392626744) (lf 1543675923)) (node (lf 33538930286629) (lf 1116976278525575192) (lf 33538930286629) (lf 33538930286629)) (node (lf 991257) (lf 860268901815189512) (lf 991257) (lf 991257)) (node (lf 114852675792889672121417788) (lf 7231790284410349322248) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 720660063086346376) (lf 138549404860468) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 138001260109979) (lf 109955995041838) (lf 138001260109979) (lf 138001260109979)) (node (lf 942183) (lf 1062926485121916940) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 7453223273088327909388) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204359) (lf 3547567) (lf 8560199058696801173524) (lf 1204359)) (node (lf 2214830105) (lf 85769423388688) (lf 2214830105) (lf 2214830105)) (node (lf 57729259970569) (lf 1117010363385823284) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 860285396771553322) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 3539321) (lf 6936804525309719674918) (lf 1138699)) (node (lf 1400997) (lf 819738698689445912) (lf 1400997) (lf 1400997)) (node (lf 5839151123) (lf 1135030259721961536) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 1062957271447494724) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004465171) (lf 1008895937198424092) (lf 8117450201319434911804) (lf 29139004465171)) (node (lf 65424633258007) (lf 927827290380206108) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410684874907) (lf 882780300131205128) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056887) (lf 6936723444023752441864) (lf 1056887) (lf 1056887))) (node (node (lf 14698127515) (lf 113260637044800) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810909) (lf 1135009369000722478) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990819) (lf 882786897200971796) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 8560090967907697573900) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 7231889378995314442276) (lf 4630683653)) (node (lf 319523) (lf 117653515960336) (lf 319523) (lf 319523)) (node (lf 12175256455500754599946) (lf 1008906378532094006) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941739) (lf 891810589130145842) (lf 1941739) (lf 1941739))) (node (node (lf 7453250302387237781643) (lf 10939293742) (lf 8560090984400371990570) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 9297978751853001097240) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241804309) (lf 9150566955237920948296) (lf 6241804309) (lf 6241804309)) (node (lf 16712130793) (lf 1004423676739420234) (lf 16712130793) (lf 16712130793))) (node (node (lf 1677910035) (lf 123151745138723) (lf 8560235113882099269700) (lf 1677910035)) (node (lf 31339772813337) (lf 9297996768450533867548) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369885) (lf 860268902083624972) (lf 8389369885) (lf 8389369885)) (node (lf 2056415) (lf 7453313342881852227592) (lf 2056415) (lf 2056415))) (node (node (lf 85835946946058649289785356) (lf 138546787147840) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806208975238779568160) (lf 1008923970718318638) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15369543845) (lf 1062954525352886292) (lf 15369543845) (lf 15369543845)) (node (lf 3178789) (lf 6567779561946705330196) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3342685) (lf 8117396144929766834212) (lf 4764803079)) (node (lf 30239724199943) (lf 1008916274136809488) (lf 30239724199943) (lf 30239724199943)) (node (lf 13624713357) (lf 1116994970222854202) (lf 13624713357) (lf 13624713357)) (node (lf 62129856946281) (lf 909828286174543928) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154255887) (lf 119857706909712) (lf 7231970451485188653106) (lf 3154255887)) (node (lf 92487031319405306755432466) (lf 9150485864056349065240) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798001593970114710) (lf 1008923971792142422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 1062972122370768988) (lf 16980599019) (lf 16980599019))) (node (node (lf 13745439023113) (lf 109962102112308) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 8265069172313467502620) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 882782499154460684) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 8560172030501967134728) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719730837) (lf 1117010368419266646) (lf 121508719730837) (lf 121508719730837)) (node (lf 11953940559313576148996) (lf 1008906378532012084) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 891817740586237988) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 6789167512429386874900) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155655) (lf 3391803) (lf 7748479269057321205780) (lf 155655)) (node (lf 1319055) (lf 963853888912556048) (lf 1319055) (lf 1319055)) (node (lf 8486430125394151096454) (lf 963880277192015924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 1004411579695415334) (lf 1925227) (lf 1925227))) (node (node (lf 9739988966106397196292) (lf 3244397) (lf 8117513238520078680100) (lf 9739988966106397196292)) (node (lf 1908921) (lf 8264843990133075312664) (lf 1908921) (lf 1908921)) (node (lf 16040714439) (lf 1008919572671742016) (lf 16040714439) (lf 16040714439)) (node (lf 16980582629) (lf 909834883244310596) (lf 16980582629) (lf 16980582629))) (node (node (lf 5570256915) (lf 89620667023388) (lf 7453367412465659838520) (lf 5570256915)) (node (lf 93089501971846011145191444) (lf 837755296490569756) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8120770585) (lf 1004392885984198664) (lf 8120770585) (lf 8120770585)) (node (lf 16980599005) (lf 8117233999950018412552) (lf 16980599005) (lf 16980599005))) (node (node (lf 828750302635262088) (lf 1008906383028650038) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9224227824150619963546) (lf 136347495333934) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 1004392886789505044) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 6567788564747913576460) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3293509) (lf 8707908119275567382548) (lf 1335443)) (node (lf 2214797329) (lf 4295344144) (lf 2214797329) (lf 2214797329)) (node (lf 15638012103) (lf 1135026961187029044) (lf 15638012103) (lf 15638012103)) (node (lf 15772246187) (lf 1004410480452206634) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 3391869) (lf 7305757421183091310630) (lf 5033271307)) (node (lf 12684976293) (lf 927825091356950552) (lf 12684976293) (lf 12684976293)) (node (lf 120410953375891) (lf 7896134315027861192776) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130743) (lf 1004418178912763974) (lf 16712130743) (lf 16712130743))) (node (node (lf 3556974613) (lf 100066497314862) (lf 8560181066288524214332) (lf 3556974613)) (node (lf 101717107957911) (lf 1116978477548339228) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 909832137216704520) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007711) (lf 7231889363602151653384) (lf 1007711) (lf 1007711))) (node (node (lf 14698111115) (lf 117660831105088) (lf 14698111115) (lf 14698111115)) (node (lf 12685107357) (lf 119852807749678) (lf 12685107357) (lf 12685107357)) (node (lf 7047258181) (lf 1004411578487455764) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 8560117989505461846028) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074084997) (lf 3490127) (lf 6789203550022498926628) (lf 11074084997)) (node (lf 1368227) (lf 136347495333904) (lf 1368227) (lf 1368227)) (node (lf 14698537163) (lf 8265042165009354391606) (lf 14698537163) (lf 14698537163)) (node (lf 2072813) (lf 990896933328093234) (lf 2072813) (lf 2072813))) (node (node (lf 9887580933094851559428) (lf 83565232717840) (lf 8560136020396645777450) (lf 9887580933094851559428)) (node (lf 11142328850567594819598) (lf 900803493190172696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 565269) (lf 9298167929425630068808) (lf 565269) (lf 565269)) (node (lf 16712016057) (lf 1062960569982378058) (lf 16712016057) (lf 16712016057))) (node (node (lf 3691175955) (lf 136347495284771) (lf 8707908153360427843666) (lf 3691175955)) (node (lf 66524279136281) (lf 981870486714056732) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890977949) (lf 1004392886252634124) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023615) (lf 8707691939896383438856) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663780156267462668) (lf 981894680869027912) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705568800) (lf 119854284357678) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 1004393987374891044) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 7305649324896429572116) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 7305757420083579682852) (lf 9597689991)) (node (lf 10847144912192639614982) (lf 1008919572671741968) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1941701) (lf 9298059835337991585850) (lf 1941701) (lf 1941701)) (node (lf 1990771) (lf 990896933730746424) (lf 1990771) (lf 1990771))) (node (node (lf 5301985295) (lf 702645107102547992) (lf 8560136024794692288562) (lf 5301985295)) (node (lf 133603213598867) (lf 927825093638864920) (lf 133603213598867) (lf 133603213598867)) (node (lf 712729) (lf 9298167939321234718810) (lf 712729) (lf 712729)) (node (lf 16846315707) (lf 6051162634893771505672) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677893641) (lf 117660831105076) (lf 1677893641) (lf 1677893641)) (node (lf 67624059232299) (lf 9150548916650155622428) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827031) (lf 1004411577950584844) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 8707908112678497615880) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414157133615939732) (lf 119857707090010) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1026930679425286276) (lf 102258876825652) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642343) (lf 945860936114782244) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522863) (lf 8560054943508725055508) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548883) (lf 3277117) (lf 7305793440084505690132) (lf 548883)) (node (lf 1269903) (lf 1116976278524854288) (lf 1269903) (lf 1269903)) (node (lf 4899528773) (lf 1135017065582231604) (lf 4899528773) (lf 4899528773)) (node (lf 7449960491) (lf 945860936248999974) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268778631) (lf 3375473) (lf 8707908128071660404772) (lf 10268778631)) (node (lf 58827831894059) (lf 83566373748760) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813078204559) (lf 1008923970718318656) (lf 113813078204559) (lf 113813078204559)) (node (lf 16644980964) (lf 1004418178778546244) (lf 16644980964) (lf 16644980964))) (node (node (lf 12013707411) (lf 89620667170844) (lf 8707746009480191049784) (lf 12013707411)) (node (lf 11363464596172608667668) (lf 1008892084880785436) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 67626206978123) (lf 1004396184519131144) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249050845) (lf 6936714436824497684488) (lf 17249050845) (lf 17249050845))) (node (node (lf 3959660571) (lf 963877535123947578) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 100063074762798) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876131) (lf 1004396185324437524) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 8560036924712169029644) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3227975) (lf 7305658340891777351716) (lf 872488965)) (node (lf 6509830161) (lf 123151745138704) (lf 6509830161) (lf 6509830161)) (node (lf 13490495625) (lf 136347495825460) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930661) (lf 1044928579018416170) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403029131) (lf 3359103) (lf 8707709970787567370278) (lf 10403029131)) (node (lf 1351821) (lf 1116976278525083672) (lf 1351821) (lf 1351821)) (node (lf 981902380672499858) (lf 9298086864632337252424) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 1044943978019749958) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321931657349) (lf 4496818222) (lf 8560235109484052758588) (lf 86321931657349)) (node (lf 135801968418967) (lf 7896026204447548293148) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057755) (lf 990896930509520904) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 7305712368694143107080) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15944730714125) (lf 123158389325888) (lf 15944730714125) (lf 15944730714125)) (node (lf 138551150198940) (lf 138546787123246) (lf 138551150198940) (lf 138551150198940)) (node (lf 6778560549) (lf 945837291984273428) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 7453367388276404027404) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3178841) (lf 8117369123332002562084) (lf 11074183301)) (node (lf 1315079680977813508) (lf 1116992771199516688) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 14698504331) (lf 9150548930943806783542) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 860290895269298232) (lf 7584211023) (lf 7584211023))) (node (node (lf 1206980094371930116) (lf 10939121680) (lf 8560172049193664806954) (lf 1206980094371930116)) (node (lf 63225610018867) (lf 1008889885857677336) (lf 63225610018867) (lf 63225610018867)) (node (lf 7986667591) (lf 8043744299713359953998) (lf 7986667591) (lf 7986667591)) (node (lf 8389615723) (lf 1004423677276291154) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282175639) (lf 138546787147822) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023577) (lf 1134992876326354972) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980386013) (lf 1004396184787566604) (lf 16980386013) (lf 16980386013)) (node (lf 9445859000902036996286) (lf 7748479262460251439112) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572230805) (lf 1135017065582231587) (lf 121506572230805) (lf 121506572230805)) (node (lf 614467) (lf 136347495825454) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 860288694903832612) (lf 6912794663) (lf 6912794663)) (node (lf 3227943) (lf 8560027921910960783380) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 8560136017098110894116) (lf 11208351879)) (node (lf 1368229) (lf 1135026961187029008) (lf 1368229) (lf 1368229)) (node (lf 1941645) (lf 981886980865081402) (lf 1941645) (lf 1941645)) (node (lf 8255332403) (lf 882810542942093372) (lf 8255332403) (lf 8255332403))) (node (node (lf 9346855575561) (lf 83567380430872) (lf 8707746006181656166450) (lf 9346855575561)) (node (lf 1089973376418857106) (lf 963853890657894424) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120885321) (lf 1135043453861691504) (lf 8120885321) (lf 8120885321)) (node (lf 9298289549712696230074) (lf 7231754255613330292744) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84626873552489231146975240) (lf 123151745310772) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94902964506261946789871642) (lf 1008892085954936860) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 17248821469) (lf 945832893937762316) (lf 17248821469) (lf 17248821469)) (node (lf 3162371) (lf 6936642381429482881036) (lf 3162371) (lf 3162371))) (node (node (lf 270363) (lf 1117015865977405536) (lf 270363) (lf 270363)) (node (lf 98530627489893313900199942) (lf 102262098051124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160193960349040712) (lf 1004423674189283364) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326259) (lf 7748434233061047418900) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 8560172037099036901396) (lf 1204357)) (node (lf 1564823) (lf 85766202163216) (lf 1564823) (lf 1564823)) (node (lf 4899528713) (lf 1117005965339246644) (lf 4899528713) (lf 4899528713)) (node (lf 16040960235) (lf 1044940128051331110) (lf 16040960235) (lf 16040960235))) (node (node (lf 110511187370117) (lf 3506545) (lf 6936777503711955402790) (lf 110511187370117)) (node (lf 12550758539) (lf 1008889885857529880) (lf 12550758539) (lf 12550758539)) (node (lf 15101190345) (lf 1117012562409111616) (lf 15101190345) (lf 15101190345)) (node (lf 8121147507) (lf 1044942878508122180) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161240211) (lf 900827138327379996) (lf 8707854095871248138296) (lf 14161240211)) (node (lf 65424767508519) (lf 819740897712701468) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733439179) (lf 1004403881100640264) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980484285) (lf 8117306057544056471560) (lf 16980484285) (lf 16980484285))) (node (node (lf 6107389979) (lf 109955995140131) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 927843783054671918) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 860290892853379092) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 7305676342096147333132) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 8560036937906308562980) (lf 1409392645)) (node (lf 15100813465) (lf 102258474123280) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 9150422830154240180278) (lf 1663051) (lf 1663051)) (node (lf 1639378441399517284) (lf 1004406082942500914) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624270987) (lf 3506559) (lf 8707745999584586399782) (lf 13624270987)) (node (lf 1941645) (lf 7896026202248525037592) (lf 1941645) (lf 1941645)) (node (lf 761939) (lf 9150548940839411433544) (lf 761939) (lf 761939)) (node (lf 8121147497) (lf 945866978798223434) (lf 8121147497) (lf 8121147497))) (node (node (lf 83572884127876) (lf 109955995164718) (lf 8707908141265799938108) (lf 83572884127876)) (node (lf 9076653869361651826838) (lf 7896044218846057807900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 1044909887320743944) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 8707664918298619166728) (lf 2105567) (lf 2105567))) (node (node (lf 33537050976269) (lf 136350381572160) (lf 33537050976269) (lf 33537050976269)) (node (lf 516151) (lf 1135017065582231598) (lf 516151) (lf 516151)) (node (lf 1941733) (lf 1004423673115541524) (lf 1941733) (lf 1941733)) (node (lf 3440927) (lf 8707773006888699510796) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3391835) (lf 7231952429390097743908) (lf 1105927)) (node (lf 10773348927598900822020) (lf 113254932676624) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1810635) (lf 900822184887844922) (lf 1810635) (lf 1810635)) (node (lf 7449731119) (lf 882806688410271800) (lf 7449731119) (lf 7449731119))) (node (node (lf 1286285) (lf 102265520603152) (lf 7305739413381651562546) (lf 1286285)) (node (lf 63225878437907) (lf 7896107267041817853976) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108007568553951430) (lf 1008919573745631310) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255332411) (lf 1044956072647655516) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159239) (lf 10939269172) (lf 12282159239) (lf 12282159239)) (node (lf 16711622839) (lf 900805694897848348) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232520860) (lf 1004403881369075724) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067553) (lf 7305793433487435923464) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682645) (lf 113260637323342) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663171) (lf 100059853537332) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1004406082002976804) (lf 15638257831) (lf 15638257831)) (node (lf 3195179) (lf 7231871355800711905300) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 7748515306650433257508) (lf 13356032135)) (node (lf 1908903) (lf 702645108243398680) (lf 1908903) (lf 1908903)) (node (lf 1695823) (lf 9298276008120105762874) (lf 1695823) (lf 1695823)) (node (lf 1990867) (lf 1004418178241675324) (lf 1990867) (lf 1990867))) (node (node (lf 1224996691971784716) (lf 83567380529176) (lf 8560280139982768406578) (lf 1224996691971784716)) (node (lf 31339638579221) (lf 9298140881439586730008) (lf 31339638579221) (lf 31339638579221)) (node (lf 991329) (lf 107764958093380) (lf 991329) (lf 991329)) (node (lf 70926889492573) (lf 6124985639985762959368) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88520954912905) (lf 136350381572148) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399648923) (lf 9298275991627431346204) (lf 103916399648923) (lf 103916399648923)) (node (lf 876645) (lf 1004423672578670604) (lf 876645) (lf 876645)) (node (lf 3227907) (lf 6789140486433576091660) (lf 3227907) (lf 3227907))) (node (node (lf 221199) (lf 702645106632753168) (lf 221199) (lf 221199)) (node (lf 118211393167559) (lf 113254932676660) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835915977) (lf 860280998456541222) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359031) (lf 7453313349478921994260) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286725) (lf 3277113) (lf 7231970434992514236436) (lf 286725)) (node (lf 86441664369572614215221262) (lf 83567178874896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211393151111) (lf 136347495432244) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638241481) (lf 882796792805621798) (lf 15638241481) (lf 15638241481))) (node (node (lf 13745036271621) (lf 3342697) (lf 8560181053094384680996) (lf 13745036271621)) (node (lf 12416491657) (lf 7600761203478323494936) (lf 12416491657) (lf 12416491657)) (node (lf 13893198023) (lf 109958679560256) (lf 13893198023) (lf 13893198023)) (node (lf 16846315699) (lf 891820484734795844) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 1008913529116033048) (lf 8560136028093227171896) (lf 3422724115)) (node (lf 33538930286613) (lf 1134990677303492632) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120967241) (lf 666607518017028104) (lf 8120967241) (lf 8120967241)) (node (lf 14020088513050138345532) (lf 7305577260705321746440) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 828750302635278484) (lf 138546787147828) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 7010609527555859234970) (lf 113254932578350) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 1062972117002059788) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 8560027917512914272268) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3178821) (lf 8117513229723985657876) (lf 1335431)) (node (lf 2214830097) (lf 1134992876326060048) (lf 2214830097) (lf 2214830097)) (node (lf 7047028745) (lf 1135024762163740724) (lf 7047028745) (lf 7047028745)) (node (lf 16040943787) (lf 860288695306485802) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 3187075) (lf 7231952430489609371686) (lf 1006739467)) (node (lf 1548459) (lf 837753097467363352) (lf 1548459) (lf 1548459)) (node (lf 7718264915) (lf 136347495825472) (lf 7718264915) (lf 7718264915)) (node (lf 16712130803) (lf 1062972120760156228) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946329107) (lf 1008913529384468508) (lf 8560172059089269456956) (lf 1946329107)) (node (lf 65424633159703) (lf 963856087936040988) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029675210) (lf 1004410478170505224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056863) (lf 7231871349203642138632) (lf 1056863) (lf 1056863))) (node (node (lf 12550627475) (lf 113254932701248) (lf 12550627475) (lf 12550627475)) (node (lf 11658900736126696767516) (lf 109955995140142) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 8929278100447367282850) (lf 1004410478975811604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522833) (lf 6936804511016068513804) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 7305676355290286866468) (lf 4630814725)) (node (lf 352291) (lf 119852807651344) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 100063074844726) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484325) (lf 1004411580500721714) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155085) (lf 13086752803) (lf 6936804527508742930474) (lf 1155085)) (node (lf 11142112669538808283150) (lf 837753097870065688) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5570600981) (lf 9298140907827865796680) (lf 5570600981) (lf 5570600981)) (node (lf 16712130745) (lf 1044946177043005514) (lf 16712130745) (lf 16712130745))) (node (node (lf 1677910023) (lf 123156241842222) (lf 8560280149878373056580) (lf 1677910023)) (node (lf 66524279136309) (lf 900805692213428252) (lf 66524279136309) (lf 66524279136309)) (node (lf 12839492374438441861148) (lf 666609717040283660) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056383) (lf 7748461248061741924360) (lf 2056383) (lf 2056383))) (node (node (lf 85837127537679366701088780) (lf 138551552344128) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705601592) (lf 117655261069358) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 1062930883168428052) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 6789140490831622602772) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 8560118002699601379364) (lf 2617368583)) (node (lf 56628540203047) (lf 109958679560208) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906611403) (lf 1135009369000771642) (lf 15906611403) (lf 15906611403)) (node (lf 70926084186217) (lf 1004413779926663224) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301739535) (lf 123156241842192) (lf 7305757427780161077298) (lf 5301739535)) (node (lf 92487031319406406267060242) (lf 9298059816646293913624) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 794711) (lf 9150593984532266614870) (lf 794711) (lf 794711)) (node (lf 16980599003) (lf 1062977068226936936) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759301641) (lf 109955995164724) (lf 31337759301641) (lf 31337759301641)) (node (lf 33539064487979) (lf 9150512887853136592924) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 1004410478438940684) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 8707745983091911983112) (lf 8657969249) (lf 8657969249))) (node (node (lf 121508719730829) (lf 1008926174237950042) (lf 121508719730829) (lf 121508719730829)) (node (lf 15369576645) (lf 100063074762804) (lf 15369576645) (lf 15369576645)) (node (lf 15503777959) (lf 1004411579561197604) (lf 15503777959) (lf 15503777959)) (node (lf 3440943) (lf 6936741465019331723284) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 286727) (lf 3440955) (lf 8117414150532183326740) (lf 286727)) (node (lf 1564833) (lf 981868287690473488) (lf 1564833) (lf 1564833)) (node (lf 8486466154191170060422) (lf 1008916274136809524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255283307) (lf 909832139229970470) (lf 8255283307) (lf 8255283307))) (node (node (lf 9740205138888510980100) (lf 3309933) (lf 8560235096289913225252) (lf 9740205138888510980100)) (node (lf 1908873) (lf 702645112269930520) (lf 1908873) (lf 1908873)) (node (lf 13893165199) (lf 113257214492736) (lf 13893165199) (lf 13893165199)) (node (lf 138555110080740) (lf 1004413780731969604) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 5570453523) (lf 89620667072540) (lf 7748515317645549535288) (lf 5570453523)) (node (lf 11363464596172608782356) (lf 85766202310684) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 12691900407449786056728) (lf 860278797419986952) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 16980598973) (lf 8559955857719852957704) (lf 16980598973) (lf 16980598973))) (node (node (lf 1269787) (lf 100066497790006) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 138546787024942) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 860278798225293332) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 6936723446222775697420) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3342661) (lf 6789149506826970382372) (lf 1597587)) (node (lf 4362346521) (lf 109955994992656) (lf 4362346521) (lf 4362346521)) (node (lf 13490512009) (lf 123152819290164) (lf 13490512009) (lf 13490512009)) (node (lf 9224444023324234301610) (lf 1004418177033715754) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885902347) (lf 3416479) (lf 7453331373773036159014) (lf 2885902347)) (node (lf 11476967565) (lf 963853888912785432) (lf 11476967565) (lf 11476967565)) (node (lf 133605092909203) (lf 8043708267617806041160) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880279) (lf 990900782491205702) (lf 16577880279) (lf 16577880279))) (node (node (lf 3557007381) (lf 102265520603182) (lf 8560199080687033729084) (lf 3557007381)) (node (lf 135802102669491) (lf 1134992876326256668) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 909801897895477256) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 7453250292487068925960) (lf 974959) (lf 974959))) (node (node (lf 14698373275) (lf 119857706909760) (lf 14698373275) (lf 14698373275)) (node (lf 16980091067) (lf 123151745286190) (lf 16980091067) (lf 16980091067)) (node (lf 7047258149) (lf 909832138022010900) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 7231970430594467725324) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 6936777502612443775012) (lf 13221568645)) (node (lf 1400995) (lf 138546787024912) (lf 1400995) (lf 1400995)) (node (lf 15772278987) (lf 9150485880549023481910) (lf 15772278987) (lf 15772278987)) (node (lf 1957999) (lf 1004423675128807474) (lf 1957999) (lf 1957999))) (node (node (lf 1206973497100812292) (lf 89620398407696) (lf 8707709972986590625834) (lf 1206973497100812292)) (node (lf 91277957943849737030778894) (lf 927825091357048856) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6241689621) (lf 1117002666804641864) (lf 6241689621) (lf 6241689621)) (node (lf 1153058410315186360) (lf 1062972121162809418) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5838921751) (lf 136350381572142) (lf 5838921751) (lf 5838921751)) (node (lf 35737953542169) (lf 1008892084880932892) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980353243) (lf 860278797688422412) (lf 16980353243) (lf 16980353243)) (node (lf 1958111) (lf 7231970428395444469768) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736230924) (lf 1008916278633300040) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1597507) (lf 123152819290158) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 860280998322323492) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 7453223277486374420500) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 7453331372673524531236) (lf 10134560903)) (node (lf 12282290311) (lf 113257214492688) (lf 12282290311) (lf 12282290311)) (node (lf 1613965) (lf 7896134307331279798330) (lf 1613965) (lf 1613965)) (node (lf 7986896979) (lf 1044940129259290680) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892706443) (lf 702645109250031640) (lf 8707709977384637136946) (lf 13892706443)) (node (lf 837769598262853778) (lf 9150512885654113337368) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510272585) (lf 1135026961187209306) (lf 6510272585) (lf 6510272585)) (node (lf 16846250203) (lf 6567671468958578475016) (lf 16846250203) (lf 16846250203))) (node (node (lf 3825410069) (lf 119857706909748) (lf 3825410069) (lf 3825410069)) (node (lf 32439015923739) (lf 8265123215508996046876) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827023) (lf 909832137485139980) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 6051198665889813790732) (lf 17249050849) (lf 17249050849))) (node (node (lf 8117414157133615939724) (lf 1135026963804553306) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 900822184887795764) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 1004418176631062564) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162419) (lf 6936777493816350752788) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 7453367392674450538516) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 1134990677302771728) (lf 1564827) (lf 1564827)) (node (lf 57729259987013) (lf 963883575726948404) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255266891) (lf 1004418176765280294) (lf 8255266891) (lf 8255266891))) (node (node (lf 110511187370119) (lf 3408241) (lf 6936741474914936373286) (lf 110511187370119)) (node (lf 10994520702000933650442) (lf 83567179055128) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8781650092016033906830) (lf 1117010363385823296) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16913416420) (lf 990899682979577924) (lf 16913416420) (lf 16913416420))) (node (node (lf 14161191059) (lf 85766403784732) (lf 8560181064089500958776) (lf 14161191059)) (node (lf 1499191) (lf 85769423536156) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 860285394489851912) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249050813) (lf 7231862342004387381256) (lf 17249050813) (lf 17249050813))) (node (node (lf 6107144219) (lf 981886984287633466) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 1135007169977434158) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 860285395295158292) (lf 1925351) (lf 1925351)) (node (lf 3195149) (lf 8707610877302113878028) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 7453232293481722200100) (lf 1409359877)) (node (lf 6510092321) (lf 136347495284752) (lf 6510092321) (lf 6510092321)) (node (lf 128106595131529) (lf 138546787516468) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788193594314408036) (lf 1062972119015325738) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476770955) (lf 3383707) (lf 7748515307749944885286) (lf 11476770955)) (node (lf 1941669) (lf 1134990677303001112) (lf 1941669) (lf 1941669)) (node (lf 1089988771729391762) (lf 8043744296414825070664) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577650871) (lf 1062958376529264710) (lf 16577650871) (lf 16577650871))) (node (node (lf 702645114753925252) (lf 13086752814) (lf 8707809062073997606972) (lf 702645114753925252)) (node (lf 7010591510958326464662) (lf 9297978754052024352796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 990866691188293640) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 7748434226463977652232) (lf 2105595) (lf 2105595))) (node (node (lf 33537051025421) (lf 10939662400) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564735) (lf 927851479636181038) (lf 1564735) (lf 1564735)) (node (lf 1908965) (lf 1004418175557320724) (lf 1908965) (lf 1908965)) (node (lf 3522845) (lf 8560172032700990390284) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3277145) (lf 8560090981101837107236) (lf 13221666949)) (node (lf 1315106070263537698) (lf 102258876825616) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 129207314800843) (lf 9150593966940080570422) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 1004406083345154104) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246859) (lf 10939170832) (lf 7748542331546732412970) (lf 10537246859)) (node (lf 32439150206995) (lf 83570400428056) (lf 32439150206995) (lf 32439150206995)) (node (lf 5839052823) (lf 8265105228598277226574) (lf 5839052823) (lf 5839052823)) (node (lf 8389615707) (lf 1044950575089516626) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429659287) (lf 100060054863924) (lf 14429659287) (lf 14429659287)) (node (lf 11511308765289750364184) (lf 7600959364060951412764) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 15101304989) (lf 860285394758287372) (lf 15101304989) (lf 15101304989)) (node (lf 2105473) (lf 8117414143935113560072) (lf 2105473) (lf 2105473))) (node (node (lf 121508719730843) (lf 1135017065582231619) (lf 121508719730843) (lf 121508719730843)) (node (lf 680003) (lf 138546787516462) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 1004403882979688484) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 8707601874500905631764) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 8707709969688055742500) (lf 13355835527)) (node (lf 12416508069) (lf 1117015860944044048) (lf 12416508069) (lf 12416508069)) (node (lf 14832672909) (lf 9298140900131284402234) (lf 14832672909) (lf 14832672909)) (node (lf 7718199347) (lf 882808887433527356) (lf 7718199347) (lf 7718199347))) (node (node (lf 18143082815497) (lf 107212584681496) (lf 8560181060790966075442) (lf 18143082815497)) (node (lf 8929061901273685835922) (lf 9150548914451132366872) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5839069209) (lf 122605479125012) (lf 5839069209) (lf 5839069209)) (node (lf 2072701) (lf 8117197971152999383048) (lf 2072701) (lf 2072701))) (node (node (lf 84122774184073) (lf 10939662388) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550665754) (lf 9150593952646429409308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304993) (lf 1004418175020449804) (lf 15101304993) (lf 15101304993)) (node (lf 3187075) (lf 7231790286609372577804) (lf 3187075) (lf 3187075))) (node (node (lf 270351) (lf 1135030264486920288) (lf 270351) (lf 270351)) (node (lf 98531217785703672605851654) (lf 1116994970222805044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004680) (lf 1044940127917113380) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375413) (lf 8560090972305744085012) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 8707745989688981749780) (lf 1335429)) (node (lf 1826967) (lf 900805692213133328) (lf 1826967) (lf 1826967)) (node (lf 57729259986953) (lf 1135020364117164084) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846266603) (lf 1044926379995160614) (lf 16846266603) (lf 16846266603))) (node (node (lf 13490004101) (lf 3539313) (lf 7231925408891845099558) (lf 13490004101)) (node (lf 15772115115) (lf 83570400280600) (lf 15772115115) (lf 15772115115)) (node (lf 1843401) (lf 1135026961187029056) (lf 1843401) (lf 1843401)) (node (lf 8121147447) (lf 1044942872669577284) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 927831143905607708) (lf 7305793462074738245692) (lf 14161436819)) (node (lf 65424767508503) (lf 837755296490618908) (lf 65424767508503) (lf 65424767508503)) (node (lf 138003542139091) (lf 860290892048072712) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980353213) (lf 8560027915313891016712) (lf 16980353213) (lf 16980353213))) (node (node (lf 10537361555) (lf 109955995164736) (lf 10537361555) (lf 10537361555)) (node (lf 35738221977629) (lf 1008908577555300398) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990891) (lf 846758100181942292) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 8560054939110678544396) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 8707610890496253411364) (lf 2483134469)) (node (lf 123156108116120) (lf 4295393296) (lf 123156108116120) (lf 123156108116120)) (node (lf 58829979639883) (lf 900819985864589366) (lf 58829979639883) (lf 58829979639883)) (node (lf 1639378441600868452) (lf 882810542271004722) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11476885643) (lf 3539327) (lf 8707755006783841157158) (lf 11476885643)) (node (lf 15906152589) (lf 8264961083723387158552) (lf 15906152589) (lf 15906152589)) (node (lf 680005) (lf 9298122893429356281928) (lf 680005) (lf 680005)) (node (lf 66528440295481) (lf 1004418179181199434) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85771907383428) (lf 113260637044782) (lf 8560181070686570725444) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 8264979100320919928860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389402717) (lf 1062954524547579912) (lf 8389402717) (lf 8389402717)) (node (lf 2105535) (lf 6936804508817045258248) (lf 2105535) (lf 2105535))) (node (node (lf 51129237020685) (lf 136347495456832) (lf 51129237020685) (lf 51129237020685)) (node (lf 516143) (lf 1008919572671741998) (lf 516143) (lf 516143)) (node (lf 15906676933) (lf 1044940126843371540) (lf 15906676933) (lf 15906676933)) (node (lf 3473695) (lf 8707908114877520871436) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006706695) (lf 3490139) (lf 7305739405685070168100) (lf 1006706695)) (node (lf 1351813) (lf 123151745286160) (lf 1351813) (lf 1351813)) (node (lf 1941707) (lf 963872580610555962) (lf 1941707) (lf 1941707)) (node (lf 16040943823) (lf 1004410481391730744) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 10939269136) (lf 7748461271151486107698) (lf 1171471)) (node (lf 92484965266054652776169490) (lf 8043681219631762702360) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 999917328870719638) (lf 9150593980134220103758) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255266875) (lf 1044957723861254236) (lf 8255266875) (lf 8255266875))) (node (node (lf 14429642887) (lf 4496818228) (lf 14429642887) (lf 14429642887)) (node (lf 136901614297241) (lf 9150485866255372320796) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 860290892316508172) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 7453367386077380771848) (lf 8658067521) (lf 8658067521))) (node (node (lf 121508719763613) (lf 1008923975214694486) (lf 121508719763613) (lf 121508719763613)) (node (lf 1728707) (lf 900819985864507444) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 882810541331480612) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 7305658332095684329492) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 8117450188125295378468) (lf 7305658333200028598407)) (node (lf 15637733513) (lf 6715317487938654404632) (lf 15637733513) (lf 15637733513)) (node (lf 12322920488879339946054) (lf 927851479636181056) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1990835) (lf 990895278490615868) (lf 1990835) (lf 1990835))) (node (node (lf 1224996691971784712) (lf 900827138058944536) (lf 7231970454783723536440) (lf 1224996691971784712)) (node (lf 33538661834789) (lf 1008889886931681304) (lf 33538661834789) (lf 33538661834789)) (node (lf 794649) (lf 860264503768612872) (lf 794649) (lf 794649)) (node (lf 68726792364093) (lf 6567707497755597504520) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 101715631349909) (lf 136347495456820) (lf 101715631349909) (lf 101715631349909)) (node (lf 138001394393267) (lf 100059182432302) (lf 138001394393267) (lf 138001394393267)) (node (lf 942181) (lf 1044940126306500620) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 6936714439023520940044) (lf 3285391) (lf 3285391))) (node (node (lf 778267) (lf 83565970915344) (lf 778267) (lf 778267)) (node (lf 127007486189767) (lf 117653516058676) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712016103) (lf 860285396503117862) (lf 16712016103) (lf 16712016103)) (node (lf 3424567) (lf 7748461254658811691028) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p35050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e5442351bf8dca1b8c2d351bd8c4a198a8ddc1fd01f946e637385530e41146e0cb851aa36f195c33551b58ac208dc8d8857323672084437c87110dd46c611b83cca35f1b840ce8376a35b15ac1e086f30ea9469e344811f05e507ce33c85a70d521a520f8c1f1041207ca8c1c58b230618f212dc5af04b546962ea806b07f146563e3878d91521e328c9c88d0f91463e2c9858d085e10328c1c889114e21d212bc24304ad0976121803f04b945fe3088638a2d3184c31c50458472061a7dec3e50c7a3eee415888d914222323c1c82d0f063e863e682589f2f1adc0b0833a970b02d45c24f938486097241dc83b114e209a7c5c83b114e1f125c2c023003602cc051893b82fa05dc11148378d6e058427047a98f96224c3d447d981a61f4641d88a70f2918fe36286c90ea90506373852a8277050400e813a8c7718fc2be863a852f184431e42038b4e198c33d87548113044c0888222800f039c0728089000e11bc00382b5007600e48ca40098bee41143e84007807600e401a918f006a080c0048007000611b422d8fbd054a3e8430d91a4840700ec01a91928113080c0728089010e039c14b82b50fb211bc2d5803b00720024001917e8fb311bc01c803b056a42043ec803b007200dc7e58081006620dc83c83db085a0a3449d8b111532076406b8851a2e6062a421c25122d11f6613e90328f0f1e1c3ec48378012001c00085d504d60fdc3e9c7d70ef7219c41b42978112039c01d8039006a00cc004800300020a5c8cf8f8107b217048d3429781ca02240738851052e18c401a877b04ea3e4c7c5477b806a00cc8d687d30fae1dec3c187dd106e3e5c5c24297806a002400182970c263e5c3f087831086111c7dd4fa58c7a1f6e7d287da9f371cd433588b51f2b22dc44a4831914e20ea3bbc77710613e2e1528f8a970b3e545c24851807600d47cd8f970fba1dec3e9918310a246b600380010b9e09aa8d5c831208b229c43f4203840611bc82251a98c2618448244833914e1f6a101d045040600ec01c8833232b0af484148338072080c01d90451066039c00480030b5645fe230847322fe41fc308844710761ddc44491950dfe18f28cac03b007246528c6c029027d4116101803b007200d47c0918d007200d4101803b1f020f64419808901ce00cc0048003000241148d3c3ed08b610a47c28f830c22111c2e683f7232f16ec41e5045840600e401a803b0b823e02101c2b504053e7e30991a69f2f001c00186130531214e0ab822290131e1c404477f8efe214a7cac009000217341fb420384060a9401a8f951f1709d47c54f95840603947ca82b701ce00d413a8f938012001c0018f970c260a643f0845b0f063e4c42184469f3b17dc440c77b11013e5601d803510a309d47c84833840620cc428846f233d21461018833007600e4819827d210120ce15a803510651fce3bf87f2906709d41428f948b771dec419420381ca0224073803b007200240038001040616ec2e7826b0fae1e0c41b83f71f3a214401d8039006a00cc7c08f8307b210a42e083ec9f3b16ec15a85cf00120004003826b0fae1e0c41b83f7007600d40198f9b170b17141ec82a5170a3e727cdc2a51f352e1621483ec8b7700ec01c85bb233e214623782a920891e2641f88a110a116ee15a8297807600e401a80330b760a5c152919d1f3518561ec83ec852f0a947cf420381ca02241028203000e000c00082970b9e09ac3e887d30eee1dec43f87dd053215f430986150c3217d42fb87610cd222543c488b50d7a1cd214bc0e501120a5c8cf919708de00ec01c8007000600048ca82bd2106184c14c87dd0ef61f4c13585d520f210b45d3839f1709469e444863ca32f00ec01c9196a34b0a648d1c447234346243f0519f807600e401a80330b763e047c3919d87b210cc1f6519b8c7a466641d8fa5914e222214bc2b503660a5c7d25193856e3ee27d2c285006a00dc0198fa523163de28c8c75b0cd53eb645487d2852f0394073803b0072001c00180011f5a09ac3e9877b0fba20f414b8367232646442379194a3270d9c15a803523253eb601d8039000e000c000858305321f743f0877b0f061f4c421826906323eb48c8919708de0a3482e519788de42028cac2b920d53eb601a82b51f59464e14282b31f65464601d8039006a00240018f81231e184c22d84471f09463e7c0918d88da3e228c5c115027d46263c18842a30f1f4c45487dc9f5b0a141408fac8b7716ec7c085b91f0d461645387d09f770a1422d8fba90071f444538802a3070a147db47f18fe2460645087dea2ff11bc83d517d822e04fa2ddc5bb0b8a3eda8bdc86d22f3226c3d1517782b6057c018517582ba0564018517382a60544018517181ca03fa1e5c3b90795312605d82a28d33045417946938d3216443494ac3958631241a98347157131265618c49068a2b62561c35106860d3c561516f89fe13f42738af6a2db12f4264910ea2d7103c24c8410a2d3045433f82f2a2cf082c10981eea2cb08e40aa818aa2c7083410a81ee84b3090c12c5161849a16641758272a2bf1cfc39b829d0719457639f873703460e2a8adc07500f2088a8acc73d0e6e06bc295515786b605540c4515580a204fa8a9c4bf0992409a8a8d15122a600d401c8f6ea2a7454477d803f1dd5454601b803d00863bb28a7c2370791) (ReplayFast.packedGroup 6 0x1bc11151b58f021f028d1c20710f545ae07e8669229f1e9c44f4fbd87fa138a45fc0e701fd22f608f868905e922ee00c8025027d1e8e1e087a291730f7491548b787ba47da457c3d11f791e1e1228786915b107c90948a9877246d2453c5632475228e05891a291430efc906489b87724772438c3d123951fbe30d87ee8a37158c28d425b8486096a16fc24905bd09561218254879b0ee41e642cb877e0b2a14dc24705350a66123829888970f542254867846645c22b9c5610ae50fce1e983f287f30f4c1fc432b877a0caa136c24504d909ae122826a84d3091413442cd877e0b32163c3bf058d111e1ea8446859f0efc16742c9877e0b22173c24905cd0b9612482e485c30924170485f8772453a1e4c3b907910f1e1dc83c6878b0ee41e2482587b645aa1f2c3d107c90fd61e983f487ef0f4c1fb43fb87a60fea255c3d70955120e2b384828f7b20943de4823904a208a400c82510011fb641287ec8f4f20943d3420790e2081a3dac8710f692136438884c902f21c442f47a590e21e9200bc817002d1f3e40b87ce8f3b205c3ce4793902e1e4a3fac8170fe91e06433878090c7219c431485990ce21623cdc8670f35226644d88989097226c42547e991361fa23fcc8a30ff1224e45788ac90bb22bc42e480d915e203243cc8b710f11e1645b878490b722dc42d4847916e211a405c8b710151ff645b87fc90af224c42b481591262052403c893100d20fe450883e8f3322843cc48059152201243ac8a710e91dd645387748e6b22ec39a48b5917e1cd243ec8b90e6921ee45e873490f322d439a458b90f2162a43bc8770b1521d643a858a8f8721f42c547c190f6162a103c7c1040d1efe3df82068f7b1f0c10347b98f7a081a3c2c7b9040d005e3c280168f031e0400b477d8efa005a3bcc779002d1dd63ba8016a4ab121c22c437587760dd21bbc3bb06ed0de61dd83788a33158c28c44818ace120223fc56708fd12162b38484888b0f54222444987aa1122221c3d50885454e2669152a4730f0491c43ed87b20fb20a0c56b028148962b49224a3df15b48f7521987824862911c3df2445494e11a91daa3631dac8d851e78c36479a8e7c689239d09762d9825ca31f01cc8c751af877646ba8d2c3d32349125e2b784968a4f15ac293445987ba116234cc2510d310ce61e18338867b0f0c19e433f87860cfa259c3df09650e3e1e0838e87130f041c4438787820e1a139c24d04e531261278c4885df094417742f384a20bca25dc3df097512d61ef84b4881f0f6c20744e58ada1392271c56d09c513862b684e0866f0f0c19b433b87860cea17bc25105ed0bc612882f085eb094417a42a3849e0a8a208c3db082110361ed840c88130f6c204440b87b6102a25cc3df097113762b684dc89bf15b426f45798ad215e2297c56b0a5d14ae2b5852a8a5315ac294452d8ad614b2922c3db2489490e1af92428bcb0f7c2f248378ada20da8d3c251234d3e5e1e18f96a4a3079409d47ad91461eb23ddc7bb040d493e2cc86908fff228c3ff524d834607a2925c2b503d1492611e818aa48f01c403e843aa48b01f42f38410a4870f0c35681550675457e0d5915e896f0f7c25b524184520e5491fc195039148f6115887303921ede41287b6a477067437084a30a3148e63748388a42f485c83e8fcb098a41fa91bc4fd09d632521f6c04f07d948d628284fd09d62bca919c3c302aa0cda918d2311def3bdc0e081c31dd53bde78681bd1ded48c67818ef3037e3d5a25bc689096d48be0d080d703d148b62b686b30802138a25bc11f096d48ae21d8487082148a62b4823d0ede15e21c5c3c10715489e10482130305489611e85788fc7205c3f15223822e12e2910c4bd099241f290fcdf5097a37ba2f2c56b0ada12ca2f0c5e50bc21d52171c24905c5487611c8182a4370f7c08b84b6a4331ba41c55217a42e3f442618fd2a42f133c263908ca42b0f7c25b52138b9a01942fb92118122483e442879190ce1e427cac66b0fcb3e543f2520d81ca0b323c3c5d30ce20c8c2c5826d0f0e21f21c6c3c10719482e1e086e9071948260d181eea40f1d6438152058b5a17da901c24701560a6a900c43b091a10428ffd16b087547f62868cb8a3f713e427984f7199547e60b9816d1ee547de244845897d320cc3ca4aa595862a948fb8bdd06aa2fa28fbc349069a301a552cac3156a2a941a58aa8a3eb015409b51f38e821cdc36751f18eb61c0a8f7c15709c147b61e0867b0cfe0e3a8d1c3d50c36468c8f351eb8412084c0c251e9878219ec33f8388a3cf091c058829a905b219c41651e58412084c0c547ab90ce1eaa8f1c71f0d251f7e09781c88f4708d43b385610cae0efc072836510d221b445b889b0f721f9445a87a31132478416680fd01fe19a433582930b9e018c05580350c2616ac14d87e10fbe219c450878110f21f5400b858b04da053435182070e6a063c368838ca3c3195c1df80e50595477e3348897915a22bc44b51dd8ebe0f228edc5610ece15ca8ecc5b30c26091c055825d0532475e41987c4a3ab46fc3b68754a3a70f6c2b7856d082147460b9816d1ff51fbe0588298831b229c3f741898312082c0c651cf823e12ea194c3bd065147363c68828a3630ee48d851cb80760f928e4c819238f22dc3f251c590d61ec645787b0a387055c0c551c18cd6)) (q (ReplayFast.packedGroup 6 0x49ce93983cca6e3065436c8376a6df0ebc905536d8aaa1dbc32683af0e414dae3ae85350ae54da611d8578984b08d461253678ffe203a406c80d10f94d963e787c2a6c7484c38451fd8caa19a23d9c8990f6547ee8fd8b0115c213d457951fba3f647f4673535989fa13ec5725357a6ae4d629b0c5090a0e2a429abc50926ad4d7e0b084e4a6bb14d4549535b8dae48aa9acd359197a142c56e535989e213cc57253578a0e13bc57b5355833e07a263ac6d90dae31d29a9c53d08914d4636b853923e14d3e11783a10ebe0d3c1e4534d8782068c111534b83460e32942c1a101de4a1298dc14f26354d2602b813ca68f0de4406881aa6074c0c1f24b8d87622e32938c23724e14b1e2a792c6a68b068c90c4a55868629529a1c67f12f94d0633f8694a67f08cc8f08769238e20641e6533d832e14ec3ef4a4d90f229328ddc2270f4a1ed48dd533b81ce089c96e9339a2f603f28acc73722b12ad655a80fca65b4cb40d482eea66f16f4348533580c609b2996d1a7265a0bc2999c129044a0722998c22b25b94cbe98881c8a65b1a1c295532b8096028a994c159066d212e425886ca64f03741d69208a64b0b4c8d7532385a60dda990c11505dd4c7e0b084e2a63b055c27148018652200445a522b8eba48aa98dc6a50651301e32a879f0f4a211c44e8c06a6331ef44275317829e1a948d15315810203fa989d25b01fd4c463da8810a61f018c2e791b4a61b0b4419d530b832e1462974c88110ed4b5624284830b9a4ba42245159835e4b548ac530983320dda983c0cf0f3a20ba982c29b00c64ad63c087e0824b049495a53038bee4c064408828a5ff1d1c39052fd809604f297dc6f1053e0e32978c3c125e14b8e02591cb00614a3e373928ea59b05540c3527b834a15340f752618b1e167c34a4c1d853a307261cc5b70d2930d61e581cb18631ed44104c2581ce03f260ec2e90061304e0cf81a10061301e242841b0cd52cb633e921a956b45e43df484990ba2122526c8950cd125ee52692cd186a25ec24d8b2d24c2037455a8c39183a301a55ac557047603740f781a1034a1dbc32687210dc61b9422c8ab4971b068c9054ab588f625f62e0869492f725ec6188c35149a2cb45c68c070cae039461c823524c20374326855b22ce4b8c8f088a10526098c160828104be0a0c4be823924f5260639c87410e4125f6930916322ce26044be81ef0316067c0d08ab500621424279807f1826100c61252f98c7a2fde3ce889092ff0a8c160497b986230d45268b8d180e14fc11a926112fe25ec92991b30f462fda97bc76f0dd21c8297ac6af0ea94bce32e8482a5e31bb41c586838d061d52977c65d05954bb62fb92eb91021f1a974d1890f814b9e02080d2a5cb1bc41c64c1d8ed22cb411d8a4d24c230742ab83cb24122fde1cb8bf6a5c71fac8e387a5103203fc8d88081068205cc55a823903154b86373854b0e414b7e3ba87c51f2545ae072865722d54a661d19298a5670e749594c2b81ca03f2596cc2b16594b762a192d98eba15ca615ca4d1856301c61a822724c21da460e9277072a0e8c5fb8c390c9a1ba43b785550e4130ae5268c31180e089c930897f12f630d495c8c3925b20e546158bf6a5730e8c95c4c2b971a03943d19253038614dc07e8c2b0f3e06bc8e392dba4160a4c8f052d9949a30c496bc2270a8246ca96ad1a707154b4e2e0861490a715b442952d18ebe1c161e58705259f224c40d5287826a04cc0185261a4c230d41c88c07149a1da41199286a59b08cc60352cb811603fa964c0d30bee22043cb5287a4ee307640f8899104221343d28c1ca4c34a1c1d99260a58f1b9c962c1a5251d4aee11b91b2a50f30e46188391149a08d49438c06a4c330d49308a4ca543195c94f526187222cb46039279103e2264410884d0f4a1da49508c31044e307660e9260a54330d45268561180e4aec37b8b2d07220ebc5fb92a117194a7e3b4929ea5871f3c41752c1a38e1e7a95fd17506794af60768484a54349e440f88991032471c41087a50ed2065411483b901ca195c16582cd25424a9c43387850cd60a54065806302d216ac213863d01221e4c44852bb98722cb46038a4d171a30d41c892b9186249e440f8899104221343d2875f183a219a95cc2290a8646ca95bc6f30a5d4ad60c881c8a5671b642a1875d256321ac957c8930e054ab60aa833aa55710f4935c65524d5307624f849b1826307432a92a981ce121420f866aa54f0394952c3cb24e603f2951c6ed034e0bb41c752a18cae4a7e93c929da4ca19a23ddc7b10f751ede3db88b2a537055419e522ba45615ca8ddd1bb03954a663af83caa52f069429652958caa120a949c5e7081d4a4640b88b0a51f1134296528d8b664a2e12e9289a32618f2936c22b24d94a1e29f91b2a50b11440625283913a19aa940c1af0de614b293fc12b039149f63a484e2a4f713fc55a5279845249de3b483caa4eb19e434a52738f4a2082938c76b079549be21e847aa4db494c8e281caa3671dac1e591b30ae549ae0738482a4d3226433552678caa0fc424252659046227a931c1970dae128c28c526181fe039c24d8c1ca4bf15cc92ec86f1139453e8a780fea4b7211c3cf52598cba0b3292bc6d70a3148ee10d818aa4571c14909c89310d54836929917b01fd47de41687c0a3bb1f8c3e151cb80da) (q (ReplayFast.packedGroup 6 0x3a72a07c0ad088d3ad662180391d693e569e08d7f188634ec01c85b327d23e5476380ad281e1f143e687c910621e6c416888d0892034c31e853d1dba11ac74e8eb59d6a0f92a07cc430b664f1e01c82589f2b4f049f48c431afe16cc69d8039278e38cc12c80ab0f8a1f343e488330f36223414c80cf0c7218f432b875b1f2a22829f4c6130c2238cc9e38ec69887078413d93e91886503c68580351a954fa6a0793e918864ff4a09539ba73600ec01a8d62a737348c0208cfe9887310c9cd940f282711bc6ef4c4383c209d4621540b9aa64f1c6b74c43a816352c6fc939b1bbe4f046fb81e127663794a098dcf0c26116c6f482170e8e11ac2968df10156091c2d585cd078609ec13c8d0b1baa019420f94150f161e5443f888927c638742fb829706aa0d3429e8c42a82b0f4c3bb88750eea0fe433684a90206134425d8deca8274f046fb85ab2736377c9e38de9015a11ac6f882a71bb2070c37f941181a62fdc14b540f84ea0782a05c1e104ea502aa06cd2300ca3a12a05d39b08da377aa04cd23083e3a12a03c0190c294eae9d593ed8fc21e6c70e539ba78207849cd82751bed4e6e2d681e1276609ec9f683e51052220413a82791bca3754360939a9d6b4f040f093b3084a106475a540580864ef468254038cfa4852a00c6ff275d4ffe1b38e28a7fb011c01d8d0aa7f719f42d353f9987e0d3464453f78b3e0a8a9fac10702124fce6e88d8f1bd94fc605580ad1c524f1c74551dd8c3647748f353ef807620bc4148793110202441a69204a7db105c2128d28a7d74fac2d785ad1bbd4fae74e85b51bed1ee63ff87b8a7d309ec0f053e787820f0c08a82f68fcb4e143f288a0a7cb16f438d868ea7c7019404853e18b3e1a429d1c16327454f7e00c802502794f7638e8696a7b70bc41778599004a09ca9ecc3c107864e3c71f53cf882e10949e753d7898e36fa9eac0b705454f4e05580cea7a309ec69153cf84f634a29e6c78307c94f2e3e78258a793107c03282590f9a1f1c3c88881012214142fb53c787824f1631680c305454ba697485f6a787184c43a53c184fa07829dfc61b088d4ef601c80371b11096e2d792ed04b54eee1ca92baa773465412c53b78ace03b410353b58f021f329d9c3c32763179c03e8272a75f16cc7c99193052d4d4e056935301a54e2661881c8a49705cc0484fa5815a38863e68e0f8f36034a705c5cd07e53816039840e9c0702c430d84489c0302b40694dff8b8210d41f64dfd8f4a03fa6e5c67d0d1d363e1e083c31a9f047c34482f68c6f223431b4d0fa74e033a5fcc003000a0a6c3f882e48513195c16487ed1169078614481e11b960a0c6878035275d0a261448d8f1c0a380c5fc81e11b9608741e0820f042e0a0c1408d0f030638040b58aa9154e0e549258a7c97f30f041e18301271e37fa157c39517f10a261e081e11b96382c14481b31c4237f41578d4f01a602940568e0e9c4306cc70e80dd1a9d387605580d2851307846e5821d041e04ec70e836103160d8439f874d05121b3a70ec1e11b96015409f80292712170c1e183c1264237fc34986950b3e0a8c6fe8e210c261bdc0f08dcb056a353c14282b31c3a380c2d58fa527554e260f082b71b95382e0f08dcb271238143ca883303c2372c70593af856a353a705ce0307860f049908dff2756382c6fe53ad8dee1a5a9d5c3671c2b184c9014e0b83c20a946e54e0583c20acc6e541e1a72237fc705830305f60bfc6c78e011c0638141b086cd1c3a16bc09d81e11a9e00fc12c8e15274f1e643e44e15878206cc0f08d4f01a6029405580ad1bfa383e707862d054538169c88dff1c160bfc70182fb1c020c0c6c783c306c6060468780391c0a1f3412c85b3275a3882702d3911bfe382c1818d8f05f638041e183630302343c01c8791105a385470285b5275538569c88dff1c160c0c6c782fb1c020f0c1b181811a1e00e40b180570b824e9c30a4e0b9c2a0a3470553ad8e3a1a4a9d5c42307c94ea633e8c389c1738742d78e0b1c0a011c12d87cd105a4e9621083e4a72b078c8aa4e198e361a4a705ce15272a38642098e1d0b5e38541e1803904b61f343e387911102382c35d836302c64e92705c4130bee173470553a788264e9604880651c1710a47054b1f96422c7c1cb8b2ea7471aec1b153958516343a70cc5c11c314e2e20f85cd00ca0fe270ac253272a3854702938b052202849d0c5c107d94e2e10e820f27164e7e050818aa71716e410e820f27154e6e20b85cd2409385670a9394a733176c2074e159c024e644bd86c11c3a16dc34a867d097e38529ccc21d041e062c39f874d051e1b3a9cace01043a0f0c3a68aa5273218242ff93952736381421184151a1e382c039840f09c213346c7804b273b045c09e539b87862a9430485b71c33185402b8d8f099611ac70c53998786380455293978e7e1d34367539587864e4e5ef8aab06922fea9c8c3c107864e3e33f82f0a71b06cc1da5389856e388221bc43727114e2e30a938900ae060a9c4c5b907d94e1e33e9222a70b195c334538387761b6443c5381a7022fec1cb8beea7030e6c1d08c5ca6ff1da4952c23325494df641188b4a6f712bc27246838d0e1a0a9bcc04304a94dde39c84e2a5e703b497952dd82ae0612958c5350dae1d7411592dd074a4ac29bac1af0de614aa9b9c77126d1) (ReplayFast.packedGroup 6 0x2d7c29b8cca9c2715b42b785cf0b9a384c9228eaaa6334c6424154998ada15bc2e785cd1c12491474454958ad215bc25054618b8a52529e8c56d0ade173c2e6921f9c3649147594edf9b86515476f921f27a23b5425f8e9aa7a312f4a2a935389923a5290fd4551b86170402b8615082611b421a8429243e3afc25e8ec4a43f515490f84bd1db634cc75685ab006a01942e69353106a4f441fc5353907e4d4a9e8c78f11064f44a3053538f324d4a90fc0ad07aa515476a8ee51a723acc2d5861100ca173426983f9106a16ec41f84491daa129c43b8243048e487c1528e309dbf51540638211043236f46d981eb1b6e144c76f8dc90b5618443f8884510621f3c44482970dfe36841598d8d292f00fc12c4edf9dbe070c15d8da09dbf15a42b58b6f0a7e19345b94ed98cfe3a8608a82f48f0716bc3c14dc39b863a842358edf28aa12f476c5495886a18521fbc06b0baa0fdaa49c07323a51f663ec8448a92320bc3ce80d2a91f15b42b780730856102aa46c55d291706cc06954898e8a1cf4a43c2b30e4152160f2871f0ad215ac2ae54838ad615bc316c0c30c5a1162a40c67f05e951fe38f855ca8fb1bdc2ae547b8a6a2b4aa3cd2cf0e0151de2b6856b28a551d62b6856b0ade10242058597004611629aec11502792bf69ae947515f2150c57e54758a6e14f458154418cfe0454a20546f8cfe1a5a977c0ed25dd370ea378dc328ae12fc76c547384ea0cf2a38c22b24bb49742b9546f898e515476c546d8f321e3aa35c7690caa08cca34d2690799519e3b3925324bb497433554658f321df2406c6e1101a4c92a31c769078d49a6934881ea8c315a42b7809128bf104c250545da59e1c0aa2dd3b901255166a2c84bf28ae35daa2cc4cd1a91515e2b6856b0969515633e85e4896b045c25a545387be473a6b6cd6d248a3542a28c0730815513e3b7855926d1513637981af07191c163af86d70e094a4e03e9292a6bb2a2c9ae8a8ca8970d6c19e5449a60217d2a23c421288b16b49e74eb580d609aa32cc26b04da196434f88008fe302b475a42e585ca1fc470a46738ce619dc1bb54438bb610327d0c79b1f4151061d682f4a87f1b9c293543d8b5e0962066c083019950ee23e9436821b02b406740a987ae04340548774a873173c031826a86f70dec17a5437815a50caa1ac5cd083e01941fb54338c22111aa18c5cf266950be2e6841f0bed50b67d68778a3af184c12c91d7240550ae20a83e4a6bf1adc9af519b815a18448cd844697f300fc01c8ef48fe70a740d5838685bf1fcc2bf82570f8a20cc0c682de8fe70b845fc87f30f960952a05cd5728160bfca15540ba81650ae6af9429099235e2a14c3c103ca507aa05c5b5008e3e4c3e6882d28160f94280842112f61b346bf540b808e16d47c987c510660634a14940b106246140f08d5b063250b417185870b0a19b433b826d1ae6002ca15542d83c2004c006810f04da35cc2c1867d2857488c2888448a8530d9c8f38d6f099212fc6bc8d730cfa509e28e922285bf0b8416f858700260a6aa12c50d16ed4eb62da80471f25188e31193ad0572358a9d6c62305724eb2a11d2990f0a206261ac229186950862da804704b1507e38f83b48c47188c73a84cd1b39505638d93c78b7a1a5a311c6231ac64eb62668d448c47505c9c886231b464e4471f810700860bfc67e81e1048a0f041db83c3055238a41b3895b17022fb45ed82c3064209949bc87c50eea28f405794149b2f0c641ab4cf982da0242311c623099a365a311c2ff19f213342da80471b26188c9e38dc50c1a163c2cf8f930f9222349d6863c99f30bfc2da804703c20f041db83c306ce3e4c5c08bed17b61f1416183211066133467c82bd147a37141198613053602bc55a48a590462292a0bcddf282e13346c454179bbe505c6a54c7798ee31ec29b8b44a82f014425f84c91bda37c408b94168feb0b943fa87c2a83b1d941e653e18b1e4f82a0dc3c107862f6c5ee83951639506608b9394a82f078c09f541584662ad2a09c42d0c1550368c2826aa81316642c8860aa7930f0c42153c787824f529e0c1e104c60a429d9c0630121464e131808105213e5600e80250145188e1e0862327a93ad628984489d5f10941f24ea9a32618e2742c41f27c50786742846f03c135a631c8c43a79622420f0ceb51d0a4f046218f950b5e07849d9845b08d609649e387c50f9a1f246b48ea91d5e20c43cd9353911a4d4a9e3c1e104f63ad49e08c431f2a16bc12c93c719fe1f2444687cd0f361f144188e8508d6116c9e08c431f2a16bc69a8d2d26a70a5c3089352a78f310c9e08f950b5e09643e388810f9a1e443e287771d6f173420f806528253ad675a93c118863e542d781e127663adc2e6827b279234fa75ac46d1d0b4f046218f950b5e07849d993c7010209643e287cd0f8e1ddc3c8882d11023ad4742940d28121734a09d3e307f24f4627c85f6a78f4f046218f950b5e09649e08c431f2a16bc0f093b30f9a20b49e393d103c14f3e36085f6a78f4f3c1f253c183c209ec6218039007e011c691846f19fd3e560f0827b278234ec7ca9413282a3a7475a882f0f9e4f1c621541588de3e52a09cc4304a64f049f585b308f23b9a7cad3c11f2a3b9ca0993c11886094c23693eaa8274f047ca8ee7188634ec01c825927821f344168eb508da)))) (q (q (ReplayFast.packedGroup 6 0x2f8c2378da697c7090c2d7949b07ae011c1f2882710ea19b44148881240a2f8635d8694857f0afc23982bf029a3524140821f0e96357413a833d1aa2515c6bb856d0ad652144218d611ab20be418c8be309462f823fac2470b564f0a15fc7450e7a0afca4382bf029a1fd415a8d7d1b0e1bfc1598d608feb1fd40a68745043e15a410882190e9615ac15a82a5056635f41c68d5503de358463b83671ab24c84140947299df33bc5bd47f5829a0ad46a442bf829a0afca2c846d1acd162e08786770fe905360a6845f0b1522160e180d28b1705346e188850b163834a418d950b56118c6d380410c2e33dc1f24e0d8b1605346de8ecf28aa130c6db49e9a8aa36da2c5c9e9029a162c22e8df51c1a116c6f14e0da8ae130c6f7458b910a053422e858a99ef184c055804119ed350e98092048b17116ca41858b1c59310e21093028b17091c6a1845b1b8616ac2b4856f28ae38342c58e9507ae310c43f945f0bed162e6e18e0d0c2616ac1e880411c5e162c33685c329121a5a706cdc30ad615bc2e385cf0b9a170ca4486970b3e116401191d304ea38322c5c04107a2184c123858b23061e642a28e1c9c5f091c02a8dc30ad615bc9e885c329121a5c336859f0b1611643cc8029239d350e35d94890d2522164f4814d1b86087c108856b0ade37246fd8055110a16a42d68ea708c61854a4486970d26167c22c8029027a0d849cf488593d237ec44280350506350a442cdc3029a37244f48dfb28ae3b6ca418e37048e01547178ebf0ad615bc75c83e51d4e118c76f887f110a1e6c7298e1d0c1a399a8e7ce1d036604fa76fcebf0e8a1cf42fb86bb290e1a4a75cc829110220bc3ce8dc91bf601547178ebf290638dc2b5856f0bee1aec2e186950b3e3874733c459036646324f4c14d1b86399c4f48eb89d7f15b42b785cf0b9a524275cc5af1c5e00fc12c87cd105a0f9422d8ea69ca70f5c4198875240619dc1b28ed91ca538be209947508363ae24f4c14d13d238bc22e8db71b7a116c2618da69c5f27a4717814d1b860f742b6856b239e366475f8ecf88b6369a75fd49b007e16bc1e88ebf07ca185e30b84171b593afe3098243104e20bc41988750f9e385416c825c9d1f20bc3ce93d29887184c41988751c2a19dc1b28ed91c8527a6717803f1b8616bc4f48fa11c3927a60a68e2f0c2600fc6e185af048615a42b5856f08ba116c621863d1d1e1f143e68833105a38541b284a108260f9474d94990a7a150c4f48ed910ea30a416c8e4299df33bc29b8cf2988700fc2d78c429c5f0534a418d952906117422d8e2d9c6238b426194571c5d3a3e01f8ebe9ccf117c0a64e238b7a1c74a374de7822a04da67bc5690ad63b3a172c831286d053676f814d19ee388c1728e8f1bce02b43088dc30b56522c37b863d111e20b473393cb2889522e76f814d19ee0b947118dc30b56379c74780ad0c22399c9e585690ad615740d980d30f3a20bca22c46b274a378a733c5690ad61f343e4879b1ccd4f2e6e18e231bce3afe2d582589d1f515c75f84bf08d63a3a709c42510e134560c0813a85cb3b7c0a68cf71c46384ca2b874504325214152828305020e3468a8d1d1a66348476c82e51a313b3e417882b0f3a399e44680d30c7a06cca3e4e139dbe053467b846b1c46515c6e187450432384c7338e95290a39e41528281071a38b472f8ed91c860b96087867705f20d9c1724e679b863b7c0a68cf71c4618440568de70b5615a42b5842510e222bc41786f70f3a5232709c5ab1c263a3c21288711052220414094451ccd379e01f80350082379c739c46b1bc5379e2358de69c47388c01a803f1a860a0c6fd4e23a93e350ca4e8ecf015a0f546e18e23104e20bc3ce87cf287a37ec02a948b020604543ba82491ca5388ea4f8d431d9e370ca4e80ad07aa1d1410f82190e964f2c8c294a11bf6015414082751ce60cf4711824528621dd418c81031ca604fc99081e5294b0a941c654a1a93a02b41ea82430b5e1dd412c81030f9a1e6ca4580571d5e3a9a9e5c7c52942527402a828104ea39cc7118245294a040c08a87811ca61f5c9e554a58f2a522ea45813ea93f370ca4f87c505065286a1e8dfaa93f46140c6949f2941528e0c0813ca943370c10f874b051609ec739833d1c46210c2e7826d0632394aa4fd4571db6087c3a5800d051639cc141827b1bf60cf471188431ca60bec33b831905c552762b6856f00ca018ca48ceb9248a388a9f7c42527dd4f2e18c94309bcf0a0c6934cf788e23b7a32cc5af279517966e692451bcd053676f8db3029a11ac6d380411b8616b420b83e508e23724056882b111a15a42b585e50366157437b82968bcb369c0208dc30b5a105c253d49107c9053676f949f1dbe36cc0a6856f0ada36b49228d91048a0f546e1949b0b5a010430b83e5105a11c46e486110f8219b42f284a71b6d185e2b6856f0826109420580731a1105366d682110432031ca4e81e908d6369c6e1814d1a1201cc8e9858d0b32157e38f8696829b01042d6856f0ada36b49228d91048a02b41ea949b19ee157c031842507ca209c4149455230a20c43ba88811b6e09b4224814d021e17dc2fa93ef0c2e1d8432c549da93a527e2358da6a93b370c05685ad008210841f28827106211243088dc90ad215ac38d855ca93715b42b785cf0b9a36449228dac9d57) (ReplayFast.packedGroup 6 0x547e2c78662aa0b08a41cf950518620712a8ec39f07422df2a8dc39f07262d0aa89cb0b07462e3a5a0cb4116560e545fa4b41873e0e4c5a04b7b873e0e8458d4969873e0e845bd474f8ea21d0c3a7873b2a2524764d0891d073e25a2a8cc0b50166088aa8bc019003603caa8ac0770819534639d8749263a15e42ef94d0aa27178413951c584564712a88ca8d025e2ac2a87c4ff0a06332aa86c029027147b68f68690aa17093c12889af239a2642a84c197040d31ce36b8c72aa0f0e7c99e54ef909a2082a68d4d129dd5416114839f0791540e2cc859f0cc51ede1a7897a8b1715143db42498492162a931c19507321f7a43ec24d04a20ce242ec56524c61b5c42e887ca65f15149b8839d032a4cbaa80c5d70c15394e3308e52a9ff1fe418754fd86c21cec3a494f6a9f7138426e815f081953e61ef83db09b953de30486ce811f017c04754f5a10e106484054f3a2ee138aa78c67d0d2953bea538409081a4b7401293dd03aa04faa76c1a5097153ae0d281eaa9d308ac50e54e78a9e14b2a6bc4e329ae1372a72c12d02562c2aa71c6d7032e1ede38187b7039153863ff8328a52f04ac0e645538aa64a5aa32d46501a520362b1880ca9bf00a401280f2a9bb058419f51c5874a47129b1c7630a864cc41d29362a9b704ac0968b2a901b0ef4406523da47a15caa6cc5050a06333aa6bc15b097153560a49486a9a71e343bc54d180321032a67c52d0a4e06a490a54cd884a107c83c545b8072516a1fdc5d507f5532e0d781a70971532625c84e09f73011c01f8fb8a98f058419e540da81a1f12a62cf6d229210648a5517b87621c8231bc6370f9103e68bd80f89d6b175475a54b9823652e27d0c2290746226a7c5c03f1f424f4a068c03f1f42034279ecf1106063cf2791c3031e4507d6a628f0e839f3e2c22441cd839a07d40e754c586063cea8e2c543266247140e754c394a20d1c51f54c195ae0d4c65354bf809e028aa5dd4bb160a13fc67854bd95b213fc65151cd835e0e3a049d1cd012552ee28284fd15fd52e61be82f4a6b313fc9ac54b78f221f82a5ad18704d51dee3eb877b234952cea598f17082a3c62a59c41d084641e2a54c01b295152c63bb83f8a95f00dc78b5141811204da06ac41f084a4502068c0d500060342a56c03b295910c62188073288552b604794aba39a21c2a54c0230145529e039840ca89351241f254a1833e04828e9c03923a5162e1eb858a988716b462151dd87aa477245bc625116d22be2d888aea91b1abca4652a984664aa28e7d391239d527e0558884a74b01049d2542b808250aa9adc53526b51f9632b87e4a54f08cc9534ebfa46a3afa71bc2351c6d385e0218e16a88f173ca23549d8b620a5a9dbc3bf276d30ae1198c2aa36708d48d952638a76498aa4ac5b529294f2e0ae93caa8970554a254bf9808e2fe29bdc6af26f54dc61ce9370a6db1ba49b6540584a6501294cc229253149ee11d927aa51f153c947549b847a470a962c55125891fbe12387ee90bf1dac42f549982460afaa4ac04707c9384e2d68e12a92302ac3098298819b0f5405680cd0ee952362d285a322ee00c420184e2a917022409f531f8d6e4c7aa44c5d70bb21d526cbc2fb1b2d521e34f8328a8eb15cc4258484a8e70694295545f80f6102aa2cc213041607aaa22c62508b1502e2a884b8a80f177c20653dd8ea21d242b6815f09c64f4603b8222a79709bc19e53b989f613fc5045321a60233342818b02a60313ec27f8ae6a5530f148e488a085bf07847378e331ca20d9c18c82dea3a74ee404651cfa816358a481c68305e9240648089030b4d45be1148233045e27f2813c12d15213b7e76f812f02562aa276fca83025a2c82251cad115a62a0c251853b204d3b6e1c9839516513b3e1c98395164d3afe8b78b0122de13b46734eb985a60c3a733c65501ce208440f87a5109a226495480fe9ca7197c2d34e3781ca4ce492948a98ed622a2717c0e70caa121270dc65528cd37262608dc89c1b08ac0e54d519c1a38bc6a885eb1c36048c0a6846b1af9386e2f58e1a9c1b12f47068e2f88de3546717827b1aa138be6aa83ef0bd610eca4a4e2d8cfe1a4270dcd5908f13836a2a8e0d1aed385e1848f929c13078c09d4d519c2e38247068d5108e6132470d4e179c1a11bc6a84e0d8bd605346acc4c11ab23726a2a84cd1d2935b63bd87cc9ab3515423584cb09823b522f2c56d0ade17926aacd6d0bd605346aa84790ada15bca2b8d591b9249147068e89098611cc7594e0d8bd605342378d549b9317ac23c94571ab205346aa8dc91c12130c2398e1a9b9311dc25e8e1a9b671704a03840a9b4f00e4a1e4d6d898235b26cac4290941196632c88869b0f10bc5f14d6da8aa35626aec5cd0b9e51546ae8d59097e52626aec5cd0b9e17aca2a8d59098212f40a693d108ee35526acc56d0ade385c9228eac9aab15b42b78d6c9a9300e40318cf7a772024263bc5bd27b92f8e2b6856f28a11e0e3c182fb060a38f23c1ce5705fe38ea30bc793107111e615f814d1b8635246c687831b9216bc30b84791b4e27a602393cc8c2f185c23c8da68f0705346a48dc30f06185c5f185c11b4d1e0e63b8dc3057e36342d789e90b82369c023878307c931de30886131b66520c6ca4be38826185c6d3805380a618524f4c9e9057e36340a68d491b86)) (q (ReplayFast.packedGroup 6 0x22ac75c84cb0e05521e11e81868ffb1ff44059486a61714ec98556378d561372b1ac5db0811588633e91ee835b06b4b10563382ae58c611c8184ac5f589c380562d9cfe39dc2678d9e8c435874310852cac572d6c5708129181d115eb0e85a708ae14b2a39c67b0cfa51cab14c1af0de60e2ab13c8b310460f2a7dec6ab1f7958962e08615003e169ab11c5630aca3a347498d65021e12ac3c496028c430f742de8620ac4306a4018561f98620f22a9fc04b2a7d4ade0d792b6ac3b1bac37785a6ac37015c30a550d80365432b03c5670ac6581a310c6210b4d58662dd8e0aac2f159c2b180b10c36112ab0ac5670ac615942b08ce307fa336ab09c2831bc1584615d8e76ac1f1f3cac9560d8ac615842a885571981582e3099288ac1335b47055607906a1ddc41f8827088a000c1f256038ace158cb0156058ace158c30884429c17159c2b28e0aac0702b42225601822e00c2affc777271557f603283f4abf720cc057829b03321dd2046d5c3079608bc04655f98d82109c2fd55f78c2211229f7c5cf00c6209c9f79185266957d632a854128e156f607695bcabe71a2c3468e52abe30f0c3568754abdf1bec33454f580fa57c28add15b04e55336af794cd29e957c62f3840cabdf3c7c78b84171e3157b635984e2abd71a0c17855e98d0a1a043aa44e58d5e1d5434284e4a35f0b4c8d746798cf619e43aa55e78d9a478aaf2c5c30d2d578e374838ea4b303b492c55e18f62206c1e246a78d521a9c2d35273846649caaefc35f253549ce93980feabbb1b9c37187410d1a535c20091beabb7136c03d840eabb31aac27155d7896214baaeac5b90c2953ee2c6859129f6535c25c8025081954ae204952b2ba7178c3aa55d1a912182aae0d3812b81573e8f581eaab9b171430a55cb8ee215e2ad5c2792b555726119959aab8f08ec2ab85790ee2513c34955c58cae5622ae1c23307954e9eac993a71c395706645839318d956fe11987691cce0f2aac4c7612b1156f632e92f32b460b32addd27301f956e60aa81828f53010c7c987a9026156de147828d030556d633e84b2ab67166430555b18caa566aad7c0e726fd55d6128815102aa55d2ad6c3a10ebe51749a75571903a20643ff880b2ae20ca2ad5c27b030556a697792f32b4721343f54d519aa2370a94ec769253a0f1a9dac24300c64ed412a54718ece51c2aa0c3db2b452df65be9540ab4f1d9c3ae8ca899d333a4679853d16e94e962d693a4a85716c4a1555998b6a5662aa4c7632a91558e1169562aa731d84a9c54d5869a535295ec65d2579564e2d994968aa71b9c2a954c78d6e531a9bdc15b26f54d161d89344819b00d406653198ace4c62144c3bf051147fe63e91fea40331f49004cbdab26332c2738cbcab4b1234a0355a38bbe169a747ce8f07c9564e27e9592ab4301cca0345d78bae198a2dfc3fd263d0fb62df83ecab3f030429281b095eb139c57a525f8ece497c3345495a92a5612acec5df091a198aacdd277292b4994abb53bf81624efa8dac06b236940d6031806520694b0e9d692c3292956662d885ad2129565e2d785b30b6a4522acac8a91599564e2758cb8ab2313fc566558f997213b45704c35872a30d292ec76724b9563624991bc812721c401d8092aab31a24aac558b80863c12ac0c5b31f2554c62da8f8aa5f3184c05592f9019d2bde57b9530a4d31da49349278986b065461a54bda97a1414ac055898be619aaa98d5310a0a13b465e55878e92177ca7d952aaa1f08dc1178ae0920b08dc1178904a6b34d64a878ae10a022c02ac2c7690799560e2da89e8ab0313f456a557faa1e4d6456a557d82da3fe2abdc5cf04b555e69329276aaef1da4334554f96b6142c5424c7d87b60f6421d4b7d96fa0e5c1d18b3e96fb31ec1ca8b7896872df41cb83a316852df65be839518f94cf63a4954ea62316f471651af873246bc988933caaeb0bcc2d19172aae7084c10d80c522e5521ea43957183f60dda909d213240d55be53183a5147d55b6035826c98c70e84631556b87661d0c39d855b2ad549fe2a2927eaad719343905569841615e2ab3c39907362d52aa4c7652a91559607380e5177d558e117822514395586604834718952d3629a8b4caabf2ed45c1839b173155767fc90d90606416aaadc1a3075a0e2a631c39b18c503e607c8572aa97552c5665559823e12e2a61d4c32aaf555c5308353140d555e1a783511429530e4bd8a3f06aa280252aca552986298252aca5506a20d2c51d4a5594aa25ea1fdc06b07f555563ae9474aaa7554c1d083a31435554e513839f149d5546203807eaa9f123498e554d8c22460aa87c5052a1d552e1a98bfa859f03b416755498eb23292aa3c39918c943f61cc8c5ca05740ac849830321f9551614e80c4aa871da41e45541969e31841ce8ca4aa7f045c09c553d872e2ceaa9dc67f05e52d065a08c0518c60e645a855398ec61d9465055378a6e3272813c12f204d54d6a9a8421084e3d3aa9ad12708463d62a99c3a5195554c656e84eb15c92bde281850109d22bdaa97c627054554b62db9500a9835304602552b8bbe1022a8fc58d2a3d54a6554935795060e9456d4c9f96aa14dc64f51fba6ae47eaa79d4f929e52d161c9839f07422d12a93c35506a22aaaa92c351189d548e3b28769199d480690085df0875548628384f11901) (q (ReplayFast.packedGroup 6 0x4fec9a3461d8c3a187c3aa54db8cba51d2a6ac5bd1ce952d632586450b4d528ea6d8a8f025e2acaa41c6ad27e31db4367411f823e20da560cac127e20d241a28c0499cb13fc67253eda7da41faa3bc15b268d518633e84b8a85b1d2439d86cea837565cacc90830b564202a06c68b0d1a169a9ffcadb07362b1a9f8cab306862b5a633c3a518cd2b065f38ac1069e311a9f6c4bf0992423408b8fd2a7b3178c3558410a73f012ca5150579faa0c0482b44af87b610040ad84e1095e169a9bec0d72a194de645e8f96a6cf055c9a3c6ab09c14c2e36d930aa64b08ac29b8572a6271adca6e4d43884a350c709451d8a3a5562983d3ed1c294bd61cd82d3264a4d9c98d528b8b9e4f3a925c063249512a603283d70eee1dd4254938a894b01942e683d7006a16ac12380ab0c2621dc3e085bb0f0212949c551d98bce09e47cb8272a39f121ca2f51b5a41e17da8cec48729e94666af484b89dcb185c9f14ed5890e1032762c5c10d2d3a8e07382290772159cac2946b104254247514eb3847a05541ad939e9d531ab4aef4ea3903e2264410884d0f4a1da411991fd0caa039c2d5848301fa1844064863d233257da3dcc1490f72535274ec39524f13a5e1a494948fb718f43ed91e69d23163c2cf86969d1702845004b398c7a583c4484b1f963e2d14ab38b38910b02b44424e758cfa1a5a72dd60b04b138fe16990d89c5315b497a4375832a0dd2707d34507161bb434b41018096580207dc0fb03ee04026efc3bd02921ef26d1c0e7262638ba6b1c39524f206549a34d238e520dda67ec453299d25e62c685990d2d1d661cd875892bf1ab436742578b5e095a302c5ff0c0a169a4add1cf1a95255e127824b058123662da85af222519c62cb858f0c151866356833a86d3304c0f4426b814206220ccd42d04d5005671f8ddf03c2091467e83c1076e0f0c9ec8015033239d417f8b8117b62fb44ad831906460c841328e5b051a0a2c9f58d23147a2fd412b803904660394ac28657267e1da43e288211032081c43c86192bf5066600a8e3f1bbe0a9c15c82bb1c52358c751808d9c2a20cc3e29592802b4f6471f8ddf078202346b1803f002a0bfc73a82a7057638a475185b32b261f343e4879b111a06641da86f713d106661538e291c7e377c01f81b31c39023615482b91d5100569ec8e3f1bbe0f0400a83671c524f1415582a91d163a8c6b186110b6609749f8928b0f9a0e747074015802a0f0c1db81e119fa38fc6ef93d90332396c1228e75054e0ae415d8e291ac63a8c1b893f104ba47643e287cd058a1e441b4832304ca1dd44af828d05163a7469189790cce4df404643699c7e377c15c8d6327e207841e189571d6500561e183b703c233f471f8ddf27b2066472d88d9048a005416d82dd16fe0da473a82a705720aec7148d631d460a542d9825d0f8a21d42e7828d1d390da69ec810f1d220f0c16d8bdd07820d9c1cb941b1c522fac9e28553270d066618c825516fe2f743e29185031a28ec5f3823301ca195c3b4867105c600340cc810b04da081c3de85d3104222d41b495c28ce3039411985850dba19c4136873510f222d40348e9691b34f6471f8ddf03c2091467e83b70786368c311810727e2236472d831926f22dfc5ee89570f8a1dd40c6806900ce28ec5f382e30466195c3b486dd0ce221e439a88b51d2f20643f487bd2b860dac16548d9a7b2368c0838e3f0c46377c1e088d91d8a1b349f587a9099606cc0de8e97283e39d2762d3d91b46041c71f86231bbe087410783c306c656dc9f587a9037a06fc73a91e31d2d236671f862327e24f646d181071bbe07841e1816306c60a3414586bb1d3a348c2e793b504b6022c46c4eb3a76a0a2c6914e3fa72238fc0f082811cb60c641e083c305663acc73a82f917b53ace15982a51d534ffc73a4e9b807a06f40694df58b663aa4ac94dbd8112012ca45813d03aa24ea6bec22f046628424f4c6130c791de64f48df51afa0afc3bc8e9b098e36f2727c24701561dd26ded4551da935f64f482851be91de64f48df500b21de46e184332b9934e602c95cc8ef327a46fa80590ef2518469c4be3848a46d23bcc46f1afa27a46fa85eb057e00f4a06846d1dca16ac6ae845b1d8a184405683d50ada15ac2b7919d17c63acc6aa8429048a10242058779002e16640128fad0f8612eca188ed5062e19dc1798e4e97c711bc6be89e91bea17ac15f803d08da3b9404089e91bea17aca4c82bf0b56087c2b4856d042205b40c29235115927a64f48e9b08de36f24f4cbe313d234e25f1c5b5008e4c1c6e182590f9a20b41f28413082e2f8c75953078ad215bc21c84a09b7b35f46de8d39260e3a6c6ac843702994c1ea2a84bf1da9487e98388709b7b36f48cec56d0ade018c032921e9c63134c9c54dbd9afa1d1410c919d1d8a520c71880ab13d23a6c2e094551daa0f5ca3b8103281a043ca5a8dbca33b35f41ea80ad13d23a6ca3b940d233952d672780571db219fc09f838d07621a5aa3bc03f048615a42b787810f9a369c6e18433094146762e08d7d1b7a053402b919c93d316d44f484130ada15bc21284191b8658d4759540d8212041c72794771da94bae2da842313d11ff63fe857d0af652d414c47fd84b21ff43e2858310660a62455c5af1b4e4baca1747fda81a09623acc34705a61b643ac87fd0fee) (ReplayFast.packedGroup 6 0x93c85a90770ffa433a4a0c93304a2093c1c89239128624ba49fc94b1266094412782092bc624bc4a08947127e250e1c9892a927f24fc486823909fe23c249fc251049e0824af1892f126623548d985371d3a250c41086e7251e539c42692ab127d2506128824f0412578c497820b1266252c126823d047623c448683951d3a20743fc812b12560d3c75c892d26260cdc1ae894109f2253a7ffc49f0c29348e691832893ef06bc4fb47098e1212fc2608ffa8e133ffc266910e8e0f1c243918706a35733345ad853d1981450eaa2929aa037173c2d785f6a0331d7ca2e83c69e970a9c1c74be38baa2f8a676c53b0a8a15046764c7d873a30225a2c22b0452089c52f49f784a2093c379838e93eb08a411388de93d7008410d80ef01e2062c080818693cb45bc1e249e18ed251a24e8ce672b09272e0459272938f107c88549279e86105c7a549218832109488b490b8aaa499a480c497094123fe2a09262901f195c4074805900a1f1a47bc77129ed203e13182cc8b370ee40cb94228b271ab419e43df80760f721edc6d50da621da1ecc6552b11071ea698090833708bcac24139a35650ba017c39d247d00ae0cd9256804300ac01096452c82242a015c3db07be008426f820b005653e439c8579138d008601581390b36499c2c98021101e27da010c593005604e42cd9267038e249c01780212c9627ac29d83d8901f00ac09c859b24ce071c01780212c920f6609f83d88b27139c2c945a3a9c2203a2c9c1390056168c2c988f713c208f42bc95cb0ede1a3a1ecc02b07b20f7c2d0d153203613048a141c78b3604e40159373139600ac9b984e709d2071c4e8459b82721684273802b0b46164c275859b13e9168609c802b0b46164c63e89e10b3748a434741398056168c2c985a10b362d1447f890113c204e49b989e4827323fc49085a10b36164c2d18901005600bc1ec802107be04e409591532036241e25e901891ff23fc48349e58a0a27924e5c1c713954b7e11c81e9201b084c0c3490b89fe242a63ec4fd13c9272eb1e89ca968b15c42d185930b42166c48384ff1201271eb209645168a27d24cac36104d525b63af9272923b1da433548ff893e13b427488fe921713f448548f78b46164c2d0859b09fe13f427d890113ca272c0e3c0a118f900ae4e388f7123a2484b288531289e27840e392bb0b42166c2c985a3289e278427f890109fa27940e3876d047200bc015802112da0e4c4ca934505e655d4356835f13633aa40c5827f0d9d247647b891d0b46164c34b84e70ab6249a483c4e709da241a48ec5552ca123de47b84eb11ee271c48e84fd13c12476280849f139523de4e389b111ee06cc48e9389038d247601783d900424c2c806813f200d23de0d9802f00424b7c0e3839f27de04fc27684e911ee09ac48e53ef92f613b41b088f6a5bf26c40d992df201b00bc01083df261612fc09f900ca7130e7c4b64fb5832e3ed2985c3d907be448e26084cd22454b7e1ec83db07be448c269911e9ad34e24ae14b458a0a241a4e3d6410b46164c34796452c82271c48584fd0aaa241a4e3d6410a0a13fc2aa89f493731b5c3af8702936b02b430d829a9363168c2c9855e935b08643aa49a98d5a0ce241dc83b286d26860d1838692c30c149d644ab8aca158c2554937848600fc05692de9233090c2d9861126ca3e4a157cb45055d238615c847a918f11f425047a1807216cc6b44559a7de384a28dc5b110e10f76a558090879f1754ab641c7aca6271c49b83bf11c203944dc83cf018e071cb2589b10ac60f744da851b1232089c0cb849b093e03f455a89a913421e7cb2688471359146e06e83ce87bb594c4e381c72c9626c41e780c7137224dc4708e370a6e037448c41c7879e031c4dc88e1126e14c40e38e3713690f3eb2989c7079e26d42aa83dd2ca619344e341c7aca6271cb2789b1126e238407285310ab22464113819701fa1e843d881c7025e25821e7c9b911c224dcb2a85311c6e594c4e383cf0a9e26c21e7c8e1137208d449b86570a62497c98592532ca6519c2d5919b10d2471c45085cf23c2184c42d89c7118e0f3c2ad918312321b6c28d56559372594c4e3964b07ba26c431885332ca94c2e470823513721d9c49b865701ca594c4e388c7079e14c492f925328ce51d4434886d0b5617348e3884710b645e48f0929501fe02ac30d8035230618f42ad854f111224644d884a92615596e0729659846a03f2b2bd5e505814ce611a93390ae5595649b865726662382b29c6f72ca3168c2c98696ac9b050cb26564f8a96592a1eec3d907ba11ea999c23524bd31f63048c7c8f7705241de87bb266559361ed83df09bd592e1ee83df287d4ace9599330ac93151429f892690934a54424851aac8f04bc2c544c3a26a44e42619126ac8b0f6c1ef964382ae137a933c23d2b9526b693389acac831aaca7c563f8426082c0f6563d87be13ec281850109d2241c4fa936713c158ee61292c125dd58e6a4088bd02360502b00c68509654b361af92cca69b08e49a64b4587462c7a157cb1f168a0abaa75c23929d5577e00e801b03ae06c2ae6c7550a464662adbc3ad24995666aa2833cab2f123ca8b55458bc61adc7025509927607aaa6ec1ab2a893ed6115853724793e167da8f85008241ea7dac03f008e3ed29fdc5e30d56381230fc3db0802))))) (q (q (q (ReplayFast.packedGroup 6 0xddc43c40eb81d6001c07488e90cae17ac93488de81d703a4128824f01f648e449f40e9800e07dc075822701ca03ec128824f24720efc12680e926260a544cd89e3032a1594192878510320dca192c251049a4c4c19289e286e7570c1e28765068226a44fc43258286052c19b835b12110b0e931927681d307dc07580fb04a2093c91c802d003e03a431882c31336263c09f897705a604bc7f742c3a542001a074c1f701d203ec16d82c3064a27b2161c2c303ed0a561138294864b0c9411382c3131e46bc4bb432581f6094412792390586266a16dc76f25c10b0e11380eb052b49dc955800683ef03ac113800701ca03ec074876f04a2093c91c86df136e07dc15e85550e42260436886e7135e158c14a8989058626f448588fb12ba14ec3dd42c3935e158c0038657077e169401687610d3e4c5c8d189ab0286532214ac251049a4c4c4e8944b135626f427c88fa83ef03ec125824f03ed03ae128824f01f648e414a80eb13210a561ca829483970bfc7ec40e9839624540748251049e03ec91c8991052b0e644ae41cb81d2094412780fb2472072c4888393121d072e128824f01f648e4074839501d70e7c4ac40e983960de407489890ed603ec003824b049e193416080c7254e236a074c37912460b6c128824f01f648e414a8911064a264400380e905861dac128824f01f648e4125864d0582031c95288dc81d3001c93888c3104207f407280eb01d21ed43d7432584a2093c07d9239000e195c4cd4295800e09441268373213a0b4c14a865712ed0a56128824d06e6427416982db06e20dbc003829506f2248c2b083bf12960b3448287eb0fd2081c1928734929703ec326824d000e0b6c076824b206203ec37b824f058242d42d9863d1112224441887cf277e4eb485784652155230e93891c905990dce16d8007052a0de4491856101f61bdc1df82510496090416282c304ce252c82789930ed649c440c8997032a0dcc32688c310f243bc35185b32305265e938882104a2001c13289230ac203ec1df820702920c6c86c864d04a2092c82790ef0b66093c16080c70ed60a2c79892a523a5264e128824b049e03ec91c89150dbe237c4db864d0582031c2a0926c9297001c16182c50ac20efc1b789050641248e11b822b122924163b58767136d0de61bc80071366239c4f880e526fd0de607d824b049e031c0fbc64d0581072e0fb89b3124a0944126931313be1594114824f01f648e44cc8195000e092c32682c1018e239c07281cb1042570c1e28765068226a44f941cb81f6001c1df8251049a1ed410381cb02860de20fbc251049e03ec91c824b03ee063c36f864d0582031c93888210f4a241448888d3033a3094491928f123d24160c78251049e03ec91c8195032e23744cb8c25251e264a36fc991032a24520fbc0070dbe039446f80070dbe0394469800705b61b7c93888210f6a0b0c07480eb01ca07dc3d7c24d049640c4128909d01f61bdc120824f0c9a0b0485a80c70c2616cc0e288c10c7a041c021888d0ef91b7e07d864d13a21584128824d262603ec00383bf0496093c16080c70dbe14c44c0833f2896050c4828785103249c44d584f113791b7e36f87af122a46cc46947af8ac209441269313000e0efc11581cb0f0a1ec40a1881b066e49c41ad89ab029623ea36fc7af1032383436f46e18cae566a36fd27112290de619f853113010b6e7d682db1366249400388e713e247848e48e9c85b73eb4003824b049e0b6c46f8915136e0394113876723c21fac8e387a5112a03f44a5938485b7001c125824f046e0b6c469892901ca195c8f087eb238e1e9444a80fd129655da16dc0fb000e0944126824f072a065484b90c124e220648e3880b06f21cac37086df0dba0b2c07280eb01d2230447282db218e0c64326854f11b6260419c4fad84a2093c07d9239000e24444cc899104562374072899b0cae47843f5926310de1e949389253038603f216dc24f0496410c12890c1049a425c120828d0516433479585cf0b5e00e43e088770f023eb416d9334a6174e242a1930aa713248c29a8924a61714f44f352ab8cae498e40f889910421e94003824b049e55dc4a58c2aa47f0e94b234e3f8da21b5c36c950a986b0e4c61a49478ebe570c94c88d286ef0ddc4a38378986b0d0c71f49d184a209341ae89a8920b24144d9823111f5255e0208e1c929718c406382c0928f0a543c3432382ae5762190c37106420c8c8d1494381ce49ca4a0c541257524fe46f88dd072a234a499c53f257524be49789e70a762492497c5410a66248a496c2330ed22742495c7690466399c94c490d8466561247fc2332b6123c61cb95c291ab1b6496848c584a2093c1d79238800f001c07d47fd9166208c94c40fb8b4a165434b40e38a7a26e2003c933129624fc867890d0452001c1d7871f0e2e24bc4958579128e3a7441087b511fd001e867894b11aa243449989410ed2570c41087a50f6a09441279239125e065411486f7118a09343268957018e30d40e2853102562604478944b125a4dfc07d80e101c6001c3fe803704a2092c126824f01c2038c4a190972182410c18181072769250e128824b0482184c14c89430fc222243c089e905b616cc82750cf8766253e32680dd12ad250e1288241049a093c41991850eea0a6484b90c105b609a23fec24b049a) (ReplayFast.packedGroup 6 0x24cc46f43738296009c3b380070cae03a41c880e5046a0dcc2ce866922d64d6c44e88950f4a21348e380ff006a001c47489a48b3b269400380e50b3a150c8578657266221a48e382cd00c6202c11a876710de06cc31a856101d20e441df947507a638fc43d8947032a0dda2cec0070cae03943b389a50b3a4a0c00380e50cae08d42ce87eb059a478431986350ece158430d884f0f4e03fc07e80631192174a30dc00701ca195c2ce87eb059a478431986350ece15841df824124d638bc1ea80b100d6186c20f85d3184a38dc3cf85350df221e496a86a30d4217ea30dc0070fd6478493580b107aa38bc0728657059a173c31986350ece15841df8241215e106c29a86f91c064b5443d883d0d3a3e722e9c81101d20e4400383bf048200d49838e1d0db21e5443d95fb06ed1676319823510de1e94426936b01fe03f401a926b015a1f6214ac6350cae08d407287670ac20efc410881910de1e948e3857301fe03f48f082cd0df200d421380ab0b9e0a5443c4373800e052c32b802701ca1d9c2b080e907220efc95c95c926fe4aec93888c30c6a1be44108819103e21e43d291c71132174c43391e1123a00d421380ab052b1af4964402781f6009c0748373052a0ecc48f437381d20ecc4924295852a052c01380e90722433c48a95bf093e246a14ac027029603a446988e311ce0a541d988ea852b237c3ad80070cae165400f88d7052a208440f884d11324bccabb843d0c62155c06e8fff08f50a56074839104a209341e3934f06820d0c467923311b5009e003814b0cae0dcc01388e311ba0a54475875b032a001c076856701d20e44128824d13ea237c1e5882110324edc8e3938302860b3434d8327067e236a14ac195118206cc003865701d20e44128824b04821bdc4fa88df11ae0a54934876925420f2c09785ab104220643da884d238e071497992bd25de186c2e692f9230600fc16c8fc4804f001c072814b0cae03a41c88251004e092c126859d0cde1bdc38292690ed257249bf95c30bd616ac065882110321e948e3886723c20b3404080630c2627a42e782911112223c448888b106646143c887cf1102480c1369593062e212420995bf083e10344b582d320a521262fb93a301211c1607482b9057619bc1138373036626cc36f89a50296127c2aa800701ca195c1df85a50b2a007c34a86151216274423d88fb131210f40a493188cdf0dcc0d983b501d10dce0d9814b01d20e441b9866f118a25bc49489c30ed2570c41087b5058519be07483af11d50dce1b986f7036625ba1b9c14b0eb627dc1b280070cae03a41c883bf13ea19bc47188e511be159c07681970dae14f438283cb109218d44108819102e21348e3887924ae4af497785d106e519be4fb81b301d20e44337930b0a7a26bc4ec95bf093e2732337c75b13ee0d940748391119626bc71f81972c8d0dce33783729197001c072875b0cae03a41c882412b924dfcae186330192032c41088190f6a1e9442691c7024a219c8f082cd00c6480c3f0878107a638bc4654947932227dc46289af13864ac44b7492993ee23144f748e9a5e64af49779259083a380c422883d0f2616ec9f184f32349052e0a588e9125226dc4f890cf13f603a4484c391126523a60a589f101d20e444a089b68297571c0a589fb125203a41c883b5136e27dc3af894722ee27b20a5c76f13ba571c49480e9075e266c4bb89b7032a052c2aa9224829723a44948227000e1974074839112120d3c4f292a910421e9442693b710ce4af40a58149011617ea4b7c90f130a03a41c883b512ba27dc3af929912de45de40d86d70a7a4aba8bac9bd030930362db86968c0730342738c0e80f701ec9e845fd8c0617f42d351738eb60d4438092cf28c5453e60981ea840307f410089968bc308e491381e88bbb098c2f085dd1aa143660788030a1831c7c33e94cb243142be11a920ca12f137498f86af05e50b3e32e82ce9fdf453cac44fe7876607c23bdc057273917ee3bd83ce8bf317ec2bd85f899f300dc67c4fd98bbe574a010c02128193eb601094b482030084080460580421812798c0212c491886010862088af008422b4e9d804258720d6c02103590da60108368982700846094e5380425772353c0210d4d385e01092be9c1b0084af94851804221426cfc0212ae530760108c1c9afb00847294d2380424a1a4fcc02125c527ce01091d483e700840f949e3804246fa101c0210405277e0109174937b00848b949ad804245da018c0210061169e01085a693570e8c7d092cf0e0d265e40e88190ffe202c691499382820ed24c7c53f0e05256610b89ac929f08cc1e648f18ebe23c2071c3a301c5247632b891c929701f48ec4379847a0de249fc6e729cd248e2d78e16922308dc6be49058352575a3ddc76b2b4d1ebe115923c81f308d407c47358a7a538a29dc22524fd0de699e94d086e7091c8ee43258726559a161c2292a0d03a6074894f01f507de8e388a081d7195c4f040e981d2234c07580071252195c48a8233058503ae128824f01f648e40748911121e0e4c48a40e981d2094412780fb2472237447488df1d3a20640038769127e195c07581951182092c46b812f052a07dc7f78fc905160becaae4295805a007c09f41f79016001c1df8251049609341278fe71b3e3fbc7ed8fc920223c0c1b885af00c6)) (q (ReplayFast.packedGroup 6 0x392c4608777109111e620993a11115087e1f08dc9004d086637c87790ad6052c38f856903ce1572013c14b0df21de438f94850432236c23c80271b31052e10c828b0bca086446d86f90ef2087c6908d0d1a320c2c33f8d09022a4e54681814b0299087e3a28dc30bca236c37c8779043e374c471867f0246505410885ab1bf5087e3a28dc31aa216bc213866f1aba135410c42119b86109c3378d5d043e15a42b6821108f2061467c923523691d1614682188e7b00e49d945e5850208662f288db1c761be43bc821f0ada1d2c2b7867f0e7a370c6a88263067a210c17980250432234c6eb871f28de16342e084111cbe398420b95828433179446d8e3b0cfe1d2c10f873d1aa2098c19e82f105661d1410c94a48e7b17942b5856d11b638eca298e6b0e7a13046cd473d8b6e179446d8e3b0cfe094437c87790ea61d1410f873d04321d2ca4288431db20cf41c693410d2e177414f802091b7179446d830105fe23946eb8285057d239614688e38df21de4a2a82bf029a37bc6a68477097e378a46dc8db11c651542608e7c91c7236c47285e50606238a472c8db06060a0446fd455098237ba46dc5e50df21de446d88df1b36579c23c48e38566375a46fc6f9290a1de246dc8db1b421be43bc94571cfa05346b08477097e39e246dc5e5051a395a3dcca030686281a2f2c5e5050a35442f282bf05fa0c1c13183410f720acc71e47b98df21de43a5821f067a1d1410c867f2bca0bc438f94a48f07012c0508de68bcb0d043a5821f0bca0cf446d827d1aa1179646d8d510b6e1be43bc94550682087c2b682110ade1e0c46981870e3e237c922827f0bca36dc6c68dad1a120bec2698173083a238c6cc45e591b635443c188df04fe1be43bc834111a61c7c108821f030e16dca2a856d06120bf46f785e51a1a374c3dc84d3083a238e716860915b9237e6c883091b99236e1a086f90ef2236c469871f11be0c2417d84791b3216dca3748df8682236c46986f90ef21c7c6c682fd1ba619fc39e874b0d26303436748dd898e378a46dc3410e96087c131833d0f05235e025813e8f070d0437c8779108652143c18dd305f23772469c8d311ae366c1828da091af0c241858e5691a7375c6c683071bb9233e1a28c449197012c09b48c99e960ed2462c41d082a349a461c56d0ade58d2460cdad0606391a445c41b0ada15bc744842728a2349a42dceab1989212626991a48fb3289c51085351445174e2e98b608f7305b40b78d1c8e0b018c67c46f9897a51549a994550b82132c6db80570c2a10cc23786df829a35da36dc061038d1af629f8a748cdf018c0328d548c8f155c9b9461b8a8a1c0a2fdc0dd03e1174ea9e8b468b2b190432386a68a2f13f427f8aa089e3141427f8cde827304e49c540fba12e056c26f40278b6e1b34716401fa34e4ada003c01f11ae007c07d800701ca009c0748391130a0ecc4ae890f046625dc32b876924f2208440f87a51132126433580ff084e259214ac81f11321d6c32b92b9270a0a5433540fb803e009c24d88d70a2e08cc27880fa8a2f007c4bb801f0eb6145c43789730a3314fc2b9451781d20e444109277003e257228ad3652b2513c611a95c71365135e3ca8e1c89ab369c01c87c50f9a1f1c8c2879108832204a18831710910dceb05959284830d0c75c401f8b2a169400f869481f708d41138924803f03a415d80270b2a007c4e8824106e603ec38f861505720ecc462847b089a24bc22089b3124a26644f388e7131a08cc8d7444181d20e44220876725761b7c48a812f0f5d110627d89d2887f1d9c33543738932009a190c0e5215d090624d802682971b3461c402781d20e4400383bf0296195c01385610ece0dcc2e980e5046a0c9c12095c926fe49c446188211032207c3d291c71132219c8f0891d006a018c30985ab0b9e109c31e8889111e222c41991850f221e6c4408e152862024470e85f7032a0c843dc4327846a03943b385610cae213c42387ed0f4e22548f082cd01fe03f49c2866b00c600d430985ab084e18f4444888f106646143c8879b1c2a50c40488e1d032a377a120c14b06e6174c4d28027046a001c3b385610cae49ac717861b0482497c28a85170bf50906003866f087e11041ea80e504820c9c92990af1c6e386c434803500ca16ac2e6885b0c7a460c44486db2bf612a428c4327800e19bc29b85150a2e135c11a800701ca0fbc3b38561000e195c1df8251049a13c43358f9b113a225434d84d5276e471c0a18327059913c62d585cd08360a5c444888f11161ddc3cd88811c3a17dc00084f107f119be220823501ca1d9c32b91e12c761fac8e3886f0f4a225499280ff270a19ac01a85ab282117ee1f780070cae0efc128824d0fca19a4526889d0d3613549db8143064f0c9c19f84e31315135e11a800701ca1d9c2b08657077e309455a879f180e135c8e38879059a0c9c2fd461b8ba6052c1b989a524d6009c00387670cae186c3f5889d23c24e1433585ab0b39186e00389a5046a03943d280fd01fe1d9c9358e2f015a107427380e50cae186c44a91c723c20b3470191972349186e32b93850cd657dc8cb938a8ba7237c1b988eb11c6009c003814b0cae03a41c892bb24e208dcacd88211032207c42691c711324bcc977891d0b56433c46985370b3b380c4188f9e86e7009c074839106e6) (q (ReplayFast.packedGroup 6 0xa8a753cb2317f60e8c60a44318646055c218818a9d2b1aac9f84d779aee0dea744c67d024139f6353870b06f539e61bf82f09ceb1d0c3904e738eca0f1a2eec1e10bb924661ea89189363085c4d84e6b842603144ef4e61871a069c4d2838892b7256c311468f8cf21a3a272c4e52bda169a5acc9f716b2397e0238f7c9caf01147b74e4b8d6617a2258c4b10281391e1e082229c8703a40104e3f80a21be24c6d1ab131a15045b04b738a662dca71ec58d249d38ee4de80310112061a714c06500c642b25f1c3d317c5388603f8c12989f313c5728abb06962b32627d3f906920d546274dfb9a1a0cea699cd0d2559349e6998d269bdf343419f4de389b20dea257d48d095e4dea6eed4e514f604bc54a4dd78cf21a52460c5b70e1e23026a8c38f0dda3542677cb5316420d1c5994b7199de150c29a8b709ba71bb43788604823f047c7cb4dcd8dda0e3a6e4c7411b912d362a18b4c9b9318bc6864dc38de647326dec6a904e536de33c93369b5b49146d0d379106d366e013840e9b3300a40794d918cf21a542c686b88967533c2594d8d8e820dfc19d4d03a0d2340c8024d878eda1d1207dd1a701f5233e60188cf15a935b66668d6d19a535de71486b30b4d35b62858ae693a7274c6514d67947e28041a48a3a9ac3358483c841b210135862108415210d086610c84ff09da32526aecc8501162b5235ec5330d7908c61188a069ab314fc9154d55a5460e3c6a8c6f10b4d35360b9816f1e2134ce8fc816f1dd534ae816901f084a3c42693d1f91de1348611c81ea9a3b239c2064d199a32407478784192045346668c8425082e3c1a68ccf05083e4052686c6b50d62169a684c1ad0a5918a6314837a9a070c0c8714cc58d8e1b2c1bd48df8472237a267d05d20ca133c7e344f389e63212640cc3f068e3222510c1731441311605d80f2984b108487f4b85847207a25acc04113ed2ad655a91270836447a55ac415084244b206ad4c501aa3d9c20b8f6a949b106c7b54a2182de3c0a501d57d1e7d27ee11c885285db0bb42d349f98cf2169a4fbc5ad289127d683a84251e2927ce376838a93e3304c11149ef822a00c24f6c5c11ce927964f28a01025e27f24f2c12b025a286a4eec9dd1f1216ac7c349dd8b5e16cc7df49d9937a41124e9c347188927461a5897a8183030411149cd835a14aa4e1c67f0c0a4c424dbc03d037e02b418489b39c4209522ecc593067a176430549b18e8e14b24d7c9ad09bd073e30881ce86fb0df41c082c0934b19bc179499b8c52116231dc6ff0c751f6e30987da93333a7429649919efa41940df8fc6931b150c29a8b58835706ac4c5c1a7006126262778bfe930b0f0c0aa822292ef0d7c356860927e125ce07784a092df0d843b8823d0d5a05544d8496ba89a55624b2c76f0a9615e24aec4d90a3e14844a3c37b004e569249dc76f0aaa15e2497c23d1253055c0c3407980f201d41114925a98e12da48fc0290279246e37c81d10445245627195d924e9056e27091ef02b604f2487c0bf0445240e1b0818891f71aac36748eb885e138a474c8e902e605b47e348e99e2605bc77d407bab661a3a013c02700f5239e0138fd891cb009caf548e3804e450246fc0272a111876013861c91bb009cae648db804e4662469c027269923160138dbc89cb009c27248c3804e240a460c0272ba1222e01395188ef3009caf44679804e19e23aac0272a551d4e013915a8e8b009caf846f9804e522a36fc02712751a0e01394888cdf009c341463f804e27e2301c02725e115be01391ca8adb009c4f94569804e18fa23cc0271709080e01382028113009c044437b804e1d52111c02704450b0e11483952c3e490212dc229073e5784161421f847251640c3421995aa139c56840058026001406742118cfe0dea013c027043e105410c8211087219ba10cc7450431087e10f8d870421087e01384bf0ea5086601383e1097e3724a2a86de829b13fc61040278df21de410c802708e6359a013cd59029a0864a2a8e950ade08442188e8909a6009c2b4856d1842087c27d8602843f10e4108c21f08f2084401382192586349a108c2110df21de4445825b097e39ca445c21111bd1d4ea2a8eac8e8b1be4239877888f3086423c421f8e8a087c013897b004e15a42b6874b89fa13ac610425b9bde515c6c6421f8c121aec10f8211004e370c6ae945504b637bc26088e284b700e412d4745843e19be01385690ada180a30bd58f0bcb139c27f8adc89e732042798acc843f1be43bc841d08d6087a2b5cab1057f139c557421184220a146e142118bd6526415f82110df21de4a2a856b08d63a522b5c5eb09820afa108d4550422131c69942118b5a17ac108455f8b321a5223cc8c5043f104c10f8dc3118634ac2118e888297185c4244027a8aa009c0a582190bca23746f742198df211ac3bc414b8e8a370c0a58219043f104c210888a8297087c3a28dc30b5e052c37c87790e3e521446d85c10d2e19fc1088d1884331d1410c814b004e354410f82bb2b06349c6b38ea702da564c8ca873c843f1d146a88dc30432515410f84790ad6359c74a855f0b1a16f4a498ea71d12564c6b688488abf087c46d856b1c8619fc0a586f90abe1de22b5c14b0df21de43a28dc3043e11e46a885af1aba1c7ca42945511b6478c2e0948f0d761a5c2fb867f10fe) (ReplayFast.packedGroup 6 0x7740ea82229bc74de441b491f8036247a28fd2230a3e378c7564c3d98b60e7461e4c7998f2328c1ca8b76a7f31a1c9a5438584460e1493f53b58dce580274bcc8b177a33446288e9715cd239617788e505e231a424895029d5b1de490d4c7b9d5a322a616d07325864492299c5330a7e30b2630d3b518c20e841c98c7aa7ef084c9a3537b84724dea9f7c15709c24e2639c9388a7a320dc75f53b7954e2adc1cb8aa8a76b46546014685a89a55641c483870d0a532a9d9c1a50a514e4e5bc853916dd240622f8900a7131d043a48d76a7031a64179815103094de69bc9558a6f707c49048ea0a6f3513445e536b823a567a3e9c7d3079d412670e80d3015a41229b2c7410e921d346bb4e479c8e0bca4b5c96b1a9d4bd6326864b093246ba564cabf15e62c0c56492f515f14b464bd8aad06aa2ff27ddcb8317660d4c54b46399f7618e294dc2f9060a3742640cc810bc114be74e852ea43b16ac1eec03b00c60f727a1d56119553be66658351190917d603185cf0be9388671081ee938f274c4bd8c0306962f92301c6031e86271a64bc23d2b71315662a8343192d315e0138223017600c24e9c9d306860d4462b4d0d9a1a4a6a640c0db01ae26f490e4bdf99022f7a487c0bb121d2f7e4bd8bdf06962fea4e3c60325a1230e08a88c28f731ee46b34927924e3be42108ef4924f108c2138fb69243271c49089269c43458c710535b804a03cc63452e18d524b8255dd39315762b341a28c3ea423375417f8e388c571d7cb17415f870618aa078c15f01e12b96908952715ca25ea078c0f12aa12876aa9956f14393a9e4838ea6a423552c64449c7a226271c7a04fbb9f760f92735c21b1cd5325664a8b01a4222c0456a521186a60d3c6514c9592f6300c1aa8ab096030d445804b098076011c7894ad19606141c58444f389e6325428484ef15a12af61a18abc8beb48442fa535381b6035c70b4f43853e169a76dcf431db63d02951c019081d1d2e3a5897a8c6f18dc12c5153a1fe560c82d4b439686454a37ad2a30ad118ae31586f4881353d420444e582ae35dc27287492c4255029a6c0570df14cf62138f5c9b231c3c6c8837aa63351b444253178bb6125a988c01b027d4c2e1279286a5f3083c10e818aa5e3184c6fa523b841a48ea976c5db1b354b8e34185a68813531c204945f0bc60cf2970c6ab081d4b4697285a6a59f343419c52c98c4e18ac2b452bf80ae5752957cdc315f94aae282897aa54f491421d52878d921b1494352a58a7a29ca951c67b0e1a30327a1c423082a3d0a943c56d0cf23032941c11b071949fe63482f4a4fb0bcc8d39476a4eb4dd48d39628a4db56141e6953919e149665b98ced169d2dce676853f16e546565f983971865454e8ca8c65073a32aa483d25919160e945a345a1a2a616842658906a41b1b2c33c920ca4c70ed492b855ca4b30e841cf8b608a6b322c64285351905495e6e182a72c513186630839b1949493e9c095c118294906ab29272a47b278410c522b89fe2b3a90fcb6b09da2a32906c6f51989190e44991f08703190c1c051f9a1da41d28eecfc9099a41aa8cacb4316a5077e109919483af077c0eb8222a3b306b42974d558d5658dc9f889ec834f069c6aa4dc98e9237228eac2f52a06230a634c11918d10226044813ca3a71dc43b7869292bf1dc44af51cda006419c18190e0a39716bc9768258a3931c3c34b51bfaa7619fc723c11b0232391c17851b5804215728d7c6970c53540c33c46258c4a18a280dd461268d266e4cd94450e89196632c901a8f6f0d543db414d89da05328d0c62b0c4e3312272d27d09c9445e8d09113082a445a8d0c41b0842442a73ec0472341339639592d08c93083424b43818c9239f217bc38127ee0bda57acce515ea2bfa672c4ed19c946ae2a0853f16c1395e0208e56a34300fc0218f768c5b4f14b14862c97c7184c5f151998b5e03428cbc3a318b939f63b68e7ca1db43b418582ff1fed43b68768303202143e68288fcb060241aa862d0c506063fb2845d08b21f20c0c81247ef8fde46847015195841607a25b8c57116e145de1d2861a931f1d744c749eb841a27aa2cdc2290b353a5e1178e9686d303a41b4516b8b6627a273cc6871cf10fb621a83ec920b1bac482515b813e02648a0c0070061177613185dca19f159498b4d69844e35a230fc61f2bb1066612281989c1f00ec90f493787aa24da2cdc5630b3516260d18e0e895316242544e978cae3a5a856c2472bf5425e11c95ce983b094460e42ed834e0bb27ffcfdd0606427a744c67f1d113f667ec8fff07420e8c59445e589f617924efc33b10fa277a6fdcdfb049a0cda83ccacd02522d1a829d53316a541166418b472562322a7ffcc03074a2d3a7eccb79194a0e7c6194fbf8d12532c45e4e1790fa385a572c34f15c9320664083432a493b6e20e910a919f233c76d8ab106862afa76dc349069e2f9255dd39306860d3c55d4c4d989a2b841a48c8485db03a4176838c98d3046c1114b3f967e31a4601839918c131a676d839f17e52cfe5a78edb167d226e6668c8518d2543c36c875f28f2226a64acad509ee32527ceca8d0a062d6a7c4c39918753daeaa3897a9e9754bc011874e98fb13ec27e8c8885db0a7c176838a98cf31f45f64325864a319a788d51b192d3c3e4d684e09d5b0e546364eab817e)))) (q (q (ReplayFast.packedGroup 6 0x24441e64a7799e2328c53b933f17a155bea95876d0c9a0ecc2db80e90bfe278ca7bc55b0e414b8e34586048e2b1c54386867925c51b0e3b286c29d5707c41608eab054608e448f46378b6618da8bdc6e922f527e62af85c313f13e9601f8fa5292d2fde70e8bf713d1391e70294f691b7138c26f87390e8214b446d4385870a391a94dd56f099a4a6aab7d07d09823f2a996d1a726ea4cb26fec0e51bf955b6ac98f129b23364434948f78d5a23daa98c409263d49c627f8aee90fb10b4a21433990fa0ce433f85a6a4cb184c14d44a78082129a72bce7d1cad2af6abc891c955f2af4557516d923a49949385119802a356c6ea95311c4d39d68b69111097e446239dc73b1ce94e669cc94f699ef15349b44ce7812a479265eccbd09f6339a4b5c03919ed231e4639436924b24944b555678ab607c2843c40509c53da62118f68877b0ef41dc8c3e9ed310547b44f199e32421c78f554faa9e2d7aab0d2bd2b464bba2efc5df2b19421e20e908682bf19bc0af837a84db173c136468189b2178c34086b8aaa7348c0c34c55938e1d2c27e8c54aaa314044bd4b398b662ce2aa5d3f10d2d54f6606870d0ad154de753921917dd54ce473840ea1fb108c2108f1e97df2fbc59dd0fd073e2ceaa95d40918711c6638c8772aa4f018c79f5525815a57daa8cc24d00fa00c2a87c5c12c35489e13181e12b72489c3a9455f8b1a157aa85c5410f5d542633f94e0a1fb43f45a352ff8e7e4bfa62cc34306a231624e8c9d117cd47e613e85d8a0af43b482b91f8901b1a7c1cc880caa07540c79655079e2e109c8405503884e43524c9d375132553e636088aca9ef4a4c14854e9971256f460d498993122feaa73c8a919153c66213841b1e3153961118c69017d532610983b5071e093c14e89bca8bb54dc5a94231922208c264fc911193e08b452f51ada35a0cbcb144c9f922208c456a4b4d969a327a07dd31f01f508c611a8230934b51744d2413783a604da8b7d16f1505523e6a883b499af15842b2856719ad0bde15d82f6a913025c8ba54798bba09ca616d0eb18594e4e1a28c4a85db00a417682a2a55b1b04621529b897e3f42639c6d918e5262ea648c028fe70e1c3f9898aa50b52244bd521788e2117c29450eba0e643ac17d910485ef0bdc62fc46d04052dae27e84eb16d52d2e5a5839918bd13562d784d485ef11b417b4ecf84e6523a725c2e91d9d356624f8ebe85ef0bdca084381a0d612fc83842f7800e16f432286a711ee392c04f80a1013218249cb942d07020aac31893c729aa25e48f4845f035a10bc24c963705ee51e457a82192422566c39586570caa2efc6ac8bc2a423318427f8aca85ef14cc15f82f69c970adc304829108764ec42f392470556378c8ff48d5827622ec956874e8a6714cc6198539185112c6832958322210bde5248ab1045a30cc6018bf318c223520d3d29b242102fe05f82f6805b00b40d340d981b24a120d4c1a9096119863308e4a93df15c490b48fb8ee223ea2c8c25113dd0dde3948376895f164425743738b660dca460c7171181270e12889c29237014448d407b8b6e01ea8b9c3a122e5433e1de90ce8c4316f43104b7396e64e4a328c6510ca621d24ccc9990b22486a0e0d3f9038607047b954e3842a48625f4c0ab1c3a2fa414c49b3807e26ca609cc1303dd4a0e179928305e14fe67fc9105037e3e9a177c1150d324fe417754e185e60bc408d920a91a73a8434c815511a50d561aa897aa9a70274a68c09700614d9639c936498ab139c62a54c9846a28faa62c23529d152d619c83370e7255a2a55c2f305da0bc2a52c43b093a1042a4cc27d298d524e02a86f8a91f10cc1484de39bc63e5aa46c2710679522e138829086ab3eec1aa8a94a9132c841aa8a7c98cf319c4bd54858e564a72a3cc9110431457e0d080c49d9f457c0184bf197e23b3c5ff4999896a06944cc544586c620dc8fd46bd8d7a51120adc6af02b526be08b89aea8db1aaca79546983b6074c2b75125a25644e420b9124a8bf37c40df8d88a8bb0f0417741ad835a14baa2bc073085e5692a2ad01d060643caa29c5df1c09514620b8f34a847508c0f8401f803e0bc2a24c07701e5511653c853914e5366632b8b888ef322ec37c8d99027d147e3bc851ea85f08ec2ab93269d5707bc9048eaaa84704f408981eea7ff00ec0228efaa5eb035c06d8030a54f035c06d82391a4645d28cbc6290d292fbe5f78bfb072a2c8a6f7d293106e4ec24ccd21b096a16644cc4c7ba7c237bc1b141e9842a08340f44959891e10ea1c2c32d065e0e144ac82228ba7174c63d919706ca0e742e95053990e33441d18b5c98cf54748294b1f893a4a9a57ecafd11512b2e9ff839307422b2a192cc67163e0abc1924c67855e319c58f487b8cae21ea90bd5490eba1d9c67a50d981de436274bc61d2b3a0dea59dc3931675226e0de8fd4840716f414582bb01d20aac318834128221b3436586c7242e19344bc93c71d2211c48f4835d06c2226c24d8579041e080a44dc89b2a6a13ec630489ba49e3a5c44d84ff0a7e565290bd4110d960aec15b82bd08261934a6a847106c24bd410b820f002a07bcac1813b242d505663084e717fe2fc41cb8c26a82319343494ce78a0213a46734e4b880a392aa06c0150846108469d4eada6ca1382482c90505dd0afe27f82be83bb) (q (ReplayFast.packedGroup 6 0x20cc71283731c2a4cbc4ab42d7802a0a64ac182bb084634fa14cc28f05310b1630986388533364c14293c91ba20054ad38d4b008233ec1c885eb07a207843a88d0b0f1a018c07b82a70576373c6fc828d015616c43098dd50f0e0c643cb86f51be20b5c162918705310b5e1e192f915810b160f082c5048a0f041db83c3157a30ec1b882d71f361dd437e8f9e8f2f0f0c5bf8bdd157a2f9a3c6c2a7050a01040f08d0b1b9e4f4c14687971baa1e348434d939b260a14147828d002a07846c48d0b1baa018c0b582bb273e37e26c9c2bb002a0a1431195a7051e4e6c1c885eb25e20a9c6c952f18b6a525c3e4888d0f9a1e6c3e2883307a207844ab92f11a7e371403181271c9d4bc697894911c2a45ac32b86d90eb61514335889723e1364eac68d92ab4f031c70482850c45569633f8ec4ab474d94787559f884e33e2acac5b10fb5563e0648083002d56362668014ab130d9c3ed55858c223faa166c65705995316094839f06294c3618a831306824c32a58c5cd2976472c43f8001296152ee2e6841b0bed529e2d389e30c3a1c828c3d18704d150a614181888b3f05ac09844af8b3e12ba48dce0912354a1e07494ba839f16cc0e751818c4e175a843c03b23011bd6a1486f488f3382423c49a58e92269272bc42f294d10ae027842a99e3054467842cf86820b3a359c6b3210d327e1f08e568463327c08dc571046102fe08d80bea4db08dca624c7b9c5a31ea730d1b124d9315e2db92868c7316c431c424f849e315a301c0e90c05375e1e08e608b4b17046eb44af8b4a12ba609c0e918254c2e2db930a8deb1bd48f147d38fa60fdaaa1cf7d2b063ea26dec7710d9e257c6de40f9818e03e2529c34314a54fe6074823918254dae9078cf8a2fb4dac23d516180ae45f2112c225044e08a45034faba2c2169c13882f2838307049fc8fab037a4002206c4e109be178c206485faa86217c6644ccb8b6605b46a4476399961d8c3b28c849997332c3b58c88aafb47cca16862eaaf320c42ae85112bed529e24394a69c1f10942d68e0eaaef144c2ce41cf815a564c0e786111f4a14f459c524b884e4a2c907924aa95b1bfc0e18bf6a8331b040b988ac9c1f52b40058e0ea82f019401c896b04b222ac3e284f92bfd24162ae8463003f469c00f92b712094ede56593b699d3085410681ea96e32dc467452a58a864a9298bd501262e182a9eec43b0941236e0188027135a4f7446d415d82ba0cda9e7c34f142d1106413882f105246143c98440a73f108c2d883dea61355ac1c34ed193021cec2b64e09856a3b449848e090d9a54aa704ced126124e7c15c8e08a73f06047ca939e9c13543c00a80c7282e16d41e1884303c2085ca0684c9097e38240b18d491a6a347c0f19536a6134c249cb82b9057a11cc97f8692a6130a3c97c84731da2543c02893cf018e505c9848014a79f4f7c0515309a5d6132469a4ed188de031c20981e1002a505c2da84c9097e38240b180a11a9234c4a0c8d349c130144704939d1da11b761aa86928aff109c2c2857f279d0026004943085bb1b7416e9308aae725ec5f5834b181155ae1e08209042a068ca4954d384e23432a68c0551db2170c9ae918b00f24d0207dc0fb096d4a9e00392a6a29f16ac456417b8472001c04e809702f6075c8a753558472001c5c2935529a647aa0cfc239000e07b40f891eb016a067c02494d098e731cc80c4c45851e062203cc23900f20d8462281869feb4a6c18482fb1fe212fc7fa4c458472001c1d695b7245e036c4de407986c204d409981a3078208e403c86ed188a1b7c05983ad22c531166229165075a0bba622c2390782068c0998135053a1bb6003863f10a101e60d181e500f21bb4421838a8ddb0f043a191f30dda54f2177c1a305de0e1a03cc1350266068c1e08239000e3aa48b2898500f24364622827f2a4f47cc9a554f7a1b21282961d2c9261612342eb4137822604da337d52721490e1633783849a1f0bfc9614c69807e343cac94331807e1962060c24d18d20cc40608030a97706ac9055483a11a13047e949a58e720cbc4d2538d818e0a4c1605389a7121372735c20d0436061a6e4ce6b1b920cf28ccc94b252510ae039842b01454606211924aa1af0d949c64fbb8b5e107c032896a9d5720ac710c0ab23021e644468e1501a60e744f44d779aee54ca6f1c8bd26252446309861121ad12c6930869503e619f4787435581ba0b3c32682772ade0ecca2781b30ab626048b381f127e24d6475f94bd08f6104c24c84e1087a52ec9ce876900aa0b0414989111042206442691c709621324889905d1f52466493591e109e22a6a167c2cf154a1db432683b306aa1b94a7b4355859e2a94ab783b30d1a03a40f993f0867f0d547dd8351069e2a82167d56f29060ecca278c9526b23afc27e84ff0b7e378ca63931f15de2a84149826307de0b3cad192bc84ef193406e83b32ace015c1d980dd0ab6458cab9916725fe26042e086152ad655bc074944f1bfe10a42718eab1c4209dc9f88ebe84ef09dc2f4833f0ada0d8a710d16701d208e40c582771c4155ce33f88d326b93aae1d993452ae60ecc16092ff130255bc9f891a11d5555d65088ad5153a4cfc57f556f850a0eccab7864d0ab603748b38fe713021824146827d067a210c9a29573a4c23aaaa50c285058133c609994a09223) (ReplayFast.packedGroup 6 0x1f343d5879b05323b740df8e1d0262033471993c51d8d087601c84270cb1083e16b8d44824f553c9b094251519048620e84d315b9004e146821d044216cc10782990242564c3e687ab0f3608940b5801305ae06fc7368309024d0b5e6dc81cf1b5d049e2d9820f03c206fc69a8ec100c6049c49b4013807e034c7d280131cc636bc69683090b3d05ae22d800482430a6410e8221024201fc0028d791ab605ac95f8d4482d7083c0908cff007216cc002830902d60b5c3d4854508b64ebc6b742d7820e04246ab8d8f1ae50a662358004844b01fc95f80048443087409080050b7201fc14682211b0639c4b0d845b08d6371476589b71dc108862368004843b083c09085eb050a342c8cf81e1041e342c03181211a9600142dc807f048a586c22d846b1b12517c6f493f507aa02b4a32420f886e0012090c0050b72014c03fc2e105020d04107839105ae1d340028429043a138c11081e104c610d403f843308260f0410b83c307d211b424f846f08d6116c24c8219246a08c44d88299000e0f14ada85cf054e20749c88225018a1fe437b80310242048c4998c730d7a14ccab28ac9062a25b404391ca85c30b5c3a68005085208742718433272e3562107c2f705ae1d340028429043a138c219843508260f0439f820f042e127c237846b1d7e07bc97f86cf02760c941408dd903c20b847738d3b199636fa170d40503c2173ca1e91cb0f8a1f343bb879105c213e48d28d290e0a36a2170d405287a1f143bb81e10b9e472c2d78d491a5213ac8d242d7800a0874219843508260f04107816325f206141408e0905ee0b8416093c508d60f04107821703de4bfc14c832505ae3762170c2f7041e001421a821d030a382497c828106c2058c21484330826078412282a70b82478c349869508b61bdc33682990b9e0b5c6fc8de5235216ac1e9918285af07842d78d4919fe34b469f81cf1a690a667738d7f1dba37dc0e78ec6844b08942d585af1bf108960f085cf0bee221c44187cf111a08946d3949719fd08966e789e91bf1040e112956322dd00be04a809b006100562da804104b21f343e4888d0f361f144198f8b05c6255a002c005005e0a6469d8283002a188c7048d7e802b0014081802f053234ec14193eb1bee0054020958d1b7e4f241458e511cde0bec9d687c50f9a1f24419879b111a0b8477382a71c663e2c1718e1c853300bc14c82d70516342c0028015281a560a16bc29905ad0b8615d810285bf16b498142998566040a017c10305660a6400a800527d6040c017808106e2078421285cf00c60f0c6a193a307bd069e2e780f780c61352017c1e100c600ec1e88df7034e03dc15382bb292e38cc77387c50f9a1f2405588331c9e1e6c44680d3024e00ba0d3c2a71f1638ca081c015000a040c0d382ab05be080c15e82ab1baa39bc7138e551ab6011ca1e87c510660b846c784bf1cd10b8671c8367136a117c73142df834e00149f58015076e3a046fb804704b21f140c682df000a00546c78ed727924f5a16fc3051c660d040f08e5105be0c641b3858705c10ede0d38015053207842e7804125590dc600293c084d320146cb41a7856e040e002801507a2078412281a704d23a047738d3b0b6200ec0318371056a0a949c88d7f1c66394405593ab1c4206cc0de877d1b7e040c02a813e86e300549758df684d3069c002801503c2098c1348291002a00140d382690b5a07841e18371281a0d8cac1816307ba342a124cd0b1a3e34141248d2c86e300549fe81e10b9e1aec6214269a7220a0415282b503c20f041e182691abe355c6a983b71ab509a615285ad06e216141348d1a8b0b07841e083c30ab2344468f8d17076f0be41b3831917b50dc60f08d3f0ab239c20d3c2830516005400293eb05320f0406382c1278a069c16b8df71d023b1c1248dbe85af005414c804103c2173c21092ad2b063752124c1bd1f49069e02081e10516069c73882491dcd069e145804103c2069c7408e550493173c95641a787823b6414581a70082078416b85cf04924ab471c42d78e7e1d3436781a703c20f041e193e91bee3b1c7378e51251a343c7d283190dee140461e424983c2173c02083d1048a0b5c6f480ad0c2210841f288af094e209c1ce883110ea0924afb866d1bda144491142d78842343a14cc95b1c12188a134c04103c2384c2ac882b050239547108e26800b0a141468005002a07841e18dd5051e342c13492f9210e108c3c58c4f0eee46142168de5079e212418c93f284d300141478d0b051a375400a83c30c1209a42118aba84d30a3c14692f8800b0a342db8269002a00140f0828f1a3e346c4b087c50f96461440382992b06104ca04860b0bb634a41e783191a2e363c9f38d31098e341214cc0150d76560c0f083c12b1a140c6828d971db2345a134d2eb0029001600a82990b6a011c6c9828d050a0a3c12c87c9111a1f343cd87c510660b5c9e481230722569c2f582a725f2256c13480051a22255c9e982e3844e00ba002c0150b6a011c12c87cd2b061f24446879b0f8a06348c28833000a389c88c80f7005d09a62da804704b21f343cd8e2506e2255c11393d2800b078403183c305f60c6499a82690b06161432d8df505c6004c00289b3011649a455c402fa2d2524470a895713d215143ad802f0f6646da1b8c5b5008e09643e6879b0f8a))) (q (ReplayFast.packedGroup 6 0x2e140d0935485333a4414c4891a02a106c80e47099fea1c22077c007026a05dc1e0406d8472001c10d806d01de554a447c007013602541e046378c6e10847b446378c6e107420d8f648c6f4cf489f457986c21a4a299c15711d6470a289c60523e512b61d786e922b21c82251c031095a273221bc5cb0655048621b828d024110de090849f0b8210dc2aa876f0af2082c8fc44378aaa1dbc2bc823d289e040c3b78555024211bc24f950f26da19342e080070af2126c22d8209041610dc49f938f2a5634e430a8019003a510ca3089150d8a17ac37b92e30bfe183443d89fb0ada0e443278513158214cc2519269157a29ea251cedf094514ce6a688e91672349a289d15116e6144c4c8863716723e649348d270a662aa2289d151111e16cc47485131515223e31e888f11221e6c3e7825920923df2090cb370b82048432680070aaa1dbc367845b13021a9c153957c82434db459b849f0b82185400e801b003234e49d080532a1e242c32685550ede15e424d845b0412082c49f9461268e36cc36391510d761bdc1ae85e906f651e4a97812112222f6c2e785cd217d04868a88c0717b604848e584271499301e8a8891192222f9c5f5c5b3251209625f3d483097a132c7e849118c22184c48884c11fd517a6372870f12fd00164c085e90009048679090891fae04848484bdb9eda40b48a6914b024305b40904b73a23a446c2629004966f126c2e0876f12b9144e83090630a264192579ca4117f63044ad78c0a959309ec5644add89361de2564d44b0145226e7c3889b20e9001600294a69573001496148db800a236a376c0050dd905ee002817a8183001406049fb800a3b424fcc00528d1243e002890e93e300144fc49b7800a364238ac0050e2926d60028d76936700149c449b1800a54ca1c2c00507092576002919692b700149a64957800a38fa4a3c0052925057e002815e91cf0014a9e48e5800a539228fc0050a3d077600281dc91c700149f74779800a1de246fc00511c923760028e9691870014461424f800a093a2d2c0050b49139600284e4918b001462b48c1800a49fa445c00525d9220e002930a90f7001496441d7800a075a429c0052341204e00291d48c4b00143124629800a18a2347c0050d1d20160028e3a8f57001446047a9800a366a3cbc0051b6d1e360028d1c8f0f0014662477d800a27ea3aac00512b91d4e0028946804f00140134751800a239a3a6c00511c51d1e00288de8c3b001430e473f800a2372382c00511891bf6002888a8cf3001433c46f9800a1d5236fc0050ea51af600286f88d070014429465b800a1b7a31fc0050d05188e002863e8adf00142b7456d800a15b22b4c0050ad10dee002837a8447001411145b98c2e140c2748af28b5b43fc25f910288d3157423491d88b3f33b45b9458785f60c247fb4585861240720d4c02924c21a540d484588ab300148ea802926b514ce68189910b66396a27cc005121e0a8a26ac22d2595134ea7092388863006c8c643d584f63aa2044c00527be03cc04443c3894215e42ab813a8783001411c89f0876f00140c4809b1c750ea600e82e913bd0dc600291ae86d30d74a9842f986ca480a172c6f721ad0b8ea898b8285c308e41b442d7800a1ce43a08749071a230a14dc36705fe16cc37f86130752204c40a88330f960a6c0018f92853300149068692844b462c9bd935c8443088420e84151e9d088688f84231ea1080e1128fc90442401c101901308de116c2358f752016073c8074225844a0a6410190130442401c1408ff90b560a0c781846f08523dd40b99009006a53e214cc2211a72401a110c2211e060a0c14c8fc9008e080c80985b127990a661108f0308420a3c808422185324bac1108fc88533404497582851f91092617287c4844b0a148084221850209d47fc85591fb5080e1019011056e3f241108f031b4e1f34416846d1c26401a110c20320220adc7e485af057a3dd401f828b04f609647fc8fdb0f8e22041f69447200d080e14782b708da401c15e8c9f1f9216d41018ff91e0609643e6879104fa421c7ed4217860a0be41838fc4830702540c1420f956e0e8c53e41e183c2083c5ee83a317d5083e1d2839f189507865998b1d07422cda098c3bf10f5047e21888fa819b301c07f40098b9e002203fc095013606aa009c11f2a310016009807f1a720012009c07f000a4e440668dd127420014009846d1bf1004e0988d4b000a01fca878d0b277a36249fa80131bee17040f082450e8e085c2d5846b08b618546f4852d003a0f54056861128c24c3c33b8dec82d702b4308930e826311bc00240cd819a4e44002807f2a1e170400983c12742014c69d94051a0a345c67f85af06063e4c3e6879b026234449e282a7049104c6002807f2a1e34141e080ab1c3a3a6c0d981bf1a3e507c69a40cda722001423580050b8201fc02980cd1b4e1f343cd80392a1e04c46a28db902d636bc10788851b8a0aec6ce4131800a170403f8053019a369c3e6879b0b5e00e41e081311c9a355c0df8e1d1f4a38949e28e4882630014098845b000a170403f80531af2185400e8747042e14b4a3084c51ae504c608383030b5e001403f85c10c2a00740f080630e8e085c49b816b1d8214b4a3084c51d75033601c81e1000a01fca878013048a0f046df8e511afe0c0c08382550f8a) (q (ReplayFast.packedGroup 6 0x182c36486c5051e1894692841d0b4e2314743867d0926561a2a3ce7708be3a942a388650d671f3c3e9464185660a42143d49f2c2108162518e99035a2154213841b1a4a3a1c10282871bc200fc3208ea508be3a343e881b3037e34546d24641850e3784a2b8649090e395c8c785992b261f3443185471cee1a5434b870f0f0d08160d684271a4a2154102886110ca20c43e78ccb1d4a564cb094205835a109c692841b1d0e08142518e9910aa3a942a38e770d66395c320870f0e2e1d42359c8550d663a92320c9791cad08160d684271a4a106c743945700e617ac251841310aa16f422f80070c821fd444293371c5a372c3368204910b1cdc039845f0ee23a34b0188450f3a001c0568e99057639dc74d8da5097a4cac74984a113d63a34b0188450f3a001c0568e990ac615840e18e9b110a3694019932b01de34245b747f58f2e1c4e9fd86ce8c8316f438986410e1626d2251c9c9035a21542518d2508ba1ace32496128947128c6f0845d0c93301c74644a3850a109c74f4405850a3a7a102d6231c8106b620284990d6621540d684a3080a19246d285670ac607e410287270ac2336c536855103e253ac1c88aeb191a570c41087a502da03fa359c49f080919266d2849f0ace158424c8b65037a1cb439381bf0ace158474c8e770e3e338438188b310464a6464644058ace15942b084051972126c65646218a9a069411d81ea880b06b42518da510aa10143108e99037e0d32310c5670ac6188424d8549195d18862028561094606b46d28b5b025e303a202d60d0946159c2b185610c921acc6608cb1139e51cc0d28487080a188423d46b3835a159c2b186b28c9306b42b385630c921ace11d81eb034a251a324c4a31d0e06b4a2c88550ace158c2b08cc11962273ca3981a508ae16f42db85c31d4a3a7c6f096092b25115e3598456894706b42b385630aca15842e084a30fea14c422d8b5717b633046588cb9139e51cc0d284571afa07ac202864897b714c4a2c842917b6126466b4bdb8b8224525abc4a328b2159c2b18565047607ac0d28b57085212749b4937719a92d5e2b38563128f126c65747f5835a11ac2518dbb1fce27b42608ed28fa3580c3e88e0089472154236845b08d6128c1a681bf037a3b8c7618e7f2c0621143e782b31be604bc12e434d8ace15841a6849f09322d92251c4a308d6116c23685671b76371c6d89603107a16ec6858dab08520d3469c85451b1616cc8cd44a3894637fc68344a388d637fc2658d36869b159c2b08b5709362d6a0d6c855069a158c2b2856119da128c3fa8cff090e123c5ed8de1049601542e18947198232e42038405035a045c26d81dd027d251e2bb95c7128d33fe2b385630ac232bc2a48cb097b70d3467684871d1a301c4e4c4711d491fd642a8d0109460d346768cff1d4a37842d98e990246159c0fc87272b26073c3e287cd1d1a218c243919d0a8e272463f8bb71966381c73b83cb157a0a9c40e83310b9e302c71587f906a21fd45ed82d9061d340642a834d19da3a6467f8ea505060a1415982a51a4a3a7c73b8e2b006a16aca564cff869a33b468b803f069a33b474c8d1b2c0621143ce88852c21128e42a834d094633b42178d25085a21546d38de119fe0adc7524cff806a16ac67f44a399da1f144188d0f1d1a34046f0824b00aa170c243849f08ba585466b84550802100c74e84a29a0333b43e288311a1e3a343e4888d0f9a218c3cd8833085e349401a842d0b5e117c22e8ea51d32151c73b82a71c5602ac4f48e1d05ca4992676c4292a1d0d362b385630ac20d34743950f08b611ac24f849919b6335c940931f1db231c46298e4505a6306a2a3c5630ac2070c37f8546869b340c1a68c5710721f3c6768d111d49315e1fd8d0b18ad33b668187d3850a34021a6cd030ace3a7c2e68e0b10721ddc3c987cf10fe347475285ab19da349401a8da71bc209d414093e30bee381c72e834d0fa534766818e9f1c1634466888d1b88be3a3268bc2b71bc1344641a883f2c0533b674f8e0b10721f3c2d5828319d9343e2b3943705ee3a92681c46d2a1e116c21984351a0a20e441a87cf107e580c7648d2f1d9a16ac01a8da72832340c6f54d059c16342c69e48559a1e351c42a8d6508da543c6c2845b082610a42198d711ad636046829604989f1bdc349485590aa343c6a384c9097e35ec6ba93870aa204ea42ac855099235ea42ac8550842108c62748559a2221544188d17097e35d268bcd0f1a8e19f4a138d712c0a11c46c24d119a1e351c0b185650ac2143c25f86bb1aea4e1c2a78692895719dc08784aa9a1f343c2658d7a9a1f13342358d649a17159c2b295fc998b02e405b8cc49a0b586441e4d0385023992680d5931bc10fee2b3856507f533fe1408e5d249609d47034cfb8eee21fca5d4ceda92e3782216c429085a3a7a665c45f2c063a32662ce2b18e7585c7464c579c0e09fc6924c4f9b020a3c6804c4b882e382a621c041187b16c41f24c3b8ace1594032841907e9301e2b394372c1e21125edc03f23ad1d568f7931d047a1dc43aa926690030b54369880096e7195c07286330c6a158471b90af24a600d443491c71016478416693071c3a018c9c18795215a0dda59bc28105812a2e00c80232911293648694ef1c5d264611c8007245e45d2488c2332b7523ae013843a8343) (ReplayFast.packedGroup 6 0x167c6e092e30f5507e62b185610946069622b80d5035a069425f8db4834b069422b81f90a9e15942b0812b025e1a4c61093671561069622b81f908ba21540d68041034a1f442638ebc88af07e433e854f08e2117406a8855050e36c46e38c072bca362a143c4cd0359081606a8855037a070c6dd41f982c2035442a85670ac207e4226845f16ca33742508a6d191a104c10282871b8e06fc77142878ace1584670816116ca035442a81ad00820f843968c3d115e20bc30987cf1ac631c49ba83af0d0a2efcb1682a5267e06f40e189611fa508162b3856102c22d94396872725320e8c40d88930c3507e60b081ad07c21cb4393856108f64a04318864d16fa07e41028cf319421ff438042058e664a7c399872d0e4e158465291df0e0107e6399856114462dd4ae48b4e82c303540b0847103f105860d981ad02c2117426681a581aa21540d680410fa236c20b0c1a5000e126406a81ad07c2158c2b0945908f6122c243844d02c2113c66084e32bb24d9467585b70a1a18dc4478af883f30aec0f841a581aa069422e81ad03f207fe2648dba83f315842b3856319b60354a758aeb025a306a0d2c5630ac2159c66d81a5035a0f842a985510b1614a206ac489050e035409181ad07c21cb40ff81f90e4e1584278867d2436151c2ba8007040a115c23d8531095a0e442eb8703116222cc3da882303920f2c5a745d783fe1c9c2b08b7914f235a465244ad891213c406a81ad07c20a1c33e921b0aea001c10285472bca15842569629231630340258fd91bb616fea9a9582895b122427880d5035a0f8422b847b0aea19f490d8287000e08142a38561095a2df442a81ad00821f4473d445789e2151ca6a42058cfa15440d2847b0b7a08148b384568aeb151c278828701aa06b41f085670ac233842ba858ba9aa11ea2bac561050e159c244872d03fe07e4393855116ca48fc60d40fb8ac2159c33e872d03fe07e439381a529962d9407d8c708a8f122406a81ad07c2153c326847a8a4f1df409a90d889e3035424481ad07c213c4a1f852708f619ec9e344f18912035495b8855035a010425687d1035a035425f8ebc895b12242a78531050e048c39681ff03f21c9c2b084ad03921ec43da881b11621c0c6799279194912b624485510a9e0a1c2b08b7c89130a1c2b18561095a3304244850315f112b62b18561050e128e2b3849919b5122614385610ac61594671938726ce33ac2b38cdb2c860ff42808cc088031e2425542878ace158c2b28287047a126c200938719aa4d9c49d86928803127c143823d080219f490d83c312ca1a4a22ac90f0581100606a82870936048c2a492b72b8e50fc29384010e8247ba1e1c6ab0ea90a1e24f849b050e15dc2ba83c2850f474c14344018e5a159c0ff81f90e4e15945b18cd901f631ba06ac0d508ba474c20092250275100622e80d523a64da21d8d5c711750d368e982250d26499c143d36902750896a279229027503561d882250ac20a1c2b380d518a6158c66d845d08be114c22a89db02c21cc439681ff03f21c9c2018401069a348c60d8b65247e3384256802118e2323459f89c705a655c4730434d8ace0a1c2b0822502c210042b18cdb08a6276c0d68aeb069a008460d8ce1191a1cb426495ac844b158414385670ac6336c22e845308aa276c0b081ad07c20ec4112867d022e14942448aeb069a1aac2fe94f3009610ea244d31d26ca16dc21d817d0c450ec614384a0869b159c27840d582c24c7c2ef85670ac20a1c2b18cdb02c2035441b85231f2e1e1c66f850506b62baa143c287089a4e1a143c48708ba0584112c5630ac21374b1b84df2c861d04109852b19d6141457c41618ac615942b08cd7089a338a07dc39d0b15035622e88431db203542b18565044a006407d816126ea128c1438cb682c3210c33f85670ac2486c9c38523089a32c48e9878d263d03ee24f80d510863b6411280fb0cfe486c9c383b102c248b4168825102461cb42b381ff03f21c9c2b08c1b08a6337453684890042323467083a1247e570c1a6881d026a1fe4575834f061d12262b08567183606b40ff81f919be14146468aeb06a2243409a8821069a1ed4264839f0fbd0ec6421867f1db203ec2df921a81f7158c2b2856126ea128c243849d0a8d035607d81ad07c2117476c867f10860944112801900960ec435686490d2e1ba43b68d870c4a1224aa085d708be0352324c5bd0b6e3ba42128d408763104c33f93411872157c2de8ed501a9089676c867f231608949ae83b100f21a4a07dc45d1db2210c2b185650ac203ec9ba84a30936121c2a3d35f19c5128e2b385630aca20dc66a40fb835a117442a8ed906ca19fc08a825100824e1c7df844d08aa03ec1068623094606cc8b1930704220ec46898c0d084a38d2251c1152a2e04fa07dc8430cfe486c0b08fbf0826088c251813b02fe102407d44a39f7e210c33f921b02c2088c209823b09410a1e243935e840b19f463b41ad90aa06b4102845b08da104ca8782871b62371c6038d391b150a1e23584131a72132c7618df3180e3b8a102c1ad082621542518e99040a3a7c2db827d1c0e151c7469603108a20f43ce85bb07f63a1c2ed82850c16378455c803f0c9238ac1438ea48a8f3a642a386b305763a92359c6b3000e124a359c27d1c0e176c74383fb0d6620e2249c5b70826)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ac0978aaa882f04ac0968b22881b0bdc16043fb80aa170caf283fb027d0506295814112f23a72205c45b092d101eb1b867d29ad1016202842308423db2202d149084e3d9a201d0fd2a0d0cd601c958a85eb036c02d42f18fb24a9453a853714f1094605d801b004600a44879287290106a634a86ad06ba06a4aa540bb88060ae433f83af05e21c7c128871d08f6126405d42518cfe1c7c38b871d0e1e094419a868d080a1d146be83af05ea02ec00e861511c10cd6202867f080e4d042e185b7081607641998335065e0ebc76c82f5081a061c11e8cbc881b3e54148440b8e3a100c15c84070cfe52e438f84b702820ebc17a8029116e11ea203c837075e22f2202c3af271d02ee38f87170cfe0bd4b1c80ba88071c5c33f83af05e21c3c2e084030e8a1a52201c67f075e0bd400e82f10b821c5c03a82511afa156430a869512ee048411f440195222a0c1a88a7c8353182461c40bb805211644cd858f035101d61d980751db2156c2fd4075971a068c03a80bb06b6210c20140bb8176513c0e88ebe817702ec0e8807506c60ba433f84b90aa610f4374944f06822e3414992c5080255d42828a768803145cad484fd24e102ee03a81d1106e0d8a03ac1a3171a10042e185b706aa19fc12882390806045446981350176164431180750521100e1548b84880307449a043fb8d2a074632683b303a10fd600c8023004a1bb49ef42a18432233c1a784e7155d05360a6856a83a31db40e8855b22f507461fa80dd054207441aa81e9111e1782150c0dd07ea1db48dc80e90d161a34150828500aa09dc1aa827507f61cec39093f9000a1b94011925508f50fee1fa82a106aa08e41528055050603740748851247611748af42a181ba0fd4074868d06aa0b0411c8133026a0fec35389810542075437643fb87ea55bc9f843f585020d8406e82c110a60a8c48f9566806300c44004131806204c21f9c03123450f8e0188dde876300c49c1428980620a2214bc0310f7d081e0188206850f00c43c2427f80621ef20ffc031116907e6018887883b31c5c387837a83a3077c38f9458834b548464241618b22277a07dd459047206140f58215111d035603185cf088101be037932a817346ac666854516b502de206840a816b493c4d08ea6816716dc33c85a6806300c4266816101aa07e405980b51a4a00c4141828b051e378472e8e9f0172248a05ac0b30062035401b80b51d3e16dc2ed80fb1bc208143668e5d06120af455c80071d4a38acac087c5016e20c42498c7281f702cc20280b58166109c07d8de10b8602d207dc4271b4e02de059803109823a4c33e816d006e02dc2b385630aca15843e287cd10621e4442c873d0122143c703800b09961aec8ce8e991d1a4f9422586111d4902de059842f085a349405b85c31bc2369c05cc7c5106207fa05bc0b3082610bc69280b583fe00c42608e930cfa05b42b285611082215c5f0850e816702cc06a403182c203540d280311b4a36ac059c5c10852014a018c1a501aa09fc05981d9006202e405b950d02fa05fc15a8ced198a37846928e5d1d1a38ac42280390fc61f3c8f3825506ca0bec76c8e40806303540ec827f07ea03540ec820904fe014411e800707c603ec0188117016a543c23283b081f709fc676827f016a19f490d8403080e1282059c1a504fe03541f98007016603ec0e880271a4503ee0d283f3000e035402880b3056a09fc1f18ced1bc202d423081ff08ea19f490d9387022e0a1c74688311d4a236c01888890b660a5c20380fa816b03540288e9303fe21043bf84ab23163902059c0d5016602e405a89850d06210c59683fb08ee331474984011c810fee2b385630aca15842948cd50936338a1f9c27f07e60fd667680d500a24e746f38e931c8210040ff43f384fe035402881e3273a33b474984bd1d310ec6294961484ff058406a81f988de3a1a0d2c1f904fe0692143c0d500a2001c08b83b1006109fe06a8117050e09fc0ec915487c711cc06a428781aa001c08b805102c202cc0188077099211cc758427f81aa09fc109891a84ff035433e921b000e0144111868326fa26b20d2c0d508e60692102c5b70bb6504a0fcc0d5097e13242398ed282c3058410281f907de18dc13f8d04840b05841f9828707c608121f9c20518960f8e20a827f840a0354239846104fd0a1e1fd827b1c3d08160b081f91d3e106c7058835107e07fa0b0c1f9040a07fc41e85bb02c1081606a846108e6081420a827f84fe20d441f85670ac6581c2be844284ff1324761420581aa11842b385630aca30ec1fd841507ea0fcc00580010af60f944138831088a34bc13f8e1083ff035423a84611d4a581474641f988de03520b0c3fb1c0e05847058c571d3d058620e841b1a4a09fc74f40d582c2117406a41ad8692272a06ac0d5034a06b20b0c0d5035a05840d2c4cd03fd05860b0854902c203540d68855050e36c4b0184bf106236d424d8471104e19f425c8dc7274a50ac0128dc110fa36aa0b0c0d5035a21542b385630ac205840d28b6f03f233041f18417040a11c4a3f855d0dee115c0de8db12336371a22bc5671d06466c73d4205882e15842b181a502c22dbc0d680d507c2081423d82bb2c59105e0d684cd034a158c2b081ad03f2330422e80d507c205845b782052c5a159c66d844f090e279c6d58dbb082e) (ReplayFast.packedGroup 6 0x11c40038133026a128486c8985044626f406c80c329ba01b4293888b02a615ec7a580a50cb611f4ab795d50366058c0198839044209242be883b088e21143ce87cf1c023dfca108fae90773d4c89891211c524e7a41ccc6109f6493a41ac2150426223c11c828d0315204e23581f0901f1eac03d46b38d6649822c7c3990b1d1abe2d991688307054c0c144af8d5e12ba263c769098d0cd60238334875300a41d448018b8253c2249c35b092518a631485a68d0f4d2c0d18687070d09361268faa8ffb1d2446a47f58b6e2ae2125c24b13e11fce1c895368fc703a472547158b6e1c523efc8e718711f6607487f28fa72fec52091b3181d1efe672959a8c07180c2b1c56323c914ee94c83a3186214ea3c4c2d124ad1a7634e81f88eff05b423b4755899a11da396cc89073e2d7a124c24920d641dc7bf906f10760f92124d58304b244a47d7824922410b3e5298a5a823704d43bf811b059e13fc54b8a95154614661d089328237097c02b804b026a1d54396877f0ece046c16781b30682195c3c485190f7e03943de873301fe05cc47e853f16e64cca3dfc4ff1266281a3c4c11b0f121efc9e78a4e8f7f1d9c2b8834101ca0c9c399932101fe182421d817309320fbc7178af08f1313fc56d4519826a1dfc28c80e50f120e843df451984be012c1a081350eaa1cb43bf87670e660e4408d82cf0a321efc07f817311f223f49db853f0fa31e8c92947bf89fe281a28cc25f00960d0409a87550e5a1dfc3b3873302360b3c1d085190f1313fc500451987420e443b380ff02e64edc47a88f30f4614623c2c731249d1dfe3bf825f00960d0402881350eaa1cb43c282cf0f121ef43b480e50e66219c0b98391276e1cc458183a115611ef607282330ed2570c55e88190bd6471c40782908f1308cc3b48789152a2a7455183a1093e126cae18a991cce2a6a3c4c34f0c8e2e223c2c77f026a1d543c2864714211e163aa834f0c8e29223bfc7550efe191c52f477f84be012c09a87550e5a0b3c1a0877f093e08c45d78ad5194a03943ad873302e603fa3bfc7550efe191c5d7477f826a1d543bf864715a91dfe072825f00a2015c02581350eaa1cb41678341003a1dfc399875b0c8e32923bfc22d01ca0d0407f84d51aba2aec3b8823b0aae126c9938c7f102626a430c826322ce56f415d926e8e67195c3cf87a5238e227439982cc8e5b1cb456b84ff0c8e3282396c2cf0e5a0d3c32384ff185d1cb65098b0715661cb43af83a12b86208443786470a322bfa3b2d4c10f6e2acc1a88b048eab04d416786928e67098c14885eb0cd51cc611d855724111cb6119822d15ad1c9e91986b11d411c7638e8c47180a0d1c653471d98b22742376c15524911b36548834f16a50b9670e82e513d118362c4813a891719e49e3442d8e823634461833a871f545c3bc40038c46000c01984992a1d01b60bc817f044500ce2168bf91e2e00d47c0400389361b3400184991f29000e14586230d9a045c0898025000e0e3c23e800300661aec32d806d0922122c2478dff1f0a16548f986852836476423d855d236a1bdc3068447107a20c444088890c7a3ee484a94bb211116560038648871f0fb414586230066001c3668113022e045437682f71f2a196c248848f08e2126c90b87010b2a167c155828f071e23241929125185916563b6859506f51c0632491f28ddb009467882f701451b3631180330d9901be0bb806e8d9b001c86c813d027e05dc44746b38276074474846858b1a1664354954a8c9317fc46244b38cfa12ca311c649193e188c9d091508c93327c311843522a1102e003840b094118fe4338b868c4739f47c0803d1f95186e2e682de8c2f4d64a3686168c2b08cc2eb45fd86f6220c8f945e18d5a385a009d4c7002653ca2ebc75f2c4e26e22c7c1952645162e89e8fb3225e44e40e7907485fb080caae830905fa413a026c04d00aa06222bdc80508a312842288496881743642054575831203a496f804913b115ae33f80bb0d2d05ae01a85ab02d50fee08b867d07f5159e14b87e90595159673591be8ac7025c04e81aa8ac304ec20b84768ab304ec76f84768a8f49b45a28b4e8a57355421d450f83a6076c11144f188b610ea271c04727fd01160228043295d131e3b2875f19e9052e035841d029633e205bc48f016d047608e94ec8973010c1859400895b18fc3a8843a806f00f401b8ef2895702848f244a381ca03fc92d92f285c303bc17044898b663e9223bc48908ee11ac7fd447788ee3dcc239848888ef11dc25184aa88ef400c21084768947108c23bc4ad00820a1423b4489898e3dcc2448ffb008212e42718477a006128c23b44e3850a12e2244c46d0972401427190030b56131c7b984891e0200d415984c71ee6400425c8ff903821bfc5fb82a51fc9138e25c84331a7112e680084b9098e3dcc7e3900108da40140e7845b1ff9128e21284a2898f400423784b989923fea256d5831f8d12ae1478f0089470a0c7804493800e16342cb94d28913401422d846b1ffa40040e782831f8d11de15b82b3056a0a948028ff91ee63f942d88eab187911d667d8e3088cb076471e40b38d8a1894059442d808200ec0238eec882f105c2168a8488b30d4c648445797fa2b3c1a28c4082bb09bc0ae444b9ba647ca222d2c1117d110e104900c888312dca6391a6885b)) (q (ReplayFast.packedGroup 6 0xa14147828d15fe2b5450887bd153902ce15c86470bfe16dc24d80b30a5e572c2ca8007041215aca474595800e04cc36286c925c60484312847a8a5f191c24d83910c1201ec2f585310e3e15242ca864f020614bc2d885b9160e49a454945b98ebe175c1e58afb141e399c57445b195ae2b6c5699191112e4d42297cae715be175c56640eb81d614bc2ff81330b6e3a442aec0e90aaa27ea297c5ff0d9216dc074849b0c510566362828d0b6e0564560451381ca253c488865b103103ae03d85eb15fe144c1188ad501d62a72289c5ff04fa1824362828d0b6e144c0acc5d913520ce4109815910f64b94a40451380f6233a176c5e50b710886a88812b025a2ca20a9c77f0b6102ce36286c9051a46042fe407b850a0a34622828f00f617fc0598007118902ce059815305da01ec2468512816702cc03d8323165a16dc0a982ed04fa17fc7548843051a479400380a505523544a8782b908c2144c2978e0d0936167c2ae8325044230b2059c07b02a60bb42ff828d000e48ec36480b3092e144e250847324cd01ee0a985b705da001c14686712a020a3c03d923b0e2a48a42508461262d0bb62db815305da176c146860b051e0624052851326ce22ec9cc4513851a16dc17681530bb6182c147818904fa3aa44218133014a4794003867d270e2cb4302851305c221ec46482c085db0a34622815305da1bd443e952c8deb054c176827d000e0a342db88831a1a210c37a48838ce21b942b446f585da0a3c099828d247647940a9800725c61c543d5922911490bb6147828d23ca02940a9827d00f63aa437a8743108623241c585ff026616dca50887b05460bb498846f5851a0a3c0c4807b0bfe04cc364950f000e02cc44194a10dea11ea452d21908a225fa0a9c43302a5180685584bf2161054e45c81530c1222940528007051a16dc9d488c302660a3c30089e32682498490c8d3311c6234ca5082ed262225fa469d23b014a255c11e874b18aa147c2d6839f167e13f47b548c3914a029414691e50226235a45cc6090b6e054c38b849912b91a7e34f86c2916b1a444f98324914b0a3413546c38d862294a0e48b3a59e2a92458c23304522892447c65523824a52022c0451f95222678283031e6522168e9895c8feb195c3b0866a8b6322247a0888b1de20104447847108ba3d347a285b1015a18443fa8413093e310c25388af104e06cc37b95788feb223c2388f4d1112222c7788f410b6e17ac4428edb0bb6182c3fa82851e523c4c2668014911f22247a084c91e912226235845b1e9222247a2488b9e8213242398f48911311bc2368ef11e9a073c1428f12910b3d04621882f0f9e0a14ab6487d800e4b8c324865f1216128243cc3af25ed04e671785ab0271071607a81c48e4b22ec0c142e186c23a5430482e08e47055c04d88390fa607520d0c0a50341168e06e8fe68b1f04eca518476879306541a78229073e0524169899707921c8c39285a30b1d2196391872b0cd5218e0ec83b48ef71dec052916090c306ac1c648598b9e0b7a42bc0a525bd215609d89e508ed0b861b0832326ce074474a867d0d1a19246be95a1280e22ec0c4409d814a425a04bc097013a0b82429c0a52c65210611e92dc8fa722ec35e813f022e02da3d4ce0523ca1ea220cc41928a23cea20cc419084a43da099c2bb02651876052890282670a140994575814a08e4917857482670bdc326807b0d9216dc1b8849b05ee193403d86c90d8a187407486050cfa19ec09988dd2c6d04ce17b864d00f61b242ff86c50c3a0a342db80e90c0a0aac8f4827d06720a3c33d89c308da1f4c09980b511ba3b6c11094b3060a505205acabb016a454a3e9c32511ba088405c87d308e243aa41fc41d1dca212241ec5c328dd20ee38f91bf299120e605288d69023081c4084835832e14ea393c0e50e6630aa377c0e5044e4a641d186eb90421ef43d293148cb7471c9c682ca8c8303fc8bc82968afb05fc11f457b814a58c228fcb6b16ee139c5b645138dd61bbc28944639f2a4cac4fc88ca87eb288450143799f6a32721b3c3790a3d0b9e1469498849f0b9c189421f91424c1416541ef814a32020f4c0a5132903ee052821e81f3029407d40df81be03e40f441dd98c615ea0eac029135d074e89390ab034e3d3a0ccc007151506160cc832a826b3f5c7e182031f8a3f3c1b395948267029411c81851322036c0ef40d793324eca052c007026604d406b817903de077486c81d5272a074c0c08361014a571c11c8e19166e093c23593dc83df035c1b0869303a6035c11c864d264e037459b8277278a11ea0e9c3b30af2035a077c7270679035e11c80a503de1a1403c8ed92486149ca1681352b8e001c07791e510a248ec0c591c303a60a441fa80d722ce0a946cf846311721ea422841d383a61b7c320457b980a0e5c5fa45278dbe339c1394447846e08d453042b1aae63d0c1a1835118b507be0f786928493121c23d40efab8e028400380951a4625cc07741ef826604d4ae3800703de028404a94f701dd07be8b281ef2b8e08e48e18cbc83df08e48f283f5031607bc15a81350472001c1d982a5182611746cf41ef814a0a4413b93b108750296ab780a502a7182434940a5906a04d4aea81332b8e08e400384a101ba436411189bd01b2030c05281e5056211ea052c2852b8e20d411c80dd03de) (q (ReplayFast.packedGroup 6 0x96c2a48cc283db07b41c883410586571c5ae8229078a206c449881d0ff21dc4608825b09da330c65d86ab090233442a586e712ca1a34104820b09ba2452240cb5d0ebe151429d9177135607f4a62860f14ce1e844b642c3ab8e0b0c6678c1103da0e441a08b5d025e321c1da8e7304b6207466187f90f120c3a161cccf182207b41c88c5f0682513c5ae812f075e321c63595231ce608a40ca82c3103a2084a8285310ff2213406383150f56048424d825314ce506c23d8cb3087a039c4a184810906505c39786c283db20fc5ae86752b8e3324052823918220d0464391b11036224c4308cd10ab60a2c8f581ec90c3571c66483a1131e13f436c8ccf00f231aa33acae3190e304441f8b5d0cea0374430467587260e84635867519a12186117883f16ba196c93d944f1986334429c85d6907f304441f839f190d20fe0d98c11025e080c09d817f06c2333c349893b0f6713f466442a3a4c21a4c90c82a28ceb01d49a245b599862d7429e86f714ce089c82985d7190d162e2a2929683d7048c0b281ea89a301ec148432982921a8c0fc86750651130e2d580352495119e235907308ce1dec25e907088cf41cc265820281d3134407484670986449a074c0e910c1119e233845b08d6031c074910718be0a042c5446788ce3eca268c0e90b69119e23388a481d303a489380c3096b133410140e98186080c23584cb2271030e0748f5901860ad47d98035112e44f413a90b300c622e489780ad116605cc3d9841308520244896878b0baa20fc3bb883107f244d4afb84d10a2212d23d9c0c30f6622ce44b913d01d23d6406182752166018c45948b981d23d640618897227a09d4859806308b622ce8938173273d225e15b80c381d241d444b80c308da16fc893489781d2225c452c46f224d225e1f084c3aa6a130a3d9c5c52c3503a614180e91bfe449c233c47308cd03a66ff912701d2030a2dac28b220d130eac1907481d303a4233c4c9227103a683a85b51f66525c3e2883101d2119c8978e03097e14449c3913481d30aac86640c39f66048c83a913d0f66225c86680c308b6449cac19535156a03a422e80730202130a44bc123002a116c89347b3ab261f2444687cd0f361f1441885b3007e44bc0e780ad0c220434700943722fe18f4afb8227032e19540e487b32321218614091068093001c02482a910c1168e2ad85a28fdb4d4c0ef46eb81761a4a251c43d0946464cade45f5884e05b42fa462b8c72160c4fb424ba4c2092a2b3ccc91822159c5ae807903a2493c4998cd08acf33241cf894083d7031c07a81eb031e081a0a0c23301ca05021f9c3bf0acd0c6e3af82330796208442687a50caa56bc47f88bf1c5e49a40658635115907fe07281ff07e61fb418d88a08113247c0444257814a53aa12ad42104aa095c01f8fb6894b252c92244338c561cacacd8c7485fb0bf410bc21708ee0c2c180904c855b11b48288471099241520a0c6eb2b8500b6a878057109608e409f918b248617040be817f085210cc17b846f23e61a1444b814109520ab4016414182fe11ac2e08209000e1dec0a0823902fa499c34285c105660a944fd86970b3e0c9433690cb1eae44ec89591391f621294899489788661a1445d8ece90970d84425487d884e49ca425c84b10fa2652441d23b0d7921f643e8057109607a435e487d9096028491d487b8afa1de2425d50f274206220a3c145028e1e0207cc53101ba03e2407c195040d12dea6384b7265248523bfc0411d1d0df620b820284470df41114775876a0c9410142e396f60b8a393c35d29191c5619691be8deb08844548ede8d9b41e45fd46c98276088423b46c5a2e60e84a4246719b5a4ec232dc4ff199103164b980c48c93195432b8bc28c4b18dc8f986f88c1b01ec4af460b80ea1a4a254d56b071500ae30885cd07a616ac43a806507a620c43ba84a9005657da302c737119103de2e7842701ed17f63eb93348bcb02ac95a94908bb349ac42592528b734844a0a45b186a22bba22cc45925a11656a3d8ada8adb4a444dc456b876a0c9455a44dd86f6177c2964497889e125a200c353164229f41a48b1c86a70d4c541834314fd0d4e1a7834516650816942840106a61b32059c107038d01ee2db80b300f6137407482050a5f1a54930867d136501ee29785b7016601ec75f849d110915763b487268a5f02cca9544dd816622e44074339a96a2a920acc2070fd60b320a9ce2d27c222ca059c609051e02cc19c815309ba17fc13e807b051a16dc56081590ad626a219cc07b0d6614bc00386092a1e13742ff827d050a04cc362807b051a16dc3028339027619f456080dd1cea4944160452f800e0a14099807b0b6e21ec15382a90c0a247c4bf867f0c19054e146815289bb001c2ff8609026616dc32484dd0cfa30346be852f0941137614680b3000e19242ff827d0c1204cc36286c900f616dc2f584dd09420dc4297c55d0aaa0ae42ca44dd8c9e197c246849b06721374118923d1576142446740b3800e02cc2b885ff04fa182403d84a10a5e2b5c2b692bb11520e440ac456d8b6e1b142ff80eb0a7e2c1a297c0b30a5e01ec30493b88a5f18240598285051e04cc03d828d0bd614bc27d8a988a5f1d9c32b80e5087e1ccc44a965b238e031c8f0829305820e448b684fb159903ae706856c816701ec07580b30722) (ReplayFast.packedGroup 6 0xe7c540420d83a2139c1068bf112822c9a106c1d109fe0b8453e8aa70a824eea0c1c20d071d05ee7358182812f05ec04b448388ce4772238cd5d14bd117e4fa88b888a30d7447b443381765422216cc5f166d02de39b80b680ef086c03b419f814a067a0eac0a50cb5001e1d98006803b00740ea42ad855a41620b5c24502d500c6351803087db1c2c2f443d5810e563a1dbc41b2961060e0c183b682f706040bd43d18e861c0205bc743085901de03b80b68713534498440138d6e004a18fc361063b0294179c5a30d250bc652483a114f108061698200857b02940c442ab92e61142105cac715060e645544159877e0c7418f815882672d1493684e30a8d0466a618854816b24842b040018c9a1a4c03d8c5f285a04cc08c82ab04160bdc15b82bb000213449d8846d120218dc91d80b48417317ca168771091504ce08c8c5f1f2e16f417b8645100a37ec949820b04361a4c17b8c5f090601eca16890082330adc099953b18be04cc08c802504e64f6c3a785990556193415d92830e6e112c3cb4119822a317c08c82f709a2317c00094871f2904ce17b82bd18be04cc4af85bd26810af60008c5f00f619fca45860e80030bcc62f809b0c961914a0885b500f60af4155845f0ace000422180c5005e3a24aa5400185e6317c15d809b055602541c488430fb201eca0891f308e2117c40783ed0aea19341418631064a03a400090eb16e249644c682f1046610cc3708c2506862e5a000c07b050618c40004389a8220f54179cf9525fa0aec17984710bf50bce7ca82ab05760a0c326869300f6317c8f982f3010218c419283d085e7192c32285b523d20e241c6860f05e6084c39347b9a6b2139465e43459ace1ee41a7834514a122e6233906a857f0a8415f88ce916719ec8e444078d5657642df82130a5a101a452c76d05721c8244bc897093e08fc24c8d9506822294459870d0b4122ce3b6849f0932365421784ad104a008c01280270362153ca1f8453004122963ba86f50a62168244bc42f120514860d8852122f91bc633d86f1092d22460c4802d087509fe1df80e504fd1f7e6ff847a81d71a2c34685a701d61f7c97086368e773a9c161451391d65292271c2331445001639d8004866b195c289404589c60cd402248619e1a505c810441fab0646a44574007800e107a0a9c00702a514be003852e81d7001c075402f800e00ba2b1c0070ac50b8600382e083ab001c0ea4629800e18a206bc00701ad004e00380128c2f001c30b4701800e1c02301c0070c05112e003844a90a3001c97a4005800e00120f7c00703dd0f0600383c0876f001c1db4469800e11a203fc00700fd20fe00395a28357001c0d544b1800e12c2415c0071b9120a600389b2901f001c6844805800e4b3a3f8c00723b11ece00389cc8f43001c63d4795800e238a3c4c0071d591d7e0038d0c89cb001c2724723800e46d2373c0071e1d1a9e00388048ceb001c699465b800e2762328c00713d5187e003861e8043001c010460f800e3eb2080c007020116fe0038e528b6b001c35345a7800e38322cbc0072a8115fe00388508acf001c6cf455b800e35f20f9c00703e512d600389e2892f001c2d34459953a13b45e24415a5a20d3c22c43bba65a167a1c0c5570ac10c661dd880e84db224420a8421204509a62cb840f092d095600386a727f6125a051cdff1569011e2108bde8003112413d8381009603a46ff84b518be00042098ab508423094037807321561b04acc80a3057a210c0b1825504d24392000c5ad0b5e1b0402390ab251655ec43f8001230a09b418b831910864392023c0472af618021c0cdff070112d689484bf226d120e23895ca8893045c025883927390f4601b8dff07a24774101828b01d237fc22484b521fe1b040b789230f96201c13d90ab1b2e439415589248893133489443d1840600dc6ff9122806f11247a7803708da3d6a01bc55b006e120c7ab83fb097a3d5201bc3d1040600dc24192310ab611247a7845b1ea618447798f5700f603a42d58e01054a1e54795883117ee1fc437b89ed1ea9156e2248f4f08b63d4c1e88ef309063d5c0e78f14890711242358f4e8893120c78a84bf099a080c1fd8f54815b02b470081b30c22209c4158831111a1124a4e851128f913268c580a526b9120e03d83e10b7d0f462398f5708de13247a7424f8842560a0c6c3d123ee310a007c4132a1e54d2006c5ab0bd60f84a9a8c4310522204ac1800d1e7e3c5494582751e4900362f583e12a6a058c0c495830b560f7c031800d20620f841fd8600801b09d40c485eb02c60f84a9a95830082310c417879327c6120c2d583df00ba00340078093105222044048827031a0f44091906d0afe1b0495695f90bce09cc32885830b96199c18b835906ae570c457881d10321fe41d8824e890709d482d441f83de0d5220cc41921e643c420f8f32890316bc2d5907686fb484c96c42c382760df20f6c48315c60b0c24081ed09da32ec2a5c07b11f5120e16184812b8e499c2418cd10a9216d2241c2c312161202161cc870586159c24042c385863322240cccf09021ecc608848316ba321c11e8ccf03da001c097835109d611dc65d87232935120e66795c70f651206a6c8ae2858713fc57141ed83da332427e865b199e0d8457141ed990e0b0cae38b5d068207b457192671822)))) (q (q (ReplayFast.packedGroup 6 0x2fec05a8b2100363014001897b0be60544afa8c0282a328fc0a88bfb000625ec00d8c050ec217cc063800101ce04842aa847b087a223a0a8cbfb02a2000caa8415197f605442818aa882a3006c6028a3f016a2c841138c090eb6054432a80e708fa08f434992670ee225bc1b0854917ba1c941e88c010f1a1b5c0cb8323219e2ffa0a8c0b5164228fc602801b01ce300c3b38541267102d605a8aa92b8e13fc60140eb875a58a200dcbfd01d612646028bfb0006054405a849b0035054624d8aa917f6142460140eb97fa03ac5fd897b0a0e126c60140eb89322ff205ad5c70169037e464838a816b02d45fd80eb01be0ae40cf40df9806037c001813989fa25ea06fc0eb016a2fec05282390332300c51f8c090eba079c29880a510a2036c95381510782020406f40eb980602d45fd898b0342025c29883b318121d7496c886b112614c41c887030db20eb45f64097814a03ec6748097013902d6601831f0826029411c89291311006e5c18b21180628fc604933110da22642a187670642109c8db40158e5e2782002c2d92305000e03d826904aa03ac00181d1000a499c00a91f3093e1c2c374870f0242006c9e284610581006e38586e90e1e1b9400d93d508f5006e05a83410dee006a05ad5350585006e022941b16822fbc20182590f92223400d805393ca3b7c6ee80218ed20cd200dcd2b17d645acac240158002000c002876d0e42499c134825501d6074435d849f0242126c00d8787054e011415c847b0bbe46f431b85c7082e00848168fed203a3f5400a8f7880430b7c8e58fca8037000c24d8121093e499c07581d10eda3a544af86f90c4a2aec05a400584d2000c345868d0eda0004002870f00361a1474a86cf0042090415395b52afa116c2d0401b800a1c3c1c8801b09420004001878706c222941d780530852177c23d405384421e1c327834108260744099826904aa03ac001868b09e2101c25994cf00a605345f38af5042e08644f0929d04b604e42d58861091629ca029c21902721162002c01b0942000413480030d161a340e8876d0e421ba48f985bf276a225c002401b8b4e0004001868d0eda006c390878706f616d4153844f2af9006e000825500061a2c346876d0dd247cc0d4801b053e014c1f6429f896a1c3c1ff800584f2001200dc01b09324b4a0d4c26901d6240c8f9868d096a09a413c866103520bb2134c1d102760d841e8825501d6074409d836109a2000c00088bb0eda1c8405d924328f108860e88edf0272088212ac0030eda0acc0008721050247ca075c07b051603aa0d4c0030b7e4ed42d040eb80060004345868d2a96260415c8dff05061a2c346954b0d5a000c74a81d10d7603ac21780a1093e0afc09d80012836133c3aa86c92226442c27383b681d71a34345954b0b6a3a54000800303a203ac933813b1f2a500c2d040eb8942113c3ef4003835203ac0018439051650b20d4c0030e1a1c7c3b681a91c8611ac25641a981d61c7c31381a908e610b20d4c07b285903ae001870d0e361a343b6837b0f0e15a435585b501d6117424c846b2afa10ec92282a509a103ae386876d06f61aac00180eb03a21c7c6ff80a10276080c38f854f2b6a448a001c0eb0e1a1c7c34681d10eda11ac14f85a706f61e1c2b486ab01d206a416182690506000c735825480071aec224847304f6000c300865910b222e2134c7870ad211ac1bd86ab03520b0c2da8903247622ec13441a989c62ad4039953481d706a4345868d01d6156ca7e829f8aaa1282106c087260d082e1a788a883531a2c34680eb0ab6074437b829f0aaa082c27f8503165230bc60d8c0f149206a460188cf17ca0524751420b853e1554386871f0a62074450088f311ea2acc5588a9524a61e8c106820a853f155414f8399073e0744081871f0a62134c1c7c38f15ad134e14f839f04320744345868d01d61c7c27f8503167e32140d484d324fa189c860859710510e3e56a8a07152e23e447e8ac70ece0b8214fc1d10d161a34386871f0a6215541c7829f150623b447789fd151a29ec3e88138853f13fc5a78b3f1f3a288c58a834f03520a7c99f438f951e13fc5ba429f8526134a10bd21f09ce13fc54440eb8d1a1c343b6871f053e1554386876d06f61aac07581d117e2139c59f40eb8d1a1c343b6837b0d561aa42b487870e3e07440758393073e0a7c59e84e709d213b459f8bef071e08f423582090ace144a075c70d0eda0dec35586a90f0e1d1438f868b0d1a074414f94ab1696151c0759429042d03ae386878703a21db43a2868d0e3e0a7c1bd86a90d562d2c2a3846b0ad222ec2b391ff0e1a1db41bd86ab0d5215a43c381d117de03ac312456789d202845f742098412084c10a81870e0a47922a3c55908020e642768ac689c7104c4d88ab489170d0493c8819238e20843d2881d0ff249a4072937f10ce22840df80f706290b863d18572853f1d141bd8dd7053e16d2120c6ab19fa16d2106c13903a200043b684fb041a09041c88bef07260e7c3908977166214c41a188a884830834273813903a21dac11b80010eda0f2c95d881d0a62150426587f90e4202ec92182e1167a090459a413983a21dac11b876d0d7613ec27384ff041a0e3c1e592bb1042207c2a087a5109a22644fe8a89150a1aac24c837b151e2a1c327843f2b3604e445f438f8726) (ReplayFast.packedGroup 6 0x20648e38769077208b44eb89d501a207040438169038a2d845de865701ca4cfc14380af0332184c9c241c5838a03440e0816d08ee080466681e526e60d7e2828cd2838b29ac11680d1038205b40b481c519160804666835f285e3a9a1afca6b03da0d7c5b08ea3196a0fb6100849b19990d7e1008ccd0e6207b43b4835f14d5071653581ed19162434410876918da493c0e28b6107da0ffc1afc2b506bd0ffe53581ed121a20641dc8201199a3e9c93d80f5198e067414343eda49e07b4645876914d60acc1afc141177903461af924f01a2020403383e102c60a0c23b846322a50d7e0b18f9504023334068847711964cac11d81a30add0c661a78c148403080498041c58f6a06540e28318840329ac0f683ff010208041908bbc840315c405c82010a62037407d420187fe02041af8c5107da07b43b38a6b068246ac6458c1500f246c49398c6d249e08021ffc3ff0a62101c8d580a50af60ae4b1f440787fe14c42b8809d01710ffe1ff834129cd0ffe15e81ed0ece29ac11a89d713aa322c95d83910ba60b845de435f87da15c40aa835f07c6322c05c8ea72575062e1af8ea902aa1ab40c592cd00e2012c56443ed89fa334a0d4c767264a21b444c917910d2202c8e38873032e14dc11a83bf0cae039413f82cd23c2596c190938528ce01842e780ab019616ac0d480cc87c708e4052818687834cc4436889922f2150c3ad865501ce4cec70d9475117e47f4065914e876f08f43558532875715e409d4399806a50621bdc4270b9e018c9b585f686cf47a434a4335847e1d320add50f0ef60d04001802d1d221a5c24f891f03e6056c4ef82be865f0a9c7e1424b8cf2092c00195e485371d54033415f865e057a13ecde3106d02f605e80f284bb0eb411f41f18ed621f20dfc13304ae08c20ddcf8d06063dc2086c41525a216c456740b382da02ca083d1132b06419a068c1230eaa05b403340cf83b60222034d06900d22d642c18638814f04cc15e823080d702f4a2440698082397a033c03f051e070201fc1f1038209f4000911520ba236405380d11f5200fc14d8477037a06fc0dd90ff054e432403390db020e0c0c12e87c50f9a1f24418879b111a033c886810d286e45fc034893700d6368a067c45d2221019e0f8827d20ba070446c8001222a029c0688fa900ce443c14d8477037a43fc15390c90c2606fc067920306ca22f2067d10f22221f8441991890f8a097418190db2ab21474288833480cf07c40e0827d20ba23640009115014e03447d4829b08ee06f40da81bb22260424033406981561f143e6883310621e6ca489437019e197422288a080cf0f5c87f82a72192184c82e803f0486396413d9497214e02343e285cf10ea393c339806700d2204214dc1f1038209f482e88d90002445405381b301a23ea41b3829b22210d9e82e88d9000244540688fa906f60a9c8648367221e045c41c953e86cf000488a86132226012c1b3905d11b2090c1eb94970f8a21d433b918b21b50d9e2e7836686f7417446c8001222a03447d4911304f6429c2e790ff20ba00fc02588d70992045c86d910f08ba0bfc33b891922190a6e0e190ff054e432430985451671034615482b9219243fc2308473221a444425c86ff08ee55dcac487db0b3a443c86d83650a22045c6a7868904f6531c25d40a783e209f40538fa908e60ae487f82a92192000488a905d11b2444414d90db08c243fc88a91110dfe417488684b90fb611dc1b28ed8814f07c413e837b22220e6415390ff03e209f400091150dfe417401f88d92226525c06887cd0f961f243cd8815111a034c31d80a70cce49cc1d583a706160bfc1b284771db2436a1ccd05d007e000488a93a721910dee000911520ba1174244910c86cf09ec8534335aa4a443213ec283038107c66ff81c183e23d040e0846d1e9907060f88f4104fa0704789427d83e23d0413e846f1de109f60f88f4108d6116c7a481cf1e8900f60df803d1c3907c60f880011e9907c619a827d07c20fec44581f084fb0f8413e4335897e3d1a13ec7551e8107c678984d11de23d04ac195930f8a20c413e841312424674a7a943b1e8907060e0847708d6132c7a441c188d63d2425e83fb1e8d016623582df00b211dc26581c1215101662e280592a1e0fec152838903e20294016849f027e1a5401484af0e960c9e28f8399073e48dc63241f18276247c3598355093e20fc2dc41c180c600d404085ab08ee07c40e081890bea05b4acf89fd0f1e38842ac933f1bb90b7e23582dd85ba441425e83fb22050b7688284cb08ed0b0e45f946b1f76293214fc65f0c5d09a693387712bb20d9c9a3425b85f6106212ac7a90bb6178c36742418bfe1aa436742219086159205ac49d0169085e30483611121079e856819909ad06a61f182872862051c3eb419981ca06620cfc063019906660ca8191043d060e32b80e50ece08d471794750a860c9a066c613015600d404881c70f161e3c41988751c420b7493240b5835e028411e95c71082060c341401b80360334601401b947e02d45908227180a006c32a80e70ece13f42a0947509fe139c4bd83ef15520c8c5ff4151800625f2066c49f02a230245fd8a3f016a2c841138c05003619540669191113a1e9442688bf083a38ba066cc0502a230243ad8bfb147e02d459082270036039c21380cc82a3)) (q (ReplayFast.packedGroup 6 0xf0a0a2c0031fb201e4630407380e62e22066c90d104221349358611006a51ac52685cd00ca16ac0738819101617945f487ef019a05142cd8ea280e705345248c2f0036243440f88991032202c8e388210f4a08cc1dc8073082625c44ba865701ca219c99f891d114230ac01a80ab0c2616ac2e78063019a067c1438149028e17f20cfc8a100c602ac01a81e6829b2924617801b121a207c44c8769270a2e22039c073185e292400d8769067249ca039cc0f00e630bc524808b15620d841f6897a80e70f841e4801b14922e24617865700e62ac411683f313c217ac0a692aa80e70fcc20983e1038230bc4b889751492058c039897b0ec2006c48688211032207c3d291c7101622645c48657123a4cfc4508c2b270a17c42f6819e87e729241f081c1181e022c558807312f6292461783ed803624341f6881e80e700b403943e1841a303caa8808100ce0f8410683f308ee01cc1ffd3df26550fce040812305350fb644c95c517110f2623b81c1031205b455840738792029400d800307da2924617801b121a206c4498c0f125a306c7ec8c331652445c8f9848701c630a4039953505661ef45c44073809601cc22487f087db292461785eb014a2ca41138d9913c10f26304801b029b08346178a49121a2084426814d078722441f78e2f078505361068a49185e2434410884d029a0f24304852a879330bc52483ef07fa38bc60d43c38932306a1bbcb891492303c617801b0a1a25ec001808b045a219c3cf9179238e207c8f0927705260e447ec919507a24d2a16dc01b185e1da4524822d02c60cec64a88cf06ee1e7c8bc91c7103e49dc1c882db00063f648ca81a3171203948f0873305260984a37838685b71ab49e586090036027c367800318660b6c94c8bf316521f8c8ae43778036292419fc86717110cee10681c0867303945c442db949223c400d42bb935220f4148427d84760e2492642258922198a038c55500e1087e2b1921880a7014ca514121893a18a2038c76f244a01c432687210dc61b944c082db0936127c0018121092e53ec57b41218006157a038c2bb00e209e4001849f00e248a41b1812110f209f2090d22915ed046605d923280e348a4001811900e202ec19c4119a89e0e4424f858f0ab2040c1e2881f113204ec23b856100063774ae2833a80e3127c090811900061eac112876f0e1e1774a27821f067e01c403e89210ac208f4913433f82321dbc38794788677409c4bd42258ede1c3c2ee944f117609ca10fc76f0e1e177408c8273023201c403e80030f5618dc5ef41198ede55a408c80bb0675046635b86b50d5a098c1c8944f04de087c2db85c106ee08941e1811902060cfc3b280e50cae22843f591c70f4a206407f927701023b7c24f88251a322b921e1c225047a56aa12dc25b29990ec617d95831f7643c21bbc21f0b860e4411286ad289e11dc13d8c970232163c2ac87bd1bb9087e35686b10d29086e211911283ff086c38a4199863232ac5308ca703fe328c1e18b53266221b444c886b0f6221a48e385430ece111c4df89bb1766195c07283211c6e0b2c9c280350192184c0cc836505c2087c1c88125003506666538bb30cae0c646558a6103fe328c1e18b53266221a48e38543064226ec4df8e37006a032443688990ece4e1407282cb0c26066431a82cd00c6202c6328b4306ee0ec21e1c1ff1946154406e825709fe2b6218cc1ff1946111c5308ca70a9e0c645a992c70aa6324421e80e724d6213c3d380fd117e031c040809d29790c6665381ff19461d9c00d8319031e06bc7b5835f825e542a18ccca703fe328c530893f251e10f464885410bb107fe0ff8c4f195507fe653849b192229842a481ff087a49ac42787a71922127c644922914c2039c26a8ad883ff193416d81210a9223820acc65701ca0efc0ac81fe84d3031c0db840d05260fca132c08100ce0f841478106841b020414d8067097e0a0c209844920c60204ac18066838b11744c0419d80060c920bdc717136d053e0528d20811f0b34450808e81a319e435c402986c200a2057c15704d22102014c23d0ee2021c120802929361ea4425807b0c6d00a611e95c7013600a456e817a805308f43b88241005202bc3d4884b24ce571c04380d11cd611cc22e94dd051e15aa068d5c7086102be1e181572035021e1008ccd010e2b9c64580af01a225bc62883431829008e00c8023012a15fa068cc8b015e334c1a88c14815f322c53581ed04023334057946b093632d2057c5eb015e322c1008ccd010e2b9cae38b6114d607b40688cd312de23ec24d8c51197e32d40a78ea281a330540f68c8b14d6243440e87f9015e0804666808715ce571c48380d109d632fa068d49b125e020409180672b060c52057cbbd191629ac0f68341121a20648e38201199a021c57395c70cae4cfc450836106b6334c6288ea704ce099405785f11916080466680872b8e2d844eb8a6b13aa07b440c880b10421e944338c2b019a4a82057ccd3191629ac1008ccd2b8e2d84113869e810f021c18c8c8a810f29ac0f68c8b121a207c44c88210f4a1da4043835f06ba31440a48bbd267e02bc1f68cb510ce30ac9c28ea3041902be043835f06ba31440a48a6b03da322c4868819045a0ee45de80e5050e30541008ccd0ee20f240ce8b6119ee331a043ca6b03da322c486881f1132) (q (ReplayFast.packedGroup 6 0x23344688a0702064a649508abd1042206431a8633109a471c40585490936282c07692ef25e610f4058928125aa281416c9370815f00ac50b801b13fa4ae4503402b80e22844001802a8037033c0018a17003602ba067c01b142200ae27e8a14803701c450b800f140e0e8401580d70036033c507853920320d046d08344819f15340388a1726e6313a015c071142e1b6406b8a048037284c06e8a0d01ae28140158a07093e126c5048a0b07e219540738a0f24f6006c310843d08fe213c41180cf0236518a073c5390ada229a06bd42f015f00ac5038933142100ae50380238742003a00dc6210a9a035a007c01b0046127c0074023801e008c4bd8647005602bc3b48193033e04e404580e72b7e570c41087a50c7d039e09c8163033e039c015802312f6064c05783a3164a24b427b840106d2068a09cc00f004625ec0388139047a499c4b781ad07220c941b0844b041208841c541ad801e008c4bd813924ce1524298819f01ce00ac05781932b7e185460c4139833e00ac0578193001e01c4556820f2b7d039e007807101ce126c60f40e7832602bc011897b0056003c0388029156e04e404587690466039cadf84f71b4606b461383ef263e078209cc647001d00ae015819f181500ae0078071015e1da40c982330caa039c015866b113a227c3d2882301fa570c06383910f0a3a9a015c02b1556258c4b3800f00e2305401180af0ed2064c0f395c302723a9a0f3c0e70caa1da411983b91042206440f87a5109a226445f848523fa020c2e686350c664ba42fb86d310fe07e43bb86a107f100ae0078071182a008c4bd8193015e08cc0b195c724ce2c8c753853125321efc41086350f4a21348dd849b0196302c32a80e7117e121445692688047064c0578233001e01c40cf80230a02258c605865501ce079c0b195c716463a9c94c926911fe2bcc41080cb01921e9440b884d117e4a5424293e30f1620c4015853d2a49079e0c9819f0a02302c057865512c6259c01186bb0ed208cc1dc8ae5121a250c4f08a4d292a20642f885ed0c6613ac9c585bb07b61a7443b41a38326305c4958b268047067c35d8193015e003c0388087183e143449684f5156e0ac40118c26827350bc92740af815e04e20cfc49b001d008e1ad823d106e526ca988da10046194404d81ab130902be0078071186e07b40c9819f2b8e2cac94c8b8b10421e944338081015e13a4611419f83da140c55941938326003c32381388327003c00d819f045e058c5258071149e1d6c50d8a1d079620843da89e50276151429d88350b16080c3df8193148e31a42a482b31fa5067e09c8a0106c204e40078a01033e29141db80af051e23ea0cfc00f0272280493385490272003c500896f14761a94ae38a1b00360ee45258071149e1d6c523849b10ba19545214159847a1dc41db83230d561d4a09cc00f026301c434940e181ba095a04bc63303ce1d9c3e187c10f26462404b933b26720384a194097a4a621b48bc8869108e08d4065940f1c3638bc74288be801f003c09c8097026228a204bc1590006025c007819f003608dc8ed8873104604c400091b3121a0e441a08b8f072e2e0403c8a9506922dfc35683a92796214411683910d5a0d041d493cb10a2068c97d82a5053a450408d81df067a186413d824d07d6016a0acc1f7161604c60988097801e13f44bd84fb09fe14fc29881f700062cbc06e8b2f156e025c1004131833e195c0fb800f0002006c11b88a92576497492f91db072221a443791c702b2286c09882c9052608ac0018a4f072e28f406e822d8d0e595a115c341001e25eca61850703de028452041318bd60e44007801b04c6059c098897b0f6e141c7458a4082630a0c1c88341001e006c0cf87670002000c52783970df628f409880dd00f21a6c1608345053a0ea42c9915b00de077a0b3c34103de0a44a618345056a05320acd1db10d2471c43788730cae497c92e87671c6e0c848f088a1006a4c1c1b5836d04fe04c40ac81670d7e0d5c401943083ef003c2a081f712f608b4007822b033e476c0d9801b25764ae41c88003143a261c4c187a3055d08b60fb897b0006003c5c792b9003507de27e800e83cf17b4329947083bb0ff4b21419f8036067c09c800e833f067c559800f03ba4aec29f8003186d07760018c370746077403c8b2a833f13fc00741578a521dec23d407382ae0f8a007c0730682003c558837702e60b6a0a6c59313520a440a3d4d103bd002632b82330ed20f2c3708abd103216ac00481f6801f292461780730682003c4e38b8901ca195c0aa897b003608cc1f18147181e57142f98fef112a2af404091c707222cfc7ec91e525b5051e039800f138e05541a083e3185e2e2432b897b1492006c11980a104d648ec0a3826304de22848e38819112a49dc3fa8391167e3f642f5821f0932006c5248b89185e195c45087eb0f4a30ac063884d183653a421e8e2f07de537421d83e90b21051e13580a102aa124c077944b0e721d240a3829104c20acc30141478bd6181c55e83910c05003e5248c2f028a006c1198769079620844268147181e003c00d8a49046630bc2f58abd1711003e00d8a49046630bc3b48145079620843d2800f01020cfa007c0031866051400d8073068230bc52482bd03122ca400782b30dde2e220a3c073068230bc52486090142) (ReplayFast.packedGroup 6 0xa4ae38bb8805302140148503153900a600b80dd016a00a4001836100f2038407d8bcb18c214c430a4085ab8e005e03580b50046000c0078b7b002e021458895bf09362c4a042c01700d602d411980230006003c5bd9277103e226440d8893104221343d287b500521da409791770a8a0da438386d50da607340e48635019207f4395886501fe109c49c893d25aa0f6a00bc06b016a08cc0118003001e2dec93b881f1132206c44988210f4a1ed40148769129225145dc8b15025e45dc2a287070daa1b4c43291bb024a072431a85ef0192032c0fe87c301fe021400b40b5801e28d40118a2f0052000c16d80b50a06006a05ac77100d61da4ae392251432152409782290e6a28ca014c00317a6008c00180870052140c5514023825602d4075853f004646ca075c0eb00060fa405a40eb800602d409581e905c646cc29f8541163502d6035812b046602d400186090ed203ac1b080a1132a07a4448812307de127c5e98b1507464a642a28d6901d21efc41081fd093219944268485177d03ae0758159893e2a72075c06b025602d4001800f069e04b4276890d103a206c3fc889302b22f4c5e283a104060c3c9a8813b05a22f2c07583c907c20b4c5c94159825601ac007834f121a20743ff87f90f5a13b40968233016a000c30486bb08a206145e48b91074205640a480e9062a1ca40ba821d065506162288771025601ac007834f121a207c44c8821109a20743ff8819025a02d400186090ed20ee447d849d06e216a4a8f87870da205644aa8953172e2f0c32491fd1c5e49ac19481f90ba255320acc00f074256b4101853126e604ea095c49f146a04ac0f484ff003504ae24f8a350006038e1f18a38816b038c05a849f1469038e001839100d61da4ae1881b1126038c09583ad07921b648f8853126e602d4095800f075a0f240f4806b0ed20e44ae1881d0ff22a741a7812d09da3ae45e283e1172504ae24f80b500d61da41c895c3104221340958b9306ba056454e800f069e1b220acc6ad06ba4f2c30480a1132a124c0aa821719da47fc7de83ef1c5e2efa095c0b50006038c1c884130d760c5c095836101422654421836c82572c544a2894900d61da4ae1881f113220843da881d0ffe1eb41198a9d0256162c29d8349029205d406480cb0322020c1ea81850f02221c93487d70359038e05a849f17a502d61c880b5236614fc2a084ff00062a8c0f48b1a816b24240018a3880d701ac5eb8071179e13f40018bd480d701ac54f80b509fe2f3a05ac06b153e140c24f81ec80d701ac5ca86f7016a0f0c5e78eb307d607b205ac06b172a1bdc4b783f280d7056403581e9162e127c1f8406b97aa0d2c37b83c3179e571c58b8fa11036224c40e87ff02b20c5c007806b01c62f3437981af016a2f1c98d82d101bd05660f683eb03da1bdc1b083ed07f21dc411e815907920c5c00783b511be30d20acc3610896499c1b0820902b213a45e343f98dee0fce1f68b1707e34ae45e743ed80f2571c1ca8bce87d714045ea43978be60d4400a4395872e0f245da839516360f0c27d808703d20fa627f8aa2872b28e41ca92d6872f0f241cb83e925662c5a1f4c3c90db20fac1f48b0f073a150c998864310d50fa629f83e887d728b41f1d2b914310e5e1e1839709fe006c0f484fb145d0e5e1e483e317620e5c49943e3879214fc1f183e9872e46ca1f1c53f24a621ac44983c90db2557c4c743e186ba36821e1c4fd07850f6e24d8bb687930f245d184fd173e0f6cae38b0c87b728ac5d083db174a2e641d183c9174613f41f08b9e87b70f245d1807109fa2e7a1e4c3db00062e941e4800e87b701c45d283e3161a0f6c00743e397322e8451583a307c3127c5cd95bf09362e721edd5c70792000c5d243c9973e14645cc43c3812e2f621dbc001250e014416040f981f22ecc1db8b190a8246cc1cf800e876f145c1d4c0a50b45025e04b80f989fa28da04bc4fd012e2ecc28b800f074203e48d9437d9c5e0ea204bc09709fa2c6204bc09725722ec204bd2b9176624d42a18931046a003c1d2850b26c60df431a86d30a0e025c5d385d9075312645d44377a5622eb21b6c3d103d24794464436b805a06221b4c3a30a8a175a1abc02d04ad0cfe0008a6503da3134642802117710ce65628abf257229fa191d549098e27bc65142f1858e4bbc16480e50cae29ba16dca39074228b216cc2f114bd0abe1d7854f2bbd0a765e884eb178903ce24c80f2850f16ac1ef425b891e5452056c25b1241010681f90371ef620bc3ce8041015909fe1ad869884af04c4209824d8b82200493087951979092671688b4845b109c77b422b92d2326c5a8853d1951088601b842701d1005600a86c2843713ec63c41e783ce51aa107c00101d907de27d959082cb14d42848594820b3264277808681c3154407040f581ea0a1c0b281050db506b60c286690b5650e421b85f6830b1cbc3298184804f009c20841a3843607020cfc109038d064e07484251a7243fa09ccf09084a4092076c2490941039e24d8bc081af0c2410140cf90120d6205ec2fd001d01f603e8495017902be22684a080d72f545eb8ba10eb22e52015c49500d5006e00d89fd0056283c0cb8a13140e040c3b480af00e2285c36b923f001d02be0578a108057003c00d89fd0056285c1d280af1422284c4ff86570a22))))) (q (q (q (ReplayFast.packedGroup 6 0x200400189ec8087407c8a490bd00861962023c28b001e011c040833b00de03241828dff05f60264025844901be028c25f90e881bf02643c1811510a1012e0078081067603240258dff0826094c20680cd2b06028a066ced9183a210a037c047086a011c05080cd00de003c0238081067609ec56194c723c6032ca5a8ebe819b01bc02386090d760ae4007808106760bec209827b0196560c8798fa30662427a065d4410f0501be15c804701020cec007807b0612104c13d806f2b061b0480e406fab063ddc80e83311fb9011e9d080cd04a6011c025818102fa09ec03782b908f201fc1478095005e164408086a726521a4c03880a32b06032c03b91168147003c0408067060a0bec872407f8572000c0c083d108f205f4052804b001e0254147859102021a9c0248779064a126c2478469014602e4875406f819a011c0be806f0002094c039807f0582025c06bc04b012a00bc2c88113054501fe1538253019a011c039804b04f6060400091e301ae1a4c26495830dee01fa06bc44903020294025813f0d26132499480711cea032e27d89c680ff003c040806705f63e8c87a8373218501ce147817d030201bc000800323e6062c42180730582025c0be8181014a012c04a802f0d4e3a4408980df189101ce05288c900fe0ed2023c04705720a2c00780c901ad011e1458073019a0a3c00780d705f60c2413d80cb246602d40238ff08197003c06b86eb019101ce13d80cd001e035c06482a7051e3aa418482fb23e6000c22180010196560c13693fb0d0a381403991ef08822322065c0cb1fe20d949c740cd9bfe0ffc13d828b051e003c06b83050612080c0668ae5158609b4a638e052a8a514c23240cd801e0a2c06b83050612080c15c82fb04f60a3c06689a9016a3fc42108aba81af020414d40cd9f2a0a3c145948106ca09eca9d94c70002003c182830904060a9c065958304da1a1470240cb9eee407c0468fe881930c1406b40b584a6161c8e6409788f21152042c3bf01ca190203cc20306064272035c3c528c622c2014c6330c6a099c97440238a86008c1ce801e80471d9c07283bf0a864cc400f8321267221a40ca80cb019203d43d7401f8cae039499983211c6e494c319803510d2471c16682cb00c6480ca5b8090802b0fbc0c14005802a001400f849f174d007e00a80050a02140c2748bb3152e2eac11e83610936047a00bc16d067500560028015002e13f45d94017800a005c0018bb4802f00540028a2d1762005c37b8395075a2c3c9988869108e007c1b08023174e1824050889107de0df2011c4fb0029007e00280230029005e00f8015002e001406386f7072a025c00784ff152e01e4587812f2389007e00a801f000a008e27f8a96803f005400b80970dee00141b0839510ae2c3c0118005001e0ddcb14927508ba007a011c017002a001404b836110ae2c3c5d88a2d266221b444c886b112608d40b186bb1d52003c13d83a5131e00dc43283c1084e2ea424c8ba6802f00145da8015000613f407c4015975e001600b8005002a008c0148b190a1a02d2014c023093e001400b80290a062eea014c0cd0046155c11d802900e2005400b80050f6e01ac0cd8821109a1e9440e87f9045e003c1dc850d177a0f6c47f95af24d622fc31a8084819b005c0028a370a1a28ba042c1eb1f4a0c52014c02300e2003c1718393285e0f2200ac0150047005c002850501990056007839f002e00143db806b033601c400a8a37129a25445ec849b178256fc0f340158a0a0016007801700d600a4042800500e20b8c070802304520052011c00f00d6286401180b5893e2c4200ac085000a01c4171801500e228e4035849b1786127cadf8086802b0214002807105c6003c070806b0ed20d441e3881f1132126c00a8a3107b2127c517401580d61da41a883c7093620843d2881d0ff220641dc8023093e24e449e8bb72b5e22fc161801501690386038801700d628dc58c8bd90636039a002c017000a03365e880f90785001627e800f010a14041a8813300d61da41dc8a35129225145dc8b15121a0e7c40e882110321fe43d2800517a6005424c8bbf248256bc16180b58192032c07a8314802b07f41a8890d1036224c40e87f9073e1da43628015122218cc31a85ed037206d490383150da61452002c6f7010a2c540078501177228d41a8806b000a07ec75180cc800b003c0428b15073e14045dc80a1000a0f241d780370dee0d440358a35128a252409980b5019b12645df40b5921a20843d2881d0ff220641cf83b92b5e3a8c16180c9019603d4030830d0216071a002c6f7001e0d440358a35121a20644058821109a1e940428b15073e14045dc8945129204cc24c8bbf11fe56bc9358e2f117e51ac06686110b9a17c40028374810b021400b95c7016a0ea41e18bd2816b571c007801700d6025c5e88a3500462ee4050885305390216007801700d600a600d8aa100462a6400b851702b1008e1198396802f01ac00b8237005207441ca8079004602148ed88731046003c1d0934f2366006a042c0170a7e008e014801703a20e5403c80230a122a8a014c017000600a4042853f1635021600b85410053005c00180e3002e000c17191b28047005c011802916224ae400182008053008c00b8003010e14fc011801700060e5403c8a990416003a00bc0170046) (ReplayFast.packedGroup 6 0x9e462f800f0026011c008808d00de020c054808f2b263bac1818eee811f1f143bb88490852023a054c013008e3c2c1818f368107004c0238f3c80df003c13c8011011a0a34075804704a64544066801300de196435d8082811b004c0238f231df9020e02585c123c6511403886910f4219ec1099459119101be023804b00260d841ad91eb08d6053c06482a701a2590c65e4011819a09e41468011009601bc21482a718be003c00990c501060c0c0b690fb214604240464083808e094c8a880131fee3de4814902d1fc6408c0558677021e16cc5f1406f808e094c8a8800f0b5e03dca1e87c50f9a1f1c3bb879111023adc21480131fbe0c0c8504011854e01bc008828d016101be0088279019a07b4023825322a20e440258341001e004c12180f7287a06ec3e287cd0f2200141df806f238e1fa440c9463159a296c0b6817102d203940418fe101520a5a008c28d019a07b41c8804b001e004c023825302c60d841ad91eb08d6053c064813313261d8c0028657002240ac4c6885b075e2af461f8c83168e203462e40118cae0d0412185af01ee516c4b592a90022320c5a381a919090336066828d01ce03d403885c101a503d6209800f2a1e03ac20d808f00961704a2284a1091a22cc3c340e7801e0a34209950f019a03ac009804706c20d6c8f5846b063e032415380e681d7004c02381f481cf003c209950f0836023c068c5c118be128422d848d01a21dcc34740d18e1e1c5c0ec829f09ca1d4406840cd819a104c14682a7084e02c612980132a1e003c862804722a2012c2e0845b211602c403880d38936034c070c6cb06e1034e2e08884816302c462f8253288a1284001847d277e228c42283650f3a1f3c1da82590366034c4ee40cd8826543c025828d0026011c8f5846b063e0324153804704a645442098c5f001e004c21390c52056128422d847d21164efc42287cf04b216cc81684c5229903260388605244902e60098047006e0c2c17f8efe811f004c0238f0706063cd2046c04704a6454462f800f0026018c0d3873d1a9243143c585811c9e2772009c67f002605447624077876a4dd42cf407580ae102a037c657011d007e9a0800328dd004e00988430026007c1ae835b0119004e03b801f051a09e403a801f234e004c007806f2246080a03ac013001e01dc00f828d04f2317c1a0804704a60d748ab869300ea02e4037c30b2b0601ba05cc053040501de00f867f0172011c00f828d001e004ca9a8253061618dc62f84050826506c02282590f8a20c406491a70b4201dc22e91bf08e615dc49388c70272405a064c01f008e104c1ae915701831a4c03893588173210c13f835d011901be0238fdd203a069c782405f808e074a00fc05f000a004c00f8843008e004c0f7800104a601eca0d801f09a203745fc82590f8e22043e588150f9a1e4416082931db20d941318123001e06cc168826f0666033408d860b038201bc08386bb0c1a1b3c2fc91cb04621d5c32b808f0b961f9c8e382890ff2206444a830f079a57bc1d3405f8172210c03d80b904a6011c148805f0dda04ea02fc0b904c60c5c08a8005027645540b1813304a60004a0d8ed906ca003c09183bf00260b440238bf90582096414987cb0f8e205444080c1060a0704037810712d6516c008805f00c20b1c3f591c70f4a081c40c80c90d26398437b83a7036e550a064c2430d7605142fc91cb0ece1f44b2c85830fca14fc59c406f80de0702060c2532836011c5fc82590f8e22043e58807006e03a4a9a896b00be0b1c3f391c70ff2206418786c12bf249dc1ac40b98026007e00780c908ee0c2c3aa90fe8027004c00f88428147565c287401f803e0d741ad8013011b182c09d401f803e1baa037c4270345007e03d801e8087432488a808d1f51007e00986bb001e000408a812307220b4402382530522098c76c884304220d9418b860d057200141d6801f082604ec0b1958304a6506c0238bf904b21f1c44087cb100e1f343c887c5106601bca2d896b0016010c2fc8657011e00243f3835929fd010e8a4926521a9007e12980012836000c021813b2b06058c05c8087008e2fe412c87c510661aec00f806f9dea01bc7b3401f83da516c004801f1909010e12980470522506c5fc82590f8a20c441984050c6e249c021919d1c2a231c9758f2e802702ec0098692808710144938e152a05004e0098279054e0a3433f8e23008e1aec1ae86cb2a764e3c8d38e7924fa00941b28787240226c431b95830572094c0238045283609643e288330c6e038c0218e1521a2434c796847521a9004e15c80bb0d26094c02384d100f6004c711805b031219fc1c880df014601f606f843b0bce491c23d91ff00fa49f46d0825d0181037e2a58b1e8147104cac1807b008e094c268843b0bce491c007827300f6104c07082530d76011c02291cb0b92160ca0d82590f8e22042fc818901be006c0538531285a47cc268843b07de1f2444682630e8a00143ab87bd0fca039431e8ad52aaa12649154013854e19fca5c80bb07221a4c129804709a2016c03d81890cfe004c051804701cd028e0f6804704a62b34051801a81cf560c06f40c5959a4aec57040138c6e4a4c8ce88fb24fa031400940e3808e3edc77a81a71f2103861298585020d037e8e881c102de3c12051c7bd000901be70a8f2c8097)) (q (ReplayFast.packedGroup 6 0x127c03b86bb0022011442c84cd1f81017e0088090804b007c13c802500e2017c11f800300e210ec14080770cfe07fc12880a9015b2564a2440a98446230202fc01122ae00f4012801f050209e4209800f085a017c048d1a72535017e00891eb00e20114a0d905721f2486400993c5167e0f9423d804109fa2162012c03d003e10ec023842d00be127c11f809106ba00941c1938e812307fc9f083630ee6567427c91ad02bd017e008803d003e0a0400790f920ae011c13c805e80ef0d8c031d3131d7d017e0088341008a104c34986bb00a621647e0403d803e10ec13c803d000602ec02f83632626000c054405f854e0044001915724c247ac05d82812bc656744318681253500f600f83b5008e017c01e83b524ae127ca3f403d876a007c023803d00bf0dfc012835d0d25009633f83632a7649f43c38025240100f602383b524ae00441408341093e00f2023c9030d2500f62cf8062805710ec015847a803f0044140807708ce00f413c8047003e000c02f8362803f170400f83250d2625e474892570d960484391404780960244001804706c502a60388ebe81230044233804b064a4dd421480b1093e167a03bc03d050209e4153846b0852012c058807700061c5c24c80ac80ef012c2e08091015201da058c0111e3a40ec7e9908d02964212054c5c1093a1dc41b840918f42084c05440638dea3f4a01ec011001e012c2e091eb12060a0401e8467049201c49a0926124321e54193403d809617048f5890302c60a0413c841305720a9c8f1806301521c5c8a8804b082610a4056847d007a0242056c5c112b902460088efb09823c6a01ec011206a02443c5878f0eee1e64a1a90851f9a411c01e8f82815347b41da40638022454478f8fd5207a412c7c3908f048a018c05583d7033d02364ac94de81132c0c1d28a8c80bf012c349804780e24f42021c0111e3e226c0458a26807307b450f8021168d004e2418011801e004401c805f0026011c129807b09a2023408382fb2b0643ca01cc05f0022003c02180010072011c01b8305038100e61298013017a011c2f582910b5e00e46d387c50f9a1f1c3bb879111023adc04482ff05f644042d6894b1659022601c8253008e17ac1488da70f8a1ddc3e687910b5e1f1c4408eb70f96201c0468005002602f404483050d8205ccafc90ef21ce516c333814127620c5c1ac40898026437486d894b097e2cb486f404384a6004402385eb052216bc02f800f00260ae45fc943d0f9a20b4046804303820bec1f28f328087003c008805f0bd6094c0238291011a000415c8bf9287a1f2444687cd105a1e6c15385af01120bec0238bf904a621c4aa190c900860b9488a4089801e004402f85eb04a6011c148808d05722fe400980890d7622ac8e585c7015210ec923894b104902a6009919925d643c2044c00f0022017c2f58253008e0a4404682b917f250f43e6882d0b5e004c04480a302ba3e5c13891ff001e17ac046801315ca46640b183b081474ec421d8bde811b004c02382530826466405640899d5e436a02fc011001e004c03d805f011203a418282ff21c10226007801300f6004402f80890169017e1298011008e01ec148805f04a6004c2e080bd00ae01ec04682530026170405e80470d26157c9308007027622ec33a827280bf00440078013008e017c0e082fb061217040258f371dfe015c0ad91e3097a3ce202fc05f0113015c1298011008e01ec14885c101120236001802d0d0a3a449ef891f03e6058413940898026011c349897d0e2e001c3fe867880bf094c008804700f60a446d387c711021f343c887c50eee00e42d7800f01123adc02f408985f60c0c23b405f8026003c02f84292331017e0098ff306124372008c279051a003c00980470022017c15c801104f20a340078013008e022402fc05f006e0bfc799824f1e75017e007801300be03a417f92eb21e5017e21381a725d6003c009805f05fe427a044c01104f20a3462f80470112023c04680a32b063d940238c5f011202345fc82532836003c009824304b2560c3e280e31e663d9c7938f630662073c35d8f5f01623d7425e8f61270e2cb429285230d26136438b84dc81470a3413c80110112023c0548c5f011202340238bf904a6506c00780130486096497587c501c643cc85d91472292018c6a481cf02c602c489f80b9165a4e7409d84db014502e68a283d7021e393c15390d4816346143bb83d31d6a0fdc1e785d52b520b549e140a9851a09e40088089011e317c0469583051a317c00882790112023c04681a7001e038c1a6827918be42f404790b90026427c14682532836011c5fc82590f9222343e6879b0f8a20cc25e90b7270e06fc05482a7213102a670a86af22d6387436c836f0cce48fa046c413008e023431b408f83ca1c7c1d5408d869a03b2044c00f01120234ac1800f011a1084075408d8026011c4444089801e004c04480f725d65152044c01325d63ffa008c46f002101be27384fd1e2100461468279002201bc2e08c5f0026094c044813b0d66247c2c4897e8113317c009825306c205fc052807992fa49844ad84310cf608541c5897e80df003c00990ed0172109c0d3801300de0c2c0e5406f802601e2008c0112a1e015c03780838276076c24c808880df004402b950f02fe029435e88bb086203ca008c0cd0096) (q (ReplayFast.packedGroup 6 0x4ec43a287570d5a037c053800507de0e44209816303120af40aa8123261a1fec3fc884d103a4af41e58499191a269c52e8c8f19262d244d1802280430064349849f000a0dac010805701050086214852b06d60044474801b072208643de8af4803f00440e0906720be11d48314017802e11da00ec01108ee1304831401985160a04008801f003200ac00e800f080600840e880250b820112012c0110066100a010c011003e100c00e82770d25007e140801f004200640158025008614c41a0835d067e22a40fb4043801e007c0158019004200740e88087004a010c06e820f22ce576417640438022119c020c3a103ee3212012c0210c8e0072010c01f0056030200cc025003a007c010802b00220a042018f19008211ac00c4041923e4f7cb0d80570ef64b842c686e7081d006600882b905023c6420181d128b21b2c2e092d312f23a4402580190f12103a012c041003e00740108281072200ac00782b9054e010c2989251018a11ac09682790049010e1d681d10086011c48f847b015e22dc14c404785ea128407680d90c2d010ea8794590d8e012c27082ec808300743238020806711ac9b9402b86c20c7400e4021803a0ecc349401d85020104023801d003e003c1a0806306ba0014008840308d60044028802b0806000c22f8a1d064a00cc93a822b0dfe11bc010952916aa08b402140638082011c001801d003e1cea028c0112a1e100a020c01d02760104023805106ba0a0400183b5054e018c6e192630b3e00ca031c01100c6100a028c2810082011c00f8071076a0a9c008877100e2100c78c92d312f23a44798804b0b820064378867f1b9a4fdc4d84047803a007c060404180220a0400e801f00821aec20b8fd71faa000c0088417050207b42d582b9076a021c7b78365065e18cc90187dd110209e42fb85cf1f8100c60f6962b052a006c0948a1e805300440f68657077a1d6c3668acd133a30fc4cf8fd71faa3f040a4803100510106008801f050200741b18279062e105c77d8fd71faa3f04a1885ab0faa223434986f713d20cba00ec011003e01040bc817f003a0d5c201863700aa1f4a00ec36105020d0400f81ed001e0074020804702661a4c3b1817f02c609e4002803900a2506c0358b3b073e296c4ce899f190a1504170406b802200dc45c83dd20610146008846700ae256c59d84c929c5010600e801f001e010402880110502100a028c28100220d0400f800f003a01048f58279000a00e4028806b0552482c59d848280d704bc01240518022007c7538482808301041b082568083004469c8467120e000c01e824c803b0d8400f804102f210c415c806b02621a4c1d78cbd00da137c98e801d270e14843a091e300a101b60bf820f0e321c443a8825b0d7a0abc036406b803e01040bf817900ae256c264813f042a01ac65e87d3003901ae23580c880830d8400880410502100c0208281003e004478c86930b824b4c38b870f0abe498427292a280c724141dd803280830d8402091e3002209e414082b9004a132c266907e80a302bc296404780e215e2020c361003e010434985c10e2e1c3c93087b8808301c411e884b0d2500f6038823d1d4e212c12b403380223c7421390928057004479084272129007e145801f01ba0a0413c801f00820144031802b06ba210a015c0110082003c00f802b00c64f7c13c805103a225e48ff843b09324f64091841300661aec24f83ef068201ac9a3807908ba011c01e4079802208c48b38391062a1fec3fc8005109a207495e83c500ef48ac646406b8d963a4400f84db0cfa045c9c3861f023a502c0ab951f0e7d018e209804104f2009400f80510d76506c26680111e2e42041bd903280a300ac1b182f327be157c305931323fd011e25f908f10b240e2022c01128de119c2c492108083126400f849f005601040e883e701c101061b18429263e3afa015c1a103d2478c04e402787420e4c52c40258022506c8a88efb1f823f5c7ea8f6f1f960354621401f803e0094028849f093221ea012c01f008a011c01280710afa00ac09d8115134a10ec1ad9381234e16648f7842d017e009c036402b803e04ec00f802500e215f4022802b008e09e40bc842d08ba243c008800308260a04a0d803324c2058c038897f218200f41f2804107ba12fc78d402b803e04ec031801f008e01140bc817f06b610b401588e480c7011c022842d093218b423d4047803e015c2648281008a007c09d817f005a01e2022c01f0276007c0478011008a10ec01280710722007c091800f068210c402381130e2e0c543fd87f9109a20740358063075e06c2031c36124c2063c1ad83ef072206bc0cc9539000a567495e8863136e1a040ee8c8d06be2d22023c045003e00ac0364045803e04ec1ad801f005a05e43bd8057004a01c42be842909be1af42af9261044a05ea01ec0111e2e420484190331f0241f4828907b07ae19dc087816a804f256401340258756007e13c803d004a011c0388003003e0d8c031807100060d8c15480a8803f011c0129157003e0aa4219401f808e009401e801f0502003c154801121f21bdc022841308c204d420f801306020ab2023c025007a0a0400f8279001e011c03b849f047e02b41ae91bf011a54ea056c23f08760d8c3b9832d0dfa4f84ace80ad070902a69bc93d080ef0044209905721f2) (ReplayFast.packedGroup 6 0x1dd41fa80c51dbe0d0c19c4021802a0bdc00380030032002c01083d1013e015c09184490276014c48f8e91099204f4aad897f015a078c059405780420bdc00c801504f6001c05e8057088202fa02bc0032b49014e21a8021802a0bdc00380030032002c209800505220084029891f12f24f7c1398dbd0d5a058402b80db023610ec160833b0132027404183ef052601a47079561267e126403b40538042002c09d4033813201bc2d5801e8043003c17b8007003202f433f8291002a000c00583d1016a004c0068acb26963b1421d924705ea30749d8400da6ae0e841cf8a92801700540b186bb05ee104c00c800707a207a4010802d00160a0c15a82a523ca0e3413a819d004a00dc074800d0b9e00cc902920f210d00ce89484c31f5d003685a90ab001a3e3a005c015004200b417b8019000650b40f483d1000e028400284ab042e134424f800b07de4ec413180a724861d1476c8757071a0aa41498033093255847ec82f10fd621bc2b9853f0a822da2010c2f7003209aa00ac2f70032008436e805305ee003c010808904be006413a8261056a0a94561882b050600143b282052aae031c580849909e2005408640c780e2054a044c05304ea0bdc01080190112531c6ac408980a609d412f8261054a0ad417b800f0042001c00c8499093e02248fa94df0669022624f82830382104c23b8017018a0c0404480c70866438c84d90e1243a436a063c49f085214bc75f4089864a02249ab944d15f9031614181c101d200947d380592211014e17b800f0042040c003801900a6020421a820d1586555c3b2800504f603948b886570f3e471c1658293018a232c3c19328818b0bf449280be80a70bdc00780210206001c00c8291000a098c0299557040a1d940728657059a1fac8e3886f0f4a225407e80ff018e0b041498499093e043458095610ece15cc21f839903861202029c2f70032001c010813b00a611da008c0111e3101a600880688187004498640c18022100a05fc011253502e60088d60816b004447440b380224fb2058c011299902be00894b2815b004491040a980223f2a051c01120bd0276008905c81330044833409180224192047c011062502360088fd6810700447be407d8022416a03cc0111e2501be008906880db0044820406b80220c52031c011205d0186008903080b700447ea405180220c42026c01120d9010e00890768077004445c402b82e600da010c021000e00642ba802b05060a940c491e504ea0014007803b008601149b780472a363dac6774047801e0d1c1a88f8919dd01160078c67068e0782021c71d14aa003c0c481230826030c01b869300e2271c3b386c1001233bc18c8378807748cc16b944a805700ac00380190aea00840b184132836028413584ab052210ec00280a3062e1bb402180c7055200ec022936f093219c2022c00f0646319c1928a1d1fb20d44a2680e5169a4ce201dc011018600dc45c9077208600ec360851b058a20bc049855d019d010e00780a108260a4405186ed08760fbc002826b0aea10341499561006612640218c91073e2d9a021c35109fa3232019c011018622e483b800d1efd00ae00380190aea00840158283009a17140c482750ef653443499261246601c4218883f18a900261a180088057001c00c857504d6015c34984c924c2087c218846f12fd00960e080e9221243fc33782868043003c00c8007041a07bc0c4802100160a94130825f056a009424f843107122cfc258806e80170044106843b000a07040b1841320b6419c8348291283641749d88b090126384c31583df0dda039441786570cce002c03080a70e661e7407e826925cd00860b18019000e08340f7818900420984152877b001e10a4235964305ba1a4c1b38071064d00860088019000e416c008906708de0082012cfa701d2442400690fe80433df4008820d038200d4214845b08d6417c830906526323a12003c00700320834141808107220ae4010800307a209ec050809f000a00ac09b80cb24a223244d49373004a00ca015c019000e08340108005014209ec15c828301020e4421a802b006600444d4867f050612dc94d403384620d1456088cf01ca1d9c85781410a62126423d84a308ad00ae00c80070572008400784350506257c2a5802b075a18849c795b50e1100ae0088007003200844af8435013e02641e8800305060ed40d58091119100962158d55057e0832010c0070032083413d80a1154a531c05081311d7d001e1598021075e006400382a7057201c4001802500562a946d08ebe8057004437b8413038241a48208f7d048e184c0558035115e4174214813b0022070482f806507a63df401a8477016602ec82640258032008400183af000e0a9c15c86f70826058c0c48291004a00ac21d92470146179c6d0882480570a440c4800301761c5c3fe85a4804b004420981c120d241047be82470c2600d405588af20ba10a402b877b20be132483183d300ca413408781c680430acc00c802108760a4492385e727620094015813b075a36848ff402b8022009400c8693285a0f4415c8021052210ec9d887450eae037c053800507de0e4420988e900b6006c24c84a50ce219fc1d6807d0a6200ac3de88fd15aa2b6c47c8023150500ae00d80e515da536c57f402580220064349942d07a2003c01082910876)))) (q (q (ReplayFast.packedGroup 6 0xed200bc07d01221bfc03740118016001c00c807b0022002c00a801300e20064003802104f601ec04080170b82054a010c07b0c1a4e840164019802600540058007001e0084040828f002e02e400c8ac30936102200cc7710e25004e00a800700264d62008c291005e0042009c013000a005400580070032000c014808700560104007402b80fa00ac01c40298026002c00380308033004c00a80050016001c1c882b9003200cc55d803900f2020c05a803500f61aec14893b12a1e00a2019c07b005b0a449d8801080330e440098015046200140058007006207b400c80130016001c00a80050722003c0188039016a048c1e886bb046200041488003005a0b448cc86191f2e084c0888b2d119200cc08d813c807307b450487bd159900c603d829100220304017c04b1bdd00a60588abb013a026430d80a2803317ac1738abd09e5004e00a800b000e0204147827b0032004c007802900fa005cabf83a1073e35b41aa812680532b0ca6391fa802700640038015295209ec1478f950016000c007802f017a004c014953b120e1ab43f68592805f001c1ff40298102005c05e80132a760c1c2f0805b009e10840544019801e0054003801926b1009656194c71d7d006600a800708c60ae413d8f9500161aec3118019004a0eb40148abb290226a2014c27b0102019c132885900c5009600c86bb002a001c231839104f60a3c1188001000a002c0018087004a2aec01484770062217a012d4c705d9006613d8007002a0a3c7ca80810016005c00c83ad290226a427d88ce8033002c0038015051e000c040801708c60a9c13d8f95000a0ed400c86ad279626a417594c7297e485405f40199582233c1a2953b0a124abc19040158032002c01280150ee208f4306824123ca1b7c2684015804a001c00a81ed000a195c00c800f0002058c30e8903024600bc0018087120e00dc021803b0c6a024c1ef83dd1142017403280610fce01346f793b10ff2179c97095db018500be00c80030722009400c89030246002c05391e50c3a0f440028015001e001c46482d1005b07b432b84d1011e098c3fb87f9238e2074450927714b5009600a8019001e002c003827b013600b4754802500e208f493395c7030e0f4473589071076004a012c02d002a0064007800b000e000c0128575120e004a012c02d001639ac221801900060f4413d8ea9004a4d9c3be91a711910096003800b003209ec754828f000600b422193a1285a0f4404d8025005e0aac0ea402f80be2322012c00700160064147800312f2391a00ac0190016001c00a8771047a152c12a884b01720a3c0574015800a0064003800f0002002c012808104f60a3c04d8ea90006005c01680150aea004c05e8133028a28740f083070cfe45c41a1808d24fa45e408286ff10da4b6200ac00b1cd6110c00c800705720a9c01782390e8e07543be81d7109600548af402f8032002c22180031d520f4446491a7000e4e8405f402d8032001c03f8072804b0064481802d004301ec0604019826200bc0038039051e003c000800b012a001413d803f004200942ba890716761cb4374804500920062010c03f000e00bc0028763007209ec040800f00160e44010829b008b2f7c1a894c7034900fe0028039012a00bc003828f001e0004005817d02ee029401f8025012e241c59d80d7076d00fe0528133007205dc091802f000e1d8c04d827b000a02541478081001e0004005839105720a9c01091e32a1e1124a0d803f00ce550c035806d0efe37f43fd403f814a2f7c77c8351016e04643d99044805f00e4147808100160014017803f00e208f4ae384431cd6005c0c38985008a050c38e8a550562195c072875b028233bc1138fef010a06640cb8c9c807f00bc01c8007051e0204007800b002e00fc009830700b610849d080a8807f002c01c8081000e0a3c00b827b000a003c15c803f008e13ec4e94047a68648ca01fc081002e000405c9143007e14c4076403f93a61c741908a54805f04c4052803902ee05f404d827b000a0254003828f0102003c000800b00a2014c04b802f01ae1644089803f070e005c023821a80a700140058391007d01460bb83372896566407782e90e9201d405c403f802e274c38e8a550ece141c0728141215e15045a9403980f600e40058007007e0304008877b1bde0a4201fc00b052200fc038823d0dda38f4293403f800e07b4002865700160a44131800f007247940528123007e00944838b3b0fe61cb490582d105260b243f387f900a23be41a88c7c807f00e4003800b05220294349855f117602ec1398f97197900e60058188804b1d8c074807d0d8200860f68c89028229a200cc0050016001c23b8083037a00e200bc099084200fa00ad1cf0171002e62f828d0031001e03d800b002a0bdc00c800300420a0c00b8055000e4f7c342891f2bca12bc8ff40078042005c00a82f70032003c13a83fb07a2001c001800b29a24d2425489a9093e51dc150921105bd005e00a82f70016008415a82a5001e014c02b800703be0a0c001801907a250b49a585c31d2220f4125861f0c321dc413a82a10826005c565802480af014c01082a5002a0bdc00380032bca19f48f4832522461dd2029c00f00420a9415a801505ee001c005881304ea0a0c00380030032104ca1695e504960aec8f48771064a) (q (ReplayFast.packedGroup 5 0xc94a268017002a08f4098949b007a1dc412a8636802b04cc00a8fd8802f0d441a1951d1d52078200ac7bb143a2d3400a83a5195227044e282e0802b2d4448b891305c1004614282831a7254d2006c0010016001c0068011002a0d542b04015800e002c00082b3001e00340088261050a09d415282b5056e0054927890704fa08c400b4015810e0a0c0e081ed1f4e03a488490c7214a005402c85f10c66091c2e786bb21fe06343368690802f001c0f680870eb60014000800f054a0acc92783a1289a32144cf8a5b133a14d41704015850607047d380e92212429402c803510b243fa008cabb15ca000c00d400d80020a1400782a5056a0acc141800b000e005403880110382004c00b808b001a09f4565401780e2287413e802714c60e6c52b4011802a01c4008800104c209d40058152802b00440008285001e0acc0058007003a004c00a83552afe0e7c093401580020a0c005801d0382004400a801715a10076008800104ea003c00580248023000412f8285001e0a9415a82b30506002c00380030022152c00d801d0382004c00f808b004213b4538401f801a007c565402187360e8450e8a57003f08ec177924c803b000c00e801f069e4e4a00fcadb06862b1200ec28304420e941a9823b0aae508a00dc275107a26a2008c00100060014141800b046200440e08015002e006c56d8b03160e039400cc65703e2278200bc08b0a1229e200ac00700160004159828500260a0c0e08231001e0a941d0839b002e022c28482d880270a0c0c981c0802300041598003050a09d400782b50506002c00880150026006456d8343029a2b1200cc08b069e298a009c015046200041598003001e0a94003801900260e841cd80179596005c238401380020acc14280128033005400082b3001e09d414280110506022c0b340158016000415982a5001e0a140088003050600dc00a80192a4e2b2a00cc34f0a12329200ac001001e0acc1418037054a0a1400882310006001c1d0839b002a14245658017871e51340b24015800209d415a82b30016233c356833d028e26a2008c003050600440098a1d01160032009c2830441004601b8fd90a120032000c0150016001c00980710022021c000801f15ca005c003801103da004c03880870016000400a801f15ca01bc31a863305720a9c041806d00320274a87804b0039007e0038001002601c40088087002a002c3068abb003e005e1c08016803f001c00580130a960054008860d157607b40388087000201bc31a801f0c660ae41538083003201b200fc77104821aec04e806700f60204723804b003d00660558c43094e209c0d9883305f2) (ReplayFast.packedGroup 3 0x9d400782a5056a0adc00380110026005c00a800304ae248407684a10a6232f40789287167e141c454954716a5005e141823d0262526c01e877104aa248200ac00105660a94003800b050a00440098283001a07bc192944d000a003c50e80e502663f6400a801912d1004600082830566002c00681ef04be0014130828504ea003c15282b5056e0044038800304ae005c00e801f13a61c746778a550a0e551c18c89bf137651743e8401fa8960714415401d80020acc0018283001600340f7800f054a0d44a8d801ba3ca4dba00bc00105660a0ca9a401180020a0c159800b001a07bc002828504ea003c15280070022))) (q (ReplayFast.packedGroup 2 0xadc0038009000a000c00f8bde801308f414188832851001600082b30506002c00681ef000e003c0088907006e021c002825f04c209d415282b5056e002477c8bdf10561d7c229898d25764112004c133000e07b40b186bb1d520b3c0048c85133e26740118b468023000414182b3001600340f7825f050a) (q (ReplayFast.packedGroup 1 0xa9415a82b705660a0c0058007001e09d4142800d02c607bc0088003018a241c00d8b3a8007004400082830566002c00681ef04be098413a82a5056a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35050 : (runProg 6 (evenMask 217) (s35050,get4 s35050 0) p35050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 47] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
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
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  intro h42 h44 h84 h86 h88 h90 h102 h104 h106 h108 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35050 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,Z7114,(R u1 Z3 1)⟩,⟨(R u15 Z735 15),(R (R Z4737 u72 72) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1799,(R (R Z5537 u90 90) u96 96),Z1799,Z1799⟩,⟨(R u84 Z2683 84),Z6246,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨Z141,Z3794,Z7254,Z141⟩,⟨(R u88 (R u84 Z1007 84) 88),Z4909,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R Z1999 u40 40),(R Z5711 u96 96),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2952 113),Z6522,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4098,Z7634,(R (R Z379 u24 24) u40 40)⟩,⟨Z1294,Z5052,Z1294,Z1294⟩,⟨(R u44 (R u42 Z2256 42) 44),Z5955,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨(R Z3199 u58 58),Z6736,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z605,(R Z4416 u90 90),Z605,Z605⟩,⟨Z1490,(R (R Z5419 u87 87) u90 90),Z1490,Z1490⟩,⟨(R u49 Z2512 49),Z6091,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3325,Z6907,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3618,Z7141,(R u65 Z23 65)⟩,⟨(R u79 Z754 79),(R Z4763 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u44 Z1832 44),(R Z5573 u90 90),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2732 113),Z6286,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3854,Z7323,(R u84 Z187 84)⟩,⟨(R u86 Z1059 86),(R Z4964 u87 87),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R Z5747 u96 96) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u63 Z3030 63),Z6560,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z455,Z4168,Z7689,Z455⟩,⟨Z1355,(R (R Z5104 u90 90) u96 96),Z1355,Z1355⟩,⟨Z2328,Z5988,Z2328,Z2328⟩,⟨Z3227,Z6762,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z646 79),(R Z4516 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1513,(R (R Z5451 u87 87) u120 120),Z1513,Z1513⟩,⟨(R u113 Z2535 113),Z6128,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3393,Z6944,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,Z7190,(R u1 Z42 1)⟩,⟨Z811,(R (R Z4816 u72 72) u90 90),Z811,Z811⟩,⟨Z1886,(R Z5600 u96 96),Z1886,Z1886⟩,⟨(R u102 Z2787 102),Z6411,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3895 u72 72),Z7412,(R u65 Z238 65)⟩,⟨(R u86 Z1127 86),(R Z4988 u120 120),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z5779,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u44 Z3091 44),Z6614,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4346 u87 87),Z7739,(R (R Z511 u90 90) u106 106)⟩,⟨Z1394,(R Z5135 u120 120),Z1394,Z1394⟩,⟨(R u42 Z2361 42),Z6023,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3253 127),Z6819,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z690,(R Z4549 u96 96),Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5486 u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6159,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3465,Z7037,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3742,Z7230,(R u1 Z90 1)⟩,⟨(R u86 (R u84 Z903 84) 86),(R (R Z4857 u72 72) u96 96),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5659 u96 96),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2849 127),Z6460,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4008 u72 72) u96 96),Z7575,(R u15 Z302 15)⟩,⟨Z1257,Z5017,Z1257,Z1257⟩,⟨(R Z2238 u108 108),Z5834,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3140 63),Z6694,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4380 u90 90) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u84 Z1440 84),Z5156,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6060,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),Z6842,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z714,Z4680,Z714,Z714⟩,⟨Z1712,(R Z5515 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z6195,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3524,Z7062,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3587,Z7119,(R u1 Z7 1)⟩,⟨(R u79 Z742 79),(R Z4741 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1812,(R (R Z5541 u90 90) u96 96),Z1812,Z1812⟩,⟨(R u84 Z2693 84),Z6256,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨Z154,Z3810,Z7263,Z154⟩,⟨(R u84 Z1012 84),Z4915,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u104 Z2006 104),(R Z5715 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2958 113),Z6536,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4110 u120 120),Z7641,(R u1 Z415 1)⟩,⟨Z1302,Z5056,Z1302,Z1302⟩,⟨(R u44 Z2260 44),Z5960,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R Z3203 u58 58),Z6740,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4426 u96 96),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1495,(R (R Z5427 u87 87) u90 90),Z1495,Z1495⟩,⟨(R u49 Z2522 49),Z6102,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3341,Z6915,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,Z7160,(R u65 Z28 65)⟩,⟨(R u15 Z761 15),(R (R (R Z4799 u72 72) u87 87) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1845 104),(R Z5577 u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2743 113),Z6310,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3868,Z7339,(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4968 u90 90) u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2099,(R (R Z5751 u96 96) u120 120),Z2099,Z2099⟩,⟨(R u127 Z3049 127),Z6570,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z471,(R Z4178 u120 120),Z7695,Z471⟩,⟨Z1364,(R Z5111 u90 90),Z1364,Z1364⟩,⟨Z2343,Z5994,Z2343,Z2343⟩,⟨(R u63 Z3237 63),Z6781,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4524 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1525 u22 22),(R (R Z5456 u87 87) u96 96),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2541,Z6134,Z2541,Z2541⟩,⟨Z3417,Z6972,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3682,Z7194,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4822 u72 72) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),(R Z5606 u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u86 Z2797 86),Z6418,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z249,(R Z3931 u96 96),Z7424,Z249⟩,⟨(R Z1151 u24 24),Z4998,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u44 (R u42 Z2147 42) 44),(R Z5783 u120 120),(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R u122 Z3108 122),Z6619,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4355 u87 87),Z7766,(R u15 Z518 15)⟩,⟨Z1400,(R Z5140 u96 96),Z1400,Z1400⟩,⟨(R u102 Z2376 102),Z6032,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3257 127),Z6825,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z694,Z4559,Z694,Z694⟩,⟨Z1629,(R Z5498 u87 87),Z1629,Z1629⟩,⟨(R u49 Z2595 49),Z6164,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3491,Z7042,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,Z7236,(R u1 Z102 1)⟩,⟨(R Z938 u20 20),(R Z4866 u72 72),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1959 102),Z5668,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6470,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4038 u72 72) u120 120),Z7582,(R u15 Z314 15)⟩,⟨Z1273,Z5031,Z1273,Z1273⟩,⟨(R u44 (R u42 Z2244 42) 44),(R Z5863 u120 120),(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨(R u127 Z3154 127),Z6703,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4384 u90 90),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1454,Z5171,Z1454,Z1454⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6066,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),Z6853,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z718,Z4695,Z718,Z718⟩,⟨(R u102 Z1751 102),(R Z5519 u90 90),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2645,Z6202,Z2645,Z2645⟩,⟨Z3540,Z7072,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3595,Z7125,(R u1 Z11 1)⟩,⟨(R u79 Z746 79),(R Z4747 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,(R (R Z5548 u90 90) u120 120),Z1817,Z1817⟩,⟨(R u49 Z2706 49),Z6263,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3817,Z7281,(R Z165 u20 20)⟩,⟨(R u84 Z1020 84),Z4919,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u104 Z2013 104),(R Z5730 u96 96),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u122 (R Z3013 u90 90) 122),Z6546,(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R u65 Z434 65),Z4142,Z7648,(R u65 Z434 65)⟩,⟨(R Z1312 u58 58),(R Z5092 u87 87),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2295,Z5970,Z2295,Z2295⟩,⟨Z3213,Z6746,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z619 15),(R Z4470 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1500,(R Z5437 u87 87),Z1500,Z1500⟩,⟨(R u113 Z2527 113),Z6108,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,Z6922,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,Z7177,(R u65 Z34 65)⟩,⟨(R u15 Z765 15),(R (R Z4805 u72 72) u87 87),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1854,(R Z5582 u90 90),Z1854,Z1854⟩,⟨Z2753,Z6336,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z213 1),Z3878,Z7347,(R u1 Z213 1)⟩,⟨(R u86 Z1111 86),(R Z4975 u90 90),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2128,Z5764,Z2128,Z2128⟩,⟨(R u127 Z3057 127),Z6587,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z480,(R (R Z4325 u87 87) u96 96),Z7710,Z480⟩,⟨Z1381,Z5115,Z1381,Z1381⟩,⟨Z2348,Z6006,Z2348,Z2348⟩,⟨(R u63 Z3242 63),Z6807,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z669,(R Z4536 u96 96),Z669,Z669⟩,⟨Z1536,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1536,Z1536⟩,⟨(R u49 Z2547 49),Z6139,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,Z6988,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3701,Z7217,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4827 u72 72) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1901 102),Z5616,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2808 63),Z6438,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z3975 u72 72),Z7444,(R (R Z271 u22 22) u38 38)⟩,⟨Z1235,(R Z5006 u96 96),Z1235,Z1235⟩,⟨Z2189,(R Z5787 u120 120),Z2189,Z2189⟩,⟨Z3124,Z6658,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z539 79),(R Z4363 u87 87),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1407,(R (R Z5145 u96 96) u120 120),Z1407,Z1407⟩,⟨(R u102 Z2383 102),Z6040,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3261 127),Z6830,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z702,Z4576,Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5504 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2608 49),Z6182,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3498,Z7047,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,Z7242,(R u65 Z117 65)⟩,⟨(R u84 Z952 84),(R Z4893 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5683,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2927 49),Z6486,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4062 u87 87),Z7588,(R u79 Z344 79)⟩,⟨(R Z1283 u90 90),Z5035,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2248 44),(R Z5869 u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3165 127),Z6719,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4405 u90 90),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1465,(R Z5184 u120 120),Z1465,Z1465⟩,⟨Z2454,Z6071,Z2454,Z2454⟩,⟨(R u127 Z3296 127),Z6885,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z722,(R Z4710 u120 120),Z722,Z722⟩,⟨Z1770,(R Z5526 u90 90),Z1770,Z1770⟩,⟨Z2658,Z6218,Z2658,Z2658⟩,⟨Z3557,Z7097,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,Z7131,(R u65 Z19 65)⟩,⟨(R u79 Z750 79),(R (R Z4753 u72 72) u87 87),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1822,(R Z5561 u90 90),Z1822,Z1822⟩,⟨(R u49 Z2718 49),Z6278,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3829,Z7297,(R u84 Z177 84)⟩,⟨(R Z1046 u22 22),(R Z4956 u87 87),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5742 u96 96),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u122 (R (R Z3017 u90 90) u106 106) 122),Z6555,(R u122 (R (R Z3017 u90 90) u106 106) 122),(R u122 (R (R Z3017 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4148 u96 96),Z7674,(R u65 Z446 65)⟩,⟨Z1343,(R Z5100 u87 87),Z1343,Z1343⟩,⟨Z2318,Z5980,Z2318,Z2318⟩,⟨Z3219,Z6755,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z630 15),Z4498,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1506,(R (R Z5443 u87 87) u96 96),Z1506,Z1506⟩,⟨(R u113 Z2531 113),Z6120,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,Z6934,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,Z7182,(R u1 Z38 1)⟩,⟨(R u79 Z785 79),(R (R Z4812 u72 72) u87 87),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z1863 104),(R Z5586 u90 90),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6402,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3882,Z7358,(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4980 u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2134 u106 106),Z5775,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3068,Z6596,Z3068,Z3068⟩⟩,⟨⟨(R Z507 u106 106),(R Z4329 u87 87),Z7727,(R Z507 u106 106)⟩,⟨Z1389,(R Z5127 u96 96),Z1389,Z1389⟩,⟨(R u42 Z2354 42),Z6016,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3249 127),Z6814,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z680,(R (R Z4544 u96 96) u120 120),Z680,Z680⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5469 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2570 113),Z6154,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,Z6999,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3730,Z7225,(R u65 Z71 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4848 u72 72),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1923,(R Z5650 u120 120),Z1923,Z1923⟩,⟨(R u63 Z2821 63),Z6453,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z3995 u72 72) u90 90),Z7567,(R u102 Z282 102)⟩,⟨Z1242,(R Z5010 u96 96),Z1242,Z1242⟩,⟨Z2229,Z5827,Z2229,Z2229⟩,⟨(R u63 Z3128 63),Z6664,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4374 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1419 u20 20),Z5152,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2390,Z6052,Z2390,Z2390⟩,⟨(R u63 Z3265 63),Z6836,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z708,Z4630,Z708,Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5508 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z6190,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3506,Z7055,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3769,Z7248,(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4900 u72 72),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u102 Z1969 102),Z5703,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6496,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4077 u96 96),Z7609,(R Z375 u40 40)⟩,⟨Z1289,Z5047,Z1289,Z1289⟩,⟨(R u44 Z2252 44),Z5883,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3185,Z6728,Z3185,Z3185⟩⟩,⟨⟨Z594,(R (R Z4411 u90 90) u120 120),Z594,Z594⟩,⟨Z1471,Z5189,Z1471,Z1471⟩,⟨(R Z2503 u108 108),Z6086,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3319,Z6898,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z730 15),(R Z4722 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1789,(R Z5531 u90 90),Z1789,Z1789⟩,⟨(R Z2672 u20 20),Z6226,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3566,Z7107,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3581,Z7115,(R u1 Z4 1)⟩,⟨(R u15 Z738 15),(R Z4738 u72 72),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1800,(R (R Z5538 u90 90) u96 96),Z1800,Z1800⟩,⟨Z2687,Z6250,Z2687,Z2687⟩⟩,⟨⟨Z146,Z3795,Z7255,Z146⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z4910 u96 96),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R Z2001 u40 40),(R Z5712 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),Z6527,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,Z4100,Z7637,Z406⟩,⟨Z1296,Z5053,Z1296,Z1296⟩,⟨(R u44 (R u42 Z2257 42) 44),Z5956,(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨(R Z3200 u58 58),Z6737,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z612,(R Z4417 u90 90),Z612,Z612⟩,⟨Z1491,(R (R (R Z5420 u87 87) u90 90) u96 96),Z1491,Z1491⟩,⟨(R u49 Z2514 49),Z6094,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,Z6908,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3619,Z7142,(R u65 Z24 65)⟩,⟨(R u79 Z757 79),(R Z4764 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u44 Z1833 44),(R (R Z5574 u90 90) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2733 113),Z6288,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3861,Z7329,(R Z189 u72 72)⟩,⟨(R Z1075 u87 87),(R Z4965 u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u42 Z2084 42),(R Z5748 u96 96),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3031 63),Z6562,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z459,Z4170,Z7691,Z459⟩,⟨Z1356,(R Z5105 u90 90),Z1356,Z1356⟩,⟨Z2338,Z5990,Z2338,Z2338⟩,⟨(R u63 Z3232 63),Z6766,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4521 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1516,(R Z5452 u87 87),Z1516,Z1516⟩,⟨(R u113 Z2537 113),Z6130,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,Z6961,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,Z7191,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4818 u72 72) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1892 u38 38),(R Z5603 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u86 Z2788 86),Z6412,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3903,Z7413,(R u65 Z239 65)⟩,⟨Z1141,Z4989,Z1141,Z1141⟩,⟨(R u42 Z2141 42),(R Z5780 u120 120),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R Z3093 u58 58),Z6615,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z512,(R Z4350 u87 87),Z7755,Z512⟩,⟨Z1395,Z5136,Z1395,Z1395⟩,⟨Z2364,Z6024,Z2364,Z2364⟩,⟨(R u127 Z3254 127),Z6820,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z691,(R Z4550 u96 96),Z691,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5487 u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6160,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3467,Z7038,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3747,Z7232,(R u1 Z91 1)⟩,⟨Z917,(R (R Z4858 u72 72) u96 96),Z917,Z917⟩,⟨(R u102 Z1955 102),(R (R Z5660 u96 96) u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6462,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4018 u72 72),Z7576,(R u15 Z305 15)⟩,⟨Z1259,(R Z5018 u120 120),Z1259,Z1259⟩,⟨(R Z2240 u108 108),Z5853,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3151 127),Z6695,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z565,(R Z4381 u90 90),Z565,Z565⟩,⟨(R (R Z1443 u90 90) u96 96),Z5166,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6062,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),Z6844,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z715,(R Z4682 u120 120),Z715,Z715⟩,⟨(R u42 Z1726 42),(R Z5516 u90 90),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u113 Z2634 113),Z6196,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3525,Z7065,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3589,Z7120,(R u1 Z8 1)⟩,⟨(R u79 Z743 79),(R Z4743 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1813,(R Z5543 u90 90),Z1813,Z1813⟩,⟨(R Z2694 u120 120),Z6258,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z159,Z3811,Z7269,Z159⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4916,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2007 104),(R Z5716 u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u122 Z2992 122),Z6538,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u1 Z420 1),Z4116,Z7643,(R u1 Z420 1)⟩,⟨Z1305,(R (R Z5088 u87 87) u90 90),Z1305,Z1305⟩,⟨(R u44 Z2261 44),Z5962,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u122 Z3208 122),Z6742,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R Z616 u108 108),Z4446,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1496,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1496,Z1496⟩,⟨(R u49 Z2524 49),Z6103,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,Z6917,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z7167,(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R (R Z4801 u72 72) u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1848,(R Z5579 u90 90),Z1848,Z1848⟩,⟨(R u113 Z2744 113),Z6311,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3873,Z7343,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4969 u90 90),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2109,(R Z5752 u96 96),Z2109,Z2109⟩,⟨(R u127 Z3050 127),Z6572,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4314 u87 87) u90 90),Z7701,(R u42 Z472 42)⟩,⟨Z1366,(R (R Z5112 u90 90) u120 120),Z1366,Z1366⟩,⟨Z2344,Z5996,Z2344,Z2344⟩,⟨(R u63 Z3238 63),Z6782,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4530 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1526 u22 22),(R (R Z5458 u87 87) u96 96),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2542 49),Z6135,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,Z6978,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,Z7199,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1897,(R Z5607 u96 96),Z1897,Z1897⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6428,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨Z258,Z3943,Z7440,Z258⟩,⟨(R Z1153 u24 24),Z5001,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 (R u42 Z2149 42) 44),Z5784,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u122 Z3110 122),Z6622,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4358 u87 87) u120 120),Z7794,(R u15 Z519 15)⟩,⟨Z1401,(R Z5142 u96 96),Z1401,Z1401⟩,⟨Z2377,Z6034,Z2377,Z2377⟩,⟨(R u127 Z3258 127),Z6826,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z695,Z4568,Z695,Z695⟩,⟨(R Z1630 u24 24),(R Z5499 u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2596 49),Z6170,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3493,Z7043,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,Z7238,(R u1 Z104 1)⟩,⟨(R Z940 u20 20),(R Z4867 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5669 u120 120),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6472,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4046 u72 72),Z7584,(R u15 Z317 15)⟩,⟨Z1274,Z5032,Z1274,Z1274⟩,⟨(R u44 (R u42 Z2245 42) 44),Z5864,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u127 Z3162 127),Z6713,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z579,(R Z4390 u90 90),Z579,Z579⟩,⟨Z1455,Z5179,Z1455,Z1455⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6067,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),Z6854,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z719,Z4696,Z719,Z719⟩,⟨(R u102 Z1757 102),(R Z5520 u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2647,Z6203,Z2647,Z2647⟩,⟨Z3542,Z7074,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3598,Z7126,(R u1 Z12 1)⟩,⟨(R u79 Z747 79),(R (R Z4748 u72 72) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1818,(R Z5549 u90 90),Z1818,Z1818⟩,⟨(R u49 Z2707 49),Z6264,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3823,Z7287,(R Z167 u20 20)⟩,⟨Z1023,Z4920,Z1023,Z1023⟩,⟨Z2015,(R Z5731 u96 96),Z2015,Z2015⟩,⟨(R u122 (R (R Z3014 u90 90) u106 106) 122),Z6547,(R u122 (R (R Z3014 u90 90) u106 106) 122),(R u122 (R (R Z3014 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4145 u96 96),Z7649,(R u65 Z437 65)⟩,⟨(R Z1313 u58 58),(R Z5094 u87 87),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2300,Z5971,Z2300,Z2300⟩,⟨(R u122 Z3214 122),Z6752,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u15 Z620 15),Z4482,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1501,(R Z5439 u87 87),Z1501,Z1501⟩,⟨(R u113 Z2528 113),Z6110,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,Z6924,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z7178,Z35⟩,⟨(R u15 Z766 15),(R (R Z4808 u72 72) u87 87),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z1856 104),(R Z5583 u90 90),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2755,Z6338,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z221 65),Z3879,Z7350,(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R (R Z4976 u90 90) u120 120),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R Z2130 u106 106),(R Z5765 u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),Z6588,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z486,(R (R Z4326 u87 87) u96 96),Z7719,Z486⟩,⟨Z1382,(R Z5116 u96 96),Z1382,Z1382⟩,⟨(R u42 Z2349 42),Z6008,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3244 63),Z6808,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z671,(R Z4538 u96 96),Z671,Z671⟩,⟨(R u86 Z1546 86),(R (R Z5462 u87 87) u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2548 49),Z6140,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3455,Z6989,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3703,Z7218,(R u65 Z68 65)⟩,⟨Z864,(R Z4828 u72 72),Z864,Z864⟩,⟨(R u102 Z1905 102),Z5628,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2811 63),Z6444,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z3978 u72 72),Z7447,(R (R Z272 u22 22) u38 38)⟩,⟨Z1236,(R Z5007 u96 96),Z1236,Z1236⟩,⟨(R u44 Z2191 44),Z5788,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3125 63),Z6659,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4365 u87 87),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1410,(R Z5146 u96 96),Z1410,Z1410⟩,⟨Z2384,Z6042,Z2384,Z2384⟩,⟨(R u127 Z3262 127),Z6831,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z703,(R Z4578 u120 120),Z703,Z703⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5505 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2609 49),Z6184,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3500,Z7049,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,Z7244,(R u65 Z118 65)⟩,⟨(R Z969 u87 87),(R Z4894 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5698,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2929 49),Z6488,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4065 u90 90),Z7594,(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1285 u90 90),Z5043,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2249 44),(R Z5870 u120 120),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3166 127),Z6720,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4406 u90 90),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1467,Z5186,Z1467,Z1467⟩,⟨(R Z2478 u40 40),Z6078,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6889,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z723,Z4714,Z723,Z723⟩,⟨Z1786,(R Z5528 u90 90),Z1786,Z1786⟩,⟨Z2664,Z6219,Z2664,Z2664⟩,⟨Z3559,Z7098,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z7133,(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R (R Z4754 u72 72) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u44 Z1826 44),(R Z5562 u90 90),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2719 49),Z6280,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3830,Z7320,(R u84 Z181 84)⟩,⟨(R Z1048 u22 22),(R Z4958 u87 87),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5744 u96 96) u120 120),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z3018,Z6556,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),Z4150,Z7676,(R u65 Z449 65)⟩,⟨Z1349,(R Z5101 u87 87),Z1349,Z1349⟩,⟨Z2319,Z5982,Z2319,Z2319⟩,⟨(R u122 Z3220 122),Z6758,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4502 u120 120),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1507,(R Z5444 u87 87),Z1507,Z1507⟩,⟨(R u113 Z2532 113),Z6124,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,Z6936,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z7184,(R u1 Z39 1)⟩,⟨(R u79 Z788 79),(R (R Z4813 u72 72) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1868 u108 108),(R Z5587 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6404,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3884,Z7359,(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4981,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2135,(R Z5776 u120 120),Z2135,Z2135⟩,⟨Z3071,Z6606,Z3071,Z3071⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4330 u87 87),Z7728,(R (R Z508 u90 90) u106 106)⟩,⟨Z1390,Z5128,Z1390,Z1390⟩,⟨(R u42 Z2355 42),Z6018,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3250 127),Z6815,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z682,(R Z4545 u96 96),Z682,Z682⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5471 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2571 113),Z6155,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3462,Z7013,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z87,Z3733,Z7227,Z87⟩,⟨(R Z888 u20 20),(R (R Z4849 u72 72) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5652,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2824 63),Z6454,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u86 Z290 86),(R Z3998 u72 72),Z7568,(R u86 Z290 86)⟩,⟨Z1247,(R Z5011 u96 96),Z1247,Z1247⟩,⟨Z2230,Z5828,Z2230,Z2230⟩,⟨(R u63 Z3136 63),Z6668,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4375 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u84 Z1428 84),Z5153,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u102 Z2394 102),Z6054,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3266 63),Z6837,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z709,Z4634,Z709,Z709⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5509 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z6191,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3517,Z7057,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,Z7249,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4906 u87 87),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u102 Z1975 102),Z5704,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6503,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4078 u96 96),Z7620,(R (R Z376 u24 24) u40 40)⟩,⟨Z1290,(R Z5048 u120 120),Z1290,Z1290⟩,⟨(R u44 (R u42 Z2253 42) 44),Z5887,(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨Z3186,Z6731,Z3186,Z3186⟩⟩,⟨⟨Z599,(R Z4413 u90 90),Z599,Z599⟩,⟨Z1478,(R Z5191 u120 120),Z1478,Z1478⟩,⟨(R u49 Z2509 49),Z6087,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,Z6901,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z731 15),(R Z4726 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1791,(R (R Z5532 u90 90) u96 96),Z1791,Z1791⟩,⟨(R Z2673 u20 20),Z6228,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3569,Z7108,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3582,Z7116,(R u1 Z5 1)⟩,⟨(R u15 Z739 15),(R Z4739 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1808,(R (R (R Z5539 u90 90) u96 96) u120 120),Z1808,Z1808⟩,⟨(R u84 Z2688 84),Z6254,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z148,Z3799,Z7261,Z148⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4911,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R Z2002 u40 40),(R Z5713 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),Z6534,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4106,Z7639,(R u1 Z408 1)⟩,⟨Z1299,(R Z5054 u120 120),Z1299,Z1299⟩,⟨(R u44 (R u42 Z2258 42) 44),Z5958,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3201,Z6738,Z3201,Z3201⟩⟩,⟨⟨(R Z613 u108 108),(R Z4418 u90 90),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1492,(R (R Z5421 u87 87) u90 90),Z1492,Z1492⟩,⟨(R u49 Z2515 49),Z6095,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,Z6909,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3620,Z7149,(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R (R Z4765 u72 72) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1834,(R Z5575 u90 90),Z1834,Z1834⟩,⟨(R u113 Z2738 113),Z6298,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z194,Z3864,Z7332,Z194⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4966 u90 90),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u42 Z2087 42),(R Z5749 u96 96),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u63 Z3037 63),Z6563,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z465,Z4174,Z7693,Z465⟩,⟨Z1357,(R Z5107 u90 90),Z1357,Z1357⟩,⟨Z2339,Z5991,Z2339,Z2339⟩,⟨(R u63 Z3233 63),Z6768,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4522 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1519,(R Z5453 u87 87),Z1519,Z1519⟩,⟨(R u113 Z2538 113),Z6131,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3397,Z6968,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,Z7192,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4820 u72 72) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),(R Z5604 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6415,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨Z244,(R Z3915 u87 87),Z7420,Z244⟩,⟨Z1142,Z4990,Z1142,Z1142⟩,⟨(R u42 Z2143 42),Z5781,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u122 Z3099 122),Z6616,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4353 u87 87),Z7756,(R u15 Z513 15)⟩,⟨Z1397,Z5137,Z1397,Z1397⟩,⟨(R u42 Z2367 42),Z6030,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3255 127),Z6821,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z692,(R Z4551 u96 96),Z692,Z692⟩,⟨(R Z1627 u24 24),(R Z5495 u87 87),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2577 113),Z6162,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3488,Z7040,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3749,Z7234,(R u1 Z92 1)⟩,⟨Z934,(R Z4864 u72 72),Z934,Z934⟩,⟨(R u102 Z1957 102),(R Z5661 u96 96),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2860,Z6463,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z308 15),(R Z4030 u72 72),Z7578,(R u15 Z308 15)⟩,⟨Z1260,Z5019,Z1260,Z1260⟩,⟨Z2241,(R Z5857 u120 120),Z2241,Z2241⟩,⟨(R u127 Z3152 127),Z6696,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z567,(R Z4382 u90 90),Z567,Z567⟩,⟨Z1447,Z5168,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6063,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),Z6845,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z716,Z4688,Z716,Z716⟩,⟨(R Z1735 u38 38),(R Z5517 u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2635 113),Z6198,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,Z7070,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,Z7122,(R u1 Z9 1)⟩,⟨(R u79 Z744 79),(R Z4745 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1814,(R Z5545 u90 90),Z1814,Z1814⟩,⟨Z2700,Z6260,Z2700,Z2700⟩⟩,⟨⟨(R Z162 u20 20),Z3813,Z7279,(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4917,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2009 104),(R Z5728 u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u122 Z3002 122),Z6539,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4130 u87 87),Z7644,(R u1 Z424 1)⟩,⟨Z1309,(R Z5090 u87 87),Z1309,Z1309⟩,⟨(R u44 Z2262 44),Z5964,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u122 Z3209 122),Z6744,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R Z617 u108 108),Z4454,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1497,(R (R Z5429 u87 87) u90 90),Z1497,Z1497⟩,⟨(R u113 Z2525 113),Z6104,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,Z6919,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,Z7170,(R u65 Z31 65)⟩,⟨(R u15 Z763 15),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1850 104),(R Z5580 u90 90),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2745 113),Z6312,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3874,Z7344,(R u1 Z201 1)⟩,⟨(R u86 Z1107 86),(R Z4971 u90 90),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2122,Z5762,Z2122,Z2122⟩,⟨(R u127 Z3051 127),Z6580,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4318 u87 87),Z7702,(R u42 Z475 42)⟩,⟨Z1370,(R Z5113 u90 90),Z1370,Z1370⟩,⟨Z2345,Z5998,Z2345,Z2345⟩,⟨(R u63 Z3239 63),Z6783,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4532 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u86 Z1534 86),(R (R Z5459 u87 87) u96 96),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2544 49),Z6136,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3434,Z6979,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3686,Z7215,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4824 u72 72) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1899 102),Z5613,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6434,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R Z268 u22 22),(R Z3973 u72 72),Z7441,(R Z268 u22 22)⟩,⟨(R Z1154 u24 24),(R Z5002 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 (R u42 Z2151 42) 44),Z5785,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u122 Z3112 122),Z6623,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4361 u87 87),Z7840,(R u15 Z524 15)⟩,⟨Z1404,(R Z5143 u96 96),Z1404,Z1404⟩,⟨Z2378,Z6036,Z2378,Z2378⟩,⟨(R u127 Z3259 127),Z6827,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z696,Z4570,Z696,Z696⟩,⟨(R Z1631 u24 24),(R (R Z5500 u87 87) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2597 49),Z6172,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,Z7044,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,Z7239,(R u65 Z115 65)⟩,⟨(R Z941 u20 20),(R Z4879 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5671,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2912,Z6478,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z320 15),Z4049,Z7585,(R u15 Z320 15)⟩,⟨Z1280,(R Z5033 u120 120),Z1280,Z1280⟩,⟨(R u44 (R u42 Z2246 42) 44),Z5865,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u127 Z3163 127),Z6714,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4400 u90 90),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1456,Z5181,Z1456,Z1456⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6068,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),Z6881,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z720,(R Z4698 u120 120),Z720,Z720⟩,⟨(R Z1762 u106 106),(R (R Z5521 u90 90) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2652,Z6210,Z2652,Z2652⟩,⟨Z3543,Z7079,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3602,Z7128,(R u1 Z16 1)⟩,⟨(R u79 Z748 79),(R Z4749 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u44 Z1820 44),(R Z5550 u90 90),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2713 49),Z6270,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3826,Z7290,(R u84 Z175 84)⟩,⟨Z1038,(R (R Z4952 u87 87) u90 90),Z1038,Z1038⟩,⟨Z2016,(R Z5739 u96 96),Z2016,Z2016⟩,⟨(R u122 (R (R Z3015 u90 90) u106 106) 122),Z6548,(R u122 (R (R Z3015 u90 90) u106 106) 122),(R u122 (R (R Z3015 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4146 u96 96),Z7650,(R u65 Z440 65)⟩,⟨(R Z1314 u58 58),(R Z5098 u87 87),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2303,Z5972,Z2303,Z2303⟩,⟨(R u122 Z3215 122),Z6753,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u15 Z621 15),Z4492,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,(R (R Z5440 u87 87) u120 120),Z1503,Z1503⟩,⟨(R u113 Z2529 113),Z6112,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,Z6929,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,Z7179,(R u1 Z36 1)⟩,⟨(R u15 Z767 15),(R (R Z4809 u72 72) u87 87),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1857 104),(R (R Z5584 u90 90) u120 120),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2764,Z6339,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z225 65),Z3880,Z7351,(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z4977 u90 90),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R Z2131 u106 106),Z5767,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3062 127),Z6590,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z496,(R (R Z4327 u87 87) u96 96),Z7720,Z496⟩,⟨Z1383,Z5121,Z1383,Z1383⟩,⟨Z2351,Z6014,Z2351,Z2351⟩,⟨(R u63 Z3247 63),Z6809,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z676,(R Z4540 u96 96),Z676,Z676⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5463 u87 87) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2551 49),Z6147,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,Z6993,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3725,Z7223,(R u65 Z69 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4836 u72 72),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u102 Z1906 102),Z5641,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2814 63),Z6450,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z3990 u72 72) u87 87),Z7450,(R (R Z273 u22 22) u38 38)⟩,⟨Z1239,(R Z5008 u96 96),Z1239,Z1239⟩,⟨(R u44 Z2197 44),Z5823,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3126 63),Z6660,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4367 u87 87),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1413,(R Z5147 u96 96),Z1413,Z1413⟩,⟨(R u102 Z2388 102),Z6044,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3263 127),Z6833,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z704,Z4585,Z704,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5506 u87 87) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z6186,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3501,Z7050,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,Z7245,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4897 u72 72),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5699 u120 120),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2930 49),Z6494,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z354,(R Z4067 u90 90),Z7595,Z354⟩,⟨(R Z1286 u90 90),(R Z5044 u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2250 44),(R Z5872 u120 120),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3175,Z6721,Z3175,Z3175⟩⟩,⟨⟨Z586,(R Z4407 u90 90),Z586,Z586⟩,⟨Z1468,(R Z5187 u120 120),Z1468,Z1468⟩,⟨(R u104 Z2494 104),Z6079,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3317,Z6890,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z726 15),Z4716,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1787,(R (R Z5529 u90 90) u120 120),Z1787,Z1787⟩,⟨(R Z2670 u20 20),Z6220,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3561,Z7101,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,Z7134,(R u65 Z21 65)⟩,⟨(R u79 Z752 79),(R (R Z4757 u72 72) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u44 Z1827 44),(R Z5564 u90 90),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2727 113),Z6282,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z182,Z3831,Z7321,Z182⟩,⟨(R u86 Z1057 86),(R Z4962 u87 87),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u104 Z2061 104),(R Z5745 u96 96),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z3019 63),Z6558,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4152,Z7683,(R u65 Z450 65)⟩,⟨Z1350,(R Z5102 u90 90),Z1350,Z1350⟩,⟨Z2326,Z5984,Z2326,Z2326⟩,⟨(R u122 Z3221 122),Z6760,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4513 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,(R Z5446 u87 87),Z1510,Z1510⟩,⟨(R u113 Z2533 113),Z6126,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3380,Z6937,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,Z7185,(R u1 Z40 1)⟩,⟨(R u79 Z791 79),(R (R Z4814 u72 72) u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1871,Z5596,Z1871,Z1871⟩,⟨(R (R Z2778 u22 22) u38 38),Z6408,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,Z7360,(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4985,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u44 (R u42 Z2137 42) 44),Z5777,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u44 Z3079 44),Z6607,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4331 u87 87),Z7730,(R (R Z509 u90 90) u106 106)⟩,⟨Z1392,Z5132,Z1392,Z1392⟩,⟨Z2358,Z6019,Z2358,Z2358⟩,⟨(R u127 Z3251 127),Z6816,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z688,(R Z4546 u96 96),Z688,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5472 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6156,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3463,Z7014,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z7228,Z88⟩,⟨(R Z889 u22 22),(R (R Z4851 u72 72) u96 96),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5653 u96 96),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2826 63),Z6455,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4002 u72 72),Z7569,(R u102 (R u86 Z293 86) 102)⟩,⟨Z1254,Z5015,Z1254,Z1254⟩,⟨(R Z2236 u108 108),(R Z5832 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3137 63),Z6690,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4378 u90 90) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u84 Z1429 84),(R Z5154 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2397 u106 106),Z6056,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3267 63),Z6839,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z710,(R Z4638 u120 120),Z710,Z710⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5510 u90 90) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z6192,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3519,Z7058,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,Z7251,(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4907 u90 90),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1977,Z5707,Z1977,Z1977⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6512,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4079 u96 96),Z7627,(R (R Z377 u24 24) u40 40)⟩,⟨Z1291,Z5050,Z1291,Z1291⟩,⟨(R u44 (R u42 Z2254 42) 44),Z5915,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3191,Z6732,Z3191,Z3191⟩⟩,⟨⟨Z602,(R Z4414 u90 90),Z602,Z602⟩,⟨Z1479,Z5192,Z1479,Z1479⟩,⟨(R u49 Z2510 49),Z6088,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3321,Z6905,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z732 15),(R Z4733 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1796,(R (R Z5534 u90 90) u96 96),Z1796,Z1796⟩,⟨Z2681,Z6234,Z2681,Z2681⟩,⟨Z3572,Z7110,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3585,Z7118,(R u1 Z6 1)⟩,⟨(R u15 Z741 15),(R (R Z4740 u72 72) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1809,(R (R Z5540 u90 90) u96 96),Z1809,Z1809⟩,⟨(R u84 Z2689 84),Z6255,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨Z152,Z3800,Z7262,Z152⟩,⟨(R u84 Z1010 84),Z4913,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z2004 104),(R (R Z5714 u96 96) u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2956 113),Z6535,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4108,Z7640,(R u1 Z414 1)⟩,⟨Z1300,(R Z5055 u120 120),Z1300,Z1300⟩,⟨(R u44 Z2259 44),Z5959,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R Z3202 u58 58),Z6739,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4419 u90 90),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1494,(R (R Z5423 u87 87) u90 90),Z1494,Z1494⟩,⟨(R u49 Z2518 49),Z6096,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,Z6914,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3632,Z7159,(R u65 Z26 65)⟩,⟨(R u15 Z760 15),(R Z4767 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u44 Z1838 44),(R Z5576 u90 90),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2739 113),Z6302,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,Z7333,(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4967 u90 90),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u42 Z2089 42),(R (R Z5750 u96 96) u120 120),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3045 127),Z6564,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u42 Z466 42),Z4176,Z7694,(R u42 Z466 42)⟩,⟨Z1361,(R Z5109 u90 90),Z1361,Z1361⟩,⟨Z2342,Z5992,Z2342,Z2342⟩,⟨(R u63 Z3235 63),Z6769,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4523 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1524 u22 22),(R (R Z5454 u87 87) u96 96),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2540 113),Z6132,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3399,Z6971,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,Z7193,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4821 u72 72) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),(R (R Z5605 u96 96) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2796 102),Z6416,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z247,(R Z3930 u96 96),Z7423,Z247⟩,⟨(R Z1150 u24 24),(R Z4991 u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u42 Z2145 42),Z5782,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u122 Z3101 122),Z6618,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4354 u87 87),Z7763,(R u15 Z517 15)⟩,⟨Z1398,(R Z5138 u96 96),Z1398,Z1398⟩,⟨(R Z2372 u38 38),Z6031,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3256 127),Z6823,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z693,(R Z4552 u96 96),Z693,Z693⟩,⟨(R Z1628 u24 24),(R (R Z5496 u87 87) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,Z6163,Z2594,Z2594⟩,⟨Z3489,Z7041,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,Z7235,(R u1 Z100 1)⟩,⟨Z935,(R (R Z4865 u72 72) u120 120),Z935,Z935⟩,⟨(R u102 Z1958 102),(R Z5662 u96 96),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2870,Z6464,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z309 15),(R Z4034 u72 72),Z7579,(R u15 Z309 15)⟩,⟨Z1261,Z5020,Z1261,Z1261⟩,⟨(R u44 (R u42 Z2243 42) 44),Z5858,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u127 Z3153 127),Z6702,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z573,(R Z4383 u90 90),Z573,Z573⟩,⟨Z1452,Z5170,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6064,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),Z6846,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z717,Z4694,Z717,Z717⟩,⟨(R u102 Z1750 102),(R (R Z5518 u90 90) u120 120),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2636 113),Z6200,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3539,Z7071,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3593,Z7124,(R u1 Z10 1)⟩,⟨(R u79 Z745 79),(R Z4746 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1815,(R Z5547 u90 90),Z1815,Z1815⟩,⟨(R u49 Z2705 49),Z6262,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3816,Z7280,(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4918 u120 120),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2010 104),(R (R Z5729 u96 96) u120 120),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6540,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4134 u90 90),Z7646,(R u1 Z426 1)⟩,⟨(R Z1311 u58 58),(R (R Z5091 u87 87) u96 96),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u44 Z2267 44),Z5966,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R u122 Z3210 122),Z6745,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z618,(R Z4458 u120 120),Z618,Z618⟩,⟨Z1499,(R (R Z5430 u87 87) u90 90),Z1499,Z1499⟩,⟨(R u113 Z2526 113),Z6106,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3353,Z6921,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,Z7176,(R u65 Z32 65)⟩,⟨(R u15 Z764 15),(R (R Z4803 u72 72) u87 87),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z1851 104),(R (R Z5581 u90 90) u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2750,Z6328,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z211 1),Z3875,Z7345,(R u1 Z211 1)⟩,⟨(R u86 Z1108 86),(R Z4973 u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2125,Z5763,Z2125,Z2125⟩,⟨(R u127 Z3056 127),Z6586,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4322 u87 87),Z7709,(R u42 Z478 42)⟩,⟨Z1371,(R Z5114 u90 90),Z1371,Z1371⟩,⟨Z2347,Z5999,Z2347,Z2347⟩,⟨(R u63 Z3241 63),Z6785,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4534 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1535 86),(R (R Z5460 u87 87) u96 96),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2545 49),Z6138,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3451,Z6982,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,Z7216,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4825 u72 72) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1900 102),Z5615,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2806,Z6436,Z2806,Z2806⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z3974 u72 72),Z7442,(R (R Z270 u22 22) u38 38)⟩,⟨Z1155,(R Z5004 u96 96),Z1155,Z1155⟩,⟨(R u42 Z2154 42),(R Z5786 u120 120),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3122 u108 108),Z6624,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4362 u87 87),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1406,(R Z5144 u96 96),Z1406,Z1406⟩,⟨(R u102 Z2382 102),Z6038,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3260 127),Z6829,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z697,Z4574,Z697,Z697⟩,⟨Z1659,(R (R Z5503 u87 87) u120 120),Z1659,Z1659⟩,⟨(R u49 Z2598 49),Z6174,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,Z7045,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,Z7240,(R u65 Z116 65)⟩,⟨(R u84 Z951 84),(R (R Z4880 u72 72) u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5681,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2926 49),Z6482,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4051,Z7586,(R u79 Z341 79)⟩,⟨(R Z1282 u90 90),Z5034,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2247 44),(R Z5867 u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3164 127),Z6718,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4402 u90 90),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1464,Z5183,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6070,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),Z6884,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z721,Z4706,Z721,Z721⟩,⟨Z1765,(R Z5522 u90 90),Z1765,Z1765⟩,⟨Z2653,Z6212,Z2653,Z2653⟩,⟨Z3553,Z7096,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z7129,(R u1 Z18 1)⟩,⟨(R u79 Z749 79),(R Z4750 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1821,(R Z5560 u90 90),Z1821,Z1821⟩,⟨(R u49 Z2717 49),Z6272,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z176,Z3827,Z7296,Z176⟩,⟨(R Z1044 u22 22),(R (R Z4955 u87 87) u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2029,(R Z5741 u96 96),Z2029,Z2029⟩,⟨(R u122 (R (R Z3016 u90 90) u106 106) 122),Z6554,(R u122 (R (R Z3016 u90 90) u106 106) 122),(R u122 (R (R Z3016 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4147 u96 96),Z7657,(R u65 Z441 65)⟩,⟨Z1341,(R (R Z5099 u87 87) u120 120),Z1341,Z1341⟩,⟨Z2304,Z5978,Z2304,Z2304⟩,⟨(R u122 Z3216 122),Z6754,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u15 Z622 15),Z4494,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,(R Z5442 u87 87),Z1504,Z1504⟩,⟨(R u113 Z2530 113),Z6118,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3373,Z6930,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,Z7180,(R u1 Z37 1)⟩,⟨(R u15 Z768 15),(R (R Z4811 u72 72) u87 87),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1860,(R (R Z5585 u90 90) u120 120),Z1860,Z1860⟩,⟨(R Z2775 u22 22),Z6344,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,Z7356,(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z4978 u90 90),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R Z2133 u106 106),Z5774,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3063 127),Z6594,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4328 u87 87) u96 96),Z7721,(R Z506 u90 90)⟩,⟨Z1388,Z5126,Z1388,Z1388⟩,⟨Z2352,Z6015,Z2352,Z2352⟩,⟨(R u127 Z3248 127),Z6812,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z679,(R (R Z4542 u96 96) u120 120),Z679,Z679⟩,⟨Z1553,(R Z5465 u87 87),Z1553,Z1553⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6148,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3458,Z6998,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,Z7224,(R u65 Z70 65)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z4838 u72 72) u96 96),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1911,Z5648,Z1911,Z1911⟩,⟨(R u63 Z2815 63),Z6452,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z3994 u72 72) u90 90),Z7462,(R u86 Z281 86)⟩,⟨Z1241,(R (R Z5009 u96 96) u120 120),Z1241,Z1241⟩,⟨(R u44 Z2198 44),Z5824,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3127 63),Z6662,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4371 u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1418 u20 20),Z5149,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u102 Z2389 102),Z6050,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3264,Z6835,Z3264,Z3264⟩⟩,⟨⟨Z707,Z4587,Z707,Z707⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5507 u87 87) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z6188,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3505,Z7051,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,Z7246,(R u65 Z127 65)⟩,⟨(R u84 Z998 84),(R Z4899 u72 72),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1968 102),Z5701,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2932 49),Z6495,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z364,(R Z4068 u90 90),Z7602,Z364⟩,⟨Z1287,Z5045,Z1287,Z1287⟩,⟨(R u44 Z2251 44),Z5882,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3177,Z6727,Z3177,Z3177⟩⟩,⟨⟨Z593,(R (R Z4410 u90 90) u120 120),Z593,Z593⟩,⟨Z1470,Z5188,Z1470,Z1470⟩,⟨(R u104 Z2495 104),Z6080,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3318,Z6891,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z728 15),Z4720,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1788,(R Z5530 u90 90),Z1788,Z1788⟩,⟨(R Z2671 u20 20),Z6222,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3563,Z7104,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,Z7135,(R u65 Z22 65)⟩,⟨(R u79 Z753 79),(R Z4758 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1828,(R Z5565 u90 90),Z1828,Z1828⟩,⟨(R u113 Z2731 113),Z6283,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3832,Z7322,(R u84 Z183 84)⟩,⟨(R u86 Z1058 86),(R (R Z4963 u87 87) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5746 u96 96),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u63 Z3025 63),Z6559,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4158,Z7688,(R u65 Z452 65)⟩,⟨Z1351,(R Z5103 u90 90),Z1351,Z1351⟩,⟨Z2327,Z5986,Z2327,Z2327⟩,⟨(R u122 Z3222 122),Z6761,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4515 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1512,(R Z5450 u87 87),Z1512,Z1512⟩,⟨(R u113 Z2534 113),Z6127,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,Z6943,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,Z7186,(R u1 Z41 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R (R Z4815 u72 72) u90 90) u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1885,(R Z5598 u96 96),Z1885,Z1885⟩,⟨(R (R Z2779 u22 22) u38 38),Z6410,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3886,Z7368,(R u65 Z237 65)⟩,⟨(R u86 Z1121 86),Z4987,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u44 (R u42 Z2138 42) 44),Z5778,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨Z3080,Z6608,Z3080,Z3080⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4338 u87 87),Z7738,(R (R Z510 u90 90) u106 106)⟩,⟨Z1393,Z5134,Z1393,Z1393⟩,⟨(R u42 Z2360 42),Z6022,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3252 127),Z6818,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z689,(R Z4547 u96 96),Z689,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5484 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2573 113),Z6158,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3464,Z7034,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,Z7229,(R u1 Z89 1)⟩,⟨(R u86 (R u84 Z902 84) 86),(R (R Z4855 u72 72) u96 96),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5657 u96 96),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2846 127),Z6456,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,(R (R Z4006 u72 72) u96 96),Z7572,Z300⟩,⟨Z1256,Z5016,Z1256,Z1256⟩,⟨(R Z2237 u108 108),Z5833,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3139 63),Z6692,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4379 u90 90) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1430,Z5155,Z1430,Z1430⟩,⟨Z2401,Z6058,Z2401,Z2401⟩,⟨(R u63 Z3268 63),Z6840,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z713,Z4678,Z713,Z713⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5511 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6194,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,Z7059,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z139,Z3793,Z7253,Z139⟩,⟨(R u84 Z1006 84),Z4908,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1998 u40 40),(R Z5709 u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6519,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4084,Z7633,(R (R Z378 u24 24) u40 40)⟩,⟨Z1293,(R Z5051 u120 120),Z1293,Z1293⟩,⟨(R u44 (R u42 Z2255 42) 44),Z5954,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3197,Z6735,Z3197,Z3197⟩⟩,⟨⟨Z603,(R Z4415 u90 90),Z603,Z603⟩,⟨Z1480,(R (R Z5418 u87 87) u90 90),Z1480,Z1480⟩,⟨(R u49 Z2511 49),Z6090,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,Z6906,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4736 u72 72) u87 87),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1797,(R (R Z5536 u90 90) u96 96),Z1797,Z1797⟩,⟨(R u84 Z2682 84),Z6242,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3575,Z7112,Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35050 ok35050)
