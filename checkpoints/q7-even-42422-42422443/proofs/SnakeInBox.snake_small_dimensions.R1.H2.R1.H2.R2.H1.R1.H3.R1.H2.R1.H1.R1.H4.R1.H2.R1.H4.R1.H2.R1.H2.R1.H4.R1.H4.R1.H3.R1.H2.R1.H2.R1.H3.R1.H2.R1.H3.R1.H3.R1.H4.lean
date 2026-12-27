import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s25712 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6862891436130552741904) (lf 57349) (lf 57349)) (node (lf 10994520702000933650442) (lf 12818186248) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 67626206978131) (lf 120952453726216) (lf 67626206978131) (lf 67626206978131)) (lf 1056887)) (node (node (lf 10537279629) (lf 8855139800492854706200) (lf 10537279629) (lf 10537279629)) (node (lf 16711688375) (lf 122606955348006) (lf 16711688375) (lf 16711688375)) (node (lf 1990887) (lf 81370840170516) (lf 1990887) (lf 1990887)) (lf 3293453)) (node (node (lf 1677910035) (lf 7084369475098456277038) (lf 1677910035) (lf 1677910035)) (node (lf 1630403) (lf 129757338239024) (lf 1630403) (lf 1630403)) (node (lf 16040911023) (lf 1062942977796407338) (lf 16040911023) (lf 16040911023)) (lf 3260741)) (node (node (lf 86322065875085) (lf 9150666026733141884986) (lf 86322065875085) (lf 86322065875085)) (node (lf 100949364644900102929465358) (lf 1004421478253002834) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528440393833) (lf 1098981670956695612) (lf 66528440393833) (lf 66528440393833)) (lf 3178869))) (node (node (node (lf 4630683653) (lf 8855220860888101011472) (lf 4630683653) (lf 4630683653)) (node (lf 1941693) (lf 129749620613128) (lf 1941693) (lf 1941693)) (node (lf 53332555816989) (lf 1062926485121449996) (lf 53332555816989) (lf 53332555816989)) (lf 2056383)) (node (node (lf 9346855575561) (lf 8265069170114444247064) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010609527555859234970) (lf 122610311200806) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6912794663) (lf 81370840432660) (lf 6912794663) (lf 6912794663)) (lf 3490077)) (node (node (lf 14429905047) (lf 8855301942174068244526) (lf 14429905047) (lf 14429905047)) (node (lf 15503909063) (lf 1004410481660166204) (lf 15503909063) (lf 15503909063)) (node (lf 140753663541484) (lf 103361072824368) (lf 140753663541484) (lf 140753663541484)) (lf 3211601)) (node (node (lf 221199) (lf 119860592590926) (lf 221199) (lf 221199)) (node (lf 63228026216531) (lf 134155384815720) (lf 63228026216531) (lf 63228026216531)) (node (lf 2056315) (lf 1098997064119550032) (lf 2056315) (lf 2056315)) (lf 3473789))) (node (node (node (lf 1188963496369373188) (lf 7600923328666862616592) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1369129474381430800) (lf 1004413776973873164) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 778331) (lf 8707709956493916209164) (lf 778331) (lf 778331)) (lf 8657969217)) (node (node (lf 87970662170764) (lf 8855220867485170778140) (lf 87970662170764) (lf 87970662170764)) (node (lf 12953559227) (lf 1004413778987139114) (lf 12953559227) (lf 12953559227)) (node (lf 16040960235) (lf 5369102374) (lf 16040960235) (lf 16040960235)) (lf 3359023)) (node (node (lf 14563877013) (lf 9150593962542034059310) (lf 14563877013) (lf 14563877013)) (node (lf 12175328513094792527882) (lf 1004413780731969604) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16309182643) (lf 1098989367538040880) (lf 16309182643) (lf 16309182643)) (lf 3318163)) (node (node (lf 1564815) (lf 123159932829786) (lf 1564815) (lf 1564815)) (node (lf 48934106587207) (lf 81369229328392) (lf 48934106587207) (lf 48934106587207)) (lf 16846119099) (lf 10469531676))) (node (node (node (lf 13624500363) (lf 136349106503696) (lf 13624500363) (lf 13624500363)) (node (lf 7852236851) (lf 1004400583371014164) (lf 7852236851) (lf 7852236851)) (node (lf 1013431976714764448) (lf 81369229475860) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227907)) (node (node (lf 12013723795) (lf 9298023790048298139676) (lf 12013723795) (lf 12013723795)) (node (lf 1564859) (lf 122608700391472) (lf 1564859) (lf 1564859)) (node (lf 1639378441600868452) (lf 93463857463338) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3522871)) (node (node (lf 14698111115) (lf 105565599039546) (lf 14698111115) (lf 14698111115)) (node (lf 14832672909) (lf 122608834904134) (lf 14832672909) (lf 14832672909)) (node (lf 8121147447) (lf 129749620686896) (lf 8121147447) (lf 8121147447)) (lf 3228009)) (node (node (lf 12953329821) (lf 9298240000213807661152) (lf 12953329821) (lf 12953329821)) (node (lf 1777753) (lf 118753161773064) (lf 1777753) (lf 1777753)) (lf 139105067245805) (lf 16643981379)))) (node (node (node (node (lf 155655) (lf 8043483056850111528976) (lf 155655) (lf 155655)) (node (lf 12550791339) (lf 105015977410568) (lf 12550791339) (lf 12550791339)) (node (lf 50033349713947) (lf 1062964968028782600) (lf 50033349713947) (lf 50033349713947)) (lf 1007727)) (node (node (lf 3154255887) (lf 95667712540696) (lf 3154255887) (lf 3154255887)) (node (lf 1581209) (lf 122607492284454) (lf 1581209) (lf 1581209)) (node (lf 7315726437) (lf 7969795161945964691476) (lf 7315726437) (lf 7315726437)) (lf 3522833)) (node (node (lf 3691175955) (lf 9150404811357684154414) (lf 3691175955) (lf 3691175955)) (node (lf 178127595151426) (lf 1004406082942500914) (lf 178127595151426) (lf 178127595151426)) (node (lf 62129856946281) (lf 972875381952888880) (lf 62129856946281) (lf 62129856946281)) (lf 3211591)) (node (node (lf 103914386137229) (lf 8855365002464456196160) (lf 103914386137229) (lf 103914386137229)) (node (lf 131405532717199) (lf 1099000918718709842) (lf 131405532717199) (lf 131405532717199)) (node (lf 70926621024345) (lf 1062952873401057340) (lf 70926621024345) (lf 70926621024345)) (lf 3277175))) (node (node (node (lf 2617319431) (lf 7084369458605781860368) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349415) (lf 860268902083624972) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101305051) (lf 882782497342357516) (lf 15101305051) (lf 15101305051)) (lf 1958111)) (node (node (lf 44533509398543) (lf 123155503644696) (lf 44533509398543) (lf 44533509398543)) (node (lf 9224227823600260169882) (lf 129755190755366) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196226605860044900) (lf 8707836061681529323540) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3490079)) (node (node (lf 48929945346057) (lf 8855364992568851546158) (lf 48929945346057) (lf 48929945346057)) (node (lf 14564253893) (lf 1004418178241675324) (lf 14564253893) (lf 14564253893)) (node (lf 17181843692) (lf 972885277557686320) (lf 17181843692) (lf 17181843692)) (lf 3277139)) (node (node (lf 1319067) (lf 138552290541646) (lf 1319067) (lf 1319067)) (node (lf 12470512451469747699730) (lf 76968364179464) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255332411) (lf 1099008059235991632) (lf 8255332411) (lf 8255332411)) (lf 3383707))) (node (node (node (lf 1812045835) (lf 8855301925681393827856) (lf 1812045835) (lf 1812045835)) (node (lf 3959873587) (lf 1004423672578670604) (lf 3959873587) (lf 3959873587)) (node (lf 1827035) (lf 990868890010124300) (lf 1827035) (lf 1827035)) (lf 17249050849)) (node (node (lf 1543675923) (lf 8855256896282189807644) (lf 1543675923) (lf 1543675923)) (node (lf 16980091067) (lf 1004423674591936554) (lf 16980091067) (lf 16980091067)) (node (lf 16846250187) (lf 134148203610150) (lf 16846250187) (lf 16846250187)) (lf 3178801)) (node (node (lf 1946378259) (lf 9298276001523035996206) (lf 1946378259) (lf 1946378259)) (node (lf 13893197963) (lf 1004421477313478724) (lf 13893197963) (lf 13893197963)) (node (lf 8389566579) (lf 6979977264) (lf 8389566579) (lf 8389566579)) (lf 3473761)) (node (node (lf 2214830105) (lf 131956428636256) (lf 2214830105) (lf 2214830105)) (node (lf 65426781003799) (lf 3221536776) (lf 65426781003799) (lf 65426781003799)) (lf 70926889558125) (lf 1080971124630487086))) (node (node (node (lf 15944059559941) (lf 9150548910053085855760) (lf 15944059559941) (lf 15944059559941)) (node (lf 169332575797298) (lf 1004410478975811604) (lf 169332575797298) (lf 169332575797298)) (node (lf 843877) (lf 765693303735009300) (lf 843877) (lf 843877)) (lf 3326211)) (node (node (lf 1220629) (lf 8855364982673246896156) (lf 1220629) (lf 1220629)) (node (lf 11806208975238779502624) (lf 5369225264) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1974509) (lf 1062942977795948586) (lf 1974509) (lf 1974509)) (lf 3506491)) (node (node (lf 33537051025421) (lf 9298023806540972556346) (lf 33537051025421) (lf 33537051025421)) (node (lf 120959836651660) (lf 1004421477716131914) (lf 120959836651660) (lf 120959836651660)) (node (lf 7986798647) (lf 7969840214434912895026) (lf 7986798647) (lf 7986798647)) (lf 3178861)) (node (node (lf 12953329809) (lf 14965792806) (lf 12953329809) (lf 12953329809)) (node (lf 66526963769369) (lf 134148203610120) (lf 66526963769369) (lf 66526963769369)) (lf 141304224719037) (lf 6862873421732043227152)))) (node (node (node (node (lf 1204359) (lf 9297861653864642740240) (lf 1204359) (lf 1204359)) (node (lf 15772115115) (lf 122609103093768) (lf 15772115115) (lf 15772115115)) (node (lf 104576584825608357357895706) (lf 129749620686856) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105595)) (node (node (lf 5301723143) (lf 9297942723055982067736) (lf 5301723143) (lf 5301723143)) (node (lf 1531963) (lf 122608834625574) (lf 1531963) (lf 1531963)) (node (lf 7315693637) (lf 8117414150532183326740) (lf 7315693637) (lf 7315693637)) (lf 3375385)) (node (node (lf 10268893331) (lf 8043618181331607306286) (lf 10268893331) (lf 10268893331)) (node (lf 1459221259480481796) (lf 990896933328093234) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129722695761) (lf 1098976173398310960) (lf 62129722695761) (lf 62129722695761)) (lf 3162443)) (node (node (lf 6936696433977169445004) (lf 131954281152576) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1071978770998050958) (lf 1099000919121363032) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13872528070710125199448) (lf 1062957271447568452) (lf 13872528070710125199448) (lf 13872528070710125199448)) (lf 3506553))) (node (node (node (lf 4764917767) (lf 9150404794865009737744) (lf 4764917767) (lf 4764917767)) (node (lf 104465350082702) (lf 860280996711710732) (lf 104465350082702) (lf 104465350082702)) (node (lf 139103053766813) (lf 990868890009862156) (lf 139103053766813) (lf 139103053766813)) (lf 8658067577)) (node (node (lf 44533509398541) (lf 8855446045267516456984) (lf 44533509398541) (lf 44533509398541)) (node (lf 68723839311931) (lf 134155384815654) (lf 68723839311931) (lf 68723839311931)) (node (lf 1621361844068098148) (lf 1098959680724336660) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3227943)) (node (node (lf 84628054144109948558278664) (lf 131953073193006) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1769670) (lf 105015977771068) (lf 1769670) (lf 1769670)) (node (lf 7718199347) (lf 1098986069003108400) (lf 7718199347) (lf 7718199347)) (lf 3424599)) (node (node (lf 1826977) (lf 9298167932724164952142) (lf 1826977) (lf 1826977)) (node (lf 133605092909203) (lf 891789696731021320) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980599027) (lf 1062968266563846232) (lf 16980599027) (lf 16980599027)) (lf 3506559))) (node (node (node (lf 2885902347) (lf 8043708236831480463376) (lf 2885902347) (lf 2885902347)) (node (lf 133602945163411) (lf 1062972117002059788) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555800657) (lf 8707809035685718540300) (lf 53332555800657) (lf 53332555800657)) (lf 17249018049)) (node (node (lf 5570224147) (lf 8043618171436002656284) (lf 5570224147) (lf 5570224147)) (node (lf 139101174472861) (lf 1062972119015325738) (lf 139101174472861) (lf 139101174472861)) (node (lf 1941613) (lf 107757508788262) (lf 1941613) (lf 1941613)) (lf 3326257)) (node (node (lf 6107389979) (lf 119858981978166) (lf 6107389979) (lf 6107389979)) (node (lf 8634058124478159274122) (lf 1062957277017636932) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138555110105330) (lf 1062964968028782640) (lf 138555110105330) (lf 138555110105330)) (lf 3162467)) (node (node (lf 2214797329) (lf 138554572243056) (lf 2214797329) (lf 2214797329)) (node (lf 103367511432038939215052822) (lf 93461709930504) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 68727329366077) (lf 13825064995))) (node (node (node (lf 1206980094371930122) (lf 9150593946049359642640) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1499191) (lf 1004418175557320724) (lf 1499191) (lf 1499191)) (node (lf 942183) (lf 8707628896098669903892) (lf 942183) (lf 942183)) (lf 3227913)) (node (node (lf 1946361877) (lf 131951865233436) (lf 1946361877) (lf 1946361877)) (node (lf 11806492703664705503264) (lf 115461539381296) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7584210991) (lf 8707709972986590625834) (lf 7584210991) (lf 7584210991)) (lf 3440961)) (node (node (lf 51129237020685) (lf 131953878499386) (lf 51129237020685) (lf 51129237020685)) (node (lf 129757137633420) (lf 1062972121162809418) (lf 129757137633420) (lf 129757137633420)) (node (lf 16712130791) (lf 1062947375842918450) (lf 16712130791) (lf 16712130791)) (lf 3342701)) (node (node (lf 352291) (lf 14966128703) (lf 352291) (lf 352291)) (node (lf 16711885015) (lf 990895278289027080) (lf 16711885015) (lf 16711885015)) (lf 139104127525053) (lf 7895891089861657165840)))) (node (node (node (node (lf 1409359877) (lf 95667175669776) (lf 1409359877) (lf 1409359877)) (node (lf 1941675) (lf 122610311200776) (lf 1941675) (lf 1941675)) (node (lf 9224371956933029609626) (lf 666609716033650700) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105535)) (node (node (lf 11745222791) (lf 8855274908481676066840) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550665754) (lf 14965932070) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7986815079) (lf 8707745989688981749780) (lf 7986815079) (lf 7986815079)) (lf 3522841)) (node (node (lf 12282159251) (lf 9297996778346138517550) (lf 12282159251) (lf 12282159251)) (node (lf 12027736550504384708614) (lf 1062954527366152242) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129454063665) (lf 103359462211632) (lf 62129454063665) (lf 62129454063665)) (lf 3342667)) (node (node (lf 8117414155484147122316) (lf 8855446067257749012544) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 62127843434513) (lf 1099000919389798492) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303956283609) (lf 972892974139195472) (lf 141303956283609) (lf 141303956283609)) (lf 3375485))) (node (node (node (lf 108861718642823) (lf 8043618164838932889616) (lf 108861718642823) (lf 108861718642823)) (node (lf 35737416622097) (lf 1004400582834143244) (lf 35737416622097) (lf 35737416622097)) (node (lf 16980353181) (lf 8707664920497642422284) (lf 16980353181) (lf 16980353181)) (lf 8658034801)) (node (node (lf 82209907429036952849072136) (lf 6715398554930970476572) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4362575901) (lf 860290894329774122) (lf 4362575901) (lf 4362575901)) (node (lf 7315742763) (lf 103358119936038) (lf 7315742763) (lf 7315742763)) (lf 3195179)) (node (node (lf 10330573015638421438472) (lf 8855401021365870575662) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 50033081278475) (lf 1098983325056270396) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443662515) (lf 1098987168514752560) (lf 16443662515) (lf 16443662515)) (lf 3391835)) (node (node (lf 1826971) (lf 123159664394326) (lf 1826971) (lf 1826971)) (node (lf 1089988771729391762) (lf 1062926485121237000) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16846315739) (lf 878307490117713936))) (node (node (node (lf 11476787339) (lf 117657408552976) (lf 11476787339) (lf 11476787339)) (node (lf 133053122240658) (lf 122605478920212) (lf 133053122240658) (lf 133053122240658)) (node (lf 106390194929471084095537184) (lf 1062926485121990668) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3162371)) (node (node (lf 10134659219) (lf 105563585773596) (lf 10134659219) (lf 10134659219)) (node (lf 516155) (lf 122607492284464) (lf 516155) (lf 516155)) (node (lf 13429788193594314408036) (lf 134148203872294) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359031)) (node (node (lf 14698127515) (lf 8855401025763917086774) (lf 14698127515) (lf 14698127515)) (node (lf 15906611403) (lf 1004413780866187334) (lf 15906611403) (lf 15906611403)) (node (lf 2023543) (lf 1098997064119550000) (lf 2023543) (lf 2023543)) (lf 3309923)) (node (node (lf 6509830161) (lf 9150593986731289870426) (lf 6509830161) (lf 6509830161)) (node (lf 8191327264458147414166) (lf 107756703318024) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 114852675792889672658419772) (lf 15033983072))) (node (node (node (lf 10537246859) (lf 9298275985030361579536) (lf 10537246859) (lf 10537246859)) (node (lf 11437512784544503578646) (lf 122605479460884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 876611) (lf 882786895388868628) (lf 876611) (lf 876611)) (lf 3178765)) (node (node (lf 85772108734610) (lf 8855446047466539712540) (lf 85772108734610) (lf 85772108734610)) (node (lf 581699) (lf 12818645040) (lf 581699) (lf 581699)) (node (lf 16175194343) (lf 1062942977796210730) (lf 16175194343) (lf 16175194343)) (lf 3547567)) (node (node (lf 85837127537679366701088780) (lf 9150566947541339553850) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 44535523106831) (lf 122610311200848) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577781975) (lf 8707773033276978577468) (lf 16577781975) (lf 16577781975)) (lf 3457393)) (node (node (lf 88859811120685952352403462) (lf 12818104328) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16711884953) (lf 108857020432392) (lf 16711884953) (lf 16711884953)) (lf 9445872513899808129212) (lf 9150269686876188377104))))) (node (node (node (node (node (lf 90117) (lf 7084252365015470014480) (lf 90117) (lf 90117)) (node (lf 10994736881380318601250) (lf 14965669896) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 51133398278171) (lf 6979977224) (lf 51133398278171) (lf 51133398278171)) (lf 1056863)) (node (node (lf 1187981) (lf 6715398552731947221016) (lf 1187981) (lf 1187981)) (node (lf 1499289) (lf 12818186278) (lf 1499289) (lf 1499289)) (node (lf 1990891) (lf 1062930883168043028) (lf 1990891) (lf 1990891)) (lf 3326221)) (node (node (lf 1677910023) (lf 100067235512366) (lf 1677910023) (lf 1677910023)) (node (lf 1663171) (lf 134153237332016) (lf 1663171) (lf 1663171)) (node (lf 16040714415) (lf 9003074050948594499626) (lf 16040714415) (lf 16040714415)) (lf 3293509)) (node (node (lf 103914386186389) (lf 9298239979323086733370) (lf 103914386186389) (lf 103914386186389)) (node (lf 100949364644900102929432590) (lf 1004423677276291154) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528440295513) (lf 8707836083671761879100) (lf 66528440295513) (lf 66528440295513)) (lf 3277173))) (node (node (node (lf 1105927) (lf 9150368766067990708240) (lf 1105927) (lf 1105927)) (node (lf 1941645) (lf 129757338238984) (lf 1941645) (lf 1941645)) (node (lf 68725718605853) (lf 8707628891700623392780) (lf 68725718605853) (lf 68725718605853)) (lf 2023663)) (node (node (lf 26939175854093) (lf 8855364980474223640600) (lf 26939175854093) (lf 26939175854093)) (node (lf 9224227824150620029098) (lf 12818645030) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040911047) (lf 1062930883168305172) (lf 16040911047) (lf 16040911047)) (lf 3522845)) (node (node (lf 7896026202252887867526) (lf 9150449847353957941294) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14430036103) (lf 1004413780195098684) (lf 14430036103) (lf 14430036103)) (node (lf 16175186156) (lf 1062952873400696880) (lf 16175186156) (lf 16175186156)) (lf 3342673)) (node (node (lf 778267) (lf 123159127523406) (lf 778267) (lf 778267)) (node (lf 50033618214931) (lf 1099008064269221996) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389615731) (lf 1062970465587003472) (lf 8389615731) (lf 8389615731)) (lf 3506557))) (node (node (node (lf 1188963496839159814) (lf 105562780467216) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1369155863667154990) (lf 122604942393356) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 778327) (lf 882782498147827724) (lf 778327) (lf 778327)) (lf 8657838145)) (node (node (lf 10738606222) (lf 9150368772665060474908) (lf 10738606222) (lf 10738606222)) (node (lf 106115557187741) (lf 122606955659306) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906726091) (lf 118753161773094) (lf 15906726091) (lf 15906726091)) (lf 3457327)) (node (node (lf 14563942553) (lf 9298167915131978907694) (lf 14563942553) (lf 14563942553)) (node (lf 12175328519691862294538) (lf 122608700489796) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9224480056519836713138) (lf 115454224498736) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375457)) (node (node (lf 1826959) (lf 131956025983066) (lf 1826959) (lf 1826959)) (node (lf 48934106587159) (lf 972858889278226440) (lf 48934106587159) (lf 48934106587159)) (lf 2072701) (lf 878307492130979886))) (node (node (node (lf 7453250302387237781643) (lf 138548129792016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852154901) (lf 860290892853379092) (lf 7852154901) (lf 7852154901)) (node (lf 9445746397716005191840) (lf 972858889278373908) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3285391)) (node (node (lf 12013756563) (lf 113260167282716) (lf 12013756563) (lf 12013756563)) (node (lf 1564855) (lf 122608834625584) (lf 1564855) (lf 1564855)) (node (lf 16980484331) (lf 972870983906361386) (lf 16980484331) (lf 16980484331)) (lf 3359035)) (node (node (lf 14698373275) (lf 8265006138411358617658) (lf 14698373275) (lf 14698373275)) (node (lf 15906414733) (lf 1062972120894373958) (lf 15906414733) (lf 15906414733)) (node (lf 7986896983) (lf 134148204068912) (lf 7986896983) (lf 7986896983)) (lf 3260777)) (node (node (lf 15100813469) (lf 9298276037806919712880) (lf 15100813469) (lf 15100813469)) (node (lf 66526963769431) (lf 120952453464072) (lf 66526963769431) (lf 66526963769431)) (lf 139105067245789) (lf 5756068777307456864272)))) (node (node (node (node (lf 155659) (lf 8264843985735028801552) (lf 155659) (lf 155659)) (node (lf 11745452171) (lf 122608163454984) (lf 11745452171) (lf 11745452171)) (node (lf 67626072694811) (lf 1062968266563715080) (lf 67626072694811) (lf 67626072694811)) (lf 1007711)) (node (node (lf 5301739535) (lf 8264925054926368129048) (lf 5301739535) (lf 5301739535)) (node (lf 2040001) (lf 105015977410598) (lf 2040001) (lf 2040001)) (node (lf 7852597349) (lf 8117369114535909539860) (lf 7852597349) (lf 7852597349)) (lf 3195157)) (node (node (lf 5838659603) (lf 9297978763947629002798) (lf 5838659603) (lf 5838659603)) (node (lf 178125514752004) (lf 882810542271004722) (lf 178125514752004) (lf 178125514752004)) (node (lf 62129856946257) (lf 990889780730806320) (lf 62129856946257) (lf 62129856946257)) (lf 3260743)) (node (node (lf 121506572181645) (lf 117660629778496) (lf 121506572181645) (lf 121506572181645)) (node (lf 131405532684431) (lf 1004423677678944344) (lf 131405532684431) (lf 131405532684431)) (node (lf 13872528070710259515496) (lf 107759119499332) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 3375481))) (node (node (node (lf 4764803079) (lf 100065222246416) (lf 4764803079) (lf 4764803079)) (node (lf 25841409253391) (lf 1004384090159480844) (lf 25841409253391) (lf 25841409253391)) (node (lf 139103322218715) (lf 909804095509233676) (lf 139103322218715) (lf 139103322218715)) (lf 1958079)) (node (node (lf 18143082815497) (lf 131951596797976) (lf 18143082815497) (lf 18143082815497)) (node (lf 1548349) (lf 129749620613158) (lf 1548349) (lf 1548349)) (node (lf 1621357445551800420) (lf 9002983966861419020308) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3522847)) (node (node (lf 18143619751945) (lf 117659421818926) (lf 18143619751945) (lf 18143619751945)) (node (lf 14497136836) (lf 1004421476776607804) (lf 14497136836) (lf 14497136836)) (node (lf 1990771) (lf 990899676335603760) (lf 1990771) (lf 1990771)) (lf 3342675)) (node (node (lf 1319063) (lf 8265105228598277226574) (lf 1319063) (lf 1319063)) (node (lf 12470512453668770955282) (lf 765688905285599240) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255266907) (lf 1062964968028962898) (lf 8255266907) (lf 8255266907)) (lf 3408255))) (node (node (node (lf 2885787659) (lf 9150449830861283524624) (lf 2885787659) (lf 2885787659)) (node (lf 3691405331) (lf 105012756545548) (lf 3691405331) (lf 3691405331)) (node (lf 1827031) (lf 76972793921548) (lf 1827031) (lf 1827031)) (lf 17249050817)) (node (node (lf 1812111379) (lf 9297978754052024352796) (lf 1812111379) (lf 1812111379)) (node (lf 139100906021021) (lf 105014769811498) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846250155) (lf 1098976173398310950) (lf 16846250155) (lf 16846250155)) (lf 3211569)) (node (node (lf 3959660571) (lf 8855274924974350483510) (lf 3959660571) (lf 3959660571)) (node (lf 15772377291) (lf 1004423676336767044) (lf 15772377291) (lf 15772377291)) (node (lf 8389599349) (lf 129749620490288) (lf 8389599349) (lf 8389599349)) (lf 3490145)) (node (node (lf 2214830097) (lf 136354475212896) (lf 2214830097) (lf 2214830097)) (node (lf 103367511432038939215151174) (lf 108856349081608) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 70926889558109) (lf 12885426211))) (node (node (node (lf 9887580933094851559428) (lf 8855419019271705673744) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1387172460931465236) (lf 1004411578487455764) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 876645) (lf 6936741465019331723284) (lf 876645) (lf 876645)) (lf 3350935)) (node (node (lf 15944596496403) (lf 117658213859356) (lf 15944596496403) (lf 15944596496403)) (node (lf 11806492703664705601584) (lf 12818448432) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 2072813) (lf 1098971775351783466) (lf 2072813) (lf 2072813)) (lf 3350935)) (node (node (lf 18143888187405) (lf 8855364999165921312826) (lf 18143888187405) (lf 18143888187405)) (node (lf 129755929673868) (lf 1004423676739420234) (lf 129755929673868) (lf 129755929673868)) (node (lf 7986667575) (lf 8117414167024857743410) (lf 7986667575) (lf 7986667575)) (lf 3195245)) (node (node (lf 15100813457) (lf 122609103093823) (lf 15100813457) (lf 15100813457)) (node (lf 15101272279) (lf 1062947375842476040) (lf 15101272279) (lf 15101272279)) (lf 139104664527069) (lf 7084234350616960499728)))) (node (node (node (node (lf 1204363) (lf 6715398548333900709904) (lf 1204363) (lf 1204363)) (node (lf 1053944579064422538) (lf 14965932040) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 9224371956933029675210) (lf 1099008059235991560) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105591)) (node (node (lf 5301985295) (lf 100065759117336) (lf 5301985295) (lf 5301985295)) (node (lf 33539064487979) (lf 111063492804646) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852564549) (lf 846758100785922068) (lf 7852564549) (lf 7852564549)) (lf 3408153)) (node (node (lf 10268893319) (lf 8264979110216524578862) (lf 10268893319) (lf 10268893319)) (node (lf 1630279) (lf 1004423675128807474) (lf 1630279) (lf 1630279)) (node (lf 62129722695729) (lf 882808885621522480) (lf 62129722695729) (lf 62129722695729)) (lf 3195211)) (node (node (lf 8117288054694580748428) (lf 136352327729216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1071978770998018190) (lf 122610311299164) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905775554777) (lf 972888576092667978) (lf 136905775554777) (lf 136905775554777)) (lf 3539321))) (node (node (node (lf 4765048839) (lf 9297978747454954586128) (lf 4765048839) (lf 4765048839)) (node (lf 130854635823274) (lf 1004396184787566604) (lf 130854635823274) (lf 130854635823274)) (node (lf 16980386013) (lf 76972793659404) (lf 16980386013) (lf 16980386013)) (lf 8658067569)) (node (node (lf 44533509398537) (lf 9298167903037351002136) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094124061) (lf 105014769352746) (lf 4094124061) (lf 4094124061)) (node (lf 1925227) (lf 9003074038853966594068) (lf 1925227) (lf 1925227)) (lf 3309863)) (node (node (lf 10330573015638421454868) (lf 136351119769646) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1769668) (lf 122608163815484) (lf 1769668) (lf 1769668)) (node (lf 16577896691) (lf 108857020432432) (lf 16577896691) (lf 16577896691)) (lf 3490135)) (node (node (lf 1269911) (lf 9150666037728258162766) (lf 1269911) (lf 1269911)) (node (lf 133605361344659) (lf 972854491231649800) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599019) (lf 1062970465587101788) (lf 16980599019) (lf 16980599019)) (lf 3539327))) (node (node (node (lf 5033517067) (lf 8855364976076177129488) (lf 5033517067) (lf 5033517067)) (node (lf 133603213598867) (lf 1098983321835044876) (lf 133603213598867) (lf 133603213598867)) (node (lf 70925010313297) (lf 8707836057283482812428) (lf 70925010313297) (lf 70925010313297)) (lf 17248952513)) (node (node (lf 3422773267) (lf 8264979100320919928860) (lf 3422773267) (lf 3422773267)) (node (lf 16980091037) (lf 1098983323848310826) (lf 16980091037) (lf 16980091037)) (node (lf 68727060930667) (lf 1062958370958917670) (lf 68727060930667) (lf 68727060930667)) (lf 3375413)) (node (node (lf 10537361555) (lf 123157516910646) (lf 10537361555) (lf 10537361555)) (node (lf 14832722117) (lf 1062972120760156228) (lf 14832722117) (lf 14832722117)) (node (lf 16645005554) (lf 990910671452045360) (lf 16645005554) (lf 16645005554)) (lf 3195235)) (node (node (lf 4362346521) (lf 138555109113976) (lf 4362346521) (lf 4362346521)) (node (lf 119311441748167) (lf 1062942977795899400) (lf 119311441748167) (lf 119311441748167)) (lf 68727329235005) (lf 14630469667))) (node (node (node (lf 1206980094170578948) (lf 9298167898639304491024) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 30239992635415) (lf 1004421474092253204) (lf 30239992635415) (lf 30239992635415)) (node (lf 843843) (lf 9002776801278559600660) (lf 843843) (lf 843843)) (lf 3260681)) (node (node (lf 1677893637) (lf 136349911810076) (lf 1677893637) (lf 1677893637)) (node (lf 12953559201) (lf 122609640030256) (lf 12953559201) (lf 12953559201)) (node (lf 7449960495) (lf 882798990822244394) (lf 7449960495) (lf 7449960495)) (lf 3473729)) (node (node (lf 51131384569877) (lf 136351925076026) (lf 51131384569877) (lf 51131384569877)) (node (lf 1695823) (lf 1099000918181838922) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 1098976173398753330) (lf 16712130775) (lf 16712130775)) (lf 3285391)) (node (node (lf 417827) (lf 105012755791880) (lf 417827) (lf 417827)) (node (lf 14564384921) (lf 1062952873400696840) (lf 14564384921) (lf 14564384921)) (lf 9445872513900345131228) (lf 8043465042451602014224)))) (node (node (node (node (lf 4630585349) (lf 7895990169053459496976) (lf 4630585349) (lf 4630585349)) (node (lf 12684976269) (lf 14966128648) (lf 12684976269) (lf 12684976269)) (node (lf 9224371956382669815962) (lf 8707529812508821061644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056439)) (node (node (lf 13892706439) (lf 105563317338136) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550600218) (lf 122609640030246) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274567) (lf 9002893894868871446548) (lf 7047274567) (lf 7047274567)) (lf 3375389)) (node (node (lf 14429642899) (lf 105564793733166) (lf 14429642899) (lf 14429642899)) (node (lf 14430101703) (lf 1062972119552196658) (lf 14430101703) (lf 14430101703)) (node (lf 111225898279995991998988336) (lf 945859281344233520) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3359055)) (node (node (lf 8117414157133615890572) (lf 9150666030031676768320) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 62128917192721) (lf 129755190755432) (lf 62128917192721) (lf 62128917192721)) (node (lf 17249018101) (lf 1062964968028782672) (lf 17249018101) (lf 17249018101)) (lf 3391869))) (node (node (node (lf 13745036271623) (lf 8264979093723850162192) (lf 13745036271623) (lf 13745036271623)) (node (lf 62126769446959) (lf 1004406080392364044) (lf 62126769446959) (lf 62126769446959)) (node (lf 1135030266232520860) (lf 9002812825677532119052) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658034785)) (node (node (lf 87970662170764) (lf 7084333436405832597532) (lf 87970662170764) (lf 87970662170764)) (node (lf 8389140541) (lf 1004406082405629994) (lf 8389140541) (lf 8389140541)) (node (lf 7449960523) (lf 107756703318054) (lf 7449960523) (lf 7449960523)) (lf 3244331)) (node (node (lf 10268893333) (lf 9150548926545760272430) (lf 10268893333) (lf 10268893333)) (node (lf 58829979607051) (lf 1099000917242314812) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577880243) (lf 111056043720752) (lf 16577880243) (lf 16577880243)) (lf 3490139)) (node (node (lf 1237135) (lf 131955757547606) (lf 1237135) (lf 1237135)) (node (lf 1089990970752647314) (lf 1098955282677071880) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16846315707) (lf 1080971122617221136))) (node (node (node (lf 13624270987) (lf 119856431841296) (lf 13624270987) (lf 13624270987)) (node (lf 133053390676114) (lf 860280997248581652) (lf 133053390676114) (lf 133053390676114)) (node (lf 106390194929471084095471648) (lf 9003074034455920082956) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3187075)) (node (node (lf 10403094675) (lf 8265006121918684200988) (lf 10403094675) (lf 10403094675)) (node (lf 516151) (lf 105015977410608) (lf 516151) (lf 516151)) (node (lf 1639371844329750628) (lf 1062968266563715110) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3408183)) (node (node (lf 12550627475) (lf 8855446061760190873654) (lf 12550627475) (lf 12550627475)) (node (lf 14832722061) (lf 122608834707526) (lf 14832722061) (lf 14832722061)) (node (lf 8121147507) (lf 120953259130928) (lf 8121147507) (lf 8121147507)) (lf 3342691)) (node (node (lf 6510092321) (lf 9150666044325327929434) (lf 6510092321) (lf 6510092321)) (node (lf 9076798002144061571222) (lf 108856349163528) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 114852675792889672658288700) (lf 16107044899))) (node (node (node (lf 10537246859) (lf 6420169582758764707864) (lf 10537246859) (lf 10537246859)) (node (lf 1107989974220161174) (lf 1062972117538930708) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 876579) (lf 81369229557780) (lf 876579) (lf 876579)) (lf 3195149)) (node (node (lf 10201768082) (lf 9298167905236374257692) (lf 10201768082) (lf 10201768082)) (node (lf 614467) (lf 14966128688) (lf 614467) (lf 614467)) (node (lf 16040943823) (lf 8707809052178392956970) (lf 16040943823) (lf 16040943823)) (lf 3178821)) (node (node (lf 85837127663781805736280084) (lf 9298140900131284402234) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 61028197556295) (lf 14966128720) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781943) (lf 990895278289190972) (lf 16577781943) (lf 16577781943)) (lf 3482023)) (node (node (lf 1400875) (lf 14965587976) (lf 1400875) (lf 1400875)) (node (lf 1117015867454570648) (lf 1062958370958917640) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 9335178535360133824700) (lf 9297843639466133225488))))) (node (node (node (node (node (lf 155653) (lf 7600761199080276983824) (lf 155653) (lf 155653)) (node (lf 10994736874783047434250) (lf 105015306240008) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 67626206978123) (lf 129749620490248) (lf 67626206978123) (lf 67626206978123)) (lf 1056831)) (node (node (lf 1286285) (lf 6862972505321892069400) (lf 1286285) (lf 1286285)) (node (lf 2039991) (lf 14965669926) (lf 2039991) (lf 2039991)) (node (lf 1990851) (lf 1098959680723877908) (lf 1990851) (lf 1990851)) (lf 3457297)) (node (node (lf 3691192343) (lf 8264961095818015064110) (lf 3691192343) (lf 3691192343)) (node (lf 1728707) (lf 134155384815664) (lf 1728707) (lf 1728707)) (node (lf 8855513644349823500462) (lf 846774590507466800) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342661)) (node (node (lf 121506572230805) (lf 113262583201856) (lf 121506572230805) (lf 121506572230805)) (node (lf 131405532717255) (lf 122609640210514) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926621122665) (lf 9002983988851651575868) (lf 70926621122665) (lf 70926621122665)) (lf 3309941))) (node (node (node (lf 1006706695) (lf 9297942718657935556624) (lf 1006706695) (lf 1006706695)) (node (lf 129754989936780) (lf 134153237331976) (lf 129754989936780) (lf 129754989936780)) (node (lf 68725987057693) (lf 801717702841729036) (lf 68725987057693) (lf 68725987057693)) (lf 2023647)) (node (node (lf 44531361898509) (lf 117657945423896) (lf 44531361898509) (lf 44531361898509)) (node (lf 9224227824150620029082) (lf 14966128678) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135255904018630) (lf 1098959680724140052) (lf 135255904018630) (lf 135255904018630)) (lf 3359007)) (node (node (lf 1253401) (lf 9298023799943902789678) (lf 1253401) (lf 1253401)) (node (lf 127008023109831) (lf 105015977574460) (lf 127008023109831) (lf 127008023109831)) (node (lf 140753663541484) (lf 1098981670956531760) (lf 140753663541484) (lf 140753663541484)) (lf 3162451)) (node (node (lf 778263) (lf 131955220676686) (lf 778263) (lf 778263)) (node (lf 63227757748243) (lf 1099008066416705644) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389615707) (lf 129749620686928) (lf 8389615707) (lf 8389615707)) (lf 3539325))) (node (node (node (lf 1188963496839159812) (lf 7896071233846752313360) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1369155862660497424) (lf 1004418175020449804) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 778319) (lf 8707754992490189996044) (lf 778319) (lf 778319)) (lf 17249050873)) (node (node (lf 10738606220) (lf 9297942725255005323292) (lf 10738606220) (lf 10738606220)) (node (lf 139101174472891) (lf 1004418177033715754) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040943819) (lf 6979715110) (lf 16040943819) (lf 16040943819)) (lf 3506479)) (node (node (lf 972865490711134356) (lf 9150666020136072118318) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 14698537163) (lf 945863686705791044) (lf 14698537163) (lf 14698537163)) (node (lf 2007157) (lf 118753162035248) (lf 2007157) (lf 2007157)) (lf 3408225)) (node (node (lf 8191210140627507527822) (lf 136354072559706) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 65426781003847) (lf 1062930883167813640) (lf 65426781003847) (lf 65426781003847)) (lf 68727732084845) (lf 11677319203))) (node (node (node (lf 1155085) (lf 8265105194513416765456) (lf 1155085) (lf 1155085)) (node (lf 7852236821) (lf 1004406080929234964) (lf 7852236821) (lf 7852236821)) (node (lf 1153045214564941984) (lf 1062930883167961108) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293443)) (node (node (lf 14161436819) (lf 7896134290838605381660) (lf 14161436819) (lf 14161436819)) (node (lf 1564847) (lf 111063492804656) (lf 1564847) (lf 1564847)) (node (lf 1941739) (lf 990885382684278826) (lf 1941739) (lf 1941739)) (lf 3391803)) (node (node (lf 1286173) (lf 8855301948771138011194) (lf 1286173) (lf 1286173)) (node (lf 15906611341) (lf 122609103142986) (lf 15906611341) (lf 15906611341)) (node (lf 7986896951) (lf 1099008059235991600) (lf 7986896951) (lf 7986896951)) (lf 3309929)) (node (node (lf 12953329817) (lf 14965792776) (lf 12953329817) (lf 12953329817)) (node (lf 53332287348761) (lf 6979715080) (lf 53332287348761) (lf 53332287348761)) (lf 139105067245757) (lf 6420151563962208682000)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855139796094808195088) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 107764957872136) (lf 15772016811) (lf 15772016811)) (node (lf 104575551798932480008470554) (lf 1062970465587003400) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 974943)) (node (node (lf 3154239499) (lf 8855220865286147522584) (lf 3154239499) (lf 3154239499)) (node (lf 2039961) (lf 122608163455014) (lf 2039961) (lf 2039961)) (node (lf 7047258181) (lf 846758099175309332) (lf 7047258181) (lf 7047258181)) (lf 3277077)) (node (node (lf 3691175943) (lf 7084387489496965791790) (lf 3691175943) (lf 3691175943)) (node (lf 1459221259480481796) (lf 1004410480989077554) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129856913457) (lf 97863514603568) (lf 62129856913457) (lf 62129856913457)) (lf 3293511)) (node (node (lf 121508719730837) (lf 119859653066816) (lf 121508719730837) (lf 121508719730837)) (node (lf 1071978770998051014) (lf 122610042863704) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13872528070710259515480) (lf 1062957271447371844) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 3424633))) (node (node (node (lf 2617368583) (lf 8264961079325340647440) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122169870) (lf 105012756004876) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16980353243) (lf 76971183046668) (lf 16980353243) (lf 16980353243)) (lf 9445859000902036996286)) (node (node (lf 26939175837705) (lf 136349643374616) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362575931) (lf 129757338239014) (lf 4362575931) (lf 4362575931)) (node (lf 1621361843598311524) (lf 8707854076080038838292) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3162407)) (node (node (lf 48929945329673) (lf 119858445107246) (lf 48929945329673) (lf 48929945329673)) (node (lf 1622212) (lf 990896933999181884) (lf 1622212) (lf 1622212)) (node (lf 7852679251) (lf 107759119401008) (lf 7852679251) (lf 7852679251)) (lf 3359063)) (node (node (lf 1319055) (lf 8265123242996786741326) (lf 1319055) (lf 1319055)) (node (lf 133605361377491) (lf 76969035268104) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255266875) (lf 9003074072938827055186) (lf 8255266875) (lf 8255266875)) (lf 3441023))) (node (node (node (lf 5033271307) (lf 9298023783451228373008) (lf 5033271307) (lf 5033271307)) (node (lf 7717969971) (lf 122604942589964) (lf 7717969971) (lf 7717969971)) (node (lf 1827023) (lf 1062926485121794060) (lf 1827023) (lf 1827023)) (lf 17249018097)) (node (node (lf 3422724115) (lf 7084387479601361141788) (lf 3422724115) (lf 3422724115)) (node (lf 12953559197) (lf 122606955855914) (lf 12953559197) (lf 12953559197)) (node (lf 15772246187) (lf 103359462211622) (lf 15772246187) (lf 15772246187)) (lf 3244337)) (node (node (lf 6107144219) (lf 105565330604086) (lf 6107144219) (lf 6107144219)) (node (lf 14698504331) (lf 107764958167108) (lf 14698504331) (lf 14698504331)) (node (lf 13724936103172250681444) (lf 134148203872304) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3514795)) (node (node (lf 4362346525) (lf 138553498501216) (lf 4362346525) (lf 4362346525)) (node (lf 103366625961301253300994070) (lf 5369020424) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 70926889492573) (lf 12885450816))) (node (node (node (lf 9887580933094851559428) (lf 9150566924451595370512) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 169332575715348) (lf 1004413777510744084) (lf 169332575715348) (lf 169332575715348)) (node (lf 827459) (lf 765693305882492948) (lf 827459) (lf 827459)) (lf 3178761)) (node (node (lf 1677893651) (lf 119857237147676) (lf 1677893651) (lf 1677893651)) (node (lf 11806492703664705601568) (lf 6375997488) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1957999) (lf 9002812842170206535722) (lf 1957999) (lf 1957999)) (lf 3375425)) (node (node (lf 51129505521677) (lf 117660227125306) (lf 51129505521677) (lf 51129505521677)) (node (lf 129757137682572) (lf 111063493050442) (lf 129757137682572) (lf 129757137682572)) (node (lf 113038991888536552793096246) (lf 1098976173398556722) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 3244397)) (node (node (lf 15101075617) (lf 14965932095) (lf 15101075617) (lf 15101075617)) (node (lf 136904298930391) (lf 1098976173398310920) (lf 136904298930391) (lf 136904298930391)) (lf 139104664527037) (lf 7600743184681767469072)))) (node (node (node (node (lf 106662426919046) (lf 6862972500923845558288) (lf 106662426919046) (lf 106662426919046)) (node (lf 1548459) (lf 122609640030216) (lf 1548459) (lf 1548459)) (node (lf 8191345281055680184474) (lf 666609713886167052) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105583)) (node (node (lf 11745222795) (lf 8855256894083166552088) (lf 11745222795) (lf 11745222795)) (node (lf 94902964506261946789871642) (lf 122609103093798) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892455) (lf 8707709960891962720276) (lf 1892455) (lf 1892455)) (lf 3424537)) (node (node (lf 12282175639) (lf 8855274920576303972398) (lf 12282175639) (lf 12282175639)) (node (lf 47834057990151) (lf 105015306682418) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129722499121) (lf 891816085010481200) (lf 62129722499121) (lf 62129722499121)) (lf 3244363)) (node (node (lf 8117414157133615939732) (lf 138551351017536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 62128917192783) (lf 1062972122370768988) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130805) (lf 1062960569982255178) (lf 16712130805) (lf 16712130805)) (lf 3187075))) (node (node (node (lf 13355835527) (lf 7084387473004291375120) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 105012756086796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101304989) (lf 1062926485121531916) (lf 15101304989) (lf 15101304989)) (lf 8658067553)) (node (node (lf 44533509529617) (lf 9150666008041444212760) (lf 44533509529617) (lf 44533509529617)) (node (lf 8389107771) (lf 122606955397162) (lf 8389107771) (lf 8389107771)) (node (lf 8255283307) (lf 1062942977795899430) (lf 8255283307) (lf 8255283307)) (lf 3326247)) (node (node (lf 10330573011789929414664) (lf 138550143057966) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1663051) (lf 1062954528037240892) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 108858631045168) (lf 16846332147) (lf 16846332147)) (lf 3539287)) (node (node (lf 1269903) (lf 9298239990318203011150) (lf 1269903) (lf 1269903)) (node (lf 1089990970954113218) (lf 990868890009567240) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980599003) (lf 9003074078436385194076) (lf 16980599003) (lf 16980599003)) (lf 783705504496336912))) (node (node (node (lf 11476770955) (lf 9150512881256066826256) (lf 11476770955) (lf 11476770955)) (node (lf 102266796662930) (lf 1099000914021089292) (lf 102266796662930) (lf 102266796662930)) (node (lf 53332555735073) (lf 8707854071681992327180) (lf 53332555735073) (lf 53332555735073)) (lf 17248821441)) (node (node (lf 5570256915) (lf 8855274910680699322396) (lf 5570256915) (lf 5570256915)) (node (lf 1135012671898730652) (lf 1099000916034355242) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 68727060930661) (lf 118753162035238) (lf 68727060930661) (lf 68727060930661)) (lf 3391797)) (node (node (lf 10537361547) (lf 131953610063926) (lf 10537361547) (lf 10537361547)) (node (lf 15906463941) (lf 1098986074036666436) (lf 15906463941) (lf 15906463941)) (node (lf 16913441010) (lf 118754235842608) (lf 16913441010) (lf 16913441010)) (lf 3228003)) (node (node (lf 6509830169) (lf 8265123247394833252438) (lf 6509830169) (lf 6509830169)) (node (lf 135804250415303) (lf 97859890708488) (lf 135804250415303) (lf 135804250415303)) (lf 68726792364093) (lf 15033172003))) (node (node (node (lf 1206980094371930116) (lf 9150666003643397701648) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 11437260579116744491030) (lf 1004423673115541524) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 843811) (lf 801722100888240148) (lf 843811) (lf 843811)) (lf 3293449)) (node (node (lf 10182728842672787832836) (lf 138548935098396) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1153027620231151776) (lf 122610042732592) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7449731119) (lf 8707755008982864412714) (lf 7449731119) (lf 7449731119)) (lf 3506497)) (node (node (lf 51131384569869) (lf 138550948364346) (lf 51131384569869) (lf 51131384569869)) (node (lf 44535523139655) (lf 122609640030288) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880279) (lf 9003074055346641010738) (lf 16577880279) (lf 16577880279)) (lf 3375473)) (node (node (lf 10847144907794593103878) (lf 122604941836296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16711950553) (lf 1098981670956531720) (lf 16711950553) (lf 16711950553)) (lf 9445872513900345131196) (lf 8264825971336519286800)))) (node (node (node (node (lf 1409392645) (lf 8043564121643404345360) (lf 1409392645) (lf 1409392645)) (node (lf 15906349227) (lf 129749620350984) (lf 15906349227) (lf 15906349227)) (node (lf 1810525) (lf 9002677717688710758412) (lf 1810525) (lf 1810525)) (lf 2056431)) (node (node (lf 13892968591) (lf 8855301930079440338968) (lf 13892968591) (lf 13892968591)) (node (lf 103916399648939) (lf 122610042732582) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047274535) (lf 972858889278717972) (lf 7047274535) (lf 7047274535)) (lf 3391773)) (node (node (lf 12282159239) (lf 7896071250339426730030) (lf 12282159239) (lf 12282159239)) (node (lf 15503843527) (lf 1099000916571226162) (lf 15503843527) (lf 15503843527)) (node (lf 111225898279995991730552880) (lf 972880879511109680) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3490127)) (node (node (lf 270359) (lf 9298239982621621616704) (lf 270359) (lf 270359)) (node (lf 1513271053890756624) (lf 129757338239080) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16712114393) (lf 118754235842640) (lf 16712114393) (lf 16712114393)) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 8855274904083629555728) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 62125695688721) (lf 882810539720867852) (lf 62125695688721) (lf 62125695688721)) (node (lf 1826911) (lf 846753701128798220) (lf 1826911) (lf 1826911)) (lf 8658034753)) (node (node (lf 87970662170764) (lf 95667980976156) (lf 87970662170764) (lf 87970662170764)) (node (lf 68723839311901) (lf 882810541734133802) (lf 68723839311901) (lf 68723839311901)) (node (lf 8255266891) (lf 108856349163558) (lf 8255266891) (lf 8255266891)) (lf 3309867)) (node (node (lf 14563877015) (lf 8855419035764380090414) (lf 14563877015) (lf 14563877015)) (node (lf 12175328519692063694914) (lf 1004411581708681284) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846315731) (lf 111057654333488) (lf 16846315731) (lf 16846315731)) (lf 3539291)) (node (node (lf 1564823) (lf 136353804124246) (lf 1564823) (lf 1564823)) (node (lf 8929206034056095482002) (lf 81367081844744) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16846250203) (lf 1080971123154092056))) (node (node (node (lf 11476885643) (lf 123154966773776) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376620322962) (lf 105013292957716) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 106390194929471083827036192) (lf 81367081992212) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3195139)) (node (node (lf 12013707411) (lf 8855301932278463594524) (lf 12013707411) (lf 12013707411)) (node (lf 516143) (lf 122608163455024) (lf 516143) (lf 516143)) (node (lf 1639378441600868458) (lf 129749620686886) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3424567)) (node (node (lf 14698111123) (lf 9150666024534118629430) (lf 14698111123) (lf 14698111123)) (node (lf 15906463885) (lf 1004418178912763974) (lf 15906463885) (lf 15906463885)) (node (lf 8121147495) (lf 1062970465587003440) (lf 8121147495) (lf 8121147495)) (lf 3178857)) (node (node (lf 10805813401) (lf 9298239996915272777818) (lf 10805813401) (lf 10805813401)) (node (lf 9076798002144061472918) (lf 111055640854536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 114852675792889672121417788) (lf 16107044931))) (node (node (node (lf 1155211) (lf 7084252369413516525592) (lf 1155211) (lf 1155211)) (node (lf 1581239) (lf 1099000914557960212) (lf 1581239) (lf 1581239)) (node (lf 106994141370981130044981282) (lf 972858889278455828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244301)) (node (node (lf 10470203538) (lf 9150666010240467468316) (lf 10470203538) (lf 10470203538)) (node (lf 680003) (lf 129749620351024) (lf 680003) (lf 680003)) (node (lf 16040943791) (lf 8707836073776157229098) (lf 16040943791) (lf 16040943791)) (lf 3195205)) (node (node (lf 85837127663781805736280076) (lf 8855446063959214129210) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 43435743043599) (lf 129757338239056) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577650871) (lf 103361072988220) (lf 16577650871) (lf 16577650871)) (lf 3506545)) (node (node (lf 58827831894059) (lf 105014769303560) (lf 58827831894059) (lf 58827831894059)) (node (lf 1794139) (lf 1062960569982205960) (lf 1794139) (lf 1794139)) (lf 9445872510601273245884) (lf 6420169578360718196752))))) (node (node (node (node (node (lf 90119) (lf 85771570872336) (lf 90119) (lf 90119)) (node (lf 10994736881380117200906) (lf 122607492284424) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51133398212635) (lf 134148203872264) (lf 51133398212635) (lf 51133398212635)) (lf 1007735)) (node (node (lf 1140973579) (lf 7084333434206809341976) (lf 1140973579) (lf 1140973579)) (node (lf 16711606425) (lf 105015306240038) (lf 16711606425) (lf 16711606425)) (node (lf 133056612319426) (lf 801722102901522452) (lf 133056612319426) (lf 133056612319426)) (lf 3490065)) (node (node (lf 5838675991) (lf 8855256906177794457646) (lf 5838675991) (lf 5838675991)) (node (lf 1613893) (lf 860290894866645042) (lf 1613893) (lf 1613893)) (node (lf 1974385) (lf 97861903990832) (lf 1974385) (lf 1974385)) (lf 3162439)) (node (node (lf 103914654638229) (lf 8265069192104676802624) (lf 103914654638229) (lf 103914654638229)) (node (lf 113813078204559) (lf 1062972121699680338) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306077785) (lf 8707854098070271393852) (lf 66528306077785) (lf 66528306077785)) (lf 3252619))) (node (node (node (lf 1543577607) (lf 6863008529720864587792) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 134155384815624) (lf 1433647) (lf 1433647)) (node (lf 1567320846489067548) (lf 846753699786522636) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 2023615)) (node (node (lf 26939175854089) (lf 119856968712216) (lf 26939175854089) (lf 26939175854089)) (node (lf 9224227824150619963546) (lf 129749620351014) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66528037642343) (lf 972858890352525332) (lf 66528037642343) (lf 66528037642343)) (lf 3440927)) (node (node (lf 13745439023113) (lf 113261375242286) (lf 13745439023113) (lf 13745439023113)) (node (lf 8486466157489704943750) (lf 122608163618876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17181843694) (lf 107757508788272) (lf 17181843694) (lf 17181843694)) (lf 3227987)) (node (node (lf 86441664369572614215221262) (lf 136353267253326) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 63228026183699) (lf 666609712007053320) (lf 63228026183699) (lf 63228026183699)) (node (lf 8389615675) (lf 134148204068944) (lf 8389615675) (lf 8389615675)) (lf 3359103))) (node (node (node (lf 1138699) (lf 8265006115321614434320) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 1004421473555382284) (lf 1466419) (lf 1466419)) (node (lf 1843423) (lf 972854491232206860) (lf 1843423) (lf 1843423)) (lf 17249050865)) (node (node (lf 1204243) (lf 100066027552796) (lf 1204243) (lf 1204243)) (node (lf 12685107357) (lf 1004421475568648234) (lf 12685107357) (lf 12685107357)) (node (lf 16040943787) (lf 129749620228134) (lf 16040943787) (lf 16040943787)) (lf 3522863)) (node (node (lf 1269787) (lf 9298239972726016966702) (lf 1269787) (lf 1269787)) (node (lf 15772278987) (lf 1004418178778546244) (lf 15772278987) (lf 15772278987)) (node (lf 68727597867123) (lf 120952453726256) (lf 68727597867123) (lf 68727597867123)) (lf 3440993)) (node (node (lf 1318945) (lf 138553095848026) (lf 1318945) (lf 1318945)) (node (lf 47834326425623) (lf 1098959680723648520) (lf 47834326425623) (lf 47834326425623)) (lf 68727732019293) (lf 11677491246))) (node (node (node (lf 15944059559947) (lf 8855401004873196158992) (lf 15944059559947) (lf 15944059559947)) (node (lf 169328817618964) (lf 882810540257738772) (lf 169328817618964) (lf 169328817618964)) (node (lf 1153045214564909216) (lf 1098959680723795988) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 8265069172313467502620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 122609103093808) (lf 1581121) (lf 1581121)) (node (lf 16980517101) (lf 93465468076074) (lf 16980517101) (lf 16980517101)) (lf 3440955)) (node (node (lf 15944730714125) (lf 9150449853951027707962) (lf 15944730714125) (lf 15944730714125)) (node (lf 129757137682628) (lf 1004418179181199434) (lf 129757137682628) (lf 129757137682628)) (node (lf 7986798679) (lf 846774591849726002) (lf 7986798679) (lf 7986798679)) (lf 3342697)) (node (node (lf 15100813465) (lf 122605479125012) (lf 15100813465) (lf 15100813465)) (node (lf 66526426882073) (lf 129749620228104) (lf 66526426882073) (lf 66526426882073)) (lf 141304224719069) (lf 6715299469142098378768)))) (node (node (node (node (lf 1138823) (lf 9150287701274697891856) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 122608700391432) (lf 12550758539) (lf 12550758539)) (node (lf 104576584825608357357961242) (lf 1098999263142838280) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 115457138689183988937637950)) (node (node (lf 5301723147) (lf 9150368770466037219352) (lf 5301723147) (lf 5301723147)) (node (lf 136352328237208) (lf 122608700391462) (lf 136352328237208) (lf 136352328237208)) (node (lf 7852630117) (lf 7969840197942238478356) (lf 7852630117) (lf 7852630117)) (lf 3326229)) (node (node (lf 5838921751) (lf 102266258800686) (lf 5838921751) (lf 5838921751)) (node (lf 1459221259480481796) (lf 1004421476105519154) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 70926084186217) (lf 1062947375842476080) (lf 70926084186217) (lf 70926084186217)) (lf 3342663)) (node (node (lf 121508719730829) (lf 123158187999296) (lf 121508719730829) (lf 121508719730829)) (node (lf 999912930287337614) (lf 1062972122102333528) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13872528070710259417176) (lf 1098986069003206724) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 3449251))) (node (node (node (lf 2617434119) (lf 8855256889685120040976) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943850287122137102) (lf 122604942049292) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832853149) (lf 972854491231944716) (lf 14832853149) (lf 14832853149)) (lf 2105473)) (node (node (lf 44531361882121) (lf 138548666662936) (lf 44531361882121) (lf 44531361882121)) (node (lf 35738222026781) (lf 134153237332006) (lf 35738222026781) (lf 35738222026781)) (node (lf 1621361844068098150) (lf 1062930883168501780) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3211559)) (node (node (lf 10330320810210796666888) (lf 123156980039726) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 14497136836) (lf 1004423675799896124) (lf 14497136836) (lf 14497136836)) (node (lf 7852679219) (lf 1062957271447273520) (lf 7852679219) (lf 7852679219)) (lf 3408215)) (node (node (lf 1564833) (lf 9150593980134220103758) (lf 1564833) (lf 1564833)) (node (lf 120410953375891) (lf 846753699786227720) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255135803) (lf 8707854113463434182744) (lf 8255135803) (lf 8255135803)) (lf 3473791))) (node (node (node (lf 5033287691) (lf 113259361976336) (lf 5033287691) (lf 5033287691)) (node (lf 7717937171) (lf 1062954524816015372) (lf 7717937171) (lf 7717937171)) (node (lf 1843297) (lf 1098955282677628940) (lf 1843297) (lf 1843297)) (lf 17249018081)) (node (node (lf 5570207763) (lf 102265050841116) (lf 5570207763) (lf 5570207763)) (node (lf 16980123837) (lf 1062954526829281322) (lf 16980123837) (lf 16980123837)) (node (lf 9224444023324234301610) (lf 1062952873400696870) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309873)) (node (node (lf 6107127819) (lf 8855301946572114755638) (lf 6107127819) (lf 6107127819)) (node (lf 129207314800843) (lf 122608700686404) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104933028083) (lf 972892974139195440) (lf 139104933028083) (lf 139104933028083)) (lf 3539297)) (node (node (lf 6509830173) (lf 136355548954736) (lf 6509830173) (lf 6509830173)) (node (lf 103367511432038939215151126) (lf 129749620146184) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 68727329366109) (lf 1080971125838446656))) (node (node (node (lf 1206973497100812292) (lf 8855446040869469945872) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 169332575797268) (lf 122605479264276) (lf 169332575797268) (lf 169332575797268)) (node (lf 876647) (lf 7969759133148945661972) (lf 876647) (lf 876647)) (lf 3211529)) (node (node (lf 1946329107) (lf 123155772080156) (lf 1946329107) (lf 1946329107)) (node (lf 96718788228421268288176160) (lf 14965932080) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7584211023) (lf 846770193803214890) (lf 7584211023) (lf 7584211023)) (lf 3408193)) (node (node (lf 33537050976269) (lf 123157785346106) (lf 33537050976269) (lf 33537050976269)) (node (lf 1062970471896088716) (lf 122609103339594) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16712130803) (lf 9002983983354093436978) (lf 16712130803) (lf 16712130803)) (lf 3309933)) (node (node (lf 319523) (lf 122610042732607) (lf 319523) (lf 319523)) (node (lf 123709622509721) (lf 103359462211592) (lf 123709622509721) (lf 123709622509721)) (lf 139104664395965) (lf 83572547584016)))) (node (node (node (node (lf 872488965) (lf 7084333429808762830864) (lf 872488965) (lf 872488965)) (node (lf 1400973) (lf 122610042732552) (lf 1400973) (lf 1400973)) (node (lf 9224371956933029675162) (lf 6936642381429482881036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105567)) (node (node (lf 13892706443) (lf 102264782405656) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124558541550665770) (lf 12818448422) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7449944167) (lf 882786896194338836) (lf 7449944167) (lf 7449944167)) (lf 3490073)) (node (node (lf 14429659287) (lf 9150422825756193669166) (lf 14429659287) (lf 14429659287)) (node (lf 12027736546106338197510) (lf 122607492726834) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 70926084153393) (lf 909830483788398640) (lf 70926084153393) (lf 70926084153393)) (lf 3293515)) (node (node (lf 8117414157133615939724) (lf 8855401031261475225664) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 53331750412305) (lf 1098999268176199772) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130777) (lf 1062960569982451786) (lf 16712130777) (lf 16712130777)) (lf 3219847))) (node (node (node (lf 13355901063) (lf 102264245534736) (lf 13355901063) (lf 13355901063)) (node (lf 130854635823246) (lf 122604942131212) (lf 130854635823246) (lf 130854635823246)) (node (lf 139103322218653) (lf 1098955282677366796) (lf 139103322218653) (lf 139103322218653)) (lf 8658067521)) (node (node (lf 82209907429036952849072140) (lf 9298239960631389061144) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 68723570860061) (lf 860285396771553322) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742795) (lf 97859890708518) (lf 7315742795) (lf 7315742795)) (lf 3162411)) (node (node (lf 10330573015638421454856) (lf 8265105211006091182126) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 58829979639883) (lf 1062972120223285308) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443662547) (lf 1062958370958917680) (lf 16443662547) (lf 16443662547)) (lf 3359067)) (node (node (lf 1564827) (lf 119861129461846) (lf 1564827) (lf 1564827)) (node (lf 981902380672499858) (lf 76972793364488) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980598971) (lf 1099008059235991656) (lf 16980598971) (lf 16980598971)) (lf 878297594512916496))) (node (node (node (lf 13624254603) (lf 9298086833846011674640) (lf 13624254603) (lf 13624254603)) (node (lf 133053390700723) (lf 105013292875796) (lf 133053390700723) (lf 133053390700723)) (node (lf 106389051217826615441096736) (lf 9003001976861882023948) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 9482761497348356702400)) (node (node (lf 5570453523) (lf 9297996768450533867548) (lf 5570453523) (lf 5570453523)) (node (lf 532543) (lf 105015306240048) (lf 532543) (lf 532543)) (node (lf 13429788193594314408036) (lf 129749620490278) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424565)) (node (node (lf 12550643867) (lf 136351656640566) (lf 12550643867) (lf 12550643867)) (node (lf 13624713357) (lf 1099000917779185732) (lf 13624713357) (lf 13624713357)) (node (lf 16913465589) (lf 1062968266563715120) (lf 16913465589) (lf 16913465589)) (lf 3260771)) (node (node (lf 4362346513) (lf 9150566962934502342742) (lf 4362346513) (lf 4362346513)) (node (lf 9076798002144061571270) (lf 103358119936008) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 114852675792889672658419804) (lf 15033172035))) (node (node (node (lf 9731940491) (lf 9298239956233342550032) (lf 9731940491) (lf 9731940491)) (node (lf 11437512784544503578662) (lf 105013293416468) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 942187) (lf 846758097833033748) (lf 942187) (lf 942187)) (lf 3326217)) (node (node (lf 86321931657363) (lf 9298140883638609985564) (lf 86321931657363) (lf 86321931657363)) (node (lf 565315) (lf 122610311200816) (lf 565315) (lf 565315)) (node (lf 16175194347) (lf 8707773023381373927466) (lf 16175194347) (lf 16175194347)) (lf 3522881)) (node (node (lf 85835946946058649289785356) (lf 8265123232001670463546) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 61028331806791) (lf 122610042732624) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880247) (lf 882808886426894396) (lf 16577880247) (lf 16577880247)) (lf 3441009)) (node (node (lf 10847144912192639614982) (lf 122605478772744) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15101272217) (lf 107757508788232) (lf 15101272217) (lf 15101272217)) (lf 9445872513900345000124) (lf 8855121781696298680336)))) (node (node (node (node (lf 4630618117) (lf 8264925050528321617936) (lf 4630618117) (lf 4630618117)) (node (lf 1548429) (lf 129755190755336) (lf 1548429) (lf 1548429)) (node (lf 68725987057755) (lf 76969035481100) (lf 68725987057755) (lf 68725987057755)) (lf 2056415)) (node (node (lf 7600842263877932630150) (lf 113259898847256) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001394393243) (lf 120959097602086) (lf 138001394393243) (lf 138001394393243)) (node (lf 7986798631) (lf 990873288056635412) (lf 7986798631) (lf 7986798631)) (lf 3440925)) (node (node (lf 14429642887) (lf 8265006131814288850990) (lf 14429642887) (lf 14429642887)) (node (lf 13893165191) (lf 882810542942093372) (lf 13893165191) (lf 13893165191)) (node (lf 140753663541484) (lf 990895278289027120) (lf 140753663541484) (lf 140753663541484)) (lf 3539279)) (node (node (lf 221207) (lf 117661569302606) (lf 221207) (lf 221207)) (node (lf 1728595) (lf 134153237332072) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284696) (lf 1062968266563715152) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 3441021))) (node (node (node (lf 1188959098322862084) (lf 9150422809263519252496) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 62126769446929) (lf 1004410478438940684) (lf 62126769446929) (lf 62126769446929)) (node (lf 794719) (lf 8117414146134136815628) (lf 794719) (lf 794719)) (lf 8657969249)) (node (node (lf 9731948684) (lf 8264925057125391384604) (lf 9731948684) (lf 9731948684)) (node (lf 8389107741) (lf 1004410480452206634) (lf 8389107741) (lf 8389107741)) (node (lf 7181262891) (lf 111055640854566) (lf 7181262891) (lf 7181262891)) (lf 3326251)) (node (node (lf 10805780629) (lf 8855446057362144362542) (lf 10805780629) (lf 10805780629)) (node (lf 12175256455500754599946) (lf 909834889686761540) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846315699) (lf 1062960569982206000) (lf 16846315699) (lf 16846315699)) (lf 3277149)) (node (node (lf 1826967) (lf 138552827412566) (lf 1826967) (lf 1826967)) (node (lf 1761367) (lf 846758097832804360) (lf 1761367) (lf 1761367)) (lf 16846250171) (lf 10469269532))) (node (node (node (lf 13624369291) (lf 131951059927056) (lf 13624369291) (lf 13624369291)) (node (lf 4094058517) (lf 122605479002132) (lf 4094058517) (lf 4094058517)) (node (lf 1153045214564942040) (lf 846758097832951828) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3219847)) (node (node (lf 14161191059) (lf 9150449837458353291292) (lf 14161191059) (lf 14161191059)) (node (lf 1581247) (lf 107764957872176) (lf 1581247) (lf 1581247)) (node (lf 1639378441399517284) (lf 846770192460939306) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3506487)) (node (node (lf 12550627467) (lf 9298239977124063477814) (lf 12550627467) (lf 12550627467)) (node (lf 15906611397) (lf 1004423676470984774) (lf 15906611397) (lf 15906611397)) (node (lf 8121147479) (lf 1098999263142838320) (lf 8121147479) (lf 8121147479)) (lf 3211625)) (node (node (lf 10805813393) (lf 9150666047623862812768) (lf 10805813393) (lf 10805813393)) (node (lf 9076798001593970114710) (lf 5369102344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792886373586534460) (lf 16643981347))) (node (node (node (lf 10537279629) (lf 85772107743256) (lf 10537279629) (lf 10537279629)) (node (lf 12953510041) (lf 105014769303590) (lf 12953510041) (lf 12953510041)) (node (lf 1925351) (lf 990873288056373268) (lf 1925351) (lf 1925351)) (lf 3260685)) (node (node (lf 10470228117) (lf 9298239962830412316700) (lf 10470228117) (lf 10470228117)) (node (lf 1614019) (lf 129755190755376) (lf 1614019) (lf 1614019)) (node (lf 16040911055) (lf 8707854088174666743850) (lf 16040911055) (lf 16040911055)) (lf 3227973)) (node (node (lf 85837127663781805736230924) (lf 9298167921729048674362) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 100948774286038799349235726) (lf 134155384815696) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2039929) (lf 1062952873400860732) (lf 2039929) (lf 2039929)) (lf 3539313)) (node (node (lf 58827026554891) (lf 122606955347976) (lf 58827026554891) (lf 58827026554891)) (node (lf 51133398278219) (lf 118753162035208) (lf 51133398278219) (lf 51133398278219)) (lf 1056891) (lf 6715317483540607893520))))))
set_option maxRecDepth 524288 in
private def p25712 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x69a353c6ab034d1a9635381a68cd31a940d3400d8cd20032332c66500191986330800c8cbb197400646598cb2003234ec1cf087e116c3a2879d0d3a052c0bd879b0b4e176c3a187a90dc6098c14c429585b20a5214cc2d905310a6e16c829a881f110420743cb88860f2a1e7c443079d0f3622183cc87a3110c1e8437f888a0dfa1c1c44507050cfe17d833e86870bec1a1433d85f60cf21d5c2fd0755116621f845888af10fc22b4e8b83b63a2a27cc2e109f137c62248df09cf7111c73d4e5588963952737c2e11cdd39e61828e789c87076472146b7897e1ada71dc5411c7537e617b8df88b5f0b642d74e1785f2385a6f6c2e11bd9372e2188dca84670b9411944138892104a1a8c30306a10e3e226838e871b11341c64393889a0e4a13dc2e304f50ed618283b485530b8415442a385c20a8a150c2e105410ef618283bc876f0c141db43df88960f7a1eec44b07b90f6e22583da9b930b846e4432786020c9a1ddc30507750f5e22583d687b3112c1ec4463888e118a20dc4490835105e2248416882b112420a441988921062230c44708c1117e223845e88cb111c2324e8787e63a1a73ac3051ce90b460f082d09bef112c6fb4e9382663a463a386958f1e1a52747c0211c051cce3a687328dbb1e3c36e4e8d82ae06423c2c7030f0907960f082f48133079417a40958132025400a4e8b887e190c22c4e8998fe347c0b78c308f77057c3dd43b9860a0ee2743c1171cfd1a8e37c86a289f316dc151445d887e117227bc4f909ee121a742c7470f1b1e3c3c64e838c26186c2f943b98a820ee2740c15500f2064273fc44b0af20c841ee43b981ca0ee273ec44707ee079c3248462854b0b841524e7b87ee079c23146bf8972012c23e82050eb61bac35f4e7981be0eea73bc44b088e0fea73ac44908960ed2491c23d124539ce4798973055e264a738c30501be0ee2737c5b7054939b618283b89cd70104734c7650ceb1d0433a4e67811208ba153c2e1054d399617085b7054d398e0ab81969cc318c42a585da846f0b9411b4e599cb2396a72fc48d095908060f8804b0401397611984fd8a0213f42434e5b83e2012c103430f891a0c3a72ccde30cf1395e31985da9cab045c1ed4e5385c214d429c82a89bbb0bec25f8ddd0d6d0c3600f830c9ca306a40d981449c9f0b8429a853905451ade0f88053040d0c4624884b905ee07c4025801f040e1adc18847038e821c0a726c5ef0aad1b06382868f8dd61a3a35dc65508c91a1632585f88acb0e6c0ec863f087e13c416e808905221d0c3a487a90ef61a9436087a70d0a1de4724822f016e02e428d851d03f61274014804b002e12e424482070d7a1aec3a087870cca1d54358800d08fa07dc0848565034e183c0a385a1054d392e32a81ed05e9392627882dd047a022411642d185a2391e32582f49c8b18dc1764e43887e18fc1cd845a83d307a417a4e4185ee0c36248830c9c7f012c7084de1891e378271ec301089a112c19344678caa119a062c053040902fe06281ad017d119e22381ed08cd38ee07283bc84f30b6c13c4e3980360c3401e8e378cde1bf271ac01b002e310a719c01b061938c61808035013a0c9a717c3e5115d38b63d486c09c5706bc0e080bc9c5310fc22d81791c4f1d14712c79d0d3916ce2d985b1090d388e26285049c4305342084391889a02741c84e1b887e076c70d845b1c3f1bd43a5c74d0e95387616785f49c37076c17845af8b5e054414c4e198a82039412c419b8a66121c2b88552833306640d4819a9c1711f470584de9c2f128401983188cdf1e5c3374e15824a0102709c5cf09bd384600b80af00dd383e148825a9c1b11f4705c7690f2a1d42704c51309b5381e2888e05896e136a701c2f70621380625c84da9bff144c2554dfd861a137c6fdc6ff0edb1e1c3b646b79bf61ada388c7111bf71e5437d430985ee0c226fcc49300420c426fbc57d02420f6a6fac2fd0a5a033c1d5468d8ee61a326f9c6970e9a1e426f8c5b5082d1386223846689bb138423584dc8a5337940e2813b01f1148e29186150a5137be25b84de9bdb16fc1514deb890e141429a862c9bcb036c06c81c48d5b12b42fecde50d590e462818390846b0b9411a45fb8bf618442fe46b5889a0e42335c66b0d6937a6359870d8e821c326ebcdd70d6d1c1e3ca87108cb7196c3834de78e0e37963ca875c9bc71e5435b47138e121c4a6f0c5d109bd1ca63ae87811bc1198e33187288ebf126c18b465f8cbe1d7a6f0c4ad08e21532384c65f0e11377e2c38c369bbb0d046edc6670d7937663888dd78f2a1da2357c7970d5d1c5e6138221186908c617282308ccf199c38b4dd58d5e1e5c35c4dd38f2a1ab26e8c7870d75373e24e84ac9b9b037c07e411d8e921dec34241198236047c00a4113823a046400a41118226044400a42f585be0bd26e5c5b502b2105a6e4c2c303c20bd2177c2d705dd371e06e82589b8b218442e83e310b1370e06e87cf8a7209623e4c1ab0366065a3e1c1ad036a065a3ddc6190c22083c15347b98c3218440ab82a48f6f1edc3e787b9047a1f0a3dbc7b70f9208e43dd4dc18476205611f88149b7f36fc28a85111a4136fe69185191b1135c66df8d0f0a3235c26dfc5150a2234323dbc23b047e1eda6dec23b047e208a6ddc6170c22058c20b430b85ee0c2a6dcc1db05d9) (q (ReplayFast.packedGroup 6 0x134c57689730fc21f7c0a5839103fa24cc0bd808909e203c408688ad04fe255a269c23d12e60e44499410d8b4e052c16c86330396092414c86e90dc61b9435081a70f321e24766817d021a15242ee87ab0ad2019c034800d09a61aaa3a0c4ef011611142d3814b05b218cc0e582490b5e1ba437186e50dd61a840d387990f121044766817d021a15243d58569066e0ce40348dfc84e709cc4e5856d8582392a24fc7a502f90a6e11e8e57128109ce1cc8273139619542338465085225cc2d389a70396052c1c881fd02f603c41fb88ac83fb1a6c371829b03e224cc3f089c5088207f21c8c39113890f2635086e884e73af44b941fd89e202242d382d90c661a6c3508e2d0dc61cdc33487570f4639243bd8299081e09cc24f85490f5607f41e4856c8723052c719839103f60cd43a04ebd8c66072c05885150296169c75e817c9dcb1a7c4b3c6d704dd237e0a080fe8ab315644b388df11fa203c1cd8e57118608f4436496792ce2182762c48d1c05259e2ac89cf12ce264a411c0291045259e2128e430e8a073c71287470d2a0e6c762886d85823462411c49d1bf9156631a85591096266c4b388df07361a76212869c8ab323cc31a843f039e10947728875107e0b640a585a70d3a0e5442a886d104613c4793883104920a6437486e50e961a843c4845902f615647924f27839e10fc13f87f901e205ec34d8e250eae1d142ac845907c20f9443481211b713c962b583e101e221a43fc8f23822e36e2436c3911c660cd41a281fb10da0a6c79184109dcb3b944e7474185361d04791c6eb0dd13b96212863507363b92790c1b508313c7e32f87529d8b08f41608ec5051209f4447890901e204140bf80ad025d3b9634e89729b77058c7728dba9caf0b047624e33813a38ca2a4c5490b46395a78ec06f0d061c1278dc7051c053c6633286bc9d9b03bc7664f17895a3c5632f86fc9e2718842fc4f11836a030a75ac5b51d693c3e18f838e9d3b076c74e4f0d8906154a785c15703f60a9a784c1dd032d3b9e35086f49d8b3b1410482f5035206b47734f07835a0bd2782c15302aa0052781c7750a353c060ab8e649d23117474881389dff184c30d85f89dfb1a0c3b84efb8aea18b21c0c4f5070114ee29d862c8ca7194c17a4ef989ea08b277bc1e11cc53bd637a874b08b93ba60ab8ee89de702141124ef18b7e0a9a3a4c4f10e861d2471687791c92146c0fd84d104493bbe2da842b0bf13bb629985529dd7109431a845a8133192c04c4ec58412184430a82a7036a3b122b2c23d0ac93ba61048ee79d8a18741534ee59c320a92771c081017d15b62b6847c9dc30bbc2ee8edf8ee61bba76ec0f700293b6e38e875a9db31cc41e844378c9210da76bc43503c61aea76ac073095a197c33d4ed38cbe1daa768c3350701139e27385229d6710cc3248eb29d9f170420d4ecd829205ea765c39b047e3a7274cc4ef1d313b261778ea3016d3b1e2dd815b04a60aa2761c4f104763b0a762c20904693b0e753877f0a353b0634f869502653afe274852286d70d441b54ebd8bba1e9635187a49d7706b40dd8144886f078c21b84649d7310cc2324eb782b2106275ac34508313a7e0e78e9e9d6707b42324eb18692018a757c34507213ab60f18e1a9d570d140b185c108313aa60e7845a9d4f0734752c64105dd3a8e34386f49d43190c1774e9f9c86389c0be4e9d8c860bbc74dce1f08b53a6604583809d2f1de428e477f8dee1dfa74ac6590df507ae0f584649ccf38943494e5d8d2e1bd2722c45b1c731d2c3be4e338a0608d2714c7730e8938861fb81e709c1386e21a84649c271c0c3544dfd8cca1aa26eec1a70eb536e618d83dc8f6718d421284588f631b8c14c47af81ca150412d47ad802203f23d5c5db091e17722b2c2e10ac91afe0f886be8f530bdc6fe479d85ca39723cdc1cf1c511e5e17b8e388e53122c3944795891e384a3c7c2d71c350c3e00d830e8f0f014c6ee477b85ba399a35dc4470d751d7e16b8e448e9b0bdc71940c5897e03123a0c4411c411cee17c875e85e30b5c178422d85ba08b2101c1f10405081e0f88206840b07c4102445b887e116a18cc2f9063107de0f781f683eb07bc0fa41f983de07e2117c2dd045d0d0617d834084ef0b6c13b427585b609d214bc2d9052d1be616b8db885db0b5c17642eb85ae0baa174c2d705d10ea617e83a8862f0be418b440d88821032208c44108210e0622283808d4f1be435346f78df21bda370c6f90dc11b1e37c86c68d331be434c46898df21a220d3c74d034d1a863a686a08e3b1d3438e46eb8e9a1cea343c74d0d0d1a5e3a68696801b1bac00646d18dd61b42341c6eb0d0519de37586768ccb1d0433246818e821a023bcc77b0ef11b0e3bd86c28daf1e3c36b47318f1e1cc23b9c79d0f351ce63ce87388dcb1e7437246d58f3a1b523abc7a90ead19a63d486688e6f1ea439b472d8f521cb238dc7a90e351b8e3d486e28db31ea436c456d8ee615b23c1c7730f051cfe3b9873e8e2b1e1c38a46cd8f0e1b3233ec7870cf91c863cb87208d971e5c36547518f2a1d4232cc7950cb11c963ca87248c1f1ebc30747a78f66183a3c4c7ab0c1d1d6e3d8860e8eb31eb430747578f4e183a2b6c7890ad911f63ab847c8eab1d5423e47538ea611f23a8c75108f91aae3ad847c8d531d6423e41a78d52) (ReplayFast.packedGroup 6 0x3e26244849b0a223e1e2558ed309b5214e29380c10a3202c442947138e260d02443c23d047e221a7c2c04b009a2af45518b3e9f07006c7018e37007d3e0638686a89eff0b84171883d049220ba7b5c0171ed53df636e86a49ef7035c32c4f79820e3cb47bbcdf302653dd611f823d12353dc601580409ed702b401f4f69890615427afc1251ebd39c629b8e709ecf004407d4f1f85c20b8c5aa85251615015602a8212955f012c0374aa98cbe12aa551c2e105ca2a5e266806104252a4e78f84ac951712e43a84a87897e0d024eac3e913a92a0e1d4870b8cc61c2a4ecc3e513b121961f383e910c921a643487f907ca21c253fc4450126069a52bc51109b528b602984bf068527e60268072919706441b0819484bb03942a0825c8407080c4658a2d002e27e2465ca830406000c17082e30446085c10f8aa914fe2a2c25c88cb14ae1dec5438293040e378c5518769153d080e1018a57152e080c10f8a2d15062a4c554862b038218640d789f901762a8c29080ad0a26217a54fc4891c112a5e54588cb85c20b8c4654a9394ae0b8417182211516232e132825f155e2a1c292c53904ad080e17082e30ef62a1c1018aaf153e080c55782e305c21dec543852504062abc2478a9705c60b843bd8a8705be0b542e18a93043e29fc5418a2d0972012c26f876f0d02232a54bc203155e0b8c170877b150e2a5c54fcaa90442149254bc2e305c21dec5438203152629fc0b28aaf09722a5c10f818d145a2a7c02587951dfa01ca54bc525155d2a4e55782150a4b0984545420385c20b94101852502ca2a4c53f8217145a01cc023804d1ecd2a4e0b288cd010a28b2466c04b00e5149607f828d01fa004c466820305c60b843bd8a8705ca154c241821314fe27e42928a2d009601bc0568a828a4b2aa4170862b0c32087c0418a8b15060a4c54b85250a2a02cc41e48cd844628b410c8a7f00962a0c10188cb80de02b44fc420385c60b843bd8a87035e06dc16f86791bc63da45458203155208641118a7f150628b414986b704022a4c1ac8a9f032e05d4466823b057613a427588fe84073da434187710cf2378c54582e305c21dec54382df119628b410b8a8314fe0a4c25c86b704062a4c7b58f71153e17544b4823b09b93dc60c58f6d01fd3dae26886210c320d6c2fc48cb95160b8c170877b150e232c54f8f7114fe3dac21c82e105ca155c2aa848304263dce009828d01f53dae17082e501fa004c1098f6b0906170c2aa4f7185263dbe25c8e5a9ed713747b58a829edb0a342ab48cb80ca134431082e10c3206bc0db82e3083a05d42ea81970bf2232c12488d69ed31a0c3b882e105be08845548a831ed20b542e184dd1ed7145454b4f6985a6155c33d865f0afe2a0c1108aa91546122428984b09ecf2a4c26682129ecb14dc2a94f63831603f27b0c5eb0aad3d7e2bf828e9ebb126c18cc02b06313d6e24d8e5e9eb314c406b83a89eaf037c07d4f398b86059416a4e798a6e39e2576c4f115d93b261f38f388fc306b40da87e09d0b19040eb823f1d9114fe1d883de8a7714fc29d42778ac2092413b459188b23a142c84f5581260e027a9c11702893d46311852083bf02040ef81969e9f00a400d80411c6e0c2a7a6c55f020e075409986910e5a0f447a5c31306593d260b185c1082d15b631a856c9e7b193c79e4f4783ce3ae63248eb89d473a8c1784f4582963d0e2d382989e8310cc7a046bb83da1aea7a0c64909d60b242fc4f3f8c6a107c22d4f3d83c6118a79dc2cd05e93ce6083855f079d3cde36e86e69c5338a42ef4f3588462732799c3e713713cc609083de9e5f075409b4f2d8abe1632795c1d31e530aec3af4f2785c2055c0e249b382b20d2c20c473d8b4a190c0a884110e7a1bdc37c49af934e0e5c43043cd836a0c4c1c383cd073e105242ac85513be21d41cb89b290ab21541cd8399135d2156438839510a93c96281809d07251e162498e030f0a153278bc1551d63025c758434d821e0d32781c1871bc93c0678b8e029d9b0b2c7804ea183b63a82760c1571cdd3af629c85529ccf1d5c781411d823a02da36fc10f0ad6069c36f82789b7718446dd40a782960b640e580a702ee028c056869b8d4a1a5409740a78d3e1a6c34a8669014e04ba4b9c97302ba095270dc02903ed134e28184d292e738644b982569b9305ec0cf812e987f03c40e4817a97e316942ee4aed847a146a4bcc6970dbd0f26760817e87230f240bd410d821a0e444c949738a7e105a4abc08510db0b1c7314391872221823f0c08503211eae12485ae8c5f092414c43918722273c6e4862f0586392c0428e571cc610744e589330736390c3a4c23d0e9115a6087856887230e4432a8e1a8723273c166827d0722272a3bdc0dd04a90e46042897312ae09241c8841d083e065c0ac89c487230e44721842f0e86271437185ae8e8304841ee46e9822e0f72370c39b139515b622c8e290bb515a622182d90ad609242acc2790dc21e9a2a4c095046d134e04e82368723347c0428c3f015a2fc21a6c56b04f1043647988610ab2273c086899285370d340b0841884e70d14139427f9cce05da086c10d083a1aec4e542738c22185420c81b50d690436139810d0ada0a6c436410d84e6272c32a8465085207f408689c512e61f843ef89a70e8209f44ab41fd8b4e16944bc410d8396))) (q (q (ReplayFast.packedGroup 6 0x33c00e8447089203d41328165166617c421d43b988960ee280fce3b203d37e66fc88f786be2d3a10ecba1173a23dc566821d205229e210ed045204a2dbc5d0804d207e2d3c2498e030e0a1a0c0398175043a2cca822c01d003e29e481f8b4ea08701941b4503fa04a3fac81acb8516de0ffc2238449089a27044d08b7b08a20dd45c6832916c123de8128b6f11ee25ee1108b9c91ef07ec20e8ba100ca187c30b8447036206e42248b33054e065c2fb81750ba625ec47b829307fe2c5c80b8b84a0532e741329028a04b112c2249025170a113481a835100260eda81ad025170a120c73a5025889a11248128a4d00ae0d441ad8b9306ba120c30b861f206a087c2fc5035973a021481785cf0aaa2e82817c447089223d44e384211399409681990090c52070c30b81b1037201948178b9d206a2e4c81f9025032e0b3457d82350a4241042e78f6d174141064ca89d1047624d2812d0092066409453c902f173a40d45c9903f0c3e06e48208b3301fa0374154828905a941062ea817511e940fe804902514f240bc81a861f0c2e17e42f982d3207540f624887a8a077112422680fd00260d442419037851a154a81ad02514f240bc5ce9033159a12e417e9035031a40dc2e185ef1742123c1a984df169e40e63b78703061940de2238449087540d68198065044940ce224844d00c301842668350a063037429c825aa05f112422684c306aa2dec1a88b4f008e007c18587050d0601bc816c0b115f540a61108b32a04b033c00e9025173a0d541ac8b4f172605c407a868d0e020c2a812d02520522d3c0748065038606c40dc8a1b06a6064c5bd80bd205702bc4035029803a033c17e86c106194096223844902ca05c40b78b93166640945d090278bde10ea812c16f166605c45c98353169e2dec6fc87050d06286c71f82151599408e2e1843aa013070c0d89009149a2dec05e8a1b015e1fba1dcc3b9203f098c58b5009a01218a430b8365203d408622488a6a03f2dec28f901d888e113444fc8a90123227c1ca88aa811f023c0488658a01340245c98449203a107c453501d888e22a27fdc23f1ff5406e76f85d8a01340244575011815a1f8a804d00920222e4c0d881b9043e064c80650199cee2e32806c4470892403280bc44b08923f92804d00901fd405613d828ea027037407d50118c3e185c807c4eb0bf1403645388a9084221fa805c5390aa9402630f8617036206e41698197044617e277cc0931df102068048b93089611244db84471372108447581c303622dec8028081017940262258447137211344cf900913760e545bd50098896111c4dc86290386185c0d88b7b0a3e40141b280bca00f107c4db46c18d8203d2802c44b089a267c1cb8858a00718a430b8526a00318a430b85209fff3fa45c24ffd8cfa19c27fdc64109de075c1cc8ff99d2e0bc271cc63f0736390c71c851c9fef00a43cb4e979d2e1bca7fac1db0c86169420f82bb1e523fce76f85da9fdb29342468fed1c061bec6e98219146e28bc4fa8a331fe31274014822903e93fbe22584490a5614b452280df07793fb600d89f49fd7112c2248fe69fd314dc73a4fe781be0eda7f2c3051c753f8e0c6843a957312ac55c803e9fc323d47efc41f11d93f762e08163054d3b8631b85a51dc13f6e2488fac9fb30ab413185ae9faf3c54255486590ca21a27eac03303e915660fa81f709e615842ac4fd38dca0a627e8c477075519fe346867e9ea319347a8859e9f9f383452b4fcd8b6a104a7e5c0af00e93f26026806e81ab0bf406a8fc78092196209ec143027a07127e2c49d005207d27e0c04d1f813f0e24d802b062d3f0625b83409f7f16dc2fa4fbd893a386a335c66b0d553eee24d84ac9f731abc32e4fb7896e37f2798c57d1e613ed6107815f05411b360fa82450d9a1ac27d9c64308b53ec633486ec9f5f16747264f938f1a1b9a78fc0d70a620eaa5d1ca7f0eb52e7e023821295a704b40204ab9847a07d2531c4b909bd29762ce855294b716742ab4a538c7a16341788a318dee1e4a4bdc97b12fe108446b4a299c6e0102512c66b0e090156529820303de0b8417182e51f4e015412a8257002614ac241821314523c7c56982f7097228945d18b9e94530b84171825504ae120c1728013042601542688fa71f4a080c310862b0c3228c45148a5b043e17d45318a5d14ee14842e882290a26251a518c2e105c6095412b848305ca004c109852b00aa294c5188a3d043e099458f4a319462087c55c4a3185ee080c0f78a31097227cc5d18a4a95730bdc10181ef04ca2ae425c8a0916622e8e187849d1c2501565d18faf149e0bdc10182e105c6095c2418055143e2e6c57f8f93159d3ebe17b82030432088c51889f3149628d47c9c029061e127411486fb1ba607d2529ca530926123c5d1cf931479294e17082e31e3e12442928a5304462e8a7d6ce031bf6136a7d5c52b04ad3ea60148f829f4f0b8417185249e3f091c78f4fa585c20b8c3bd42438452090a02ac2e105ca01527d1c4b90f293e8602683ff06853e7e24d802b095600fc1cc83169f3b14442554f9b89363e5a7ccc03f1cd212aa7cbc51909552a8e25c84b715962a8c5b64f8789723e1a7cacf950036005c51e4f95941a007c4f94f9384462d427c8c06f1f1f19ec337803e9f1b126c2554f8b9dfa37ba554caa90ed5) (ReplayFast.packedGroup 6 0x2d7a1b4c065038606c405e83291fd2113406883ff04572dd450a855d16b9034603281c3036202f42238449089a26844e0885b072e284c0568aee811f037412d404f83aa1a9c1b4400596f603445c6822b011e2d3c0278fe9170a00140928447036206e422484111726142c2288a7913820ffc5b780ff06ae065a208c005011e2d3c0928361149a104407f8165154a286c0148017015e3e3c7e5456787d23cca208ca4d01a22e341158b33000a111c22581b1037229e40c8816f082115760578375109d08ae027808f169e3fa45c282fd000a04942858a7901f603fc06380dd03122c5c52681f31436005c2ae8b8d06522dec5b080af005600fc3368659009a012c115455d8aba2e4c50d850b14f2001409280ff031229340e184470362159c1f28b7b017a1726057885c8acf111c22585668a17142c002456796f611444dc455d809e001422384490bde10ec0c68a790a1703445c6812d1435104647583e511dd023e068808e86d30ddc22987a6845708ac5b7421d8066128418b40d1809e111c2258005024a16741fd408f860e0cca040c2851b85013e0278b4f01020d845c98ba10c52187c30b8447089a2dec1b18b9d0be6147c2e789cd13520e544e84081949a013c5a78ba10c3e070c30b81b1143602045b78b7b017a0d4c1aa80af17262e742f985cf10c502060408a1b149a013c5a781c303622dec05e80af06ea2d84068808f172618a430b844710ba0e541af851f10bd07e62258449076e39d400884811c79023e20e83ff011e2e12068c3290a15023e5c98a4d036206e47f58a79032605c44034081943629340e181b1089a2dec05e80af109d013e027801b1435013e5d08493000a185c22386251c061bec38087250f0602041b4852d01a2033c1d4821d0a9a03c41328b33011e07e402783e107ca167c4e541f98b9225ea047cba11726173c4bd404f966616942e180051c061bec39283a9020e1c1434182f713e2111c21e8449089a107421d841103f2063c5b78a4d009e01344d187d500da0cdc04786590ea2074435283150ace3b62208c40902a22dbc819835906b62b345ce8311149908ae8198acc809f075422c87470e861a5439b8669026e104402780a100d908760028ba106d214b42498e030df61c9406880cf0752049410e41f9a0660d6c56688cd149903463938a7917420da429680810926380c380873f0df61c946e98307000a04942a5879717260ffc2018b6f20662b3406888f7084d034600283e91e9a00141f4863b03aa27c421e83a90012034409986910d2e19a43c8858f0aba1584552822b03f11e5e5d08005024a1e5c0c68b3304c2404c58b4797800a049407f472794f22e841b4852d0102124c70187010f061c143418005024a15343938b930f2e2e742e88b3313ab063407f479794f22e4c00281250f2e23de0b280fe8f2f0d941ac8a4d16f62dbc026902d00d91c9e224844d07fe108c2e78b6f173a0d742618351149a011c03943699742112c224836881032e84225844901020da61b48b848e231cc4352450b800a185c223844b0c4a11245c6859f0a1627644eb450b888e112c22483e713a90da61828e3b162e3fac3cb421d8afe0f9c80c421b820e07541f286351d261162040cba10926380c37d87250a5a0eac0678a79018e001409280fa800b40945b7821d096e2bec5a7808117260da45c283ff0e4e086c5d0852d0756002c00283430e22390210dc369170a02045c9902516de0ffc57d8b4f043a1c9c78f8b17043629e42858dc28e4f12dc39386630e2a1c041a180031c81142e141900884372bec5a7808117260da45c2902516de0ffc10e84b70042033c72086fb0e0a1c1c3478fa1068603d4526805302e62b3410d8b3286d302045c9821d15f62d3c2258449060a38ec58b8feb14f200840668e410e0a1a3c07a817102e6293410f8b328103107410e84d10c52185c225844916f6147c1b4850b010223da3cbc26314f1020604083a31436087457d8b4f092240945b782fb00361d3437d8aa503de00a432c450b843a2bec5a78491204a2dbc223844d000e0ce44d189a50a16145471c879714352bee57d83610c52087426886170a3e2dec0e18447036211347ff89a313920e6405e885c9fff18a410e84d10c2e147c5bd81c303623ffc1ca8397017a217a7ffc1c3036211344d2839b017a213a1b4c44d0892268422389c10c52185c5bd851f06d12bee7ff8b8515f62e8410e84d1204a2dbc30f861708922e4c2f983ff0b9e271a7ffc44908962bec5d08feb14f20bfc80f4afb9ffe40a45c68a1b204a2dbc10e84b720120fe41948b7b16c20dd401585570b8640d402180b315f540d633686710cb61db418b846909bd40a68048081037e06c41f083c116c22a9450d814500522dec8148e3d002203f481a8017010a293281ac0410ce219f40b280851f962932814d009090240da10ec44b0892087447bcb85060a38ec7f58fe9162e29e41318ba086d30e544e1421d843a29345ce8365172640945b783ff0386111c0d88449089a27044d08b7b072e030c42d421d973a4094032821d11ee0da447b8b93204a3fa481a4851815e0dd44284df980ca06c40dc844901d205c40c983ff11d923de47b85eb060e155c1dcc59d066508765ce9009043a2e4c1dc835f0be3050419943b9974229e41dc8b850be21a343808df88be3)) (q (ReplayFast.packedGroup 6 0xd7c0328005038606c405d847b01a22dcc2298b5681a302b41af841d089617ac068867b08222d0c33787210a3201141ce8867043621da23dc35f144e10445074453809a0014246841116fe380c0588f1c8823123420880d08747001458083a3080b14645be43a3960201940e181b1144602ec229433f809e00c400286290c2e1344290833f1fd6101423d83a30a22144c577447b896e12245798e090ede1a047e480ad14290e8e25b804d0912185c0d883a3160a042417a8add1322136c3b78681057201ca1d1c4b7009a0bec24484470896112470487690ede1db438386811f820d0c7e480730162059421d85c30fb626ec1d083a30faa382c3308495004638f45ad4453815a217a19fc6290c2e134429080050062013c19f840595ce144c5738065038606c45b283cb81820dde058885e867f00142448447089212dc19f86830ee2137c6f08e090b863f8c56e433f8c52185c2688521000a3f2419f80ad06ee2bba1d3c44708921c1437f8683074d0f1e1ba87690e0e3f021d3c76d00e6137c0b2902286ef01342448e071dfa384219fc489088e284450985111c0e1da43b787070d023f047e48397139105b60148aac821306342238449204d034622384490bd610ec0b28073119a013410c8ac080db076c32182f11c3e3a2a027ca6d009e29bc1ba8a6f00ca001431481c30c2e06c4226885314bd013e5368031000a29ac027806d14d203441af8a7a81a329644fb8029002e07e453881ef009a0bec1db8489096e03443ae8f9d14dd034632c83a70ea101b60188a6d009a0014246801f1c0601b453d84b701a2170c084406d803e123470186fd0cbe1c14341844d076e111c22484ab02da10ec0b2806d14de0c561cd8399134505b6246801f1c061bf432f83b714b212b42bf85eb14fa161c5398e7714de27dc09280af1fed034637f876d091a12dc06884d6821329b40028a5903de0edc00f848d1c061c0c17d86a90a561bfc3b686fd0cbe034426b84a90a8e15fc2a88a7c81a3144c52f404f81a229a4002804f13ed03562f78554809f007c2468a5903de013417d83b713ce10f4014804f1c0629f437d86fd1fd2374c38386590cbe29c40fb83430212035c25684ab097a18e42ac40d193ee019400286290386185c0d8844906be29bc05e8a7b0a3e02bc288886a809f122c0148017009a380c37d87050dfa374c38386770cbe07dc0fa8343067e00fc25684ab0ac2024c27884bd015e161476d83828063019400281b1037210f4068804f14ea29b44f3819314fa0bec026848b01aa29a400f8e030df61c1437e8dd30e0e19dc341865f062a0f841db8031068611ec25d84bd14b227dc014816d0cb2397c02081f7021216042c28699026500c61db848b003e380c38087830e0a1a0c37d865b009a0bec4f3844b087a11241ff840514e20c1471d8a6103e614bc1bb85810b0a1d4425d83370eb61ccc1e383cb079e00c418b43c7888e112c22689ab084223921dbc49d14b10dde297854d084601ca18aca7d14ea001430b84470c4a0c5206aca7d000a185c223862501aa0c56539859f0b0e08ae39389cb084223ca06ac0d514e20ffc5378065038606c4224844d065229ac4fb80bd10a1035617f804d05f6112c2248e3b14c239d41db81f30902031c0088e3d13ee29ac537801706ea00ac32e87091f85013e0688065038606c4226845320863fac0278377078e0ca405e822b01a2114c821804f07fe0ddc1e383e100ca00140e18447089606c421e8449089a27044db89a10fa60504453832903aa041c05e813310b61a541cb808b0e8e2dfc5ad89ed14261a9422e8315002e03542e58728878f3fac30b86250892167c1e3855d088e272c2288b74878f11242ae8b8086ef114c0689043009e3fac1b48447089611241bb85c917210dde03280050b0e0ddc5c043698afe26ba027c00516e60da402783c70b0e2da44d7c1411ced013e7f58b6713d601940e18617088e112c0d8843d0c4a1124226859f02822d941948b59142202f4057884f0fde217442d885906f2041c2d58403078a013a1e3c0650386111c0d8844d13962d9405e89ae86d30da47f58b6716e614b4002848b05fa25ec03289d70d521c3433a8b6513d601940e18447089606c421e84490652284405e8b59002e02bc42c802b1f860f1c1e28379007a217442d84030802013a4ebc1f1158208641b6497b893a2a520b6c01f02da02ac03646998d321e9a3eac3a3062a19623cbc49d151d1cde7c7806c8e4f11244e24407880e10146ee45c997120ffc4e083e3136d15761ff89c488a73fac5c1845316d5142e24e8aa081a303448214455803e01cc208c6831e3503467f480d106d210445c18453809a0bec2298b7900ca070c0d88449154202f450c81ef0052401400b80af007e216c33683a30cb1114e5bc80650386111c0d880bd0b922862208cfe900ca070c22381b108222e045ba8451017a172450a441180ca0dde1ff81c3088e06c4224844d134227041bb8397017a216a1bbc4470892270422589b716ee0f8c1f289c5051a40821b4c0650386111c0d88b6916d62d9422880bd0b922842068c0651fd2070c223844b036210f42268329017a0da44f58b6716d62d945088b5901a202bc201840110ba213c42c845308aa0ddc1bc83c5078e37721b4c065038606c405e8329089a0da45bc8a190aba) (ReplayFast.packedGroup 6 0x70c30b81b1043e085c0418a650bf2297c11a852105ea1754289899d128e08e443b4031801e00c41118a428063003c0188223145500c610c8221000a18a430f81c30c2e06c40dc82a700620da41bb8223146628ec51b82350182149c17a8519070240c451c885f13220a4c11c8914870306c40dc81971476187c30b85f714aa174c817437786c629221b4c223147d00c61118fec801f0014224844d006240cc007835909860d541a8804707020ddc5648abf04423b141b48aba8703019400286290386185c22381b10372112400f8b4b16862b840608527044202c428c886b10de065c210880c86ef112422684c306a2011c1aa8359000a0ddc5bc8b4304423b1459383698e0a1a0c1b44377889211342618351008e0d541ac800506ee3b143828683155e02c4110807315ba05d457b437780ca06c40dc8b4b04422c840cb817506ee02c4570437780ca00140e181b109d22b84060851910190da60ba8072801f00141d1800f00ca18a40e186170362147c53789f7017a1444057885e85b311444e441fd884605b621289c0801f00141d18489006240cc200800f1fd60ddc1b4800500620e8c200800f02da07f4819838115aa122400f8e030dfa197c81985871586144425841fd800a0e8c244801f00621004007816d1c061bfc3b687050d061bec6f182f706ee0f8420e90330c2e10f4312844903e2012c25c83810cc23dbc03787a9119a136c3a8859f05b20a440fe814b056e072c284850f093205ec35187a686ef3fac244903308ee14ac1d3801f1c061bec6f183770a5a14c41c08b1d15aa03747078f6e86ef122400f8e030dfe1db452b8b7482db3fac819816d074e15641bb8ac48ab340cc296838106ee2b521d3cfeb0c3e06e45a3852d0a622d5c5868109054e40c20b6cfeb091240cc0b68369957e1e5c5a381f109720bf47e78b4282db40cc1bb8ac706d205b21c0c0650ab10dde00f84891c0612e4025801f074d05b6244806502da156456a43119e2a397a0b6c2f7088e112418687010f0615342e185d10876063455d400f880200142449033070205b45648abf05ee3fac562830d0e021bf43c1865f001e14b4188400f800a003c72f43118b9e15320b6c1f10802001424490331fd617240078311168e0bf41bb876902da2b82188c00508023fac2e4800f09121734295855d171214c41888b1d0522023a2aec55d0aa9003e0028449089a125424e849b156215742aa848306a2003c71e8a908b9b0bdc25c81f10b99172625c81f10912172417b87270a162e0c29685cd9c260c322e4c4b903e212245a387970d9a2d2a1c0c401000a1224819857f0b923fac2e68381157e2d1c3cb8b4b16ae07c425c86cd85fa173c2968e0a870312248198335003e380c38286ff0d061db41c08ac915aa0504224844d0f2a12cc1a88047002601cc0b280f88b9b15742ab4381803e1ca436684b90096007c2448447087a112422687a90cc2380c2e685c70ab61bec38286ff1bc61a0c3b68f6f040a23345578a5709b60b642118425011214244d68edb07011b363668b988e53007c7f58727170614b433045c9a06600142e48587158e2d245c5872785ee40e47d146cd897215fc24487a90cc2170c29585508b93001424490330b921b3455f83090dfa2ad4540865f0e4312746ff46cd800a15fc2a98449089a1204295848306a2003c71e86cd003e1982366c489167a1e5c5708a8f05f21a6611486be8cc312e40f8848905ee380c37d86ff0ea21db425384da8b9312245ab8ad5003e380c25c86ff0eda382458244018b9218a430f861706a617cc28f83531fd600142449033066a18a40e1823708022b545bf8ab10972144452b849d155110062448447087a1124226866103e212e434c89ed16ea2de417e852d0b9e24d44d489cd138e382c4e884f11eaa18fc20084991db51a66244851114ae1dac32f84ab0a16173c4e8466195922b0c2e7851113a1172e25c8f888b93112422685c8874700c40028449089a29ec1d1848d09162d4c5d285c986a615742aa855709063dcc1a8455d8c3e185c2fc82d3207603fa2acc10904490e8e1d18017144512f628c84bb84521b321d1c005006229ec7f58b8720662b440f88411089211345be84bb0eba1d9434083a309660d4400988cd02ca03f225dc411095614645804453802603f2208c49d15590e8e17e8de30ea2396c298852d05222c6c8188ba486ef12e46f187511ede14c42968291161a40c45ab433f93ba10844f0416d96a62afc25c8e0881a3111c224843b009f059403940318062013c00f80d120060d7c0028ae100ca070c0d88b43018214641bb40d1800a18a430b8521002e288c0d881c300ca030400b8a13002e144442f80b11405013e19f804f16e201345808a23015a05b47c8404f8062013c1af800501a2122c7f5900307462d045a38ae10f2e0bec2968219157e07c425f87551ba203141148a8e8747001424583a3000a122c314861f0386185c0d881b90442086417a8235054e114c70184110e0a1a0c03780b1164d11ee1ba821c882300142458e030e0a1a0c2084453809a012c560441180de01cc1598411057a259411e890c88230acc15c84eb12d10e8e573804d0442380c56e86fb0e0a378c341807304322ad415986b681a318a430b8527067e00c400283a306be0344582841115c10346018833f0746)))) (q (q (ReplayFast.packedGroup 6 0x2a6c0078a9d088e112c29680d10b8615342bf83fb024a3dc44fd40d1861e2a6c19d8a8f091a14b41958e030df61c941db83ab0e0a1a0c223844904ca2a341ae8a9507fe2a8421d818f145e0134068435d83f20cec547832b091a380c37d82f904b640cc540833f04422ab219ec1f905f2096c819835915020cfc556405783f20cec547832b091a380c37d87250e0e0c3c54d83b700ae2a541ff83ab08ee102c19e4057861e2a6c19d8a8f0656123470186fb0e0e1c94382868307421bfc3b686fd0cbe096c1ae805715322ab425984830a22135c25485c30afe15421d0c3b7145e05c420483a1152910261ff8fd11f410e8681988cd15010cee1878a9b076e07e4224844d13f62a6400c83a1152a0dd419d89a109120ffc556835f15410e8654c89fb01d2070c0d881b906a60d5c5508193145e02f40b8902a867700ac17c825b0896112422683750fa2267c4d08fc307421c3c384800d06761d4a187c44b08920c3a195c02100610c3e1828e3b1fd22a241318ab0801f003c0fc831307c20caa007c00f152a07e4187840915410c3e187835f15590c3e0078a9503f2112c268830f1fd22a6c80083c1153214444dd430f83f20f8430b8625089a167c18789a708170dd454c400f83f20f84189800f06a60caa007c1f906260f842088a2f0816003a208c3570655102e0fc83e106260cac0748aa1088e06c40dc8357145e064c0b88a9908a223ba204c447089a2a641ba845113450c3e558858715390a760578aee83f307e42468a8f09162ac42448aad00620d8c204835f145e0d545af8b591fd237e454d41f9952200c414e8ab103f22a6c17e89fb00321024547830f0e0a1bf433b865f0666102c73b81250aa61204261440b84b615fc72f440981d227ec31481bf0c2e111c0d88329153a051454c812d1152114480e8aa106be147a14ec1f915360c0414e8031076e27ec00c89e9087a0bf4204857f0b0e160454e8e77024a0ca454785cd061d1026180829d0a8a27ec12d86170c4a10242cf84ad0eca1c0c1878329151d102612d84ad089a269c22389cb089227143ef89fb04b61d743b287630ea21c0c3c18337061e153454a8a8f083e0d4c55043bd81ba03f21dbc0cf019a0edc54d854115110ede2258449018e033c1de8a9a874703a4018429d88961124296852f153638ec544425b893a27ec1d1849b093a11cc23a849504b62a245488e3d004600c400c812d04be03342618a8d0cda087c32c8215145e012c540425b87460f8424e81bf0c2e06c4312803101d204b40a2825b1562167c2c388ac84b70e8c1f081b1037e00c40748145093a126c80b8a9b019e04b424a86290c3e185c0dc853904b60aac14e82230822085c54282f50a420a9c289889d055a226214ec019145e05bc07a868b152219bc261425b893a126c80b8a9b0062033c1d1812d003211cc23a8495152238f426183b7151a008c008866d145e196412d804b053a2a021dbc49d202e2a6c06783a3025a00642398475092a38f42618a8d0046004433686770cb2096c382829d061e2a043cb805306ae25ea1d1c031093612741d18ab1153a15743cb801b13d212642348471087a098c70186fb0e0a1c9434786771512405c54d83b7019e17221dbc49d07462ac41318a89202e2a6c54e855d0f2e006c2348e030df61c9423880ed075604ac24d849d153a15743cb83a3156203b41db89e9024e10f424c8471003611a470186fb0e4a098c544901715360ea41e887350d4e1cc437e865f092e100c204840b0a1625ec3ac83590b0a104428784b0876f006c2348e030df611cc23a80250cb2021c7c143a38936127454e83a3076e16742ae8797003627a424c846908e2111c225843d1fd20fec54d8125019e380c2e6c6fb0e0a1c9434786770b930ea41d580f5029a011402081cb004e009438883d08abb0ca424d849d15211566337868a898738f40118040880b374c336440183e208a406243a38b3a26ba1b4c6770e1d015e224844d00ae0d42018c00500620da41d183b706c229a4246836514f60d6c5368a6f0a222aa470343a380620da41bbc18b11be0d8419943698062003c515836914a2001431481c30c2e06c41bb8a5502120bd451b8521046e02ec289899110be08e44984377945e12247f58a4505fa3fbc1bb8781074615342bf8587135e291a1d1c4470892170c2e8843b031a28ea1bbc49d03de12243a8833f096e28cc8198a4086d33fb41af8a3e867f07c42448a8a8063003c002861f0c2e00c419f85c30bf2085410f8a3314a228dc25c84890a2613643b5865f0912087c3908a2e867f0da4018800f000a18a430f81c30c2e111c0dc8449067e101410f82170a4208d41538377074640c42008b95155a2c0459b8ad1163608a41498911083e244a200c1b90c3e0a9c0e18629046a100457b8b13165e2b245508513052608a448a4401838618a411a84470892175456e8a8d08022aea202c0050c52070c30b84470892292452885d51476085411a8a330a4228dc51784018452144c49e841f127d0e9e04280fe87472e945cc85d516750dde1bb85cf0ba6294410f8b3686ef29245ca85d1043e2cba19fc031001e001431486170a420cfc1bb89d0870304cc72e82ec867f111c2248a3716022bdc042833f15dd0dde2898404867f144419f88fe86d329d40188a7b001e28ac00286290c3e) (q (ReplayFast.packedGroup 6 0x152c4314def8c3a18542fa83650bed37762278a7494af04142b08a569b97073415c82ec9b570eb42a14da9820a104412482750da5369e24084830a092a5607882b903920bb437886f50d2a1a8454a47a582f61e947304c47820a15845b74b9d8c6a03c42128b9c95232a443524bff81e23dda053c2b3014d2fc60d482f4976718c45d9427784921d1c3a186dd0dc609dc11482949767073c5bf4ba186360f5a03ac3e903aa041431c8a5f01e2146403a813296ff0afc5bf4b9d839211643a387450d2a389454aca9502652dfe212854b07232dfc22c42b78e820adc0a58390881713fc2054b999952144c6534a339d5a28ca5cac3e108cd2e4e0e98b9293e304140ea89f0972703c415c8380972315142c64b8d860a0c041eb4b8b87ea119a5c3c15903252e160e78802970710b420c4b818db217aa3ccc7991cc12dfe3a387450f1a1dcc2c686071cc12cce1ee8b3307ad25e64bc827896f7106c0d983de96eb152c49942978b4e0a5a5b9c6dd04f12dc60ac842f08312dbe7bb858c96d709f42c685610fcd2da6482824912252a3e0788a8e96cf03c445e4b6587d218ec22e42758db21b8c13a8229052d04a60cf812902f2389c22b4b619d26115a3cdc0f107d218ec3cd89ec8e4f048413d413181e20afc39384250e8e1d1434a8e250262067c19d4a8f857e2a3a5afc63b0a962d7a1e7c10f079d2d7e2128727057e38a25aec0f111e12d0e30a8623168521460ea845d0e8a389407889ed10a2067c056817684ff052c13f470d80563d741b4c369007d1a5e3868a9a80eb1a5c3c8807496b703c44794b1382962c4a5acc42908bd2d3e1238e6e9697109415e89c496870fd42cf4b3382360eea3cdc19f0f3519be08285ea8cbb00fc337865c964f1064209815d1cd92c5e3218e9b0df12c4e0828afb81e209fa1e8c55f07a12b46082813284ff072413f8132959b0ae44d94ac987ca26ea562c02b158726bc7c64ac18a3233e255cc31b0a092ab62e287569553033c6d5413787d218ec09b8df30b192a963ae8dd315352a861148cd6953b0b442ab4a9b89423f521c1c71d07052a660d583dc880b10147e245df839a0af43af458b829a127c5f8419d9b062fcc0968c94825f03c409741398a9618cc34f86a10f1a1e8c73085df0c0e162a09ac139033a04d254ac19f02f52a4636e85ea951f10943938e2702fd162e289858a951b18d434e4a8b9c6208c2544c41b08752a1621685f29503058c1544a7f8daa1b6a2fec49d1f8a17f42554a7d87ea0fdc147498993120e5c4cc4a7b820e04144ac4a79939e29d645583e9139129ce2a589d0821b04344f14a7183aa115c3a38695026603c447e8a6f94be2322536c82f14bf07541f48561020a18ec52f4a6b87d2217252fc45d0e8e295e34a86dd0f1a295a52ccda70a2636a252bc5eb0266098c2c64a4d8cda00fa522c5131b19290e2398a3381fe28be5198a2e93cf187430a89e6948336742898d9e9467146428a8cae945f328c2898ca0945715141344a298c62152c2c64a1b8ac204146ee4a198c7607541f4845c92cf259c378470d8d661c3470b49b383b626ca4ecc1d313b1284625c903c93f728a470149f181e227b6749845c93d704cc4f4c19f02ed279e21985f293b30fa44d949d7815a3e0a4e2ce8b1c3e1be24d9c6431dea1be24d7ce69007d26b624e886a879307241e449ab8516155a03ac5610b1d01c603a800300e126a600d80291f8a269e202803e92f73f5c7014969893a12aa49ec78b0b19244638488e580521bec38286fd1ba619dc32f8ab890d71234780485387ce3de236fc4430dbd21460ea8e908e7b0aec39e44858aea12123efc4891f391f4600b8fca8f5312246ff47978c823b0a34ec2b50d3912560e78494823b076408e4795891a3a3a3c7c4911bdd1e0e2448e068f030b7453f476b88423cd23b1c2c71dd11d6e0ec8eca8a7f15d429f4741856e3d1239ac5b71e811ca621789b28e4f073c7754721885a3ad2186c2f7061903160f880c48df3190c37c47118892372a007c00f15491c26246874c8d9b012c25c82048d47063407e4485890a046400a832307b91a3e6f280fc8d1715f43a0466183c23cea2f5c56104f117361048fdc8b93056420b455d83c611822a6c5b90a9915460d981ab032515360ac83ad085e105a262c4c506a1142e01a81c489af022c1cb837e895312a4261c4c3015e02cc61744c3976602c45f044a99a8a2ffc0568c46893312740fa449783a604ca24ac42108b111d60e681d703a61f8a195c3e3065511ce46c80f1113511c60e881d510e11046124826a881713ec243427388520d141398465035206b420c861d0d69047611e80890736047472144098c861e3a1dbc08b073213bc1c143a183da1954231435d8c2a18742f9433d8c8a167a19dc1cf02f505f60e7817c865718ec796430f8a721542068cfe111dd015e4d289c9072e217a007c03101a22ac4007852b00ae15fc2a9405786762a3c24681f90656380c37e865f1eb5003e19d8a8f0656123470183b70e0a1a3c2238449001e03d40b28057061e10ec550400f83f20cec547832b091a380c37e865f001e2a740928e770afe3d6a187c5c306762a3c195848d1c061bec0688ab10dfe1db402b8aa1067a17ac54a8def1559015e0688057156103460fc833b151e0cac2468e030e021e0c3828677061e) (ReplayFast.packedGroup 6 0xb04418827f107e0f8412483a1083a0ada1c1cebf0b220a2434d8e3d0c460a0c4c188c107c20f8c48e8e871c223c8c72a83130a0a3864263821f1bda0e0c03c86e887073dd42768e27132208e41c148c1810a0a24460839b17fd230614489dd132208e456688c093bb0a247ba49db82ae0b1c1524999933221324c1ce3d0b220a2443347b78c3a1854111821f0be916463db827d0b22260c4ed839b1155276e3db859104fa260c34d844f13ba276c53a49dd8c2a0764330863b08ba1d1c3c689db110222545bf8561116e163416785451bdd276e11e888893071854330869b0c3a276c059839b072e23c41f481d90c7603c409a86950e8e125422c841d13060b3c5b0498383b218ec1f48b7f01e210fc775895f13ba041475580a71305276e52f879b047a25523cdca5f120516463db8e3d0d361fbc13e86150cc218ec1f481d5108a0b743cd85911e2a203441782cf1bde03c42a28c468b2307541f486150cc218ec30e84ed0a320e544ac82cf09d637bc3428545083a16424acc1d507d218ec21f899d100a1ffc408856114ae25643a3875908b2169420e8eab101126760ea83e90c762dfc03a88328f3707541f4827d0c2a198431d80650c3a2d943a387450d2a389452f87ff16fe1e6c4f58833083a0aac5b04853856a25923dbc0850f6d175e3b985d68f6f1a6c71e888707d218ec03287b7133a248c46e885307362642429c1d507d218ec30e861510a2214c3cd4923847e08e449188c09203240411f8afa933b38f4032869b0f6e221c0ea83e90c7624a44a2884909d6290a4a2c23b1e6a203437a80f117260ae435089e890a71074155900e8f6f221c0ea83e90c761edc429823f047223045bf894690a718ec46e8b7f10511ede44381d507d218ec49487b710062dfc426469b9c7a1a6c1448a8e8d3738f434d8ebf111d1a6e0428ebf15323ccc03280a983aa113c21f8e3d0c3a18544ce82cf05ea09f40d48b9d10a6215405980a907361c844a288fd12ba276c5ad82dd020a053434d4853889e250442988fc973b185416782f50356113c31183e107ca24ec73f8db90a0a369c260855313e124ee53c823d1275214e07882cf10a610745b0c4eb0d0926760ea844f133a278c47e82bf14f22e72429c1d508ae214c5b04f339c7a218254cce3d151f3afc425469d847a0e6c43d88850d3a22424cec23d0736230c5478948921308f4484494f87e63c8a1ddc23b0ff9039607283ba920324044a748dd91ba22ee11e88ba924b2a642704829933a08f449248139052204c4174901847a2402774c2cf0d0936f615d82b91021266e4a1823d1dd1250e4a188be85e70b9c15582c1059e0bcc6de4941847a2504461899b1211387631e863910912bee11c8906902708ec4094a7b9102225445b88990f631584514814b0b4e09243d8878a8ad329ec0788afb0ad2052c2a58982962723044838e07128d242e4858b13123136f6447810d047a230c4848b13122d36a67ba8bff926208e44c84b81970220aa4f5c1c901e227aa4a1c9051c0e250a4efc941047a277a4f8c61d0c2a38724cdc63f13e11ede4cc823b16962032374c7b707c60fa448e888703ba188c3748f5306463b724ccc825047621da4cbc1e309c124e62a58da89253205c41087fd0c82248e0788b93033e38a2434c23b0c72200c5ff858e90cb2194434888b07c61fc2422c8210ffa01d4409427f9062203c41f810501e20acc13f481b923a211440d48b5916a248a48ec91d047a08e44cb491f847a29d245ac8b5047e247a1c1c23f0df224a437a808b072e0e0a48ec91d047e24e2491cf3310dd219e40c88430476217a422c8450476219a45ac999047224fa425c84b116a266c11c8944916b36f4491484b909621d244ec895047a220a447c8b5111e08f43fc4887913a221c3f5823b0fc93cd64248dcb1019247e11e891e913b22743fb82391119222e44588b1047a1fd2799c81f0476211a425cdbd109524de1f483e7126d219609288649e3f04945ae823f08e53c6e18f80389cdb089430e8e6d1c76094c00a4f15901a21dc703882e9e23277c4f1842511f93c060ba881096f718743118b7a9deb13ac45b4eeb976626d26d4c0f10b4e36a2774c8f913c2381c4ad4edb8c820bb276cc05d1cd936ce28a8db2826f075409b4ecb89460c9a762cd7f1d87144c6be4eb58c3a185452e85f49d373a6c28c851318093a6e601851518213a467098e909c4f389c4b282b311b92e764ef88b511fa2e744f14a419482146428a8db09d27076c0e781d510f93a464ce82bf11b939b626382129cc3072457d8177020e38944cb86ef0c7a372a5adcb5b1159397e2a588ae91af0ab415c82bb11ad39760838b929c7b020c05f417f8572372c773817e9c77089415282129c53073415c8dcb1dce05da713c2b9055a2352709ce1304760ae415d88c49c270ae415d88fe84ef09dc22e4e1187e61ba2452c3e31149383e0d48f109c1312347c14e0781e20724318854b188d25de2d289768f4b1694211814d0f4937fe36982688723152c31d839092b320043ff85a70ac225626fcc3e91739256652b875890a71d140cf8e2502f115a653d885312b2074441e887710ce169c318856892b304cc62386930c621b54208898290a720bc4af895903a218c44294bff83922ffa5c0c807039204140788133106e1a441248b809be7))) (q (q (ReplayFast.packedGroup 6 0x1854330886680eb01d413e80b59b521642054c3e71cb9029e1dd880280eb38f427680a905560a3c16082cf016a043403a889d05b615840538881113222dc12485a70c6204a2053c639047a1a7443d88850ad2224444582490b4e0f843a083a10dc610743cc407580ea255411e890280eb13b416d856100ea029c47f88d50c6209242d3866f0db61b74372875903460a62053c97101e204140534075847a22f411e81d1026201d40788e070a960f8409983a1083a04e40bd814b121d04ce4898b69082229fc3374131820a246407880a78492052c053866f0c163f4c36d410d911e0434484895c821b07441738131047a23f4086898113c603c40f682491e220ada098c105122e230c4a4824901e21d0405386e70c1a2dca05ac4ed10c202d43fb87e70fc61fa43fd863905b6158412485a702531d0437386e50dba1e240d285ea816b20ac43080b5101a208441e893910ed02d643080b507c20fa409483a110c6201c20e81c901e204e40bd814b106d04a6439883b101624e440f40b597022182054c0a91c960a3a054c0a904da38f430a80b5116a222c17a81ab102622fc47c893f12b60b740448561020a29d4078861505ea06a40e8899b079204cc4f886930d2a151436a8b6f04de180c0b486a4816b02a413680b51c7a1854094888705ea06a40d581ad026202c4059839b072e2ebc5d487bd111a220445182b3057e08a427d840b1e36226445b8bab041e13ac7364131826213443d84131910e0764444823d110222542b08ddd0c7611745d98747026222da1c1ce7f090d04c63c68b9113e104a613680a9016a0a3c09480b101660e6c07f8b5d174d04a630a82f503520fa431d861d025208641538a5f0f3608f4537894b05662142094c1d916ca1d1c34a83e90c3a297c3cd823d14de03c45d981350266257c0568ee9083a04a2054c26d016a38f430e86150c46212c447847113be0bd40d580a90d3602b40588225098e14144ef8941026225747748105083a29c2136ce3d10ba3ccc71e826d0fde13b442f8395070613ac3d2438387d2185442282f5035613b4311839514821e9475a89f11b4e14dc1fd827786360f7a136c6151c7a3ccc42282f5035606a40e3863b0c3a09b43f387e30fca209c2608219054e1fa41c1814b056609da413c61505ea06ac0e380b51c7a089426383830c7611745d987470ff61e344f8854516d509b6536826d14be1ffc275899c84db185417a81c716ca1d1471287470dae1a541f481a90c3a297c3ff80f1133a04cc4f88ee9033e151420e833b04da0acc1238e6f104d211631d88871d260bcc42283e90ac2041452f8a570de23cd428c88689027222c432823d14f2204a432c4c10c4621941f08883126d21962758942902713ac4cd47b18f6222045af8ef48f63134411e887b16be13ac44847a5908a0b744ac469b898238f4311888f10c2277c05487a50a0b0f841f2869b0a0a24ea3d2c0b1015a13ac098469b93be0f841f28db9127504c64ef894111fa04c44f143838c460f8443283830a0b39fc282438387c236e443242f39202204a13fc2b3056a238213ac2bf0f4905fe15f897e82ef03c40bf40b59d7e1ec404282750706019471e861504fe05dc17980b50d360b3c72582f504fa222c0d488c48d3705dc34d821f1c951a6e1798177070638f448e888a85e705dc71e838304fe2174233827d07c21a6c3f741778c2a38f41c1827f00ca187445a888711720bcc71e83830c2a09fc45c8177116922e671e8887070622d430a827f00ca16440e88f751d2220c445c83e108be10a478f88f10f4a270a45cc8b91321232628c85151b6d23062a5863103ae3ca45188f2c84eb09d43d8ce3d0c2a0a241c18e21116909d6042838300ca38f430a827f04ea1ec41678e4b05ea09f444581c703522304462c91f079122fe11e892e879322fc47c895b01e204141e481330c061a4405386d912fa2d3c33748bf8c7208f445f83c9120923061678e4b10b90f2608280f10c3a185462381330a8a1a442fb86d9083a19bc13083c88f6338f41c1861504fe09d4032861d116a221c3d882f388661cd427585f905560bcc45c88dd01e223044b2814b1cc20fac22f48c181e228ca45cc63d1245220e73f8db90a091ec671e8383116a185413f827502ef019430e84330e6a13ac2fc89e7055615140bb82f387c2117a0bbc8870dd2387449482f3100620d4078814b1dca05da374c1d30392200a13ace3d070609fc37488c104ea222c725827d05560b0423383e10ad208f453d456990f6224444287b1110509d64608e3d070609fc3748065123a392c233827d05560b041f088b9162615a447f88d5119209242d38561020a09d43c58a288ad309f472582c111720f8427682ab1c7a0fac2b448b987c2392c15581d10c7208f448588c51172152c5b38c4692170f844858e071205247671e838304fe247448fc91f125d24761c18e3d04fe247447c89e11c0e09f44ad491d847a09f44a148c19c7a0e0c13f86e9110e03fc78f8f7514e6155c6524831905208e44a346e99c7a0e0c13f859110ba392c13e82c108ce0f8434d87f70fc61f9c3fd87e90c72152c12487411f262daa34dce4b05822e022c8ce3d10cd0bce23a894484ff212c13f82cf1c96277c438427f9096223c032827f13be392c13e8b9505e509fe407887910e207240788e4b04fa) (ReplayFast.packedGroup 6 0x17d2342c2d1112e395c4448e4b115238f43f78ebf11560e6c11e8d188c1f16dc34242d19c9609f4449807f10fe0acc1688249115e0a542b6cebf11550a5603f887f1c9622a471e87ef09d60a5420e84210d0a16d445342958296390c74f874300ca1b8c11281fb05290b4603f887f056622a42bf8e3d0fde152c2d38a8d0ada0e6c75f8a78827304e444b407f80fe0a2c45641e98902155203fc2cd1c96078416682d1115e183c3f781e900fe09f44498653112e055c3dc90130321183e16888af0c1e395c44b827d1126194e15a81388c1f22a4330861103c20b3432988ab0afe0b44457888905ba13c411e827d0aae152c4498d250ac20ad430788971e1639224a4c9bf07ce22ba4a1c2bb0a9609aa483cf05032123f67dc81f48ee3252402a8b0b15be1dc44a188fd16a20b84315861905c60b945a685210a262454124890692931dc455e88fd16a22b7c4a186cd1bc61da425c8a9f1699251e056806e8ee3085c51e8adf0ee202b45064945803a05bc039477185ca0b8454b8b3f11fa2d4410b8a3d096e085458f894716163e544a28fc916aa1a0c3b88de0928b0b941708a97167e23f45a88217147a3e1417d820303de28347ca80291f9219e4383865911c2035c06683fd168a39e453348fd928a2b7c10c8223157a250c47e8b0b128f3e9c7d28b5504ca299a47eca3d040623f435c86af040628347e28b4c928b088458f4943840608a455e494183a6075c3fa47b18f6230540b98c2687972de40028af70a3218a430b85270746187c0d881b90796085c10f8b2f054e0bd40ca8e2687972de40028af70a3218a430b8527038606c41e58a48927f07c40258658806707bc01947bd815a1ef249dcf1d0e9924e629683aa827309242d3854b1bfe1b6437181388adb10940e7856c9247220470f888a8e7315cc1eb472f8e721cba280c2e50a0218b2215c42b1be105860b08922926f0fc42a9449f893e176a48fcedf05dd245e1a2831b123923fe18e891c911f0b541a287d8869f058c2e082a4864b15cc1f88db886070c0c48f4305864a223c1828b59069e0c1444783250c2618445c688ff08c206a40d58419082e39fc1d6891691ff223c2148304917306ac23048918c2a184c448434f888a110c4cf830504e6223a182c8b9088610fc49b830511720c94221843f11fd0c1645c888f064a110c21f8305069e22e4221843f126d0d3e1a789b891ff23fc4dc4937863626e2494c31b129e188c1c6434f875a0d3a491c15d0029245e1a584869173111421f89a2869f102c1c68393069e06ec45c848691ff0f641eb81bb0c460e4a447c917064a23fc2228441111e0c6c4d049198c9210cc22f488f888a110444781ab035a0f7431183931341223e27086130c2a0f744478918923f0d1c243491d871a0e3c30e8f208fb3058c7674325923e24744918445088210fc4d189c10fb20c6c1928b7b075a102a491c91f088610fc4dc491f87d6245c1f58273088a110c4cf4325871a1ad41e98325036a106c2dec5b90b7a121a48ec91d068a110c48f8445133d247e48e8345088a10fc1f589a2923b245c220843f07d6270248cc4450882268248bc441088626da489c64f08bd242e005806a9213192422f49058c9a24062b9859e87070bfc1c148ff888210fc4e04831887220c247ec29304520802470c4b70685237600b803e91ab109415e875a918b193c73d48c38c7e116a065c1db162d032606580c9019a2a42361c54f0815183e31f839b087e1b1471686c30e961dd43078e430b8e146a45fc1e708c122e62bc83dc916f14ec12b48a58a6a14cc316489d857a0cea2b8c5710ade121a44cc4ef0732146a446c1d71119163e2af83e70b1d22562b98891863636e4447c1bb0725223675180b8911708fc26043d1820e0f9c1e848878b6a16c430d83f116660c842d948818c7e2202442c6450be5220e18d8f24910307641cd845c808b15cc1ee40438766106a000c0450002010a43dc64f07ea117a433cda910cd21a66ac82611a112196728819290a70ad415d896090a3075c177455d886a1572426c43503c621161fb846090630b4c27585fa90530aec31b8ff31e55209e30e86110a41207e0428198902736fc68c47e58c9e13823eac64d0a4d1ef6015851309122b0a3d8c17102ea31da3bfc3010efd1e9610582308f33006470146e983a21ba229fc11b0a7d1ca62de872885970b2c76044078882101a3c4c2f90fa91dfe25184868eb318ec22c47419bf60c221ddc3bb13951b961318d648db70c6c345469d8d3a272236ac98f11b210844c6469d959222aa34dc63f1c8a146a349cea50efe11c2306c053150d182e01489a6806700cc6fe4603845226a22f5c1f3019a014c74a459186c217ca2b4c51117cd159e1c28e228a8300ac0148cd28a0b00ac0148cbc81cb150407244fb8c823a5c753433b829a108419d44c18c820bc2238c6410a350f260ed864308ba387c75043bb937a0f9445643a18efe3a9215bc567114a22a2136c0df0a8507b62518ab880eb3afc03a41a5836606ec0318110834704c470982bf11b901d603a8289016905a63158629098e084c76c8059038904e62f5819f053104c6418823f1051029e053880c80eb3afc03a410d857e213203ac61500ea1984086813117fd04ce15d8852826318543308f7482530b4c30e86150872403a086c0751c7a)) (q (ReplayFast.packedGroup 6 0x1de1d181fd083a187c30b900f03862ae40d883290a1606fc0dc8fe9157a39dc75e80e7002a01dc31481fd1136001420e85ed043e0db481982350132219c5808ab515de172c5714abd8b3a2ae630b861f083a07f455c85f283fb2a440fe902e95732a440fe84eb205d07f65488447089207f47ef88ee83fb111c22481fc8703074c1c04a91883a06c40dc80850746064a542c3e313a51a4e11d86928b17041c2c54a199636098c5d24881805200ac0fc456b968e405c58643cf8ad60f3a3b7c397073227222eec1d501e210946e443e991120fa4499408181023af228ec5dd1eb90ea606783a889ab1bcc3bc863309e20e6c46a8aed09aa1472127c5b51509093633c88cc849700a400b804b0972093c7de824b049a37f2127c6b30d5e199412787528e3f197c7de827115210e0608383808e37053450c46898afa0a3a117c64f1d5904e61a2836c816f0764044823d0c7e10fc278871f0e361b1c34487751c9208bc05c80b715da147401480170972122426f87690ede378c6e986750d023dbc7de8041119a052c09c45c794c6376451644d589aa08f427881d9011218fc21f82dd0dea1bb43a586871c5a220422d80b9016e392411785c7002e012c24e87570b063b52548c4ad1ebe0102285c1bf038600e21ddc11102890ade15b83ba806f00dc2854a8f8c7e3aa23a2c1d7047e1d124d7c09b002901e603c8118934300ac05989af1f351b2e28985111a3112c636586cc895f3e0418b429f819e0eaa05ec29f05a901de03b80bc88d3146405980010cee1d9c2588469095d162600c8ad28a2f145c2c484b08933374c24c8659044e2e7a17fc2ff134126f617f89bc8a930bfc2a4495b85fe256a2dec2ff0b79058617f8160920f0bfc4834a8785fe3c12443c2ff110d15c617f85708d870bfc36141a585fe0692205c2ff081529fe17f8edc89fb0bfc27e44f785fe13da3cec2ff0f39066e17f819a8b670bfc2d94a7b85fe37aa089c2ff0225044617f811082330bfc08c401585fe0052243c2ff090d21160f38844823b1bc437686dd0dc6047253acdf105a9166631b859884f30af413c4a4589e22912491c1db124522561f88894815318f40544a718b6a2e0a4a0c1db1281222e0eb888a80870574021409585fe025250dc2db143505de0e981768dbf0b6c36f473d883e1cf213fc2ad04fd29be04d8f1a94db19247774a19884630fa4f5c6151e0d0cae50c87470f1a0fa4195810704c6162a446cd0705263382428c08b11190a060eb82808b330ac4428417b884605ea13cc4231465047608e827885470a840d489eb0545125e1f284968b27164c2cc862c8d8300843604a678c4618542cf4a49835a06d41a98357032527ee01080cf0d831b0470142eb8c6e3fcc1754033894200ca3d8c7b11d1127b661e8d7b02e232323d1c1cf039a072c42347a185760ae447a47458c823fe2326c64d0b3d1be66ea86b688b318d422c4301803627ea17fc2ff06020cb2373c5610b1916b615889c4888b111437345a98eae16a42d68e0a8bbb379c7dd433b81e20cea2c5c1d513d914f615984210a79146e15d86f8892f041c24b40a3829a1694220858b0bba1e8c3d081a70ef2028c28d46e789ea2e8a2ebc5d70e8913be5b986e685a3192c168428189de0a02522c64104761472521c2bd187e3b9c7954a3d829a30fa0bdc1cd029a05ea519c5a50c6e176a518c1570541086e20f821a9453186c2fa41e585860792506c623046527ae30882f493d3192c1628bf11cdd1ee662b8c0f015a357a3a1c6590cda01021ecc11707b116be1fa891888e308fc23841e58f72079229ec14b039e18ec1f184950e8e1d0c3a2878d0dc638942d7817b04c63cb21dac53d076924161f8890493cf077479349df83ba2e1a4eec2c71d19017e02f835093970afc6fc498193020bd24dec4e5090d26de3088542826b03c409a49978c9e265a4d3c01301f5260e08d89829343153c243499f933e1464522499f9b1614546c8499d9b7e3b124cdc64b1f7d081611484b90932001c1024099859e026223fc32708fe0d424c1c57307b51f663ec843a92b7120c4ad4981835a08da1d8c3010642046c1ed83b1090d25fe00f897d891a12744bd489b8c8e149a03fc07f1135228e1cb88a292bf073c210845a8e4f10e41b8457d8afa1c9a188c3110e11257610885bf0551256e106879c92b30ad412487ab1e6e0d32365c6b90d9609124a5cfc31bd23f123dec0170f79230e0828f7d0cdd22b61578ea69127137c6eb86b68b17108c2c5474989061552353c2290d991a1604281968c0f14dc2aa456d8052275a168c2cf05e90b2e37a871d073213bc0458ed101160e6437a86f30d0e1de405b889900ca13441b6429588963bea140c23f07321a4a0bec2cb054a16ec2aa413985b60414353407f8ada04e4456807f171622a208ec607053101fe03f887f1c7a1fbc0e5839b0c7e05f4168811d118601943a488891cae225c03f887f1c7a1fbc1cd8a8d115e0acc0be8139115a0a541408249112505f603f887f059e0b044578a8d112d047671e87ef073601fc43f81cb05a2230c08e87451112389472b889702960acc0be42d1827222b4328807f10fe1094457841d0842229c2da900e827309f444982d105560b3c1608139115d0b462bf807f10fe0b4444b8685057e22bc32585b705ea06a473784eb1d7a) (ReplayFast.packedGroup 6 0x30443342d18912096c3a881f8853f01dc1e581b9017618a40e18215046a0b340c78109036214ac73a80c110ce2c142968af2853b0bdc17c8b3c83f31bec3b48795153e2b82064c0bb037201dc1e586290386185c1948353000a0b3471e851f046e219c5718b0115ce2bbc25b8f88817702ec11081b8817718a40e181b9042a08d410f833900ee0f2c30b84470362112405d852101460ca421d8ae305a2219a051c00503f2096c1d181090dce028c5d28a2316022d4c245891081470e8c37381f90372085410f803101460a745078ae10ad628fc55f82fd019e032214ec48903f206e410f829f146e280c440829d1f050a7e17b848904b606e410a821f0212028c4888a27053e27d44ff852d0d310ce600281b904420ce424580310786288c5808b7d003226821e1c1c3036206e410f80c10c52085411a83390916185c28f825b05f20c4c03b83cb0c3e111c3128449065a0d4c21d84cf001e12942e182d103de121c433852b08062ad219cc1b902122e94582821f14aa1ef4513429f889611245038fe51429087632d81ef043a0ce43c441fd831a237a0a7c14f0dbd04260dc8077079617bc8058545014606e415582690dae1e7c0188077079617bc0848faf038606fc22381b108922c3c385821f028a281c56c80bb025a02b43fd87f30fea169431a85da8373028c0fe81b91fd2405c58e41b98746028c03b83cb0c3e185c0d881b9053e2c241528a07000a003c1e18b0d11960d7c75f8b1b05ea2b642898e268787096c1d180a314c20064246870911ca2b6214fc61f03720f0c15381fd00ee0f2c23680650a1a00c400e8005053e2e2456a8a2716ae0bf406781f10096220474a870888db187c0dc83c3054e07f403b83cb08da0d84286c35f044912c62898a7888db001412d829f1712295456a8a2716ae0bf41118709174a1bec5588dd3067e386c295827104ad0a7e29c829e87870f0c1d181c30c2e06c40dc821703220bd405d846d146e070c3148237093111b60e18629046e06c410b80bb08da280c24ccebf10cd11b600781c30c5208dc00280312066220424c846d15cd1266018816f0c52185c05687fd100608ec10c8521101911b602682fb003a07bc57980cf0cb219e44a243c387462ca453282fd019e0f0c10b8a3b20662c8c02683a314ca07f45058019014609a436986d90c52070c30b844b03620014007825b110207bc47e8665044e1acc70d834d0432148456e82f50176206a1e1c1fd167614e430f81b9054e0a7e12b824b850a3af20fec03104ca092c51d8217157607c4224844b074607f47f2803104ca092c51d8223166e2ca4067852d05fa0014245825b053e0cfc35586fb141600644408709001a2c8402983571645092e224844b074607f47f2803104ca2ca4067852d05fa0014245825b003a092c55d81f100960a7c35486651102282a14fc077079612e425f8b3706b22c8a125c44908960e8c0fe8fe5006200741328b29019e14b417e80050916096c8198b23009a08640078b37141607bc0148fb683fb028c584826514c1032602581f100521e02051c0a304be00c2051c24703e6187c0df81b1037200c407480cd04c6028c1528b3b1fd22ca4505853100320014007825b005203240fe8145008219b46e98e1b0492225a064ca0b0052096c03b83cb1fd22ca417e859d1cee29747b0812509062cdc020866d067e126455d40a3806201dc1e584b11f5e06c40e1821f017606fc01880e9028a003c03b83cb0bde3fa4002825b019a07cc223824b0dce1e2c0648a17141e279450a89f5091a14c470186fb0dfa1c9432f83a9053e12b428b84ab07860f9c1f185190a2614344fd88b30fea05ac05140c980ee0f2c014879308da12342448a3f16922d4c2c483590cda03245a047938052096c223844b0f2628fc5a480ad025a16243fa87f10cee0f8c3b384ac8f27096c488478b800a280c5708af5005212343cc8e370b11092e0e18629046e06c410f80bb00ee0f2c7f4825b03e639341af8ebf051608544338af3146e2c0455a82fd0912092c50144b1800a098c1238a2715622c1410f8a55015a08541108ad5143208a428984b08f033c64353476f8b8640f2385cb09043e28e2373c6e70042006c4fb46e794d2006450743c187821b9c3858f588e6701042acc55901e91b9e1e08e16887b02bc49d400b91c2002c49c44038972382a115c8111012107c40541fd941604b459540c9809a196203bcab90c4a06fc03b859d1d7a09ec0648e7703fa0f842a28a910c52070c223844b0892113414486d5046e18f437387910f261ccc37b8dcb11de23ac47188ed117a076c08783cf08061e02064ca91088e112446389510842254a03bc22b03fa2ae400781ef000a096c03b8545087a1dbc5a489ef142e0bdc384848d0052006c7a786fb0dfa3e0c6e9865f03a23ef47e284ab020a1584044863916de163406487910f1619640d38e2d00a239223b7c22b037e111c22581b10746051415b422b8afe001412d80771522111c225828d157a00c407888ef11d60f945a48311142d07f65488447045501de1d18031037e01dc0d88145157a07f4548862911361dbc4798b768edf06fc03b81b10746051455e812d0ede284a55eca91201923ce223844d01e22d74477839511c51dbe548844708a240742f6c0f111dd172e3b789a28a1723bc47583e311e5))))) (q (q (q (ReplayFast.packedGroup 6 0x1052534c98f057223ba532c5b70539298630d8623052926e60cb815514fd039653080e48f3327fc3cc89b894c33f743d749739fba25ca2e6c0e50b9a1eba47dc4eb0aad234e47d82b511a5239e474880b0732239a52ac61b0c46189c14a49bf937e2a144e649b992a626e44b78959138112ae7c684ab093a2f2a503c029093a281a528c7290a9a121a523c5b30be928fe00280c900b200522b5c56b016202cc5d74a3b984e34640578bd69473201c42d842310c528de54b82248baf18d42eb8458945b349469185cf1a3d289e0ec845894472f3c1148bd2943330540578c7a942f08a42fe410d9b7a04344014a1589a6018221ec49d0879284e00b879e941f198c42e4a0b8c361292503ce6b095500e61918038818b0ffc06249b59de2121a4d8c49d0621235e29a85e30aa9232e205838c8f431e8446547b3857627323ccc79907ca1eca13fc27f11ae258242bc9b510ae21cc1cc89b090af0e541cd885692c722944b180568d170fc43454a0387e201124b1c39512c527fe4e68e2f137d18ce31f8633139927de2818eca91470d3c21d4303863a0c0a3d9d007137d106e0d987b282c3058420d45bf87960e6c451415b82b616fa20bc5bd082d27d62888d5c93df144464149e19a8a132e2658d54936b21dc4f083971369231e63d82651a99038607088c693cf1a642d949e58c9e19242ab47cf80c2089225fc18f01f5095e2f2855481c71f3c29c80e301c212fc12b49d79b4e07e24c0c8f1100e0e6c477497b84ca358a49cc25104f51fb649c8021003e3052265c5111aad0f2e3fb83cb0fd905a61c7838d1e4a06b40dd8168898f132c26381be92c70e6c42749519906098c687459f8c3618442cf494798a605bc6c141378ac2041409b4033809612e4019436b86d60dc249dc84300da2172474c8e9101a0e5c47c49399852007463c49378c3618742524911996e31741318cc88f171e2c68249019ac632041318d0c818b03146ed8a2c8f6706ac0c8458b87ca162a26ac23f09a90cae31d832a816f0e6c05b41cf839e1eca2dcc3991d31010e2dc804291fb07bc47e48c3803624ea222c2dd08890b6e16d88c282fb055c0be486583ba2192129c15b04a51fc629c87f08dcf072437348f3829630fa472ca7f0b25232e4ca82bf11b1094e12982a6918f038c06448b79f923bf470244bb8052127425d48b391660ae415989629167236c15688d2914f0a2c16a48a5939a25bc158898e912718dc80d875e84a7084412982a4823304641ed4881842e393c2aa47f380ba084a14ac2950211191e32385f88fe314dc07347bd8c3a17e22ecc6370bb23b7c795479f8916133a23dccdf1a3232e468a847b1a2d086e4c5898f00fe265410d898c8f33229c454841f115d1e562bc84a48d3315e434c43b3876637c23c9cd4d18f6098c68344bf85c2032223dc4bf00a60dd4389847a80670be4019478b9a4a098c63b4789891a1224697436b88520daa3c0c57704f5121624283b10a7d1c2e2e08a808dcf03c413a434986921ad236fcb5d11551b66009809e8da70cb419983f11d950a5614a8579090d1b0603f898b07ca263a354c807108621745a588628d330c84252468f90c621844158653106d198e42d841f10c518b60ea87ea8b7f3b1c15485bf090d18a6427839510b9189605680008c3f16f46d5457b94d621822bbc57b0aee121a30bc1f90aa506fe2ca859b0211061e0738094824706fc0c381830245176e02c809e8b2707740c8456b987a02c40568bee8a77145476145298c8a17d228fc64302ed06560da81ad03290ce619c874c8a2f04b43cc86c10e0a002433b85888247048c06441c381ba070a129c253090d143632589808a0312344bd44cf805212747cc44c98b9e1754692449f829a169424f44b18fde03c440344a19542352a23ece59155d11b62d985f288c7058420b44138b7a104a226c95b090d10f60f7843c875711dc25983ab07fa0d420e1c1c304b1112e2648350889312e444944478b7a106221ec4b705f6123c2968e0d1c09002e24784b705f60ffc296875508fa1c54331800a82bf057c0ad80148863005c4a344038c9210cc23143cb872a1fd21e1c52d07510e8e00d843c8683122c6e74339893a2392168ce710a6e24da08dc3db1caa046c07d403783c2055c1618190800b001401b429f800a164a14ec005116d096e00289e6827b001409e4235800a14020fcc00511490716002868e8387001429d41bf800a3c0a0dcc00514f506c60028528831f00146f24109800a18b2064c00503890306169815908623c2205dc64f07da2402051c46f0681024615e80ca80ef12843a840318a5a0cfa007c4810aa5001600780051406112c00280a315ea06e415583a30062042403b81bf088e06c4312844d025a051415b807f11523a743268090800b028c1d18109037206fc30b81b10c4a02ec0148145043e088410a80050b3e096c0608a47171e2b1c056851309750306223844b056d02ee05183a3021206e431481bf0c2e111c0d886250442285c0a28521144600142cf84b0814706e411080c901760c4c05140bb8372032403b83cb0176063c084800501822e945b18b0114a2288c5a9848b0056275a060c617037218a4290800501920a7403b83cb0176063c0188215059a030414f81f904b60b4419f87db0a262ad2060c629038608d40d884b9156a) (q (ReplayFast.packedGroup 6 0xf7c31445798f8612fc0cc434986920c7c3f3453f9a3230b40ba8d46887723a4473839b11d2201447343df8736172a1e5c0ad141d0e46543819682ff05fc72581e282ff0cb419483fb02fe03ec7ab80d90a7e15e41ef417f865a0fec1aa832906c60d7c1f0817f03c5096605980b1176905fe13e881f09d6134410c83590fd201d41c687950ff226f42ba8115135e215c42a82590546187c0bf8a0f07960e44331417f8ad605fc3dc425981ca09541ef81b304b10456328843b12e6045241fc0d907bd0e5e47b8072822b0e5c068408f811e371c08a825a906b223468c47fb847a20d2354c61314a913fe0ec8b8481c3038412a43d783da0f5a0aac31d09fe0e32031c15500c5078e11087fb03c620ec43d41e383c620ec40f832d06c613ac3fd82190d52219c3ccc7b113021e62354c2330d52299a41dc35f065920ce11f88ba8f331e6468c47fb84420cb42cb81e306be207c2758363108a08643fd86a987c21e8422c86a88ff73aec11888670fd31ec44c088c68f3323d46a685d31a8d165e275832d06be0d8c0f18221141a207c43387b10f4211644034397872e27b2272ccc31aaa3ef45f0447b97c602bc618427b9bbe30ca0f1c221065a0d8c1af827b03c6037407d80fd027e0a0c4ab825484f73d5c06f813f028203f419881970ff605641918fe683c720cc27284eb065a0d8c1aa835f0432078c0a0828d117e09ec2cb8dc508b211ec518885288f703f455e827e83c703fc07d8a6b1462036c0cb81e30fd20a3c3cc832910a611ea3ccc9830b2e1e644298d1e906708641368866905b15d408d480f9a2a32e468d83c11a091ffe49b84868af315e44de417f82fe0ad415f841f11a11fe634c8ac88fd315dc08947e7812e0e4a3f0c20b01290d2600a80970691027e04f8848817b0b5417080bc8c2306b427045d79096152c09840bd819202f4084413182622662153c79d1d8e025212cc2a3054e16ec12c43b184660254545862307610d6611889eb04650ce619c835910e111662b58a3a87a706ac1ef409f9082211a01ac059006a027a1cbc17302ea3062196c459065a0884725432d84420cb21acc80f10f22a3441f43398fce1fa452f87ff139620ca196ce3d04461164144845905160ce419983e107a613ac22c84d1065a19843f0881f006e10bc30a841d06b21ad442a8857135e08642eb8869056a25bc1cd839712d5175e1e5885d072307541c885d7056a169441c4603977a02c45d3432d86660f84196855707f60c6c42a8857135e260415f8bb31a4a2fd4059885c86731164145833887ab1fe46c28cab04be35ba19cc3d307aa207c27584d10aae08643018339096110ee64f8abf0961025604a823087ab0f4c275845906b20cb43088321064626f4199832d04fa08643fa843b1fba0f523fac1e1120d0f562ab83d5154210ea19cc86904ca363c66c8d4d180e008419c466395b21fd2301cca1192e31b45e08c6118f6006c19c86028ca3198c6468d8104c6359a308c3fb066505fe46982b302fd0f4e2758459065a0ccc07f86610c261844328855707f60f4c19089bd0ec6150a19cc0ad1896310c627848b06711fee4dc88648ff31fe413282631ad11fe66448261191d1ee656e87b91922098464547e990e620b4329883a8fcf1f9c3fc87e90ca61fea56ec7b904ca098c6b54ad990e6202c703882c957f351c62480ad180121a62b58abe8b2f21a468e445988b2165c1fb83328db31eb40e286d901f92b5671882368b2f08842cb4ac391561fbc11f807e8b2f165c11180bf08b22b540f184351586207a56acad509d6086426888670f422afa56ac21908b228345a182328347068c0864acd83c62b32569c43503312b3621a87f3832e398c3f94ac98a7e26f2561c0fb01b6065a506c2191419230e00388c288b308641118458957b036c15049b193ae154a4b1c2ad121d23ee4b082b311b1116605f84590b2f0ccc2ce88fa88b30884199859708b11d8e0a090128b2f0cb42cb88668cc7198c64382651ad9198e12f82611949165e33183f10b2d198e50683f30b2f1e742408a8a88b30ccc1f084d10b2e13ac55f87a10332064420e893b10a61ecc3b1806d03b226543e589910f9a246c2b284588b2f0ccc1f080e9028203ec06d80dd01be0a84344857f0b2e0fc427584e515860cb45648663063a258a331c8a5090e150c2de8acd0cc62af40578c1f186626c46144acd914a01b410d4ac99a4e35245ef89b119811a2634483fa957f28ec55f4ac79f6a279a561cd2117ae344c4d88cb8918f231c68c4a25944a3ef255fc7171a422f5c66f8d13009612344614abd97aa09845f44abb9ed21e041474187846206d40dd8186832306d40d68190941b0a3c49cca0d127109b6119879d0462188c30e809501ba09b213dc11b0c4e2982089c9a701f6044c06e827a92731e7411881bb12720252542c2df05c209fa4c3ca6f150921061ca839b108122c61cc898691430f2c450839911612ae620f8808935f215c2a58854812f025c4d74ab58c2a12920d2c1a5028920161ca8804956305042c94aa180860952548c13b01912a16758801495030ac417543d587f60f5421d49e7822609ea1eac3d50642187c4de49758c3a279a429c853132a0ab44ba4a69931e29a41568ecd12dd298608b83db0c2629824b6c2af12d91ece3d9898e94f737dc15b4a6b82b2) (ReplayFast.packedGroup 6 0x2cc65243a799620e9c60e83631966085c63984bb18cd0e9e6588065074e20c465943a78a2612240568017099e319a1bbc8c31f050dd677e8e00862f044c64d42d98a3202c4424429f815e1e7a0c9c1b5035a064a051c7070cb600ac1ba80a3062d0a4e55c881083d707cc7bd41bd945a132441d40c381860a241d340c3874e0214001813f051a05041bb8ebf037a219c10b8223043e0ef436c80c306660dcc1ab88451252070471388b303d634ec67088350f0d07ae1cd8dc5099507066918d211a3a347c68c86cb05b106f610b8223043e09b411983770f7a21e42ab41338df61c1437e8dd30cee1c7a089c01b0835030e0e282a08183044c14740bd8c26186c311829e800701940018527017a1dc402a821f0182030c1ad821705ca0b7c111886715b62c0c56b8ab315fe2b9424982930ba21122061c1c1035e030a060c0c10c3207ac30c8065017a087c00186210bee189c02a852705c20b9416f8223037a04c4099827f0b21189e0d780c10c32062c232413380ca02f410f8055000604ca060c21f01810d9671e88b510360f8c42540c181821f9c0c580030c4218640db835b06ca17d454440c180ca02f402a852700061884170861905c60b9416f821f0bee38f40de82f3116a04c41118133084a03040428a85111a2002099cb971622098459640c185c20b9416f8425018204cc2c8cb390b9e2cd2060c0c1106506f65818ad704c22b6a05ec2df05c621e405e8141051d02f643c8527000606f4310862b038218640d7862705be138471e808506ae1ad42c88a85017a2ce44d78b2490f30a341d345278c56186429340038c56186411185210106080c111821705c6370c0f782df102a2be456b8ab315fe000c24e8489097204947ab828f15e215fc17e85311525205610182e105c60b9416f82f3102a08a45678ab71596144c124896504723dfa40ac2e305be0b941798203040e09245028b19162a122428985fc840f0b8417282df122a205448640038446085c10f82e31b86080c57c8ad714022b6c5598aff093a00a414984b900061f7c57540038eba1d946f18675040e000c02046ad95462e6a2c9c6ad1f79071617081a9036a055c0e2447b9ca2164a175c47b05d5210642e8e9d108516a625c8e0d1c01129e24484a70b5120c605f81148f9f144c4be47a9815e38fc393cffd11b91c460578840887310e42d8ce3d022910e65f68d751ae612246888ccb0a26127401485fd0f5208a43b28ced0cea085c7b58c3a8837144c0bfc48902fe11bc7d643db89123e1a1c9c7af0af90a7e084829f1dd90b4604284eb011e1c9a0a9cf0d0aa6066c29b81188183021451b836e80f30f6c03c841a811f13ac042887900c320c421c808506da0b4c3e18129011e0b44194871100c1023e21c808506da0b4c094808f018203dc1a487ce811f20c421c808505a61f0c04787c91dfe3d5c07d871107b6054c2d84061844a0e4c03045b1934e3d9c21c808506da0b4c198847f068e0c0c2d884d31c75023e29c808f202523465e08265180d0e361c686b506523aea178c94105e122ee3098a2890f30b4c43c48b18b3a3af243ec8cd1dfa298a018c2fd0061184643e8610912329fc15b488d84922c1a28dc74f0dee146a2d4c5090b51074e0e983e70abe294a440c5570bca165a308c3eb06362244308839290fb0c6c30a862307d624921d0ca9d01fd08ee11d83a114891ef630a87bc8a1b0b3c286487988720662439cbe5025a3202438c03f1cd23eea434c613136d215632287f914ca14a2423c36306c217ea2c8c3630b21159e28c89f48947128c2b348418a22133a41fc5191b6513262e984c91ac920ee6ae85d11abd204e152861b0b3e4052407c04d009633da32ec2f900561972402c017003a2ef2247c48f0912358a0fbc49d03ed18a63fc86288fff060c54847f98c2a18742fa47e9933a204a3f3c0df1ec51ee629a8252872b0e544c745978b2e04221cac985072a26423d8c5b5164d19fe33f80f48f33186478944059e9229d2000c40500011e56152895d0ffd198e2848aac87a31cc47a583d08c5b02bc5f3445d8c6a1172314c5f51416291a30fcc4d194605bc6bf45dd815e37121e9c2b707210bd614482f507a60fea2eccc15186e098c6124571928215c44c7409f813e26241cd88b08ae30764316447588ea21f208ac221022913a605980b11775104e6038c4f015a353217fc4e9065904562758114846b0bfc2b8823487230e4468e43b1901e34721c8cc7d04be3422129c01304a6084a1aac6131569045608a84e9065a155c145828d06be1674489835503d2181c2098749033615541b185450432393c19883b110ce1764074811b01f603fc0088391038e1774360869d0c820bc437886d710a609ba2eec4a9141e354a2ecc81f0f6209fc0688d1e88f7169c4bb411589d204521d9c0ad1831096655f825908f5078e07d8f57107d04561d981150512078a1d9c28b09d2078a04dc09b1e1d01ee03d8f1682bb05741d942c385863bda2e5c2c51335165e30986168af30afc2ee44af85f212ba25ec21f110112ee28984ba893f108c24f43df857617620bfc01b0a010456196836307be20ec0bf84eb043203fc2cb84670f3209f419884bd056e0c6c02b8114897b03fc25484b118c62f0c6378ca7193a127401484bc87bf20ec111859705be07842bc405780ae))) (q (q (ReplayFast.packedGroup 6 0x3fc09f86d88137148c71e80c100be00941048215010602fc0538c531816360c6ab816f013503060478025042a0304071c5550a7205f2060c2e10106009410a820f02ae038c75f8e3d0422082402f80c11c76186c2dd8ac70f2a0a3c194859e81c7077455888e5000a0cc2060d013017e219c69182651ac902fe6578bc51906319460d8317017e02b450940bf945e320a053c86717ce358466380271ac901c64338d5680bf020c144805f006e404c0f2405f805a009410a828b00be172c725827d00c20d4c3ec40619c32228a02fc5571d7a27a2017c6a9023100b6041802f005a0a2416180fe805b020c012802f0412084402f802f00c2237c01640618106009410a802f0412083c10881570f861f2412d8061005b148c016406181f6037471d83290b761e5202fc215159a211407f402d804a08540178083005a0a3407f81570f92404c0be8812805b009410a802f00be084432b802d0c36188c2bb81c3038a0a92016c02f004a00b404182090422085417081c5018204fc3f981b10db20db41c3833080bf01841de81c51cdd00be01680250412083c10a808305c200bc2db82c51dfe1ef42fc85fb0c8e06fc3248f6500be01c408c8be706ca302a02fc2150bf616dc17087bd037e3d947a482090422112445882531cde0d2402f836c80e3031c0cc811900e2092c05f809b815a029a038cc8306ca32a2017c083004a0854063802d041e00bc03885450c0e296c7a4809a818f18b464a8c1b02ea32b204dc199013632546418c1b195a02b414980e30219026e0cc80bf013602b4125409b902220242d280c70fc604b41ef8daf0136200a071ce4b1015031e4088289022205140868803038e224a05fcc2118a2314c01480cf003204b43994071817e18b403840bf9906306c056860e80e306640388c411a4602b4403407184ca316c6b28db500e202b41cf810d1e92026e725822a80e3316c6b280ad021a09f412f84391c3236b2017c083004a08540cc8bc5004a08545f9802f04ca304a017c025042a2fcc017828b0f4100be187806a805b020c05f4025810602fc041822505920b1c16082ab054e0094074802f17ce288c5dc80e3005900be0418225004a01c416482c705820aac1538291005e358461a8ce9198e127400b81f10096026c35e87651cb611ac07f8141051a355c25685870aae359204dcdcd1aa20bf466380290cea19940638e1501f100be148802f19ba308465a8017015a2abc23e867b08d611bc32f8f9719ad00be074802f184608a438c802c805f373407480ad005a08a40178cfe80e30b1c15382e101fe0d4c09f83bd01fa1b640aa815a805f10747a48a38805b1ff440b88250bbe1bc437a86d70d42099c123870b02f62072012c083044a0b1c1538291013600945e28c711906319460d82291fe2375410040258106089416482c705820a9c1488025144228745e98be7179e288c5dc849d04021ae435781f5005a00bc03880e381623012038c7fd102e20940b581671f62177a012c083044a0b2400c8025184632d467480ad03de00a40388cfb05fa033c0718cfd025a1624003866d02e2196467f8353101d038e0418225059200640128c23196a33a405680e30916296c68140e39582133a038c0ad0c0e340c24580f519fa0ca467a89a119f1009600c8083044a0b2416082ab054e0a440128c35198e012c0148d4b015e3e42013c0290b12161c038402581c6308405680e5004e00942a080ad154e2aac00c832919b6148c66b812d02620b6400381cd0ebe059c7d840e580961c9c00c806e81c708a47f886b11ba208042918c4d0e321464410409b995e30446b08cdd1a02316400c8029015a07bc114804b0ffa1ed410080ef1e31020e10f8217054e02141d0809b195e30446c48d6119ba340400c802903de020c1ab85231b2e038c17d8053080209f415186bd1c322aa4332409b810a085c10f808306ae148c072827d0546392c70c807d06c2128402b8155013600540af8ec71369128667c8d950942368c0628d9a84972f9c6418d23198e35746ab8d51003200a40b9812d0b12033c2ac40e5854e0a441ab852304962f9c6418ce9198e34fc00c81f100520bec02986b70d7a199406680cf1a1e03946a8424b86ae0a4433980e38346399427c81a9036a211c12580e28ce72fcc6788ccf1af21be47f843a18106030a05ec1410b3a0e8405e80c081eb00a42c388dd00e339a41a0406b84be2faa01ecf8f00e1002638c8c35015e352a003c0f5007a001c004867f00d503d633986710d1a19f448580f48e3f098418b4719815a02cc62646fd87c61d62365c511015e22da341c4b7009a378477e89448827104c05780b3186d18b6316817302de3152316cc4102e2361a313c5871989188601588708c1f306c64a8317195a17ec0cc85d31e0118363a08a6280ef0be403b44ff8492099a051c02b01451216241848483873e940e141eb85fa07aa162c2c50c1d076e0ed8e3d09fd17de1878aba8b2329a43d94527929e0d1c354440f881e1cbc76444cb9cd21622264c1c9039607343f542958b660a52249cbe5015e3522224c48114b9013e026860d0f0e1c641488683009e229a223cc350c5a352a1d3c159068a23fc2234317978e16c46598c8519620e9c18b4377891a0dda20dc0071f050e9e1d38bc68147013400b80af014629321d3cc85074e) (ReplayFast.packedGroup 6 0x3fc038418f81e201c2001c003052902f600180bc82f7000c25f416d800621520b5c003136105a600187fe81c3000c0704167800629820aec0030db1055e0018a3e827b000c30b41318006275a091c0030245046600181be800b000c002411380060a72088c00303f10426001818e81f3000c08440c980060322077c23f07360f22068c0d10ed605b44e340e58b02198a06ac25f0e3d031e0e48ad0818b004c3f04091884a0242060c93f049902fe083864307ca2e4a053c8610dc2273a04fc53714b9026e0a08f56812f000c05e833280e3324c6468c7718be16c464a851309122efc0598a17099e31ac00b8070811f378c6e9820480f7121c10985bb04a501c610b8c1680d70824153406585ae0b7448d405f93ca119202ec77b01ba03f480981dd10d9016624e859280ab352424d8d32809f013425b8822805b132437484748007000c17282df004b38f424c40038006009456d82e1035e06dc16f8e3d022a1e64342827e8007000c5008af906c20d7c1a98a3515fe2b9400b8aeb09121b2a012c203140200a410f8215146a2acc3d48aea800700941018003093a1dc424682e305be280401483111ebe0c02012c62b0c320094032821700aa088c2908e3d10290096012800304061dc42468219005a293c2b68a1e805b1dc410180031f2a1f3a012c0030ee238ac01289fd022604545674025840608a40278025044200b2027c62b0c32000c2908203045212743b8848d05ee0b8417182e505be38ac10382f30492013c4f98a1f140a3eac35f404f8c56186400185210ee2080c4d480ad00aa2052016c771000612341018225065a141c2fe8a08804b0aac01640038ee2000c56582171496007c10c8b9b0d5a1dbc01282e116620b7c13f877100062b2c10c8b9b09220b941708a9716da085c525804d02ca1152001c00305fe2e6a016c2ff0449000e0fd802509a200b40018224805b13440fd8025166229dc016806500aa097c58a402d844a00963b88025003e2be410182e105be088410a8b9b1596124435386bd1bc61a043b488cd1e72298a012c21f1495001e5418318800300b40358481090614e429985350a6e01ec047854f1c7a3afc04d800711be03fc07e87ad023604fc0928e7d02ba013c10a82530f7a089c56a80011b8a009402e80ad179e30245f583c117f5013e009822500be17a4440818f012e26c47658351044e0004012880f00b2013c02eccc71aa2343c1e08d3680b32f4c6068c09018a2ff2012cc2118a230e41e08c44800336c46058cdb1aae314c0568000800f01ac03d8ebf1c7a153c01685351dd214cc29c8483000e0a3c2be89e70f0206ac0dd8eb90d120adc3d28070800f026c035807b1d7e38f42a785370a6a14e40168025024a016415582150bd2061c02f859700ea2f9c6ae8c830e2e352c00c8171015e001a02cc5370a6a3ba43cc87bd044a027c02e8059041604f4433824a813f120c08882130a9208dc0da87f0813701ac03d8ebf1c7a153c01685351dd214dc2998539043e085c061835700fa17e43de84a113ce2794147838d00ad01ee71e8a5b00d614dc29a8533005a1514012809b1356155c1468ebf00f603a407f811b0b923cf42b8809f0d3a1b0442989671db5027e6d78c0b1aae0f2c629409787120db203dca5b00d6155c75f859b051a26ac04d85370a6614e42418481005a009404b8215114e061c02f8551037229bc03d8a870fe2005204bc199012d026e4d58a5b0186087c0168025010a155c75f827f0afe244c6bf8bf31b1207040ce8468812f09fc16a8bf3033a310412580c7202101ae52e85550a4638f4035802d004a154c19882850b3614942fc821f042a0db43ce805f094606fa035ce3d0c3a186c2aa85b3094a16d42f2808f104e00b40128a5d0aa616bc4ba831d05160a341da806b042e0d5c3ce84a100e2027c21d869d05721fa2035c22506da018650a8a96805b235c71e8ebf06c200b406a8a5d0aa60894198828b00c2154c26380c0805b38f475f835306c200942998537005a296c7d7859d0652023c2f38433044a0bd40b488df013601ac38c880700ae187a035cbf31d36389a027c6251ffa10c2016c5370a7238f475f835306c200b41128e4d0bde0a2c146859b13aa061c02f89d706e6219c61a8ce91a7e2014027405f902a2bfa016c3311c7a3afc10a805f005a0b7c030c2e510ce2bfa02fce3d1d7e0d84012828b0a9e017c4298d2280bf017c38c8853133a217a02fc85317e500b629985390906120471e8ebf06c2155c04785e70866042402f820b09a6121419387ad005a018404b871900d615aa04bcdc5128e201a030cbc5183632a40568dc480bf01d40f6802d97ce30d46ab85dd1a9500961708025042a08441078209005a017c03083531d7e025c19880a7017e03044eb85e70b36279432b40c18aa61dfc0df40bf8b7616dc2aa40a7863e055400a87b9090d025e75f83530422066c104821505c2296c22483290b6e179c12981b90107025c1c7406180be00b40128209010638f403083530652148c433809b97ce30d46a58d37014634fa030c025042201842dd8209042a120412980c101fa026a030c083004a08541088209005a017c0608e3d0a46121c05388df065202fc1aa862900c212c4433844680c30d4c14183f700c21f62053c0250422082406082e11c7a121c198831d0136)) (q (ReplayFast.packedGroup 6 0x17c6a483291c7a045402a8d4b0912167452d8ebd14ba170c683852b03e6097c7058d1909720854670405f9a4e2f7c19987090df61c940fe8c7b00be15143c987090e0a19dc37d87251ba6006c17b824702de33046a181ef057a00a47e280cf1bea0f0c7048659008202240e8814e82df38641388fbd1981017e6938d4d013e350c2468a5d116214ac68383a9077e017c7d782a680bf027c6a18d4700be04944fd817302de087c68c405f8b3a3c3445883fb0d76017c14781ab0f0107f619981fd017a35320fec3330be2349c5ef87090e021cfc37d87250136350c2968d2717be006c07f901302ca0b446838f5903fa351c15288af0f0a0cac21341fd83fa0b0e1308d18857b2894384401d857a03a44638d471a9a30b400e82a5042a08841618d48857b30b400e82bd14b608842e18d49042a0b0e6a5848910fa338215ecd191162097c68342a784be34620b7cc2d01d2080c0b78d471f5e3462152c5d30b9e34641108d4a8547076c3d188da83ef005c2448710836f12243ae87691f76137c2ad85a30a8e18c40db893c838f013400b848903de126c01582f900ee1d5441187531526382c33686790e2a1abc3188f7111ba27e447081f703a205242d281c68217013411a837b06fa005c0f7849b00560be424485fd1f8a1a5c47e850f0d661ac46e986af021619d434086670eda1d743a98f7111ba27e447084df1f76158c1d281d102921694203840e853b16fc45042959c7a2b0a149c4b108e608fc36f4273868a24a2101c203185909ae5ae819c84b718f431b89e284a7159c6ad424d83de208a125c28901fd06ee36381ba846b1c4c7e1422b878e1e0a10cc5190a2a3162109c55505a203f2108c7390a6e2cca107ca1901660eca103c0f1057201c2102c3471195080e0b88c7a84030f8453d41f987c21b6a0f6c3051ccd072618282da838f0c1450d41c5860a1a920d3c305034d070e182866883770c143d341b7860a1d5a099c5e90bca03e2094c029093a04ca090c49b197903be6258513189902fe0ee8e81077501964ca898b131a25844ac894c808b02fc0128065008a0a2c48d40bf85160192022c065008a38f440c81bb111207440e182e90dea02fc20e887a817f06ec44480bf117a01941fa86a1122610a451e892c817f08bc03240458376222471e8819125e07440e182e90dea1c7435086f10dae019408a81c5121e02fc077892b0ae6011449a8645110e04a407c40458376222471e881900ca03bc49583f10ae604540e881c305d21bd438e86f10dae169c04280450eb620a449885450c99011620e841f125a01140908551120603a427f40ef9c7a06ec4448819022a070c1f280ef0a4624c2022c72900ca38f440c83f10a9a011419283830626249c1b7833509ad02fe48782e7037622240328e3d103222f407f80bf01e20cec0db892b00e224b420e857305aa16d4322888501f215142a786c3082213dc493890312620edc189868a838b24bc71e8819037622240e881c305d21bd435086f10d2a071445e80ff01e201c41648935012210942bc80af0a3d071671e81bb11122064497811503a2070c17486f50e3a1d2c37886d70d2a019416382d1126a02140e28545038e10743ad8a2712620f847a841c7837622240328e3d103206643e480e9092e24ac48283f1008a0c944988313076e249a0e2cff5125a0d3c2178247033203a413541c385720aec45e82d1126906ee146806481cb0c4c19840659d7e07144938065010a38f440c8931037624bc1cd80e5111204540e18867123624cc491840907c61074495852706d9071671e8819126206ec497839b00ca039444481dd0386219c48d89331116248c2048ffb0de20f8420e85870dae0214141895710ca240c48780e912c610420ddc0e51112213403240e580ca38f440c89310386246c092893301ca24bc21b893510ce15741f5892b16ea074a032c1c3123624c471e8819038a0494032892f01cb0fa44914065917a071403289351262070c48d8e3d1032222c3788933035e24641f583d11255019649881c3123638f440c888b0dde1dcc37681d710ce0194499863911aa0af449781c701ca0b2c493861104e624ac49684430abe074c21186631dc1039671e881911aa24bc15e81d70c7210a40dd892d0882039413c41c79262070c48d8e3d1032222c378878d126618e47fd858f124e184449541c5911224c40e1891b1c7a206444586f30ef21bbc3b986ed0dc61bd43a588bd022a019449986390f8a1f1c14189030ac20ae40e289351e8e24bc21f839b1c86257c20e892d038e243c0a58249053218243a284a708e1071e16485b71b7617e20e2c1c3123624c471e881911aa2dd44978279108a10a449641c392620a2444481c5125e38f440c839b125e22240e18932838b24cc32a827d1206119c7598ead07c224d470388bc838709f43cd41c18bda22a20dfc015075e118a0ddc41d08523b8449641b994e6273a0dbc2b311e506c67e1802b06d106be2d7843309d606c4324855302221ef423281ab035239ec21b80ff0fe2139c10f8215035e261c09841b189d610cc324846d06ba3a0c22f8329094906be0d78eb9035a08c20d7c649041a082c0d885e5046a3d940d7820b036213ac10686490bca066c07c8503086613141b641b1886619242758a6d0bf2134c225836c835f10ac0d48eb8833b) (ReplayFast.packedGroup 6 0x73e11789cf039e26ec1f388c0839f0fac2ae41cd846a38f42278057005e26440e688ab014a10bc4e182c712e20a340a841cd805e264471e844f00ae08e416381cd12e210742d641cd9c7a021416682d3022a0b1c4c889d106da25c419a83450e7a270a052c0a5018f0a244c840a5909a272402582d1039a029406389c2839b0b444e8884d139238f40ee8057026e0a344e1815112ae25c20a8c41f139e38f442f81d9056205440df86f50ebd04de02580c7810a277a052c9d11c7a217c0ec8f3f0e9e1bdc794402f8516273c71e885f0afe00bc0578289115607344e48a7900ae02942bf82d1037204dc06341cd8d76073421489c2805f0a244e78e3d005e3acc16889c914f2015c052c8f10dbe0294063c27d12a90296455863b1c7a217c0e88a57020a031c34f80a50d2100be4e789d10c6238f442f8289115607440dc8557039e113c35d8ed7005e10a4478849f1385073e14488ab139e38f442f89c91396073c4784177883e05da0e7c085186e02cc5dd41cd9d663b5c4e886e711e1067e48c855682ef245c4e1412f93a2109431a8e3d10be0764097828d115504be7958a4302ee1bc40cf80af0d2a04ba0e2c4d3008906fe3a586eb1d161bf41f089bb063624a41ec8335073e10320b7ce3d04e6015a045ce3d10be09cc4d2808b022e0cd41a5837f06261aa41ee40039d0e045c52885bd11e20a6c0df842502de0c8c4e8834b000505e631d8e3d089e015c4af81cc800710b47e683ad1d0e29c40d985b507ba184c31180030aa617ca052c7470e5a38f442f81d9028e270c0f889d105a223c424a8421029a181422b8179014a070a0a3c7471c7a217c0ec8eaf068a011416e8089038a051c39089d1039e289c478841d0126245c48e83cd1375039614688ab03aa039416889d1083e270c2a6855484730f840ea844f024a29e434e80e505a208e47718056847315cc3038ba081cb113c5338e3d01ca225402b40e58516264416889d11e521bd438e874b1c7a217c2cf8a671e7e270c44a8b71134a0cd404580e506fd08d616889d0839b0b44478411d8296073415c81050492047417685ff0c0213bc00e42218112022c02284d3134904ce09982d484333d5c0258dcc831f0afc0c74213859239ba101c04b10c907f611e8044800b00141c5832683e3107c51341eb839a10847d941df8ad22f920cbce9b015a03ba0c5c56f0a8506266e08915047220f20c2c04b08f50606288800a82df05bc1c1415989e21a4a0abce3d022a3afc5db8c33189602cc10c885e82772174403842110b5037606e80fb009603f207bc5a71501035625c8a9f011e1da2064c189031606040ef80c2817f099463a406181aa1e2a02dc0bf009703dc09d8061030a3d8c02d814103ba012c11281570661018602d81dd0b62255c042819706da0564030822480b703240c1814103ba07ac02d8a7f000a0cc20f5c18d031208841b641c7802e21f20ddc9c913463fec4c7401d8566007208fc2bf0e3500e608f8038836f006c4be407783de01da0b7c575090905a6320825a829f04c4243414983e216a2001c4e30005042e21783a681bf188c1eb40d7802e0a7a064c13f02d1024e35a861d1d6d023613d8c2e8103272411f898e80e708fc4c5406f85a203fa02fc13b027e032202ec0ff05a21d2202ac83f04a5013e31b891f146501362d38249056a0a62025c35f05fd00ce07881050ac209244bc80c6805f0aac15f8e4b11f100760a5862e80173524660849d03de00bc6a6801d18f6002c6a28ae917be006401485890cda19dc71e81151ba61d9c6a58fc5091225a425685090a1e15fc2c18ebd1eca154c6838d430a560bf40f58751067e023425a81bb045900be00e8c7b001635145ef8d49004e330200ecbdf074230b400b8033198200a400e8d4d005e3d5c09280410cee1d9c1a08d48805f00746a6802f1a0e0e846168bdf198200a40f78d4305fa035c026804b19c20854161402f874200746a685b11a96002c6a283bd20260b444268283005e38646e38d19105a0a342e889be806700746a6800b1a8a161c6a4402f81ba404c351828300b900766a48bdf0b62352c0058d45003a349c0408d07074200c40f98c2d1a860bf429880d7198200a40198d3b06a6351c02680470096338410a84cd1a3214fc01785d5009e0a3445f855705a2142a027c0ff05a215744ff404d802e1d0c32c81250cf20e5a019c0170912013a00ec30700bd002e0198c7b1a92017c660800b013e35346a4801d17be0f84574832906be0d841a98d331a9630b469d804d096e042c341823509ea024c68c81c7042a14bc0db8ce11a0e378c7b782910f5d00760058033013e007410f88c68067026c005403181be14dc109402b8e62071200ecd4718f6080c00e400b82de002c6a583631061002e0198c7b065201540a78d4d1a8600ac616836101860d5c6a38e0f1a76105400583ff0fa500ae5ef83291a6600ac02a814f1a9a35242458d430a5a0bf400b81fd1a32085467081f100620f6c25c804b0d7e19b433c850f15261aac2578e0b00de3dc40398581001a17140e88149020211120fec03318f6053c6a6876304c2341a019c14f1a9a350c5ef80191a92017c2458e3d0652330408a8d331a9600cc616821f04ca3462019c0cf0a5a099468c8215006633820a7c14f017a31ea0b7c05f1a91053e6a182fd1a92)))) (q (q (ReplayFast.packedGroup 6 0x5be23988fb00e101b6036904102de194c0bc41eb919229620ecce3d0af501b671e806c811738f4045405f9c7a017a01dce3d007504ee71e813a83ab38f42eb41d19c7a0a8a0e7ce3d052500d671e8034814f38f4053402d9c7a00b20e6ce3d1081072e71e8570837f38f450741bb9c7a0ce20aece3d02b9043671e810c837338f44c041a39c7a10ea02bce3d00ad068671e893a832b38f434741899c7a12c20c2ce3d0f4505e671e82f282ef38f46f9416f9c7a212a0b1ce3d0fdd054671e883c829b38f4427414b9c7a201a0a3ce3d10c5051671e882a827338f442141359c7a20da097ce3d1b89049671e8858823f38f4424411d9c7a217208bce3d1019045671e880a821f38f443a41079c7a20ba081ce3d10ed040671e883881e725244e940ef896e1bec37f87070eda0d0c3c783fd20450396072800a81db3e2c7e440e58a2225f206ac60b1f79031e2d880c39d7e03063f4800281773afc14a40a98b623afc00580ef000502962d88d7f1afa12245f7800b0fd2333406a802912d233bc3b282170cea30f422c88dc813317a409e409780960ef2047cebf1b16002c04785b1133e3634244822717ee17f4668408f801616c44cf8d8d1b1638f404b82e705120a2c13e8bf719a2023c6798217188602b43fb8875105e297c10a8e4b10dd023e121808f0d91025e00585b11b1a362c04b8d77043e08546218cf317ee026466840978016362c2d88d8d0912267c5fb8cd1012e325c00c80a5042e33cc04784b904521da449082bb09b102965fb8d8b1b1a12244cf8c43015a133a04bcbf70016267c6c58e3d0186025c6218e351b1e02b43cf4099815a12ea049cdd50d9902462888002811709fc03581a280ff09744c1825480db062448687fb03122592033cccd18c2099466c405f8876215c0c7829c809b01fc44b82af10fd00ee01d82d1009900ee14688a90516263c42e808100be25bc4e685990dda1b8c37a8687114a01340b281d70fae000c042806d01e603b40338fd904c627047a18297085e06842d8808b1d0a02e401d80c0811704e418a40678b321bc436b806704d101b62cc86f10dae099c033c24900cd01a6217881e809b000c42e828b131e017c4b788ef1166020445686f10dae1bb4371804d00cf0a144a9404d8296013412487ab139a270432284eb1456093a02fc28b000621744c786410102017c09282f10dda38b403580451c9207ec2c886f50d4201a447780ff01e201c416489cd023e27043858285048e23bc001828b131e190442e8081024a0bc437a86a1139a047c4e080ff01e201c437886dd12a638641a6888f00cd01a608a800310ba0a2c4c786410102017c09282f10dda38b403580451c9207ec1638ef280cf000c145898f0c822174040812505e21bd438e857f00ae06ec4d1828110a20edc244851c80bf0a34454402f81e223d2001c003132200bc02f89cf00ce27447598099139209f44558a5f12a9019e02f85c300d2000c063405f80060a2c4c840039c7a217c1108067139e024c37886dd0dea000c4dd805f05ae38f442f806d11e2072c1418955021e0d340d38247029605344b889c30e1608541a74067851a017e00189bb05ce01b447888ab00ce273c05287a10dbe274402f8f2b0c6e272437a83810c9e1a841f0811f0115019e4558003137601b405488f08007000c04880670b8601a603681b90aae03fc36f831680cf02444e780930de21a54376863d000622ac16b8e3d10be01b447881cb0fb61f744e885b101fe1b7c15c822104d60b244b8814b1c52070c03380690202040c32c86fb0ed20c2c26e8c99035e328c53c80af02690246001809113a20296455806d11e20a1407f86df12aa0ae408e8071059225c2048c06d11e2170c2ef805f0dde27243b9864f07da02ec2a2827901172d644e14003851a000a02fc9d100da23c40978090800738f442f806d11e2072c4e7863d01261bd43a5871d000606a40f389c907e6017c4e1816f0122116c4e8841d0b6a022c20c405f93921d2c71e885f00da23c40e581eb084205340df80568007273c04986f50d4201b447880a501d2017c4e4800313a2024444e816f1385000e4e7863d0e9627241f9871d1c7a217c03688f1039603944e1816f08b61074275800301160d9a072c74b1c7a217c03688f1039610840a681bf02f1017e1f7805f0806274202fc06d11e2029407489cf01261bc436b8e3d10be072c4a182750f5a091c4e1861105062554329897102c61704154805f0412176a052c11707e60512049c63d00da372c478406d846a024c45580c71c7a217c04988ab109a27240ec80a5083a01b431a851b08b5024e71e885f0126272421b89d101ca073c4c840e581263b5c4e44093824a113c04980e50516273c71e885f03a20b444e8806d08ba1d1c31a827d14ae2552072c28b14f1024e4c8844f024a01b416889d10576032c4ec89b3139e0f84072869c80db38f442f82d113a200bc4c881d51392015c08388ab012626ec11c88831b5201b420e8176820f38f40ea89c9039a015c017899105a227440ee804b014a02142178e8d030a270c4b883f902a1024e71e885f03aa27240e68057005e264416889d1020e0f940a38f2f092e02cc074806d083a107c0ca89c3068a024a0a3ce3d10be1a4434a872d0e8e051c0f889c283ab0b444e8802f132238f442f884d1156) (q (ReplayFast.packedGroup 6 0xe840118071001a155c145828d039d008e01980230aae12f4145827e80473afc10f8033016e0034011804180ea02d401fc64b0279008e10f8033016e154c29c8537042e0e840c3400d801a00cc0118041007e02141ad8ebf20160e840058057068a034463f825f1a1500fe75f8041007e008c0068223000e085c1d085c305a20d6c00581b9008e05cc6958ce500422842023cc7918d2124430640419d7e00fc001800d0446001c10b83a100161444042836702f2339c69e8d2d00a600840778e40807f3afc0118003001a088c1d0808506c2002c0dc817902e60152011cebf0006087c11187e8801b3afc111821f00061fa410f82170066008c1fa800d07d60fdc7258545010a05bc739804d03a625b44754023843e00cc01f80b7010a181c01f887b0066087c01f80b72016193c7258223000e085c1d0836100fa0d6c27081a903560a84073827f002a01c46898cdf1a0a345c01182f709220c2401085ea807f067c019c223043e00cc1d0800b1d7e00fc0014033842e087c11183a1010a010402380b7008e1fe41198ebf052a000c05a80451c96172c11e827d026a052c0ec8f3300660512023cebf052a000c0158359008a08f40a5818f028d010675f8085042e087c1118289004a08cc3db808b018100fe00385111b7e25ec0bc402b9d7e1e840fd400d9c9e154a004cebf0005001e5f38007000200aa003c00d000e0e8461a8d611aca161c6ab802b002e0e8446f8329001205942a0803c8057331c00383a1186a3584697878901423ea2006cd61001a34bc00383a1186a00241bb400d800e0e8461a8d610002331c6b2848b001a355c00480f4801b001c1d08c35002e358400483290c4234da003cd61001a001c3c48d2f05ee320c5f380191d1e1bec6e9802b198e07bc01489ad1f7a3f140508f4f04e2022461a812b015e085c0e4865900a233a2015cc830dca151400387891a5e320c74787050cee1bec6e9800d05ee2f9c00c8afd198e07bc01489ad036e3ef47e280a10b12010431c82710ac2022461a8127025602bc2c682170cb21e446748051034d003600387891a5e2f9c7d48cc6800f320c5f3801915fa00046b08d65198e07bc0148027015634dc06681270256001c005800d186a00240d8870d01aa0de41e7803f009200aa01fc0190cba03ac08a400d80023594641821f04ca348a003cbe71ac202ac69b82f9198e127401481ef000235942458c8300322bf4067852d000e0f1401f824d0cb2003447e84f30cda1d74387872b06823e347cf8df50b0a16ac0f6403f800235942968be71906033409581271ac202ac69b8cc70052122c00c8afd008e01dc336875d007e0d047c68585010e01240288c35042e33a2043c087093a00a40f781c3034e1dd43628899129612bc0ff8e4880ef14b4245865b0e4a01dc39d8df509660cdc1b983fd06a234fa066cbe71ac202ac69b82f9198e00a40f780011aca122c64180191ee219b432d8dd30e4a1cec7ae8fbd06e609c40578743008e03346a8852d1bea01dc10e83ab1a7d03365f380ab1a6e35846638c8300323dc43368dd31f7a09c40008d651c322542057c0cf019a354470c8d0e815700046b28d6117ce320c66380270652355a050c49d014202ac0578017005207bc57e87891a5e0bdc435874d12fa0c0431c86fb1ba63ef40fa810515da1ddc3be86dd034e19bc0698fc68223044409e8159816e15520a6c3931bed04e61ed8bd082431274090411986ea38fa08ac0170e6d02de168801d0b6214a4145828511760cf453e85b702da1fe414688df0faa194405b84d3016a01843c58d711c4d02e65f48265177902de44f81a3040e0e5200ec01d023216bc2a7840b0b62007432281cd083a17e4155828b09fa13dc05a8003008a13b416885450b86045402b803b0c7e02dc09c82ef02b208ec0a586f50dda12240448e850d0e38b405c81c7045904e615584211d4e13ec3cb86f50dda122438e8e2d027205347aa85c71df104e675386f10dae0224742817104dd02de2a784f7000600ec0e6841d051613f4022840b0b620b442e181390daa261405b85b9076e0cd418981b30f610736145854f09fa13dc05a8003008a102c27682d10afe170c0eb85af022a015c01d8e9d039a02dc71c869b130a16e41db8489096e3eec76984de83af153c27b800309fa0114205828b05a20aac104814b0f7e1f0446c88e303ae07e4320839904221cd447742118aca116a104c2ab0516153c27e84f70006011420582d105721f2c47d87cd027226141cc873500761594547401d8b6e0a2c168801d005b07e447d401d85a2179400e8071051a03fa00ec28b05a200b400e86e30dda16dc2f2828d038205bc75082059d7e073a016c01d0dc61bb42db85e50bc60a2c16888c509ce03fc016816f000607e43208071039e0bba00ec28b05a216dc2f2801d02de07e42f0861d113603020b7c0ff02dd00762da85b70b420b4410288fb12c20074143894c840b0b442db85e503f2031a00ec01d0f5623b20fcc2ad0572233a091c04b024500160da800483b716c4112401180220252000c5b1000101ee2d889f08027004c03d41d183f20ada0c2c483040904560c281db022a07420fdc1cf00e105e65178179190107c629a8256836715cc501888707e206cc4428419042107660ec816282f327bc00540818102047208ac1d70229) (ReplayFast.packedGroup 6 0xccc005833101fa0114043804c808b03742d8800b0002001c10a8101008a0c740ad82d50b86014c043c5110011020e0068ebb1ca20cc404380b30aae02e40418f0d1d7a059c1098391025e00b422c4083801a16c410a8e4d0bd2039c09e8083070a0db2043c5b1001a002c19980070032041c04380338a96023401980530b0e07dc5f04107801a0ccc75d828303ce138423083bb020e08541a981a4820f008c3dd80e081970aac04080091366032c11f841d027604bc1d78404808b089c0ae401f803e0112023c227008d028611380a080db089c036409d844e0272082c4fd008901ae03580448023004402240c5818a0112041c2270105040e0c3804480fb089c03e4077844e01da04ac09500890406136804481ef173402240f592720112039c22700e501d61138074804b089c01240f3844e2a62077ce33008903b63ce804481d708dc02240e784620112072c2330089038e106804481bf082c02240d98912046206bc1590aa5035615b80b901e5034e1b685c9060611fa027c1cb00c21b044ff84c1009e0bac07b84d5020103460e081890112248c239404d809a014a066c0b9019a1f944cb81a90aaa394c45340cd8172393445c85f6817b3af405b900a81673d9400e86068163015c00540af9cae011202ac50d0089004e1078602800b35545f08d290e9a04a4661400380260014001865300a9026e2bb89e6812302dc32282c90225023e2a5887c806b006c01a814101fe3b5c00f8024806b02f400d814101fe0b4401a828b004a09b4269806b042a015c42980a4806b050407f80dd01f6036404d80bd07420fec34482cd0cc207840ed86130c2a21a40bd81e304ee1a642268034803f0244006808f003e006c05885b101662ee45db8489044e0ca40668ba8811f007c2d883f5044e02e422785570036023c05740bb82ee3cca057c39d048a1b44391409189a616c4006895b018a0daa00fc3f7001602ec00680a9001616c4113801f065202440568197180630145fc84891f1a1d746e98a9b1799024600585b107ea02e42ab8009011f3ccc0bb81ea803f16c400683f501720f84068808f0152002c2d882270122007c12086cf0e060c346d283771809007e054808f003e02b40cb80ae8123002c2d88371083a02a4047801f012202b411f80af980602bc602409181222a540a540d1886a0dc2067c42f026d033628885fd12d22a945d840c18312067205fc00d044902e60d7843309d600341b840b582be0aa2024c519009102be05a8fda815704a462e40a39eae046a042c08515a5011e14481fd0311006e00585b1000e006c05185110912011c5ec800d06522eb4255812117b60f6c3b0822b17a21db45ee821509ba0d4c06385d517c5011e051801b001a16c4003800b0156002c2d880070a220ca409087df0ec21db43b286750a0a122470284db09ba11dc23c85c30292296c0578353008e06f42e7821519d502be6a08c2b01ae32fa055ccbb03ee30a2051c01b00162f94696800d02ae33141948493005234d446e87a9014619c46738d3d0cfa08541a987d1018e05d46ad401b8b62001c248800b001a02bc055801b179225fc5d6401b803605fa05ac46f0a0102ae0558be4815f001c248800b0a22077c055cc330926106c1d140a794822782036cebf00d9022e75f808a80bf3afc02f40a19d7e075204ecebf029d020675f808081233afc0b440899d7e1b7a043cebf014d020e75f816a80fb3afc06f40779d7e4102039cebf0261015e75f805680c33afc34e405d9d7e389a02acebf02a100ee75f811e80633afc08b40139d7e043a002cebf020d000e75f810280030e8400080bd066100060018f6d000203fa001c01d000202f42d880ff08a6037407e8153001e3c3409f828901b6042477685b3042638c400281331c75000616880bd0aae265c168855705163afc0098183031a0aac16885570006012c0e580010b2a07a405e80e90a8a00c401d84170436259c260401380020b442ab85950b36012c02e81e91ece032405e85b10062402c088803b01f605f4112801310a627dc1d8403b8062046a000c2d10aae16540258f67017a0a2c1428f57023600040c681231e7a3afc07480030c6600ec14a80b5013a015c2c580730249000675f804b01f602f47ab82d10aae165408d828b0b3601740f48f67019216c402a8225002604444fb832f0002000c429853a80ab0b4407140419d7e002c0208c3280a700342d88007091e358c6198be5002e014c64080551ab605c443e8ce7042a0994063405597ca00346198493001a30cc00b85b1000e123c02a405397ca003461980170b62001c2478053092601561a980ed1a79014e0068c3300a6355446f849305a2051a029cd5b001a30cc1f0800b092611440a389090239014604181851e4a0554009404d9ac6174406340498a22001a023cc3104b22372020c5b10122001a010c007003202e41328c1518ba32040fb800a803300646988d63062e00842d8800701ca332200ccd63062e2fa400680190082002c20985b1000e123c2888ac5065234e2020c31717d2358c2d88d590082001c2478cc9093a00a426584ac80832fa40198d631ab20c5c2d880070032123c0968181140d00ce66186271991008e3c58061017e10e2006c0851d7e00340198217043e0e8401180b70aa614dc29c81870081008e75f8033043e))) (q (q (ReplayFast.packedGroup 5 0x74059900b004a040a019ca67004a0392005c21505560034002802d0b62001c01985450b36165400e80b3201615543a481f101f2040c039807d0662002c0668385063e0db40b080b5083a013c6aa8c2f19c6029c06c8be0806716c40038215001a00140168285091e299c0058033012200ec0208045045e0b1c02b807f021601340b181bf034200240248872809b002c261849300920182022c013031100ee005800718d205e45de81191829004e00580130082022402484928067001c48085d9122201240fb849d027100b61468005800a00b41478033000203744d380250136038c0804033805a0a3c00285b1006602fc01280e301be00ec04d801f01ee0fec7988323064200541288486807716c40168005051e00cc05f800d00d6038c0e280df029a026c75e80f700760664199855d00ae0d4c15b8cd51b3236740538da11b3e10f46c9403b840a00ac03885c300ba03545cc4033842a009407a400580660014013c03506650016016828f000a02e4168803a800b00b400680330b62001c2ab848f0032013401781650036006424787ed000a009c022851717ca26b45e4404d8fda2ef46408c1518f202ac186402f96b6152c0178e5e808b161c4398e5e804f2f6465d8d2d004e31e2019c02d006602e4168828f01fe00ee00d803b01a231f201dc1d1016100ce2d88007005a0a3c2ab8271091e006c01980ff1eae03744d3855d0402353c684809b1aaa330c27282fd0a6207cc259849d0cd500ce2ab800d0b62001c247802d00320084019855d018e05941388215058e053415b8ce3185e35545f08cc3100a023c02c40338aae00642ab800d000e0024005817900662d6a016c5b1005a00d401d8045009a027c458806d004a0b4402d406d842a026403a8102809b0114168803b005a00d42d8802500d60134061805d145e09940f5404d808a0b4401d802d004a071403583f707e616c410a80e701ca02540da8615049e015c026404580760a0c006802d006a050c2d8806d13ba0fcc022406d8116009403582d50185018e4e2823f0239013604080cb11b226344c9898b0a7a2582022c0cf032a002411f80648077006c016c283001a011401681dd00960b444ee83bb00da0312016c0450b620134031803b012e03f406d8e6f005900ee031800101d20a0c00685b1011602943f484590062000c01d806a80c70004031403b81e601dc050863103d609bc36b86f11b9613a401d4063842a0094080404d808a013401285b100b701ac016c02d0185014e01280ea809b3aec0228215004a039a022c00d008a0774025820300b60eec75d821500c60d4c19940458b62001c0418001027e) (ReplayFast.packedGroup 4 0x7c233401381760c5a005c001015e16c4144827d0516031400580b9059e391c00281a9035606b429280d70fe2005401c801187f60f4a005c0010b620a24145800d000e155c00c8021005e30540388bbd1902317410a8fc5012631a2002c64b059e172c03d8113004500060008027000200141dc800b004a0014016800100160a1400983e107e20fd400b80b7042a071400886d301c9005e006802500d6005c015819900d21074429801c802f009400682ab042a0b540738193083a10bc00e4013801a299c0198215016e00c4015400b8002006c1994001801600d400280010b3e086401685b1001a01bc07d8f6701fe269c06e89830316276c19880d3031a214c063400b805a00142d8800d00160fc42ce801b07ea0ca400980bf016e030c015816503320d4c02880570152019c4688029015a005c01e401387c2003414282ab042a004c16382d1004a039c04a80ed03262924021841d003b00240318064802708140bc8008801700b400285b1001602dc009801d201600ac0be8853018500760098005001602dc006802d0b62299c00e80318322014a009c005001602dc006802d0b6200c42ca80b320160e44009808502fa01e403088530fd1004e009810d018100c601080c6803b022c03884590fd2058c07880308017001410a800b0066)) (q (ReplayFast.packedGroup 3 0x1d413e82890012192c2e585f5022625d4007c3fb056e0f52004c28b0012011c11e8012800f0a2c13e82c1059e065411e8008800b002c000828904fa0a2c0038e4b001a0014786819b0aae003c05e80d70c96391c04e8537035609dc00840058b62001400c8021005e01c2003c00105160a242d88007059e155c2478019001a0854017803a801716c40008017017e392c14580df0512002c7238055035206ac0d6807b020a1fc400a803907f60adc0538008801700042d8800b002e071413e82890516392c00680af00be00240cb81ba802f00340058001015e16c410a82cf01de09f414581950012005c02b8196802f) (ReplayFast.packedGroup 2 0x1401a8001000e012c2d880c90cc20b441458ed70c2609f47b389a701ba028c44881e50952000a003c00504960002001c0a700050016000800505123b5c168828b059a07842ab827d001a00dc0c887f501c200e40074005800216c40058005051601d40038009007e155a004ce4b0516))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25712 : (runProg 6 (evenMask 217) (s25712,get4 s25712 0) p25712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h42 h82 h84 h86 h88 h90 h92 h100 h102 h104 h106
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u86 (R u84 (R u82 Z902 82) 84) 86)
  have u114 := (R u86 (R u84 (R u82 Z903 82) 84) 86)
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u84 (R u82 Z998 82) 84) 92)
  have u68 := (R u92 (R u84 (R u82 Z1010 82) 84) 92)
  have u116 := (R u92 (R u84 (R u82 Z1011 82) 84) 92)
  have u22 := (R u86 Z1076 86)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s25712 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1044 u22 22),(R (R Z5974 u68 68) u88 88),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2301,(R (R Z6865 u68 68) u104 104),Z2301,Z2301⟩,(R u63 Z3233 63)⟩,⟨⟨(R u102 Z288 102),Z4918,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u92 Z1427 92),(R Z6236 u83 83),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u113 Z2531 113),(R (R Z7092 u88 88) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3378⟩,⟨⟨(R u15 Z513 15),Z5432,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6396 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2850 127),(R Z7486 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3637⟩,⟨⟨Z702,Z5705,Z702,Z702⟩,⟨Z2001,Z6656,Z2001,Z2001⟩,⟨Z3073,(R Z7717 u104 104),Z3073,Z3073⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4810,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z6023 u68 68),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2352,(R Z6930 u83 83),Z2352,Z2352⟩,(R u127 Z3256 127)⟩,⟨⟨Z354,Z5032,Z354,Z354⟩,⟨Z1494,(R Z6280 u83 83),Z1494,Z1494⟩,⟨(R u49 Z2610 49),(R (R Z7155 u104 104) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3456⟩,⟨⟨(R u79 Z557 79),Z5461,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u100 Z1799 100),Z6496,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z7519 u88 88) u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3690⟩,⟨⟨(R u15 Z732 15),(R (R Z5818 u42 42) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2095,(R Z6708 u116 116),Z2095,Z2095⟩,⟨Z3124,(R Z7826 u104 104),Z3124,Z3124⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4851,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1203 u20 20) u22 22),Z6072,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6990,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5099,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u86 Z1528 86),Z6320,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2727 113),(R (R (R Z7313 u83 83) u88 88) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3536⟩,⟨⟨(R u92 Z607 92),Z5504,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1894 u38 38),Z6540,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2958 113),(R Z7545 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3756⟩,⟨⟨(R u79 Z754 79),(R (R Z5843 u42 42) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2191,(R (R Z6741 u68 68) u104 104),Z2191,Z2191⟩,(R u127 Z3166 127),(R (R Z4163 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4887 u42 42) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1295 26),Z6120,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2502 u104 104),(R (R Z7061 u83 83) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3321⟩,⟨⟨(R u65 Z446 65),Z5147,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6364 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7404 u88 88) u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3579⟩,⟨⟨(R u79 Z659 79),(R (R Z5656 u42 42) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1968 102),(R Z6592 u116 116),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z3025 63),(R (R Z7564 u88 88) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3795⟩,⟨⟨(R u79 Z787 79),Z5870,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2242,(R (R Z6801 u68 68) u88 88),Z2242,Z2242⟩,Z3208,(R (R Z4667 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4763,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1051 86),(R Z5986 u68 68),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2313,(R Z6872 u68 68),Z2313,Z2313⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z308 15),(R (R Z4959 u42 42) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z6244 u83 83),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u49 Z2542 49),Z7102,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3399⟩,⟨⟨(R u15 Z524 15),Z5441,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6408,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2860,(R Z7496 u88 88),Z2860,Z2860⟩,Z3644⟩,⟨⟨Z714,Z5729,Z714,Z714⟩,⟨Z2019,Z6672,Z2019,Z2019⟩,⟨Z3088,(R Z7730 u116 116),Z3088,Z3088⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4827,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1130,Z6030,Z1130,Z1130⟩,⟨(R u102 Z2376 102),(R Z6949 u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u127 Z3260 127)⟩,⟨⟨Z363,(R (R Z5038 u42 42) u106 106),Z363,Z363⟩,⟨Z1499,(R Z6286 u83 83),Z1499,Z1499⟩,⟨(R Z2668 u36 36),Z7165,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3465⟩,⟨⟨Z574,Z5485,Z574,Z574⟩,⟨(R u100 Z1846 100),Z6512,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z7526 u88 88),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,Z3703⟩,⟨⟨(R u79 Z742 79),(R (R Z5822 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2107 u42 42),(R (R Z6715 u68 68) u83 83),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3137 63),(R Z7832 u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4856,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u26 Z1236 26),Z6088,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7018 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u1 Z408 1),Z5124,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u86 Z1535 86),Z6336,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2743 113),(R (R Z7319 u83 83) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3545⟩,⟨⟨(R u15 Z619 15),Z5508,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u102 Z1901 102),Z6552,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u26 Z2972 26),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z3761⟩,⟨⟨(R u15 Z759 15),(R (R Z5847 u42 42) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2205,(R (R (R Z6765 u68 68) u83 83) u88 88),Z2205,Z2205⟩,Z3188,Z4360⟩⟩,⟨⟨⟨Z258,Z4892,Z258,Z258⟩,⟨(R (R u26 (R Z1310 u18 18) 26) u28 28),Z6132,(R (R u26 (R Z1310 u18 18) 26) u28 28),(R (R u26 (R Z1310 u18 18) 26) u28 28)⟩,⟨(R u49 Z2509 49),(R Z7068 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3327⟩,⟨⟨Z459,Z5169,Z459,Z459⟩,⟨(R Z1627 u28 28),(R (R Z6373 u88 88) u104 104),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z7409 u88 88),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3595⟩,⟨⟨Z679,Z5662,Z679,Z679⟩,⟨(R (R u102 Z1972 102) u104 104),Z6612,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u63 Z3036 63),Z7583,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3810⟩,⟨⟨(R u79 Z792 79),(R Z5890 u83 83),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2261,(R (R Z6805 u68 68) u88 88),Z2261,Z2261⟩,Z3216,Z4739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4767,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1058 86),(R Z6000 u68 68),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2319,(R (R Z6881 u68 68) u116 116),Z2319,Z2319⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z318 15),Z4965,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1447,(R Z6260 u83 83),Z1447,Z1447⟩,⟨(R u49 Z2547 49),Z7124,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3432⟩,⟨⟨(R u79 Z539 79),Z5449,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6434,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2871,(R Z7500 u88 88),Z2871,Z2871⟩,Z3661⟩,⟨⟨Z718,(R (R Z5735 u42 42) u106 106),Z718,Z718⟩,⟨(R Z2027 u104 104),Z6688,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3097 u28 28),(R Z7766 u116 116),(R Z3097 u28 28),(R Z3097 u28 28)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4836,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1176 u83 83) u88 88),Z6042,(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨Z2384,(R Z6955 u88 88),Z2384,Z2384⟩,(R u63 Z3265 63)⟩,⟨⟨Z369,Z5051,Z369,Z369⟩,⟨Z1504,(R Z6292 u83 83),Z1504,Z1504⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z7171 u116 116),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3501⟩,⟨⟨Z587,(R (R Z5491 u42 42) u106 106),Z587,Z587⟩,⟨(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116),(R Z6522 u116 116),(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116)⟩,⟨(R u49 Z2932 49),(R Z7530 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3719⟩,⟨⟨(R u79 Z746 79),Z5834,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2125,(R Z6722 u68 68),Z2125,Z2125⟩,⟨(R u127 Z3151 127),(R Z7846 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4878,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1277,Z6096,Z1277,Z1277⟩,⟨Z2465,Z7025,Z2465,Z2465⟩,(R u127 Z3297 127)⟩,⟨⟨(R u1 Z421 1),Z5133,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1542,Z6344,Z1542,Z1542⟩,⟨Z2753,(R (R Z7355 u83 83) u104 104),Z2753,Z2753⟩,Z3551⟩,⟨⟨(R u15 Z634 15),(R (R Z5633 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1923,Z6562,Z1923,Z1923⟩,⟨(R (R Z3013 u90 90) u114 114),(R Z7555 u88 88),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,Z3765⟩,⟨⟨(R u15 Z763 15),(R (R Z5851 u42 42) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2214,(R (R Z6779 u68 68) u88 88),Z2214,Z2214⟩,Z3195,(R (R Z4621 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z4899,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1341,Z6148,Z1341,Z1341⟩,⟨(R u49 Z2515 49),Z7080,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3353⟩,⟨⟨(R u26 Z471 26),(R (R Z5175 u42 42) u106 106),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1631 u28 28),(R Z6378 u88 88),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u63 Z2815 63),Z7442,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3616⟩,⟨⟨Z689,(R (R Z5690 u42 42) u106 106),Z689,Z689⟩,⟨(R (R u102 Z1976 102) u104 104),Z6624,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z3049 127),(R Z7630 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3817⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5942 u116 116),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z2276 100),(R Z6835 u68 68),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3223,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4806 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z6016 u68 68),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2345,(R Z6894 u104 104),Z2345,Z2345⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z343 79),Z4999,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1470,(R (R Z6268 u83 83) u104 104),Z1470,Z1470⟩,⟨(R u49 Z2596 49),Z7135,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3439⟩,⟨⟨(R u79 Z550 79),Z5453,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1789 u36 36),Z6442,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2878,(R (R Z7515 u88 88) u104 104),Z2878,Z2878⟩,Z3670⟩,⟨⟨Z722,Z5747,Z722,Z722⟩,⟨Z2040,Z6700,Z2040,Z2040⟩,⟨Z3109,(R Z7818 u104 104),Z3109,Z3109⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4844,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1190,Z6052,Z1190,Z1190⟩,⟨(R u102 Z2394 102),Z6969,(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u63 Z3269 63)⟩,⟨⟨Z378,Z5089,Z378,Z378⟩,⟨(R u26 Z1512 26),Z6306,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2707 49),(R (R Z7309 u83 83) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3519⟩,⟨⟨(R Z591 u28 28),Z5496,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z1886,Z6530,Z1886,Z1886⟩,⟨(R u113 Z2947 113),(R Z7538 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3735⟩,⟨⟨(R u79 Z750 79),(R (R Z5839 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2133 u106 106),(R Z6729 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3162 127),Z4008⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4883 u42 42) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6108 u83 83),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2477,(R Z7034 u116 116),Z2477,Z2477⟩,Z3317⟩,⟨⟨(R u65 Z434 65),(R (R Z5141 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6352 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2775 u22 22),(R (R Z7382 u83 83) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3572⟩,⟨⟨(R u79 Z648 79),Z5640,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1958 102),Z6572,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z3018,(R Z7560 u88 88),Z3018,Z3018⟩,Z3773⟩,⟨⟨(R u15 Z767 15),Z5864,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2237,(R (R Z6796 u68 68) u88 88),Z2237,Z2237⟩,Z3199,(R (R Z4660 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u86 Z281 86),Z4903,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1364 u28 28),(R Z6160 u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2519 49),(R Z7085 u88 88),(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3372⟩,⟨⟨(R (R Z506 u66 66) u90 90),Z5187,(R (R Z506 u66 66) u90 90),(R (R Z506 u66 66) u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6390 u88 88) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2837 127),(R Z7472 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3620⟩,⟨⟨Z693,Z5700,Z693,Z693⟩,⟨Z1984,(R Z6640 u104 104),Z1984,Z1984⟩,⟨(R u127 Z3061 127),Z7710,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3829⟩,⟨⟨Z943,(R (R Z5966 u68 68) u83 83),Z943,Z943⟩,⟨(R u100 Z2288 100),(R (R Z6849 u68 68) u104 104),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3227,Z4749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4757,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1045 u22 22),(R (R Z5976 u68 68) u88 88),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2302,(R (R (R Z6866 u68 68) u104 104) u116 116),Z2302,Z2302⟩,(R u63 Z3235 63)⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4953,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z6238 u83 83) u88 88),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u113 Z2534 113),(R Z7093 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3380⟩,⟨⟨(R u15 Z517 15),(R (R Z5436 u42 42) u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6398 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2852 127),Z7488,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3639⟩,⟨⟨Z703,Z5706,Z703,Z703⟩,⟨Z2002,Z6660,Z2002,Z2002⟩,⟨Z3079,Z7725,Z3079,Z3079⟩,Z3847⟩⟩,⟨⟨⟨Z88,Z4811,Z88,Z88⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z6024 u68 68),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2358,Z6944,Z2358,Z2358⟩,(R u127 Z3257 127)⟩,⟨⟨Z356,Z5033,Z356,Z356⟩,⟨Z1495,(R (R Z6282 u83 83) u116 116),Z1495,Z1495⟩,⟨(R u113 Z2632 113),(R Z7156 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3458⟩,⟨⟨Z562,Z5462,Z562,Z562⟩,⟨(R u100 Z1800 100),Z6504,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z7520 u88 88),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,Z3696⟩,⟨⟨(R u15 Z734 15),(R (R Z5819 u42 42) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2096,Z6710,Z2096,Z2096⟩,⟨(R u63 Z3125 63),(R Z7828 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4852 u42 42) u106 106),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z6076 u104 104),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6994 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3274 63)⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z5100,(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1529,(R Z6324 u104 104),Z1529,Z1529⟩,⟨(R u113 Z2732 113),(R (R Z7315 u83 83) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3540⟩,⟨⟨(R u92 Z610 92),Z5505,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R Z1896 u38 38),(R Z6544 u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2961,(R (R Z7546 u88 88) u104 104),Z2961,Z2961⟩,Z3758⟩,⟨⟨(R u79 Z755 79),(R (R Z5844 u42 42) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2193,(R Z6743 u68 68),Z2193,Z2193⟩,Z3177,Z4328⟩⟩,⟨⟨⟨Z244,(R (R Z4888 u42 42) u106 106),Z244,Z244⟩,⟨(R u26 Z1298 26),Z6126,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2503,(R Z7063 u83 83),Z2503,Z2503⟩,Z3324⟩,⟨⟨(R u65 Z449 65),(R (R Z5165 u42 42) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6368 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u102 Z2787 102),(R Z7406 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3589⟩,⟨⟨(R u79 Z660 79),Z5659,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1969 102),Z6596,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z3030 63),(R (R Z7565 u88 88) u116 116),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3797⟩,⟨⟨(R u79 Z788 79),Z5872,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2248,(R (R Z6802 u68 68) u88 88),Z2248,Z2248⟩,Z3209,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4764,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1052 86),(R Z5988 u68 68),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2314,(R Z6876 u68 68),Z2314,Z2314⟩,(R u63 Z3239 63)⟩,⟨⟨(R u15 Z309 15),Z4962,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z6250 u83 83),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u49 Z2543 49),Z7103,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3413⟩,⟨⟨(R u15 Z525 15),Z5442,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6410,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2862,(R Z7497 u88 88),Z2862,Z2862⟩,Z3647⟩,⟨⟨Z715,(R (R Z5732 u42 42) u106 106),Z715,Z715⟩,⟨Z2022,Z6676,Z2022,Z2022⟩,⟨(R Z3093 u28 28),(R (R Z7751 u104 104) u116 116),(R Z3093 u28 28),(R Z3093 u28 28)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4831 u42 42) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1141,Z6032,Z1141,Z1141⟩,⟨Z2377,(R Z6951 u88 88),Z2377,Z2377⟩,(R u127 Z3261 127)⟩,⟨⟨Z364,(R (R Z5039 u42 42) u106 106),Z364,Z364⟩,⟨Z1500,(R Z6287 u83 83),Z1500,Z1500⟩,⟨(R (R Z2670 u20 20) u36 36),Z7166,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3467⟩,⟨⟨Z576,(R (R Z5488 u42 42) u106 106),Z576,Z576⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z6516,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2912,(R Z7527 u88 88),Z2912,Z2912⟩,Z3706⟩,⟨⟨(R u79 Z743 79),Z5824,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2108 u42 42),(R Z6716 u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3138 63),(R Z7840 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4857,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1238 26),(R Z6090 u116 116),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7019 u104 104) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u1 Z411 1),Z5126,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1536,(R Z6338 u116 116),Z1536,Z1536⟩,⟨(R u113 Z2744 113),(R Z7331 u83 83),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3546⟩,⟨⟨(R u15 Z621 15),Z5595,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1905 102),Z6556,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u26 Z2978 26),(R (R Z7550 u88 88) u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3762⟩,⟨⟨(R u15 Z760 15),(R (R Z5848 u42 42) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2210,(R (R Z6770 u68 68) u83 83),Z2210,Z2210⟩,Z3189,(R (R Z4525 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4895,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R u26 Z1311 26) u28 28),Z6136,(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨(R u49 Z2510 49),Z7071,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3328⟩,⟨⟨Z460,(R (R Z5172 u42 42) u106 106),Z460,Z460⟩,⟨(R Z1628 u28 28),(R (R Z6374 u88 88) u104 104),(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z7410 u88 88),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3613⟩,⟨⟨Z682,Z5684,Z682,Z682⟩,⟨(R (R u102 Z1973 102) u104 104),Z6616,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u63 Z3037 63),Z7584,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3811⟩,⟨⟨(R u79 Z793 79),Z5922,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z2273 100),(R Z6816 u68 68),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3220,Z4740⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1075 u81 81),(R (R Z6004 u68 68) u104 104),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2342,(R Z6883 u68 68),Z2342,Z2342⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z4984 u42 42) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1452,(R Z6262 u83 83),Z1452,Z1452⟩,⟨(R u49 Z2549 49),(R Z7125 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3433⟩,⟨⟨(R u79 Z543 79),Z5450,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1765,Z6436,Z1765,Z1765⟩,⟨Z2872,(R Z7512 u88 88),Z2872,Z2872⟩,Z3663⟩,⟨⟨Z719,(R (R Z5736 u42 42) u106 106),Z719,Z719⟩,⟨(R Z2028 u104 104),(R Z6692 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3100,(R Z7798 u104 104),Z3100,Z3100⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4837,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1177 u83 83) u88 88),Z6044,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u102 Z2388 102),(R (R Z6956 u88 88) u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u63 Z3266 63)⟩,⟨⟨Z372,Z5053,Z372,Z372⟩,⟨(R u26 Z1506 26),(R Z6294 u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2700,Z7172,Z2700,Z2700⟩,Z3505⟩,⟨⟨(R Z588 u28 28),(R (R Z5492 u42 42) u106 106),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116),(R Z6524 u116 116),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116)⟩,⟨(R u113 Z2940 113),(R (R Z7532 u88 88) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3722⟩,⟨⟨(R u79 Z747 79),Z5835,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2128,(R Z6726 u68 68),Z2128,Z2128⟩,⟨(R u127 Z3152 127),(R Z7849 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4880,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1280,Z6098,Z1280,Z1280⟩,⟨Z2468,Z7029,Z2468,Z2468⟩,(R u127 Z3299 127)⟩,⟨⟨(R u1 Z423 1),Z5134,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u86 Z1546 86),Z6346,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2755,(R Z7368 u83 83),Z2755,Z2755⟩,Z3563⟩,⟨⟨(R u79 Z645 79),(R (R Z5634 u42 42) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1955 102),Z6564,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u114 114),(R Z7557 u88 88),(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R (R Z3015 u90 90) u106 106) u114 114)⟩,Z3767⟩,⟨⟨(R u15 Z764 15),(R (R Z5852 u42 42) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2217,(R Z6791 u68 68),Z2217,Z2217⟩,Z3196,(R (R Z4653 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z4900,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1355,Z6152,Z1355,Z1355⟩,⟨(R u49 Z2516 49),Z7081,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3355⟩,⟨⟨(R u26 Z473 26),(R (R Z5176 u42 42) u106 106),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u92 Z1644 92),(R Z6380 u88 88),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u63 Z2821 63),(R Z7446 u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3617⟩,⟨⟨Z690,(R (R Z5691 u42 42) u106 106),Z690,Z690⟩,⟨Z1977,Z6628,Z1977,Z1977⟩,⟨(R u127 Z3050 127),(R Z7631 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5954 u68 68),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z2277 100),(R Z6837 u68 68),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3224,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4807,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1110 86),(R (R Z6020 u68 68) u116 116),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2347,Z6899,Z2347,Z2347⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z5005 u42 42) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1471,(R Z6272 u83 83),Z1471,Z1471⟩,⟨(R u49 Z2597 49),Z7136,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3451⟩,⟨⟨(R u79 Z551 79),(R (R Z5457 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u100 Z1796 100),Z6444,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2883,(R Z7516 u88 88),Z2883,Z2883⟩,Z3680⟩,⟨⟨Z723,Z5750,Z723,Z723⟩,⟨Z2050,(R Z6702 u116 116),Z2050,Z2050⟩,⟨(R u92 Z3110 92),(R Z7821 u104 104),(R u92 Z3110 92),(R u92 Z3110 92)⟩,Z3874⟩⟩,⟨⟨⟨Z146,Z4845,Z146,Z146⟩,⟨Z1191,Z6060,Z1191,Z1191⟩,⟨(R Z2397 u106 106),Z6970,(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z5091,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u26 Z1513 26),Z6308,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2712 49),(R (R Z7310 u83 83) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3521⟩,⟨⟨(R u92 Z594 92),Z5497,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1891,Z6532,Z1891,Z1891⟩,⟨(R u113 Z2953 113),(R (R Z7539 u88 88) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3739⟩,⟨⟨(R u79 Z751 79),(R (R Z5840 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2134 u106 106),(R Z6730 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3163 127),Z4040⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4884 u42 42) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6110,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2478,Z7036,Z2478,Z2478⟩,Z3318⟩,⟨⟨(R u65 Z437 65),Z5144,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6358 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7390 u83 83),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3574⟩,⟨⟨(R u79 Z656 79),Z5647,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1959 102),(R Z6576 u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z3019 63),(R (R Z7561 u88 88) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3774⟩,⟨⟨(R u15 Z768 15),Z5866,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2238,(R (R Z6797 u68 68) u88 88),Z2238,Z2238⟩,Z3200,(R (R Z4661 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u102 Z282 102),Z4906,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1393 u83 83),Z6164,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u49 Z2520 49),(R (R Z7088 u88 88) u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3373⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),Z5189,(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6392 u88 88) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2846 127),Z7477,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3632⟩,⟨⟨Z694,Z5701,Z694,Z694⟩,⟨Z1989,(R (R Z6644 u104 104) u116 116),Z1989,Z1989⟩,⟨(R u127 Z3062 127),(R Z7714 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3830⟩,⟨⟨Z1023,(R (R Z5968 u68 68) u83 83),Z1023,Z1023⟩,⟨(R Z2291 u106 106),(R Z6854 u68 68),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3228,Z4750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4760,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1046 u22 22),(R Z5978 u68 68),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2303,(R (R Z6867 u68 68) u104 104),Z2303,Z2303⟩,(R u63 Z3236 63)⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4954,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z6240 u83 83) u88 88),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u113 Z2537 113),(R Z7094 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3395⟩,⟨⟨(R u15 Z518 15),Z5439,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6400 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2855,(R Z7490 u88 88),Z2855,Z2855⟩,Z3641⟩,⟨⟨Z704,(R (R Z5725 u42 42) u106 106),Z704,Z704⟩,⟨Z2015,(R Z6664 u116 116),Z2015,Z2015⟩,⟨Z3082,Z7726,Z3082,Z3082⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4812,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z6026 u68 68),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2364,(R Z6946 u88 88),Z2364,Z2364⟩,(R u127 Z3258 127)⟩,⟨⟨Z357,(R (R Z5036 u42 42) u106 106),Z357,Z357⟩,⟨Z1496,(R (R Z6284 u83 83) u116 116),Z1496,Z1496⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z7157 u104 104),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3460⟩,⟨⟨Z565,Z5463,Z565,Z565⟩,⟨Z1808,(R Z6506 u104 104),Z1808,Z1808⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7521 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3697⟩,⟨⟨(R u15 Z737 15),(R (R Z5820 u42 42) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2099,Z6712,Z2099,Z2099⟩,⟨(R u63 Z3127 63),(R (R Z7830 u104 104) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4853,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R Z1205 u20 20) u22 22),Z6080,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7007,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z5101,(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1530,Z6328,Z1530,Z1530⟩,⟨(R u113 Z2738 113),(R (R (R Z7317 u83 83) u88 88) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3542⟩,⟨⟨(R Z613 u68 68),Z5506,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R u102 Z1899 102),Z6546,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2965,(R (R Z7547 u88 88) u104 104),Z2965,Z2965⟩,Z3759⟩,⟨⟨(R u79 Z757 79),(R (R Z5845 u42 42) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2203,(R Z6746 u68 68),Z2203,Z2203⟩,Z3182,(R (R Z4341 u42 42) u106 106)⟩⟩,⟨⟨⟨Z247,Z4890,Z247,Z247⟩,⟨(R u26 Z1307 26),Z6128,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2504 u104 104),(R Z7066 u83 83),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3325⟩,⟨⟨(R u65 Z452 65),Z5166,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6370 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z7407 u88 88),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3591⟩,⟨⟨Z671,Z5660,Z671,Z671⟩,⟨(R u102 Z1970 102),(R Z6604 u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z3031 63),(R Z7566 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3799⟩,⟨⟨(R u79 Z790 79),(R Z5874 u68 68),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2249,(R (R (R Z6803 u68 68) u88 88) u116 116),Z2249,Z2249⟩,Z3210,Z4736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1053 86),(R Z5990 u68 68),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2317,(R Z6879 u68 68),Z2317,Z2317⟩,(R u63 Z3242 63)⟩,⟨⟨(R u15 Z314 15),Z4963,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z6252 u83 83),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u49 Z2544 49),(R Z7121 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3417⟩,⟨⟨(R u15 Z529 15),Z5443,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6412,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2866,(R (R Z7498 u88 88) u116 116),Z2866,Z2866⟩,Z3649⟩,⟨⟨Z716,(R (R Z5733 u42 42) u106 106),Z716,Z716⟩,⟨(R Z2024 u104 104),(R Z6680 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3094 u28 28),(R Z7752 u104 104),(R Z3094 u28 28),(R Z3094 u28 28)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4834,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1153,(R Z6038 u83 83),Z1153,Z1153⟩,⟨(R u102 Z2382 102),(R (R Z6952 u88 88) u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3263 127)⟩,⟨⟨Z365,(R (R Z5040 u42 42) u106 106),Z365,Z365⟩,⟨(R u26 Z1501 26),(R Z6288 u83 83),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R (R Z2671 u20 20) u36 36),Z7168,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3498⟩,⟨⟨Z580,(R (R Z5489 u42 42) u106 106),Z580,Z580⟩,⟨(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),Z6518,(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116)⟩,⟨(R u49 Z2920 49),(R (R Z7528 u88 88) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3716⟩,⟨⟨(R u79 Z744 79),Z5828,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2121,(R (R Z6717 u68 68) u88 88),Z2121,Z2121⟩,⟨(R u63 Z3139 63),Z7842,(R u63 Z3139 63),(R u63 Z3139 63)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4858,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1239 26),(R Z6092 u116 116),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7020 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u1 Z414 1),Z5127,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u86 Z1540 86),(R Z6340 u116 116),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2745 113),(R (R Z7346 u83 83) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3547⟩,⟨⟨(R u15 Z622 15),(R (R Z5601 u42 42) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1906 102),(R Z6558 u116 116),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2986 u42 42),(R (R Z7551 u88 88) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3763⟩,⟨⟨(R u15 Z761 15),(R (R Z5849 u42 42) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2211,(R (R (R Z6772 u68 68) u83 83) u104 104),Z2211,Z2211⟩,Z3191,(R (R Z4527 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4896,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R u26 (R Z1312 u18 18) 26) u28 28),Z6140,(R (R u26 (R Z1312 u18 18) 26) u28 28),(R (R u26 (R Z1312 u18 18) 26) u28 28)⟩,⟨(R u49 Z2512 49),(R Z7075 u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3351⟩,⟨⟨(R u26 Z462 26),(R (R Z5173 u42 42) u106 106),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R Z1629 u28 28),(R (R Z6375 u88 88) u104 104),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2806,Z7422,Z2806,Z2806⟩,Z3614⟩,⟨⟨Z686,(R (R Z5687 u42 42) u106 106),Z686,Z686⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6618 u116 116),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z3042,(R Z7617 u104 104),Z3042,Z3042⟩,Z3813⟩,⟨⟨(R u79 Z794 79),(R Z5926 u104 104),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2274,(R Z6817 u68 68),Z2274,Z2274⟩,Z3221,Z4743⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4801,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z6008 u68 68),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2343,(R Z6887 u88 88),Z2343,Z2343⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z340 79),Z4988,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1468,(R Z6264 u83 83),Z1468,Z1468⟩,⟨Z2594,Z7126,Z2594,Z2594⟩,Z3434⟩,⟨⟨(R u79 Z544 79),Z5451,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1783,(R Z6438 u116 116),Z1783,Z1783⟩,⟨Z2875,(R Z7513 u88 88),Z2875,Z2875⟩,Z3665⟩,⟨⟨Z720,(R (R Z5737 u42 42) u106 106),Z720,Z720⟩,⟨Z2038,Z6696,Z2038,Z2038⟩,⟨(R u92 Z3101 92),(R Z7801 u104 104),(R u92 Z3101 92),(R u92 Z3101 92)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4838,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1179 u88 88),(R Z6046 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 Z2389 102),(R Z6957 u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u63 Z3267 63)⟩,⟨⟨Z373,Z5054,Z373,Z373⟩,⟨(R u26 Z1507 26),(R Z6296 u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2705 49),(R Z7305 u83 83),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3506⟩,⟨⟨(R Z589 u28 28),(R (R Z5493 u42 42) u106 106),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1871,Z6526,Z1871,Z1871⟩,⟨(R u113 Z2943 113),(R (R Z7536 u88 88) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3724⟩,⟨⟨(R u79 Z748 79),Z5836,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2130 u106 106),(R Z6727 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3153 127),Z7851,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z3991⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6100,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2469,Z7032,Z2469,Z2469⟩,(R u127 Z3300 127)⟩,⟨⟨(R u1 Z424 1),Z5135,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1549 u90 90),Z6348,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2764,(R (R Z7378 u83 83) u104 104),Z2764,Z2764⟩,Z3564⟩,⟨⟨(R u79 Z646 79),(R (R Z5635 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1956 102),Z6566,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R Z7558 u88 88) u116 116),(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R (R Z3016 u90 90) u106 106) u114 114)⟩,Z3769⟩,⟨⟨(R u15 Z765 15),Z5853,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2223,(R (R Z6793 u68 68) u88 88),Z2223,Z2223⟩,Z3197,(R (R Z4657 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),Z4901,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1362 u28 28),Z6156,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u49 Z2517 49),(R Z7082 u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3357⟩,⟨⟨(R Z481 u42 42),(R (R Z5177 u42 42) u106 106),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1656 u88 88),(R Z6384 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 Z2826 63),Z7459,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3618⟩,⟨⟨Z691,(R (R Z5692 u42 42) u106 106),Z691,Z691⟩,⟨Z1978,(R Z6632 u104 104),Z1978,Z1978⟩,⟨(R u127 Z3056 127),Z7632,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3826⟩,⟨⟨(R Z940 u20 20),(R Z5956 u68 68),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z2285 100),(R Z6838 u68 68),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3225,Z4747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4808,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1111 86),(R Z6021 u68 68),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2348,Z6900,Z2348,Z2348⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z346 79),Z5009,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1478,(R Z6276 u83 83),Z1478,Z1478⟩,⟨(R u49 Z2598 49),(R Z7153 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3452⟩,⟨⟨(R u79 Z555 79),Z5458,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u100 Z1797 100),Z6448,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2884,(R Z7517 u88 88),Z2884,Z2884⟩,Z3686⟩,⟨⟨(R u15 Z727 15),Z5751,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6704 u116 116),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u92 Z3113 92),(R (R Z7824 u104 104) u116 116),(R u92 Z3113 92),(R u92 Z3113 92)⟩,Z3875⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4846,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1192,Z6062,Z1192,Z1192⟩,⟨Z2401,(R Z6985 u104 104),Z2401,Z2401⟩,(R u63 Z3271 63)⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z5095 u42 42) u106 106),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1516,Z6310,Z1516,Z1516⟩,⟨(R u49 Z2717 49),(R (R Z7311 u83 83) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3524⟩,⟨⟨(R u92 Z601 92),Z5500,(R u92 Z601 92),(R u92 Z601 92)⟩,⟨(R Z1892 u38 38),Z6536,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2955 113),(R (R Z7543 u88 88) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3741⟩,⟨⟨(R u79 Z752 79),(R (R Z5841 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2135,(R (R Z6734 u68 68) u88 88),Z2135,Z2135⟩,(R u127 Z3164 127),Z4112⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4885 u42 42) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1287 u81 81),(R Z6114 u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2479,(R (R Z7054 u83 83) u88 88),Z2479,Z2479⟩,Z3319⟩,⟨⟨(R u65 Z440 65),Z5145,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6360 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7395 u83 83) u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3575⟩,⟨⟨(R u79 Z657 79),Z5650,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1960 102),Z6580,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z3023 63),(R Z7562 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3793⟩,⟨⟨(R u79 Z785 79),Z5867,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2240,(R (R Z6798 u68 68) u88 88),Z2240,Z2240⟩,Z3201,(R (R Z4663 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u102 (R u86 Z283 86) 102),Z4910,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z6168,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u49 Z2524 49),(R Z7090 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3375⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),Z5190,(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6393 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2847 127),Z7481,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3633⟩,⟨⟨Z695,Z5702,Z695,Z695⟩,⟨Z1990,(R Z6648 u104 104),Z1990,Z1990⟩,⟨(R u127 Z3063 127),(R (R Z7715 u104 104) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3831⟩,⟨⟨Z1038,(R Z5970 u68 68),Z1038,Z1038⟩,⟨Z2295,(R Z6861 u68 68),Z2295,Z2295⟩,Z3229,Z4753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4761 u42 42) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1048 u22 22),(R Z5980 u68 68),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2304,(R (R Z6868 u68 68) u104 104),Z2304,Z2304⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z302 15),Z4955,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u92 Z1430 92),(R Z6242 u83 83),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z7100 u104 104),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3397⟩,⟨⟨(R u15 Z519 15),Z5440,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1712,Z6406,Z1712,Z1712⟩,⟨Z2859,(R (R Z7494 u88 88) u104 104),Z2859,Z2859⟩,Z3642⟩,⟨⟨Z709,Z5728,Z709,Z709⟩,⟨Z2016,Z6668,Z2016,Z2016⟩,⟨Z3085,Z7728,Z3085,Z3085⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4826,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1129,(R Z6028 u68 68),Z1129,Z1129⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6948 u88 88),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u127 Z3259 127)⟩,⟨⟨Z359,(R (R Z5037 u42 42) u106 106),Z359,Z359⟩,⟨Z1497,(R Z6285 u83 83),Z1497,Z1497⟩,⟨Z2652,(R Z7164 u116 116),Z2652,Z2652⟩,Z3463⟩,⟨⟨Z567,(R (R Z5481 u42 42) u106 106),Z567,Z567⟩,⟨Z1817,(R Z6508 u104 104),Z1817,Z1817⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z7524 u88 88) u104 104),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,Z3701⟩,⟨⟨(R u15 Z741 15),(R (R Z5821 u42 42) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2102,(R Z6713 u68 68),Z2102,Z2102⟩,⟨(R u63 Z3128 63),(R (R Z7831 u104 104) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z3880⟩⟩,⟨⟨⟨Z194,Z4855,Z194,Z194⟩,⟨Z1235,Z6084,Z1235,Z1235⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7017 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3292 127)⟩,⟨⟨Z406,(R (R Z5120 u42 42) u106 106),Z406,Z406⟩,⟨(R u86 Z1534 86),Z6332,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2739 113),(R (R Z7318 u83 83) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3543⟩,⟨⟨Z618,Z5507,Z618,Z618⟩,⟨(R u102 Z1900 102),Z6548,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2966,(R (R Z7548 u88 88) u104 104),Z2966,Z2966⟩,Z3760⟩,⟨⟨Z758,(R (R Z5846 u42 42) u106 106),Z758,Z758⟩,⟨Z2204,(R Z6747 u68 68),Z2204,Z2204⟩,Z3185,(R (R Z4343 u42 42) u106 106)⟩⟩,⟨⟨⟨Z249,Z4891,Z249,Z249⟩,⟨(R (R u26 (R Z1309 u18 18) 26) u28 28),Z6130,(R (R u26 (R Z1309 u18 18) 26) u28 28),(R (R u26 (R Z1309 u18 18) 26) u28 28)⟩,⟨(R Z2505 u104 104),(R Z7067 u83 83),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3326⟩,⟨⟨Z455,Z5168,Z455,Z455⟩,⟨Z1606,(R Z6372 u88 88),Z1606,Z1606⟩,⟨(R u102 Z2793 102),(R (R Z7408 u88 88) u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3593⟩,⟨⟨Z676,Z5661,Z676,Z676⟩,⟨(R (R u102 Z1971 102) u104 104),Z6608,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u63 Z3035 63),(R Z7581 u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z3800⟩,⟨⟨(R u79 Z791 79),Z5882,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2252,(R (R Z6804 u68 68) u88 88),Z2252,Z2252⟩,Z3215,Z4738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4766,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1057 86),(R Z5992 u68 68),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2318,(R Z6880 u68 68),Z2318,Z2318⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z315 15),Z4964,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u92 (R Z1443 u90 90) 92),(R Z6256 u83 83),(R u92 (R Z1443 u90 90) 92),(R u92 (R Z1443 u90 90) 92)⟩,⟨(R u49 Z2546 49),Z7123,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3420⟩,⟨⟨(R u15 Z531 15),(R (R Z5447 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6432,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2870,(R Z7499 u88 88),Z2870,Z2870⟩,Z3651⟩,⟨⟨Z717,(R (R Z5734 u42 42) u106 106),Z717,Z717⟩,⟨(R Z2025 u104 104),Z6684,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3096 u28 28),(R Z7753 u104 104),(R Z3096 u28 28),(R Z3096 u28 28)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4835,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1154,(R Z6040 u83 83),Z1154,Z1154⟩,⟨(R u102 Z2383 102),(R Z6954 u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3264⟩,⟨⟨Z366,(R (R Z5041 u42 42) u106 106),Z366,Z366⟩,⟨Z1503,(R Z6290 u83 83),Z1503,Z1503⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z7170 u116 116),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3500⟩,⟨⟨(R Z586 u28 28),(R (R Z5490 u42 42) u106 106),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z6520,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,⟨(R u49 Z2921 49),(R Z7529 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3718⟩,⟨⟨(R u79 Z745 79),Z5833,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2122,(R Z6720 u68 68),Z2122,Z2122⟩,⟨(R u63 Z3140 63),Z7844,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4876 u42 42) u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u26 Z1245 26),Z6094,(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨Z2454,(R Z7021 u104 104),Z2454,Z2454⟩,(R u127 Z3296 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5131 u42 42) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u86 Z1541 86),Z6342,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2750,(R Z7351 u83 83),Z2750,Z2750⟩,Z3550⟩,⟨⟨(R u15 Z633 15),Z5605,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1911,(R Z6560 u116 116),Z1911,Z1911⟩,⟨Z2992,(R Z7552 u88 88),Z2992,Z2992⟩,Z3764⟩,⟨⟨(R u15 Z762 15),(R (R Z5850 u42 42) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2212,(R (R Z6777 u68 68) u83 83),Z2212,Z2212⟩,Z3194,Z4544⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4898,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R u26 (R Z1314 u18 18) 26) u28 28),(R Z6144 u104 104),(R (R u26 (R Z1314 u18 18) 26) u28 28),(R (R u26 (R Z1314 u18 18) 26) u28 28)⟩,⟨(R u49 Z2514 49),Z7077,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3352⟩,⟨⟨(R u26 Z465 26),(R (R Z5174 u42 42) u106 106),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1630,(R (R Z6376 u88 88) u104 104),Z1630,Z1630⟩,⟨(R u63 Z2814 63),(R Z7437 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3615⟩,⟨⟨Z688,(R (R Z5689 u42 42) u106 106),Z688,Z688⟩,⟨(R u102 Z1975 102),(R Z6620 u116 116),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z3045 127),Z7626,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3816⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5934,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2275,(R (R Z6832 u68 68) u104 104),Z2275,Z2275⟩,Z3222,(R (R Z4744 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4802,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z6012 u68 68),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2344,Z6890,Z2344,Z2344⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z341 79),(R (R Z4995 u42 42) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1469,(R (R Z6266 u83 83) u104 104),Z1469,Z1469⟩,⟨(R u49 Z2595 49),(R Z7130 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3437⟩,⟨⟨(R u79 Z545 79),Z5452,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1788 u36 36),(R Z6440 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2877,(R Z7514 u88 88),Z2877,Z2877⟩,Z3668⟩,⟨⟨Z721,Z5740,Z721,Z721⟩,⟨Z2039,Z6698,Z2039,Z2039⟩,⟨(R u92 Z3107 92),(R Z7815 u116 116),(R u92 Z3107 92),(R u92 Z3107 92)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4842 u42 42) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1180 u83 83) u88 88),(R Z6048 u88 88),(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨Z2390,(R Z6958 u88 88),Z2390,Z2390⟩,(R u63 Z3268 63)⟩,⟨⟨Z377,Z5055,Z377,Z377⟩,⟨Z1510,Z6298,Z1510,Z1510⟩,⟨(R u49 Z2706 49),(R (R Z7307 u83 83) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3517⟩,⟨⟨(R Z590 u28 28),Z5495,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1885,Z6528,Z1885,Z1885⟩,⟨(R u113 Z2946 113),(R Z7537 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3733⟩,⟨⟨(R u79 Z749 79),(R (R Z5838 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2131 u106 106),(R (R Z6728 u68 68) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3154 127),(R Z7852 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4882,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6106 u83 83),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2476,Z7033,Z2476,Z2476⟩,Z3316⟩,⟨⟨(R u1 Z426 1),Z5137,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6350 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2774 u38 38),(R (R Z7381 u83 83) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3566⟩,⟨⟨(R u79 Z647 79),(R (R Z5636 u42 42) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1957 102),Z6568,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u114 114),(R Z7559 u88 88),(R (R (R Z3017 u90 90) u106 106) u114 114),(R (R (R Z3017 u90 90) u106 106) u114 114)⟩,Z3771⟩,⟨⟨(R u15 Z766 15),Z5855,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2236,(R (R Z6795 u68 68) u88 88),Z2236,Z2236⟩,Z3198,(R (R Z4659 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u102 Z277 102),Z4902,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1363 u28 28),(R Z6158 u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 Z2518 49),(R Z7084 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3359⟩,⟨⟨Z486,Z5186,Z486,Z486⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6388 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2834 127),Z7466,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3619⟩,⟨⟨Z692,Z5698,Z692,Z692⟩,⟨Z1983,(R Z6636 u104 104),Z1983,Z1983⟩,⟨(R u127 Z3057 127),(R Z7690 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3828⟩,⟨⟨(R Z941 u20 20),(R Z5960 u68 68),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z2286 100),(R (R Z6841 u68 68) u104 104),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3226,Z4748⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4809,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z6022 u68 68),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2351,(R (R Z6918 u83 83) u88 88),Z2351,Z2351⟩,(R u127 Z3255 127)⟩,⟨⟨Z349,(R (R Z5029 u42 42) u106 106),Z349,Z349⟩,⟨Z1483,(R Z6278 u83 83),Z1483,Z1483⟩,⟨(R u49 Z2609 49),(R Z7154 u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3454⟩,⟨⟨(R u79 Z556 79),Z5460,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u100 Z1798 100),Z6494,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7518 u88 88),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3688⟩,⟨⟨(R u15 Z731 15),(R (R Z5817 u42 42) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2083,(R Z6706 u116 116),Z2083,Z2083⟩,⟨(R Z3118 u116 116),(R Z7825 u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4847,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1202,Z6064,Z1202,Z1202⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6988,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z5098,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u26 Z1519 26),Z6312,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2719 49),(R (R Z7312 u83 83) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3525⟩,⟨⟨(R u92 Z603 92),Z5503,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R Z1893 u38 38),Z6538,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2956 113),(R Z7544 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3746⟩,⟨⟨(R u79 Z753 79),(R (R Z5842 u42 42) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2189,(R Z6737 u68 68),Z2189,Z2189⟩,(R u127 Z3165 127),(R (R Z4161 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4886 u42 42) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1294 26),(R Z6116 u88 88),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2501 u104 104),(R Z7057 u83 83),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3320⟩,⟨⟨(R u65 Z441 65),Z5146,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6362 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7400 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3578⟩,⟨⟨(R u79 Z658 79),Z5651,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1967 102),Z6588,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z3024 63),(R Z7563 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3794⟩,⟨⟨(R u79 Z786 79),Z5869,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2241,(R (R (R Z6799 u68 68) u88 88) u104 104),Z2241,Z2241⟩,Z3203,(R (R Z4665 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u86 Z287 86),(R (R Z4914 u42 42) u106 106),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u92 Z1426 92),(R Z6234 u83 83),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u113 Z2530 113),(R Z7091 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3376⟩,⟨⟨(R (R (R Z511 u66 66) u90 90) u106 106),Z5191,(R (R (R Z511 u66 66) u90 90) u106 106),(R (R (R Z511 u66 66) u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6394 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2849 127),Z7484,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3635⟩,⟨⟨Z697,Z5704,Z697,Z697⟩,⟨Z1999,(R Z6652 u104 104),Z1999,Z1999⟩,⟨Z3071,(R Z7716 u104 104),Z3071,Z3071⟩,Z3832⟩,⟨⟨Z1039,(R Z5972 u68 68),Z1039,Z1039⟩,⟨Z2300,(R (R Z6864 u68 68) u104 104),Z2300,Z2300⟩,(R u63 Z3232 63),Z4755⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25712 ok25712)
