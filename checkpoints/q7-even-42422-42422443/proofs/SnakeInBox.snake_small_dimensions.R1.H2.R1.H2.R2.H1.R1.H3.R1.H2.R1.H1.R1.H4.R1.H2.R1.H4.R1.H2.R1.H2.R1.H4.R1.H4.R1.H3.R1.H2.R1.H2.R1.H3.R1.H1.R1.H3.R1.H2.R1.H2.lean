import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s29266 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 8486322021408760414342) (lf 7084324435803647606824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663173) (lf 1099000919389798492) (lf 1663173) (lf 1663173)) (node (lf 9224480056519836713138) (lf 118760812511306) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9597722763) (lf 819744752848519196) (lf 9597722763) (lf 9597722763)) (node (lf 129754989961356) (lf 136351119769646) (lf 129754989961356) (lf 129754989961356)) (node (lf 103367511432038939215151174) (lf 134149814779916) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854497302006923448) (lf 9003002018643323879512) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14429642887) (lf 14631329882) (lf 14429642887) (lf 14429642887)) (node (lf 106115288719529) (lf 990896930509520904) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892581) (lf 1062940778772611108) (lf 1892581) (lf 1892581)) (lf 2023663)) (node (node (lf 121508719730837) (lf 138551552344160) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564859) (lf 12819300408) (lf 1564859) (lf 1564859)) (node (lf 1925227) (lf 8560136018197622521894) (lf 1925227) (lf 1925227)) (lf 3424553))) (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (node (lf 128105521160359) (lf 11274928168) (lf 128105521160359) (lf 128105521160359)) (node (lf 14832672909) (lf 91268592222216) (lf 14832672909) (lf 14832672909)) (node (lf 8121147495) (lf 7969876243231931924530) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537246859) (lf 819747502097350696) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664227982) (lf 138550948364346) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711885015) (lf 846758097832935444) (lf 16711885015) (lf 16711885015)) (lf 16846250203)) (node (node (lf 14564139145) (lf 16913031292) (lf 14564139145) (lf 14564139145)) (node (lf 67623924949035) (lf 1004423672578670604) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876069) (lf 16375513124) (lf 1876069) (lf 1876069)) (lf 8657838145)) (node (node (lf 1319055) (lf 11677319184) (lf 1319055) (lf 1319055)) (node (lf 1153027620231119008) (lf 15570821224) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1941613) (lf 115460130095146) (lf 1941613) (lf 1941613)) (lf 3506487))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (node (lf 129204361732267) (lf 9150548923247225389096) (lf 129204361732267) (lf 129204361732267)) (node (lf 1089990970954113218) (lf 8560136001704948105224) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 7969876248729490063420) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224996691971768328) (lf 837764099630121004) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339772796967) (lf 138552827412566) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 118757188632596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067180221)) (node (node (lf 14698127515) (lf 107214866743354) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 122606686879780) (lf 1548349) (lf 1548349)) (node (lf 16443547845) (lf 1098986069003108388) (lf 16443547845) (lf 16443547845)) (lf 3293449)) (node (node (lf 4362346513) (lf 6346436651858344083484) (lf 4362346513) (lf 4362346513)) (node (lf 15503909063) (lf 1004418178241675324) (lf 15503909063) (lf 15503909063)) (node (lf 7584211047) (lf 120958225186866) (lf 7584211047) (lf 7584211047)) (lf 3522881))) (node (node (node (lf 1122313) (lf 107213658325008) (lf 1122313) (lf 1122313)) (node (lf 33538124898317) (lf 138550008840236) (lf 33538124898317) (lf 33538124898317)) (node (lf 7852499033) (lf 1062926485121433612) (lf 7852499033) (lf 7852499033)) (node (lf 136905775456441) (lf 9002956971651933814852) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1243008891726479364) (lf 981891932828155950) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 100617327796375) (lf 860264503768612872) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 8560235087493820203028) (lf 139103053766813) (lf 139103053766813)) (lf 9335178535360133824700)) (node (node (lf 85837127663780156267462668) (lf 136350381572174) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139100906021037) (lf 14966636582) (lf 139100906021037) (lf 139100906021037)) (node (lf 15503777959) (lf 103365233573926) (lf 15503777959) (lf 15503777959)) (lf 3490077)) (node (node (lf 88255274378863047984037892) (lf 10469621788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564237449) (lf 1004421477716131914) (lf 14564237449) (lf 14564237449)) (node (lf 8255348851) (lf 127555966140476) (lf 8255348851) (lf 8255348851)) (lf 3490127)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 774711501327269928) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832722117) (lf 76974940848136) (lf 14832722117) (lf 14832722117)) (node (lf 8389599349) (lf 129756465823826) (lf 8389599349) (lf 8389599349))) (node (node (lf 11476787339) (lf 89620667285532) (lf 11476787339) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 117659958689846) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135804116164807) (lf 8117414146134136815628) (lf 135804116164807) (lf 135804116164807)) (lf 8389615723)) (node (node (lf 14563860629) (lf 1597536) (lf 14563860629) (lf 14563860629)) (node (lf 136901614297257) (lf 122604942032908) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876131) (lf 972870983906312228) (lf 1876131) (lf 1876131)) (lf 1958079)) (node (node (lf 8117414157133615939732) (lf 756690501989793808) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11806208975238779568160) (lf 13154902084) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8255266891) (lf 8560172046994641551398) (lf 8255266891) (lf 8255266891)) (lf 3309867))) (node (node (node (lf 1409359877) (lf 3506545) (lf 1409359877) (lf 1409359877)) (node (lf 127555698237606) (lf 11275206696) (lf 127555698237606) (lf 127555698237606)) (node (lf 61028197556295) (lf 8560036922513145774088) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896951) (lf 8560136028093227171896) (lf 7986896951) (lf 7986896951))) (node (node (lf 774704907278172292) (lf 981877088682983464) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 63225878437907) (lf 12885688384) (lf 63225878437907) (lf 63225878437907)) (node (lf 1794139) (lf 990873288056274964) (lf 1794139) (lf 1794139)) (lf 2072701)) (node (node (lf 972878684649324680) (lf 107214598160438) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 103916399648939) (lf 1004393986301149204) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258149) (lf 1044936275599491108) (lf 7047258149) (lf 7047258149)) (lf 141304157634752)) (node (node (lf 1269903) (lf 638992) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 16376127604) (lf 614467) (lf 614467)) (node (lf 68727060930605) (lf 129753781469226) (lf 68727060930605) (lf 68727060930605)) (lf 3359035))) (node (node (node (lf 2617319431) (lf 3408255) (lf 2617319431) (lf 2617319431)) (node (lf 129205167055019) (lf 9298275998224501112872) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206034056095482002) (lf 8560280116893024223240) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077785) (lf 8560262131081817030716) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570453523) (lf 981891932693938220) (lf 5570453523) (lf 5570453523)) (node (lf 65424767508519) (lf 917600) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321755) (lf 134150351650836) (lf 6510321755) (lf 6510321755)) (lf 141304224719037)) (node (node (lf 14698111115) (lf 105564055650368) (lf 14698111115) (lf 14698111115)) (node (lf 33539064438813) (lf 1826852) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047274567) (lf 1098993765584617508) (lf 7047274567) (lf 7047274567)) (lf 3244301)) (node (node (lf 12953329821) (lf 7895963154052764991516) (lf 12953329821) (lf 12953329821)) (node (lf 14564253893) (lf 1004413780731969604) (lf 14564253893) (lf 14564253893)) (node (lf 7449927727) (lf 111063023042616) (lf 7449927727) (lf 7449927727)) (lf 3227973))) (node (node (node (lf 11342520455) (lf 1597456) (lf 11342520455) (lf 11342520455)) (node (lf 59927477723173) (lf 7896071249239915102252) (lf 59927477723173) (lf 59927477723173)) (node (lf 7852466197) (lf 6936741460621285212172) (lf 7852466197) (lf 7852466197)) (node (lf 141303956283577) (lf 9003002007648207601732) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1237015) (lf 13087719478) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1004393985495842824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778331) (lf 8707836061681529323540) (lf 778331) (lf 778331)) (lf 1007727)) (node (node (lf 121506572230805) (lf 981902379597906006) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472861) (lf 1004418176765280294) (lf 139101174472861) (lf 139101174472861)) (node (lf 62129454243881) (lf 118758396592166) (lf 62129454243881) (lf 62129454243881)) (lf 3522847)) (node (node (lf 30239724216359) (lf 10469900316) (lf 30239724216359) (lf 30239724216359)) (node (lf 1908873) (lf 1004421478253002834) (lf 1908873) (lf 1908873)) (node (lf 8255332435) (lf 111063828348996) (lf 8255332435) (lf 8255332435)) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 95668786282536) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832722061) (lf 7748299118475156291592) (lf 14832722061) (lf 14832722061)) (node (lf 1135043461982863588) (lf 129756868477016) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13624500363) (lf 107212853608476) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943849737030778894) (lf 138550679928886) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798002144061571222) (lf 9002956940865608237068) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8255332411)) (node (node (lf 10805747849) (lf 1597552) (lf 10805747849) (lf 10805747849)) (node (lf 16711688377) (lf 12818939916) (lf 16711688377) (lf 16711688377)) (node (lf 1892515) (lf 12616957988) (lf 1892515) (lf 1892515)) (lf 8658067569)) (node (node (lf 270363) (lf 774711497837576208) (lf 270363) (lf 270363)) (node (lf 11806492703664705568800) (lf 13557555274) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726091) (lf 8560235097389424853030) (lf 15906726091) (lf 15906726091)) (lf 3457327))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 127555698237576) (lf 7084387486198430908456) (lf 127555698237576) (lf 127555698237576)) (node (lf 6107619411) (lf 107761266884616) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 7969939296925250109496) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301985295) (lf 1134999476013858856) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 14630469710) (lf 133603213631667) (lf 133603213631667)) (node (lf 104575551798932480008470554) (lf 93468420816916) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 68727329235005)) (node (node (lf 1946378259) (lf 981891933365026870) (lf 1946378259) (lf 1946378259)) (node (lf 138001394393259) (lf 860285395295158292) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564549) (lf 990895278289027108) (lf 7852564549) (lf 7852564549)) (lf 3219847)) (node (node (lf 1564823) (lf 917520) (lf 1564823) (lf 1564823)) (node (lf 1663171) (lf 1099000916571226162) (lf 1663171) (lf 1663171)) (node (lf 139104127639725) (lf 8117414162626811232298) (lf 139104127639725) (lf 139104127639725)) (lf 3178813))) (node (node (node (lf 10134560903) (lf 107212852977692) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695816810658) (lf 102266124582956) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 5973368853) (lf 8117234002149041668108) (lf 5973368853) (lf 5973368853)) (node (lf 113643749955258445950943320) (lf 9003002003250161090620) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161191059) (lf 1116987276527599660) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258007) (lf 16912449648) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241869853) (lf 7969840197942238478356) (lf 6241869853) (lf 6241869853)) (lf 139104664527069)) (node (node (lf 33537319477269) (lf 1116998271643877440) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311917) (lf 122608834625572) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040927463) (lf 1098997064119549988) (lf 16040927463) (lf 16040927463)) (lf 3457297)) (node (node (lf 319523) (lf 94568469331996) (lf 319523) (lf 319523)) (node (lf 1908935) (lf 1004423676336767044) (lf 1908935) (lf 1908935)) (node (lf 131407344877742) (lf 127555697705016) (lf 131407344877742) (lf 131407344877742)) (lf 3211591))) (node (node (node (lf 1122437) (lf 13086867472) (lf 1122437) (lf 1122437)) (node (lf 130304812884139) (lf 9298122878036193493036) (lf 130304812884139) (lf 130304812884139)) (node (lf 7852302357) (lf 103363488743436) (lf 7852302357) (lf 7852302357)) (node (lf 141303956185305) (lf 9002956974950468698186) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5838921751) (lf 12886237248) (lf 5838921751) (lf 5838921751)) (node (lf 1515577) (lf 860288693024784392) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 11140382756) (lf 1827031) (lf 1827031)) (lf 2105591)) (node (node (lf 88521223348365) (lf 1135024766928781398) (lf 88521223348365) (lf 88521223348365)) (node (lf 1135012671898730652) (lf 12819185706) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16712016103) (lf 134151559610406) (lf 16712016103) (lf 16712016103)) (lf 3260709)) (node (node (lf 96218610196615) (lf 864776896805077020) (lf 96218610196615) (lf 96218610196615)) (node (lf 58829979639883) (lf 1098993765584617535) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846332147) (lf 127556503011396) (lf 16846332147) (lf 16846332147)) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 1597575) (lf 1597575)) (node (lf 57728185999369) (lf 783718700582027304) (lf 57728185999369) (lf 57728185999369)) (node (lf 1941725) (lf 846751500763168776) (lf 1941725) (lf 1941725)) (node (lf 138554908754148) (lf 134155183489116) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 24740152582149) (lf 11274616867) (lf 24740152582149) (lf 24740152582149)) (node (lf 131403384938639) (lf 119859250413626) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510288983) (lf 9002983962463372509196) (lf 6510288983) (lf 6510288983)) (lf 16980599003)) (node (node (lf 14563844233) (lf 16644595832) (lf 14563844233) (lf 14563844233)) (node (lf 33539064487979) (lf 1004411577950584844) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990851) (lf 14496235556) (lf 1990851) (lf 1990851)) (lf 8658034785)) (node (node (lf 221199) (lf 1116985074618007568) (lf 221199) (lf 221199)) (node (lf 869299194305118368) (lf 14497079384) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16846250187) (lf 8707854085975643488294) (lf 16846250187) (lf 16846250187)) (lf 3227955))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 92365419823144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 63227757748243) (lf 127552476479496) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880247) (lf 9002983986652628320312) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035172900632860393480) (lf 11543273516) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1089971177395601554) (lf 16912449614) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733439131) (lf 107762072190996) (lf 121510733439131) (lf 121510733439131)) (lf 114852675792889672121417788)) (node (node (lf 6107389979) (lf 864793393975787578) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 1004421474092253204) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443580645) (lf 945863679390810148) (lf 16443580645) (lf 16443580645)) (lf 3350935)) (node (node (lf 1318945) (lf 105559559241744) (lf 1318945) (lf 1318945)) (node (lf 1613957) (lf 1004418177973239864) (lf 1613957) (lf 1613957)) (node (lf 16980484269) (lf 101167015591986) (lf 16980484269) (lf 16980484269)) (lf 3408193))) (node (node (node (lf 11208417415) (lf 117660831105059) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 119858310889516) (lf 1417261) (lf 1417261)) (node (lf 7852417093) (lf 882782497342259212) (lf 7852417093) (lf 7852417093)) (node (lf 136905775554793) (lf 7969939303522319876164) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161240211) (lf 878301994572759086) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 9298140915524447191126) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057693) (lf 8707745989688981749780) (lf 68725987057693) (lf 68725987057693)) (lf 9445872513900345131228)) (node (node (lf 51131384569869) (lf 119859854393422) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187757) (lf 122610311200804) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040911047) (lf 6936741474914936373286) (lf 16040911047) (lf 16040911047)) (lf 3293461)) (node (node (lf 1400995) (lf 95667980976156) (lf 1400995) (lf 1400995)) (node (lf 1777861) (lf 1004421477447696454) (lf 1777861) (lf 1777861)) (node (lf 1657395039200723052) (lf 108864268189756) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3244363))) (node (node (node (lf 2885787659) (lf 756694358065217564) (lf 2885787659) (lf 2885787659)) (node (lf 129754989961386) (lf 102266258800686) (lf 129754989961386) (lf 129754989961386)) (node (lf 1761367) (lf 118756651761676) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360920) (lf 9002984000946279481426) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1761431) (lf 1597518) (lf 1761431) (lf 1761431)) (node (lf 66524816023593) (lf 1004411577682149384) (lf 66524816023593) (lf 66524816023593)) (node (lf 12987084341976450695200) (lf 882796790993436708) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2056439)) (node (node (lf 121506840682637) (lf 119859854573658) (lf 121506840682637) (lf 121506840682637)) (node (lf 516155) (lf 1062954526829281322) (lf 516155) (lf 516155)) (node (lf 136904835899561) (lf 7231970444888118886438) (lf 136904835899561) (lf 136904835899561)) (lf 3211559)) (node (node (lf 127005875298439) (lf 6420241649148895789096) (lf 127005875298439) (lf 127005875298439)) (node (lf 12175328519691862294538) (lf 1062968272133914712) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880243) (lf 115462009143366) (lf 16577880243) (lf 16577880243)) (lf 3408225))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 774711500119310376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1810635) (lf 1099008064269221996) (lf 1810635) (lf 1810635)) (node (lf 2007157) (lf 118761349382226) (lf 2007157) (lf 2007157))) (node (node (lf 10403029131) (lf 878301993364799516) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 138550143057966) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 7969822179145682452492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854496202495295672) (lf 8707908156658962727000) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14429905047) (lf 786467) (lf 14429905047) (lf 14429905047)) (node (lf 12953526455) (lf 1004423672310235144) (lf 12953526455) (lf 12953526455)) (node (lf 1925349) (lf 11408850980) (lf 1925349) (lf 1925349)) (lf 2023647)) (node (node (lf 121508719730829) (lf 136352529055856) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564855) (lf 14966784056) (lf 1564855) (lf 1564855)) (node (lf 8255283307) (lf 8707709970787567370278) (lf 8255283307) (lf 8255283307)) (lf 3457321))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 117659019165736) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906414733) (lf 6789149491433807593480) (lf 15906414733) (lf 15906414733)) (node (lf 8121147479) (lf 9003001997752602951730) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293049477) (lf 837761900606865448) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 12885540928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1777879) (lf 882786895388770324) (lf 1777879) (lf 1777879)) (lf 16846250171)) (node (node (lf 828750302433935496) (lf 837769597188259894) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 94905178124558541550665754) (lf 1062954524816015372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315726437) (lf 846774590507466788) (lf 7315726437) (lf 7315726437)) (lf 17249050873)) (node (node (lf 1564833) (lf 12214255632) (lf 1564833) (lf 1564833)) (node (lf 1597507) (lf 15571083368) (lf 1597507) (lf 1597507)) (node (lf 68727060930667) (lf 118758665027626) (lf 68727060930667) (lf 68727060930667)) (lf 3178809))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431499) (lf 92366493712424) (lf 102815948431499) (lf 102815948431499)) (node (lf 981902380672499858) (lf 7748515291257270468616) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 8117450201319434911804) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 864785697394393132) (lf 1204243) (lf 1204243)) (node (lf 31339772796951) (lf 14630518874) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029609626) (lf 120956211920916) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139105067049149)) (node (node (lf 12550627475) (lf 102265521045562) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026797) (lf 122606955348004) (lf 35738222026797) (lf 35738222026797)) (node (lf 1099008067021611204) (lf 972888576092618788) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3326217)) (node (node (lf 6509830161) (lf 92369446043676) (lf 6509830161) (lf 6509830161)) (node (lf 14430036103) (lf 1004423675799896124) (lf 14430036103) (lf 14430036103)) (node (lf 7584211023) (lf 103366441533496) (lf 7584211023) (lf 7584211023)) (lf 3547567))) (node (node (node (lf 1188959098322862084) (lf 94568939094032) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 59927477723179) (lf 6863008545114027376684) (lf 59927477723179) (lf 59927477723179)) (node (lf 6241853461) (lf 6272640659568023879692) (lf 6241853461) (lf 6241853461)) (node (lf 136905775325369) (lf 8117540277710028996676) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10537312403) (lf 107214061436974) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418983) (lf 1004379691844468744) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353181) (lf 8707809040083765051412) (lf 16980353181) (lf 16980353181)) (lf 9445872510601273245884)) (node (node (lf 85837127663781805736230924) (lf 136352529055822) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 1004403883113906214) (lf 139100906021021) (lf 139100906021021)) (node (lf 9076870068535266164902) (lf 107763280150566) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522845)) (node (node (lf 10773348921001831055364) (lf 117658213859356) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15637979273) (lf 1004423676739420234) (lf 15637979273) (lf 15637979273)) (node (lf 7852679219) (lf 129754989428796) (lf 7852679219) (lf 7852679219)) (lf 3539279)))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 774711502401011752) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906463941) (lf 7231754255613330292744) (lf 15906463941) (lf 15906463941)) (node (lf 8121131109) (lf 134154512400466) (lf 8121131109) (lf 8121131109))) (node (node (lf 13624270987) (lf 981874339434151964) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852390) (lf 12214599734) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 135804116164759) (lf 8707709956493916209164) (lf 135804116164759) (lf 135804116164759)) (lf 8389615707)) (node (node (lf 12416376969) (lf 917539) (lf 12416376969) (lf 12416376969)) (node (lf 16711622839) (lf 1004393985764278284) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 990885382684229668) (lf 1925351) (lf 1925351)) (lf 9445859000902036996286)) (node (node (lf 8117414157133615939724) (lf 774704900767711248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11806492703664705601592) (lf 14966882372) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7181262891) (lf 8707745999584586399782) (lf 7181262891) (lf 7181262891)) (lf 3326251))) (node (node (node (lf 2483101701) (lf 3539313) (lf 2483101701) (lf 2483101701)) (node (lf 127554691580040) (lf 136350717116456) (lf 127554691580040) (lf 127554691580040)) (node (lf 12322920488879339945998) (lf 9002758780282980319240) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986798647) (lf 9002857885863061717048) (lf 7986798647) (lf 7986798647))) (node (node (lf 1171471) (lf 107213658783784) (lf 1171471) (lf 1171471)) (node (lf 11289920813158002606098) (lf 12885819456) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398278219) (lf 1098959680723779604) (lf 51133398278219) (lf 51133398278219)) (lf 68727732019293)) (node (node (lf 972878685320429704) (lf 963870386754863158) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 103916399648923) (lf 860280997248581652) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852630117) (lf 1098979471933243428) (lf 7852630117) (lf 7852630117)) (lf 3162371)) (node (node (lf 1564827) (lf 14362001424) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 1004403883919212594) (lf 680003) (lf 680003)) (node (lf 13429734148749317144620) (lf 134151828045866) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3391803))) (node (node (node (lf 4764803079) (lf 3473791) (lf 4764803079) (lf 4764803079)) (node (lf 129204361715851) (lf 95669054717996) (lf 129204361715851) (lf 129204361715851)) (node (lf 6241853523) (lf 666609713080860684) (lf 6241853523) (lf 6241853523)) (node (lf 66528306077753) (lf 8707836083671761879100) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10134659219) (lf 94568939520044) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 16643981408) (lf 65424767508503) (lf 65424767508503)) (node (lf 68725987057755) (lf 7231952420594004721684) (lf 68725987057755) (lf 68725987057755)) (lf 141304224653533)) (node (node (lf 14698373275) (lf 963875884313002048) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860077) (lf 105015708942372) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274535) (lf 990910671452045348) (lf 7047274535) (lf 7047274535)) (lf 3293453)) (node (node (lf 1581217) (lf 756690505747988508) (lf 1581217) (lf 1581217)) (node (lf 15637995717) (lf 1004418178778546244) (lf 15637995717) (lf 15637995717)) (node (lf 7449731119) (lf 115461069619256) (lf 7449731119) (lf 7449731119)) (lf 3293509))) (node (node (node (lf 1122439) (lf 107214597963792) (lf 1122439) (lf 1122439)) (node (lf 59926403915789) (lf 864785692898099244) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852499013) (lf 7969759128750899150860) (lf 7852499013) (lf 7852499013)) (node (lf 136905641238745) (lf 9003056050843736145988) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3691175955) (lf 12483584058) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 860280996443275272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 9002983966861419020308) (lf 778327) (lf 778327)) (lf 974959)) (node (node (lf 103914386186381) (lf 117660831187030) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905906333) (lf 1004421475300212774) (lf 139100905906333) (lf 139100905906333)) (node (lf 66528037642341) (lf 120957419880486) (lf 66528037642341) (lf 66528037642341)) (lf 3178789)) (node (node (lf 88859811084653856798556166) (lf 136349911810076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143113) (lf 1004423677276291154) (lf 15638143113) (lf 15638143113)) (node (lf 8255332403) (lf 115461874925636) (lf 8255332403) (lf 8255332403)) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3260777) (lf 1597573) (lf 1597573)) (node (lf 31338833158153) (lf 7084333443002902364200) (lf 31338833158153) (lf 31338833158153)) (node (lf 1810629) (lf 747672307484622856) (lf 1810629) (lf 1810629)) (node (lf 1135043461982863588) (lf 134154915053656) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7453250302387237781643) (lf 1134996726765027356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 105565599039546) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061472918) (lf 8117540246923703418892) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8255135803)) (node (node (lf 12416458901) (lf 16643981347) (lf 12416458901) (lf 12416458901)) (node (lf 16711622825) (lf 14966423564) (lf 16711622825) (lf 16711622825)) (node (lf 1990891) (lf 13153894436) (lf 1990891) (lf 1990891)) (lf 8658067553)) (node (node (lf 270359) (lf 11274616848) (lf 270359) (lf 270359)) (node (lf 106115557171361) (lf 14966931530) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906726059) (lf 8560262118987189125158) (lf 15906726059) (lf 15906726059)) (lf 3506479))) (node (node (node (lf 4630618117) (lf 3473785) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 864783493874843688) (lf 1400875) (lf 1400875)) (node (lf 7718232147) (lf 115457848393736) (lf 7718232147) (lf 7718232147)) (node (lf 16712130775) (lf 8117540271112959230008) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222795) (lf 1135014319756378152) (lf 11745222795) (lf 11745222795)) (node (lf 133603213598867) (lf 786510) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357961242) (lf 97866467393556) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68726792364093)) (node (node (lf 3959660571) (lf 107214598307894) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393243) (lf 1004410478975811604) (lf 138001394393243) (lf 138001394393243)) (node (lf 7852564517) (lf 1044938474622779428) (lf 7852564517) (lf 7852564517)) (lf 3227907)) (node (node (lf 1826967) (lf 16643981328) (lf 1826967) (lf 1826967)) (node (lf 1728707) (lf 882810542673657912) (lf 1728707) (lf 1728707)) (node (lf 15906726061) (lf 8707709972986590625834) (lf 15906726061) (lf 15906726061)) (lf 3277117))) (node (node (node (lf 11208302727) (lf 92369916026920) (lf 11208302727) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 105564659515436) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6241804357) (lf 747674506507878412) (lf 6241804357) (lf 6241804357)) (node (lf 113643749955258445950943288) (lf 9003056046445689634876) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013723795) (lf 1135001675037114412) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 138555109113976) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725718605853) (lf 7748515297854340235284) (lf 68725718605853) (lf 68725718605853)) (lf 139104664527037)) (node (node (lf 33537050976269) (lf 1135012670153392192) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 122609103093796) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577798375) (lf 1044956066809085988) (lf 16577798375) (lf 16577798375)) (lf 3490065)) (node (node (lf 352291) (lf 7084324429206577840156) (lf 352291) (lf 352291)) (node (lf 1630345) (lf 1062972120760156228) (lf 1630345) (lf 1630345)) (node (lf 62129856946281) (lf 129754720993336) (lf 62129856946281) (lf 62129856946281)) (lf 3293511))) (node (node (node (lf 11342520453) (lf 117660831105040) (lf 11342520453) (lf 11342520453)) (node (lf 130303739125901) (lf 1116987273641721900) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308438262711205956) (lf 107761535320076) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 141303956185273) (lf 8117540285406610391122) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237139) (lf 12885450816) (lf 1237139) (lf 1237139)) (node (lf 35737953558569) (lf 882810539452432392) (lf 35737953558569) (lf 35737953558569)) (node (lf 12987084341976450695256) (lf 801731996492808228) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 2105583)) (node (node (lf 103914654638229) (lf 119857706958938) (lf 103914654638229) (lf 103914654638229)) (node (lf 9298023808194401632412) (lf 1004410480452206634) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 136904835915945) (lf 7969822193439333613606) (lf 136904835915945) (lf 136904835915945)) (lf 3309861)) (node (node (lf 100616656707719) (lf 981870487116922908) (lf 100616656707719) (lf 100616656707719)) (node (lf 50033081278475) (lf 1098993770618060882) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443662547) (lf 129755526299716) (lf 16443662547) (lf 16443662547)) (lf 3490139)))) (node (node (node (node (lf 1204363) (lf 3309933) (lf 1204363) (lf 1204363)) (node (lf 10920724715757726105608) (lf 100066832859176) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1810573) (lf 882780298319003656) (lf 1810573) (lf 1810573)) (node (lf 138555110105316) (lf 129757942218856) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 24740957921293) (lf 11275624488) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780147877691534) (lf 12483035194) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8120901719) (lf 9003001976861882023948) (lf 8120901719) (lf 8120901719)) (lf 16980598971)) (node (node (lf 14564139157) (lf 16912449571) (lf 14564139157) (lf 14564139157)) (node (lf 33539064422427) (lf 1004413776973873164) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990819) (lf 14764703780) (lf 1990819) (lf 1990819)) (lf 8658034753)) (node (node (lf 86441664369572614215221262) (lf 11543085072) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231151800) (lf 14967046232) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846250155) (lf 101166478721066) (lf 16846250155) (lf 16846250155)) (lf 3309875))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532266470469812234) (lf 8043744278822639026216) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605361377491) (lf 129751499767816) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 9003002001051137835064) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224988445433233416) (lf 13087637548) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1089973376418857106) (lf 119861129461846) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 120410684874907) (lf 108861583835156) (lf 120410684874907) (lf 120410684874907)) (lf 139105067245805)) (node (node (lf 10537361555) (lf 102265520767034) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 1062954525352886292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638241477) (lf 972885277557686308) (lf 15638241477) (lf 15638241477)) (lf 3178761)) (node (node (lf 2214830097) (lf 105560632983568) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 1004421476508172344) (lf 1630279) (lf 1630279)) (node (lf 1135037413930598572) (lf 103366038880306) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3440961))) (node (node (node (lf 13355901063) (lf 89620666875920) (lf 13355901063) (lf 13355901063)) (node (lf 33538124898341) (lf 11543511084) (lf 33538124898341) (lf 33538124898341)) (node (lf 5570600981) (lf 972854491231846412) (lf 5570600981) (lf 5570600981)) (node (lf 136905775554777) (lf 8117513256112264724548) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161436819) (lf 878304193596047406) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 1135024762163822678) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369885) (lf 9002893894868871446548) (lf 8389369885) (lf 8389369885)) (lf 9445872513900345131196)) (node (node (lf 85835946946058649289785356) (lf 13087014990) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115557187741) (lf 129757338239012) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040911015) (lf 8560054953404329705510) (lf 16040911015) (lf 16040911015)) (lf 3375389)) (node (node (lf 1466531) (lf 100066027552796) (lf 1466531) (lf 1466531)) (node (lf 1908933) (lf 1004423676470984774) (lf 1908933) (lf 1908933)) (node (lf 1657395039200723048) (lf 115461338054716) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3293515))) (node (node (node (lf 5033271307) (lf 774708756574732316) (lf 5033271307) (lf 5033271307)) (node (lf 129753983303820) (lf 105564793733166) (lf 129753983303820) (lf 129753983303820)) (node (lf 48934106587207) (lf 120955675049996) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302812360888) (lf 9003002015344788996178) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12282159251) (lf 14362894422) (lf 12282159251) (lf 12282159251)) (node (lf 1405158271937331240) (lf 1004413776705437704) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 12987084341976450662432) (lf 972868784883023908) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 2056431)) (node (node (lf 121508719763613) (lf 1135026965952036954) (lf 121508719763613) (lf 121508719763613)) (node (lf 516151) (lf 1062972119015325738) (lf 516151) (lf 516151)) (node (lf 15638241449) (lf 7453331373773036159014) (lf 15638241449) (lf 15638241449)) (lf 3227943)) (node (node (lf 6715398561535624495238) (lf 94569274638376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15772377291) (lf 1062972122102333528) (lf 15772377291) (lf 15772377291)) (node (lf 16846315731) (lf 118760544075846) (lf 16846315731) (lf 16846315731)) (lf 3440993))))) (node (node (node (node (node (lf 286727) (lf 3162467) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 7895981175048344272936) (lf 1384489) (lf 1384489)) (node (lf 1941707) (lf 5460866824533992112136) (lf 1941707) (lf 1941707)) (node (lf 8121131123) (lf 120960372670546) (lf 8121131123) (lf 8121131123))) (node (node (lf 11476770955) (lf 837759151358033948) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 102266795671606) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804250415315) (lf 9002839847275296391180) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 9003074076237361938520) (lf 2056315) (lf 2056315))) (node (node (lf 10134659209) (lf 1335392) (lf 10134659209) (lf 10134659209)) (node (lf 136902151184567) (lf 1062954524547579912) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990885) (lf 801734195516096548) (lf 1990885) (lf 1990885)) (lf 2023615)) (node (node (lf 6936696433977169445004) (lf 138551552344176) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564847) (lf 12819333180) (lf 1564847) (lf 1564847)) (node (lf 7315742795) (lf 7305793449980110340134) (lf 7315742795) (lf 7315742795)) (lf 3162411))) (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (node (lf 128105521160329) (lf 119858042454056) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906611341) (lf 6936723444023752441864) (lf 15906611341) (lf 15906611341)) (node (lf 8121147447) (lf 7969840217733447778360) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537246853) (lf 864783498371137576) (lf 10537246853) (lf 10537246853)) (node (lf 1466419) (lf 117660629778496) (lf 1466419) (lf 1466419)) (node (lf 16711885015) (lf 945837291111481364) (lf 16711885015) (lf 16711885015)) (lf 16846119099)) (node (node (lf 972865490509791368) (lf 864791194952532022) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 94905178124558541550600218) (lf 1062972117002059788) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852597349) (lf 972875381952888868) (lf 7852597349) (lf 7852597349)) (lf 17249050817)) (node (node (lf 1826977) (lf 12482723856) (lf 1826977) (lf 1826977)) (node (lf 565315) (lf 15839256684) (lf 565315) (lf 565315)) (node (lf 68727060930661) (lf 120957688315946) (lf 68727060930661) (lf 68727060930661)) (lf 3211577))) (node (node (node (lf 882786900221427845) (lf 3359103) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 129205167038635) (lf 1116985074618466344) (lf 129205167038635) (lf 129205167038635)) (node (lf 1089988771729391762) (lf 9002893888271801679880) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440295513) (lf 9002893916859104002108) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3422724115) (lf 94568939372588) (lf 3422724115) (lf 3422724115)) (node (lf 65424767508531) (lf 136354072559706) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956382669815962) (lf 127553281785876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224719085)) (node (node (lf 14698111123) (lf 107214866874426) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026781) (lf 1564708) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 972892974139195428) (lf 1892455) (lf 1892455)) (lf 3178765)) (node (node (lf 6510092321) (lf 6715371533333206204444) (lf 6510092321) (lf 6510092321)) (node (lf 1035945575395639430) (lf 891820491177246788) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584210991) (lf 107764488110136) (lf 7584210991) (lf 7584210991)) (lf 3178821))) (node (node (node (lf 9740061023700435124228) (lf 107214061027344) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403964941) (lf 819749696624312364) (lf 59926403964941) (lf 59926403964941)) (node (lf 7852466245) (lf 7969741114352389636108) (lf 7852466245) (lf 7852466245)) (node (lf 141303956283625) (lf 8707836088069808390212) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537312389) (lf 107214061568046) (lf 10537312389) (lf 10537312389)) (node (lf 135801968320663) (lf 105012487553032) (lf 135801968320663) (lf 135801968320663)) (node (lf 138553297944732) (lf 9002956945263654748180) (lf 138553297944732) (lf 138553297944732)) (lf 1056879)) (node (node (lf 86322065875085) (lf 138549404860494) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557073053) (lf 1004410480183771174) (lf 106115557073053) (lf 106115557073053)) (node (lf 1908841) (lf 108862791794726) (lf 1908841) (lf 1908841)) (lf 3359007)) (node (node (lf 10773348923200854310916) (lf 119857237147676) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1908953) (lf 1062972121162809418) (lf 1908953) (lf 1908953)) (node (lf 7986896979) (lf 134153036005436) (lf 7986896979) (lf 7986896979)) (lf 3391829)))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 9150359772062875484200) (lf 31338833174537) (lf 31338833174537)) (node (lf 13624713357) (lf 666607514057605128) (lf 13624713357) (lf 13624713357)) (node (lf 139104933028083) (lf 120960775323736) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476885643) (lf 981891931620196380) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 12214730806) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571270) (lf 7969876222341210996748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8389615675)) (node (node (lf 14563860617) (lf 1335408) (lf 14563860617) (lf 14563860617)) (node (lf 12953526441) (lf 860280996711710732) (lf 12953526441) (lf 12953526441)) (node (lf 1990887) (lf 1044928579017981988) (lf 1990887) (lf 1990887)) (lf 2105473)) (node (node (lf 8117414155484147122316) (lf 10469212176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288241696) (lf 13289119814) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040960235) (lf 7748524314949199642662) (lf 16040960235) (lf 16040960235)) (lf 3359023))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962468488) (lf 138549740404776) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12322920488879339913230) (lf 101164197019656) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986667575) (lf 7748515317645549535288) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154255887) (lf 92369916395560) (lf 3154255887) (lf 3154255887)) (node (lf 11289920815357025861650) (lf 136352327729216) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626206978123) (lf 91269397528596) (lf 67626206978123) (lf 67626206978123)) (lf 68727329366109)) (node (node (lf 972878685320413320) (lf 963877534855512118) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 138001394393267) (lf 12819005460) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315693637) (lf 945859281344233508) (lf 7315693637) (lf 7315693637)) (lf 3187075)) (node (node (lf 1826971) (lf 14630469648) (lf 1826971) (lf 1826971)) (node (lf 1614019) (lf 1004421476105519154) (lf 1614019) (lf 1614019)) (node (lf 13429788191944845590572) (lf 9002839863767970807850) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3506491))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (node (lf 129205167022219) (lf 783720899605282860) (lf 129205167022219) (lf 129205167022219)) (node (lf 5973368901) (lf 81373255860236) (lf 5973368901) (lf 5973368901)) (node (lf 66528305946681) (lf 9002983988851651575868) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10403094675) (lf 94568939651116) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 16912449632) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 7748461254658811691028) (lf 53332555816989) (lf 53332555816989)) (lf 141304224653501)) (node (node (lf 8043618171440365453450) (lf 981890282822516800) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 122608163455012) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986798631) (lf 1044953867785797668) (lf 7986798631) (lf 7986798631)) (lf 3326221)) (node (node (lf 1335331) (lf 9150341751067296202780) (lf 1335331) (lf 1335331)) (node (lf 13356277897) (lf 972885284470063172) (lf 13356277897) (lf 13356277897)) (node (lf 16040943791) (lf 118759604551736) (lf 16040943791) (lf 16040943791)) (lf 3342661))) (node (node (node (lf 11342520455) (lf 102265520603152) (lf 11342520455) (lf 11342520455)) (node (lf 59927477723149) (lf 94564443078700) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241689621) (lf 8117333081340843999244) (lf 6241689621) (lf 6241689621)) (node (lf 136905641238713) (lf 9003074065242245660740) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3691175943) (lf 13087752250) (lf 3691175943) (lf 3691175943)) (node (lf 9076653869361651826838) (lf 12818907144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 9003001981259928535060) (lf 778319) (lf 778319)) (lf 115457138689183988937637950)) (node (node (lf 121506572230797) (lf 117658683834454) (lf 121506572230797) (lf 121506572230797)) (node (lf 864795044787617948) (lf 1004423674323501094) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 66528037642281) (lf 127554489745446) (lf 66528037642281) (lf 66528037642281)) (lf 3195173)) (node (node (lf 88859811120682653817520134) (lf 138548935098396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044953874094915720) (lf 1062964973599031378) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7718199347) (lf 118760409858116) (lf 7718199347) (lf 7718199347)) (lf 3490135)))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 57728185999397) (lf 783718699374067752) (lf 57728185999397) (lf 57728185999397)) (node (lf 1941701) (lf 9127100424) (lf 1941701) (lf 1941701)) (node (lf 138555110105330) (lf 127558113624156) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1155085) (lf 1135014318951071772) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 12482887738) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798001593970114710) (lf 8560262104693537964044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980599027)) (node (node (lf 14563942549) (lf 16644333688) (lf 14563942549) (lf 14563942549)) (node (lf 1116998273120780456) (lf 882810539720867852) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1925315) (lf 13288128548) (lf 1925315) (lf 1925315)) (lf 8658067521)) (node (node (lf 270351) (lf 92364211552272) (lf 270351) (lf 270351)) (node (lf 141300197728441) (lf 14094426194) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943819) (lf 9002983976757023670310) (lf 16040943819) (lf 16040943819)) (lf 3522863))) (node (node (node (lf 2483200005) (lf 3539321) (lf 2483200005) (lf 2483200005)) (node (lf 32438747504683) (lf 9150449844055423057960) (lf 32438747504683) (lf 32438747504683)) (node (lf 7718264915) (lf 118756383326216) (lf 7718264915) (lf 7718264915)) (node (lf 16712130743) (lf 8560262128882793775160) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222791) (lf 11543085091) (lf 11745222791) (lf 11745222791)) (node (lf 837769598262853778) (lf 917582) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357895706) (lf 101165002326036) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 114852675792889672658419804)) (node (node (lf 6107144219) (lf 100066497790006) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109979) (lf 1004411578487455764) (lf 138001260109979) (lf 138001260109979)) (node (lf 6778560549) (lf 1062952873400696868) (lf 6778560549) (lf 6778560549)) (lf 3293443)) (node (node (lf 1564815) (lf 16912449552) (lf 1564815) (lf 1564815)) (node (lf 1613893) (lf 1004411580903374904) (lf 1613893) (lf 1613893)) (node (lf 16980484325) (lf 7969876238833885413418) (lf 16980484325) (lf 16980484325)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 1597475) (lf 11208351879) (lf 11208351879)) (node (lf 8633913990596238000266) (lf 11543363628) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7852499027) (lf 9395535884) (lf 7852499027) (lf 7852499027)) (node (lf 113643749955258445950812216) (lf 7969885260326791331908) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161207443) (lf 11678277678) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 981890278326222912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389402717) (lf 7969876226739257507860) (lf 8389402717) (lf 8389402717)) (lf 139104664395965)) (node (node (lf 51129237020685) (lf 117660831105102) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570745373) (lf 122609640030244) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638257863) (lf 1098999263142838308) (lf 15638257863) (lf 15638257863)) (lf 3522833)) (node (node (lf 417827) (lf 774704904257503260) (lf 417827) (lf 417827)) (node (lf 14564253833) (lf 1099000917779185732) (lf 14564253833) (lf 14564253833)) (node (lf 13577380161132323242088) (lf 134152767569976) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162443))) (node (node (node (lf 1384585) (lf 13087014928) (lf 1384585) (lf 1384585)) (node (lf 130304812884109) (lf 1135001672419639340) (lf 130304812884109) (lf 130304812884109)) (node (lf 12544308438262711205908) (lf 108861046964236) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 141303956054201) (lf 8560262143176444936274) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1237127) (lf 13087801408) (lf 1237127) (lf 1237127)) (node (lf 66524816023607) (lf 1004410478170505224) (lf 66524816023607) (lf 66524816023607)) (node (lf 12986944728738600517664) (lf 828753594659684388) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 2105567)) (node (node (lf 121506840682645) (lf 119859854442586) (lf 121506840682645) (lf 121506840682645)) (node (lf 1135012671898615964) (lf 945860936517435434) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 15638257833) (lf 8560118003799113007142) (lf 15638257833) (lf 15638257833)) (lf 3326245)) (node (node (lf 100617059360903) (lf 9298140883638609985564) (lf 100617059360903) (lf 100617059360903)) (node (lf 58829174300683) (lf 1099000918718709842) (lf 58829174300683) (lf 58829174300683)) (node (lf 16443662515) (lf 134153572876356) (lf 16443662515) (lf 16443662515)) (lf 3318163)))) (node (node (node (node (lf 1335435) (lf 3342701) (lf 1335435) (lf 1335435)) (node (lf 10920940896786378440740) (lf 102265856147496) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1941645) (lf 990866690986508296) (lf 1941645) (lf 1941645)) (node (lf 2023543) (lf 134155988795496) (lf 2023543) (lf 2023543))) (node (node (lf 9887652997285959254020) (lf 11274838056) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664260774) (lf 12483166266) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526963769431) (lf 8707908114877520871436) (lf 66526963769431) (lf 66526963769431)) (lf 16846315739)) (node (node (lf 12416458889) (lf 16912769148) (lf 12416458889) (lf 12416458889)) (node (lf 67624059232299) (lf 1004418175020449804) (lf 67624059232299) (lf 67624059232299)) (node (lf 1597603) (lf 15570108452) (lf 1597603) (lf 1597603)) (lf 8657969249)) (node (node (lf 1319067) (lf 963864884028997648) (lf 1319067) (lf 1319067)) (node (lf 9445602264933595545760) (lf 14765514844) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15772246187) (lf 103365502009386) (lf 15772246187) (lf 15772246187)) (lf 3424567))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 102816082665643) (lf 963862685677174824) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410953375891) (lf 134149546344456) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 8707908139066776682552) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224996691971784716) (lf 819749701120606252) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 8929061901273685835922) (lf 14362083414) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 111060607123476) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139105067245789)) (node (node (lf 10537361547) (lf 107214866595898) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 1098983322371915796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443613413) (lf 990899676335603748) (lf 16443613413) (lf 16443613413)) (lf 3211529)) (node (node (lf 4362346525) (lf 6443089936) (lf 4362346525) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 1062954527768805432) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 115460666966066) (lf 1957999) (lf 1957999)) (lf 3473729))) (node (node (node (lf 13356032135) (lf 107212852920336) (lf 13356032135) (lf 13356032135)) (node (lf 24741897609229) (lf 11543642156) (lf 24741897609229) (lf 24741897609229)) (node (lf 7852417045) (lf 990868890009763852) (lf 7852417045) (lf 7852417045)) (node (lf 136905775554745) (lf 8560235113882099269700) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7748434236364146507923) (lf 107214061289518) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 1135026961187078234) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353243) (lf 7969939277134040809492) (lf 16980353243) (lf 16980353243)) (lf 9445872513900345000124)) (node (node (lf 85837127663781805736280084) (lf 10939662414) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472891) (lf 134155384815652) (lf 139101174472891) (lf 139101174472891)) (node (lf 16577781959) (lf 8707628905994274553894) (lf 16577781959) (lf 16577781959)) (lf 3391773)) (node (node (lf 10773096719422698307588) (lf 102265050841116) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1613961) (lf 1099000917913403462) (lf 1613961) (lf 1613961)) (node (lf 1657395039200706664) (lf 118759872987196) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3359055))) (node (node (node (lf 2885902347) (lf 10940022812) (lf 2885902347) (lf 2885902347)) (node (lf 1062952877763674252) (lf 11677728814) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426915254343) (lf 127552744914956) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445854497302812229816) (lf 9003056058540317540434) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14429642899) (lf 14630469667) (lf 14429642899) (lf 14429642899)) (node (lf 11511308769138242404392) (lf 945860934235734024) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 843877) (lf 990883183660941348) (lf 843877) (lf 843877)) (lf 2056415)) (node (node (lf 103914386137229) (lf 13087146080) (lf 103914386137229) (lf 103914386137229)) (node (lf 516143) (lf 1098983323848310826) (lf 516143) (lf 516143)) (node (lf 16712016041) (lf 7969840207837843128358) (lf 16712016041) (lf 16712016041)) (lf 3309863)) (node (node (lf 8486322024707362447522) (lf 6715389554328785485864) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14698504331) (lf 1098997064119550015) (lf 14698504331) (lf 14698504331)) (node (lf 16846315699) (lf 120959567364166) (lf 16846315699) (lf 16846315699)) (lf 3473761))))) (node (node (node (node (node (lf 155659) (lf 3195235) (lf 155659) (lf 155659)) (node (lf 31338833174565) (lf 8043555127638289121320) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663117) (lf 630578717038575624) (lf 1663117) (lf 1663117)) (node (lf 8389566579) (lf 127557442535506) (lf 8389566579) (lf 8389566579))) (node (node (lf 13624254603) (lf 864780749122306076) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810471) (lf 105565330604086) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441748119) (lf 7969840193544191967244) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615731) (lf 9003074085033454960744) (lf 8389615731) (lf 8389615731))) (node (node (lf 12416376981) (lf 786499) (lf 12416376981) (lf 12416376981)) (node (lf 12416639145) (lf 1099000913752653832) (lf 12416639145) (lf 12416639145)) (node (lf 1876163) (lf 846770192460890148) (lf 1876163) (lf 1876163)) (lf 1958111)) (node (node (lf 8117288054694580748428) (lf 1135043458626453624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581121) (lf 12617244732) (lf 1581121) (lf 1581121)) (node (lf 7315742763) (lf 7969876236634862157862) (lf 7315742763) (lf 7315742763)) (lf 3244331))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 101166412513416) (lf 11275075624) (lf 101166412513416) (lf 101166412513416)) (node (lf 1062970471896088716) (lf 8117315064743311228936) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7986896983) (lf 8117414170323392626744) (lf 7986896983) (lf 7986896983))) (node (node (lf 11611119757) (lf 107213658636328) (lf 11611119757) (lf 11611119757)) (node (lf 63225878470707) (lf 119859653066816) (lf 63225878470707) (lf 63225878470707)) (node (lf 2040025) (lf 972858889278357524) (lf 2040025) (lf 2040025)) (lf 9298289549712696230074)) (node (node (lf 972878685320429716) (lf 100066497511478) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 94905178124557991190806554) (lf 1099000914021089292) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7047258181) (lf 972878680487821348) (lf 7047258181) (lf 7047258181)) (lf 17249018049)) (node (node (lf 1269911) (lf 12885426192) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 15839518828) (lf 581699) (lf 581699)) (node (lf 62129722662957) (lf 127554758180906) (lf 62129722662957) (lf 62129722662957)) (lf 3277113))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 102816082649227) (lf 1116985074618597416) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089990970752647314) (lf 9002956938666584981512) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440295481) (lf 8117540273311982485564) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5570207763) (lf 981879287706239020) (lf 5570207763) (lf 5570207763)) (node (lf 31339772698647) (lf 138553095848026) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 129752305074196) (lf 1810525) (lf 1810525)) (lf 141304224719069)) (node (node (lf 12550627467) (lf 1135009371618508858) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311931) (lf 778276) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986815079) (lf 990907372917112868) (lf 7986815079) (lf 7986815079)) (lf 3195149)) (node (node (lf 1319069) (lf 7084306414808068325404) (lf 1319069) (lf 1319069)) (node (lf 1630405) (lf 1004411581708681284) (lf 1630405) (lf 1630405)) (node (lf 7449927759) (lf 108863999754296) (lf 7449927759) (lf 7449927759)) (lf 3195205))) (node (node (node (lf 1188972292462395396) (lf 1335312) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 33538124849165) (lf 7084387488397454164012) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973254165) (lf 93467883945996) (lf 5973254165) (lf 5973254165)) (node (lf 141303956283609) (lf 9002983993249698086980) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85771907383428) (lf 12215148598) (lf 85771907383428) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 122604673597448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794719) (lf 8117540251321749930004) (lf 794719) (lf 794719)) (lf 1007735)) (node (node (lf 103914386186389) (lf 138551552344142) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472877) (lf 1004411579695415334) (lf 139101174472877) (lf 139101174472877)) (node (lf 66528037642343) (lf 115459861659686) (lf 66528037642343) (lf 66528037642343)) (lf 3490079)) (node (node (lf 1368103) (lf 10469769244) (lf 1368103) (lf 1368103)) (node (lf 1777801) (lf 1099000918181838922) (lf 1777801) (lf 1777801)) (node (lf 7986896947) (lf 108864805060676) (lf 7986896947) (lf 7986896947)) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 9297933724652820332584) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906611403) (lf 81372987424776) (lf 15906611403) (lf 15906611403)) (node (lf 139104933028069) (lf 127557845188696) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624369291) (lf 107212853477404) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 136351656640566) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8191327264458147414166) (lf 8117513225325939146764) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8255332443)) (node (node (lf 14564139159) (lf 917571) (lf 14564139159) (lf 14564139159)) (node (lf 136902151184553) (lf 1004396184787566604) (lf 136902151184553) (lf 136902151184553)) (node (lf 1892547) (lf 12348489764) (lf 1892547) (lf 1892547)) (lf 8658067577)) (node (node (lf 8117414157133615890572) (lf 864776894657298448) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11806492703664705601568) (lf 14966898758) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846266603) (lf 8707773021182350671910) (lf 16846266603) (lf 16846266603)) (lf 3440943))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962468488) (lf 819747497601056808) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1728595) (lf 103363220307976) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 7969876246530466807864) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301739535) (lf 107213658914856) (lf 5301739535) (lf 5301739535)) (node (lf 102816619585683) (lf 138551351017536) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398212635) (lf 8560036929110215540756) (lf 51133398212635) (lf 51133398212635)) (lf 68727329366077)) (node (node (lf 1269787) (lf 981884785264377910) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 14966489108) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693605) (lf 972880879511109668) (lf 7315693605) (lf 7315693605)) (lf 3195139)) (node (node (lf 1237135) (lf 786448) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 990896933328093234) (lf 1630403) (lf 1630403)) (node (lf 16980484331) (lf 7969840210036866383914) (lf 16980484331) (lf 16980484331)) (lf 3522875))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (node (lf 6862972516324592599178) (lf 100067101294636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7852466259) (lf 7748299120674179547148) (lf 7852466259) (lf 7852466259)) (node (lf 66527500640313) (lf 8707854098070271393852) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013707411) (lf 107213927350316) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 16643981424) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369947) (lf 7969822183543728963604) (lf 8389369947) (lf 8389369947)) (lf 141304224522429)) (node (node (lf 1286173) (lf 105564055928896) (lf 1286173) (lf 1286173)) (node (lf 35738221912093) (lf 122608700391460) (lf 35738221912093) (lf 35738221912093)) (node (lf 6912794663) (lf 1062968266563715108) (lf 6912794663) (lf 6912794663)) (lf 3375377)) (node (node (lf 303139) (lf 9297915703657241051164) (lf 303139) (lf 303139)) (node (lf 1777863) (lf 1004421477313478724) (lf 1777863) (lf 1777863)) (node (lf 16040911023) (lf 120958627840056) (lf 16040911023) (lf 16040911023)) (lf 3162439))) (node (node (node (lf 11342520453) (lf 105564055535632) (lf 11342520453) (lf 11342520453)) (node (lf 103915460059277) (lf 963864884700430380) (lf 103915460059277) (lf 103915460059277)) (node (lf 7852498965) (lf 101164465455116) (lf 7852498965) (lf 7852498965)) (node (lf 136905641107641) (lf 9002956972751445442630) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5838659591) (lf 12885426211) (lf 5838659591) (lf 5838659591)) (node (lf 9076653868811560468630) (lf 14966390792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 765703198936973348) (lf 1827035) (lf 1827035)) (lf 2105595)) (node (node (lf 121508719730843) (lf 117660831318102) (lf 121508719730843) (lf 121508719730843)) (node (lf 1135012671898730668) (lf 1099000915765919782) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 13282196222757368004648) (lf 129753513033766) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3227941)) (node (node (lf 100617059377319) (lf 8043645193033766928412) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 1062972121699680338) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 120959433146436) (lf 16577896691) (lf 16577896691)) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 7895990182247599030312) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613965) (lf 828737101985251336) (lf 1613965) (lf 1613965)) (node (lf 136355885498596) (lf 129757136912476) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 15944059559947) (lf 774711505823563816) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384971407) (lf 117660227125306) (lf 131403384971407) (lf 131403384971407)) (node (lf 1777753) (lf 8707836057283482812428) (lf 1777753) (lf 1777753)) (lf 16980599019)) (node (node (lf 12416360585) (lf 16643981379) (lf 12416360585) (lf 12416360585)) (node (lf 1531963) (lf 1004410478438940684) (lf 1531963) (lf 1531963)) (node (lf 1925283) (lf 14093533220) (lf 1925283) (lf 1925283)) (lf 8658034801)) (node (node (lf 221207) (lf 92366493253648) (lf 221207) (lf 221207)) (node (lf 141300197728417) (lf 14966997074) (lf 141300197728417) (lf 141300197728417)) (node (lf 16040943787) (lf 8560280133385698639910) (lf 16040943787) (lf 16040943787)) (lf 3162419))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 58827831894059) (lf 9298023796645367906344) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107586579) (lf 120955406614536) (lf 6107586579) (lf 6107586579)) (node (lf 16577880279) (lf 8707836081472738623544) (lf 16577880279) (lf 16577880279))) (node (node (lf 95667109314694) (lf 11544059948) (lf 95667109314694) (lf 95667109314694)) (node (lf 1089973376620322978) (lf 16643981390) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139091) (lf 103364025614356) (lf 138003542139091) (lf 138003542139091)) (lf 114852675792889672658288700)) (node (node (lf 3959644179) (lf 107214598438966) (lf 3959644179) (lf 3959644179)) (node (lf 7010609527555859234970) (lf 1004418175557320724) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906709733) (lf 1098981670956531748) (lf 15906709733) (lf 15906709733)) (lf 3318163)) (node (node (lf 8191210140627507527822) (lf 105558351282192) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1459221259480481796) (lf 1004413779926663224) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906676909) (lf 9003001993354556440618) (lf 15906676909) (lf 15906676909)) (lf 3375425))) (node (node (node (lf 13355835527) (lf 107214866432035) (lf 13355835527) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 117659287601196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241804309) (lf 846753699786424332) (lf 6241804309) (lf 6241804309)) (node (lf 113643749955258445145505848) (lf 7969903274725300846660) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013756563) (lf 13087653934) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 105560633245760) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321693) (lf 8117450179329202356244) (lf 6510321693) (lf 6510321693)) (lf 139104127525053)) (node (node (lf 51131384569877) (lf 119857706909774) (lf 51131384569877) (lf 51131384569877)) (node (lf 11658900734477227884572) (lf 122610042732580) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15638257831) (lf 1099008059235991588) (lf 15638257831) (lf 15638257831)) (lf 3277077)) (node (node (lf 1368227) (lf 774704905331245084) (lf 1368227) (lf 1368227)) (node (lf 15637995657) (lf 1004418178912763974) (lf 15637995657) (lf 15637995657)) (node (lf 1657386792662171752) (lf 107764756545596) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3195211))) (node (node (node (lf 1138699) (lf 136352529055760) (lf 1138699) (lf 1138699)) (node (lf 103365704237196) (lf 100067235512366) (lf 103365704237196) (lf 103365704237196)) (node (lf 12544308438262711091220) (lf 115458116829196) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 136904835801273) (lf 8707836095766389784658) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1499287) (lf 1335374) (lf 1499287) (lf 1499287)) (node (lf 66524279136297) (lf 891817738707189768) (lf 66524279136297) (lf 66524279136297)) (node (lf 106390194929471084095537184) (lf 846767993437601828) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 2105535)) (node (node (lf 103914654638221) (lf 119857707090010) (lf 103914654638221) (lf 103914654638221)) (node (lf 532543) (lf 990896932791222314) (lf 532543) (lf 532543)) (node (lf 16712016101) (lf 9002839861568947552294) (lf 16712016101) (lf 16712016101)) (lf 3162407)) (node (node (lf 127005875364007) (lf 1134992876326617116) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328513094792527882) (lf 1004423677678944344) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880275) (lf 111063962566726) (lf 16577880275) (lf 16577880275)) (lf 3375457)))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 101716168335497) (lf 105564391079976) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906611397) (lf 1044909887320260616) (lf 15906611397) (lf 15906611397)) (node (lf 8121147507) (lf 134156257230956) (lf 8121147507) (lf 8121147507))) (node (node (lf 95118293049483) (lf 13087604776) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 136351925076026) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120967257) (lf 9932406804) (lf 8120967257) (lf 8120967257)) (lf 16846315707)) (node (node (lf 14563942537) (lf 16912449603) (lf 14563942537) (lf 14563942537)) (node (lf 32439015923739) (lf 1004421473555382284) (lf 32439015923739) (lf 32439015923739)) (node (lf 8929278100447367282850) (lf 15838576676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8657969217)) (node (node (lf 1319063) (lf 94564442800144) (lf 1319063) (lf 1319063)) (node (lf 1153027620231151776) (lf 14967079004) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9224444023324234301610) (lf 107763548586026) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473719))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 96218878664843) (lf 963862686750916648) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605361344659) (lf 8560117987306438590472) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577650871) (lf 9003074058645175894072) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691971784712) (lf 878301994438541356) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1499191) (lf 136353804124246) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 115458653700116) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139105067245757)) (node (node (lf 12550643867) (lf 102265520914490) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 1099000914557960212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676933) (lf 1062957271447273508) (lf 15906676933) (lf 15906676933)) (lf 3227913)) (node (node (lf 6509830173) (lf 7516979216) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504384708614) (lf 1062972119954849848) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211051) (lf 118759201898546) (lf 7584211051) (lf 7584211051)) (lf 3506497))) (node (node (node (lf 7305658333200028598407) (lf 92369915805712) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403964965) (lf 136350985551916) (lf 59926403964965) (lf 59926403964965)) (node (lf 6241853509) (lf 1044912086343516172) (lf 6241853509) (lf 6241853509)) (node (lf 136905775456473) (lf 8707809066472044118084) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1220629) (lf 963877534318641198) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 136347495825504) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 8117513229723985657876) (lf 14832853149) (lf 14832853149)) (lf 9445872513899808129212)) (node (node (lf 85837127663781805736280076) (lf 13087146062) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399599773) (lf 12819152934) (lf 103916399599773) (lf 103916399599773)) (node (lf 16577781927) (lf 101166210285606) (lf 16577781927) (lf 16577781927)) (lf 3473693)) (node (node (lf 10773348923201055662114) (lf 105563585773596) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15638143173) (lf 1004418179181199434) (lf 15638143173) (lf 15638143173)) (node (lf 1990771) (lf 120958896275516) (lf 1990771) (lf 1990771)) (lf 3457359))) (node (node (node (lf 5033517067) (lf 13087506460) (lf 5033517067) (lf 5033517067)) (node (lf 1062952877763674252) (lf 11677859886) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426781003847) (lf 129751768203276) (lf 65426781003847) (lf 65426781003847)) (node (lf 9187586568371679461560) (lf 8707854113463434182744) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12282159239) (lf 14631067738) (lf 12282159239) (lf 12282159239)) (node (lf 1405189058262908968) (lf 1004418174752014344) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 106994141370981130044981282) (lf 1044926379994693668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2056383)) (node (node (lf 121506572181645) (lf 136352529055840) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581247) (lf 12819251250) (lf 1581247) (lf 1581247)) (node (lf 1117020816129425576) (lf 8117414160427787976742) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3326247)) (node (node (lf 8486285992611741450374) (lf 6862963506918730334248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173196812426) (lf 1099000919121363032) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16309182643) (lf 129755660517446) (lf 16309182643) (lf 16309182643)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p29266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34c47e9c4d915953f460e3871506ee06340c284c7027e2a7c1a3838b0f7620c43c0821b00c2049424b8f8b15953f3e24b8fb315953f3609f81849f9707241cf4fc983960e7a7e3c0551f8607fa696c4931a5e3d8c2278d2c8d07014c34142998e160a640db4fc580ba15841e24fc3816a02cc0114fc18a1e00640ff4fbf870618d407b82ea9f7b139c39084f69f77330c6ef815318f53ede7db844f08d211946694fb9868a3eca7dbcfb708ba116466a4fb799ba11c472c4f8d87663e327dac34f1f67135c7c54f9581f23e527d8c1bd068a04cc0ae4faf88ba396a0c9c71909d63ea421887ef0fe2211c41f87f70fd21e1c0c984829f5b1c6424f84d71f423eae0df880302ba1d8e3e187629f1707147c54fa982721a4c21884b29f4f1a6c19c44fb89ce13ea51ec49f093628f27d2c38301ee0b9a7d1c7fb105f20c44174fa189ce06fc26b84f69f3f155c2bf4f9d99b6399c2288e609f3733b4734845b1cf53e6637886f90db13e362ff8f8c9f2f04f404f81849f2b13c431d83c109253e4e27888091eea18ec2494f91967e2fd422d8bd49f1f37d4664845b1c153e3606d84449f17139c39084f71dfe0e3a7c4c50f0032080219dc38106753e1e0ce81a702453e162c3807909fe08e4406878b8f6a1e2a7c1c1a50366048a7c0cf6d1eff071c0d381889efb03442234f7b9ee23dd27bccf7908a6112c69d4f799a8a117c69c4f7796b22d542258b569eeb014c1004f7389de13c42204f718abe156c3854f6f847a0ce2155c1d505553db60e381229ed709b462a4f69876603442224f678d360cea7b2c72507393d8e1d984449ec31524025856f00ce205640a87418fea1d02763c1d70aae07f23c6cec70f193d7e056828e9ebb15342f382cf09fe07b439c880c867b0e0419e4f5b87021a6c19e4f59827e062a7abc59d01220952150c38505413d561bf81c907313d4e6338c7104c631fa7a8c5270add3d3e14e8f4d8b9e173428f4f4b83a601e411d4f49878a0fb27a3c6f90dde1a027a2c7110d6d3d0e07c84909e830e042f885f5067d3b0e1d4858b1d863cea79fc19d034e049279ec3810be217d419c4f3b83a601fc11d47cb8fea1f2a79cc19d034e04aa79bc7f50eb13aae36a8614901315847554787893e13da3bdc7250dbd1d460e1871d09ce17141be80ad062e1fdc3fe8847104e1d943c688450ea2209479a828f017a02fc2ec85db0466152c0248079004e161c291823b0f121e1c3fa882d0e6a20243bd800909fe07b4075862903361bb4097868506793cd62e2837d015a0a32799c3690e4a0e7a798c5c50b5217621c6c71507193cbe273871d09f13b162958ec49e5b14bc2c381d300f23b8c11c8f2b8f0a1daa794cf110e461c2a793c3af09e20f12792c6610ce61c2a736c07f04711e5e41b87969a7f34fc299852f1cd934fe69f852b1a8104b668982091ac504a6094819f02593c8e06d844880c700b41db80630e7b1cf43e34efd86ee3bf2790c02d076d3c7e1d7805707893c763db8f1b908e1e3278cc7f90ebb20fc3ae4f1783963c5607c812a9e271c7427385c3085a176c76387dc9e231a5c34a851e9e1f16542e841ff83ae07fa755c1d71d553c361bf8727060a0e82785c37f07413c2629c866d0afd3c1e34c84e10dbd3c162e285da9e0717140f4828e9e03139c0e28efd09f23bfe3df87ff90021ffa77ec1c507213bee01f80cb00453be607b81cb060604aa77bc5ff01b60ae20c7c5ef0a3e18c430b418d831a06740c74ee589fe3b942d64ef58a52078a779c54f009a0efa778c76d0e7b20e439e4eef819e00fc0be80e69ddb012c033468380ba0fb233fc6830de219fa775c8190edd3ba60e7821703c53b9e10b81e09dcb205c41b88049dc7073c018826b03c93b860e381269dbf02a40b28171036d3b7619781b69db70edc2d687c9103320b440c4ed98c7e040c17547d58faa20dc3b54ed7822204140db4ed58c7e040c24847578ee2207c3ab4ed3813a1f5441b87449da31964332870a9d9f06840cf82a10e020bb2766c699098119c604280a88cbf197c338870a9d97155c11082dd00b2080274ec5850b59033628f85d10be21c2a065c0cd019606da371c385053d1b8637086ef0dc51dfe0ed8e9c8e731ce43bf47d38fea1f4a764c6ed0bb62114763c84710411f3e41b87d48e5b1cb43e7480f8f9e20dc4074785906e1e123e8c7d10fad3b1635785ac902303e40db47318e6220423e8c7310fa13b0e1fb87370f111f6e3ea8837102d1de641c877885370e1414d47378e6e1f6a760c7170ca91dde41b87769d7f1ddc41b87a28f331e6475ec82d0f0d3aee06880e69d73030475bc7fd1d6b209c3a8410181fa04040114eb381fe03ec0114eb181ea03cc011439f86fe0e7a757c69902821302756c0ad017d3aae02e82009d530d6c0e4839e871f0ddc1c7461b819e0ae230ac61b0a0a1852753cc6704d636a2752cc551a3e09946814ea383ae0a4c1274ea184d6320274fce9f0896117c7164e9f9c5e114c7184e9d819e17d415c4e9b833e069c0c54e99838e3a5e07b812a9d2b06840d4818a83c3073c0f04e938dee1bbc09f833a9d231bdc37a8e8f80aa01640db4c4b807e039a606c44d08be337a602ce8f180a009c0158c4a980b3a3c606803118093a3e014802f006a301a746c26d04c6319a745c26304d2340a744c1c50719) (ReplayFast.packedGroup 6 0x74c7c24ecf874a3b6a14fc1d7053d3b0e0eb8fce8327188c0c94ead83a23d72744c3851e9d39b60eb8f7a80c70e94031484f83ae3f1a426c1d71f25212e7db8f9c8f0f1c643c348498e223cc2423c3771e0120fe2748fa8907b01fc761483984d23daa41bc37d1ebd20c61c28f6e871b0ddc1c6482d84d63cb2413c3a51e4120062c58e6c8feb068c76747f3839e3bd20eec1cf03b90e461bb8390851b0df4146423b83a608ea11cc1d3047113e60e08eac87ef139c27c43bf874e0efa16ac37b05a907b60e881ec83d707440f5428f86fa0a3a144c37d05110ab61d483f685230df4148428b86fa0a2a0f1c1cf03c5077e0e781de83cb073c0f241d583aa0ab23e1c3771d110e2e1bb838a87130ddc1c443b7874a0eda1dec3a7077912c627484b0896b13a425a442b89da10aa3b2c7c30ec91f063e187c08f5f1f0c3d747958f861e523aac7c30ea9066e400819a8ec320043b047e190021f823dac8010fe51d4e40087528eeb1ed43ba474d8f6a1d323a1c7b50e8500263fa80088e971fd43a54825904e20923efc8270fbd1e4641387908fcf20c43f347eb90621faa40fc83f10791fc641f87f08fcb20fc3f247ab907e1eaa403c847100d1cd642387348fdf211c3f747dd908e1f723d4c8470f511ece40f87b28f4f207c3d347d9905a1f623a4c82d0e911e9641c87a4900b20dc402472b906e1caa376c84b0dd9211642786ec901b2124376480b909a1bb2403c8450dd913fe40384fe900b201427f4769901a13fa3b3c80b09fd066e3b3819a8ecb1da40cd47358eca066a004c73500111cce39980088e5f1cbc004472b8e560022193c379064d0c8e1bc8322864b0de419244b389d212ca240c4eb0901120e2758482885b13b421643f987520fe227bc4e709ed13ce27384f289eb139c27a4c0d88ce30327bec1c51f793dd61c08fa69d9b13bc7664f6586fe3d927b9c1d71ee93d0e2788f429ecf0e047b34f5787663df279dc1c31e5d3bf63908efc9e67162c79d4f238bfe3c8a771c52f1dc53bce1d38ef29d5f1384757429d870a0a72151c3850545093e0ec824e84a70764129425183b2094225ec4ef09790ffe1d883fe8c37076c30d42e987060ba2176c38305d90bbe1c182ee88830ecc220433f87020cfa19cc38106710cde1c083368403075c10041fd83ae07f2101c1d7040509560ec82549d47022475142b583b60ad215cc1db057111261d9844888870ecc22141fb83ae07ea24ac4f10929124e2788492892313c424842e787060b9a175c38305d53aa61c08ea8857b076c15e42b783b60ada15dc1db0575095e0ec8256878b0ebc1e244478766111a246c4f10919123e278848e87370dfc1cd439d86fe0e721ccc37f0731131627784c4898313bc26044bf89de12fa261c4ef09853bde1d78fc49db30c2c7df4ed589463e52765c3b31ee52d1e0ec8f568a3b14747c447ed83923cca3d0c4f11da91e7e0ed8ef68f070e0c76c475983ae3b2a303cad30c2a181c69043a18a72184a10ec6151a32327c2348d20843708741bf81cb04360e82222c0e901ee03e47ec8a8e843708743ac891514560c0c547837b1fa211140308121021633c410d8f930f3e1e0a222ca8f06f6072c6788b47193e111424b84a30c2a2afc3d08d20888b202468a8919122a049468c87ed01ea03cc55f820108f614342228d169fa32b4c08d879d13d6060468d84d515950a7e0fd82010ab60a7a7e7c8090402155c1f6479d95a634647eb879d0c2a3f4469084651a3e107c689479d9fa6346a3c0c4651a2508763ac821d14562ab4569871506820ddc1c587bb10621e0410d80610f3a0dd40e38fcf1faa3a640958f15151e03a47eccabf0c5a0b527eaca2b155a0dd41b7813f038e2b4c1a08fcf062a1c541bb838b0f7620c43c0821b00c203dc09280e501c63c9e6788b491e4e346210ecd0f043a1d62793c0f70706246448a81b715963f1c24c8f95157d087618a838314562ab4569871506820ddc1c587bb10621e0410e8565043601843e087c310863f3c6788d1905ae3c9c13a826f1a3e3f540538f3f193e27ac1b8833f08d21a1456584d90d6d3f565568ad306823f3c68c8fd71fa13c9e18a80f700c22b4c1a08aad1f9e1c541bb8c551e4e049464f81c713d62b2c0aa8f009e4f0c545568ad306823f3c68c8061123224547eb8fd51e4e185420f8d2108c2346a793c3ed0ac23c9a7eacfd51a3d3f5e0218d130c2a11946904fd59a323f4656986151a421ab42278d1b1a2e060475d4fcf892e2b2c26a8f8a9e4f0e0c089811b020e1a0c16f8f271a6e039c7e38fb182ce06da69bc0d101963d0c78f4d238a7215fc5a6c50d0c251d6630a8ad319e2343c5a68fc90eb11fb607c8f9302491e8622e862d01e20b5424187a110021fb2650c8310f391d665158aad062a1c5415f82d705ba1d641a8835314be27ac0538fd08eb30ddc69b8ca10716348c3dd80c510620aac3c0879b04361fd4014875908d203847e78d2e969b343c089839f16991e7e55f88270c5a03c43cf82d4969b044c08d810701be246448a8aad062a0e0c16b82df1f6227ac07280e3169a0d441a38a5f153e04fc19b833b04861bf40118d2d80aa06da5a6cd37169a34bc2308d3102d206dc7e3850d0ac234b27d8c37706a606f41c687bf10021d847ea84c71f62057454f812f026a0cec3528ac49fab)) (q (ReplayFast.packedGroup 6 0x406281ccacb136640e45568205202e2b4c56589b30376086c48b8913159e3fec1a7834514be2a7c8208a81015a1d4479d8159099a02f4562874f02963c6c7ad82331e69410634d85b9047a3d6c13e81a90836403437986dea02f06ec1a99016a073072c81c503f847a403437d833ca07b086c20d8419207a0d541a68a5f153e09f411e82331e6a2a0281ec21b2036297c13e82331e6a2a0411e8a9f026640ee3468324a073086c1868398a06f164c128481189e2204281ac71520630e3c35c8fc5903e1ee27d3c0e501c6008a7c4cf89201d1d1e04e856f0e621d1a10dc9b3159e2b2c7d383411f8a0da455681c506d6297c38e821b040a40c455b503389922b12818cf270f7a20943df87e10ea6170c057842d0bb2176c80780bf0b4e02647b04fd99fb217627d3cad3159e2b2c1a089b303863e9c55f8aac9f4f3f141a0836506b6297c54f85a90d1a135438e8fa71e7540be1f7842aa04b026c812502d85360a842e682549f8b2b2c4d98acf13d60d047e28a5f2057135c2d550298eea1f32813ceb709f540960568235017a3cd4811cf1b0e9d40860d78122a03f09042cf501d9d660bb27fec0b108593f161a089eb1f8a0d9c7fe501b89b216aa80cc1bd202f13647c2462b8d4a13122e4c1cb061a3c2a2d5c1bf01363cec78c87fd03323ad405e42398d1a04cc1bc84d90e2606fc27387f70ff21ea43ae881f064a0c8c0ae815f0d721adc29580790b0e178c06285ab102e1e143cb880504720aac31585c9100d405607b82eaa0271e5c40282ab0c5617044034fe38b863f8a808c0ad201f0e3c7f480bca01b08f4371500b9fb617623b1c7631085402615782e6a00f095c13d5005834206bc092500381ee0bb241dc4c71075400602981fe90771a3438984df158a04e419287ad0f521ffc3da883b09ee12cc22786b69fff3e9c1fb43978aae07fa10dc341159e0e5c5568acb038a086c386838f0f7e1ffc4d984fb1e761ca43de88250ea61b2455b8a2b1fee11846904397872e2b2c10d86ef0e1a2b3c392836515a6297c2d48ff993662adc0e180af0b86176441487ff0fc20fdc21584c709960fbc5628ff18282130a1cbcacb072e0d044f58aad1fc306fc7fc44458b8610aa1cbc9eb1596086c3928ad309b20e541cb81bf0e1a2b3c1a083f70ff2200c222875d0b52297c1ac8a9f06f204cc0ae80df09ce26cc55b80af1fc21d9403080e902451ba634584b4888b0d04374421b843628ac1a08acf088a3fc41b48aad0e3e2b2c0e2838f0f7e1ef43a9882513663fdc55b4ff1868227ac7f88ffd955a3fee0de8acb1ff3135c7c24ff7815e170c05f82170bb53fd6297826b1dc63fce77585ac9fe327ac222834106ce0d745658acf153e04cc4d98a5f0136135c78cc1bf1e3111161a08ad3159611145568fef838a2afe26a8f84888b28ac5678ad304363f14565836506b6297c54f85a906f21a3438884e713662adc0e180af0b8617644118829104232843ff87530fc2201c27d80bf085a187423e84970412084c1dd8abf088a124a7e2cacf15a61c441a089eb159613640df83f71f0a1ba455685a91f8a297a7f6c8290bb53fae0a586e58d4a130a2eec7010925175e2ee86e50bad3f960de8f268dd31fe43fe881f104a1ae437485d89e4f1c7c1c7421b956e0d045158fe504360da455684e315960714390838f0f7e1ffc4d98acf09f6125c3de88250fc21d4c3dd8ca106ee02bc2e180bd085602fc2ed85d9012a0fbc03082190422168421384450772071c0958125062a038c0b38f269fd31d4c3df4fe78e420e3a7f2cfe513d6135c5654fe593d62b2c10d8fe513653c6679d8f1902bd3f960df83411f0a2ab41b3835d14be2a7c04d813302be1d743fc8f3b159d3e163908f849fc702bc2154fe1959e2adc79d80af1f253f7e7ec85da9fbb20942ed4fdb8f8220aa7eccfcf09f53f5e09a868b1fab10c42594fd38b86176a7e8c3f71f9f1ffc4144fc78b960a3a7e2c7f9103e1d743fb87a906820d6454f81330d1a0c940af86b9046602542d0827a9f7f02fc48ac9150bb53ef634584b29f5306bc0954fa78d723e7640f87f89f2b3cec7c9ceb7017d181e1088d1c8437181c569821b155a2b2c26a834115a61c540e28f849f1302bc55b4f85871e3cb679687be9ef70edc7b7c7cb0ecd1e2e3c587689ed705045624f5f83923c2a7aec04f00a206da7a7c5370afd086e10d8f3183963c2a75cceb91e752a3e0cd880a923302f42ec89158eaa20aa1c9c5371f3d086e10d8aad05e22b4c56584d50e2a211a10ec0af017d086e10d821d15a60e4c48c83e11a261854690847108d6245248ccd190c2a34842308469122b346c0c08c9e872728ac60a82111a3a0f9451581e706ca297c60a82111a3a0e4c48c891506062a3c0f48a811e6206bc09280e501c63f0a798c2a10b9e2b3c2bf85a90a6e347a796c7ff07ed1e0668985311a4108764f58ad3043a125c08d84a306062afc5658a8f0c2a03c43168713037e136427b87fb0fd61e04241479d88b232e23c0cc9f08ba348210ec781022e08723c0ca2b04360c0c54781e9150227ac0f383931a3230543ce8211024a34740d782a10b9e3c242bf8d210a761e02790c7af10053c0606d85ff0575086e178821a9deb002c00b80e68a571adc29586b88ea30e043a84d37870a34da14cc38505313b7e01f8ede9db7) (ReplayFast.packedGroup 6 0x13ea868c1cb0731433e01582130a6643360338ef103c5432e0a586a5098141be389906ea1933fa41c850c782661a3419150c58e26132c1fb50c386ca0e7a748c6f31d220a82860c1c31f110b5631680f105a942ee18790ba9d530a8481686f31d5142fe3ba8768a17b084c68e50bb8e4e3c2a85ccc2d1ba2085c68745d58ff61ff441788250cae1bac2ea4efb810a076477d50b78c4a0b5285acc7d04d63472743cc6f04d6343a71ed0b51c7a193474350b58c92193c71f4fd38ada3f4a859cd191c2209ac63c50b182061252857c6230ca942b609d818481ab036406a81b6a157062c7ac813d04a942a626983f8a14f0e0409f81b6a14b04fc19e50a384ba2d12850cd1118e209746ce43cd879a0f2c1154fe7846a0d0c34981391fce0c943d587b8a0b7416c1db509f8b26094a54fc363153d42760e28fe6a137138c36f5099827e3d9a84bc5f50c2d42560e08f350e3e3c6c3db8390955b201c5565093815e06ec848cffb211f3adc05e4f6b8e3a070c7b5508d807602a283fd07f028a0ad2845c53d0c25422602481eca10f0a6c0d782eea0ff1e7c83f82b6a10b166c12a50838d161ae2840c6f90c7218fc7b484c0a0ff17f42604f4589aa3d1283ec42b0fbf1f7c3fe507b814e0d7c7ac507985ce18e415d5077814e061283ac0cf056941ce08184929f3b13543468f459e8a3e7479d507181f2124a837c4f71f3a1ada7ffc7131ffd41b61d983b1097d41ae1fe8149098541861808f0b0de21bcc83047638ec6057a834c1e7106d19c601f8670a0cf00fc0545065847e1b8a831c3790f521cd419180e9054a0baa39bc42d0856152439b83f8a0c307bc15081af05d9417e09b8322a08b0d64822505d8f9a0eda004c23b009200243c4505b8ade416639887c6a0af01840f390558aca08ba829c6ff0dbd414601e8f5d0045413e7ce84f6a09b14e430b504b81ee049a824c1c51f0940fe28185130c2d2b3e1218acea0771a5c12a5033904a175a809c7f10ff140361c7815f1ff31d843df4f89815e02f27b5c5c3015e2462569c1a1073d2b3e1578022957f04cc55f4acb8f1a1762562c13b027a008a55fc34d20752ade0a0818a955b20842ec4a9f827e3d6a540c5410c2d27ae2e280ad0fc61f743aa8795104227aa52fc5c5015a1fdc3fe8f1b1d6a20944f5cf35201a02f24d9c6f10df21b7a40ec74d1039212611a8d9c8dcb18dc38545f98b9610aa193c5f90e150ab62e5828c84372b2c56782ad064e297c38e89eb13661b9456987ed09c62ab410d8407083a21241a18a9f027e1a6c2618ac5150209a42648e1695032b142648d1a90932a047c4421b94be1c744d98a81043631c455b85c3015e20e448c46e5843616a4424841b080e107470b8de309960d2c5628a9f02821b92424c21b18e231fc1a8834b08322ab454f852583923d62193c32715a627ac10d80a70a490c9e1568acb13662a0442489eb0d52086c0538c71064e2ab40e48f6b18f6106463f86150d5e3202156c9b315022b3c56589eb04360ab452f8abf15a61fb42718aad1ff2404c54f813f0d36412481f82671a3e10142619032a07f1c747f387bd104a40fa824c26b04da3442809ca5f0e3a086c1a18fe70f7a2094809903f8bb2170c55b501384d63442806c2650bb13fe67c282671a352afe1568a5f159626cc5408ff9155a0d4455f4ff9855a297c56785a915961c744f5821b03920e7c3778ff8922f15bc489c7310ed90ab604a8acb13662a0442489eb04360ab4556832715a614962dc8280864f086c1938e950a4a2a7c1a38abe90771efc3ff84fa8a4b04fc81f43278436131c20c8f8504fa0d1c11e8a9e855b0254567871d13662a0442489eb0436245c48981c90fda0e7c56986f3201a3dac54f8f3b0d1a1fdc3fc87fd0f521fbc40f88251076062c74a812f02821b8c5628233096612d419385ed00f6404c2ec86b50bae16fc2e185c10a4a0ab439bc7370ecd404e2d0828090771fbc3d48ad30d1a0de412c80950e3a139c0a7821b122e244c20c84df082609f45628615046604e425984b510760c9c21b843500f6404c35a84591be5404e2d185a50d5e404c6fa874500660272540c1c3159521264248a80a0231a8c19e4849959e26cc05689eb15961c744248aad209602f482090110e9e3c6c79a826314be029c824504b90922ab438e85c5012a412452f904b0bb220844158f1b0f823cd41308fe6a09709b41328fe71e3a3cd2824c849155a1c74056821b20923cec27d84c71d361354569904b1e6a08cc2dc827ca097125c3c98f1b0ea61edc05f8efd00c20bc40e3812a90931c743f68ad31092025482085a9014e297a424c7ed15a6072438e821b1ed63cec3fe9049104a212452f4f6b8436131c2658f6b031541262e287f70ffa3c6c4128f350bb208cc2d0827ca08302b42e28918a07b0d4c38a838e84730d3411c5039815a02f2817c70105453fee26c8a2b8e260fda4f5cacb13d640e451589b30376086c567871d207a2b4c8238aad1ff60d3c1a28a5f153e410434d8a81015a17148218f3b098e056426680bd158a1d3c0a584c30fba40bc55b50478e4a3f2281ec71d145606ec10d84d920320fdc55687f71e361ea481e8ddf06aa0d3452f8a9f20862a04822cfc9201b08f437786f3067a06a480650438ffa209475a87f71e3602b42e28f05106e084405f501986a6))) (q (q (ReplayFast.packedGroup 6 0x45c6277916f812216741ff516d819e45ae2fa82baa2d31aa42725167802a02a28b2c4f109de2c628b1c32906d90ab605882aca2c3129c30a515f837e457689383f695b313c427784c915b1456e3a4873ea2b31c7c2e181c122ab3f741c851378e3a3cec893cfcf0bb51cce3a487329fbb3f743de4fc59f8a1ada88ec7cd0e863bb2880c44d21ee2c7287cc5930b7543de27884ef21b143c62f98ecaa1b303442214b1987663c8a585cb191dee2c2a866c6a502960cf2818c7150d1640c2858c1cb06223c2a854c1d70451422627384d50c121e1c7d18654a01b0c1c1764f4b8c9e083c2b74ec7809a07aa762c6990979302e48981e098070dac1404bf986520aea1dec54900960ef25f9c58704ca3d2a5f6c2d704012ef634d86da975f152c84447798a9215ba397c7790e5d2df616b82b896f318fc8584b77806200ac6054b758486051c19b4b158192075458a81e4967b0494112812686e709d41c0837f06e503160628b88962b1e5c3b540c5818a2c44596846d08e22c5259dc1bd20192c565d48b1517392cc6137910c964714d401c81e4962b0e041bf81830daa0dc2062c0c517092c3629e8618818b2d140628b15007214d488e825904b609a4586910b164503165a28b5f018a2e22575c2c105fd20d629a8039076d03160628b3108da106c5d741518b0e16b2062c1df07020e0c1bf80c502a2116c238846d08ce20d41608a85150e2f141a180a7149d20d65758535007220d4134911c95e70d1c5294aeb95d62df45ba8b770a7a43c241acc03177a2fb45fc8b790be619bc41a8af2965719bc30b48358a06185a0a8c53500722cac8868aeb15e6096459d85810a06144c0f2876f10323b142d691011679031629a803904b607943b98f37165a0c641c08383150a077c16782c1018a2e04233847107020e0c54281df070a29e40f48a1d06fe2a4c18980e10436054438d865507221f0441a4bcd8b4209e25e2c38107060dfc5428a87068a276a5afcb89160a2cb4888845b08e22d7c5f94bb3809208248664b5f87020e0c8844b0587020e0c83a4af387020e1489b4aeb87020e142c9913695c309ac0f0421f80f612ac1fc41df843e105c0ef8ec7168a2d7c102821721ed077e7638ae103be2d1429481e10ed61dcc3b787cf0e9620645758ae1043e077c5a28ec70a522c44200841317222bcc5ce4af7813a134c74e4af39d3a16148544aeb974a105410f4ae1843e0ed45a28b5f15e62b848aa421f95d6087c5888af396be09648918b4504ba2dc210fc1df168a3b1c2948b5f224e087c10b81e10ee61d043e5915d1dda2f1210fc1df168a3b1c29481e503be2d1476385290ee61f2c1db876d0e622d7c7638af7168a14a457990e3043e08145d983e7179a193c2b74aeb97122bac0ef8b451d8e14a4582821721b24572582caeb03be2d14763852916be2c140f0820521ef438c5764b05968a3b1c29490f695d7077c5af8b8915d6438c1028b451d8e14a487c4aeb83be2e245af825922462d147638529076e4564575825f083a2c128acc7cd0eea077c5a28ec7226b085c3f941df968a00e401881df22aa44d45c4515596be09648918b45161a097c8aa5135968a00e45af8ae18846103489a915483bf2d7c7638b4500562bdc01880390a522b84871821f040a077c3b687311622456c8ac8b8895c32d14015803100722bcc20b8ae0a2bb2d1401583b680070c64001515b9712108c5d251598a4615bc5c0864f07b22e628abc09d103a3a723c4c7890e96440a763cec7174145565af825922462e245d28b710846097458851538e82019a0eecef103b943fe2f98f629d8f0e0c5af83851d8e088c0d18221036243fc1ef812aa1ff2e245af8383070a3b1c102822322a243fc5a25151807200b457251158a721b5488a514f850209dc2c98256a29b43dc0f0514b843200b43e6874300cd448e1c08383070a0944891824ea2931d047765147a1be1e3441b50e78072439c0f151458c96086a8a1c035042643328a0c5130c2544fe2f98f68843f087c871513d8da61862873c76d0e62439a89dd13303c544e600b8202a26f021412b4af7a24e0e0c1c285450a92080c0298af6a26b1bfc1c0870907060e1412c91350a16167c1018015049d44d61c0838504b2097c1288b70a2671dcc3e58826a26316740488256a25f00ac3f949178a52245c3f9512d9de20782895c4ed0162066a894c5ed1009449e1c18385224b158402e8202a247142c00a8202a15301ec854809ca24314d401c911ca23701ec88d511f80fe162c1fc43738dae060c1b9511da1ee079288dc7730e96027288cc1850842062288bc3df0249445633591138be61842888c3810706036c2ff82bc80070004001823b0f320752887c795108944361c0838521d9442e1c08385206d44262fa82b6a20f0d145505105903a0272881c079013944063548618a1ff14d487ed0f703c543ee2f9904ca1f31fcc87bc77321eb1f2c1db50f382fe312a878c5f30da21862877c9df13ba0d1c4f650ed810a093a875c54921d3012c1df50e78a923d42872c5f31ead438e1c1838521c3014c0fd50df8b8a176286ec3790d1a201a83bc1a1035241da86dc71f201f070480750d9a052078286bc1d903ae0a72193c5fd064d435634686b8a0cb008c7e1906483bb00d40ee45f9816217e2869c0f9024941f60e180af20fa) (ReplayFast.packedGroup 6 0x1f0a4a3c4ef1d5d224e5df8bd7128e0d144494bd7868e0d4c4424bbf9272254c1a6888697770dbc1ba813f067d2ede2938826976b40b41274bb18302039a5d6c0cb01cd2eae31f9072974f15442a9870a95d7081c5754b8f8392430a5b7c49f21112da611e90cc96cf0fdc3ef842c96cb069c0cf81868b2b16541ff4b638b1a14dc28f4b6180ae06da5a0c1f305d92ca610c90bc96430e2478e88369617077c1048aec960f0c9c15d4087893a021a57dc34513cd2bd61a289e295c702b48478f3a908f1c844234abb8b521c442ec48fd815e170c21647d9810a09523e3c6f30df61b622efc7230cf113d639390b0873b07241ce44338b8644da1fac45108d2119c2198bd4877b126441f901309e9021e38c90ae800b001404390f1077a0fd458f8be90826159410f845717ed0fd62ef83bd010e15941fa80df043e104c59045df88960ef4878856511fa2c721dec417010f00143ec83a707aa15945c58527077a087c5978ee721ee177c3e38b1f16ae2fec5f48bad039e00e42f68f7b0b0216140438be08f8f15941de8b2f043e2e2c88085df0aca0ef459790f7000a1f647738b8b0a4e0e9c1dd83d507da101c57181cf00720edc3e287cd0f8e1dd4398811715762bd410a8bb9176e2eac5df858522512bd61ea84f1147a3d4255dc20503c5177e0028b8b077a2cbc5b0877f05ae43dc2ef8abb089a2ee255dc00517160ef459790f716c21dfc16b85df15762b8e2268b549577193c29383d50072085482d45df8a4e2d5c5dd80390bbd10ce8788bca800b00141ec8b8a800b00142198ae307ce2aea571c5270aca00b41de821f22762c2255dc56511fa2b8a219c433042a00142b28b0911fb0ef410f443388662e0a002cbdf000a10745d34005800a10ce08d83f5877a2cba002c005170608545a440058fb20ef45978005005a00e408c8ae6800b149c1d383d509de0fd457a872d0866201400283bf086223f2219c4f109de10cc21a8aba95eb1f141db43f58a4e16042c2808716a6078c899811915f50ef61de8b29006a14a458587d907ea2d045838af4968343c401a852908b62bfc583c2171dd21e6e8a4877287eb0ef48788b29006a14a41fa846708b62fa40908bb90bbf085487e43f5877a43c45858bcb08a20f9c5e743bd96162e2c59480350a522c2c06f87d907aa13c427784711f222dbc1d98f2308863b2c5d880c30036005c28685df0a260ffc5f3879b05560afc10083bd00ea2c1a1dec529039e0e9c0258ee90ed61cb4395880507ea0ef23cdd0f50f352ca65858b29169e11c45ae4b29965243c45aa4b299616116c5a74b0b88260f6458590f1165230042348bf6965311bc2318bfe96172c2c231845717d12c2e5f5845117ed2c0e878846308ae0f645f447d989e22e3c77b8b608a8b0d8c36e4437819e039a1eac5490a9610dc5818b410a92152c1ea847108b615143ec43d58a92152c21b8b0307aa2be608d8b2e8a8b43c42a244378a92152c57c87d921e210dc2a2844d16c92be62a4854b089e11a45948544886f15242a5856521e21514228844b043e10dc2108b0a87ab15242a5856507aa2c0c57c821f16162d8c2a2844b089a10dc2108b6496c72be4594d0f7165d2be60d981a507aa037c093454589e22da477b8bd687ab0f5457c8b2e87ab0f5406f8f8287ab151457c8b2922ca15241ea8bd708b60f845b24b4187b22d922a2caf903661c0c17585490a9615147c183d516ce01d47b94af98a9615245b1856501be2d0410a821f16162ed401c802b16ca0f241f08af8976b13f40f187730f962ed420b8b64976b13f41db4b6389e22ed477b8b62a0bb085c8974b0b89e22c2a574c20b042e2ba25a0c4f1168141660428252a04f14f489e4ee7843e10745894b1b807243f2043c4ef010e0ffa587cb0f22e22c6a75cc1c31d712f9615c833e97b72f942558bee9787056404e4b97a0b23d425c9c01b01cd087e597821f172e10042018bc296f709ac12e8b7a843f087c5a4841900622e8c2948b93174e09ac771858500f62f6a5eec41317a52f6e27787730ede1d2c40c809d0b5a2f660a7916897a314a47734bc78a5207825a8c59304a92d062a5854916823bdc5a84b35838a1c841c88eff1ef9087e10f8b2e965313c42a5854916523bdc59a421f843e2e7c5e383d921ee2f44225846117e92f465ff845517d12f1e5e18b97a1ee2e5a5e1cbe3173d2db681380be96cb13c42a5854916ca3bdc5e34b6ba1ee2f2a5acc4af095a2a3a581c4f116d63bdc5ec47d989e22dbc77b8bdc886f13c42a5854916da3bdc5ed421f812a2e8c878821f0fb20ea403d905d17d62f442938033084e45f42268bf707ce2c0c1db87c50f9a1f3c3ba8b5907f210d421b88050e5615248bf8bda96b314f42c08b59042e078412c82670b761b4c5e1517f89e23bdc5b683d300922c0a8bec1cf16b141765ef8be388a62e2a5efd0f1172d1d36019809d0e9a41723ecd0f117be2f8c2298bc8843f43c45d1841507b20f741e3821f17be2f842258be2843f43c45cf821f08962e6a10fcbef15fe2f5c2918027009645f48bf87d9043d45fe39f8066843f1d2410f517d842e2d528bdc313025545e626a8ac6843f206410f4af7819e0aea10fc07b0b0a087c1fc8af722ef09ac5aa4af780f62bda5fcc5f517f145d62718188a2e73e8c32b4ed39da60fe2767c52d1d9d)) (q (ReplayFast.packedGroup 6 0x37d260ecd1104163582400cc1d1852085c1048d968f17156c0fe458b8b161e2c4004fd18e3a3f442ec4cf599ea48527fdc55b1ff53f7e0e28fde9b5f3a9412f8ea69aeb354c70d4d0784ca09b46834d539876085c68f4d2999ea3c9a517ca33145e0bd45224cff838a06fc4e34cfd940242c45044cf59fb6483a631c45108c639ea624c46908c2113c66f4c4784ce096c6314c3f990e34bc12e8dae984f11ac2298c46983b309c60e820b189130a66a9821119f9308e6a38ca908ba3552610c1d904f1307e1098c20982f14cc70f4c1399ea308c60f8c13041e305a611cc23042a081c6144c23984630fa67accf5043208341098cfe99eb35d467a82111a5135d610b82091ae948c62ad81fea45f387c2388cc69847082c611522d8a9648ae10589168f031e0429985351be948a612f8cb0a44f368c12f8e109b03384c2388cc0987337d46f68469197130963038c39184a3052303cd810c0e33c26c0c217041235b2699cc39042a3052620cf8f08ba11c46f54c25842e082c6104c199a66310460c820b184934ce6c08d33042233da6c0c209042e3602912cc351ad2082468c5223986a383c1088d68a2bb30d468c82171c1d356e38e915c9a1b3434108821719dd343668682091ab54886758812a9acb012c0248d64a43f09ac7f951ef8bfe47ba89ac52f03c540a62968d3e9fbb00b45db9029226936a66d48fdca43b34746d3825f1c353a2e6cf825f1a2536a67458da904b6347a90dc2611d1a36a27eecd9d1bc6097c6884db38e3a449a69ac71f1fba3f92645cc8b1b66097469a521981aa110a90bccdf08b2335a90ac71f0721484e6f68ec71a31484663e864b1901483e38f85d88f3b1e7465f4fcf9f9e175a906cdcd1c1e192c709520b8e3a3f62904c1c50ec31c8427d8eff2139056e3b0815aa40f3f6c7935205875e0eb41f64f21977e3c8455f520380de08c2900c5590ba147fe38c849d201a021a8fec075045d47ee0d381af01263ac28fcc075044d47de304849f09aa41ba8fac1d904ed1eae3d58bde83db01340f651e186d61bec37984e323c147ce0e284faa3e30cf457b477b86ce1dea8f0c5b90dbd34b6118822900d2080a383c7090e0e478469682028ef716e43bd40b981720fda81cc7190c46127481c51ef81b6111a763c5351d8d47b64da8353131944b689680669fe313647f851eb8486024a8f4c039006a33528f3c559078947962fa82b8a3c7474c5554ad78e321c6c56b51e180b247128efc59704ad2b562688ad4a3bb076413d51db95a20d4c4f451d9a1c6276a544c6231511475e2968064a3ab27641a98a82a3a727a41a28a9ca38b1c2437d87070de647128e8c595084d473e0418081036d451e3848707052a0a5c8a34edd8e121c1c8dc91851db94736005800d016d472e2cb8252a39302340db51c7894641c28e2cf710405470e2518f14a3830aec177517d8aca45f28dfc0e905dd46f609a819aa377070c87151b98b2e09428dbc015016a40b2843c1d903ae076c84351b58fc21efa8d9c1c309f546c628685130ba146be4e8834514a103fe17582e901fe07fa8d6c7ad064546ae0ce839ea35316342dd51a783ae076c17450598b2e41628d2c3cf0f4115462a8857ea3471c3c304865499b3338c2268cd8a34307c402f519f8c163b928c9c3130de61c042be9192a33b0ecc1d7848ca337076c1d985ff0a3d4186180906103de1fd28ccc6f30e0203e425286790be612428cbc693027212ca8cac5f30c2d464e2538680a32305040c3518f8c121ada8c6c0750461462e05b81b6931f06fc4c7518989ba130a8c3c3630db503f624980fd091946160448252a09f079c1144ff1a09e4352270c4e11fe11cce399809ca3071c6427d518182060bba8bfc0f1090545f6030822a9f573eac1fb51738efa1f5207ec0fd088d459e0d382eea2cb130c25e81451ec53cb63908f2d0f85453638e84faa2931c742795147a18606da89ec6091dcd44ee0a58143088d44ce08182eca10700e40f14ec78072453205cceb701711f562a78ec68657035c195438d837a0d4c1c64763826a1d8c841419186d227420b1c7d507f105860b0819102c53eb650681331f5944be27a8614a2571314272512980b20802880cf0105dd43f626e86d8a1eb052c19f50e780ba07fa16ec05905b9438e3128b6ea18706a4861829a86570cac15d50cd8016459a3bec77d0fa63bca16ec2dd0401431e0168ecea163071485850c3865e023481650bd865e09527becf7d1dfe1f0a858c72110761f0a7bdc54b1ef542263258e84a0e72984832c6090435416e00d80a8a07b140c28085d0a07345cc27d501b83de2f82413c6250cad019601680650e7b1cf4413500d9f4613ea7fdc2950ba13f5e06982b89f2328dc1aa89c69f0b0a541284f83827603727bdc52720b52c562f68b149ee7435c8324edb84ca3b6a590c1c116410ef626483bc9ea300cc1db4b6f8e1e2dba791c5c5228d3c0e29390e69dd342d470d4193893a064a736d0e31cd92d8e2a88b6295c7070c5714ae180622b8256cc4d515b13b9e2968e9c9d970df48954e91816a3a42757c1c1207130061aa901a97ef070c7c24beb89a23f5a3c3c4e70f0d2f9e1be8f02968303fc5a04bd180562f425d7c211175d2f8607b900c96ef00e45bb4bdf869a431a5ebc1bd20792efe0df8ffa9003074c40047c38e42) (ReplayFast.packedGroup 6 0xe5438552f989ba3b3297bcd3b1a8a116c65352f58d021c8c30c52f38be6111a978c7010de61a02844c60d0c1e147a6a8c3651ea935366a6864b1aa13a0e8448e82a5df071c92981269483127c24c8a40977b1c945de52ed99b6118466b52eb86ce411a974c63309214b9e31584e4a5cb164c5a8825101120a82971c0f90c66129424852cf826a4b3a970c1bf099a0fda96fc59304e61f6296ec2f7150d460e0e19182a43703dc8944f538682486c7a948399072347c1338c7ea30318fc8c04b97972e2eda3c4c78917e54b6e351833e9e97152c7a552d980924b6221cc04b07561cb4395843921d539967328ef6a5b3083403352d78a821862969c4a70e5d46f605781bd06ee13b490a91590f7e46f496952658c6a499296ac49b0cad4b4e3de88250f7e1f843a9871f038249ac2e180af0a4610ac05e85850136025c2d687db251d3fa67f480baa5a30c348684fe5868a3f920afc133069a057a3b1c4d30ec54a7e393929ea1371c941b4909aa59f06fc2668f2f202612ca966c5030a261862965c07513252f0e03d8bc2a52717cc30c50e78e961dcc0f24bc585822f127d8d13324ed1b9627886e48197032c07381091f6136e674d8e95038e429c87341959b3636e418c8dc2818300f494940bb8176065406052618e2e1eec3de882f104a498432b52c988c6118466452c7834606c409247e589ee11dc3f287f896771c5409a84d316754b1605790da896b0fdc80984b4a5870d9c94852b7a4763d3a127c24f04a2006c95b52c18a02143430c4fcf9f9e3cea8e4c24f0112472295fc2f91df9357e10382091859307e60f8d5ea57b171495dc71d224e499a95cc71d14be499a812c1bb20494ade2858513057603fa95ac60914590aae06482aaa56715cc2bc851ea563076413f52af83020a02667ce2f1c62116c66752ad8a16140c2bf524f8a1e141c2bf4f498a2214242bf4e7783b2493a732c7a11011397e5d58ea71e9133a656281848e5f01d409441eb8e5e07aa66cc03d175a05a476b415782ae33a4732845b1ced055e66c846708a2397a0aac155189a055c6384bd188f643aa489c529042e2f444898778a0df13640df906e9dff499c77f92148fe3133c41f47e98fe21fa2955c3850b9e1c2a954c5f31e854a6e01e80e68293052494d52a781f24a960e38124a543052c3158f8d25414a8e0a592a18d4a0cea94fc31107354a76284851b0c214a6e0a280228c57052c315529989ce13b4559529789ba12f234ec69d0d42147a94ac5530c6e147a949c0d1004501f63c2807d047604dc39542ab8bda0aaa91ac4e324694a46392839a897312e422384430c6e41c2947c58507f1452e024914aa51b170c26b8e8ca517129492c515f8162457a2c5c1d30b153cb60e28f2ca5130e0c31a870a9d1f3a3c10152879e560792942c63b092542161989084a4f749ec14e5283864e0ada940d065124117de2fd85f70e1549fe31b870b0bf6125293ec4551a71351e22c8d46995311ac2388ca8a4f702cc12a52798aae080293bc5f10bde1c2a93ac1bb06aa026c0af52738d360cfa938c68b099e1ad27e3c0b11f8d49be2e581e9106d20ee39081c510760e42936c6310c5e147a935c5c30bb143260e090c8a4d30704057871f0b863efa932c30b2005432686480be878315c493240fd8d321a5437c84a10bbe183c07e83c11e21499e38e91b2a4cb15dc7884be78e461b623c6c56d0e2e02b4782878d17cd498e38b91b30ff61ff441788250ca2498637585daa4bf2e245cc925d88be2e7292dc60d0bbd49663198492a4af384c70c845f1be9364e6c98d6d9ada08541078cf08abb157438552559e7e061a73ec45308d639f2929c0e501c60e147e181b7027a3e9a928d0d700463f0c02982a0a49f075c151524d838234a28d0c069234140be81782eea4970c1c74c524983820e3a923c5c50bb21e34147515f8b9617e48af828ea21f13b41be85cb221e0a3a922c5bb084d490e86480bca28303dc09147578eae03826c0c53d228216ea634c5f3088130e66348d8118714906289861aa47f30a46f78e1908e2330a91ec46d1bd548ee280850b0b75364e6e88d931a1d2bce5288af314c148e67038df108b6331291bcdef1c0a116c661523586d616e437050e78fb2439c12a51018b1e16ea081c10317561e847539100a467029c0c6515f8fc21e4a899c0051745402e38f900b0715439e046818aa13314dc285858f1e4a15fa746c71d22bd05560aa8159196d28de1d78e8c9463271c51b834d1461314e14a8c5293df135c26489ee9b4f31f412e8da69ea314b47a84fe7838a3f9a0c9c4c903253fee2cb8ffaa05316848144ad78e2e2b5a7fec5cb1ff93e162cb8f8495c314bc57044e18d3213827a4c63f22653a9e2b090e69d4b0d8c84c4b5989d22d6271ad2051e9136ce6d9914c9adb35b41038d1c9ae738d4693820b1ae5364e1058d5e99f7364c10a820f19f5364e6a682071b253a362ac851e99174834326864f1c39315e62b8c8a9a0f3a946d78ea704ba31fa634cc3908ca119c6644c579d1a341c62b825f18d1341e1358d069afb39046be8b1b1a5d48c608581b69f1f212c7db8467089a33926bece491afa082c6974d979a32383c1058d6898a7014c9184b1b8a6a2c6a620cc5304c233ba3cecc410f3a3e3a60ecc1d1bc130a66148cc908d632e2614c46f08da)))) (q (q (q (ReplayFast.packedGroup 6 0x2e61d683b1252e16e44808427012a21a448488f9122206ec26680af0e3a02e2464c30b057121de010801301cd21d603283b31c62045c66e4751a0861d42439cd19075a0ec443a88732242395a43ac3ad0766448472c48739a3221cc26f8901086231fa439c3ad07624c7443984ab1192029c21385b912ea13544bd4873875a21968908e628a1f00840098bb080cb0eb41d783ed00ca30d468c8205042637341d98e03075a37b42878f0908b2384a3fac53503c1019648883af075a0fb476d857d1306159403287f50032219446e8beb11c51fd61d78edb1bf630d402583ad1bda0fb42be89830aca21cc3fa887110ea475c2e181c5241521ce4b1897f0b863f7a3fac065075e3b6c6fd8c3500960eb46f683ed0aca21cc4ad87f505ea4562439c02d24c614c439ec73d00cd1fd64ad88e3126645640f782f10fea3a5a032c3af1db637ec61a804b075a37b41f6857d130615942e285db104620bc786887700ca21cc29886509e1b4af448448738c3a188c8ce88729db70ebc1d683ed0aca22ac43088af19d6229a749c6f90dde19f2675c71d17d7499c2e1912683db153c0f64b8f875a0ecc7db8e67157f33ac22d8e7895771be436d498589c626ca309c37b06fa236227bc4971f1d0a9e26c81bf0e2612645f5901309ed08e699b89851129006647a8239098e21a400c82a710fe23e448885c30c26227c55f882915762e3c4848727226e15b410d4abb922223e42e188bb1576138c4904abf898e1ffc79d89088c2721a448881c9098e146428385150fda42ec49086130436189455f88bb0b7616a49408e1e957f1c4447c85c309da4114476890921ba1fdc79d484386b63a4a2e3c0a91a0d0a9e00c88f5054e08e2295c0af0b8615b47df42a78a5621fc2e382a68eb70b7c10045c7860623a2153c5070a2a35442dd85190042007c28a8f5503060d6c12a82bb1a0e0a9c45f452b8e4a1fb444181cb2625057e0e490ba803323d411c801902bd0e7e2be920482bf21a40af80af11f1057e1cf904510d2131c0af851900420aec47482a783960c0c07b92ff05d5057e153904502be04cc47642a789ce13b44ad415fa08a06ec786880309ea057c0788971177e24220afc37b0e6a066c3ad87ad11da2484421837b05060e8c346834d02be2afc5ef82a711f2086c387862521aa14ac42285c71db53c361bd81bb0eca03c463f4ea98e020a7263fd32b11f525c69958970873f22ec434814f003e004c05485070a2a16ec04d891118fe16a44904019829e23d411c801f00263aa40548f0d11763c6418187250a32008400c801f0a2a143c15c8201235640b412a81a11a0e1b5c1cf4f198a32008400f851520c20ae48d582550832341a786c14f003e004c0548725003e14541cd835d0dae095468388ba9d534bac47a498792662de44b5486b90d62de443943058e3213cc24e932b10e508e643488f5060a08e24c1c98712fe1c744c149878e2e1c644be49418386482a459c1c906d23d923afce9505450c163f683050ebe072428c80190a0e14541d6850f076216ec45982011e1a1844213894106060e62459c3050392007c28a88b31e160e64379835b130d22ce182801f1d52141c28a87ed0b761d7c28c83ad0762186478c88b302fa109a78cc1a903920eb41d78fcb03121c9c08b924f1d8b046c1f6498784aa0a723afc3050ebe146428387ed039242ec308830d073225060be88b3875a48fa3afc7ed0a0e14541d683b124890c161b292d1014e2e3c37981c906ca0e6400c850f1d2a0a841818200847323d400f801326720254054904510fe08e44a0875f060a261427a88b2860b146400c85070a1e1c942dc877b25860d9c1cf86fb0dc206841508201060a185a4c2d33f130122ce92788b3130a261c2b68e148ebf4cdc3af4941a68209bc836475f83761d7c0af8941212624f23afc1bb0ebe1d7475a87f9177e3e244ad4239a08a025448488ed04723c6426689211d8a240278ccf1906824b4278cc1331e32244211cc13304b20e8c99a834d177e3c8478c81d3047141b61d883b320da12f40d486fb0dc54d061d883b320da12f40ce86ef073d4cfe266897a9d8b0ec41d98ec49fff1a347ff533d8b86482a99cd33912214cee11c8bbea6730eb41d89339084e4cec2dc8920a6774cec43f51ab8e4a0d748d58f66a6774cec04d88baa6770eb41d98c7b18ee114c63953398a0e14541d683b10d5249141d683b1084e168499a90450e2221fc0dd890907ee1fe440f90d511d94cde99b84d309b225d299bc88f0996223299ac4db09aa223a395c72b0e76019a999c23d04f94cc607c848ea65f18cc8ce532d84da4302995c3af07664ca607c84a3091d43561a690d4a52f0ec41d98699252d4c9e26f931ca64b0eb41d993239ce6398c22c8e80a6430eb41d98e731cc6116c673531f814e109a98ec14120d94c6e860902305593a4e7498fcaa63345ac78080d71d9917ee2fd8440a0970c2c8255317838e429a98ac35321dd441e88390eea6270c0c7855191838e4642988c34723ed4c3e9718f011db14c362fb8446a61744c42134fcd86be3f32984c3031f494c1e76b8186a3d7051c8f54fab837e13347d54fff89b206fc7ff53058b1a163c385518ba39e462a981c53d25254c062db85b30a3d4bfe3788f0aa5fb3d3428f85930dc518063778600a5f71c8c3404395a10a) (ReplayFast.packedGroup 6 0x26c42842fb805a1cf2148c3b3075a37aa0eac8e30436188c3fd882f0e321fac24086510a921fdc3f78483032e12cc34784b10b121f9c1d1847508e600dc29383b70f8a215440240199212075400c88e30436248426a83af0ff2207c9408719027223b474f86b70d6a0d041a988bb0b4212d443f41d591c6086c49084d5075e1fdc38c842909da07541bb82fb1d3e235c2e5880683ab238c10d892109aa0ebc3fd882f052207548d1429191c6086c49084d5075e1fec41792810e321464283861105f619441488fc1113e08641078c2b07ce3652148c2fb040a0a4217dc1d504350a4624a82bf05f6086c38c88e3124213541d787fb105e4a0432884291122125415f87f70fba3c6c3ff84ed0a32141c30883b107661e8c3d287770f9e13fc31586131c72202c05885f91ffa1a2c88f81ed0521184e1d9837d17e2238421888de89ff04e410d83a310ae236c4a2880b0ad6159c344868709fd125609c88ed11c6086c49084d5075e1fec41787ff0e3210a4276849506f618948d182f50032203c74f880a892b0ecc1d8862b11c6086c49084d5075e1fe440f92810e3224c434592710d6e16841a0849500320d4c1a88883117e12d60539332892b086c38c892111c613541d7868b0ffe10a4276861311b2172c4058623265624b2214c21b085218244b344298272086c47183b10766259c49e895b0e1e18ac27384d5075e25643fd87f70ff21ffc34587eb105e1fbc40f9271085224a431184310906065c7de44298e1e238c1bd86250ca2202c2e9895e875f1c6427942bd8a32008415c8ea482731d9443f8909075e4c7410d88590e1e1a3428c85070272184418b88e30042007c28a860909aa21ac2148019057a095c7118db706321adc4388840875f137c3f8821b10b20ebc1d98909096a187407c8494896b131c44a84e70e1e1a3425a489590d60064448c80f11d22372435c68d038a4c423f8c42910b2086c471886b12d6261c4ba8933060a1fa43f848718ffe13ca214c3af07662de44b4821b10b21c3c34685190a0e04e4308837907621824438896b130e25d43f884310f6a39c4737880b0852256a438c3af07662de4435c8fb0436064c48048598272260409c821b10b225ec0c9897090b304e43b2932711291d9628c8507027218441d683b30f3a053c43b4139a52e04e2310c3ad076216e498f44e9988e310209cc21b11c60ebc1d98983027225f44bc8193099225bc5bc893709d213cc3fd882f0c42006447285cb12bd188631288e305ea3df432a8343068a180c4679235112113a61d783b3032625bc5bc89370c4a1a4c27384c9096b0de447188070fee13ca09cc90102722422182c43122fd04e64c181390d2613a41bc821b032613244358625096a201c3fb8304896b170c438413982721a4c1bc81c3077a086c47192670fee1fbc0e184e90d52132425a84b3086a1d9442c86210c4a201c2e189548c43238c93387fd104a1fdc0e183a31eaa201c2ec91370c4216142b586471dca3bfc76d801911bd1d96471926710061fdc0e183af07663c647aa88070c3a12540748765015e24a27aac5c312513c6647192670fee070c31288070b86171446e801905ea3bfa407c5c30b9623923bcc80f0ef1236e1bc837d11b53c361ad87ca9e07366c687825f1ba53b6e0e192b89d3f0ec41d9868d0d1623b4315890083ab0ebc1d986230c4a075247acd9b1a1e097463748bb803e145474f801904a623d41a08519004222ec1a5835511da21fc09f90a5066e1bbc15c830307393a7e1a888ba9d2f070c7c94e3987620ecc40390dd0d16236c31588e09c671bc48014987875e0ecc3118625130d25a627584e912d124a61d783b312522de44aa486b875e0ecc43548df875e0ecc46c8b7911bd38c62288e5a9c5f170c6944c838896334a5f5c20105412ec66878ec71b8903262f680c8971f071c0c281a7024d0e7e03a839e92ff15b4764496386264b4a488c715219123e638f85da91c7238c47d8499121123a62e2895e91c7125c1d783b3266121a64348d1890e7489c68c48699b46097463c4865835a1c2a41ac26b1a5d07564748b7911f502e60ea80b910ca019408b83ad076620d4990845708da396205cc0b910d2019408b8b8e90d307541d683b31c5e38c422c8e388173075405c8dcc8a1f09ac64140b980ca045c05c86d50a1d02e668c80b91bba09a41338e11084a31e2432c3ad07663a7c7194835875a0ecc3cbccd519ba114c673451d9a32081c6b441d583aa0aae0328d19042a0fa470741d583aa01941d783b31a32380c6fd85351e06420c707876b0f2e0aac15f82c11ad2088c28e42e98c6a0ba23ccc67f043507561d68dec8193032418c81d50f323cca3e5c13f066d073e0e7852f0b0a42fc0f247759cb2115c66a450f8a32141c3ba4239a62a441a05cc2390172143c1b588ba8a1f14642838619124224245c784d50a1e4c9205cc5190042141c00980e701721dd630c8b8e817308e4009802101ce019403088bb10fe02e436a8b8e847334641d682391c8220d43e68775075a2c8c72042399a3221cc11c85190042141c1d68013076622ec43292970b72240407391e9171e055c30b852f265e079447d877308621f2c41a8e5890cb21fc1d883b312420d3497388ec847321cc68c806500c20eb41d883b3117621fc05c8921069a23b4315823910c9)) (q (ReplayFast.packedGroup 6 0xd1c1a28897116210b443c40f1914a169c07883c707a60e9a078c58b093e254200ec09909ce075c0ea8867038600744a488a5015e253c38e85c30b4e142403083d30a5608744a8874f1d6a499428b87dd0ffa24944a584451e760dec078862d07de131c39a880716b204bc34284c31299169e7a483d10b17145c24c894a8a2f03e494545098132075400e88a50763075c61243a79292170c38e80af0386125c0eb83ed077623f47898b670fc61f743aa8821017e3fdc108845f19f1007648688d510ce070c04c81d703b21c742b4801d0a2e025420d841d080e0e9c28485a721ae0a6c37d80ab035202f42618eb50ffa0ec479d4517803a15a4433871d11aa070c04c81d703b20e9c28491dd21ae0a6c2d085bd015617644148753017e1e8c3034509918a1e8c0eb86070a560c4446843a791aa075c0ec90d705361bcc0d08f0a803b142428b825911aa00742dd88670e3a070c0eb81d91a0e025486b829b0b7a02ac48c85a912390af638e85c3122a430200ec56911aa02640eb851103b20af400e81c92136138c1b483a6803b0af412c801d03b200442e342bd90ce1c740e184970132168420e8419080a162c15e902b11110af638e84e711aa076c0eb81d91e1a0da4270893b1d2a3a6c4ab83791cee40bc34985bd124e2ab431282bd12c1162e20a85a124d620a43a987e1043a23f403083bb07da3d2415e87868ad3026444d43a78dc222cc37d8f09054630640d4811703110b3e05f81db03ae07642e188fd24d611147fb85db074e1594291856904223434679858b0bce17ac40341d58e42071404c88d503ae076486b829b0e0216f437d80ab035206bc843909d0f7e1ef43a9882510ce403c05f809500c207544ae88ad126a0bcc16741d583ae07642ed8d290aca16846d78c2523ba225a04cc0990b92075c0ea90b105e2089c1f490a883ab243446a85c90ec207141c383410cce21b40ea875e8ec307148a687fd0e3a23540ec8eff0ec20bc41a087650d6a13a23b2c8251d6a075c2e1821d0bb6018482a40998b920714486871d11aa075c0ec90d7053616f405588670132403c84e8d29012a1efc3de85a11a0e1d4c41291dd118a08748be85da8133076c46a90d70df607640eb829b03520cfc1a080990d6b09e420e91f48133081435a8099116d1d7e3e188628b4f029c8ee44e98682199c35a409991aa026496283410686199c47540998b86071438e81d703b2026427485a704da09ac132909d19de1efc3de87530fc2209410e88fd0bb645cc24e8f6089d302541c388d503b6075c0ec8d2919ea1d941a083430e7a13a41308267098e199c74a8e9b1a0a40bc16089228b9323540eb90d70e02203c2e4886f03861d7c1788075232608ac4a8856507a240e4838894a8b93235486b86f30b91203e0eb83e707ca08aa3e1c3410a321db23afc1d723f110b60eb81d909c64784053875e859f1c841bb87c31e5a42c43df84c7092e1f84216842b07760fbc24984c312da25dc31680f116b10b3619082cd059e2a3a3f8d27306d91fa630e82ee8f4b02bc86447a386223d223c3c87d10ce241447b809b1ed514560ed81d70f0e0d1428a88888f0f076c0eb893b0a2b430475a87bd1dfa14541788fa48edb21bc436834510b51d9646a83410cce1d944658343127d1d960e28fd08ec70d1c460473d8682199c39e88c3110e0d2449c473d8e7a21ec1a288c08e7b0d0c1a788848dbb40cc41946b99186254c1a589388d6b23141a1893a8d1323344a783431285199e0ed81d9066e0ce40d486fb1ced145617985148cb723c448e834711d518860e08e2e8c270d1c92445f98fd220fa2e5c5c3241d158e0ec90a08a37076413c82770b4202543b14519814e47d20a5c51b0a12186205cc14b017114564918fe51101141e188861489ff0abc19f44f78b860082276c65b0cce1c2a266cd1908a2345a25ac54b0a52082c2b744b18a6a149c68e449599824b2466144838e021bcc33c44818c62158a214cfb7109613dc55f43b38e2a3f141c543b190fa241426688fe875f11942278e5a875b118422f844b1cc10e8e26884db09ae2b720aac1551f750e7e1a68aae860b06fc0de81bb137102e60ed81d90d4a0cfa032c4d90d71008638f91548027008425380128043004c32188e30172019428c80211b9a23246df42bd862222ca137c26f21090aae31683048523106c0c2406580ca004c253839e80cb004c47184a700ca01841488861115622bc0e1871d032e229a148c8e30026129c15541d586861d820cbc0af16d904e62be823081df357c60f406389f2408c41b401f8f4a1db200cc6fb0db9004e09c88ed1212006400984e30c42018c5cf801f0a2a006454f8253027e0d8c34d838111c6146428381c7057a36e40c480f70c2e3b7c99286dd0526046c719406380324a5c26489008027006494b801300c6132426b888c80c7223c26889748027086c009890911c61c643c38fa103862172009cc7f002610c4031401398fe2424009806380324a5c480401384361c6447187fb0fd6188c24181970fee1fbc0108013076612c425985890d1e0754148847100c6192c07783e501ce3382077c8e3076601941f48e7480c711c410d860b11c61fec3f58623090603bc240882f25aa152443a80190d520e8c1d983e710ee337c6088419083600b40318bb719c6313c3e28ecf100a) (ReplayFast.packedGroup 6 0x403a3bec689030d1dde048859d04a51db60e38f8703091d960e191f68ec7070c7ca47618a7217cc336861686670ccc1b8475f8e021bcc33d473d893248220f6c77d03d9157601480668ab315642ae45f98bf20aaa009c01325dd1cd600992fc8e2b004c844470780264c02060c01301811ba600992b28d3b004c34e46b980264a520a4c01302911ad60098ce88d27004c928468980262b121e0c013078103f600980fc8ccf004c936465b8026494a309c0132039181e00992208bdb004c8fd45eb80262b3a2f3c01316c517260098f728b8f004c7d345a780263bea2c5c0131e9915a600990508ac7004c427452b80263a2228fc0131e51063e009818e8a37004c78840cd8026033228cc0131d6514260098eb08203004c08040238026008a27fc0130a3d052e0a581d7184a364c69084ff1a260f846cb8469022e327a27fc14b1a42075c612846508e2365c08c8c9e8297075c6128d9300ca052c36a81170242365c27f8d1b08c6327a27fc1d71b2630940908d97022e01940a586d50a1213fc105851588c63852284c1d71ad6118c65644ff993e082c66244e98ada4982216c1ab10c90b360df82cc875f11841d743d78b8a23e211cc38704710ece0ef8fb08763071477f43a7816a4682142d14705090e360a184fe864b00e43fa43238e4247ca190cb0b16890c7e34c9188862f070490a42e98c5e496a137c08504dd0b460098283003a3f0a166c7131fe10a1e1788c8a850b165c76e419788d2318a097c55b0e0d03be0778cf11a1e083460a4065825e01943f681d90d6a065c14382d1050a00741be81db03ae076443188cd118602b42e281c10e3e3c9c6ce8d61170e1edc18f83210e6a0b3440380e90fd222f2168c285032e00740ec8848859f319c12d8c54832f04bc03287ed032d0a160ed81d900ca3dd4475419783b607640328f7511d623c400e81d90686241443388b7121a065c0e282ce837b427478e828e832f1c74486412f825e01942dc8c21025f22dc0ed81d900ca3dd421681d91b5210742b140f18b8a1c745658f3480cb03c420e806503b236a2078c0f10ac60192078c91d00ca09640cb81db03b20d441aa86b90f96221a05cc32301e20c92032c8b7050a019428c82d112390196097828500ca42a40ec827923ea075c1138423040a0a1c6e18d111ac2375c1608b230ed61ddc0f683d71bb1019648e91f5014e1c5417881d904f21684168887d037a0e3428d87b9103e23fc05c88eb0d1a019448242d186a621f2143c1db1b750a160cb88f0825f065c4788287025e065c16888d31182218c18b8715038249245c3828485a3065c8fa82d1014e224a168c1d71ac2344460e820907d230ba143c12f003a0df40ed81d703b222c445182e90e2a217c6b08b871b3a36ec05681c10c260a1c18f87bf0f6e066c86e80e905a2187417788a0862f1d8c46142858f7e1edc00e837d03b6075c0ec8d611b3a36ec0f48287050a0c7c45e90dd033618748df42e991620d1c45141d5a11e0fda097c91d03b6076419b813f10fa00740cb81db03b20cdc09f812f03aa0ba41d381e901720d4c461894d09a60ec413b81d7062e10946b54317862e075c0ec8d011aba36642088d8f1e661e143b584211646362a1d8c19706a6230c0ec8bcc800717b40018b14874f24941a9888083ab22941a98878825f065c00e81d5025e07a41d8889683ab076c0ec8337027e0ce434282e90172249445e892f110206f426981d4825f075c67b81db03b2356419b813f06721a1405c8317032e0e9c09783b183b6076419b813f0172229445488790e2a06f428d41d59676075481a412f832e0c5c05c81db03b20cdc09f81d71ab204bc00e83b1110e222c38a82f307161efc3db87b51e363f1c267883d0dd10ec60eb8cf703b2356418b83b11b060ecc6bf840f083e35ec6bc8f331e562c8a1d9c0b909b2134c4b943b183ae065c18b80b903b6076419c8685066e04fc6ac8cf7179a0e9e4618897118e21ec17984d3037a2cec1d99031006214cc9438bf285d3076c0eb81d906720cdc37c9166859f47d413c80950b4241020cbd2d1032d08de0e48ab683ab168404a827e832f4a7c0cb889b10ce0074486821b0f1a239a0cbc1db03ae4c22078c2371d5902661048c2e803b24142b4801d01e202640ea81970aca482400e886f129233ac4a7419783ae309400e80f1013207540eb806107ce33ec858886f1292070c0cb871d129d07560eb81d507ce0fa41888cfb1ae507561d883e5186a34640eb82091ad1026646a8341074e03c400e8099059e1c848f988030f82076c0eb8efd05e20ba40ea42cf91aa0d04333801d09ce21bc4a48939038602bc1bc894f0e3a499c2e187f70ffa3f643ee8eb5104a4cb416744458ada176a078c01d0132075c7a4856907620f9c6cb401d81e2007446a8341074d10b645b88eb069221f21d3c1d703b2435c14d86f315a503c600e80f111aa0d04333842d074e478a216c8d50682199c34441d591360bcc47340f191aa00741a0866701e221bc3b6886d06860e9c43140f191aa007424b809903ae076407881d5085a1424222856507d21cf48ac81c705360bc47d4442d91aa0d04333842d09d1142646a809903aa1c740eb8d6d0c0e1e92222c8d50682199c216c3a70682224c28a85b9012a4ac21d3c8d50682199c216865a83ab0d0433388a30686))) (q (q (ReplayFast.packedGroup 6 0x45a43edcee30ede2064297874f1fea2dcc2c29171179113c67ee8ba2800b2e6c5778b83000a13c410d4703826a3eaa278c4f10937127c24d8abc8deb14142bf4005800a19b41ed84ab87ea12ac5ea8b3f089a43dc5fa44ab87ea11942278b6b1665001632186f50e062e8c33c83d5000a43c4255885716aa11443ed48578056245a42ac49d0435214e0158bb290372e8c899881b20b921461f28ba2909f1f5c5c5484b835a10645cf4849835a106c5cf48418a1a185a41ec26b1d8d206e77887f48e8b14f43a247f58056012410480668fc7006c12a47db835a2e7c8788b2f043e2d5408d8b0916ae10842268b4e8faf06b42098b9e8fa3290452247ad8d0608023aacaa71552132c557474f84be0542001c31900051d1e23d8ef28e8b164c36982710b751cc652c8a5b099629822bac57509fd12ae0f38ae904222b9a0d6c4ab07b612ac0d6844b08ae087c1ec8417163d12ae5f181ad835a43c42558bcb08da117c59b8be902362ee408c8aff07ca1bf65d1913322962eda255c1ad21e212ac1ed84170c4f087c58e44ab960606b637a86fd098e06b425586d8835b06b427783a30c4e132426789f68c4f13bc1d189f509aa27ca255c731095643dc313846f165d189e59f846d0c4d1cc622a84530c4f10545ea44ab97ea11ac20a8bca835b13bc0d684d50c8906b626381ad034a12ac0c380950c4e1cc43a28acd06d22aa23a2c9af06822acc9628ac88e6313bc26489ad099213bc55884c7035a06942558187012a189c1a080af0e62132431384ef158e0da455347318e42403a355c035245518b60d981a507d6048a273c06b004512ae313817d09ce12ac3988ad909320f945cd44e7898e139a255d0f70c4e05f406f862d09de1aac398821f163a115459386d309562b0a398d0f70c4e05f431684c70e62112c22a83e5163e2ffc3698bfb04d63dda398d0f70c4e05f43168b1d07ca2fa42308bf50da645dc5f746ab8d562b32322c4cf158518b632286270c5a0dac52d462d8c5a133c3228acc8c5b18b4322c62709de13542648ac706d62962314c66d0c29189e313862909aa13242778ac68c53189c32286290d57133c31646458c4e131c0d281ad031243dc0c580a7178218b4203841d17b61acc53a826916a918b62778ac28c5313c42778adb08622b72313c4c7034a06b40c586fd0dea107436f454d8c461c5c4bf44ab895615348b88b7b16b609945a1454d97b609ac2a644ab964a2c2458e825f09562c3a2a6cb5309562d52273c1a5035a061c58980df043d12ce24f8fa0895f0c2c31a92650d02155c80081ff02523a6477a44ad8c5a45fa23ec5af0b6a199a21cc08d023a48c21f9c7bd104a1c442e2901721be19142ed43f181364242169c0f705dd07b634c90fc839b1d14881414b8c6619f2074cce7181a335a05ec1c3017901fe0328341003a24342e2890500fe219c05680bf01d2493486d909d037a1efc3db87bd0ea63c6c41284f91e6a0f5c01380490b0e09940a540bf838602b438e85c50fc61f744f587950eaa208479a828f017e02f486f85db0092009c2c3814b8a4608442d69153103503a6486807f10ce153448281c3003a1c7427385c51fc623f40a581ed039a3f4490584ad095e03a20e6c01d05a60fc41f983a9015a07342648f3b0ec62b8c21987f7004e012c29185490fde16b477288170d1e01f421c84b285a70fcc0e180ad0e3a171479a931b0f263c6c3ff875310424b8405f90df0bb6009c291915683db241443381c3121a1c7400e8a5f09920fda074c497077600742e2837d03b6075c79185d9155a20a430e847d1d9603a416982ef092624aa0a5c867121a01fc2a68fe3120a0074056871d0b8a07b43c988291e6a0a3c86f85db0a961594291911f0b521f5c76d825f0e62052c24f856e8b5305443ed911e8a9b019400e896512920d9c1b4835d118a2224812893a83db070c00e80ad00ca1d4c05e81ed12ca25241b38369118a026c44441ed838602b43a980bd017e1c743ff92671fc623f403d8499015a17140f688211e363cd4147911f0fa23bca0f6c5c521be176c94787d121d501fe433890d120a00742e281c30a9a01fc26a8fd080ff01fc2d485a1003a13645718095015a1d8c03085c5226e15940e1871d177e410c0eb91dd0fe901fe2d4801d0b8a02b438e8747107a3fb400e80ad0b8a070c41e8793051e3cd42d185a50b521c7427381d70aca01fc3f18755017e02f4030821100921eb4115885280ff007405685c5107a1e4c1478f350b4616942d4871d09ce0df40e68fe311fa0ea403f804d108208443d690c115c61d3c26586ab100e1cdc314862703d9210600e80ad09aa1d8a3d6c7ad00ca0d0400e837d039a009c108878922061a343a2880b00fa02e241ec5a30b52070c3ff87530fc2431405f80bd004e3f8c03d8ed28e8f0194444894906ca2312322c5a50b5217140e180ad0e3a139c1be87bf0f6e1ffc3a98f1b24ce0fdc05f80bd1e6a0a3c3558027042201e42a58645100d153600e890d0b8a2414056871d09ce01941a0837d202e493486d9049241242740de85a90b4a1aac3df87b70f7a201c3a98f1b104a153427c8f3507ae009c10880790c8b19143a3480f8eba49d23fac22b112d00862e280208fd3142409247cb8a7218623e1cb0d0cf21ee629b85ba8f6b016c5b047a38aee15c427f47878136) (ReplayFast.packedGroup 6 0x2b3e5888ba504d62d123dac7b504360be496e450f9c6e143c6934acb898e4122563cf5318ad2b167458df2958734446f08217185d2afe5b88ba504be2d1255bc5530c812ac670882691a311aae2a586aa955b344458d8dd694eb2dc412d8b44859f4284167826704c2340a4f5c259221627aa52fc8391a2231c41358de29483346458d8dec947b4a1410149eb96e2428c58845278a4e148c6f949ad806e327a4c3c52f182d260e49082ea9303248480a43eb835e068444483eb024d25fe10d899312fb222c516497b835e1d641504979811a42f24b3c967044d25de0468254915322a495b49758fa221ca4b9c6a30d3e1e8a4b8c3c117cd25be29b8954915322a47a7496d8e163c224b5c03f025123662ab85ff11b1195e38b86568a6314c429a90291aad25a64918cec92cf155c4244965852a089a4b0c7010de619f24afc69f0d461ba24aec7c707e9256e34f833e92b3199c33c49578da614f44aac8650b751a9635290f492a716d42d7892092a300141e2494f992a192c64c494d803602da4a5c84b0c2e140432047d1947a1f424a4c5ff03f5251689c82b8924b1b0c492493fa246068449f4943a2ca110249fd1850a16212249ec921043d24ee1c2829d0dc60154499493980aa080249bc085211924d639187da926713c4100493188da11c46aa492f88da21fa496c87f08e23e6a372c58f0d3e13fa31dc6e50c7613fa495c1c30eca1b9c5b7475f8e2a1d7a494c3850ab23c7a493ce3d1d05035606a8f62924b1b3c10f492388ce11a42318e68924318f431c84fe923b0a0c00e8385048e0cbc28481b69233052426149159096185a486c54309fd242632e8669043d219e0e38866919b0a0c00e8293048e2332482d2e5053924062c984fe91ff34ec653846d1a9523ee141801d070a164c14a88dc91f3037416848f7865e0db2478c08d16a123b636086cd043d19d63318675043d23ae04480b691c7238c4758e530c9a3922475c64b0c9e3932474c1c70309239e6068e4708da3342472c109022a06da471ce2b1c52192471248e18dde0cea3adc55f0eb5237e253867e91bb233c2dd48db8e461b6a46cc2010d1214640db48d7835206840c448d58df21bbc33d48d3805a05e688e8bb682db05e40b681b682e302140b890668b4f3e441a78351139d05c6042851f02e201642d348d1838e2042159c2b309fd233e33383f4919b142443048cb823a042c0db4439811210e2464d1b10bcd047e086811f036d231e34481b6918b033c01148c38d5a1acc6f248c18a824a4a45fc8bf18c2148c62f48bf8a5214bc64e48bd8a361b6245dc5c31a6922de2848ee0849b0abc1268022916334847508e1e915f293c52988ad85ea086a455c149098122a6360870a914f1a7425e48a59a36369412f8e1691473a1c6e948a184b2341c4508b4682c716140b1408f811e022c38748a1a19645ba44fc327057116662cc83fe91371a7426148979e023fac58c489584d2224e1338c969123051c447c143004518be33e862f057122363219065093e1354740488b944e46ec50d488983424082443c38301ee06da257c30b0c6a129c39192fb0cfa15c42bb857d0e2a0fd42e684ae910b0ca478041ad89b606b2151c2d1054517fe02c8055036d036e06d85ff16f9220e34c84dd0dbd22063eb8165036d21fe43f888119ca11ac669488188a6115466d487fa42e33b243ec08d036d21ee346834d20dd07260e4813f06b6061243ccd211c3a085c61e4877862604a243ac29523bd21c631984a10d0121be1e983e709251ed650d821b05ea287a002c0050f69156600285588873001421c44ed800a13b2436c005250521ae002918a90cf00149834865800a4c12431c005261921860029316872b00141ca4013800a004a065c0050195197e002865e90bf00148e4485d800a4aaa42dc00519b12166002921890af001493f4851800a2c1a32dc0050cb5213e00291ce8bef00142fb484b800a49da424c0051d1d206e00290988fb7001494447d7800a2eb2387c0051dad1c2e0028ba6864f001419346fd800a429a2d3c0050b4d035600280d48ad300142b4462d800a3d72313c0051a6d0a6600282988a3f001476f44f1800a3dc2277c0051cd912ae0028f2487eb001428f43d5800a3b42066c0050199087e002870a836f00140db41b3965234ca0d6c70f231d06960e38b65024d001e3698374800b001c4278005034a0fa40d98be908b606b45cf821f08362c7a0d9c007034a213c87890f717fe11c459c41a587ce0012003c00507d206b45cf841b000d03860298223072d001e42783b5095611341fa90f10c4d00165778005000e084c58d80e1005606b45cf84ef0fae2f5429981e30ee61d2c20d841908062c5c5e98bc904d61f6c03d8bd9013903860028007042603843eb81a516362f3a0d2c1ad173e106c00281a50fae037c1f286fd043e2c5a0d2c1ad173e104c002800704262c6c0708007000a0bc45e7862d1035038624b800505e206cc0d2812a800f001417881b3034a04ac428800505e206cc0d2812315ce001410c83d50aca06b45cf80df043e2c242108b4f172e1bf43258b5c800b2d240028aef000e0f942784007800a2e0c57c884915de212c0d68b9f000e104c58b4007835a2e7c5ee802b1dc609ac3b98f370e96215c0a7809d000e038242bc1ad173e104c0d68b9f09de)) (q (ReplayFast.packedGroup 6 0x22360d08fa887872234507405f8786017a381c71d0e0505c60d9817118c915de17c8a52837b02b42e281bc82e303bc2ab921b0256071c0b880170016039c09443978f6a228a0b8c0ef0aae486c09581c7034208340eb8129193a49e41cb8c951db215dc63186e311f605c2631cc6312c105c631a855703ae1b8c1fa817106ea297c5308a5b13a2266c80b8a52992b03bc1cb92790aae486c09581a11e7204a437a8393192a1b8c3809015194e341c6544ca78df63bbc8f84c9581de155c2bf8539192a0e4c93c921b025606840948171194e32a61e88bab0751329e5a78465116132760d981cb025603d477c927901dd325e5058a03251a270264ac53b1f3d253e6a6826b129d322e0b985fe990f20241f64c839be6375c1368c72990330ec60a826b181131fe2d784fe98e31e8c2cb859b07a931b691d8e3498d70f445d54c67893e086a5cbc54b172d31966e68c3504263462631c5f50b1531862e18ab298bf2024894925898bb059c2ff448d8f422024246848f0abe44a2606c5c52415034e06982ba911f0ce419d8247111d2b7e56b8ade93eb0e8c26a89f496f72a6c1a38acc92d325cc19c40e9981a03a42318c8281d3303471880e88d4f19a442586a691cf239c720492392d2248a3bacb7325ee44843ba489588ae3962449c51316f520d6449889504da20d262dc5370ae22372353c6a71211315e7108e591cae03246da4b598d8a1aec49e417b834e2d620b7c17b02de06da454d2ad0a6e22a436685ba96771aac6b1492f82ee05ac0db492d88da346a069c0d316751a0638286f70d0121fe496887f08de24ba33dc7050dee19ea166ca1d059a289a623c53d10ca1aec2dd4bcf84f62f3c1404799850e1e622ccc6bd0d3216642134c419972114c65f4c3fa3ca17d4573c0d701a62b9c15b4c2b87ba30e2610cd070652297a42bc53d10ad307e391867a98331b4c9484c178b7209ec14083612261304637a904c8a3b42cc28e4c0b9b9a37145ffc46719692fee4ac861917eb46c4425423786ca08da5f8c5871a052fbe97992e897d316642ca87da97cb00bc5f1c037006631325eec66910950b3651682cd13852f6e25a852918150b7642e82dd05312f6635f867897ab1af433c4bd38fb624ca5e7c23d06e12f361aa834f155d2f2e30783f49793166c2cb890897832d0c8b54857a59a16ea2eec5dd10ad24f61c1893c8c7b18f480046798df21bbc33c4bb99bca32dc2388dd6976742cc5a546f58a1a1bd25d6c4531cf12e9e20c923e974732b46b1845b1acd2e6e92b8b9b1bda11ac7064b9f9c824484697493192464484654893119552c7e3918b1e973711942308dee899b133464f4b8b995a11446b34b87a59212542348e18970727ac47682ce96f714142dd4b6396c637c25b9ce632242352a143c287241a37443248dd496db162c150402f98e600bc65c4b6b9a2244846eb4b639ac6082c6894b619be2448468e46139242184a5aecdc52242343a5adcc0d246e118c65c42679a3231e41338ddc905b34646d18c79105a38425acc19f030905c68918170849b076412644af870612ba3c3c34f0f0d2ce607b91c08e6b01fc39a46b580ca1ad232dc1c70cb52c1e58391ae927f0a4c49f474f8a5e1d3a07ec3c101f914ae03f852a89e32ce45c040fb81f64022259c71909650e9e07a83a683d7079c27841d183a207aa2eac7170ba90e561bf839480fb074c03e4b578e2e3f4a3c4c2650f1112e606c84b8820718fc081481b838e49522c6c58d103517ae0ed85ea96ab327c658825d18992d4e3da8f0295632ac46ee4b4f9a2637cc1358c72969b327c663826b18992d2e68c91211bd90ace0a182b292d3117c4b449239696248c9764b4b9cc6399c2378cd496932d2466584511c5925a623289688a3b37b468c851d1d8d2d262268467199914665668aa906a6279a175c2eb234e14624c1c98303ae0b9a497c457125e39825a1c27b06520a0259fcf690989184e8d3861285670194159833c9677035c0db4b3983be081c5a24b378036051c5f24b33944e42c450f4b2f81f241c4382885695f72aa457d8a9a82c33fe40b042b3848a0acc19d439f873e2a4a080c10109212c8e5918f429653023412b4b278c464b52496cf9b125a3ebc43f4a31847228c2592c63325f518ee31d821e95e329845788a52859b0d3416640999a2202646b04b238df218ea58fc66712b21aec10f4b1d8bfe07fa58ccc9f041632b228ec51d1b9907a60f48a4e962f29940f48a4c94cf0d345334b159096413217cc2f904352bc61a989d095cb1bec36f47f18fe20dd2106c1df15e208341038ae495e3077c578820916952c4e8658f8d0d4921560f381fd09e3077c27843a994b6215452b41cf8752073a0a4c149097d098662e82611a152c3e133825b18d92c2e1338c9504163192584c9df06a227b21a4c34913bd2c1e1a1834f13b9227e19e8143113e0ce2581cdb1191209746984aff987e2bfc635825b18b52bfe13082671a1102c6058910e95f30ae45dd49cf89ae13544e741b3836642e242bc857250a13fa21fc43f1d992bbe6408ae99a4209746d54ae7870206da096c12d1861271e03287150db527164e689c505ea271a4fac4c913e9016e02d80f90789225662d8895190d2b762808b4c92d725ac3034adb94660d3c4e54ad98b360942569c59b043d224e72588931a9d) (ReplayFast.packedGroup 6 0x279c26d85b9159928e62b685d693ef15b478249f3828212fa267c9f7099e27ca2eac56d0ba918ee37c87010c7528de34181fa946b186c15c80f3024928ce0c68f5915ed17de2fb8706928328a45138993142217144a04a2f88d6114c6a44a059a8a34246a180c91a4927f62dc8614939b2b344f3834d1535272e57382b89393115472c49c58b7216dc2d98bfa9383156427f45778aee27ea4ccc5c71ed9265e280850b0a1a2bdc4c04345943a270c1a28a1e917722ec3b644c58d3a13124cac1811f31262695a821a930700545a8497fa0061ed21f8c1c307e125d610d8aa905ea2a2a4a7c719201a1c64328483d9ba63714687883d18dd24d604488e4924f29ac53982f514c923ee28d86da800b00140db80890045238e5c48b1b168922ee051809f116714247b648a989ae2cd243ec08910f920e6007905a906b27ec10d82f7149d20ae05280a10a1120a642790668fcb033c42847039b8a343c7818ec68d5b1afc27645ab878627ea148c2910311169e504883b140114ee3bb84268a1f37946f186ad1bbd12768f689a68937443456987d8850f27ec1438a2c87870f0c516448b8d360db21e1c351143d0d56500920914110a1e1aa89c282e3289c51689c31e4228720adc49b043503560f58b1c8043122c06a400782b60084003867f0a7a4bc40d8817100fe16bc58f417182b6008400388570cfd001e0b889fb078606c444681711e72127400383c302b600840b8828701ee20a429e90970b5e260a143c3c3004205c4414807f000e0f0c0ad81b102e21b1435d853d0da216bc0b087d11b9a383451784d71389058607c863b0bba1c049548a36800f0f0c0d8888d02e23ce424e850f0786056c01081710252037c0b08007050d143e1e1815b004205c409480df0a1e3a643da897e8a1f169c0b088e30a7a444c30885ef1e861f446ee41618b4e29144e68999146a292404d84d902c242721e1c4f5078622cc30a81711e2e1f440e5812b01ea3be40ad923b0402318a1e1c1cb07861c9478543c3839604ac07a8f1702b600840d8888d025231b41d0c0430fad056e0d8888d02e204a479c815b11a20f0c1d0834102fa143c5048a010e7a2812287d0b3144e126451143c382b622cc094888d03623ce4468802102e216ac0be818109ea18543e88a270a1e0f0c506450f8a1e14ec26a8a488b57056c44681b11e7223440b8929f0fa227ec6d487031069056e0ad84f50252008433f8f4725e205c479c83a106820db41ba92fb126a1b54319877f227e49cc76687031056037c8598a27093216aa1d0c17113f636a43818a5e82b71f941d0834102e2056c415ca091382280441c899082b71f9409483a106820084446817101be3ce441587b5110e06e44548a45146a27344cc8721213a1e1c04d87bf0332056a454c8a90e063ba432790b2915321cc327921c9073135c5fb482b9146147c78147e5804205c40e58f0b0e4a27ec3f28615050d1f9652289cd148e26646008a488a1f143c4a78926874305c479c90d10fca36a45048a0d138228041d08f5b13fe127c7dc47e5a1a200840b8812901be1c0c52f8a09141a270467f8ad7050e180c24f84d70fca384463c883d1a3120a61438a45133228d44e684d7069e2fda381c88d0a3e04a229dce7f1a9609ac649449d9d3223441cb42bd81f22eac9428200804312740108129036205c429d84f500fe20a415e81c701ca04ac310c4050bd90af603f88290b42159438182bd059e001c4b08c5b0b5e0dd215eca0b1322280c50082bd13823f3c0ac8620905314dc2c990f90cce1c8c33e8c470e161c5229dc41d09391476833801b1895127601084f5093a15940b8851d1a0e282450589911406280415e871d0386170c05792690866009c2ed8f13105220ac3f087c11fc63c9c776915b1785147603f851d038e02844b5451d82e2008427a8095093a159438182bd10e6105c20d8ac508be229224ec3db093a14ec0e3812b01ea3a6493c81d9025203943038091111a147c0b8851d084e060452f882d905a282229dc129111a147c010849d02e213d429d8b4722de0f6c20190cb227e2e6a29dc56507b614ea416c499140914ee381882d216620e421384c70a7520b664b87039412290c4e58a3315b622ec51c45ab947e27243818a3a8a7714ec24c8a3f0b56272229dc997132a4a344c4449d80420f4428b43a1941228044c889c1202e283a0d8c1a3036204aa010c171074200841c98f4f1daa154c80183978fa21ed46e640218a7604a42b2888d02e23ce401083971a0e31ac5048a0d140a282c4c8849d257a20b21cbc565012a0e5c4ba8a09057b282c4c882bd14050e5e37a8e5f0f06329c3714021874214ec2b2888d02e20e5c4548f150372068c0e390cd053e0a6c5a98a0d140227f450589f905ea0082454cb531412283450089fd140a0bd424e8dcc8a77223479c81d90dea14ec95b83931e9e442c2f392e50542154c454909f20063d9c00d82b88a7704a444681710a3e0e5c63583db0a7628245068a05093a2eca29dc7d121650e5e1d0817111f63b542bf853b072e283450089fd05ea2ec247dc3a10aca05c41cb8a09141a28044fe8a051322070447d451f83b200fc042910d0a12147a2fbc5f716450e860b881cb1df23c5c0958f0b01ea1c9493c86f50fa20e84631cd691a32384c6e68c350092433a47dc2f52071))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17e654b8af51549173e5498aa7150e17e4552454f9c0a330c22e8e188873339c740845d1ce50b361668e14875743640a08a2e8667105402642cd986e346c4898dfc8193368c6ee8e011b7e032470141d183be2e343a38b94809b0b341f4804c8287272418a411d96fa14345f640e982e6059c316404d809a2e9c18889fc809b2e9c199804d0b7246c4586404d8b6e0ccc38482cd00fe29242dc82590506173c2c5811702160474090806b00ea01c420c841d080a1df45d385f30bea0eac10081d111f2030c06e814304e20e7c60e80e900990eae185861483a301fc011843918c5013656d8ec71cb239546468d871cae0eac2a7804d006201ec0e84333859a01fc2dc8419083a2eb45d389fd0cd21974085811d00d601c4188877d0666212c5864333836a1b741998b8489b7096426d815b16e531ae20c825912612e9e5d38bad822e0b32196c2db065a087a597cf3d15130e7c5b54a4987a60b32199c37107020cca4bec85b0309250603a8314911718945444333836e0ccc10f46b99a4235c41048c3c8aa71ae483842cd859a0f942a984f5059a222c1c9c3931e9e096476a889702b6489244bc7d12425222e16683e51115154e16683e50aa60b342aac66d1785154e44585b9059a348c166888b0b723d3c2aa8405255a14dc20c85530aa20e4c7a48729165e0b4c44b83ac91170b342be8bac8ca72e242eacec716890ebe49082b122ce3d9a166c3af059a0d944a044f39386289c5168fff14390b3620e83af1f921bcc0e592d106060b3432985d5092e13ca2eac3ed1012106474a818b054204f48a744f3875e0b342dc8fc90e1a4b44181929f0b420bc427985d51116046c20c92329117321c91145d592fa086a279c993135e086c4da84d509e617544d8465388321492166c3af059a4a7c2dc85a104360bc494f830325a22b345138a8b159218948328652859b0ebc9688303253e0bc4166849707da20246358a49184a222c10d4a498b72309424f8a4898d730944c942cd9f921c34968929f0b7216846358c6d059a070c10d90e315190b360e184fb043617541664c6d838613ec2dc85a104360b342ea8ad098d731ac10d494189b6106412c8c00859b0b344a04c6b932626c42ea8c6a859b41141664c5d98ba289a635c98d1f4226ba631c2d105352f7610d8c6317ba289a631cc5d17bb2f746004c5d945a182426a8e1897bb31742358bdc8cab1c6432a494d9dea1f5c4a680e6972f37ec707891318692ca66178de11ac208445cb4a3b9bae3b1c68845619bae37942328ddc8943062c7ac8b28888337ac6fa84551bdd10b691b840f88ae48f21d7c40f04b215846318a3b0de61c2437d8701085a128433786430b26480420284191ff646c48b28c01184a11041d74a3b8ac21bcc38486fb0e02318c21685b904b2106451d8c0098c7103c2b082950b9e076412c84190e0e318c2538c25090627162f989c498c715842078419052a08f438085b90456185463182d31e02046c3ce4c6384560b4c78083ac861308ac184912497bb344c6f88217186128ee30a811b185115862b084190b72046c518c4a70c2a48fa2fbca1f13264254508456184b217dc2b083ed1d4e30942dc841917864c0c4e24561881e08f41c285f70b7209cc1388561184a0a840d481a10832062c5188a3b0c2a2f745864561881e0fb42fb81d90ac210643838e650be62e6a2fbc5b90bee129c30a84190d07046c91f45f78626103c11583ed0d0616e4394856103ce077c2c981d90b6e17dc1e24c5d9a4244846fa47e9813e028c0e385c70fd1103e20e840e98af1b14622cbf50c2d309e11583072249272649082d2881f2724207866f13f928be7b490d90a1a226a4e4cc27174d0ebe1d789c9145e244c7638de6988734847638df4984f046c2074b979bc230bc6eb8b971ac1300658f8b7491f30a6c0d481af11f12fee0d481a103092e7e341820295cf08144e2d21316ea117c295c44b1bd5103e13b852b008a3cfc2dc807f081e0dc461c8f41204d103e0e3881b081e2b9a295c52b0b720c4c5cf452b84ee16e403f811304b22eb4185852b176630949098bfb03022e6c33489c524ba2e225fdcef517864b0498192e31c692f0e20c8b9a9767079c0fd81df176514ae1f688090b6e0a74295829b0de61bec8cc89289767317477a4bad8b722e7e20c861517352dee16886e296eb346c7638dee963f346c70a8217186d10b658f83ec866b3cf484542d985b20b6c19a842d036d1b761bf8381073d194e38b856d0dba194a1cfc239073e43ba5a9c5c510152c8e5ba8022963f2194900821e95ef070c99e40198de60062473c0e911cd28165cf8a052242315a573c5ed02490b4e169831495b73de46a54ad7947e12645528a97068e2b023bac0e90ee928562e285c314292b4e2e2900a94d7041c0db417582ea05a40db4a458c9248b251dca45147517f683a861b0bfa429219ac1b7066a034a2fdc6990bf528be5358a2f15ad0ebe73e8ad2875b0eb41d74ad7a4fa3502569ce5d08aa39aa535cd551a8e34f24e4cc271886115462243ad875a29ac23589c894d70eb45d68e66948f13248bc4a45948a117c2308e44948b39342358e409467071c5194a43a5c61e8418a463b81f21244378863a947f2dec55443afa6460ebc734844d1cf528ee7238e5108ca390a26dc4db09ae13542dc89ec89b7) (ReplayFast.packedGroup 6 0x1aec1c9805b0cd20c2c277810b022e1b4433782e90cba190c4378405083a45945f28c69099a48e49168ba28727016c14d82bd0cde0ba435d865d0cd214f4321807f07da0e340ef8b8922a22e849168b44871b21944e042bd8026224c586829a84eb0ba42ef86310b6a09d214dc05b094e2f0a0a1c46b08a6382a066ca53166a296a039c929054101b604080b680b701fc036829b00e614f402d80cd255a15445ac831480b70a6c03986bb0da21b4c29e806d00b601fc08b806b00e20f4c18a83831756101420e85af12322d6484b8c5718d2050c5ad82950c71033614d80730d8a1aec369853d00da004c02d807f07da0c541c185590b5e254c5ac816109fe03348f38ef7075e46da14dc0131126422c0394287a162296a13ac07f18fd01b6009806d00e6024e3698d8080e7016c5e1406d802601b48238d8080db107420c805b00260c0c82392b724761eb40368117184a2a5a036c18d12460a1a02dc41d00b6106408d806d0da648fa036c05b00da106408d85b50b5e004c24b82f100fe05540c6898b13ae1b1484b83150c2e050c4e382cf16b20a545fa406d80b6411c20c86d30d05016e009811b1b02275a009c5b9082a004c049857d009a08c4039806d00fe081412c805b083210147a3891904b62dd207fc4671899024e07f829b0666004c03a823107a214dc02d888d1e7209c48fc81e703be105413a807f0b66101420c85530126136c64585c68537016c20a89fd18d5016e57f80138b72004c1f4805a8257318c464405b802604ac2b883db00b614dc19980ff04ea09c403f85b3080a10643838667057a04a479c888d0362024c5cd86651e8203341b8829b038e039446c42bd89ea04ae00983db0726016e1f280138b720af4199812b01fe016c253867f25e201c4035827504e2096403f83dd07a6101420c801309022714383401380fe17b433f92f11e8e13d400942bd825603fc02d806b0666129c7a392f11b2619fc27a807104ea09c403f84050bda004e00992c103fd004e0098b7b06e20e34205412b825613cc02d83d307ce0f7407f807100d60ccc13a827100fe16cc2db8405083217b42ee801305791776138827500fe17b439483710702177426d42bd8e5209643298611173504ae07f805b00d60f9c1e983331b260af41ee807104ea09c403f8405083217b426d835f002604ac0d244f380b60f9c1ee80ff00e201ac199827504e20d042d0836506b213cc0e58f0b0de601fc6c98405083217b4093812b0b92034430a83ac825740044cb90e080b716e43ba833301fe09c441884a7111a4bc437184a7025219fc7a38f39082a0fb475392650efe0cfc1b881c702564b0402d4831866603fc0d98775106206c44468f3904e2096403f85b30b6e105444b8ed511a218ec38383712336256a418d16108322a5a3bac3330366168407f836506660d04961835909e513964e78a2688170e0414f8201035206840d7850d067e186c09342b38cda348a07fc5b901fd07f638a866710b903fe517833301fe01d409c861481ff105407f8385066628bc03f81fd0c2a129c15980a701c6039413b89f505a208fc2848174856728bc19980ff03fa2c342f885f510624b3429e807f13024c0c30a92e3094e4b0486882590b423bd41cf820115ae0fa46c984f283fb0ccc86880ff145e096403f8b0b00d601c430a8b0d094e17c42fa88bb111e2a2207fc333145e14f403f8615094e4b349818b0d258217c42fa80ff0816107c21183b9114e09dc15981fd13ea039a0fed0d116162c0c0358b2281ff28bc9608b0d0bea0ccc07f81fd0be20964868861526064b8c96684a70a7a01fc56b806b00e21dd4272810511c609cc0538b2e91c709dc15980e7004627d4044817489cb434412c88bb16d61394951839e8eeb13c447142b380360acc12b44e584b222ec272877495af434479c80ef0676484c56b8a3a961745840944b07889a3292581d23302aa0e7c2678dde931f263c5544add972e3462262cadd22261312517c5b9082a28ba54bcc5d043528be5e183e7145e2a5c1f2841904b22f7222cce0508b23862517c33300ea08c41ed807f00ea0ccc57f8f39025208c42d985b708320f442028553145e0eb257fc3330e8d2a5e1998a96959f0f6c61c4a97894e19fc20c83db1735291e14988ea93eb071c0728e9b13aa01ac09546458a9615246c2844d1b19184629e8bf50c21096e52386451599037634480dc8007096c0014923892e248a21fc07f16d905160a2843e8a4b0d6c29249eb86ba2ef24e3c9eb159d24fe0d4893e9297165c54b48c583b62312480c1d9120102e637380b88ea31c743a848d983ae2362498c69d167d1536378894a89d713ac2a64881807e220247fc723138d133e4fa84ce850f4adc6be828712622c2c47f4a0584ce484a1d5c3ab0a0a3da231ccaff1409098631c82611605275e20c89d695eb314464d845d191d275e1ec923e93ab1a240c549d394c2274426c8a5a92a34b1c4a8498b93a627544eb83b113152b6e186929092a33cfc1f690d312a1035e15c82b701ae3d6a1a4cb0715260d245294a97852e4612524c307228118e65878b0281ff143431c80fe9177071c45d8f97014622da45dc1c711763e5c85689c980e2139a4c7c1c3134d244e0e1898e91f30f7c1f082308e8f0f9c1f282308dbb107c0264495970e1254709846f1c19)) (q (ReplayFast.packedGroup 6 0x17dc18989fa8bef4a9407a81c700fe1fa47e643af8626129c09f867906760d7c4fd4327862628a4253829b254a01fc1d78327048e14242fb85fd877201122fbc4a705364a942cdc07f10550ebe12c8ea5094e0a6c952813f00fe0cfc4ad92db0df21bbc3e1882b1a0d0c9e188831305e208cc2fb429b894e04fc1c081c700fe190c07180e50bfa045c18983110616041c43082d112920a6c044800524b20c9c42e91850eee166c84f850b0a06144c5e48c251262186c752833b0b5605f40c083af116242cc230840e90bb17f41af86728d3f01ec8824673814e0cca193c5fd020e218414d80e501c60b441c0832706be19cc0bf833386660a02339c3810bfa041c43080e501c60b4414d8327038e41ea193c0891296166c255429b838e17f4189830b070204fc07280e3020e2184168894900fe0c4408b84a70c862a7c19b835f02fa060414d85c700ae496458983270c362be496d86f90dde1f0c6838867075f30941d74327866e0604589835f02fa2a7c09f838100fe190c28685130a0a3d044ad8327184a120c1d788dd0fc50c9e34f8381236212aa14dc5fd06160cdc0c080e501c6041c43082d106260c441af817d153e071c1c0813f1292045c253808b1fd62174521829b0ce6219c4ad91b1064d219e03f897315f121767ab91ef12b50a6e61282f105361054683882d0b4d0a6e14d84268bfb039407184a7027e0e040e3807f0bfa25f400a8b590e1e272c047808110ba499476c8635056203843ba867f0a8214f4213485d870204fc5ac870f0bfa071c25380e301ca25f40408e9506be149403f808f002a272c4338a9f16920f8c5b58e9312be21725b5c38100fe2cdc5dd850d0a2614142fa896111ba109a5acc867038e0e0409f84a701c603944be8e99066e0d7c003857d169319fc7a38f41166d219e0e38381027e129c07180e512fa17f40428089048e090c443886716b125f603f85690c0d17f6253818116920cdc2fe817f03020394071813f0702071c03f82d1048e25f430345fd83020cdc0bf80e5027e0e040e3807f0bfa1bf44be850904862d662f680068bfb2234044804e866f04fc2fe83369693039407184a7027e0e040e392651d32221c2ff82d111d603847a390a48c5f1dfc3174b3f987e0cfa1d7c3af05992cd605280a8965f0d7c83b42d9864e0b62591c03104162f6a58bc605233d2c3e04a82808547006c006824705452c3629e9101235224246c0474981c620e20a8c0791d7a1d2440c8bf3013a0d340a8482982fa044c08388289617270c1a98a1e9613087c276903f031d2c1e8b78426960740fc30b818f0be6040257fcfe9062d2bc634b901e95cb162c8ef48fb80ca1c8c2b9857911f52b5e63c8e111bda14b43a64ad581c63e0a55dc6f11575235600982808b7316e40538c028413012410489c0917b142c281903f117911663ec84588dd31b6446a86970d2a1ba222cc979030d11068728f570d2a1b620a1c4410286116246ac8d50db12716018911b13892076842894b043d130e881881d02a1123e249848f0de21be42618862846b14fc02d8234952f071c40d888f215508d629b853d0f3103c611a80f09397041432d42d985b2272a544c231000d29ae5358467160d29ae69c8451194528be3cf90cb20fd2816370908517cd04d609a8fd493fb32ec22d8df883af079c0ef81d71795234e10c88d293eb185435f854c93e30d7c80347e39a0e30843f182b483d3292c0f489fa8f73161c11d458d8b1a1ee24f7d20707ad275e1eb8fdb2139274e3798ae481773adc05d49cf843e0b6c43649c5806207824e0c02b2259262e0ec8509131524d607280e303b2008c34489349317095412982d110c1259e0be8de492b3138c0c6492987b6016a027c04f016d248e1ec805a91e33154604821718f9238e20a805a8eb717fc3ad48d9a45e37ca468c4e30dc11806378860091870d94140459b8b36094a45dce9b1eb2217a456c0650bbe19e423e88da8aa727bc2a946e78dce468a453c6330bbd1ac635888c31c3d1abe70b86af1c3116a629185a8912f19ac608488f82ce29aa42ecd230f9619945fa484194b2132452d463d9692333a173c2e70c7a4052046c08d179209522a1c54312b120c6297921f15c11fce06890f28eeb4bd433f4729893e2822383ca5f11e20b3a350cfa30cad1a0e2dc8c17084d19de03d928e8c7332bc6c8845b1b11184600f87f28bdb259c11845dd86922ab2298c5311a7d16de50f8f8b144d15362a6821e8b670d2452d89d11f66294a245c6d909161b822b8c501108115560bc8a5b13a63e2c529455395aa27c2279c6f720a513be4568a8c82f305e457844db8df21bbc62344cb930e347c2918d1c897b29f48af8ab28007161c0014481a1962d1c12a86a10979103e50f9049144d102e4e3885e880b2c5c50443af940e28242658a0e872712c468985291be103766d38d1c80b7037403a805a871b29d45c24179979a2c2206ec0dd072605e41d786d10d761b1429e805b00fe15f432e860d07da497c1c643af80b605e406e853d0c2e17bc2f98393083a3d0c369820502b628120bcc39301ba1b4429e805b040a0f941e7866f0c2e17cc20e811b17ca48dc91c840f181e32e40bc8cba8727004c4498b0d01bb10645cd811b13ad02a603f802301ba02a202dc05b053619dc2aa42bd88ca2ea214dc29b057a) (ReplayFast.packedGroup 6 0x4d2340c7050eb500860cf80208c8b01545234639838a244a316c1c30ea10c261848230800b076400245f78702227a2ccc541122915ee35d85988aeb2e0c68345118a22265a010c1af004114ae5ad879680cb01944b4423789be029c11b451580ca071c4ea450f850205e2282c0431d7513ce2bd857489cf2bd42738cc908ae3242273c45508de313a269cc2309a632ac22b8d4889a711542378ca4899b2c2c51644b989c63a5210acdc31bc2085468844b7838e1df225ac50d0a022caa258c1970871058e03d8ae102c6161413589c509a620c2241cf4b102a4b6223dc2190c9e3d82235c21700962702229c65f0956001a224cb2d08b62e52212c1a90342061a143ca53115e0a1a208c18d13a10fce1d78a0e8767449451e43af8a1e1ac4357438b9bbe370418c8da486e70dcc2958dec86e7114c22f8e0286a305fc37042d98b9a2bc215ec49114861bc47e4420d841a2e6420b8b8905b20af2106c41717120e2c5a2835106e62cc45af82d903be046c08c8411041a2afc19287710ede1e9c40c8ba916fe2e945c08b91227a2baa1c5c3510fe605fc16c86ff0dee06ac20884250db644aa1a8c41717120b645d4846b17390d0e7638b8886430c8408b84f085b3077c16c834307160ebc5a28ba117022bb41a88643096a20543fa43af8716045c5c0438b86860b641c1837f05e20e2c08c86810f690e2e16c82f103620e0c1bf84a70f690d0e1a1838b0cda0fa40d8438b86860fa416c81b106a30e0c3bf81df03ce1c141bf82d28687225c16cc35105b244341c1877f03be0e041a18b8116e22dfc5c28319058229d4531435187160b641c1877f0cda0d0c3a490f306a218521c5c1df03ce01d4115435189e60d2e211805a868744340d5837f02fa1fc216cc41704b2077c5c48b450a6a0b6408d8b9908be113403a820915fa1fcc58042d983be079c8fc42a99a3631ec1358e1685431a44154905e85231c24379870112dd04763ec8977030903fe14b827a8107071c03f807100d6042c0b7877c80ef027c08e808305220a840098963094e19a41b5827b258209640e3904b0c8601dc07f85411182186426685f106860ecc16c829510a90d0e1a18cc5164631321a1c6ab1c1e114470342d9971635a207fc7ad1972344c59d8df080ef071c253904b06d64b041da829b259a004c028910900fe09ec2588077070a08fc4a8807100d6042c011816f15aa0a5c48484b70d4d01de1da8259029e27c403b8ad70e9a03fa150c0a701050a6e14d846d08ce383214dccc108be330a148c083038e129c7cb80a7040f071c03f88e9215a272479f41e9840e0a6a041c09f0622129c028829103d20d0414d84e30077071c03f8189031a3cfc041813b0076139a14dcaaf14c20d0c55041e980a2129c04f831112c60a44178811d038e412c03f864305360ba430782a1204e2f6436a81e9193e34642318d1a83d307a416c85151c1d0b6633486430d560d2c0ef82d91ad107a63348b2d198e24242c58855237232b4658825f03d10d2e334864308c61aac5ce8d6b05b324242c588548543071c6f08d11196e3774355846708a2118c6b08dd71bb6377c40484b922310a6e1b78857155e28b45308ad1136a378c6f08d11042e09ac57f42918d520dbc1038cb71bba119c2288dd71182376a103c6a915e60d2c1a88a9281e729ac97b409f894e04a41e98963038e049c07a83dd00fe01c428480f301f2047433f92f12096190c1038259013e172451b8be51b26484c87f9239099a191448b4207823a129c33f8051038e049c10384f50b360a6a103c1c7024e069c148411d894e0474103429b96ca1b541b7420787b6129c1f48207254e4a9496381c700fe20ac5b284df10b210a2103c4a707d240120e4c3e902490146028829b094e2b3c028829b094e047633683e9025102a610382150c7101460e3829b094e02a409380510147071c03f835f1f9a3e5c051850880a3071c253829b209602a433f8f47024e06bc08e812900a24bc409f83810b3607245c78b6506820d8c26392cd25820a8448e88491a5a364c20742a1801a01bc5f58252823b04fc59f40a9894e02a408e829b185502a61d782d9038e0a6c08e810b10c20a7c09f83810cba19a405488e9064e256c96b82a0864f022440e42a1827e0b6419f86fb06220ebc1898381038e129c14d904b023a042c430829f161a02a468386a512b602ac316806105e2190c150801b01662fbc4a4844907a60c9c2668ba324720e2c5918c76854301c403f802315aa31a4426829d016d02a6334865d023a0ebc16c81c70536042c430813f070218b401d808101520a8440e86a510de31a21d7c29b023a042c597886085b30c4c08e84a7038e0a6c82583110f3e290c16c835f06520f7402d83d30216218414f80ab00c20bc4193838b1c0632fc2338dea87170e2c6f68ac508f629c44ce891114d10e2e22d844d19810c9e4fe8de685b3071c14d82a1827e0a4214fc13f06c645d208ec11d094e0a6c95280f5200a0c4c0e3904b027e0e04612829f129223341dc8ec2823b129c14d85f7254a03cc07a900506220c4c17881c720960e0403f86ef09060c9c51a811d05b21434289850505d21c3446e85ab05420ebc5008991141e282c50489f907e60e2a1d7c07f10561f8a193c6ef064e0eba377c4a70536071c82592a501e6479419384a70536))) (q (q (ReplayFast.packedGroup 6 0x21b2252c04d10d5126e026886488b7013443140cb809a032a229c04d10bd113e026885a887f013442c4421809a2142204c04d109d0fd6026884a87ab013442443cd809a1f5a1d1c04d10210e2e026870e870b013438542bf809a15a2158c04d09550a4602683f484af01341ea421f809a087a0dbc04d036d094602681d918e109361d184ce842b012c17d4155a1da14ea0a2c01b207e185c0a283fe828f327c65d8cc5181e03142354101809a21f412b408d94023cb45044025804a129c2ef4025809a1c8c00f807f0c1e183401282f1062619bc188808d0df6162c42a831902022f2412891cb20b20584028800d0036051c07391e506760d044ab86d503f642cc154846316990406026802506220c4c00f8723011a1bec307860d00fe162c42a83190cde0bc40aa8051166e035c1a08957020249cc0d3913b092207ec6838691211a3cfa080c2f100fe47943cf800f1072040468381fb905a33f206bc0d71ee905560128313003e1c8c04686fb0c1e183403f858b10aa0c644718311062603841b689fb1a0e1a4403b40e19b5227ea046c04d004a0c4c337860d003e242435d86990d362f645ea9109011a2b646d480e10632282450389ff09920e2a070c01f0c8607ec40490e1002e145c7b18214811b0134012866f12122f545ec86970d361aec189860d0c1e1c8c00f864301c2202428b85fb011a1b8c6d480b3042a045c0aa88d7211908561ab82cc811b0134337801f127e023424d825511962a5c0aa81a3801a2e4a070d27b087d009625392fa803f01fc2578ed9004a17d43e580251db2007c210929f03d245b465b830b057e190c6e18de11a2208542044025894e108494f801f03d23b647808ddd1bca113c6ed401f88424a7c02881790346007c01283e3094e1582012c30b11bd007e0d1830b11be3b64158807f0f4601340d180e108424a7c02881791db20c2c31a82bf0c861a8c148865f070a3ce41028b41049a378c6e18d11004a0bfc00f9134852325842cb84971b5215520d1ced90562068c30c424d849a40420d1c421253e01440bc8ed90a82068c1488dd71bba119c65b833d807a10da148c4211db2129408c8f8d0799068e29c830b094e2a22070c30b01c2108494f805102f2068c2dd8dc30a7e14f4148867f02322ee2148cde1185e086455641a39db20ac421092650616142c281858f0b260cf40d487350346129c79c41a380fe068c80040e1809a3b64158842124ca0c2c03f85570a6e0a4427f89010dca197c8088f3903521cd4070444980fe12ba210c4f500fe108402884af06e9108603f84af06dd1046028836e88130bfc01a8610879b376c65b845b1bad0e362538128870b013422942b3809a25b435f82b287070d7c11ec23d04f10e0602681c7118d0dfe18092c282ab297c0aa8410868701342cb86bf0d5a0f545e48a8886431c8c3628c3b0d9230bc1a183210a8246543638c3706ae105c140435794b6135c26489d1128e29621a1c26918290c8660a912118610c6661283dd063230946c981210642365a192d1d514f50c862338b62863330946c9811716323312160cc7302a6375a11dc4a31f19089637e91b6841b071c35a4001863214bc359858706ae1ec43d987850ee208ec00081e48417013429b86650cb215cc432871512a9077e519843683a301a409141cf806214bc26141b1848a090c30941ab86fa2d4a0d1c06900de2242062c52f0a52386a026c0c517020e0c1bf804d0c8625045a2804d03462e8429481df10a62bb20d1c643034603145c081b107060dfc18a8225258d01360628b81009a2ea40d5866d043506ae0d18b2d168a00d40ef922d174101365a281a3165a00d402681df03562e842a581d1172a44445bf85e308de2e7420f8421174a271c0e78409172107460d1845d165906ae0d58b9903630f7c02641ab834611a459641a3834606c45d441a3968a0c8410689c703562c4401881a317422f1c3b5872d018a2e0402681df03ce0e0c1bf85410236465418a8b99079a07420d8cb45041a068c5d08b11006203145c081df023629145cc41ab83be068c5d0820d1622190c59141a387b60132062c0c517420bc402683e307be06c2062c3810706068c5bf91090aca0bc406241a383be0b04107856505e2079c1c18229143503160628ba8809b01340d189c703be2d1410583428347025435741858c4a1952062c67b228901360c2844917120e040d181ab070a2e145b891311722013481b910d04a22e9458885810a5a09b4358826d07020dfc1908b45138a20c41a98a66809b0e141c0913117222e2412c80c5041a2c44019807b009a053c04e874b0ee62e241908324809b0314106838d009a0a021c6cb85018a077c5c08b05178a2dfa062c38d009a2c3c062438d84b20e3435380c4871b0e141c0913117222e240628b4509e214d44e241858baa08cc22481a3035603141c68095030a09dc35545d5846611245c48321071a1752358c1850d572744353c6a71659194e034806f004511263298ba1165a2e24238846d17521124355911517390c961928b448ca70c8410689c70ca51abe10680c489630f6470841978962065c23784571cf11aae5c4846717311a9e0a98b84851f171414744458e2e1112352cf990bbd000e2978002864f083444041638a5e058a0dac1b5064d1a46106882889a30764572413589a2) (ReplayFast.packedGroup 6 0x2248c280b50b8d04ae0b2813f0e0d040e069804f0b7203c61c5858f000d037606e805301a616e402787ed06820d8c0be817302ce040c0db80f70df61bcc03f8569025623d45a89037002a272c00380ef01e104ae37987010f6a163c33e4103809e059c0b9817d0df61bcc38080d300a616e403f87ed035e252c0fc88f505da1ed407180e50256307a069c0530b72013c03f87ed01a61c0437986fb02ee0d8c0be817302ce07dc0d7894b03f2038c072811b18c621a446485df06320c5408187d083f30a6406a41f7809e07260b986a282ef034c06ec4e30031034e02780530b7201fc08d80d30b5e03742ff88ac81bb16e40278053038e041c06985af0b6a1fb418a80dd0d9605dc85582ce82ef0d2c02940dd81ca038c0e3807f127a248427186950d36146c59c81f903ee145434484a481a7014c2f1807f0fda034c23e831481a7178c03f895280a716e4027835100a623441b1817301a6341c35180e301ca041c168840a81a7013c46881811f320d0402982f10b7201fc3f68a53133607041c487bf0ffe1d7c08d821b12e2177a029c8d1009e0d442dc87ed0d52053c1b1805301a61c8c2bb8d0f1baa374c63780310a66073c6cd8b471b921a7c74e40d380a6013c0c08f990b7201fc3f686d901a615dc1e08c1e81a716e4027818100a61b6434c844106ae373a029c04f03023e640b3817306c60d442dc807f0fda341c4518b4700a61c8c60f867d07be109a029c7b501ee221c12780b50cb5013e2dc87ed0eb60d8c2e58053009e03742718f9903921c8c95686f50f2e05dc3ec80d28393037427185b90b961d6c36c81c90b721d6c2e58053009e037427186d90d2e1a547cc836300fe1fb40bb87d90782034e0b783eb01a507265b28d07038e134a06ec053009e1d6c36686c10a6e0e1404f857e809f138c02781c70b72014c2e5875b06c62d940c380dd027a016c6838a05255a1162027c1c700a61d6c03f87ed030605ac1a5804f110e25c418a404f80a607240e381af0102013c1f2812483931d6c0c181c700a60d2c3e3897b07ca072206ec3e3222d014e3ad80530d9e097406e416f9e0640543da40f1892e2cca06ec75b00a61b342e586cf0ef9014e02980f10eb60d8c2dc81c701ee134c3728b510ed5014e029876f0b962d54577875b06821fb4234846f0b6d014e3b785cb0eb60d8c2dc807f063203747c28d0715de2d5436b805308de2c7a029c05300e212da06ec5cb01e20c643b7875b06c616e4210879b0df218d416f82e5043606cc0e382e701ba0d8c372829316a205bc36c479b8eb6172c3b785d50bc61df615488b108de2d32210c2e30842087c2ba801b20751dbe3ad818304bb105c91f40f18eb60d043f680f10df6097404a817702d615a418c8a1f144e264c84e87bf0ea64304510425d8b721dbc3ad86d701e2172c1b1825d0efa3e14577846f16a91df62e5875b06c616e43f68319038e061c0a090c30f3509765b28d1b18f609746d281c705091dbe37b80f18b961d6c1b185b901e21dbc36186970ef91e6e50f8a27143a28947f38a108efb172c3ad83630b721df43cbcd07038e11623bec5b90eb60d8c2e58771082e30a23b8c2a90fb222923b7c5b90eb60d8c2e580f10ed7138c36c40f18b421b042f1876b063224145138993145228740788a108ed721542af8201130624ea2e5c75b068216e43f68a531336296c84e87bf0ffe172c10d875f94b61c8424f91b28b9716e43ad87ed14a6296c2e587230b721d6c1a087ed14a6138c52d909d0f7e1ffc0e286d90d32296452e84c91e5d172e1a0909d0f7a20942d08a5d0b962952179c9fb14a615dc179801f149d1d6e468841d12b110b62168c41246d1d5e003857d15110d460be83508ea3071c7b6888901f210fa06ec8f501ba192c57492108e9b041c08983268e9711346ed4735a34a2de20efd16d0bea10dc0ef836300a21852387c4db2352133c6c0470d87b620f2385c317236a23f2384c0350eae079221ec1c1248508fe03f82d1047e10f2103c8e9027a081a382c31901c11bfe03f80e5020a0e02284c07f00de01a41c0443d8a1206da20fc3d1063107d620f805a818315b422286eb0cad023e04780c08047008c21e88aa80bf07d402f46f789c61f1a294c75f0a5115a627885688ddf471c1d4454f86521ab20f0c52f1fe6078222ac227000d10e62a786ef197e115466441978872065c6248cc88873065c21c8cc908aa3372273d05d00561e6a269c6e52109058e2a786ef09a6139c663816319791bbe2a7845708de382a026c04d12f9020e0268082811f013404740e9809a03a2372c04d10f91b6e02689f48d67013458446b1809a2c32247c04d091d1636026858c8d5f013445d46ad809a273a355c04d12691a9e0268c448d470134447454d809a15321d0c04d07411a46026895c8bdb01342f6432d809a0cb233dc04d163905d602681748c77013431d4675809a2532332c04d0fc9197e0268b1482db01340b64005809a0012010c04d00411666026859881ab013406a4161809a0582069c04d01a505be026816e89b7013426d4655809a2f22309c04d125d18460268bd28bff013462d45e3809a23b22eac04d1249163e02688e4823f013408f4569809a24ca2b0c04d1211156602686748a7701344a44529809a233a278c04d0bfd13b60268558899f013427644ab809a)) (q (ReplayFast.packedGroup 6 0x1b442dc8593038e42aa101c01900621b4c36885b903ee063474d8e950256071c0db41f7883a00c20decf811efe235c28441ab820e196a0cdcb071a0d05ee94c81aa82ef4a645474173a5323b220b1d29921b9055694c9062825f4a640cd4125a5321bb208ed2991089042e94c880c82074a6440540dda532201a066c6c90d7e087a064c6170a8210b205acd0702fa36a2034cab102fa42ca02cc17b0daa2d9202bc3571c1900c606480b50e02015c00c8059006205ac35f86c9038e01fc0348075045620ac14c4069860e04bc115806902161292064c03100ae05f41f281c700fe20ac59e40b580ae006435f86c900a6071c018805702d600642dc80590d920fd435f821f016a06dc2048363060e44240be80c900ea4014115848509e22cd2064c0190d920c1c18986da816b0c4c183810b01f22adc320855f045502ce05989ad1a2502ce01c803519710166018805702fa016403a888880b300c402b807f1056184a02bc5b909c600c40e3807f13a626cc02c816500ae02cc28f888707161b8c2f640b382ca039407181c701020b442e382bf0165015e00c84e3006226cc02c80b50a72039407185b9038e01fc189811b020e1d343b09097207e102406989470b8e36a41ff80570dde032205ac16501ca038c00c85b9038e00942b880b5060e1d3402782d107a902d6044804d04620414204408982360464118405989c600642dc81c70fda062446b8f7f028204fc09d85091f0204941788313092e4bcc81f811d1b520d5c066403189c6022406e80b5024217f403f84e3011212dc2dc818d06c6071c00c80dd062640fc22c9191030e04ec97980b5096a048418387ed085a0f7c115803100b1022627181c70032038c0728089062640fc2b8810313a61a8c16885d0820716e407180e50112041c00c8313207e034c683811b022e0c1c27181df038e053c5bd81030de21b240c5814121ca3d0c1d48d191bba368c7088dbf00023832081c5710cbe16645cf822a81a7071c372898a81130394271801903be3a940e385b901a61b2435f81670112341c081805323720a140828964820708a41188ea30715022606980190d7e1b24044870100a64632044c0d302ce006435f86c901ca138c0ef81c70b7201fc3f69015043e01d410282310bda14e42e681fd0111034e07284e30032077c0e382050b7201fc3f689b30a2a297c80a801500d2181c118866b011322bc386405384ae197a027c22b0216045c46b8509045500c60f880690455006691a84e30032013c018805311f21cba029d23f00330224370836306a201fc018804f00a61f1c7cc80190fda0814078883d02aa15d445780890062013c1a886e101e2109c0b9816701a6022c44340f187b60f7411840d38062013c00c80890dc23e64069807f0b8d03a646282ea81a705cc0b380e901672d042f64089809e00c420a805b8e8e2e6a00cc5b900b6138c027803100fe00643e3808901660a72044c031009e138c02d80190dc22d1c270808901a601d43a840d38062013c271805b00321b845a3808901ba071c22c824b10fe01fc0208075116502260be816701c60394168838b084e0f6c118405b838e138c03f813f153e0d8c123805b03123a442e340198112034c04481c709c601fc38086f30df60064078817d02ce038c0728c630c420a62078c4e3009e00c406e8423247d03760e3818716ca06a42848f8681a7013c018807f120a02ce37181f1035e02cc03a89988113071c2718593168e4b7c04490ab12f213840c383a30b1e10fc20a83ac813b07bc8fc405b8d361512029c7230dd1013e02988e3013a0d8c1b5805b009e00c427187c7038e08140c381a9028204ec09e86e304aa2d1c289844702c5014e471809d06c60dac02d8053009e00c43f6830709c6071c1a08b65016a114c24b8d07050d02d65b281c7024a061c0d48508813b016c027895880b7105c027805b030648fa02dc34b11a1014e029892300b609d4029405b8afa00c2029c03100fe014c2bc85730cc2138c34840538dee234402d85b900a6198c02785590d32175404e86e30352068412e8186813b1c8c502801b08b610e202dc6f700b501661a081e70406016402a86131a0e292c52e8a5314b606f44cd405b813a16e4018872300b6014c2ac8ad90d2e1a64331864307c20c2446885d5016a105c6838840816b1dc4166409d809e138c91f405b8d36461a029c5df09c63e62027c03100fe238c029811b00b6013c2ef405b8236238c468817306c60d0491a805306a200c43f6830701c6039408386a3022e0b44229805b1a0e0f6c613907107520a1a02dc11b09c62e6a029c9951575013e47d85790ae619840c086908063014c018805b082a014a018c0b50fda16e417985b900a6013c06e83630112034c05a814f1b36343c6ea8c6f00f200c429990e70139037606984b9009d034e02780ab016a16e43f6809514a6266c52d82f30e4210f2027c04f01a6014c083811b02ea10545cd40d3816a16e43f682f30fda16e46ea80b5009e071c06980071b9a113c2308dce81a7125c529883b14b502d62dc804f01a602d40b380f1016a0d8c027805302fa034c2dc808911ea038c06e408981122d4206ec0b506c6037402780530d9a19942f186c102ce05cc069807f0fda039416880d51f4a11f43da40b580a616e4027812b0206107403f82cf0b26) (ReplayFast.packedGroup 6 0x1160f8865a80470964034867110e500868599212800717d404686d50da64134027804500420004064800300b2036c15c8a2f0045036e19e870101b6400c170872f024e314c0e58d070aee302a06dc2d706320c0c1b68c2124260c1c08f4003808a032438080010bea0234826804f00421b4c1f68a8901b60c64115810f22c601640018d07023f1ca4506410f8bea02348268021008a2a240648701009e0fb406d822b1df244241ae831481b70b5c06d8ef71fae1242064c5f5011a4134027804500421b2435f80cd01920fb454482db0a9e1ab43bf835d062a309c80286e281931b4c2fa808d209a1b24066800103b61b5445e8571009e011401086bf067a016403a80c922121e7c2a687e30f5a0ca41ae8a430aee0c6438140c98c7e043a046c04f0daa1b2435f808d0fb61dfc3cf842c811b0084022808d018f1c04012408d8cda0fa43ab404f8da6031a022c6d3018e0d8436a93190da60164583827a8047006c8e840218da600840078bf900b2031c01185f506561b2435f80f700be06848e6808d009e046c0908044811b0b8c14c405f8b1e047c02240238da617d415c800f0043031c02c85f50daa109c064850300420ae4517801b07fd00860648539018e016436a8427092e1b241a0802106c20d74011832d019a0b8c1f3822d182630841aa40238daa01640638427019200841578329000210dc2fa832b0d7e076c1f3903d05a20234766906b1626008c243805e80431b5436485f505764c6401040c98daa016406384270bea1b2435f81db01920ae4517801b0b2a1aca064c5f50191043e7c6842c818f17d406382b70a8203260ed84af0c2d031e19485410d7e076c06380cd031e10042cf40c78bea0d842a087010c2e0f6c01240bf8afa413202cc417000201641b088390daa101c6258feb011b47bc2164059882e1b54780916d0859013e75482ec808307ac0ff40319d8e347a010c01b07fe2fa42818144803b3adc9334019850600742c54003800e0bc48ae88730b4d000600185b9003200042fa8021153e4424780801f09c60322010c04f0006071c2dc8019010a008481f829f0fb1008600c85f50b721c8c307801f00a213442554001809e16e400c807f1d4a008400087d90a16140c2cb8291207d00060108ea5009e000c0e38057006216e400c807f0fda01641a086c90d7e060c0b580bf0a82010403b882b01424654000808d116e0f8444440bf817e0bc41798ac502de0a6c3358024817f025406380bf14a5031e7818ac5018e0a6c087808c817f266c52e92c514a901666d482f314a2266c5298a5b14ba06541d880c718cd008602b898500323a9402780030b7200843ec8077207d008638086f9009e015c00c807f017e00842a0840d0b3e063a010c04f030600642f78003038e10b40108059024502fe027816b030600642f787010006071c01885b90fda031c34083150c2e0a748c080f7110e1504204842d21fe005c05b408d83f20b4a02cc3e7024d00060a7816d0c260002027c5b900ae071c00c800300b202340db80bf0276256406682851a0e1b540a092f3029e0d5c21683db009d02fe0018959038e00640018059011a218401885b90de2015c37c870100a606dc09d814125e604f40a786d5030e002c0eb8d07017d075e38086f90de211645da8611207d061e00c86d50e02000c02c81c7011a06dc09e813b10c2015c2dc81871a0e1164229903f0d260d0a0c3c0190daa071c0018059011a16e437880570df21c0402981b702760504979814f017f0d5c027ccc31a363814062804e811b06a45fd86d5030d000e27185b90062080c07280e3038e015c00c81f703be3a9404680bf13a63a540c58141027a439400190ab176a142c0eb903e8007297c1ab8002817f015c01885b900321fb41a086c90d7e03340b381f90b7a0a1463182ef1a0e0bcc4fd8a53017e267c2028b21149902fe77e87b71e36266c5258a5524de293a046c0e5003207dc0ef8ea50b7200c410180e3038e015c3f686a90de21be438089b300a60d040b381b701560b4406a84530632341c4c88a091402282c4fc8a0305e602344eb84c9142a02fc56990950b5210aa0fbc5b90062080c02b817d136607da101c107040507de0b2817d01ca038c0e38057006216e400c807f0fda102419385c7057e0b4427881f7153e014481f80d283ef43b48b580e101de0c6433682d280af015c1a580570846071c00c86d30da207dc0c4814102764bcc21641f780ae071c00c80310b72059407181f704070414084800683ef00fc29e86c500fe102419385af057e25ac168818f112e00943534057838e006436986d1006216e43f6818d1d36062c7ac8141027a04ac8b68b5105e6015c0ca8a5080af439436986d102360af402b83a9018f197433680248113327c6638269196d00066d480030112345c6ed8e091b7a00046d040899b52031c0448457193d031e22b8cc6811314bc0278cb3196e0004658404f818e1c22001cd1b1c0a385c6d28ddf00063702018c1f700fe006401886d10d8a1aec369853d1d363a5402787010bde071c28486b322f6185a027c01900621b4c368818d048e2a7c8b68203040a16e43f6804f0be61834114811b011240541ef88af176108a67a183a900ad013e00c80310d761b1410f849b0da61b4429e807f09fe179c2ad804f0451091e00c80310da6)))) (q (q (q (ReplayFast.packedGroup 6 0xfc10180e301ca164c0694045808a013c040929f022e00fc000858d0d6241cc43c89fa8103013c022805503f207d420e8e9480ab00040b4813f028207a43988dde809f071c1cc8045007e0bcc0008dc303d2014419a90731ba9011620e82ce807f013c02281f5008a104c02783130002185404580e301ca041c022816921e602041868117060e046c01f81c707da001419b80b6808b0204027830d022e0c4c01f81c70002022c022809102fe1d3402a822a82ff18547ac86af016f07a456390731bc90246471804e808b0114045c04f010219ca022c04f020e038c07281c700fe0b440d580450449020603f80e301ca013c0e482d102ce05f40c08107022e046c189803f038e00041158199016e13c4322850d250a171c7b4808b13e6238c30a827b1a0e0ea439890731d01016655583471539013e03a803f0461011e8328dd4808b01fc022403f80ea0f94925857d01c603940e3807f0002185401f830d25a23c2c78b8f39009a06041ad86f3056a17b45bd824b012213cc1d58600807f15f4000861500ea0f9410281c700fe0f6c1e8803f020e24a429880810b8e011c027817f1735013e02c804f05f63202040c0810dca341c027403f807e01d41f2924b038e3ce42f6403f87a203941ed857d0002185403a83e52496038c0e3807f042a083479c804d238600fc8fc819f0442060420c820b14be22ba110c3ad08860ff41d5421581c6039416881c700fe06ac083822103921d3437e88d5236d083603f83a70cb5082e11f827683c70ebc53040d58d0203520ecc1d903c5074638b89f681eb03d40e842098b620b620d9c26509850546131815083434a742624199984e08c206ac2dd01a905c61f88bbf0332203c3fc414d83423ce209cc0a71185032605388d4816f071c92583d4811b1be40298aba80bf0dbc000836c80b72ffc6e6403f814e028445b81c702ca1d24026403986e63814706844d1bdd00462778aaa801f0e3c7938ade80170394005400d9ba630b46e28dc90b0a431a005c03f04b200f40218011001e00340058039002609ec02d811b020e017c5a58683160e090434c808d1f322f9c0ad8ed5238e12441e8843b1219013e02c8ec7009d0236009827b160e1a64341824111aa0d841b3825917821b24019816d011a38d487f8ae7056501666898c311be6379c2978058811b1b240b0853918020fb4046848906e5023606688750191017e021803f11aa00e402d811b007a1b0c36786d506c20964008800f001a002c26e8b4b029a07e402f808d06262354009827b016e191412080ff045613cc2ea863702b50236009827b11aa0d9c18a80b7048203fc158854280bf2354009830b016e03fc2ea863f02b5016e01f88d50072004c13d836106ce0d0401e804300220034005805f0d062c1c1208699011a21d402d81fd0d92014c0668571046206cc1008a270c7e1f449048a1e80b700fc009827b11aa0d9c12c80431f322f9c02d9015110a050a02dc04316ba016c3da408d802600fc46a836106ce00f4021822701de20f40468f9917ce25fa046c03d044e00fc13d8241001e2f047d2820880bf00fc46a8039002609ec1b0836706820964007800d098e1b5436186cf09ba053401e8043001e0034005808d00be19142c7408d844e03bc207405f96ba21d422d808d00be19fa046cb4b0436056c326848d040a310a02fc57d0c2100e6009803f04f608cc46a8259007a010c00581390c2a1e0410d803916ba05c41b88bcf011a0cbc475805f1696056c32680f90f060ecc090417184b20d640e591c302b62d2c3a383e5036605c201cc0430272185401f827b0466235412c803d0016046c083811316960834105830d06b205c476180390d71082e13d820b06e1083613d8ef906e22f3c19788eb110d04e601f827b11aa0d0401e8043001613d42538371179e023419788eb1db207e409c8ec301de1394207420b979e0cbc47581b6841300443da80e506e207f639186bf0c1e07f2042c209010a00fc8338843019e0c0c920898a841300fc0ec80a71dea10dc44888e11f9107fe1a0850e83f3041c08981b6805b00b45bb8c1b004e31620fbc5010a1a18c43ba41f18be6250a0f5c48b06e900be5f1802f07ba30120f1c6550e29077e7278d3104d632220eec0270e55076e368820b1b01075e91f8f57028506be4c689b5134a419443d41a180d601c4448419f8eb2155c90d82050446067c0d08109185a343c6e68dd5005614cc0f187730e8211946e283cb1dda371a0d0c5572436088c3ac81a0833f1d642ab921b044606842ab921b0afa1d6407c8109227e075c0d7819f0c2a00041d041d79b9a372c2268dc483430f94094419588020fb20c7c1cb2175061e0c78187093a0c9428c92bd23b5061e904818713ce06ec4d7418f934e2aac53d92bd1551061e9048a7d13de2b220c1ca4b14b6266c95e8a5c82df2d947b64035806a0774033416d870a13b41f6416b8dc20fca0a2c6ff041904f63bc8bd0825b10441ba403988ca04b2019c65d019a1834307858a805b00cc0168039180d04ee1558aa6824708cc14441219a4230f41048d70823f149428840bb89823b34960869c80db02ec8c1405580aa01b2087c71b0879036e14d8cb908c637b2064c22b05a50206040874c811b0dc45a183748047008c859405980960bec5a789c0809f344c60a82151a29) (ReplayFast.packedGroup 6 0x52604f811502260f6c33f409f8826027c47183130622060408d83db029219e45f38005082e045c02188e30cea05a40b54149813e06040028417078e0f6c07792e30236045c02183130622238c17881711db2104c03f85410cd20f3477a8195029219d40c492c10c32093449c83f5100203fc14b84cd06ea09840fd41898cba238c03f8025041207f4140416b91c61b8414081ff14be2b0c0b54181813e06041e384a707ba0f6c12c88e30826190c0a3cadd028e118c1664181813e0c441e383db07ba0604034865d004a05e41ba8d111bb237846178ac309cd060620984a70929027e253809f07ba04a204fc1810086027c1e64181894e0f74446417f944a270c5138a23054e28b20b8c171082605fc253904b03021e7c0cb4181a09630fa0bfc4a707ba40120bec7010daa23540124175800a044c33a4171808602120b4cbcf06e9059e00588c482cb3f8c3ef8f3a828b02b43b141398dce06b2090c3db07d200841f28c651481008e0978793051d00861ed83e50cda14e409085510c52008c36a82050e02238c1e8841b0042235452f86ee824319b430a80230cda0482011c5390cda238c1f281390ec2304410283db028a008c909414580fe40fc31d815a82730f6c1f280ca825748a464f41218d8e197a08fc5c50e2e176a085ceeb03c904162b288708203070c0ea40f981324cea07ac0051ed903be002850481cb2b0c55640e39e761ff475a81c3043a0864219406f800a071c07a876d00de1ad2070c3611ecd036e002881a81a701ac038814481970a6c06d8dee8127004c03f81db082a024c06585e70be610b2065c57d00263604362865e812715f40098d810d8a197c009857d012636044948c19082a000426d807f040a1c042f385f51dea47e480a91c5052a0ce42ee40b7800a4a6a05ac0050349027e002809e813313640b8408b8b861c7483e4085800a10da040c005040d01de00292a480db37743a58dd680d3001403b40558d1a400c7d2861d054a1eac085404f82661a340bb404d80c201b2022c005038e0622004c83700120a3201fc2f3062d00561b280c8800b011400980450272013c022803f01c603940e38005002a0154009804c80ab06a416885630a2214ea026c015008a0014053803f01c603940e3827b0502059c0658069009900560228013008a001405380550c8a005202ac1c90501001600280450026005613c817d04f5001602280e301ca071c002823f02ca059c46a400581160154040817d02ce0114138803f0002021412c80e301ca071c1ed8319002a046c08380050996045c18c81211312190c166846115b9005607283db01c6071c00a83d90099005601f81c7002a1b9435580f701f219fc1cb408b80aa02040be804504e20004042804f04b2071c96688c10c2a04042538643020a041c1ed83c701de0b3456e844b1866359c7038c771a2e009c5ed4085809e4c2a040c045014e071c0228055050209cc2c984a080ab0114009805480d308fc37280f70a75015602280e321e64aba027c13f009e01141af81c700aa062c36e828080ab029c022404f808a35440228013008a0d7c13c805100021854022813f007e038c07281c700fe090c2e382bf09e203bc4c4825900fe37543da81b10a420482022c03f01c6071c03f8203008a013c0008055027e0144430861500d2020405a86e50c8a0afc07783c304364ad44b388b08103185483982f31ba901a61ad90d080ab011401f820301c603940e38055036e0b4422980b501c600fc101804f00d203940e38055036e0b44000836f011602140be818108a601140a78081013218548398dad1c7e35dc71d8c851a56101426a81ce813301a400084f506dd021683c9002810301a407180e5007e080c0e38055036e0b44027800106de022c27a8f5f1c6620d2034c03f0406071c07180e500aa06dc16884530002013c02290d103d2370c05a82f280ab013c0b390d10282059c0b48001009e00fc0f4805505e61cc471340558282059c0b281690002011412d81de809f045c022803f0406038c07281c70002013c0b4818102ea0b4402a806900a2007c22981e90a760264070406980aa038c072803f0406013c0ba82d121e601140c08a5f02d2000408b811b038e18548398e131bca0ea42d58ed50cf61ae202ac0e301ca00fc101804f02ea0b4487980450302297c0b48001022e071c18883030a0e41cc29d8d211c3e30f435c8d710a5e01244e0404f8002045c022803f0406038c07281c7009e0c44181850700aa0b440fc81c90256078a02ac00100aa02d48398e191a42387c2978731028214ec090405588a60d6c0428524809f046c022803f0406038c07281c7009e06dc1688055016a01a406980051296114c3bb86450a16140c028848f0afe0c643e8405580aa00fc07180e50406071c02781b705a2000408b811b008a020418a90731c32348470f8e130e6214bc1d4908102423a9c249408181c6039401f8203038e013c0db82d100020114028801f06de07a429d809902d5015607180e5007e080c0e3804f036e0b4400080450c2a4b049668f0900a219ec069836f0e09013e0b3812b00a90116040804f008a00040c0889310ae16ec29f82350123128c7b481428117059c0be8181007e071c5d9811f0cf5020620a804f008a06040b3807f0002142c2c8850311364b3428981d6809f)) (q (ReplayFast.packedGroup 6 0x1c6424b898f09f61fec3f5802509462a9424b89a7155600bc030807100d604340d680ab007900be00281c72282038454384df02750096253821b092e2aa44d380950142029402681428033001c39190fc802f129c003801311b6062c33c40078e46005c0128013000e062c36f4007804a00841f2802f02520094010802f07ca00cc0038659019a183430780190e461afc1c28f0f0026005c0008ef5001602ec0cc8052806715f4012c4a7002e00bc00980410066190c032865d004a09641e3814680cb00bc0198128808300cc00b80ca8067005c39180bb00260104337865d004a00cc36f869900a7110401c40338066002c0ba4041802e02ec30684a7164a3da401c402f87ce010401783e925e100be00b8117005d01061ee80530082158408b86bf0026005c07e85fb11ce2d6c0ab80f30a5609a45b991211129014e391818b00a5010600b860d164a0f7401c8f69019500be1ee80ca802f129c00b802f07d2106c0be402f8d7a1b4436a8723005e23fc209816c805f183400b86d10daa165c017804108360722020c021018d00be97880bf04f2001a00bc6bd0e46087c31980170daa13742098c6900d9005e00b841b232600040178ef50daa4a7c306860f002e006438086bd0da21c8c020828124ca00941a4861b04a20192017c4130daa1834307801700321b440008643094e464c224878b0836100c5f2802f0152033c641828113a1033e23381211c1e35a418c8f7a81530b040a9846718f100be5f28cc7197232f4626852d076e01ec136817e802f1b5435e8561002e1c8c1cd40178c1e1af4391821f03121604319863104ae133c2b087db0da21b5430680010d52033c00b80d301ae167412492a118d2104c08281290c7a055c19d8937128a03cc01780a904d2078200bc6bd0e46087c31980010bf21f6c00b40cf8d7a1c8c10f86330002133c3ed8561019e1b54082833b0bf2005e2638afb0932005c26e85ce820b06740d381a9024e113c79c40d38fb6087c2fb82450311005e00b83872412000406985f9038a27741de89e500260d043918882802f0e1c00b92090002034c2fc83230fee1fbc7dc81050d0a1a6409a8a98820b000400b9209070e034c2fc81051f720c8c3fe8eb50682180c00987230dbe073c0a990c11529073e7dc84d706461fec3f384750862137454c4105931a3ee44d240d3802e20ec1789209000207141c387230c6603f410f85bd23c604146d940178002126406980fd002d034e1c385f91fc2278a00bc4970c1e1c8c3198161043e173431980010a2e0f445928025002e044c0058674811b1c0404640838106034a088c34d02210726471827c837b00140de403b800a00ea0dcc4a30371028e00280a280af015c1b487251e0d0236378808c819f033c3174083822e020a0d5c8e30705065e10b84e6828700140d540bd813e30e203bc59b00ed024603a809080470df416482cb0045007600e80bc81232924457408f9442264c57b8a26807b3a5c9334013802600f40478893082a050c20c8091247d050e29e870e811f065c0a188e3082a023c01e85a1083a0f941f383cf0392026c4df89bd0b86024c18289b9069e34a20e4c8e318de31cc63e8c0911a631d20cbc1430002279a0a1c143000227a401e80010286065c31c84970b424cf44f0419791c6024a0a1c41d011e00f420c849709ae3ed463d809b037e238c24b85a1012626ec99e89b681271c94798408f8026266c000801313a2297401e849711c6168404792670ffa209420a83e7079e175c20c84d7186e373c6f788d31bf9023e0098a5d007a129c5398717094629bc24b88e30b42105420c85af0b6a29b493588230fd620bc0478143085e08ec256819714c9023e0098a5d007a129c5398717094629bc24b88e30c0630648578927212e065a01ec0130832105401c8b9b0196439426d8093007a01ac04781988127238c0038093151100c627a812c802f07541e983cf10ee07241e783d3025221dc0e7831107a20f1c321872305d20c641a28b2900be2f6412c816d002e00c445340179ec6005c1e241d587a60f3c43b81cf02520c441e883c70c8607543918319068a2ca402f8bd904b205b421480318d52238c0ec8393006107561e983cf10ee07261e883d3078e190c0e784f50391073e404930f1ded07261b8839f165103a609480bb07d9006e00585c9003603a20dcc1cb061a01d478a410b8b7e3b92059ca5b15c6292a018c0b30062042c7638bf11d9d042e0598d130216367a018c0311be506c66b2806680ff01fc329414d80fe0532047c07f011d00ce03f8032835b01fc1c041ab80fe22ca0d2c07f1121067e03f8b02833301fc48c416180fe05820cbc07f1301062e03f83c081fb01fc07e418980fe199a0c0c07f09fd042e12f810b0e9d02de06880b682ff16143e287c90f9e20641fc8ee7095245a20bbc3a51ede3d420b8c5e50bd203720b7c027090505ae10d82f5150905a63d388128293193c10d41118d1a06b2078c0ad023a05dc3ca82c7106d0386002816e817703bc9718043013e071c0a484371db2044408a8113039606740dc841307b607dc2008417078e150403f80ef01763bd402184370c8603c4003820104b2304c51481690a5203841048345059a2b740b58553089627bc63b8d171646359a0b5ca1314321cf450b41698a8201fc07780bb02fd) (ReplayFast.packedGroup 6 0x1b41ba800700be150402181a3033e056a02fc2590026341c02e806d00be0cc400288f706ea1b54003806b016e43ec544406d812644ba035c4c1160d017601c80131146006c094806b216a193c02e82590436001c096406b969a0f8c2338b4e80bb13d400d88a3029242d201cc26721661d144344037969a11c45a740358026006a019c481033500b600089b48043071c0028126803f287c80c89c28007000c1e380050226000c021811b0042045c33a85410826065404f86150d52185c2f785f1074203bc01a88e30036007c0198027005a383c703844b1c2900b60168d191a2e112c68d4033986a0c8437780ff043d00b6291821708d607842c28df6803f00844718c7d18aa22fc604846b18e9000e0018021022e3b12001c005022e008402e800b0006185428381790c860c4c00f837510122ca2001c11b005a00e400281a3005a238c08d802100d640fc01a805d00162d2c1d4842707fe15ec4e88117020e044c24484bb03f24734001820511e20c6458f815901aa1b24561400381be00cc1a086c9036a000c14c833f045627fc7d68a0880672dd40198159006e3152019c45f1bad00b602e800b006a00b4872913f09ba046c00286150a0e05e4189801f00660dd451d402d8016001408d802d000e13d4033837500d900b6002803511c6006c08d8117005a3bd430a85711d561aa43638fc908062d2c038820514860f12038c0711a2e1134689407183c23b1c2c28de880bb001408981a30236238c1e680e7010a06a4068867500e218542b886270de21be402e86d51f920a0419d834900d901c608980070cba4b04313405d884e185481f92f907fd00d600288e3006a045c640403591c6297c68380211dd209640308107006a1bc437c87010cba044c2cc8eab0dca00b45a78bb70f9a1d0c81f825312f2109c0db829311420c640d8848900e500d60838113006900de7638c72806b238c12c8d0714be1b9414280cd072a0dd2015c3d90f3100a620d923e8037006c61d8029023238440158df300360f7461d402b803630ec014844d016e382200dc0351a3e01846ba807d0962018401a80370462374c68f80c50056386c01484970906193c23d8a891ade086c6ff805d10123a9c9788635003500de0388e11006a386c01b8e1f0c9200a403b8d1f018a01846ba80ef1c1204f4043403780ee01c47088037006a01846ba8029010609640408d06810701dc01a8d1f018a386c235808681030204041822b127e026405d86148133010c00081130799020e2a080bb0c2a2a0418a903f0fa21c9434a8160810303bc3d0830701761f4203bcd1f1be600d40308d75163501c608d8028806f00d40308d75082e01f468f403587b637cc1f28e1107a237fc03880351ba6008403b40358426347a014c029006e386c01a802111b100de01a8df31a3e020c6a98b1a806b331c01b8e1108c600d201bc0831a3e0f6c61d8e1b032e0f246ff40358826385a014c0831876374c01a8e11005208641f28e1a805300d47088cc7010630ec01483d9006e1f343a18eed079e37fa01ac081006a021e1e38dfe806b125c66380831876374c0258d1f2286084c27e8521018a261c01a855d08a2096439d8e0908aa1cb42f9855721d2060423c90ff18d203641fd831f0eae0682041c3dd07ce3844040cdf308ce331a03ecb1b1be500de6f98cc7006e0f9470d8527076d01c60388df280ef119470f407180960bec29a8d1e80d7001c35240678682019a02dc05b00c900ee003803a80cf005c0bc40659b8a0f74616400980fa0734056800880a701240294009826604c400440538b0e01e401380670e561cec39f8785100a054415087b88077004c00b8be703162f62019c5171daa317c20f4025955200cc4d3802513be06ec5558aa30b8602bc38e849f09ae2d9c24c821b0776145c5524033804a277c55484d70066104c1ec8e0c80672a8c4d38aab004a277c55484d702ca014c2c2803b155e0fbc2e181bb015e1c745b3801311de23cc01980950136109c21984dd0a92148c5538ee50d1e10d496740339546269c0198aaa80a700944ef8aa9134e2aac55181bb267900ee55189a7155600944ef8aa909ae05941f781bb0e3a0fdc3fb85c3015e2d9c01d8aa5054e2a9c035805300c901ae01289df154a0a9c55384d7134e2aac55181bb0e3a0fdc3fb87a902ca0fbc1528f8d17be18ac5494065804a277c55484d7134e2aac55181bb0e3a0fdc3fd87eb00762a942568a8701321aa441787e71db2086c8328615010e11cc07183b5188500ee55489a715562a8c01289df0d52135c0dd871d07ee1fec41787e70b8602bc5b383bb0ffe004c4778517094641c4994821b20ca18545fe861d085e11cc742803b020619442d285a319321a1c2b3817680a710bc23f862b02c62a4a026c56d00834aec8a686eb0d4100ee55580951546269c019c0af15521c7401289df09ae0402012c033014e00940198041007601dc0308095080e2aa44d38aab00023ae41b78feb0ea901060008033098e0254554898f134e2abc51587fd1d6a43045514033804a2aa44c78081005e131c2718aaf0e2628ac3fc881f0066131c1a086b70d16137c5534033805e00143018413187100be00280b5084a020c06d40259552263c24b84a70946086c55287190c4613ec3fd882f004a0bc48d18001155d009655484a70436))) (q (q (ReplayFast.packedGroup 6 0x27a4485890f136241149758a9d01f22b42025c011253e0092022c90b121e26c41ac8365153a03e44f4401180161c841c3800314ba26c40088ad1203227a47f781c7000a0d0402c80a3027e3f344308045012a02ac26381008023012c10d800b0e420e1c4d881c300062974009804f068201443fb87fd10063c6c75a87c1257e0e4451482f10022027453f80ad1d5e13e404a806100de474c02a8f3907ca08b40f3812304fd01565a18f6680a3086c24f8322809f086c24f92088097002c02592092092125c26384d500762b42025c3870682005c568835300b201444f44047802e014418981e9159606f201bc2f1252100d680d81bd13b5003e26f8141001e0632010c00703d9003e25f80ef084d002e03289af006a00940e08ac900160bc4023804b12ea027453e85c5004201d401b8341001e27bc3db85651e3641a411740378436002c4ba8ac905e202742518abd0c4603dc03a80f513ce125c53e802504b226bc01b85650c96013c28c91611bc9013e05685c503821c7c1bb86a9045a079c41b924700c61e3c3c98f1b0f221f9c3a987b7024a3abc7938583004e054c0ac8ecf08ed00de5648a7d0b8a009438f89af0026047c0c38823104220bc78d8651106e180c0f38abb17c1008601a800b009625d407b82f100422b24023809d14fa171410d89af004a070403a872f111a47e40f381f3106e3c6c3db88211e4e047c1a08afb0a32159401b8035004a26bc53e8ac90b8a20dc3c987531d5e02543f08ab3097a0fbc47e83bb23d60fb41dc88c48097011c4d78035004a0704564871f00960e3c3df87e100160bc456489af0afa01d40354047935e00d401281c115921c7c0058a2705f2012c1c787bf0ea6011c10c805e808f00d401289af03822b2438f800b144e0be4025838f0f7a2094023404b8682005c28c8051147d011e63085da806b011c01a8ab2808f26bc0dd801513cd00d64d780af1592170c1c3800b05e2004c01a8a9b06f2011c1028d5113ce4b0c0998acd139a1c44346804b1516418453e801b0b4a013c05881e700a9013e178861d02aa20842ed86470a8e0bf40b4856e80971a34099837900960b2c162812f2359012e3468379023a013c3d782c317bd011e54d83791592170c00582f1144e4b0c0238acd0d1a13d410d84eb157a072c8e1403586b2002c17890d08017002c034830d159226bc012871f006a10f40578ab2806b2b2403489af004a0c5c3df87e10e3e0814481890715661c2c3d28fe30096009c03d80350e5601a400580eb060e2a2a01ac9af120e240c5648003004a00d452d8a7d15661c7c3d283170f7e1f847f1807b004e1c2c02580af012a07041bb800b025e01b44f38733035604dc54d406d8006296c01a8a7d135e2b240128013029e46f43548bce806b00d44d78ac9004a0c5c3de88250f6e1ea478d87bf0ea6000c03482051206241c2e284f9212a0f5c41b8eaf0a46152c0294009906e012403c8027001101a60018a2714b601a456489af00160c4418192eb04362a2c56687170ada0dec3c6862514fa41145598a9b0b861a340b94069959226bc01283170f7e1f8403489af1592009438f806d0f4a2aca036c9af1592289c01283170f7632840e0807300162b242b6821104360c2c28b80771515011e0018ac9144e13d410d856d07d20f745b0400b80da002c0c7804700d9002e018800b02522b24513838d0946086c55e87170ada2c9c419882500f901b6018800b0252125c56489af004a0c5c0368a2709d20e3410d407785aa2af2036c03100161d1c094400b810201dc012806d043600140188c2d156608144d78ac9062e1efc3f0871713ce240c48380af0e163f8c0878787009601ec0ee8a5b0186002c0734081935e2b2403b8025062e1ef4412806d0436289c03ecb57156501de03680478006296c9618acd0c2a011a036c9af000a279c0dd8ac900da159427a802500e713dc559406d80da01c627a802480db00c456489af062e1efc3f0806b894e03a4034c3bb11fa2aca032c00314b5017e10e8ab280bb00c4616404f8376013a02dc4a700d2071c00280bc80870d9c00b4037829a3d9a019d1ef0f39008e2e280ad06fa008c078403180c20f9c02d80651b9a113405b8dca8053190c00b839f253e086a001c0290066004c5a68003116200dc23784130551000e0188615002600a40018033169a010c36a82a908da0f645a74031806200a620b80330052105c0018033083610b4251841b00860174137840703e101760098417158a00cc00d812b08da106c452400380ba000a021c0430026297c02ec4170066106c06540438066004c0448da914be006c12c84170086000449b841b07ca0394134892d1a25010e0098a5f0836004c52f8417146200ce00280330026096452f86711b5100ce12c8033000a1472019c01300060f9400181190212045468386e50236228c018801b04b242d410d864b238622c489f8eab07b200ca01cc30f045d00c6253800384b200e402e80130062000c0218b4e8007000c035405d84b2000c01c801300ba2d3c02f806b916242cc10d86491dd211a45a683cb01de4cc40ad405f8026000427a8723082607aa02ec0130087000c45884652165000e00180398026297a001c03904b2004c021800300ba00c401c80130086000c30a805d969a1b5423182a88087096401c805d000a) (ReplayFast.packedGroup 6 0x2400a80391385002600885c51e3620dc0248f350b0e074c3d4802700060034393800b0e3a274445c8a6113f60c3c3c48009073a058c1a080b8801b005c0218190800f002c26b800d0436001c27a800b037e0044797814f0006009482490190682005c24e891f123618b411c4007801606fc00884d71e5e200c3e0800700623bf4012400785e2002c0df801109ae3cbc40187c10036001c0188025008200ca022c23304f10106012800d0436002c26b814f00262fdc1a08067005308f4014403397ae26d2018c00d004313d410d4007801a086c00581bf0022135c79787f70fde000c00980170e46129c0038021029600c4021835d14b2295c41f8a508063003410d80170682002c0df801109ae3cbc40187c1213a009200dc00d0436002c0df801109ae3cbc40187c10006292c00d8043002e009400fc3412139006e541800b1342003410d901700e1003600581bf0022135c79788030f820114012909d0682127c7dc90190062007c020800d05e2006c3fe88250fee3c6c0a7801304f208cc02680330b8a0f5c1458565209d00ce13c82f114ee29e41218033024247f490181f3034a17ac7b3403395761b845a0901509ba104c0b38032809b004400589b5009e0c92022c031003e010400682f10016127c0df801109ae3cbc3fc881f0fee3c6c0a792c3008a013c0268a82809f17140a292bd20ae20da018c01f00820034178801b001606fc00884d71e5e1fe440f804f004a4b0c018404f8082007c00682f1013a002c24f8643002648247dc816b068208f2022c00b093e190c9618045035d01360888a79008b0d649684031a0c2411454881111509007e00581bf0022135c79787fd104a007c4c98b571351007e005801109ae011424f801f006215ac3059262808b159c2e08e8c803f002c0df801109ae3cbc0068041008a227444c87f9103e053c0018111003e28741ac90450c5a2842018c00b037e004426b8f2f001a0104022889d1132127c3fe88251d6a1fdc3f787dd000601349318031009e16b440b872d0f9e28840df808b11fa0874860867721d6014409a404f811e0042018c00b00221c742df80310bb1013626b86050c963f3c0858e8c808b0bc4005849f10061f043fe88250022000c95f856d1472111401292630b8216fc30486050c16011477292c312350116961891e8083003400d800b093e06fc00884d71e5e1ff4412814f0006266c45c88b5149e01044fd856d1472111493185c10b7e182458b4041840a000c178800b002600ac83081ef004a15542d98be101f6482438083410546023403f822c8057000c45a88b91336002c0088f2f0fee1ea478d8183149602cc2b3856b0b8a3cd4606802b0289003600d800b093e06fc00884d71e5e200c3e087f70f523c6c001800d133622e445a8a4f062e00940258205060241840c18a4b016601742b3856b0b8a3cd4606802b80a620da006c01b0016127c0df801109ae3cbc3fe88250ff620bc022800d0056268c1bf80c1132500ae022800d06ce002c00881bf0036127c020856d00562b6c50d402b8022002c24f81bf008215ac2b3856d008a003435484d71e5e1ff441287fb105e1c74001837f1132227401586031d821bac30f85d91dca00c62c2808b144100ae1bf8725001606fc00884d71e5e1fdc3f7801313d607b450e8a250326465c511842f0e6900360058011037e011400d849f0c86135c00180130c2a013402085650ada013c5488a2d060200c40158dcf08060032027c0110016127c0df804d008215b4022801b09ae3cbc3fc881f0ff620bc5b781390682013c50d81b91115013e18190d0809b002c0df8045003626d44d18609060600c48ff81cb238626aa022c00b093e0114012404b8022000c005899b009a27ea022c8a90015006e312800b093e06fc00884d71e5e1fe43ae87fb105e1fac38e80450036013c02a8827129e0bc430492c321a20d041ac8aa10266057422e84ad00950156027856500aa0bc48c6405580b200442b58567001606fc26b8f2f0ff620bc24f80550c4a0dec3fe88250fee1f74650871d0006438c0c289b5123e246c3028ab90b86022c47e80dd0b123b943b4876721be1ce43e987d5216e0b5407683be80b3004400d80450016127c0df84d71e5e1fec417801306ce4b0c17881850c061b8420d8332809f006c0228011001606fc26b8f2f0ff620bc24f805525d6013a02ac62505ee0152027c01b008a002c0df801109ae3cbc3fc881f145a04440279045143901562b686568037002c0df801109ae3cbc3fd882f093e011402c801300aa006a02cc6250c86002c008871d0006209c4a782f1012641ca02ac003116a22e44cd862506f6002c24f81bf0022135c79787fd1d6a1fdc3ee87fb0fce1c742b3856b0ba603742c18a55015e430410e809700a21cdc0b886870bc2431c23940518b061a2c3478ee4809f189400581bf0022135c79787f9103e000c5b7811105ee264c50e8a11113222741ac862c809706e456040458016127c01282f5115100460018a5d00160044012804b06ce0114568404b80220094968800b002200940018a5d136228a40278a7f00a22b449488303151a012c9378ab48097002c0018a5d00220094025821b002a27a43c987ff09650146005800314ba0044012804f14fe00544f48013177e1fdc78d827904660ab455a404f802a)) (q (ReplayFast.packedGroup 4 0x48241d8869906820bc400c8b691366086c17c834505ea00d2007c00b002200940098001136a096c05392090682003c1f7808b1571003600584d5000e000c4e8800114c1002600380030016002426384c9001a007401189d100ae2962011c77b0d3200044f2401d801a002c00484d5000e000c4f68a61002f08dc12d400d8016002426a80070022000c012800d002e127c10d801b00b6274200dc00b093e086c24b84d5098e001c01d89ed014e00bc4f64017815a07142e28323007a4aec606801d0fee009c2918f1b03663cd2006c02d1319002600885c5000e002c0098009004a071442390491ab63cbc1a087f71e36003400b801b008a0a2a00dc56503ce083c4c992cb05e208b200bcf2f0fee3c6c3ff85c51fa2356c38e8ae3028a410c79a8837004e1e2418d831d02f6008c32382ff1d7e2eba006c00b002200940e28f2f0fee3c6c2e282831fa2356c291884705e2000c4cd82f30166051441b816f009d0026141800b0022000c004821b093e45243fe882503a200344cd81c30055003600880090436002c24f91490ffa20940e887f71e36001c0098015131a270c79a8233009e09e4178834106ce24ac4f64009800e000c004899b002a2632004c0110b8a002c38e81c31e762b8c0a290430fee44dc7e880611e361594291883703ce) (q (ReplayFast.packedGroup 3 0x2c002834117ee00941b4815f06b629848398f9d14a1001600292d100490016005800d0022000c004899b1e76200c3e0800713a20e1c18b8005008e086a002c643000a071c0484009801a002c008800f004a071479788030f82007c0648007001e0094005800d002226345fb8341001227640e28f2f10061f0418b8015002600a200ac2f104360be417a89c3013a276a007c009000e00440058015131a27640e1904513ba13d4975821b13da18243468f4506824344178830323b10036003800b098e1354264800d001e008c00b89ec801f003400d800b099213542638009000e00440098025001e26344ec89ed13ca) (ReplayFast.packedGroup 2 0x110006002c006800913363cec40187c1000a000401f80248003000c004800513f6002c4cd81c30022000427a821b093e15b4931804b006e41ca000c0030012002c4cd800713a20d04000835b14c2294434687650041001600180091336001c4e8800d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29266 : (runProg 6 (evenMask 217) (s29266,get4 s29266 0) p29266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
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
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h76 h82 h88 h90 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29266 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z967,Z5197,Z967,Z967⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6700,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2961,(R (R Z7541 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z221 65),Z4138,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5429 u26 26) u90 90),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2210,(R (R Z6958 u24 24) u88 88),Z2210,Z2210⟩,⟨Z3122,Z7845,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4404 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1425,Z6014,Z1425,Z1425⟩,⟨(R u113 Z2525 113),(R Z7186 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3257 127)⟩,⟨⟨Z716,(R Z4720 u112 112),Z716,Z716⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6354 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2700,Z7350,Z2700,Z2700⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,(R (R (R Z5227 u26 26) u90 90) u103 103),Z1005,Z1005⟩,⟨(R u102 Z1968 102),(R (R Z6765 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z3023 63),Z7592,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u102 Z282 102),Z4202,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1180 u88 88),(R (R Z5531 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u100 Z2276 100),(R Z7042 u82 82),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u76 Z611 76),(R (R Z4420 u26 26) u90 90),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1465,Z6088,Z1465,Z1465⟩,⟨Z2541,(R (R (R Z7214 u24 24) u82 82) u88 88),Z2541,Z2541⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4799 u26 26) u72 72) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1657 u88 88),(R (R Z6390 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2753,(R (R Z7405 u24 24) u88 88),Z2753,Z2753⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1053,Z5301,Z1053,Z1053⟩,⟨(R Z2130 u106 106),Z6836,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3068,Z7692,Z3068,Z3068⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4266,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1343,(R (R Z5576 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2344,(R (R Z7090 u24 24) u88 88),Z2344,Z2344⟩,Z3212⟩,⟨⟨(R u79 Z648 79),(R Z4500 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,(R Z6172 u82 82),Z1500,Z1500⟩,⟨(R u113 Z2575 113),(R Z7256 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3357⟩,⟨⟨(R u15 Z766 15),Z5057,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1799 100),Z6512,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2811 63),(R (R Z7497 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3619⟩⟩,⟨⟨⟨Z141,(R Z3984 u72 72),Z141,Z141⟩,⟨Z1084,(R (R Z5339 u26 26) u90 90),Z1084,Z1084⟩,⟨(R u42 Z2148 42),(R Z6915 u82 82),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3106,Z7758,Z3106,Z3106⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4352,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1381,Z5954,Z1381,Z1381⟩,⟨Z2384,Z7160,Z2384,Z2384⟩,Z3228⟩,⟨⟨Z696,(R Z4642 u103 103),Z696,Z696⟩,⟨Z1535,(R (R Z6240 u24 24) u88 88),Z1535,Z1535⟩,⟨(R u113 Z2636 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3456⟩,⟨⟨Z887,(R (R (R Z5107 u26 26) u90 90) u103 103),Z887,Z887⟩,⟨(R u100 Z1859 100),Z6612,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2917 49),(R (R Z7519 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,(R Z5204 u112 112),Z973,Z973⟩,⟨(R u102 Z1955 102),(R (R Z6717 u24 24) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u42 Z2977 42),(R (R Z7555 u24 24) u88 88),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4158 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1150 u24 24),(R (R Z5515 u26 26) u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2229,Z6988,Z2229,Z2229⟩,(R u63 Z3126 63)⟩,⟨⟨(R u76 Z595 76),(R (R (R Z4408 u26 26) u90 90) u112 112),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1429,(R Z6036 u82 82),Z1429,Z1429⟩,⟨(R u113 Z2529 113),(R Z7197 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3261 127)⟩,⟨⟨Z720,(R Z4751 u72 72),Z720,Z720⟩,⟨(R Z1627 u24 24),(R (R Z6362 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2717 49),Z7359,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R (R Z5232 u26 26) u90 90) u120 120),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1989,Z6776,Z1989,Z1989⟩,⟨(R u63 Z3031 63),Z7640,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z294 u72 72),Z4234,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1254,(R (R (R Z5538 u26 26) u90 90) u112 112),Z1254,Z1254⟩,⟨Z2295,(R Z7049 u82 82),Z2295,Z2295⟩,Z3177⟩,⟨⟨(R u76 Z615 76),(R Z4440 u103 103),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1478,Z6108,Z1478,Z1478⟩,⟨(R u49 Z2545 49),(R Z7235 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z4818 u26 26) u72 72) u90 90) u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6398 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2768,(R (R Z7409 u24 24) u88 88),Z2768,Z2768⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1064,Z5312,Z1064,Z1064⟩,⟨Z2135,Z6878,Z2135,Z2135⟩,⟨Z3085,Z7724,Z3085,Z3085⟩⟩,⟨⟨(R u1 Z426 1),Z4296,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1350,(R (R (R (R Z5581 u26 26) u90 90) u112 112) u120 120),Z1350,Z1350⟩,⟨(R u42 Z2349 42),(R (R Z7094 u24 24) u88 88),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3216⟩,⟨⟨(R u79 Z659 79),(R Z4522 u103 103),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1508,(R (R (R Z6180 u24 24) u82 82) u88 88),Z1508,Z1508⟩,⟨(R u49 Z2597 49),(R Z7282 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3375⟩,⟨⟨(R u79 Z787 79),Z5067,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1846 100),Z6540,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u63 Z2824 63),(R (R Z7504 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3635⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R (R Z3996 u26 26) u72 72) u90 90),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1094,Z5367,Z1094,Z1094⟩,⟨(R u42 Z2152 42),Z6935,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3110,Z7765,Z3110,Z3110⟩⟩,⟨⟨Z512,(R (R Z4372 u26 26) u90 90),Z512,Z512⟩,⟨Z1389,Z5968,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7165,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3238 63)⟩,⟨⟨Z704,Z4676,Z704,Z704⟩,⟨Z1542,Z6272,Z1542,Z1542⟩,⟨Z2654,(R (R Z7315 u24 24) u88 88),Z2654,Z2654⟩,Z3467⟩,⟨⟨Z922,(R (R (R Z5112 u26 26) u90 90) u120 120),Z922,Z922⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6656,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2929 49),(R (R Z7523 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,(R (R Z5208 u26 26) u90 90),Z980,Z980⟩,⟨(R u102 Z1959 102),Z6742,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z3012 u106 106),(R (R Z7559 u24 24) u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4180 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1155,(R (R Z5520 u26 26) u90 90),Z1155,Z1155⟩,⟨Z2238,Z7026,Z2238,Z2238⟩,(R u63 Z3137 63)⟩,⟨⟨(R u76 Z602 76),(R (R (R Z4412 u26 26) u90 90) u120 120),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u76 Z1439 76),(R (R Z6046 u24 24) u88 88),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2533 113),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z726 15),(R Z4768 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1631 u24 24),(R (R Z6370 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2732 113),Z7385,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5247,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u42 Z2084 42),(R (R Z6796 u24 24) u88 88),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3049 127),Z7673,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4250,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,(R (R (R Z5561 u26 26) u90 90) u103 103),Z1274,Z1274⟩,⟨Z2317,(R (R Z7068 u24 24) u88 88),Z2317,Z2317⟩,Z3196⟩,⟨⟨(R u15 Z619 15),Z4452,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1482,Z6118,Z1482,Z1482⟩,⟨(R u49 Z2549 49),(R Z7244 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3320⟩,⟨⟨(R u79 Z752 79),(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6448,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2788,Z7440,Z2788,Z2788⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3902,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1071,(R (R Z5328 u26 26) u90 90),Z1071,Z1071⟩,⟨(R u42 Z2140 42),Z6897,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3092,Z7729,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z441 65),Z4306,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1357,(R (R (R Z5585 u26 26) u90 90) u120 120),Z1357,Z1357⟩,⟨(R u42 Z2355 42),Z7123,(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3220⟩,⟨⟨Z683,Z4546,Z683,Z683⟩,⟨Z1515,(R Z6200 u82 82),Z1515,Z1515⟩,⟨(R u113 Z2621 113),(R Z7286 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5074 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6556,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7509 u24 24) u88 88),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z4020 u72 72) u103 103),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1111,Z5407,Z1111,Z1111⟩,⟨(R u42 Z2156 42),(R (R Z6948 u24 24) u88 88),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3114,Z7807,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4378 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1394,Z5982,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3249 127)⟩,⟨⟨Z708,Z4692,Z708,Z708⟩,⟨(R Z1549 u90 90),(R (R Z6294 u24 24) u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u100 Z2681 100),(R (R Z7319 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3493⟩,⟨⟨Z949,(R Z5144 u112 112),Z949,Z949⟩,⟨Z1885,Z6669,Z1885,Z1885⟩,⟨(R u113 Z2943 113),(R (R Z7528 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z990,(R Z5218 u112 112),Z990,Z990⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6753 u82 82),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7563 u24 24) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z259,(R (R Z4197 u26 26) u90 90),Z259,Z259⟩,⟨Z1174,(R (R Z5527 u26 26) u90 90),Z1174,Z1174⟩,⟨(R u42 Z2243 42),Z7030,(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u76 Z606 76),(R (R Z4416 u26 26) u90 90),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1452,Z6068,Z1452,Z1452⟩,⟨(R u113 Z2537 113),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z732 15),(R Z4782 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1653 u88 88),(R (R Z6382 u24 24) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2743 113),Z7393,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,(R (R Z5288 u103 103) u112 112),Z1046,Z1046⟩,⟨Z2099,(R (R Z6803 u24 24) u88 88),Z2099,Z2099⟩,⟨(R u127 Z3057 127),Z7681,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4259 u26 26) u90 90),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1285 u90 90),(R (R (R Z5565 u26 26) u90 90) u103 103),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2328,(R (R Z7085 u24 24) u88 88),Z2328,Z2328⟩,Z3201⟩,⟨⟨(R u15 Z634 15),Z4470,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1495,Z6152,Z1495,Z1495⟩,⟨(R u113 Z2569 113),(R Z7251 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3328⟩,⟨⟨Z758,(R (R Z4855 u72 72) u112 112),Z758,Z758⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6472,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u102 Z2799 102),(R (R Z7489 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3950,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1076,(R (R Z5335 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u42 Z2144 42),(R Z6907 u82 82),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3099,Z7754,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z450 65),Z4320,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,Z5856,Z1370,Z1370⟩,⟨Z2364,Z7135,Z2364,Z2364⟩,Z3224⟩,⟨⟨Z691,(R Z4632 u103 103),Z691,Z691⟩,⟨Z1528,(R Z6220 u82 82),Z1528,Z1528⟩,⟨(R u113 Z2632 113),Z7296,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3418⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5088 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6584,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7513 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4122,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5419 u26 26) u90 90),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2189,(R (R Z6954 u24 24) u88 88),Z2189,Z2189⟩,⟨Z3118,Z7836,Z3118,Z3118⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z4392 u26 26) u90 90) u103 103),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1412,Z5996,Z1412,Z1412⟩,⟨(R Z2478 u40 40),(R Z7178 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3253 127)⟩,⟨⟨Z712,(R Z4700 u120 120),Z712,Z712⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6342,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2688,Z7343,Z2688,Z2688⟩,Z3500⟩,⟨⟨Z963,Z5193,Z963,Z963⟩,⟨(R Z1896 u38 38),Z6682,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2953 113),(R (R Z7533 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R Z5200 u103 103),Z969,Z969⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6710,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2965,(R (R Z7552 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z225 65),Z4140,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1129,(R (R Z5430 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2212,Z6977,Z2212,Z2212⟩,⟨Z3123,Z7846,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4405 u26 26) u90 90) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u76 Z1426 76),Z6016,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2526 113),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3258 127)⟩,⟨⟨Z717,(R Z4724 u120 120),Z717,Z717⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6356 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2705 49),Z7351,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1006,(R (R Z5229 u26 26) u90 90),Z1006,Z1006⟩,⟨(R u102 Z1969 102),Z6767,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z3024 63),Z7629,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z290,Z4206,Z290,Z290⟩,⟨Z1181,(R (R (R Z5534 u26 26) u90 90) u103 103),Z1181,Z1181⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z7043 u82 82),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u76 Z612 76),Z4422,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1470,Z6094,Z1470,Z1470⟩,⟨(R u49 Z2542 49),(R Z7216 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4813 u26 26) u72 72) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1659,(R (R Z6392 u24 24) u88 88),Z1659,Z1659⟩,⟨Z2755,(R (R Z7406 u24 24) u88 88),Z2755,Z2755⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1057,(R (R Z5307 u112 112) u120 120),Z1057,Z1057⟩,⟨(R Z2131 u106 106),Z6842,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,Z7693,Z3071,Z3071⟩⟩,⟨⟨Z406,Z4270,Z406,Z406⟩,⟨Z1344,(R (R (R Z5577 u26 26) u90 90) u112 112),Z1344,Z1344⟩,⟨Z2345,(R (R Z7091 u24 24) u88 88),Z2345,Z2345⟩,Z3213⟩,⟨⟨(R u79 Z656 79),(R Z4502 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1502,(R Z6176 u82 82),Z1502,Z1502⟩,⟨(R Z2593 u82 82),(R Z7267 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3359⟩,⟨⟨(R u15 Z767 15),(R (R Z5059 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1800 100),Z6520,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2814 63),(R (R Z7501 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z3986 u72 72),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1085,Z5340,Z1085,Z1085⟩,⟨(R u42 Z2149 42),Z6917,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3107,Z7759,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z486 76),(R Z4356 u112 112),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1382,Z5956,Z1382,Z1382⟩,⟨(R u102 Z2394 102),Z7161,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3229⟩,⟨⟨Z697,(R Z4644 u103 103),Z697,Z697⟩,⟨Z1536,Z6248,Z1536,Z1536⟩,⟨Z2645,(R (R Z7310 u24 24) u88 88),Z2645,Z2645⟩,Z3458⟩,⟨⟨(R Z888 u26 26),(R (R Z5109 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u100 Z1860 100),Z6616,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2921 49),(R (R Z7520 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z974,(R Z5205 u120 120),Z974,Z974⟩,⟨(R u102 Z1956 102),Z6721,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u42 Z2979 42),(R (R Z7556 u24 24) u88 88),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u65 Z233 65),Z4170,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1151 u24 24),(R (R (R Z5517 u26 26) u90 90) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2231,Z6990,Z2231,Z2231⟩,(R u63 Z3127 63)⟩,⟨⟨(R u76 Z599 76),(R (R (R Z4409 u26 26) u90 90) u120 120),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1430 76),Z6040,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2530 113),(R Z7198 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3263 127)⟩,⟨⟨Z721,(R Z4752 u72 72),Z721,Z721⟩,⟨(R Z1628 u24 24),(R (R Z6364 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2719 49),Z7360,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3832,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5233 u26 26) u90 90),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2001 u40 40),Z6778,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3036 63),Z7642,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z300,(R Z4240 u112 112),Z300,Z300⟩,⟨(R Z1259 u26 26),(R (R (R Z5539 u26 26) u90 90) u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2300,(R Z7052 u82 82),Z2300,Z2300⟩,Z3185⟩,⟨⟨(R u76 Z616 76),Z4446,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1479,Z6110,Z1479,Z1479⟩,⟨(R u49 Z2546 49),(R Z7237 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3317⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4820 u26 26) u72 72) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6404,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2776 u38 38),(R (R Z7410 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1065,(R (R Z5313 u26 26) u90 90),Z1065,Z1065⟩,⟨(R u42 Z2137 42),(R Z6884 u82 82),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3086,Z7725,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z434 65),(R Z4298 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1351,(R (R (R Z5582 u26 26) u90 90) u112 112),Z1351,Z1351⟩,⟨Z2351,Z7108,Z2351,Z2351⟩,Z3217⟩,⟨⟨(R u79 Z660 79),Z4530,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1509,(R Z6186 u82 82),Z1509,Z1509⟩,⟨(R u49 Z2598 49),(R Z7283 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3378⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5069 u112 112),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u100 Z1847 100),Z6548,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2826 63),(R (R Z7506 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3639⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4000 u72 72),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1095,(R Z5369 u112 112),Z1095,Z1095⟩,⟨(R u42 Z2153 42),Z6941,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3111,Z7767,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4374 u26 26) u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1390,Z5970,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7166,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3241 63)⟩,⟨⟨Z705,(R Z4680 u112 112),Z705,Z705⟩,⟨Z1546,Z6276,Z1546,Z1546⟩,⟨Z2658,(R (R Z7316 u24 24) u88 88),Z2658,Z2658⟩,Z3488⟩,⟨⟨Z940,(R (R Z5113 u26 26) u90 90),Z940,Z940⟩,⟨(R u100 Z1864 100),Z6660,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2930 49),(R (R Z7525 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3797,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z984,Z5211,Z984,Z984⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6748 u82 82),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z3013 u90 90),(R (R Z7560 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z244,Z4186,Z244,Z244⟩,⟨Z1167,(R (R Z5521 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2240,Z7027,Z2240,Z2240⟩,(R u63 Z3140 63)⟩,⟨⟨(R u76 Z603 76),(R (R Z4413 u26 26) u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u76 Z1440 76),(R (R Z6048 u24 24) u88 88),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u113 Z2534 113),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4770 u26 26) u72 72) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1644,(R (R Z6372 u24 24) u88 88),Z1644,Z1644⟩,⟨(R u113 Z2733 113),Z7389,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R Z5264 u112 112),Z1023,Z1023⟩,⟨(R u42 Z2086 42),(R (R Z6800 u24 24) u88 88),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z3050 127),Z7678,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4252,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1280,(R (R (R (R Z5562 u26 26) u90 90) u103 103) u112 112),Z1280,Z1280⟩,⟨Z2318,(R (R Z7082 u24 24) u88 88),Z2318,Z2318⟩,Z3197⟩,⟨⟨(R u15 Z621 15),(R Z4456 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1483,Z6132,Z1483,Z1483⟩,⟨(R u49 Z2550 49),(R Z7245 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3321⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6454,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2789 102),Z7442,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3907,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1072,(R (R Z5329 u26 26) u90 90),Z1072,Z1072⟩,⟨(R u42 Z2141 42),(R Z6901 u82 82),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3093,Z7731,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z446 65),Z4310,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1361,(R (R Z5586 u26 26) u90 90),Z1361,Z1361⟩,⟨Z2358,Z7131,Z2358,Z2358⟩,Z3221⟩,⟨⟨Z688,Z4550,Z688,Z688⟩,⟨Z1516,(R Z6204 u82 82),Z1516,Z1516⟩,⟨(R u113 Z2622 113),(R Z7287 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3397⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5077,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6564,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2860,(R (R Z7510 u24 24) u88 88),Z2860,Z2860⟩,Z3649⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4028 u72 72),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1112,(R Z5413 u112 112),Z1112,Z1112⟩,⟨(R u42 Z2157 42),(R (R Z6949 u24 24) u88 88),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z3115,Z7833,Z3115,Z3115⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4379 u26 26) u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1399,Z5990,Z1399,Z1399⟩,⟨(R Z2475 u40 40),(R Z7175 u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u127 Z3250 127)⟩,⟨⟨Z709,(R Z4694 u112 112),Z709,Z709⟩,⟨Z1550,Z6312,Z1550,Z1550⟩,⟨Z2682,Z7338,Z2682,Z2682⟩,Z3495⟩,⟨⟨Z951,(R Z5183 u112 112),Z951,Z951⟩,⟨Z1886,Z6670,Z1886,Z1886⟩,⟨(R u113 Z2946 113),(R (R Z7529 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3816,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z991 u24 24),(R (R Z5222 u26 26) u90 90),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6754 u82 82),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7564 u24 24) u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z261,(R (R Z4198 u26 26) u90 90),Z261,Z261⟩,⟨(R Z1176 u88 88),(R (R (R Z5528 u26 26) u90 90) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u42 Z2245 42),Z7033,(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u76 Z607 76),(R (R Z4417 u26 26) u90 90),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1455,Z6072,Z1455,Z1455⟩,⟨(R u113 Z2538 113),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4785 u26 26) u72 72) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1654 u88 88),(R (R Z6384 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2744 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1048,Z5298,Z1048,Z1048⟩,⟨Z2121,(R (R Z6804 u24 24) u88 88),Z2121,Z2121⟩,⟨(R u127 Z3061 127),Z7684,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4260 u26 26) u90 90),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1286 u90 90),(R (R Z5572 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2339,(R (R Z7086 u24 24) u88 88),Z2339,Z2339⟩,Z3208⟩,⟨⟨(R u79 Z645 79),(R Z4482 u103 103),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1496,Z6162,Z1496,Z1496⟩,⟨(R u113 Z2570 113),(R Z7252 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3351⟩,⟨⟨(R u15 Z760 15),(R (R Z4856 u72 72) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,Z6476,Z1765,Z1765⟩,⟨(R Z2801 u120 120),(R (R Z7490 u24 24) u88 88),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3978 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1081,(R (R (R Z5336 u26 26) u90 90) u112 112),Z1081,Z1081⟩,⟨(R u42 Z2145 42),(R Z6912 u82 82),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3100,Z7755,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z452 65),Z4324,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,(R Z5859 u112 112),Z1371,Z1371⟩,⟨(R u42 Z2367 42),Z7136,(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3225⟩,⟨⟨Z692,(R (R Z4636 u103 103) u112 112),Z692,Z692⟩,⟨Z1529,(R Z6228 u82 82),Z1529,Z1529⟩,⟨(R u113 Z2633 113),Z7304,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3451⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5102 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6588,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7516 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4126,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5420 u26 26) u90 90),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2191,(R (R Z6955 u24 24) u88 88),Z2191,Z2191⟩,⟨Z3119,Z7839,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4400 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1415 u12 12) u26 26),Z6000,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R Z2479 u40 40),(R Z7183 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u127 Z3254 127)⟩,⟨⟨Z713,Z4708,Z713,Z713⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6344,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2689 100),Z7345,(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3501⟩,⟨⟨Z964,(R (R Z5194 u26 26) u90 90),Z964,Z964⟩,⟨(R u102 Z1905 102),Z6684,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2955 113),(R (R Z7534 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3765,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z970,Z5202,Z970,Z970⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6713,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u42 Z2968 42),(R (R Z7553 u24 24) u88 88),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u65 Z226 65),Z4142,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1141,(R (R Z5509 u26 26) u90 90),Z1141,Z1141⟩,⟨Z2218,Z6981,Z2218,Z2218⟩,⟨Z3124,Z7848,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z4406 u26 26) u90 90) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1427,Z6022,Z1427,Z1427⟩,⟨(R u113 Z2527 113),(R Z7189 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3259 127)⟩,⟨⟨Z718,(R Z4728 u120 120),Z718,Z718⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6358 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2706 49),Z7353,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3517⟩⟩,⟨⟨⟨Z35,Z3829,Z35,Z35⟩,⟨Z1016,(R (R Z5230 u26 26) u90 90),Z1016,Z1016⟩,⟨(R u102 Z1970 102),Z6768,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z3025 63),Z7638,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 Z291 102),Z4210,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1235,(R (R Z5536 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u76 Z2278 76),(R Z7047 u82 82),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u76 Z613 76),Z4426,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1471,Z6096,Z1471,Z1471⟩,⟨(R u49 Z2543 49),(R Z7222 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4814 u26 26) u72 72) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6394 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2764,(R (R Z7407 u24 24) u88 88),Z2764,Z2764⟩,Z3582⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3880,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1058,(R Z5308 u112 112),Z1058,Z1058⟩,⟨(R Z2133 u106 106),Z6847,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3079,Z7696,Z3079,Z3079⟩⟩,⟨⟨(R u1 Z414 1),(R Z4282 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1345,(R (R Z5579 u26 26) u90 90),Z1345,Z1345⟩,⟨Z2347,(R (R Z7092 u24 24) u88 88),Z2347,Z2347⟩,Z3214⟩,⟨⟨(R u79 Z657 79),(R Z4504 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1503,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1503,Z1503⟩,⟨Z2594,(R Z7278 u82 82),Z2594,Z2594⟩,Z3372⟩,⟨⟨(R u15 Z768 15),Z5060,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1817 u103 103),Z6534,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z2815 63),(R (R Z7502 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3632⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3992 u72 72),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1086,(R Z5348 u112 112),Z1086,Z1086⟩,⟨(R u42 Z2150 42),Z6927,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3108,Z7761,Z3108,Z3108⟩⟩,⟨⟨(R u76 Z496 76),(R Z4360 u120 120),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1387,(R Z5962 u82 82),Z1387,Z1387⟩,⟨(R (R Z2397 u106 106) u112 112),Z7162,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,(R u63 Z3234 63)⟩,⟨⟨Z702,(R Z4646 u103 103),Z702,Z702⟩,⟨Z1540,Z6256,Z1540,Z1540⟩,⟨Z2647,(R (R Z7311 u24 24) u88 88),Z2647,Z2647⟩,Z3460⟩,⟨⟨(R Z889 u26 26),(R (R Z5110 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6624,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u49 Z2926 49),(R (R Z7521 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z978,Z5206,Z978,Z978⟩,⟨(R u102 Z1957 102),(R Z6731 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2992,(R (R Z7557 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z237 65),Z4172,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5518 u26 26) u90 90) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2236,Z6996,Z2236,Z2236⟩,(R u63 Z3128 63)⟩,⟨⟨(R u76 Z600 76),(R (R (R Z4410 u26 26) u90 90) u120 120),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u76 Z1437 76),Z6042,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2531 113),(R Z7199 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3264⟩,⟨⟨Z722,(R (R (R Z4754 u26 26) u72 72) u90 90),Z722,Z722⟩,⟨Z1629,(R (R Z6366 u24 24) u88 88),Z1629,Z1629⟩,⟨(R u113 Z2727 113),Z7364,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1020 u82 82),(R (R Z5234 u26 26) u90 90),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R Z2002 u40 40),(R (R Z6794 u24 24) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3037 63),Z7646,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4242 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1260 u26 26),(R (R Z5540 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2303,(R (R Z7054 u24 24) u88 88),Z2303,Z2303⟩,Z3194⟩,⟨⟨(R u76 Z617 76),Z4448,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1480,(R (R Z6114 u24 24) u88 88),Z1480,Z1480⟩,⟨(R u49 Z2547 49),(R Z7242 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3318⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4821 u26 26) u72 72) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6432,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2778 u38 38),Z7433,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1069,(R Z5323 u112 112),Z1069,Z1069⟩,⟨(R u42 Z2138 42),(R (R Z6887 u24 24) u88 88),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3087,Z7726,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z437 65),(R Z4302 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,(R (R (R Z5583 u26 26) u90 90) u112 112),Z1355,Z1355⟩,⟨Z2352,Z7112,Z2352,Z2352⟩,Z3218⟩,⟨⟨Z669,Z4534,Z669,Z669⟩,⟨Z1510,(R Z6192 u82 82),Z1510,Z1510⟩,⟨(R u49 Z2609 49),(R Z7284 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3380⟩,⟨⟨Z811,Z5071,Z811,Z811⟩,⟨(R u100 Z1848 100),Z6550,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2847 127),(R (R Z7507 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4002 u72 72),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1096,(R (R Z5393 u103 103) u112 112),Z1096,Z1096⟩,⟨(R u42 Z2154 42),Z6942,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3112,Z7768,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4376 u26 26) u90 90),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1392,(R (R Z5974 u24 24) u88 88),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7169,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3247 63)⟩,⟨⟨Z706,(R Z4682 u120 120),Z706,Z706⟩,⟨(R Z1547 u90 90),Z6280,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2665,(R (R Z7317 u24 24) u88 88),Z2665,Z2665⟩,Z3489⟩,⟨⟨Z941,(R (R Z5114 u26 26) u90 90),Z941,Z941⟩,⟨(R u100 Z1868 100),Z6666,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2932 49),(R (R Z7526 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,(R Z5214 u103 103),Z985,Z985⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z7561 u24 24) u88 88),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z247,Z4188,Z247,Z247⟩,⟨Z1168,(R (R (R Z5524 u26 26) u90 90) u103 103),Z1168,Z1168⟩,⟨Z2241,Z7028,Z2241,Z2241⟩,(R u127 Z3151 127)⟩,⟨⟨(R u76 Z604 76),(R (R Z4414 u26 26) u90 90),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R Z1442 u90 90),Z6062,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2535 113),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z728 15),(R (R Z4776 u72 72) u103 103),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1645,(R (R Z6378 u24 24) u88 88),Z1645,Z1645⟩,⟨(R u113 Z2738 113),Z7391,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,Z5266,Z1025,Z1025⟩,⟨(R u42 Z2089 42),(R (R Z6801 u24 24) u88 88),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3051 127),Z7679,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4257 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1282 u90 90),(R (R (R (R Z5563 u26 26) u90 90) u103 103) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2319,(R (R Z7083 u24 24) u88 88),Z2319,Z2319⟩,Z3198⟩,⟨⟨(R u15 Z622 15),(R Z4458 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1492,Z6136,Z1492,Z1492⟩,⟨(R u49 Z2551 49),(R Z7246 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3325⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4825 u26 26) u72 72) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1712,Z6460,Z1712,Z1712⟩,⟨(R u102 Z2796 102),Z7448,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3918 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1074,(R (R (R Z5332 u26 26) u90 90) u103 103),Z1074,Z1074⟩,⟨(R u42 Z2142 42),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3094,Z7736,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4314 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,(R Z5743 u112 112),Z1366,Z1366⟩,⟨(R u42 Z2360 42),Z7132,(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3222⟩,⟨⟨Z689,(R Z4628 u103 103),Z689,Z689⟩,⟨Z1520,(R Z6212 u82 82),Z1520,Z1520⟩,⟨(R u113 Z2623 113),(R Z7289 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3399⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5084 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1853 100),Z6568,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2880 u40 40),(R (R Z7511 u24 24) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3661⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),(R (R Z4036 u72 72) u112 112),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1122,(R Z5414 u112 112),Z1122,Z1122⟩,⟨(R u42 Z2159 42),(R (R Z6950 u24 24) u88 88),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3116,Z7834,Z3116,Z3116⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4380 u26 26) u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1401,Z5992,Z1401,Z1401⟩,⟨(R Z2476 u40 40),(R Z7176 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u127 Z3251 127)⟩,⟨⟨Z710,(R Z4696 u112 112),Z710,Z710⟩,⟨(R Z1552 u90 90),Z6326,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u100 Z2683 100),Z7340,(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3496⟩,⟨⟨Z960,Z5186,Z960,Z960⟩,⟨Z1887,Z6672,Z1887,Z1887⟩,⟨(R u113 Z2947 113),(R (R Z7530 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3817,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z992 u24 24),(R (R Z5223 u26 26) u90 90),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6760 u82 82),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3018,(R (R Z7565 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4199 u26 26) u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1177 u88 88),(R (R (R Z5529 u26 26) u90 90) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2248,Z7034,Z2248,Z2248⟩,(R u127 Z3162 127)⟩,⟨⟨(R u76 Z608 76),(R (R Z4418 u26 26) u90 90),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1456,Z6080,Z1456,Z1456⟩,⟨(R u113 Z2539 113),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z742 79),(R Z4793 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1655,(R (R Z6386 u24 24) u88 88),Z1655,Z1655⟩,⟨(R u113 Z2745 113),(R (R Z7400 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1051,(R Z5299 u112 112),Z1051,Z1051⟩,⟨Z2122,(R (R Z6805 u24 24) u88 88),Z2122,Z2122⟩,⟨(R u127 Z3062 127),Z7685,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4262,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1287,(R (R (R Z5573 u26 26) u90 90) u112 112),Z1287,Z1287⟩,⟨Z2342,(R (R Z7087 u24 24) u88 88),Z2342,Z2342⟩,Z3209⟩,⟨⟨(R u79 Z646 79),(R Z4484 u103 103),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1497,Z6166,Z1497,Z1497⟩,⟨(R u113 Z2572 113),(R Z7253 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3352⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1788 u36 36),Z6486,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2806,(R (R Z7495 u24 24) u88 88),Z2806,Z2806⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3980 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1082,(R (R (R Z5337 u26 26) u90 90) u120 120),Z1082,Z1082⟩,⟨(R u42 Z2146 42),(R Z6913 u82 82),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3101,Z7756,Z3101,Z3101⟩⟩,⟨⟨Z455,(R Z4340 u103 103),Z455,Z455⟩,⟨Z1375,(R Z5865 u112 112),Z1375,Z1375⟩,⟨(R u102 Z2382 102),Z7158,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3226⟩,⟨⟨Z694,(R (R Z4638 u103 103) u120 120),Z694,Z694⟩,⟨Z1530,(R Z6232 u82 82),Z1530,Z1530⟩,⟨(R u113 Z2634 113),Z7305,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3452⟩,⟨⟨(R Z885 u26 26),(R (R Z5103 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6600,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7517 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4134 u26 26) u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1126 u88 88),(R (R (R Z5427 u26 26) u90 90) u112 112),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2197,(R (R Z6956 u24 24) u88 88),Z2197,Z2197⟩,⟨Z3120,Z7841,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4401 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1416 u26 26),Z6006,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u49 Z2509 49),(R Z7184 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3255 127)⟩,⟨⟨Z714,(R (R Z4712 u112 112) u120 120),Z714,Z714⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6346,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 Z2693 100),Z7348,(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3505⟩,⟨⟨Z965,Z5195,Z965,Z965⟩,⟨(R u102 Z1906 102),Z6685,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2956 113),(R (R Z7535 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3767,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z972,Z5203,Z972,Z972⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6714 u82 82),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u42 Z2971 42),(R (R Z7554 u24 24) u88 88),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u65 Z227 65),Z4146,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1142,(R (R Z5510 u26 26) u90 90),Z1142,Z1142⟩,⟨Z2219,Z6987,Z2219,Z2219⟩,⟨(R u63 Z3125 63),Z7852,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4407 u26 26) u90 90) u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1428 76),Z6028,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2528 113),(R Z7191 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3260 127)⟩,⟨⟨Z719,Z4732,Z719,Z719⟩,⟨Z1606,(R (R Z6359 u24 24) u88 88),Z1606,Z1606⟩,⟨(R u49 Z2707 49),Z7357,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5231 u26 26) u90 90) u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1975 102),Z6775,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z3030 63),Z7639,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4224 u103 103),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1248,(R (R Z5537 u26 26) u90 90),Z1248,Z1248⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z7048 u82 82),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3175⟩,⟨⟨(R u76 Z614 76),(R Z4438 u103 103),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1473,Z6100,Z1473,Z1473⟩,⟨(R u49 Z2544 49),(R Z7233 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4815 u26 26) u72 72) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6396 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2766,(R (R Z7408 u24 24) u88 88),Z2766,Z2766⟩,Z3585⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z1063,(R Z5310 u120 120),Z1063,Z1063⟩,⟨(R Z2134 u106 106),Z6873,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3080,Z7723,Z3080,Z3080⟩⟩,⟨⟨(R u1 Z415 1),Z4294,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1349,(R (R Z5580 u26 26) u90 90),Z1349,Z1349⟩,⟨Z2348,(R (R Z7093 u24 24) u88 88),Z2348,Z2348⟩,Z3215⟩,⟨⟨(R u79 Z658 79),Z4510,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1504,(R (R (R Z6179 u24 24) u82 82) u88 88),Z1504,Z1504⟩,⟨(R u49 Z2596 49),(R Z7279 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3373⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5062,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6536,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z2823 63),(R (R Z7503 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R (R Z3994 u26 26) u72 72) u90 90),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1093,Z5352,Z1093,Z1093⟩,⟨(R u42 Z2151 42),(R (R Z6932 u24 24) u88 88),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3109,Z7762,Z3109,Z3109⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4370 u26 26) u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1388,(R Z5964 u82 82),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7163,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3237 63)⟩,⟨⟨Z703,(R Z4648 u103 103),Z703,Z703⟩,⟨Z1541,Z6260,Z1541,Z1541⟩,⟨Z2652,(R (R Z7314 u24 24) u88 88),Z2652,Z2652⟩,Z3465⟩,⟨⟨Z917,(R (R (R Z5111 u26 26) u90 90) u112 112),Z917,Z917⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6628,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u49 Z2927 49),(R (R Z7522 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,Z5207,Z979,Z979⟩,⟨(R u102 Z1958 102),(R (R Z6734 u24 24) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z3002,(R (R Z7558 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z238 65),(R Z4176 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),(R (R Z5519 u26 26) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2237,Z7023,Z2237,Z2237⟩,(R u63 Z3136 63)⟩,⟨⟨(R u76 Z601 76),(R (R (R Z4411 u26 26) u90 90) u120 120),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1438,Z6044,Z1438,Z1438⟩,⟨(R u113 Z2532 113),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u63 Z3265 63)⟩,⟨⟨Z723,(R Z4757 u72 72),Z723,Z723⟩,⟨(R Z1630 u24 24),(R (R Z6368 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2731 113),Z7375,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1021 u88 88),(R Z5243 u112 112),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2083,(R (R Z6795 u24 24) u88 88),Z2083,Z2083⟩,⟨(R u127 Z3045 127),Z7647,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4244 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1273,(R (R Z5541 u26 26) u90 90),Z1273,Z1273⟩,⟨Z2304,Z7065,Z2304,Z2304⟩,Z3195⟩,⟨⟨Z618,Z4450,Z618,Z618⟩,⟨Z1481,(R (R Z6116 u24 24) u88 88),Z1481,Z1481⟩,⟨(R u49 Z2548 49),(R Z7243 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3319⟩,⟨⟨(R u79 Z751 79),(R (R (R (R Z4822 u26 26) u72 72) u90 90) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6434,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2787 102),Z7439,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1070,(R (R Z5327 u26 26) u90 90),Z1070,Z1070⟩,⟨(R u42 Z2139 42),Z6895,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3091,Z7728,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z440 65),(R Z4304 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,(R (R (R Z5584 u26 26) u90 90) u120 120),Z1356,Z1356⟩,⟨(R u42 Z2354 42),Z7113,(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3219⟩,⟨⟨Z671,(R Z4542 u120 120),Z671,Z671⟩,⟨Z1514,(R Z6196 u82 82),Z1514,Z1514⟩,⟨(R u49 Z2610 49),(R Z7285 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3392⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5072,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6552,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u127 Z2850 127),(R (R Z7508 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4006 u72 72),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1110,(R Z5404 u112 112),Z1110,Z1110⟩,⟨(R u42 Z2155 42),(R (R Z6947 u24 24) u88 88),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3113,Z7786,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4377 u26 26) u90 90),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1393,(R (R Z5976 u24 24) u88 88),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7173 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3248 127)⟩,⟨⟨Z707,(R Z4684 u120 120),Z707,Z707⟩,⟨(R Z1548 u90 90),Z6292,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R Z2671 u36 36),(R (R Z7318 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3491⟩,⟨⟨Z948,Z5143,Z948,Z948⟩,⟨Z1871,Z6668,Z1871,Z1871⟩,⟨(R u113 Z2940 113),(R (R Z7527 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,Z5216,Z986,Z986⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6752 u82 82),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z7562 u24 24) u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z249,Z4190,Z249,Z249⟩,⟨Z1171,(R (R Z5526 u26 26) u90 90),Z1171,Z1171⟩,⟨Z2242,Z7029,Z2242,Z2242⟩,(R u127 Z3152 127)⟩,⟨⟨(R u76 Z605 76),(R (R Z4415 u26 26) u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1447,Z6064,Z1447,Z1447⟩,⟨(R u113 Z2536 113),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z731 15),(R (R Z4781 u72 72) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1648,(R (R Z6380 u24 24) u88 88),Z1648,Z1648⟩,⟨(R u113 Z2739 113),Z7392,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1038,Z5267,Z1038,Z1038⟩,⟨(R u42 Z2090 42),(R (R Z6802 u24 24) u88 88),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u127 Z3056 127),Z7680,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4258 u26 26) u90 90),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1283 u90 90),(R (R (R Z5564 u26 26) u90 90) u103 103),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2327,(R (R Z7084 u24 24) u88 88),Z2327,Z2327⟩,Z3200⟩,⟨⟨(R u15 Z630 15),(R Z4460 u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1494,Z6148,Z1494,Z1494⟩,⟨(R u113 Z2568 113),(R Z7247 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3326⟩,⟨⟨(R u79 Z757 79),(R (R Z4851 u72 72) u103 103),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6464,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u102 Z2798 102),Z7485,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3926,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1075,(R (R Z5334 u26 26) u90 90),Z1075,Z1075⟩,⟨(R u42 Z2143 42),(R Z6906 u82 82),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3096,Z7743,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4316 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,(R (R Z5747 u112 112) u120 120),Z1369,Z1369⟩,⟨(R u42 Z2361 42),Z7133,(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3223⟩,⟨⟨Z690,(R Z4630 u103 103),Z690,Z690⟩,⟨(R Z1525 u26 26),(R Z6216 u82 82),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2624 113),(R Z7292 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3417⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5085 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1854 100),Z6580,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7512 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3663⟩⟩,⟨⟨⟨Z194,(R Z4044 u72 72),Z194,Z194⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5418 u26 26) u90 90),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u42 Z2162 42),(R (R Z6953 u24 24) u88 88),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z3117,Z7835,Z3117,Z3117⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z4390 u26 26) u90 90) u103 103),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1403,Z5994,Z1403,Z1403⟩,⟨Z2477,(R Z7177 u82 82),Z2477,Z2477⟩,(R u127 Z3252 127)⟩,⟨⟨Z711,(R Z4698 u120 120),Z711,Z711⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6334,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u100 Z2687 100),Z7342,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3498⟩,⟨⟨Z961,(R Z5189 u112 112),Z961,Z961⟩,⟨(R Z1894 u38 38),Z6676,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2952 113),(R (R Z7531 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1004,(R (R Z5224 u26 26) u90 90),Z1004,Z1004⟩,⟨(R u102 Z1967 102),(R Z6761 u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z3019 63),(R (R Z7566 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z281,(R (R Z4200 u26 26) u90 90),Z281,Z281⟩,⟨(R Z1179 u88 88),(R (R Z5530 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 Z2254 42),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u76 Z609 76),(R (R Z4419 u26 26) u90 90),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1464,Z6084,Z1464,Z1464⟩,⟨(R u113 Z2540 113),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z743 79),(R (R Z4795 u72 72) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1656 u88 88),(R (R Z6388 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2750,(R (R Z7401 u24 24) u88 88),Z2750,Z2750⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1052,(R Z5300 u120 120),Z1052,Z1052⟩,⟨Z2128,Z6826,Z2128,Z2128⟩,⟨(R u127 Z3063 127),Z7687,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4264,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1341,(R (R Z5575 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2343,(R (R Z7089 u24 24) u88 88),Z2343,Z2343⟩,Z3210⟩,⟨⟨(R u79 Z647 79),(R Z4498 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,Z6168,Z1499,Z1499⟩,⟨(R u113 Z2573 113),(R Z7255 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3353⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1789 u36 36),Z6488,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2808 63),(R (R Z7496 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3618⟩⟩,⟨⟨⟨Z139,(R Z3982 u72 72),Z139,Z139⟩,⟨Z1083,(R (R Z5338 u26 26) u90 90),Z1083,Z1083⟩,⟨(R u42 Z2147 42),(R Z6914 u82 82),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3105,Z7757,Z3105,Z3105⟩⟩,⟨⟨Z459,Z4348,Z459,Z459⟩,⟨Z1376,(R (R Z5869 u112 112) u120 120),Z1376,Z1376⟩,⟨(R u102 Z2383 102),Z7159,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3227⟩,⟨⟨Z695,(R (R Z4640 u103 103) u120 120),Z695,Z695⟩,⟨Z1534,(R (R Z6238 u24 24) u88 88),Z1534,Z1534⟩,⟨(R u113 Z2635 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3455⟩,⟨⟨(R Z886 u26 26),(R (R Z5104 u26 26) u90 90),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u100 Z1858 100),Z6608,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2912,(R (R Z7518 u24 24) u88 88),Z2912,Z2912⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4136 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1127 u82 82),(R (R (R Z5428 u26 26) u90 90) u120 120),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2203,(R (R Z6957 u24 24) u88 88),Z2203,Z2203⟩,⟨Z3121,Z7844,Z3121,Z3121⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4402 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1418 u12 12) u26 26),Z6008,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u49 Z2524 49),(R Z7185 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3256 127)⟩,⟨⟨Z715,(R Z4716 u112 112),Z715,Z715⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6350 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2695 u120 120),Z7349,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3506⟩,⟨⟨Z966,Z5196,Z966,Z966⟩,⟨(R Z1923 u103 103),Z6688,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u113 Z2958 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29266 ok29266)
