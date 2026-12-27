import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s27588 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309941) (lf 57349) (lf 57349)) (node (lf 1564823) (lf 1004423672310235144) (lf 1564823) (lf 1564823)) (node (lf 7315431437) (lf 666607514057605128) (lf 7315431437) (lf 7315431437)) (node (lf 16846315699) (lf 1062977062656868388) (lf 16846315699) (lf 16846315699))) (node (node (lf 9597722763) (lf 8265006119719660945432) (lf 9597722763) (lf 9597722763)) (node (lf 129204361715851) (lf 1062972117538930708) (lf 129204361715851) (lf 129204361715851)) (node (lf 136354476007576) (lf 8560262102494514708488) (lf 136354476007576) (lf 136354476007576)) (node (lf 16980598971) (lf 8707773031077955321912) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422740499) (lf 123156845821996) (lf 3422740499) (lf 3422740499)) (node (lf 2007225) (lf 882798991828877354) (lf 2007225) (lf 2007225)) (node (lf 1892581) (lf 9002893890470824935436) (lf 1892581) (lf 1892581)) (lf 17249018081)) (node (node (lf 101715631349897) (lf 136354072559706) (lf 101715631349897) (lf 101715631349897)) (node (lf 16980123805) (lf 1004423676470984774) (lf 16980123805) (lf 16980123805)) (node (lf 16040943787) (lf 8707908119275567382548) (lf 16040943787) (lf 16040943787)) (lf 3506491))) (node (node (node (lf 4630585349) (lf 5756068777307456864272) (lf 4630585349) (lf 4630585349)) (node (lf 10805813393) (lf 765688908842614796) (lf 10805813393) (lf 10805813393)) (node (lf 16107815056) (lf 990866690986508296) (lf 16107815056) (lf 16107815056)) (node (lf 8121147447) (lf 8560172046994641551398) (lf 8121147447) (lf 8121147447))) (node (node (lf 80999653353768227677749252) (lf 138548666662936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15906218155) (lf 122608834625572) (lf 15906218155) (lf 15906218155)) (node (lf 9224371956933029675162) (lf 8117234002149041668108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 9002920942854914785348) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1243006692703223812) (lf 7084387489496965791790) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076653869361651925142) (lf 1062972119552196658) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852564517) (lf 8707836057283482812428) (lf 7852564517) (lf 7852564517)) (lf 3178761)) (node (node (lf 14698127515) (lf 131956025983066) (lf 14698127515) (lf 14698127515)) (node (lf 1441187619047669792) (lf 1062960569982378058) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 9298240007368016167084) (lf 882798990016725028) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3211591))) (node (node (node (lf 2617319431) (lf 8265006115321614434320) (lf 2617319431) (lf 2617319431)) (node (lf 100617059360903) (lf 990868890211549196) (lf 100617059360903) (lf 100617059360903)) (node (lf 1089990970954113170) (lf 8707628889501600137224) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 66528305946681) (lf 8560172049193664806954) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5301985295) (lf 117658213859356) (lf 5301985295) (lf 5301985295)) (node (lf 96218744414351) (lf 129749620613156) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709890977949) (lf 1098955282677268492) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007727) (lf 8560235117180634153034) (lf 1007727) (lf 1007727))) (node (node (lf 5838659591) (lf 9150666024534118629430) (lf 5838659591) (lf 5838659591)) (node (lf 136902151184567) (lf 1044940129259290680) (lf 136902151184567) (lf 136902151184567)) (node (lf 15638257863) (lf 1062930883167944724) (lf 15638257863) (lf 15638257863)) (lf 3424537)) (node (node (lf 10537361549) (lf 860268901815189512) (lf 10537361549) (lf 10537361549)) (node (lf 56630687883271) (lf 1044953867785855064) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911023) (lf 882806686598234148) (lf 16040911023) (lf 16040911023)) (lf 3178841))) (node (node (node (lf 1677860873) (lf 6715389545532692463640) (lf 1677860873) (lf 1677860873)) (node (lf 7046733833) (lf 882810540257738772) (lf 7046733833) (lf 7046733833)) (node (lf 53332287348761) (lf 8707691939896383438856) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303956185273) (lf 8560199075189475590194) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9731956877) (lf 100067101294636) (lf 9731956877) (lf 9731956877)) (node (lf 131954281644176) (lf 1004418176765280294) (lf 131954281644176) (lf 131954281644176)) (node (lf 1843297) (lf 9002812825677532119052) (lf 1843297) (lf 1843297)) (node (lf 1958079) (lf 8707908158857985982556) (lf 1958079) (lf 1958079))) (node (node (lf 48932092846101) (lf 117661569302606) (lf 48932092846101) (lf 48932092846101)) (node (lf 16845856923) (lf 972885278027612228) (lf 16845856923) (lf 16845856923)) (node (lf 131957033582820) (lf 8707691946493453205524) (lf 131957033582820) (lf 131957033582820)) (lf 3424553)) (node (node (lf 221207) (lf 882780300131205128) (lf 221207) (lf 221207)) (node (lf 12175328519692063694858) (lf 1099008066416705644) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16175177961) (lf 1062958370958917668) (lf 16175177961) (lf 16175177961)) (lf 3195235)))) (node (node (node (node (lf 1161938600137375748) (lf 3449251) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 8191210140627507527822) (lf 1062924286098661384) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893198023) (lf 8559955857719852957704) (lf 13893198023) (lf 13893198023)) (node (lf 13724936103172250681444) (lf 7231889380094826070054) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476787339) (lf 117657945423896) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578930204810) (lf 105014769303588) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 121510733439179) (lf 8707854069482969071624) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 8707836081472738623544) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403094675) (lf 8043708252224643252268) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 1044940128319766570) (lf 1499191) (lf 1499191)) (node (lf 1990887) (lf 8707754992490189996044) (lf 1990887) (lf 1990887)) (lf 17248821441)) (node (node (lf 6789122479188201341064) (lf 136355548954736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16979959965) (lf 1062972120894373958) (lf 16979959965) (lf 16979959965)) (node (lf 9224444023324234301610) (lf 801731996492808228) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408193))) (node (node (node (lf 2483200005) (lf 7084252365015470014480) (lf 2483200005) (lf 2483200005)) (node (lf 12953329817) (lf 1004403881369075724) (lf 12953329817) (lf 12953329817)) (node (lf 1728595) (lf 6272640657369000624136) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 8560262118987189125158) (lf 16712130775) (lf 16712130775))) (node (node (lf 95118293082253) (lf 95667980976156) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906218125) (lf 115461539381284) (lf 15906218125) (lf 15906218125)) (node (lf 6510321755) (lf 747674506507878412) (lf 6510321755) (lf 6510321755)) (node (lf 141304224719069) (lf 8707836088069808390212) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10268876947) (lf 113261375242286) (lf 10268876947) (lf 10268876947)) (node (lf 4362543159) (lf 1004410481391730744) (lf 4362543159) (lf 4362543159)) (node (lf 15638241477) (lf 9003001976861882023948) (lf 15638241477) (lf 15638241477)) (lf 3178765)) (node (node (lf 8043618171440365453450) (lf 138555109113976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581241) (lf 972892981051457618) (lf 1581241) (lf 1581241)) (node (lf 1135039063399366828) (lf 1044928579017981988) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342663))) (node (node (node (lf 9597689991) (lf 119856431841296) (lf 9597689991) (lf 9597689991)) (node (lf 126456052433063) (lf 1044912086343999500) (lf 126456052433063) (lf 126456052433063)) (node (lf 135804250415315) (lf 7453286321284087955464) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554777) (lf 8707836073776157229098) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13892722831) (lf 138548935098396) (lf 13892722831) (lf 13892722831)) (node (lf 12953444497) (lf 134155384815652) (lf 12953444497) (lf 12953444497)) (node (lf 1135030266232520860) (lf 8560036924712169029644) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105595) (lf 8707854105766852788298) (lf 2105595) (lf 2105595))) (node (node (lf 12282175639) (lf 136351925076026) (lf 12282175639) (lf 12282175639)) (node (lf 16711622809) (lf 1062972119954849848) (lf 16711622809) (lf 16711622809)) (node (lf 16577781959) (lf 7453232284685629177876) (lf 16577781959) (lf 16577781959)) (lf 3490077)) (node (node (lf 121506840682645) (lf 74773166325768) (lf 121506840682645) (lf 121506840682645)) (node (lf 1468229559387742214) (lf 1098997069152944216) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 62129856946281) (lf 972878680487821348) (lf 62129856946281) (lf 62129856946281)) (lf 3490139))) (node (node (node (lf 684626317392527492) (lf 7895981166252251250712) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1333122668064718856) (lf 909808494965243924) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1549291054346977304) (lf 8707745983091911983112) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 9445854497302812360888) (lf 9003074055346641010738) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 9731940489) (lf 9150404810258172526636) (lf 9731940489) (lf 9731940489)) (node (lf 1378164161762451474) (lf 990883183862710310) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 12987084341976450695200) (lf 7748461250260765179916) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658067553)) (node (node (lf 84122774184073) (lf 1753174) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581243) (lf 1044942872669577284) (lf 1581243) (lf 1581243)) (node (lf 1925227) (lf 8560172037099036901396) (lf 1925227) (lf 1925227)) (lf 3326251)) (node (node (lf 778255) (lf 1004411577682149384) (lf 778255) (lf 778255)) (node (lf 119860593516682) (lf 6272523563778688778248) (lf 119860593516682) (lf 119860593516682)) (node (lf 1974505) (lf 1044946171204288548) (lf 1974505) (lf 1974505)) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 6509830173) (lf 860268902083624972) (lf 6509830173) (lf 6509830173)) (node (lf 13893165199) (lf 765686706262540296) (lf 13893165199) (lf 13893165199)) (node (lf 1675407239156768868) (lf 8707664934791293583398) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 13624500363) (lf 136349643374616) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964965) (lf 105015708942372) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510733373595) (lf 9003074032256896827400) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732084845) (lf 9003056044246666379320) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161207443) (lf 8265105209906579554348) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 882810542271004722) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315726437) (lf 8707773006888699510796) (lf 7315726437) (lf 7315726437)) (lf 3195139)) (node (node (lf 7969822190145161576584) (lf 123159127523406) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516155) (lf 972888583004946506) (lf 516155) (lf 516155)) (node (lf 68727060930661) (lf 945847186716147748) (lf 68727060930661) (lf 68727060930661)) (lf 3522881))) (node (node (node (lf 10000343173) (lf 94567664025616) (lf 10000343173) (lf 10000343173)) (node (lf 8265006124671490523280) (lf 891789698409218060) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1522279351986053138) (lf 8117315064743311228936) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 16577781975) (lf 9003074048749571244070) (lf 16577781975) (lf 16577781975))) (node (node (lf 774704907479523466) (lf 113260167282716) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 61026049777679) (lf 118753631862820) (lf 61026049777679) (lf 61026049777679)) (node (lf 6241869853) (lf 882782497342259212) (lf 6241869853) (lf 6241869853)) (node (lf 17249050845) (lf 9003056050843736145988) (lf 17249050845) (lf 17249050845))) (node (node (lf 10268876933) (lf 102266795671606) (lf 10268876933) (lf 10268876933)) (node (lf 4362543129) (lf 1004413779926663224) (lf 4362543129) (lf 4362543129)) (node (lf 1099008067021611204) (lf 765693303332306964) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3440913)) (node (node (lf 85837127537679366701088780) (lf 9298276037806919712880) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1613893) (lf 1044950575089516626) (lf 1613893) (lf 1613893)) (node (lf 7449731119) (lf 882803388063301668) (lf 7449731119) (lf 7449731119)) (lf 3490127))) (node (node (node (lf 11208351879) (lf 117657408552976) (lf 11208351879) (lf 11208351879)) (node (lf 3825524773) (lf 1098955282677751820) (lf 3825524773) (lf 3825524773)) (node (lf 118211661586583) (lf 9002812823478508863496) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775325369) (lf 9002839868166017318962) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13892706439) (lf 6715398563727063498796) (lf 13892706439) (lf 13892706439)) (node (lf 16174817453) (lf 860288695038050342) (lf 16174817453) (lf 16174817453)) (node (lf 794719) (lf 7231889365801174908940) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 8707836095766389784658) (lf 2105535) (lf 2105535))) (node (node (lf 12282159239) (lf 117660629778496) (lf 12282159239) (lf 12282159239)) (node (lf 32439015923739) (lf 891820484734795844) (lf 32439015923739) (lf 32439015923739)) (node (lf 1908841) (lf 9002776801278559600660) (lf 1908841) (lf 1908841)) (lf 3490079)) (node (node (lf 10537312397) (lf 1004393985495842824) (lf 10537312397) (lf 10537312397)) (node (lf 117661570228358) (lf 1099000919389798492) (lf 117661570228358) (lf 117661570228358)) (node (lf 1657395039200723048) (lf 909834881834975268) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3318163))) (node (node (node (lf 83572548509828) (lf 7084333434206809341976) (lf 83572548509828) (lf 83572548509828)) (node (lf 32438613270539) (lf 972858889748545556) (lf 32438613270539) (lf 32438613270539)) (node (lf 123709622509721) (lf 7748542312855034740744) (lf 123709622509721) (lf 123709622509721)) (node (lf 9445854496202495295672) (lf 7969876246530466807864) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1187981) (lf 8265006130714777223212) (lf 1187981) (lf 1187981)) (node (lf 16308953267) (lf 1062954526560845862) (lf 16308953267) (lf 16308953267)) (node (lf 15101304993) (lf 8707691942095406694412) (lf 15101304993) (lf 15101304993)) (lf 8658034753)) (node (node (lf 119307280507017) (lf 2031736) (lf 119307280507017) (lf 119307280507017)) (node (lf 1532061) (lf 1062972120760156228) (lf 1532061) (lf 1532061)) (node (lf 7449960491) (lf 9002902902068126203924) (lf 7449960491) (lf 7449960491)) (lf 3162419)) (node (node (lf 1319055) (lf 945860934235734024) (lf 1319055) (lf 1319055)) (node (lf 6241738821) (lf 7305541231908302716936) (lf 6241738821) (lf 6241738821)) (node (lf 7852679219) (lf 1062964968028782628) (lf 7852679219) (lf 7852679219)) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 4362346513) (lf 76972189581324) (lf 4362346513) (lf 4362346513)) (node (lf 16174932113) (lf 891787497707962376) (lf 16174932113) (lf 16174932113)) (node (lf 16980582645) (lf 8117396146029278461990) (lf 16980582645) (lf 16980582645))) (node (node (lf 24740957921293) (lf 119856968712216) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417387) (lf 107758515421220) (lf 1417387) (lf 1417387)) (node (lf 138003407855771) (lf 6789068428839538032652) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025499227553884) (lf 7969903274725300846660) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1220629) (lf 9150593961442522431532) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 1004418177570586674) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852630117) (lf 8560235083095773691916) (lf 7852630117) (lf 7852630117)) (lf 3293443)) (node (node (lf 3959644179) (lf 131955757547606) (lf 3959644179) (lf 3959644179)) (node (lf 1564859) (lf 1004423676739420234) (lf 1564859) (lf 1564859)) (node (lf 8389500973) (lf 1062940778772611108) (lf 8389500973) (lf 8389500973)) (lf 3260741))) (node (node (node (lf 13221666949) (lf 102264245534736) (lf 13221666949) (lf 13221666949)) (node (lf 3154436103) (lf 1004418175020449804) (lf 3154436103) (lf 3154436103)) (node (lf 133055538446547) (lf 6789167505832317108232) (lf 133055538446547) (lf 133055538446547)) (node (lf 2039929) (lf 7969822195638356869162) (lf 2039929) (lf 2039929))) (node (node (lf 5301739535) (lf 123155772080156) (lf 5301739535) (lf 5301739535)) (node (lf 11745452175) (lf 122610311200804) (lf 11745452175) (lf 11745452175)) (node (lf 68725987057693) (lf 972854491231846412) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980484317) (lf 8707908146763358076998) (lf 16980484317) (lf 16980484317))) (node (node (lf 1677910035) (lf 1490998) (lf 1677910035) (lf 1677910035)) (node (lf 12953526455) (lf 972878680957845560) (lf 12953526455) (lf 12953526455)) (node (lf 7047274535) (lf 909808493555646484) (lf 7047274535) (lf 7047274535)) (lf 3178773)) (node (node (lf 10478164982626875768844) (lf 127556167467103) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15302434948) (lf 990910678095855704) (lf 15302434948) (lf 15302434948)) (node (lf 16175194319) (lf 990889780730806308) (lf 16175194319) (lf 16175194319)) (lf 3227987))) (node (node (node (lf 13356032135) (lf 85772107743256) (lf 13356032135) (lf 13356032135)) (node (lf 7046897703) (lf 122605478903828) (lf 7046897703) (lf 7046897703)) (node (lf 9076798002144061472918) (lf 7748461248061741924360) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641238745) (lf 7969876243231931924530) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1224988445433233416) (lf 7895990184446622285868) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 131954281660588) (lf 1004410480183771174) (lf 131954281660588) (lf 131954281660588)) (node (lf 1843423) (lf 9002776796880513089548) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 8560280160873489334360) (lf 2023663) (lf 2023663))) (node (node (lf 1253401) (lf 138551351017536) (lf 1253401) (lf 1253401)) (node (lf 12550824091) (lf 1004413780731969604) (lf 12550824091) (lf 12550824091)) (node (lf 136905372803303) (lf 7231952420594004721684) (lf 136905372803303) (lf 136905372803303)) (lf 3227941)) (node (node (lf 8117288054694580748428) (lf 860288693024784392) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663051) (lf 1099005865245966440) (lf 1663051) (lf 1663051)) (node (lf 16175194345) (lf 1098986069003108388) (lf 16175194345) (lf 16175194345)) (lf 3490145))) (node (node (node (lf 2885804043) (lf 100065759117336) (lf 2885804043) (lf 2885804043)) (node (lf 10994736881380184383498) (lf 1044940126843371540) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 123159866687640) (lf 9002920909869565952008) (lf 123159866687640) (lf 123159866687640)) (node (lf 8255135803) (lf 9002893914660080746552) (lf 8255135803) (lf 8255135803))) (node (node (lf 1543675923) (lf 113261241024556) (lf 1543675923) (lf 1543675923)) (node (lf 1466517) (lf 1098969576328912934) (lf 1466517) (lf 1466517)) (node (lf 843877) (lf 7969876222341210996748) (lf 843877) (lf 843877)) (lf 17249050873)) (node (node (lf 119307817394325) (lf 136353804124246) (lf 119307817394325) (lf 119307817394325)) (node (lf 1581213) (lf 945864779774967878) (lf 1581213) (lf 1581213)) (node (lf 16846266603) (lf 8560262109091584475156) (lf 16846266603) (lf 16846266603)) (lf 3424567)) (node (node (lf 1269903) (lf 972852292678778888) (lf 1269903) (lf 1269903)) (node (lf 6241738765) (lf 8117197971152999383048) (lf 6241738765) (lf 6241738765)) (node (lf 16443662547) (lf 1098997064119549988) (lf 16443662547) (lf 16443662547)) (lf 3506545))))) (node (node (node (node (node (lf 155653) (lf 3342709) (lf 155653) (lf 155653)) (node (lf 1826967) (lf 1044940126038065160) (lf 1826967) (lf 1826967)) (node (lf 7315628045) (lf 6567707497755597504520) (lf 7315628045) (lf 7315628045)) (node (lf 16309182643) (lf 1099005860212703268) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403029131) (lf 9150449835259330035736) (lf 10403029131) (lf 10403029131)) (node (lf 837765199746654346) (lf 1098983322371915796) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1794139) (lf 8707836055084459556872) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 8560235107285029503032) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422773267) (lf 131952938975276) (lf 3422773267) (lf 3422773267)) (node (lf 16443187349) (lf 891817740988891178) (lf 16443187349) (lf 16443187349)) (node (lf 1925349) (lf 7453376395475658784780) (lf 1925349) (lf 1925349)) (lf 17249018049)) (node (node (lf 119307817394313) (lf 131956428636256) (lf 119307817394313) (lf 119307817394313)) (node (lf 1417373) (lf 1044943972181205062) (lf 1417373) (lf 1417373)) (node (lf 16846250187) (lf 9003056024455457079316) (lf 16846250187) (lf 16846250187)) (lf 3522875))) (node (node (node (lf 1409392645) (lf 7084234350616960499728) (lf 1409392645) (lf 1409392645)) (node (lf 12953329821) (lf 1004400582834143244) (lf 12953329821) (lf 12953329821)) (node (lf 131956429406352) (lf 1044909887320260616) (lf 131956429406352) (lf 131956429406352)) (node (lf 7986667575) (lf 8707745999584586399782) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321394720907) (lf 94568469331996) (lf 86321394720907) (lf 86321394720907)) (node (lf 1417357) (lf 111063492804644) (lf 1417357) (lf 1417357)) (node (lf 9224371956933029609626) (lf 8559955859918876213260) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599021) (lf 8117513256112264724548) (lf 16980599021) (lf 16980599021))) (node (node (lf 1243008891726479364) (lf 102266258800686) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653869361651826838) (lf 1098983324385181746) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6778560549) (lf 9002983962463372509196) (lf 6778560549) (lf 6778560549)) (lf 3211529)) (node (node (lf 14698111123) (lf 131956428636256) (lf 14698111123) (lf 14698111123)) (node (lf 1441222253865320504) (lf 1062972121162809418) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1080994218402152620) (lf 891806189405683748) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3227975))) (node (node (node (lf 4764803079) (lf 113259361976336) (lf 4764803079) (lf 4764803079)) (node (lf 127005875364007) (lf 1004423672578670604) (lf 127005875364007) (lf 127005875364007)) (node (lf 1761367) (lf 9002776794681489833992) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 8707746001783609655338) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956875) (lf 119857237147676) (lf 9731956875) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 129757338239012) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 139103322218653) (lf 6272640659568023879692) (lf 139103322218653) (lf 139103322218653)) (node (lf 974959) (lf 8560262138778398425162) (lf 974959) (lf 974959))) (node (node (lf 5838921751) (lf 105565599039546) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297241) (lf 1044936275599810616) (lf 136901614297241) (lf 136901614297241)) (node (lf 15638257831) (lf 1098959680723779604) (lf 15638257831) (lf 15638257831)) (lf 3490073)) (node (node (lf 121506572230797) (lf 666607518017028104) (lf 121506572230797) (lf 121506572230797)) (node (lf 1468229559387799623) (lf 1062968272133914712) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16040714415) (lf 891813885987192868) (lf 16040714415) (lf 16040714415)) (lf 3211609))) (node (node (node (lf 9739988966106397196292) (lf 7084324427007554584600) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7046897673) (lf 882786897200971796) (lf 7046897673) (lf 7046897673)) (node (lf 66526426882073) (lf 9002839845076273135624) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956054201) (lf 8560235103986494619698) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 9731956873) (lf 100067101294636) (lf 9731956873) (lf 9731956873)) (node (lf 1466419) (lf 972882534013272102) (lf 1466419) (lf 1466419)) (node (lf 12987084341976450695256) (lf 7231952416195958210572) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 9445859000902036996286) (lf 9003056064037875679324) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 48932092846089) (lf 119860592590926) (lf 48932092846089) (lf 48932092846089)) (node (lf 102816351084699) (lf 990899676537126980) (lf 102816351084699) (lf 102816351084699)) (node (lf 136355080093924) (lf 9002839851673342902292) (lf 136355080093924) (lf 136355080093924)) (lf 3457321)) (node (node (lf 221199) (lf 1004410478170505224) (lf 221199) (lf 221199)) (node (lf 129207314800843) (lf 5460866824533992112136) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952557) (lf 1098987168514752548) (lf 17248952557) (lf 17248952557)) (lf 3260771)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 2214830105) (lf 1062972116733624328) (lf 2214830105) (lf 2214830105)) (node (lf 16040714443) (lf 8707529810309797806088) (lf 16040714443) (lf 16040714443)) (node (lf 1675407239156768882) (lf 8560054953404329705510) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 13624270987) (lf 119856968712216) (lf 13624270987) (lf 13624270987)) (node (lf 1053944579064422538) (lf 122606955348004) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 138003542139091) (lf 9003001974662858768392) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 8560280143281303289912) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013707411) (lf 117659287601196) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 1062972119015325738) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990891) (lf 7969903243938975268876) (lf 1990891) (lf 1990891)) (lf 9482761497348356702400)) (node (node (lf 7969714099905612644488) (lf 138554572243056) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1135012671697289372) (lf 1098987168514957382) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1941613) (lf 828753594659684388) (lf 1941613) (lf 1941613)) (lf 3440961))) (node (node (node (lf 4630683653) (lf 85771570872336) (lf 4630683653) (lf 4630683653)) (node (lf 15100813465) (lf 882810539720867852) (lf 15100813465) (lf 15100813465)) (node (lf 63227757748243) (lf 6789149491433807593480) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130743) (lf 8707836071577133973542) (lf 16712130743) (lf 16712130743))) (node (node (lf 6346382602072256233604) (lf 100066027552796) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 115455096930340) (lf 1433647) (lf 1433647)) (node (lf 68725987057755) (lf 765688905285795852) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050869) (lf 8560280149878373056580) (lf 17249050869) (lf 17249050869))) (node (node (lf 10537312403) (lf 1425454) (lf 10537312403) (lf 10537312403)) (node (lf 3825655833) (lf 891813887665029176) (lf 3825655833) (lf 3825655833)) (node (lf 16443613413) (lf 8707908114877520871436) (lf 16443613413) (lf 16443613413)) (lf 3244301)) (node (node (lf 1286173) (lf 8265123247394833252438) (lf 1286173) (lf 1286173)) (node (lf 17248559289) (lf 972892974609006674) (lf 17248559289) (lf 17248559289)) (node (lf 1957999) (lf 1062942977795899428) (lf 1957999) (lf 1957999)) (lf 3162443))) (node (node (node (lf 10134560903) (lf 123154966773776) (lf 10134560903) (lf 10134560903)) (node (lf 126455515504774) (lf 1044957718492545036) (lf 126455515504774) (lf 126455515504774)) (node (lf 119311441748119) (lf 7748434226463977652232) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554745) (lf 8707908131370195288106) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745222795) (lf 8043744272225569259548) (lf 11745222795) (lf 11745222795)) (node (lf 16174817455) (lf 860280998456541222) (lf 16174817455) (lf 16174817455)) (node (lf 1135030266232520860) (lf 8707610877302113878028) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 8707908148962381332554) (lf 2105591) (lf 2105591))) (node (node (lf 14429659287) (lf 138550948364346) (lf 14429659287) (lf 14429659287)) (node (lf 136902151184537) (lf 1098983324787834936) (lf 136902151184537) (lf 136902151184537)) (node (lf 16577781927) (lf 9002758786880050085908) (lf 16577781927) (lf 16577781927)) (lf 3522845)) (node (node (lf 10805813389) (lf 122604673597448) (lf 10805813389) (lf 10805813389)) (node (lf 12027736550504854511622) (lf 1044956066809110620) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13577380161132323242088) (lf 990893079265738788) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178845))) (node (node (node (lf 79174032212100) (lf 8264916047727113371672) (lf 79174032212100) (lf 79174032212100)) (node (lf 1333122668064702472) (lf 1004413777510744084) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 12691900407449987498008) (lf 8560181037701221892104) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 9445854497302812229816) (lf 7305793459875714990136) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 9731940489) (lf 102266124582956) (lf 9731940489) (lf 9731940489)) (node (lf 1378164162030886930) (lf 1004423674323501094) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 12987084341976450662432) (lf 7969822179145682452492) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 8658067521)) (node (node (lf 101715094462613) (lf 1785946) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953542813) (lf 1044957722250641476) (lf 12953542813) (lf 12953542813)) (node (lf 7449976939) (lf 8707745989688981749780) (lf 7449976939) (lf 7449976939)) (lf 3391789)) (node (node (lf 86441664369572614215221262) (lf 909832137216704520) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 128656686538890) (lf 6567671468958578475016) (lf 128656686538890) (lf 128656686538890)) (node (lf 2105585) (lf 1062960569982205988) (lf 2105585) (lf 2105585)) (lf 3260777)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 2214797329) (lf 666609717040283660) (lf 2214797329) (lf 2214797329)) (node (lf 8781650092016033906830) (lf 801715503818375176) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028083) (lf 9002812839971183280166) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7453250302387237781643) (lf 138548666662936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 101161445556260) (lf 59926403964941) (lf 59926403964941)) (node (lf 138003542139035) (lf 666609713080860684) (lf 138003542139035) (lf 138003542139035)) (node (lf 70926889558125) (lf 9003074058645175894072) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12013756563) (lf 9150548925446248644652) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 882803389875388466) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852597349) (lf 9002920912068589207564) (lf 7852597349) (lf 7852597349)) (lf 3219847)) (node (node (lf 7969822190145161560200) (lf 138552290541646) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 516151) (lf 972888576562495562) (lf 516151) (lf 516151)) (node (lf 8389533805) (lf 972868784883023908) (lf 8389533805) (lf 8389533805)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 95667175669776) (lf 13221568645) (lf 13221568645)) (node (lf 1315106069726666756) (lf 909804096918732812) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1522279352254488594) (lf 8560036922513145774088) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 16577781943) (lf 7231925411090868355114) (lf 16577781943) (lf 16577781943))) (node (node (lf 774704907278172292) (lf 1277980) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11142328850567594852366) (lf 122610042732580) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 68725718605853) (lf 891789696731217932) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527069) (lf 9003074065242245660740) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537312389) (lf 105565330604086) (lf 10537312389) (lf 10537312389)) (node (lf 8120705081) (lf 945857083193573432) (lf 8120705081) (lf 8120705081)) (node (lf 1892455) (lf 828743699055018004) (lf 1892455) (lf 1892455)) (lf 3457297)) (node (node (lf 10478164982626875818004) (lf 105012488036360) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 178127595151364) (lf 1044950569250971730) (lf 178127595151364) (lf 178127595151364)) (node (lf 110620845065368920025317422) (lf 909824986230177828) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539279))) (node (node (node (lf 13355835527) (lf 123154966773776) (lf 13355835527) (lf 13355835527)) (node (lf 2617548809) (lf 1099000914021089292) (lf 2617548809) (lf 2617548809)) (node (lf 9076798002144061571270) (lf 7231952413996934955016) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283625) (lf 7305793456577180106802) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13892968591) (lf 6862972516317008347180) (lf 13892968591) (lf 13892968591)) (node (lf 16174653585) (lf 1004403883113906214) (lf 16174653585) (lf 16174653585)) (node (lf 778331) (lf 7305676342096147333132) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 8560280157574954451026) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 123158187999296) (lf 14429642887) (lf 14429642887)) (node (lf 11585104751532957909018) (lf 1004411581708681284) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8121032807) (lf 7231925398996240449556) (lf 8121032807) (lf 8121032807)) (lf 3522847)) (node (node (lf 121506572181645) (lf 860280996443275272) (lf 121506572181645) (lf 121506572181645)) (node (lf 126457663250566) (lf 1062977068226936936) (lf 126457663250566) (lf 126457663250566)) (node (lf 1657395039200706664) (lf 972885277557686308) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3408225))) (node (node (node (lf 1138699) (lf 95667712540696) (lf 1138699) (lf 1138699)) (node (lf 58827831877675) (lf 990896931314827284) (lf 58827831877675) (lf 58827831877675)) (node (lf 136903762043033) (lf 7969903241739952013320) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056315) (lf 8117450199120411656248) (lf 2056315) (lf 2056315))) (node (node (lf 1187977) (lf 8855301941074556616748) (lf 1187977) (lf 1187977)) (node (lf 1089973376620322962) (lf 1062940778773078054) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 17248821465) (lf 9002839847275296391180) (lf 17248821465) (lf 17248821465)) (lf 8657969249)) (node (node (lf 119309428007063) (lf 2064508) (lf 119309428007063) (lf 119309428007063)) (node (lf 2072763) (lf 1098986074036666436) (lf 2072763) (lf 2072763)) (node (lf 8255266859) (lf 8560199058696801173524) (lf 8255266859) (lf 8255266859)) (lf 3277107)) (node (node (lf 1564833) (lf 945830694914506760) (lf 1564833) (lf 1564833)) (node (lf 7315480645) (lf 7453115184498247565320) (lf 7315480645) (lf 7315480645)) (node (lf 7718199347) (lf 990910671452045348) (lf 7718199347) (lf 7718199347)) (lf 3375473)))) (node (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 6509830161) (lf 122604942032908) (lf 6509830161) (lf 6509830161)) (node (lf 16175079569) (lf 909801896485879816) (lf 16175079569) (lf 16175079569)) (node (lf 16712114405) (lf 8560118003799113007142) (lf 16712114405) (lf 16712114405))) (node (node (lf 1946296333) (lf 123155503644696) (lf 1946296333) (lf 1946296333)) (node (lf 11611234445) (lf 122608700391460) (lf 11611234445) (lf 11611234445)) (node (lf 138003407790235) (lf 7231790286609372577804) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245805) (lf 8117477227315245695044) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10182728842672787832836) (lf 9298167914032467279916) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968320663) (lf 972882534818578482) (lf 135801968320663) (lf 135801968320663)) (node (lf 7315693637) (lf 8707809035685718540300) (lf 7315693637) (lf 7315693637)) (lf 3318163)) (node (node (lf 6107389979) (lf 136353804124246) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 1044946177043005514) (lf 1564855) (lf 1564855)) (node (lf 139104396091627) (lf 1098969576328445988) (lf 139104396091627) (lf 139104396091627)) (lf 3293509))) (node (node (node (lf 882786900221427845) (lf 8855274904083629555728) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 3691307015) (lf 972882532268441612) (lf 3691307015) (lf 3691307015)) (node (lf 119861130453138) (lf 7231889363602151653384) (lf 119861130453138) (lf 119861130453138)) (node (lf 66528440393833) (lf 8117396148228301717546) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5301723147) (lf 131951865233436) (lf 5301723147) (lf 5301723147)) (node (lf 16040452267) (lf 127556167467044) (lf 16040452267) (lf 16040452267)) (node (lf 8389369885) (lf 990868890009763852) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345131228) (lf 9003056051943247773766) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1677910023) (lf 123157516910646) (lf 1677910023) (lf 1677910023)) (node (lf 12416639129) (lf 1004421476508172344) (lf 12416639129) (lf 12416639129)) (node (lf 6912794663) (lf 972858889278357524) (lf 6912794663) (lf 6912794663)) (lf 3277077)) (node (node (lf 86322065875085) (lf 860264503768612872) (lf 86322065875085) (lf 86322065875085)) (node (lf 15302434948) (lf 990910671653404760) (lf 15302434948) (lf 15302434948)) (node (lf 16175194287) (lf 1044932977064558628) (lf 16175194287) (lf 16175194287)) (lf 3277139))) (node (node (node (lf 7305658333200028598407) (lf 85772107743256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046750217) (lf 860278798225293332) (lf 7046750217) (lf 7046750217)) (node (lf 9076798001593970114710) (lf 7969822176946659196936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238713) (lf 8117450195821876772914) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1224996691971784716) (lf 8264925065921484406828) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 131953073684624) (lf 1004411579695415334) (lf 131953073684624) (lf 131953073684624)) (node (lf 1827035) (lf 6789203536828359393292) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 8707854113463434182744) (lf 2023647) (lf 2023647))) (node (node (lf 48929945346069) (lf 117660629778496) (lf 48929945346069) (lf 48929945346069)) (node (lf 16845856947) (lf 945863686705791044) (lf 16845856947) (lf 16845856947)) (node (lf 136905372803301) (lf 7453313349478921994260) (lf 136905372803301) (lf 136905372803301)) (lf 3260709)) (node (node (lf 270363) (lf 828737104602660872) (lf 270363) (lf 270363)) (node (lf 6107553867) (lf 1099005860212703327) (lf 6107553867) (lf 6107553867)) (node (lf 16175194345) (lf 972886377069330468) (lf 16175194345) (lf 16175194345)) (lf 3514795))) (node (node (node (lf 5033287691) (lf 9150404799263056248856) (lf 5033287691) (lf 5033287691)) (node (lf 96218878664843) (lf 1044916484390510612) (lf 96218878664843) (lf 96218878664843)) (node (lf 1117015867454570648) (lf 8560235080896750436360) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980599027) (lf 7969903268128231079992) (lf 16980599027) (lf 16980599027))) (node (node (lf 1812111379) (lf 1409068) (lf 1812111379) (lf 1812111379)) (node (lf 2007219) (lf 1099000915765919782) (lf 2007219) (lf 2007219)) (node (lf 942181) (lf 8117450174931155845132) (lf 942181) (lf 942181)) (lf 17249050865)) (node (node (lf 101715094446217) (lf 138552827412566) (lf 101715094446217) (lf 101715094446217)) (node (lf 2072769) (lf 972886377539240006) (lf 2072769) (lf 2072769)) (node (lf 15906726091) (lf 8707836061681529323540) (lf 15906726091) (lf 15906726091)) (lf 3359035)) (node (node (lf 1564827) (lf 1004421473286946824) (lf 1564827) (lf 1564827)) (node (lf 7315480589) (lf 8559919828922833928200) (lf 7315480589) (lf 7315480589)) (node (lf 16577880275) (lf 1044956066809085988) (lf 16577880275) (lf 16577880275)) (lf 3539313))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (node (lf 1564815) (lf 1044909887320743944) (lf 1564815) (lf 1564815)) (node (lf 1695823) (lf 6789068426640514777096) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 1099008059235991588) (lf 2007157) (lf 2007157))) (node (node (lf 11476770955) (lf 113259898847256) (lf 11476770955) (lf 11476770955)) (node (lf 1053944579064430763) (lf 105014500835364) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 51133398278219) (lf 9002983960264349253640) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 8117540271112959230008) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570453523) (lf 136350985551916) (lf 5570453523) (lf 5570453523)) (node (lf 2007189) (lf 972882534281707562) (lf 2007189) (lf 2007189)) (node (lf 1990885) (lf 8117459182130410602508) (lf 1990885) (lf 1990885)) (lf 17248952545)) (node (node (lf 119309428072601) (lf 136354475212896) (lf 119309428072601) (lf 119309428072601)) (node (lf 2072749) (lf 1062958376529264710) (lf 2072749) (lf 2072749)) (node (lf 16846250155) (lf 9003074038853966594068) (lf 16846250155) (lf 16846250155)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 83572547584016) (lf 2483134469) (lf 2483134469)) (node (lf 15100813469) (lf 860288693293219852) (lf 15100813469) (lf 15100813469)) (node (lf 131956429406352) (lf 1062924286098178056) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712130803) (lf 7748542329347709157414) (lf 16712130803) (lf 16712130803))) (node (node (lf 95118293049483) (lf 9150359765465805717532) (lf 95118293049483) (lf 95118293049483)) (node (lf 1941677) (lf 111057050353700) (lf 1941677) (lf 1941677)) (node (lf 9224371956382669815962) (lf 8707529812508821061644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599005) (lf 8117540277710028996676) (lf 16980599005) (lf 16980599005))) (node (node (lf 1243008891927830532) (lf 105564793733166) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 9076653868811560468630) (lf 882810542673657912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906709733) (lf 8560280119092047478796) (lf 15906709733) (lf 15906709733)) (lf 3227913)) (node (node (lf 14698111115) (lf 138553498501216) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 1098989367538212938) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1135039063399415980) (lf 972870983906312228) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3260743))) (node (node (node (lf 4765048839) (lf 1179664) (lf 4765048839) (lf 4765048839)) (node (lf 127005875298439) (lf 1044912086343737356) (lf 127005875298439) (lf 127005875298439)) (node (lf 48934106587207) (lf 6789203534629336137736) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445145505848) (lf 8707755008982864412714) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9731956871) (lf 123155772080156) (lf 9731956871) (lf 9731956871)) (node (lf 11745468561) (lf 134153237332004) (lf 11745468561) (lf 11745468561)) (node (lf 138553499295962) (lf 6567788564747913576460) (lf 138553499295962) (lf 138553499295962)) (node (lf 909407) (lf 8707836091368343273546) (lf 909407) (lf 909407))) (node (node (lf 10268893331) (lf 1523770) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 1062954527768805432) (lf 12953526425) (lf 12953526425)) (node (lf 16040911047) (lf 6789149498030877360148) (lf 16040911047) (lf 16040911047)) (lf 3391773)) (node (node (lf 14832345243) (lf 1004384089891045384) (lf 14832345243) (lf 14832345243)) (node (lf 1468220762757849094) (lf 1062968266563772504) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 8855513644349823500462) (lf 909828284765110308) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277145))) (node (node (node (lf 84122371432583) (lf 94568200896536) (lf 84122371432583) (lf 84122371432583)) (node (lf 1333096278577676296) (lf 891794096455729172) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 66526963769369) (lf 7453367386077380771848) (lf 66526963769369) (lf 66526963769369)) (node (lf 136904835801273) (lf 8560280139982768406578) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1187983) (lf 7896026213243641315372) (lf 1187983) (lf 1187983)) (node (lf 32439284424723) (lf 1004421475300212774) (lf 32439284424723) (lf 32439284424723)) (node (lf 12986944728738600517664) (lf 7305739392490930634764) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658067577) (lf 9003074085033454960744) (lf 8658067577) (lf 8658067577))) (node (node (lf 84628054252200188107210760) (lf 123159127523406) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260044443) (lf 1004423676336767044) (lf 138001260044443) (lf 138001260044443)) (node (lf 136355549880550) (lf 7453367392674450538516) (lf 136355549880550) (lf 136355549880550)) (lf 3162411)) (node (node (lf 188431) (lf 891817738707189768) (lf 188431) (lf 188431)) (node (lf 120410416439435) (lf 630578717038575624) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974509) (lf 945866977925742628) (lf 1974509) (lf 1974509)) (lf 3309923)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 2214830097) (lf 1098983321566609416) (lf 2214830097) (lf 2214830097)) (node (lf 13893197967) (lf 9002677715489687502856) (lf 13893197967) (lf 13893197967)) (node (lf 1675405039932162148) (lf 8707628905994274553894) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 11476885643) (lf 123155503644696) (lf 11476885643) (lf 11476885643)) (node (lf 1417261) (lf 105015306240036) (lf 1417261) (lf 1417261)) (node (lf 121510733439131) (lf 8707908112678497615880) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298289549712696230074) (lf 8707854095871248138296) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161191059) (lf 123156845821996) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 860288695843356722) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 133056612319460) (lf 8117477196528920117260) (lf 133056612319460) (lf 133056612319460)) (lf 3162371)) (node (node (lf 7969822190145161576596) (lf 138555109113976) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564735) (lf 1099000917913403462) (lf 1564735) (lf 1564735)) (node (lf 8389501035) (lf 882796790993436708) (lf 8389501035) (lf 8389501035)) (lf 3473729))) (node (node (node (lf 4630814725) (lf 8264843985735028801552) (lf 4630814725) (lf 4630814725)) (node (lf 15100813457) (lf 882782499154460684) (lf 15100813457) (lf 15100813457)) (node (lf 1522279352254513235) (lf 7231871349203642138632) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 16577880279) (lf 8560280133385698639910) (lf 16577880279) (lf 16577880279))) (node (node (lf 702640716170477700) (lf 105563585773596) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 25841409253391) (lf 122609640030244) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332555816989) (lf 801717702841630732) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224653533) (lf 8707854102468317904964) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86321931657349) (lf 123156980039726) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120639543) (lf 1004411580903374904) (lf 8120639543) (lf 8120639543)) (node (lf 15906676933) (lf 9003056020057410568204) (lf 15906676933) (lf 15906676933)) (lf 3326221)) (node (node (lf 18143888187405) (lf 9150666042126304673878) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581217) (lf 990907373118521426) (lf 1581217) (lf 1581217)) (node (lf 7584211023) (lf 1098971775351734308) (lf 7584211023) (lf 7584211023)) (lf 3244363))) (node (node (node (lf 11208302727) (lf 136349106503696) (lf 11208302727) (lf 11208302727)) (node (lf 126456052375686) (lf 1062926485121916940) (lf 126456052375686) (lf 126456052375686)) (node (lf 135804250415303) (lf 8117369107938839773192) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456473) (lf 9003074050948594499626) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 13892706443) (lf 8265105201110486532124) (lf 13892706443) (lf 13892706443)) (node (lf 16174669969) (lf 860285396503117862) (lf 16174669969) (lf 16174669969)) (node (lf 138553297944732) (lf 9002758782482003574796) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105583) (lf 9003056054142271029322) (lf 2105583) (lf 2105583))) (node (node (lf 12282159251) (lf 117660227125306) (lf 12282159251) (lf 12282159251)) (node (lf 1116998273120780440) (lf 1098979471933562936) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15503777959) (lf 6789167512429386874900) (lf 15503777959) (lf 15503777959)) (lf 3359007)) (node (node (lf 121506840682637) (lf 860278797419986952) (lf 121506840682637) (lf 121506840682637)) (node (lf 118211393151111) (lf 1062970465587028060) (lf 118211393151111) (lf 118211393151111)) (node (lf 1657386792662171752) (lf 1044936275599491108) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3293533))) (node (node (node (lf 83572078723204) (lf 8855211858086892765208) (lf 83572078723204) (lf 83572078723204)) (node (lf 1400875) (lf 945837291984273428) (lf 1400875) (lf 1400875)) (node (lf 1549304248956297240) (lf 8707754990291166740488) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 9187586568371679461560) (lf 7453367412465659838520) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805715085) (lf 105564659515436) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 1044940128051331110) (lf 12550856883) (lf 12550856883)) (node (lf 15101305049) (lf 8117396131735627300876) (lf 15101305049) (lf 15101305049)) (lf 8658034801)) (node (node (lf 119307280507029) (lf 1835104) (lf 119307280507029) (lf 119307280507029)) (node (lf 16980123835) (lf 1062957277017636932) (lf 16980123835) (lf 16980123835)) (node (lf 7315742795) (lf 9002893894868871446548) (lf 7315742795) (lf 7315742795)) (lf 3359023)) (node (node (lf 1319067) (lf 909801897895477256) (lf 1319067) (lf 1319067)) (node (lf 128657491845258) (lf 6789032397843495747592) (lf 128657491845258) (lf 128657491845258)) (node (lf 1990771) (lf 1098989367538040868) (lf 1990771) (lf 1990771)) (lf 3309929)))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 4362346521) (lf 1004384090159480844) (lf 4362346521) (lf 4362346521)) (node (lf 16175079631) (lf 828737101985251336) (lf 16175079631) (lf 16175079631)) (node (lf 16712114419) (lf 7231952430489609371686) (lf 16712114419) (lf 16712114419))) (node (node (lf 1155085) (lf 113259898847256) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 122607894986788) (lf 59926403915789) (lf 59926403915789)) (node (lf 138003407855819) (lf 6124985642184786214924) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 7453376426261984362564) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161240211) (lf 8265123224305089069100) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 1004410480989077554) (lf 135802102669463) (lf 135802102669463)) (node (lf 7047258181) (lf 7969939272735994298380) (lf 7047258181) (lf 7047258181)) (lf 3260675)) (node (node (lf 3959660571) (lf 8265105228598277226574) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 1004421477716131914) (lf 516143) (lf 516143)) (node (lf 68727060930605) (lf 990883183660941348) (lf 68727060930605) (lf 68727060930605)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 100065222246416) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 1004413776973873164) (lf 1368103) (lf 1368103)) (node (lf 12470512453668972421138) (lf 8707610875103090622472) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16577650871) (lf 9002812842170206535722) (lf 16577650871) (lf 16577650871))) (node (node (lf 774704907479523460) (lf 117658213859356) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11142328850567594819598) (lf 120959097602084) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8389402717) (lf 909804095509135372) (lf 8389402717) (lf 8389402717)) (node (lf 16980549869) (lf 8560199086184591867974) (lf 16980549869) (lf 16980549869))) (node (node (lf 702645114753925252) (lf 105565330604086) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524816023577) (lf 1004418177973239864) (lf 66524816023577) (lf 66524816023577)) (node (lf 7449944167) (lf 882786895388770324) (lf 7449944167) (lf 7449944167)) (lf 3490065)) (node (node (lf 10478164982626875817996) (lf 12818571300) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1867973) (lf 1062964968028889170) (lf 1867973) (lf 1867973)) (node (lf 16175194347) (lf 945853783786012708) (lf 16175194347) (lf 16175194347)) (lf 3162451))) (node (node (node (lf 11208417415) (lf 136349106503696) (lf 11208417415) (lf 11208417415)) (node (lf 7046750245) (lf 105013292859412) (lf 7046750245) (lf 7046750245)) (node (lf 8191327264458147414166) (lf 7305739390291907379208) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283609) (lf 7453367409167124955186) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 7600842263877932630150) (lf 95669054717996) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174817425) (lf 882810541465698342) (lf 16174817425) (lf 16174817425)) (node (lf 778327) (lf 7969759128750899150860) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 8707854110164899299410) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 131954281152576) (lf 14429905047) (lf 14429905047)) (node (lf 11585104751532957843482) (lf 909834889686761540) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8121098345) (lf 8560090972305744085012) (lf 8121098345) (lf 8121098345)) (lf 3178789)) (node (node (lf 14832345237) (lf 860285394489851912) (lf 14832345237) (lf 14832345237)) (node (lf 126458200121478) (lf 1062977062656868447) (lf 126458200121478) (lf 126458200121478)) (node (lf 132507192107241) (lf 1044942872669356068) (lf 132507192107241) (lf 132507192107241)) (lf 3440993))) (node (node (node (lf 2885787659) (lf 7084369463003828371480) (lf 2885787659) (lf 2885787659)) (node (lf 10994736881380318609451) (lf 990873288258060308) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 136904298930329) (lf 8560199052099731406856) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389615707) (lf 8560172056890246201400) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319057) (lf 9150449846254446313516) (lf 1319057) (lf 1319057)) (node (lf 1515699) (lf 1062972118746890278) (lf 1515699) (lf 1515699)) (node (lf 15101272225) (lf 7305793435686459179020) (lf 15101272225) (lf 15101272225)) (lf 8657969217)) (node (node (lf 88520954912905) (lf 119861129461846) (lf 88520954912905) (lf 88520954912905)) (node (lf 16980074669) (lf 1098986069003329604) (lf 16980074669) (lf 16980074669)) (node (lf 7181262891) (lf 8707773011286746021908) (lf 7181262891) (lf 7181262891)) (lf 3309875)) (node (node (lf 1826977) (lf 1004418174752014344) (lf 1826977) (lf 1826977)) (node (lf 5033730061) (lf 7748263089678137262088) (lf 5033730061) (lf 5033730061)) (node (lf 16577896691) (lf 1044953867785797668) (lf 16577896691) (lf 16577896691)) (lf 3457393)))) (node (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 6510092321) (lf 860278797688422412) (lf 6510092321) (lf 6510092321)) (node (lf 16107962574) (lf 945830694041714696) (lf 16107962574) (lf 16107962574)) (node (lf 1135043461982863588) (lf 8707691956389057855526) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3020038157) (lf 131951596797976) (lf 3020038157) (lf 3020038157)) (node (lf 15906218155) (lf 108864469516324) (lf 15906218155) (lf 15906218155)) (node (lf 9224371956933029675210) (lf 7453151215494289850380) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 8560199085085080240196) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10182728842672787832836) (lf 9150666019036560490540) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7010591510958326464662) (lf 1004423675128807474) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315693605) (lf 8117540246923703418892) (lf 7315693605) (lf 7315693605)) (lf 3326211)) (node (node (lf 10537361555) (lf 138552827412566) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 1044946171204460618) (lf 1564847) (lf 1564847)) (node (lf 139104396091621) (lf 801734195516096548) (lf 139104396091621) (lf 139104396091621)) (lf 3342661))) (node (node (node (lf 1105927) (lf 105562780467216) (lf 1105927) (lf 1105927)) (node (lf 6912663591) (lf 972854491702034444) (lf 6912663591) (lf 6912663591)) (node (lf 133055269986450) (lf 7969759126551875895304) (lf 133055269986450) (lf 133055269986450)) (node (lf 66528306077785) (lf 8560118005998136262698) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3154239495) (lf 136349911810076) (lf 3154239495) (lf 3154239495)) (node (lf 11745419407) (lf 127550328922148) (lf 11745419407) (lf 11745419407)) (node (lf 12839492374438441861148) (lf 1044912086343516172) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056879) (lf 7969939306820854759498) (lf 1056879) (lf 1056879))) (node (node (lf 3691192343) (lf 136351656640566) (lf 3691192343) (lf 3691192343)) (node (lf 16711622839) (lf 990896933730746424) (lf 16711622839) (lf 16711622839)) (node (lf 16040927463) (lf 990873288056274964) (lf 16040927463) (lf 16040927463)) (lf 3293461)) (node (node (lf 10537361557) (lf 630578720997998600) (lf 10537361557) (lf 10537361557)) (node (lf 15302434948) (lf 1004423677678944344) (lf 15302434948) (lf 15302434948)) (node (lf 16040943823) (lf 1062947375842476068) (lf 16040943823) (lf 16040943823)) (lf 3293523))) (node (node (node (lf 1122313) (lf 7895909108658213191704) (lf 1122313) (lf 1122313)) (node (lf 3825508361) (lf 828743701672427540) (lf 3825508361) (lf 3825508361)) (node (lf 1777753) (lf 8117396129536604045320) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 8560172053591711318066) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1224996691971784712) (lf 6863008545114027376684) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1080969475363537040) (lf 1004413778718703654) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 1827031) (lf 8560090967907697573900) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 8707908156658962727000) (lf 2023615) (lf 2023615))) (node (node (lf 31337759285257) (lf 136352327729216) (lf 31337759285257) (lf 31337759285257)) (node (lf 12550758555) (lf 945863680263340100) (lf 12550758555) (lf 12550758555)) (node (lf 1117024664621465828) (lf 8117396136133673811988) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309861)) (node (node (lf 270351) (lf 1004403881100640264) (lf 270351) (lf 270351)) (node (lf 7181393995) (lf 1099008064269221996) (lf 7181393995) (lf 7181393995)) (node (lf 1974511) (lf 990900775847247908) (lf 1974511) (lf 1974511)) (lf 3539297))) (node (node (node (lf 2885902347) (lf 102264782405656) (lf 2885902347) (lf 2885902347)) (node (lf 129204361732267) (lf 1062954525352886292) (lf 129204361732267) (lf 129204361732267)) (node (lf 136354006220952) (lf 8707809033486695284744) (lf 136354006220952) (lf 136354006220952)) (node (lf 16980599019) (lf 8117477220718175928376) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422724115) (lf 117659287601196) (lf 3422724115) (lf 3422724115)) (node (lf 16443138197) (lf 1004403883382341674) (lf 16443138197) (lf 16443138197)) (node (lf 942183) (lf 8560172032700990390284) (lf 942183) (lf 942183)) (lf 17249050849)) (node (node (lf 119307280490633) (lf 123159932829786) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953428125) (lf 1004421477447696454) (lf 12953428125) (lf 12953428125)) (node (lf 15906726059) (lf 9002983966861419020308) (lf 15906726059) (lf 15906726059)) (lf 3391803)) (node (node (lf 1826971) (lf 990896930509520904) (lf 1826971) (lf 1826971)) (node (lf 7315628101) (lf 8707493781512778776584) (lf 7315628101) (lf 7315628101)) (node (lf 16577880243) (lf 1062970465587003428) (lf 16577880243) (lf 16577880243)) (lf 3178869))))) (node (node (node (node (node (lf 155659) (lf 3424633) (lf 155659) (lf 155659)) (node (lf 1826959) (lf 1062954524547579912) (lf 1826959) (lf 1826959)) (node (lf 12322920488879339945998) (lf 7453151213295266594824) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936103172250681444) (lf 6789167522324991524902) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624254603) (lf 1245208) (lf 13624254603) (lf 13624254603)) (node (lf 1053937981860438154) (lf 122606686879780) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 104576584825608357357895706) (lf 8560280116893024223240) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 8560262128882793775160) (lf 16846250203) (lf 16846250203))) (node (node (lf 10134659219) (lf 138550008840236) (lf 10134659219) (lf 10134659219)) (node (lf 134152768077972) (lf 1004423674591936554) (lf 134152768077972) (lf 134152768077972)) (node (lf 1925351) (lf 8560181039900245147660) (lf 1925351) (lf 1925351)) (lf 17248952513)) (node (node (lf 119309428007049) (lf 138553498501216) (lf 119309428007049) (lf 119309428007049)) (node (lf 2072733) (lf 1062958370959122502) (lf 2072733) (lf 2072733)) (node (lf 15772246187) (lf 765703198936973348) (lf 15772246187) (lf 15772246187)) (lf 3375425))) (node (node (node (lf 4630618117) (lf 8264825971336519286800) (lf 4630618117) (lf 4630618117)) (node (lf 10805780625) (lf 828739303625916428) (lf 10805780625) (lf 10805780625)) (node (lf 16107962512) (lf 1098953083654012936) (lf 16107962512) (lf 16107962512)) (node (lf 16712130791) (lf 8560199068592405823526) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321394720901) (lf 7084333436405832597532) (lf 86321394720901) (lf 86321394720901)) (node (lf 15906218125) (lf 122609103093796) (lf 15906218125) (lf 15906218125)) (node (lf 1810525) (lf 9002677717688710758412) (lf 1810525) (lf 1810525)) (node (lf 141304224719085) (lf 8560262135479863541828) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 86321931657363) (lf 9298023799943902789678) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 882806688410271800) (lf 1515577) (lf 1515577)) (node (lf 16443580645) (lf 8707854071681992327180) (lf 16443580645) (lf 16443580645)) (lf 3326217)) (node (node (lf 14698373275) (lf 136355548954736) (lf 14698373275) (lf 14698373275)) (node (lf 1441222253865320480) (lf 1099000918181838922) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1135037413930598572) (lf 990885382684229668) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3293511))) (node (node (node (lf 79187223900077411688054791) (lf 117657408552976) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 100067236438150) (lf 1044940126306500620) (lf 100067236438150) (lf 100067236438150)) (node (lf 119311441748167) (lf 7231925392399170682888) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554793) (lf 8560262121186212380714) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745239183) (lf 136349911810076) (lf 11745239183) (lf 11745239183)) (node (lf 16174669997) (lf 134148203995172) (lf 16174669997) (lf 16174669997)) (node (lf 123160135155868) (lf 6789149493632830849036) (lf 123160135155868) (lf 123160135155868)) (node (lf 115457138689183988937637950) (lf 8560280153176907939914) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268893319) (lf 123157785346106) (lf 10268893319) (lf 10268893319)) (node (lf 16711688377) (lf 1062950674377728056) (lf 16711688377) (lf 16711688377)) (node (lf 16040911015) (lf 7231871355800711905300) (lf 16040911015) (lf 16040911015)) (lf 3473693)) (node (node (lf 88521223348365) (lf 105012487553032) (lf 88521223348365) (lf 88521223348365)) (node (lf 1468229558850871302) (lf 1062972122102333528) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1974385) (lf 945857082320945188) (lf 1974385) (lf 1974385)) (lf 3293529))) (node (node (node (lf 684626317392527492) (lf 94568200896536) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1333122668064718884) (lf 909832138022010900) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 1549304248956297302) (lf 8117450172732132589576) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9445854497302812360920) (lf 9003056040948131495986) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 88520417976457) (lf 8264961094718503436332) (lf 88520417976457) (lf 88520417976457)) (node (lf 63225878470707) (lf 990896932522786854) (lf 63225878470707) (lf 63225878470707)) (node (lf 106390194929471084095537184) (lf 7453313345080875483148) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 8658067569)) (node (node (lf 84628054252200188107194376) (lf 136353267253326) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9224227823600260169882) (lf 1044942878508122180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136355549880548) (lf 7969876226739257507860) (lf 136355549880548) (lf 136355549880548)) (lf 3309867)) (node (node (lf 516119) (lf 891787499385962504) (lf 516119) (lf 516119)) (node (lf 128657491869899) (lf 6124949611188743929864) (lf 128657491869899) (lf 128657491869899)) (node (lf 17248952553) (lf 972888576092618788) (lf 17248952553) (lf 17248952553)) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 4362346525) (lf 1098953083654496264) (lf 4362346525) (lf 4362346525)) (node (lf 16040714439) (lf 747672307484622856) (lf 16040714439) (lf 16040714439)) (node (lf 1675407238955417700) (lf 7231925408891845099558) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 13624369291) (lf 131951596797976) (lf 13624369291) (lf 13624369291)) (node (lf 24741897609229) (lf 122607492284452) (lf 24741897609229) (lf 24741897609229)) (node (lf 138003542139083) (lf 9003056017858387312648) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 8707908139066776682552) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 136350985551916) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 882803388063408178) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876069) (lf 8560199054298754662412) (lf 1876069) (lf 1876069)) (lf 3187075)) (node (node (lf 7969822186296669536392) (lf 119860592590926) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 532543) (lf 945866978798223434) (lf 532543) (lf 532543)) (node (lf 68726792478765) (lf 909818389160312868) (lf 68726792478765) (lf 68726792478765)) (lf 3506497))) (node (node (node (lf 9463472261) (lf 8855139796094808195088) (lf 9463472261) (lf 9463472261)) (node (lf 15101075617) (lf 1004410478438940684) (lf 15101075617) (lf 15101075617)) (node (lf 1522266157846519826) (lf 7969741112153366380552) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 16577880247) (lf 8707908129171172032550) (lf 16577880247) (lf 16577880247))) (node (node (lf 774698310208405636) (lf 8265006121918684200988) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026049810471) (lf 118760074313764) (lf 61026049810471) (lf 61026049810471)) (node (lf 8389369947) (lf 828739301008506892) (lf 8389369947) (lf 8389369947)) (node (lf 17249050861) (lf 8707908145663846449220) (lf 17249050861) (lf 17249050861))) (node (node (lf 10537345173) (lf 138550143057966) (lf 10537345173) (lf 10537345173)) (node (lf 66524279136281) (lf 909832140437930040) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443547845) (lf 9003074034455920082956) (lf 16443547845) (lf 16443547845)) (lf 3375377)) (node (node (lf 51129237020685) (lf 9298240000213807661152) (lf 51129237020685) (lf 51129237020685)) (node (lf 2105537) (lf 1004423677276291154) (lf 2105537) (lf 2105537)) (node (lf 7584210991) (lf 828760191729549348) (lf 7584210991) (lf 7584210991)) (lf 3359055))) (node (node (node (lf 13355786375) (lf 138548129792016) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981531652230) (lf 1062972117002059788) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311441649815) (lf 8707664918298619166728) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456441) (lf 7231952437086679138354) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11745222791) (lf 9298140883638609985564) (lf 11745222791) (lf 11745222791)) (node (lf 12953428113) (lf 1004400584578973734) (lf 12953428113) (lf 12953428113)) (node (lf 138553499295900) (lf 6789167508031340363788) (lf 138553499295900) (lf 138553499295900)) (node (lf 2105567) (lf 9003074068540780544074) (lf 2105567) (lf 2105567))) (node (node (lf 14429642899) (lf 1572928) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 1099000916973879352) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266164902) (lf 8707628896098669903892) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473695)) (node (node (lf 14832378013) (lf 747672311309844488) (lf 14832378013) (lf 14832378013)) (node (lf 126458200178887) (lf 1062972122370768988) (lf 126458200178887) (lf 126458200178887)) (node (lf 1657395039200723052) (lf 1062950674377408548) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3342685))) (node (node (node (lf 83572548509830) (lf 9150359763266782461976) (lf 83572548509830) (lf 83572548509830)) (node (lf 32438747504683) (lf 972882532805312532) (lf 32438747504683) (lf 32438747504683)) (node (lf 136904298930391) (lf 9002902895471056437256) (lf 136904298930391) (lf 136904298930391)) (node (lf 9445854497302006923448) (lf 7748515317645549535288) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10805715085) (lf 105564659515436) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 1044926379995160614) (lf 12282388627) (lf 12282388627)) (node (lf 17248821469) (lf 8560117989505461846028) (lf 17248821469) (lf 17248821469)) (lf 8658034785)) (node (node (lf 101715094462601) (lf 1966192) (lf 101715094462601) (lf 101715094462601)) (node (lf 1532077) (lf 1062957271447494724) (lf 1532077) (lf 1532077)) (node (lf 7315742763) (lf 8560181044298291658772) (lf 7315742763) (lf 7315742763)) (lf 3506479)) (node (node (lf 1319063) (lf 1004413776705437704) (lf 1319063) (lf 1319063)) (node (lf 1053962173398212746) (lf 7231754255613330292744) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7852679251) (lf 1044950569250865188) (lf 7852679251) (lf 7852679251)) (lf 3211631)))) (node (node (node (node (lf 80273610948740) (lf 3506557) (lf 80273610948740) (lf 80273610948740)) (node (lf 6509830169) (lf 105012755988492) (lf 6509830169) (lf 6509830169)) (node (lf 15101190289) (lf 882780298319003656) (lf 15101190289) (lf 15101190289)) (node (lf 139104933028069) (lf 7969822193439333613606) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1946263563) (lf 117657945423896) (lf 1946263563) (lf 1946263563)) (node (lf 1351139264859242508) (lf 107764957872164) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 120410684874907) (lf 6272559594774731063308) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619420) (lf 8707755023276515573828) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14161436819) (lf 8855446056262632734764) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 1004411580500721714) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258149) (lf 8117513225325939146764) (lf 7047258149) (lf 7047258149)) (lf 3285391)) (node (node (lf 6107144219) (lf 119861129461846) (lf 6107144219) (lf 6107144219)) (node (lf 1581247) (lf 990902975072010314) (lf 1581247) (lf 1581247)) (node (lf 7584194605) (lf 1044926379994693668) (lf 7584194605) (lf 7584194605)) (lf 3195205))) (node (node (node (lf 13221601413) (lf 8855256889685120040976) (lf 13221601413) (lf 13221601413)) (node (lf 3691372583) (lf 945832893937762316) (lf 3691372583) (lf 3691372583)) (node (lf 120410953375891) (lf 6567806576947399835656) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150697582724241866934) (lf 7231952432688632627242) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3154255887) (lf 119857237147676) (lf 3154255887) (lf 3154255887)) (node (lf 11745452199) (lf 120952655151140) (lf 11745452199) (lf 11745452199)) (node (lf 6510321693) (lf 945832893064970252) (lf 6510321693) (lf 6510321693)) (node (lf 16980549853) (lf 8707773038774536716358) (lf 16980549853) (lf 16980549853))) (node (node (lf 1237015) (lf 9150449851752004452406) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 972882535221231672) (lf 8120639513) (lf 8120639513)) (node (lf 7047274567) (lf 891794094777729044) (lf 7047274567) (lf 7047274567)) (lf 3522833)) (node (node (lf 10478164980977407000588) (lf 118760074371160) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613956) (lf 1062972121699680338) (lf 1613956) (lf 1613956)) (node (lf 16175194343) (lf 972875381952888868) (lf 16175194343) (lf 16175194343)) (lf 3195219))) (node (node (node (lf 13355901063) (lf 7084252369413516525592) (lf 13355901063) (lf 13355901063)) (node (lf 3825524745) (lf 81370236092436) (lf 3825524745) (lf 3825524745)) (node (lf 9076798002144061571222) (lf 7453313342881852227592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956283577) (lf 7748515314347014651954) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1187857) (lf 95669054717996) (lf 1187857) (lf 1187857)) (node (lf 105564794618000) (lf 882796792805621798) (lf 105564794618000) (lf 105564794618000)) (node (lf 778319) (lf 8560054939110678544396) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 8707908153360427843666) (lf 2056383) (lf 2056383))) (node (node (lf 7896026202252887867526) (lf 136352327729216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550824107) (lf 909834883244310596) (lf 12550824107) (lf 12550824107)) (node (lf 13282196226605860044900) (lf 9002812830075578630164) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195173)) (node (node (lf 14832345229) (lf 1004400582565707784) (lf 14832345229) (lf 14832345229)) (node (lf 1035945575865442438) (lf 1062977070374420584) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175194349) (lf 1062957271447273508) (lf 16175194349) (lf 16175194349)) (lf 3473761))) (node (node (node (lf 5033271307) (lf 100065759117336) (lf 5033271307) (lf 5033271307)) (node (lf 10994736874783114616842) (lf 1004423673115541524) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 136354476007638) (lf 8707773004689676255240) (lf 136354476007638) (lf 136354476007638)) (node (lf 8389615675) (lf 8707746009480191049784) (lf 8389615675) (lf 8389615675))) (node (node (lf 1204243) (lf 9298023798844391161900) (lf 1204243) (lf 1204243)) (node (lf 16443187379) (lf 1098983323579875366) (lf 16443187379) (lf 16443187379)) (node (lf 9445746397716005191840) (lf 7453367388276404027404) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 8657838145)) (node (node (lf 101715631349909) (lf 123159664394326) (lf 101715631349909) (lf 101715631349909)) (node (lf 1581229) (lf 909835982755938374) (lf 1581229) (lf 1581229)) (node (lf 16040960235) (lf 9002956945263654748180) (lf 16040960235) (lf 16040960235)) (lf 3326259)) (node (node (lf 1269911) (lf 972882532000006152) (lf 1269911) (lf 1269911)) (node (lf 7315628107) (lf 7969624018563054534664) (lf 7315628107) (lf 7315628107)) (node (lf 16846332147) (lf 1062968266563715108) (lf 16846332147) (lf 16846332147)) (lf 3482023)))) (node (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 10805813401) (lf 1004393985764278284) (lf 10805813401) (lf 10805813401)) (node (lf 15034073232) (lf 972852292208590856) (lf 15034073232) (lf 15034073232)) (node (lf 8121147479) (lf 7453367402570055188518) (lf 8121147479) (lf 8121147479))) (node (node (lf 3020136461) (lf 136349643374616) (lf 3020136461) (lf 3020136461)) (node (lf 11611234445) (lf 108858027065380) (lf 11611234445) (lf 11611234445)) (node (lf 8191345281055680184474) (lf 7969660049559096819724) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599029) (lf 8707773037675025088580) (lf 16980599029) (lf 16980599029))) (node (node (lf 1243008891927830546) (lf 100067235512366) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 9076653869361651925158) (lf 1044940128856637490) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852564549) (lf 8560262104693537964044) (lf 7852564549) (lf 7852564549)) (lf 3408135)) (node (node (lf 10537361547) (lf 123159932829786) (lf 10537361547) (lf 10537361547)) (node (lf 1581121) (lf 1044957722653294666) (lf 1581121) (lf 1581121)) (node (lf 1135039063399416036) (lf 828755793682972708) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3162439))) (node (node (node (lf 1006706695) (lf 105562780467216) (lf 1006706695) (lf 1006706695)) (node (lf 56628003266567) (lf 1004421473555382284) (lf 56628003266567) (lf 56628003266567)) (node (lf 133055538421906) (lf 8560054936911655288840) (lf 133055538421906) (lf 133055538421906)) (node (lf 66528306077753) (lf 8707691958588081111082) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301723143) (lf 138548935098396) (lf 5301723143) (lf 5301723143)) (node (lf 16040452263) (lf 129755190755364) (lf 16040452263) (lf 16040452263)) (node (lf 139103322218715) (lf 1062926485121433612) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056863) (lf 8117513259410799607882) (lf 1056863) (lf 1056863))) (node (node (lf 5838675991) (lf 8855401025763917086774) (lf 5838675991) (lf 5838675991)) (node (lf 106115288719513) (lf 1004423675531460664) (lf 106115288719513) (lf 106115288719513)) (node (lf 16577798375) (lf 1044916484390027284) (lf 16577798375) (lf 16577798375)) (lf 3326229)) (node (node (lf 121506572230805) (lf 1004379691844468744) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 1044953873624399960) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 1098976173398310948) (lf 16040943791) (lf 16040943791)) (lf 3342675))) (node (node (node (lf 1677795335) (lf 8264843990133075312664) (lf 1677795335) (lf 1677795335)) (node (lf 7046897701) (lf 1004403881905946644) (lf 7046897701) (lf 7046897701)) (node (lf 66526963769431) (lf 8560117987306438590472) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956185305) (lf 9002893911361545863218) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1224996691971768328) (lf 7084369473998944649260) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 131954281660560) (lf 945860936248999974) (lf 131954281660560) (lf 131954281660560)) (node (lf 1827023) (lf 8707664920497642422284) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 9003056061838852423768) (lf 1958111) (lf 1958111))) (node (node (lf 48929945329673) (lf 1687630) (lf 48929945329673) (lf 48929945329673)) (node (lf 16845856939) (lf 972885284470063172) (lf 16845856939) (lf 16845856939)) (node (lf 1117024664621465828) (lf 8560117993903508357140) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3326245)) (node (node (lf 778273) (lf 882810539452432392) (lf 778273) (lf 778273)) (node (lf 6107521035) (lf 1099008059235991647) (lf 6107521035) (lf 6107521035)) (node (lf 16175177961) (lf 1044943972181000228) (lf 16175177961) (lf 16175177961)) (lf 3162467))) (node (node (node (lf 5033517067) (lf 105563317338136) (lf 5033517067) (lf 5033517067)) (node (lf 102816082649227) (lf 1062930883168428052) (lf 102816082649227) (lf 102816082649227)) (node (lf 1117015867454570648) (lf 8117540244724680163336) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980599003) (lf 8560199078488010473528) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570207763) (lf 119858310889516) (lf 5570207763) (lf 5570207763)) (node (lf 1515669) (lf 882810541734133802) (lf 1515669) (lf 1515669)) (node (lf 1594336947366314084) (lf 8707745985290935238668) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 17249018097)) (node (node (lf 119309428007061) (lf 131956025983066) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980123821) (lf 990900776048754758) (lf 16980123821) (lf 16980123821)) (node (lf 16040943819) (lf 8560280123490093989908) (lf 16040943819) (lf 16040943819)) (lf 3440955)) (node (node (lf 1237135) (lf 990866691188293640) (lf 1237135) (lf 1237135)) (node (lf 6241689613) (lf 9002641686692668473352) (lf 6241689613) (lf 6241689613)) (node (lf 16846315731) (lf 1098999263142838308) (lf 16846315731) (lf 16846315731)) (lf 3277173))))))
set_option maxRecDepth 524288 in
private def p27588 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc827f7c4d10dee139a43bcfef066221da7f7c87f065624ca7f6c19503653fae29285629fd308443ee81b30e971e4c3a54fc9843a3f227f3c227031113ae26884ea9fcb00cc1dd4fe389ba136423b4fe18a86158a7efc5b70b6a14327eec39b02920c72403c809100d21d619b832d066621d27edc5430abd3f660268fd78062019a7eac2b705093f4e15f85db05b1344e1f984011a253f4636586d30d753f3e01581211f9b3e5c1d949378c063f3243dc93710f53f3608b843c9f972244030884c9f93134437b84e71ea60e9a7e3c035053601c27e2c1ed03ee06223b4c56f00ea13fc13b87e70f0a1da249bc331065624da441c1f50406062243dc87b0652220a7e1c10d087d3f067db8fba9f7f004c0334fbd89ba136423d4fbb809a09327dcc4db09ba10e27dbc54b0a8e1b8a7dac21f03113ece086843c9e7f1bec79f487790ee0ca443f4fb1844e06427d7c54107a53eb62a182489f57161c04882888b8317042df850c9f5301d413c4fa788c6349e23089849a1b34340b1815f19313436675815d193d33de67b8d0d19f60fcc6934d0d99ee34341f88cfe9a2314541d94d0d87ee33de6888d0d07fa33da71ccc391a9a057c71c4fa58da61b243374fa38dce1a5a756c3f907ea3ab27d0c1ed03ee062a3cdc7d10f353e7e0f681f703213e7607f80291e5e3e6e79481208e7b1f4439e4f99866e18327cbc79d0e7f1e1439f4f9587fa0ffc5fe4f938a0e14243464f918a06141434648558a9a21527b7c5250a863dba7c7c5af0b2a173a3d5c6eb074902a626886f309d1029605480a50f56014400b4f8d8a3a15bc03a8f4704ee3c3c3aa4f8b8ee21ce27c4cf6f0df21b8a330c16302be3562327c64f0cc21b8a7c3c15f02413e16161808b01a60faa7c1c07f04ed3c462f880fd0c1e3c441754771901e1dc27c0c5970b26246a7bfcf7f04ba095c6c64f7f9c2a094c6e041938326148428e8eb28327375c28c8dd8831f063c0f781929efb045c22047238e461e5a773c38f1dcd3dee15f824a914311844504f79810e0fa27bbc1a1033e0fa23b6c81b0ed93dd63e98745902a1d127b9c2291ee3052c0c84f6f8cfa19ee33d850c816b15fc2e240b18162003405a4f6d810e0faa7b5c58307ce1a0c2864f698a4e196c2af4f6783c6036a7b2c08707d93d8e37c86e30cf6160c2864f618a4a15ec2d14f5f89a2087477384e91ea71e3c3ecc7db0fb13d3e01a8f13002d19e60a48229067e06420cdc67903360d4a344c3990d123cfe2da86e2877300e41dc4f3b81fa048a78ac53b008a0f223abc7570e4720443914e7b81d601aa38dc50f1cf63a1c2948dc91ce200b438d82331cf63a1c6e485251d1214a4738840119d6140c59b8b3b051a0a4479d8f151e9e38e470b828706ba094c15c8c5b005e039c7a980e904123bdc033471b8eba1c6c3cd8f3e9e9303ac0564f3f9cf63a1c2948f491ce13ce60d584cc9e2b140c14682911e763c5471c46718d021b8a336c6710d9619b273dce7b18b609846e44e858e1e1e5273dcf391d1214b47388f3f054a39ec67583ff1d0a3d762f28f5b8d72169273dc00d010e03a473d80b507e2075c7424f418a020f4a79ccf3f0aa2162c7a08f390a613d6634a860e9e7f3cfc7388f5580660eda7a7c503051a0a447aa4f47804a3d1a79fcf3f0eba1c6c3cd8f499e92372279fcdc9005a3d3c28782331e7e0a3471c828f19d63d460178f509eaf087c0c64f55851238e27a9c04b0092002c073835d04113d4607580ae81cf072c07380aa9e9f37240268f509e9702b41c180ae9e833d2c6e4852f1ce200b42878f4f04651d967a087649e9f3d3c6e4852b1d12140c14682911c720a1c15b8f5184aa385a79fc50104aa3cfa7a7c52f1ce214ac74483f3080239ec0438cea9e9b14dc02183c69e971d7438d879b1b9214bc7388f49805a143c1d947178e2e1ffc3074f47852a08ca7a2c63502aa0c827a1c0f300d53d0640787949e7f385c79ec2b704953cee14882951c7202146754f39801a0eda79bc011001a01aa79ac00d07753cce0ba816904110ef628283bc9e6303fc0914f2f8a4208ca796c63502aa115a795c5ef01fe10ca794c75b0e771fc439d4f278c8e194c3714f25827e187c0b286450e861f6c4054f238cfe1282038c085015501be038800b00dd3c862ae8f1f8c9a197c3714f1d86223c6e02a824c9e33161c04883ea9e2f021478ac2b7050d3c4e084810704113c463b8880f0ff93ba626f85c308251eae0dd81c7014a082408380ad002e06ec0e38ee88f4f1f443d3479f901e1eaa387c70f0f3d3c3e40787649e1b052c10447bb8e2e1eea3f4c537078d1c4e38987e88ee71c5c3b947a18e261e82785c7ad100a1ee2784c52907753c1e29783bc9e0b17a42b04f03996214a465e4f0199260bfc6574eff81be3bf63eb87338fee1cca77dc221014e07622d4c14f02a6005a2d2c5a90a06169277cc151029a005a77bc147028a005a77ac0b701b9215602c824c874f0e3c1d342c185820a0a428c85510a6117c4284ef39de639cc1fa8e7c9de70fe41ff8e6c9de3087c0a481909ddf067c0d083ec9ddb3bb474084011cd93bb61fd83f51ced1b4636886cf1dd70144774c05504113b6e76d8ee90036007c6494ee99db630040128be29db70074011802917c9347668e8d2107fe3b6a68ec40107fa3472773c21d0749) (q (ReplayFast.packedGroup 6 0x2bc414a8a1ca18714bc7f250c18be2183285fc5291fc942f61ce839701e642ee2f482dea1730e6c1ce903d809a091a300c219207917f630085fc8d3319dc34c50b78a5e403a835c0c120d542d60a5818aa167069c34584a0a1631c043355023a0460e92857c1950cee0d4a856c22509ed050e3118143061942ae137905e903312ec40c50a98a460eca7a7c0851e9d3e06630815f1ac126be4d78f81122d429e197813d0c420c324d7cf810b3226ba852c88d1f4f3e9c4bb50a39f56129404690a18346005a84fc15508b5415610b90549d933b244bc846511113b2622f846111213a6e67b87f51d3610047644111822a0444104509d9d8a34841fa8ea8919f12d425b84a9119d3a96019806c9a3b347475248c9896a12dc464509b8dde085c2329054a1330d140c4509786aa42563be8788a04315f41434567843a40822b2c5650a02159a40ec20d0e6a1d2440e509381360834830d0611dfa036a38fc71f01b51c6610d84d101ba1cbc39987190fae056c2755091805e02aa150c2a10b49423e2c28288a11b0844830508b8cea1a62842d085036542260aa8458a10f052c22c4f3b8dd23cea3d9c71d0f651d2e3a581b4a10b1d243c04819832a19dc40c81b4a10700d405550818e2a1d9a83fc6c10d3141f60188ead002d41ee0a4818ca0f30e9c0da90778e921e3a827c0b901b504ee82783b2827304ec09c82e90ee61c4283ac19d033e005a3eac5f91f650c5e104831705851c7e399871e82cf13ac3ea8166a0e71bac09650718dd640f23d7c7af080d41be31686e2a0db0f6c835c5b1080d17f62fe86e2a0d31e3c3ec84eaa0cf0e443aa8232a08708348219060a0cb02dc06d50638db20b0a830c4b90dd213a282fc1950cee0d5282ec57d05093c3626e8f0ca0b71bac1d3869920b31f8c3c4412d8432027481e4127825a049c00b505788e23dc2797c21d1e5d415627587d502c9414e01b83b6a0731bd481c505183c640f2827c75f0f3941360ff8188a09708ac27b5011874a40440b250499df20c8a823c20f09723cba822c4cf0945410e0ca84b904221f4c3a2809b036941060a48320a07f00d4056503d874e408c06d503b8b5e40e681490378ff6173a40cc6990e971d2c40c4cd599aa0a54724503583e207fc0c5503382920c8a818c543205f01341254f3b9e7613a2816c543049540ae29683b49fb704fc0b247ff8dd60e9a3f9c54d07a9174e15285a4856719dc3ff85af04de1fcc3b6877b1fb60aca2e6c5d30d7a1732814c20f204f1bd41d350258d321b042e750238e6a1e3a810c6f7074d3cbe37b8f2ea03f1ccc06e501d8a4e158a80dc7e50ba140660ca81b4a02f021c0595015836a3dd427450138cfe128a3fdc7910ff540463a1878e9fb7078c1aa4f8f9d5a01aa7c6c4e91f0f1f643fc4f8381e601ba7b3c5b105693d7e2a18fba9eb31eec3cc4f3f83fe064279dc6990fc61f4a797c3a71e4b1e3c3ec84e89dff018404c80de9deb086c04e8eff09d13ab6024804b041121ee38a874c903f14942af481d9ece06d240dc1eb0fbd1cde06d85cf0e6e1fea033c01100cd205628f9002902714947ed4811817203723c1c7830fb9029601a80a4901f118c7924805803a3e1a3ffc6e71f1d1fde28c8f58871f0e3c7af47f587f63ab23f8c0211a2119f633e8f3e8fdf21d443d47ab871e1eaa3f3c2951f191f6e2ba8f828fa300a479740e7805e039a3e4c02b1e750e560178e7a85670e54159479384323bd2274c4d109d10c361c9830c856b0e5415a43a5871e0e921d1c38f07450e861c783a0890f134c243440789ae101a38ec7930e391e463c987908f071e4c3c147378f261cda0f5c7db03d51d263ed87488f631f6c3d847858fb61f2239ac7db0e691d0e3ed874280131e14004475f8f0a1d7a396c7850e591c9e3c287268eef1e143bb47158fa21c523e6c7d10f991f1e3e887c68f7b1f443de47e58fee1fd23b1c7f70ec51f8e40a88128efb20543be476b902a1daa38cc81b0e311ebe40d87ae8ef7206c3bd47e18fe21ffa3e2c7f10f891eb640287ac8e57201439545b3902216ca3e1c8110f851d4640787508723203c1c847b5901e1ed2363c81d0d8d1f7e40f86c68b671fbc2d944ff8fc613fa3a9c7e109fd1d463ef84fe8e9f1f9c27f474d8fca13fa0f5c75103d51c7e3a781ea8e3b1d4c0f547198e9a07aa023c71f008d002638e80088e2b1c6400447118e2a0022386c71100110e46386800886a70e441a9435587220d52273c4d109cd138e26884e289cb13442724ff789b63fda7f7c21d1fdd3c8e26d8f229dcf1bdc7734f7d8c063df27a3c51d1e8d066e1c8819aa01f00dc1dd500d80720eda161c39d0585104e26f8412893b136c24e431f87360c7a191c39b06450c961cd832486cf0e641b342c181120b0222dc4dd08b5116626e845888af137422b431d87360c72190c39b0641114e26e845288ab137422a44f789b213da252c4db0949128626d84a0893f136c24f44a389b6128a805c3431fe13cb626e8f2c9e8b0e6c7a25009806e3c227c5c0391e0d20261748f8b02451f563ea874190121d02803c02b07651d8640487608ef320243bc500580a20822801c60d20030ecc3cd88009fff03f47e74ffd857202241434ffb8e7a20027fcc54b0a8619a27fbc1a51e453fd602c854d07ad3fce06780cb002d3fc61cd862b0292) (ReplayFast.packedGroup 6 0x42c17949e5806205f403449d58c7a25c23f7c39b072e1fbc1a68a908e9b1d345b38a97217209844ef474d93fa43e44ea85f122461d3454e826121f22e141f989e513d615bc8888b028e9b448c3a68abf04c244523a6d1230a6e17c41cc839b073a449485c89c70086091c12480110a0e0a2c544856f07e61d3455187a7222e0faa892c5f107320e6c1ce8261048e092485c89e50022141c2b7828b13a527564ea9125163d449e2c6875093ab2754892c39907360e74894824693fb0e641cd839d13fa44944ea91272253004c17985090491449e1cd839d048d27561cd839d151a091c026826113a944965ec82fb163d27f64fe8b6722472f4c88d91218802291a88fc75f1e8d4476042828aa2370e741cb80f122330a8c16b5117880a0f1a889c4ed084d27f688989fd2172277a4fec9fd222b42e450349fd87e627ac88889fd0ade44524fec3f313d627942f989fc93d742e44f549fd87360e7412382492172004428389f107da12241fe89fc93cb0fcc88b87530f4243e41cd839d048e092485c803d0022141c4f289eb07d610143f45117a1f20e6c1ce85330a6e093c02689e4a22b42e44e95113a1f20e641cd839d04c2091c1248a97153a2afc01e80110a0e1424299828b151215bc1f98aa307d610143f487a10ea617cc554839b073a0ff42008ab5142e1224043843f07da004c283824ea2230e641ce910f8b0e0244145510185ce0e6c1ce91010a020922886c56f0ea1442e28383eaa2034404173510981fa44147fd8804a20b144c88251078f761e92882c5f121f5440e3de875ca2030e6c1ce90ff8776002c12350f987360e742a68059049d2d2e5a590f9179218fc5df50f98c8619045ec4b4b966e2d0431e8b4a95e30e6c1ce8fac95ab141c008824e94b715ec7b24a1d8a5a0ee2173c2e714b628748068ad495db01a4573c01101592a1614682d6943b2a1457383fd07fe2bc450e8ae3873a0e5c2f282a705bb03c416e4acb854e02ca542cacb05ce296c5428ae315da43848678ad4a1ef149c78250cf805a148c86750f38bd2107286cc0f300d1433e09d8232a18b1e6c1d94af78a6e0f0a571c2e714b62a1428b8acb201a2b5401682330eba1e6c542802d0a2e0eca56fc4891ec92b462238acd809e0f524e6c52f0769250e276847885cf2b7c542802921b22b9c4e687550eba1d6c3b8873d0fc2048c090894305ce2bdc35b830115a205848628ae285cf0b9c10790cf0c1e18343758335074a2b443c582f50ef22b3485382e8a18b2b7c542802921b22b9c4e6875d0e7a048c0d590fc939b2b2c542802904661f44287852315ee2b547f289cc95972a141cc8397051a43145658291051e2bc450e90eb8d72075c1c550d9950a0e741cb90eb15ee43643e8828d218a2b2c148828f05ae0b645788a1d0bc203a487950d9a1d62bdc8678a850a422b7c014875d0eb61cf43f090d8a1d743ac4e6c9cd150a09741808ad0a1d72a14014839d072e430c56a852321d61d74119828d218a2b2c14782d701d22872875ca8515be00a439e812307fa2bc435a90eaa1eb3e6c11950d98fee2bc4091860f0d1e43aa477c5370ea10b9e17390d911dd0b9e54282e715da145c86c90f7005208cc3ae873d15be048c50e81ab21ee06bc57390f915aa43d457b82e715da2a1428b90f721b200a4119875b0fc2433c87d8ae30c1e1a3c87ec4ed099d43ee31e860ca1eb14bc7f290f4a1f3287487c82a5150a0b9c576851721b243dc01482330eba1cf456f8399072e100457883ff15ce1ae41c581ab024543e62008af0a1ef296c17f8a8505ce2bb412f8ad0a1b32a148628acb051e2874146839d072e436487a50f3a1e62bb287ac2e715da2a14879c26113990b9e542839d072e0b9c14690c515960a448718af0a18b0a3454290d721a64312875c1ab07320e5c0d78a1d05520e2a173c2e712872a142918ad50a1e0ed2304c4ed098d0b9e8758af70c120e641cd8397128624d417382fb159943c62fc861ca1df149c32c861d0a12158a304d0eb15ee2a14304802904661d7439e87550ee22b7c1cb812106020bec5688acd02c20ba4571832f0cb22572477c397054623ba875d0cf150a182401482330eb61f843ae873d21d5433e2f890cf159943ae3048adf07360e5c875893495bf03fc07e8adf21d22b32875c60d150a00a409090eb065e2b42876c529076943ae542802907360e5c30681210c7205641a650e987320e6c873c1170c060bca872c57b0b3d437e151838aa19f0e641cd85ed0bde0bcc08b8ade8c13182486782a31439433e52d90df219e2bc2304ca5b21be2bc430490cf1439182652d803514b6437c57882f9159a0c1457b85f1150a148417f8ad107320e6c1cb81d121ae0e2c565868f0522237c196860910061d7c7848233005a2b5286fc39d072e437c14690e38bc20b6286fd0df05f22b341828af70be22a1429082330eb61f8430682ff15a20e6c1cb82a521a9437e5428019005a437c56a50e180723c2286fc5250775437614e90d2a19f100456a8529219d436e1ce83972175436607482d6a1af0e641ce90cca1ab0cb446f50d387320e7482e4f998be203f486982e90eea1dc439e87fd1f320482869c32b065a43460908ffb0c19433e20083b915a91d663958758a19b021414150cb8a6e010c1e450c98be6041421850c7846618343f0875aa18b))) (q (q (ReplayFast.packedGroup 6 0x28440af8c8f1246308a508c0ff125e380c4efcf9b1e8d24be07f85ef086224963df873f0241235e46b8d071bbe3ae475d8c6b052a057c7ce49238bde0a5421891030fa1235e222845d085225a422a814b110e057c6468c8f18462fec1fd829511ae1d743e848d7888a114c22a86d903fe052c46b83eb110e35cc0af8c7491af1ef43d3840508260f141e183ed000a13f42418434915318d484f48798a06140420483d3101700441f54351804a007c5f7423d89123f0a09dc2a907320e5c8754101820204ec11e826f16bd09ce32c86b50bc227aa137c2e704a209541298b2516ce202c4ef423d945644a457f807b1622298407e82e7073a0e5c508887904de285c492830116e608f414682a907060e143e88b6d115224bc3aa820f0d2a1dc41a8423d8a420e741cc892300520b9c46b827304e208f250bc26f046e0b9a137d12915fe0a8c1374a118be22dcc180887988ba2984173820103e60e6c592818d061621e209dc10100f604ec508487982c221e2508c2e704aa094c52390bd137508f611d823d10f524c60eb88e2923f03a403448e385460b72404c20f20f10b7607880b082770b9c09d825522520b74584413b8276448c58f82dd873a0e5c15185e905b904ee17382551012238c09d8bd9101224c4151891e86a30ba4175830b06a226e60da90770f5524c61ce8397051a0a448718bdc827703f4291802d05ce0e641ce85f102761f44146826f047608f411b892304e209cc43d48e3a24629e415188e314ce247c1488a7d0bc23d8248fc26f05ce0e7411b88d691c70e641cb83f307e229f48758a72901320241738399072e0fcc4dc82a304de0c2c1808b450d6a0e2c0eb83f1167909be1cc839b073a24c448f826f11c526e6173830104a22c32404c80905ce0c041288b2e9013234c40482e7060209445a248098d6a202241ac105106926d6291802d0465234e14890ce906b17cc2194809854e14ac2bd85a68fdf1e44406478585d61ddc3a746758de20e92085c23711a5040603d8a9702022a445468399072e0bfc1808a55158a03f401585f10cea1e14400873d024606ac085838a8f0b147c0158399072e183c347838b03563f3409146758546285a136c409010e12241f4410b958a17c428f802b0d1e400430741038a06142c30e4101951a0b9c1858a17020213ec28d851f157e2b141cc83970d6a0aa41c583050356295407e802b10110406546810b05ce0c2c50b89b504da040c08080f1071a0e6c1ce8397123e24d441a80b704321c7a136ca55142e03c4173830b07360e741cb8305158a17c417487710ffa183c48f8835126a02dc10c907082172a34173830b142e03f4015810b155203c413681210e721dc417485ed15c62afc1fe83f3156a2a8c244843f03ae2702136c15902ba01bc4e3410b805603f4173830b0be60ba43ba873d024604840d5815902ba271c07589d280f701ec33a807b142e042c8948a88821701ec8748aa90bde1e1450b8a97150a042c52a839907360bcc00780f7002a004c015826d0fde2afc52d848308661efc39f812303562b2a3f7c07b21d22aa42f78785142e2a5c542810b14aa0e641cd82f3001e03dc00a80131372183c34783970fee2842136caa90bde26e4306863904da0b9c36b86e1154615d43f784ff153a14cc29c85891fd62aea3f7c63900561cec09081590fdd2a7617384ff0a6614e41f9850d1576149455f49b9805617bc3fe88010fc21ed439e84310246110c0d580b3153a26e41538abe953b0b9c2b4850709fe0f5429d8a9c950b43a455485ef0a16141488e8a89150a2afc5768bb10c1e1ff43da843309063d94551857516812ec6347912c96830b9c3a885391576178415385a2950b2a14576d11105f22952542c50b21d22aa42f789b91002183c3478a84937317bc4dc4a8587320e5c34a8a11956a075c86f49b98f7a10cc24183f31eca2a8a4d9c1ab1e611e1603d87850a3e2a5a3c2c07b0ceb0bec562407b80f6148c29082fb16e501ee33a82f922461e1401690e905ce0e741cb89b321b626e45d88a8504a201ec5084a8585ce2f6417b8a2584a22d02508ca850fa1283600880ae93e31424282856293a700bc57649c1801e005405649b3a1b629e2407cf5908611e1617382510cea0be4891878490170e6c1cb81870cca0d323c2c2e704a61e1450880e913811e163c282f514491e1617382530f0a03a44ec82f714191e161738253005a43a43c2823301d226cc03d89f08f0b0a3486b82e704a60e741cb80e905b2280c4e985e10522281a33ac2e7090f28ac88c8253225d01ee2f780ff05ce0e343aa875d0eb61ed439e87e1086210cc79881210c1a183c231861f027e19d4259819704161b94322880f101601043c281eb072201ec243513184a22c92897c0e913bd44661ce8397223144b6282850b225944761cc839d223944b615385a6a25718fc30651298536435a892c0f10159448e12a82e6a22f0be453051158e1e0f1a87fca2b051e2bfa4f2c04d13c92bc6124850121fd1d362fc843c85cf0b9c578874ca22303f407f8a8d21d22aa2391c72307652d5603a807715fe44445aa510187320e6c1ce8ad5850a2b54141474da2021d3487cd0f90a2e145454b50f996ce148c55d474da2020b9c3a68b85873a0e5c581c2a50bca0b624fec5070b3d27ae295861d0a16167a085c3990736) (ReplayFast.packedGroup 6 0x136c26f8f7914ce292c2008bd695c7137c26c841e9597136426f841c958b2a741d24ab59f0e1742554c3a905c12a8e37a83a2953b406c3c64697a0b21a5a53cc63909b213742328fa694e701340364a239446292c53c8a29143609541308a1f137e294e026803102f64362511ca73147e292c28a8a1500560ecc3cc87e1153a294c53c8a29220a0bd45114a9d949629e41808a2894e729cc5254a8589ba136c5424a8d81fa3f3c0ac8fbc951317e47dc4a85821a10ea53ec63908f529ce28a8a7314f228a450d8261137e0ea40c382ff06020bd450a8a53144603f42f883b320061e5431c8771069a0c241744a7984be286a539c02d1435299e26d84df14b715ec1f34a5589b2136c35c84c4942f013c1e844c38dfa130c8564a118976026c10686e720a241e23f9c4f907651ef615480b08ce301643f944318dfe19ba1e0c6fb0ce108fe28990fa83370d3c14441418e7a1ef40908463086102f614a87d0808f1d4403a8f0f1f5209dc3da8391086610c40a080bd047e0f040cd877d008d26ce1478c40925f0d5c7d549258f7a1dd23f4c00907691dce883842c8ea70d5c144474f8afa168a39dc2b720411c462f285a28c130a942d346078af60faa2c7c2870a0e092a01cc58707d9002601b803300720ec4297852d0a5200222c6c4ed0839017e240805f0dfe1b8a0c2c18502e60822287c2611a85121626281a1099d0f7e26284cf0342129202fc4810c5211e2004c00d07be002402f848504c2324a242c48509ff09846a044858a06143c1308d43090a34dc43c83fb1a7112162f7853707f6100c69c8d3d07da0fac24184051e9a1e943d087e10f761d4c216858d0886111430389731a7618e425f8476861f1e841e3405f8a06143c6058c01181a2f8c2f78f470eaa1d6c3da87e10c1a18fc60282f5180620d424183ed07f6301a004c5030a1e140400c800d001603fc00485ef00be0c3c6128be5090a1efc3da873f0ffa30942f78f310c1e43ec3fb81ab0d1e307c87e8c20890b10cc24183ed07bb0fec60d430f8bde03fc1878bfd07ba10c4219844309060f541f68bf117e614dc2b6848509fe2fe43f0873b0c1e3cc43478f3887bb1efc3dd87b50ebe1ff43e8860f0c1a154c2c784fe861f24bc18785ef01fe10c4219844309060f541f68c6d18ee14dc2228485190632241ee84ff09da1cec4d984c6861f17bc07f8a111e8e1d543ae875b0f6a1cf43f084331e62183c87d87f7090606ac34784cd18fd017e28785010e9e0c3c13085ef01fe140c287850100be1cf43de88051e6206ac0d786090086025c38a405f9002017c2f7860f0c1a1c4439c8553224d1c4640085ef0c1a18e402f860f21f603fc09081590ee61eec3884773886210cc221848308fa0fb449247118aa6163427f405f8bde03fc6de825b1b3209341258309056e0ba46d587750ee601d439e805f0e210c3e280826104c6096c1878dcf142e3662187c25b04c617bc07f85030a02296c3f48a55061e092c6e182ab056e0f5443c8d9f0886371414987db08621ef43b34a5b8a02093452ac2f51b151fa602183fb14aa0fb41f58483080a10cc88387e894ab37141878d8e8c1310c4219844309060f546ed86091bb924966fb892387f6379a3a7c74f04c224944914a17861e0932491c5ef1006183431f8922924b03fc39f812102ba248e17a8cae8e9f17bc07f825b04c232a46568cbf049a092c18482b705d232ac3b887770ade1ff43a785530c1900260048cc104c22ffa004c0091c0a09846484009803200340048c2701fe140c1fd840318f2322c1f683eb10f2120c2028c6f0a6e248c2218445190a13b423c815913bd248e08e83c280130034004826101fe140c6fc83fb1bda0fb41f58879090610146f1844500861fa408ed107085d002607f85030032003413083fb080637b46ff83ed07d621e42768483080a378c29b8043078e1ea43d2873f00121eec04b842f023a110c0ac847891af164c4b743df8a06143c2808019001a002c49188d707be3b947018edf1a5a323c7a3910301fe00647a3875d0e7a0484091815902ba06bc7488ee31286110c21885f305ea399a1efc0ff0a1e00642f783df1dba37d468f829514aa1f44219875d0eb6120c39e87e11e62183c3fb81ab0d1e133476c43df8a06143c2808019001a002c1ef8e01191a34ac492892f8f7e1cfc3af8f31013e1f42492c5ef01fe0064006800b086210cc221848307aa0fb475c8ecb008601dc49743df8bde03fc281850f0a0224947818bfb142e24bc52a843309060fb41ef8d0e94ab1efc3da875f0ffa1f442cc860e942f03fc0218d0707aa110c21887bf0e7e017e02f8120925f17bc07f839100121ce43fe87bf024218342188159125d249650885ef01fe249421887bf0f6a1cfc3fe8f310c1e1fdc0d5868f21fa37ea492ca110bde110c07f83fb080637a46fd83ed09da120c23c843302b22492508c5ef01fe0a547ce87d102b21d543ad87b50fc210c4306892f888618e423e49239b02360c69f8ca30bde3d1c3ad87e10c1e183449186950c72110c6bf83d51ade11146bc84ed08ed248e49185ef1e8e1d543ad87b50fc210b430784830d1e1a546bf84ed0989248e2f78d791e8e1d543ad87b50fc210c430681050c82355417a8d5e91af235c1ea84431422248c646892f1dc928466968bfb125f057c497492381fe)) (q (ReplayFast.packedGroup 6 0x275c5478aad113e11142f98105101d275e28a802d07661e543da826113ea275c22290c8913f1fc44e547138aa20bdc5db44418db61544367866f0882310451f444192e2190c6208a2885ef1c4c1de889f009a29e409185150232080c0fa80f300de01ac0c6800f08820bdc7e780ff01fa2c62543c2a32121274619f818c8883137426d85f908811c4e53c81230a2a00ac1d987970e26274454385530aae0cdc1808b3a950f171c44f84d909be35fa4e8c4d909ba2a0244fc4d909ba227c4e88a8192d211844b649d1824627ec0918de6913f046409181f50406227a4bac1d11f8d048e09189d112ea04645ee8a7993a20c0459449758aa21ecc50a8a8112ea28a24e8c25f04c62a6c86189ca824729e412f89d1188214542a88a1b0f66008c07f83b30f3a1cfc09184d909b606ac5978a8694f30c0453c4a87943606bc55c4a79952a15446208a290f66008c28a83b30f3a1d7c3ca8f0f077a09844ee804d14f23d1c5a44a7d85320adc1ab902f0a0e0a1253cc52b054a1ad463785070af615f41258b3115fa0aac14787da943f14ac2be8ada93a32a244e883011669274612f8aac9337056448fc02f009a247a4bac3bd152a09844ee8961805e013473d43db856e0a0a1dec551077a1ecc6208a1e877b2b3c4b08ad90a2a3f3c1de8afb07b62b940ac8fbd0cba2b4c12f8a86877b258456c8b7d0a2a0ecc3cc87e1077a2b8456783db15ca17bc7e7860d02b229f24b0c11907b62b945ee83db15ca1b3c26c84dd0db615445b58477069219a21dec3db15ca0ef456c851516fa0ef456c84dd09b211dc5448fb90c722bec2f6900287b72c5c10181f50aa211745968ad907b60464590899b13a10f6e26e84db09be1ecc50a8a1f150a29e45708add088a25841ed8974965b2df428a8b1709ba0ecc3cc87e1165a2b84647c44512d12cb626e84db16592b3e26e84db01fe03f45708f7d159d2e360ac806896fb00b45434b5380020eca596cf7d15122b3c8828afa964300cc22e86cf0db61544783866712e22bec31e8ae4962f2c5c550c4dd09be2a8258fc0f11f8d2c5e7488ae381e62b8a56dc6b5054a1682546c1d1210527a601780851e91066e3b8875105d615a40cd499b82be227e0c588868aa714dc29c85331642227c5be855316a62cb456d8a1d133627a250ec1871439266e1308b1e8aa7266c29b8539113e2df459084f909ba137c2a98b8d0cba2c5c7fa8a8d05ee2b3a58bc99b09f22c8429b8539113e2df42a98b8d0cba2a3417b8b16951b2a345be4553933600ac2a94a1780560ecc3ca877101fa0ba48538fce8aa713e427e8552933714dc29c889f16fa2c8427c84fd0aa2285458f8a81005a2e342a9c5532005227e4cd85370a72323c5c6863d08ba1b6c2a886cf0cce2c8450b8a15163e227c0bd8e9184c227a250bc99b0a6e14e46478b8d0c7a117436d85510d9e199c59085330232227c10181f503160cec50b499b8db611742a886cf191e199c4cd4df980520482647c30116412f860e984c69107220c5b54bb785fa28525d3c4d909ba0464441847a942f285c7dd8ada964314e429b8b2104be2c7a596c4dd09be0f3a4f4c4dd09be27a47fa89d09643137426f8b2d1fea2b4a58fc4dd09be2e9a585c085050d2a0632e8df88e4f1c9c3d44a23942a1ecc51184231f1628ba511c7b30846288a50ec04d1d49108e26c84df0bca108a50ac7b318822852211c0f108452716288910c8f671ecc5338a1d138a1ecc5a284011535287656189c58f66292c74889c5150228745858a85176d287626e84df0a7214dc50e4b0b9616145c26d84df163e15a41f34b0b97622c2c3aa8c8a963f1d442f985ef16420bf45f049c594962c7c26f84d904c2323c4e24b1f8f66292c26d84df07ce140c20083b904c2097c12a8b1e96170a541478b0a9d23299c3d94dff8356131a642cc850f2d2e262228b2c963f278c5948a5315b12bd60188f42943b2e247fa8af48f67287458f87b29a7b15f41444c8f81e6107a5d3c5390a6e2a865438ff5154129ae10e86f7074a3d4c7f74a1d8f6629ac1fd8a5515011ece6478a1d1a7a0fe45258ba70f6625c431f863d16622e546fcc17f1f791ece36786db17b2199a203c7b3080d29f626c84dd14f92d4e26e84df0a7214dc56c8ff516a5379e1308ab296fb137426f8ae51fea2df26eec0f31fb12e3626e84df15f63fd45c64d7f81e610926b7ca01142e2e0250ecb991ade28746bcc3f516c935be1fd8bce97b31b3c36d8bd916d534f61828c8e9a7315f42d04d379f0e173a693c2b7049d323e53b83f914d52f762978fe517ba2daa645c517004a08ca642c7130aad31be2f285a094f3136c26f8f78933729e426c84dd1a4e266a636c4d909b61adc2624c6b808a14ec1e34c4189b2137c601c0f1083d2fc62818288877b137426d843b1f72003c1de4bdd910619747f14a1789ba137c50b47178e2e1e625ecc17f0cd23f8a5ebc50b08812ec626d84df0122161c1f74b9f802202aa5b5c4d909ba11e25a2c4db09be0fa41f380bf801a140c1dd40bb817602fc1c84b4189ba136c7be489989b2136c44c889b095a216a59ec4d909b60754597c6b709912c7e26d84d9161b07542634ab584222ad42744b0988d22bb63e1879694972b2c5718aed173e17945eb83fb01e2292a576c4db09be0f9c1f48aed0a0600341dd8b6a95db) (ReplayFast.packedGroup 6 0x2df23abc01f00c61d5c1194c238a2e3b92607cd971856308c6078259182930ae615825f04a230ca615cc2b18bd365e8ad826304ae09746cb515b9c36362c12d8dcc9c3709841298e1aa2b3146c28a8e00a2af145c28e85231d5d45562a3824a9ef7151c7bd4c2b84aa30aa8a9c021102945462f8860ea29f00d44bc514d9baa363412d8c16985330fc12a8c28a29717bc30743c984220f2229ec53d0a4a15828a4cc5b1b92094c70b5147890211dc0a5845aa28b18643895143857e0dec16c5141a282096c1308d86a28336a41298e0a97d32fa41488be4a27f0a446614e4b851e392a4d9cbfd1366309266ac29119a944f636686d90f0539c669d815d1b91359e6b3815d1ce144ee77b8190a25f00ac40a50fb8c0644ba875c51b0325435e61c82911829405671b82911b811b863709014953b1bd454e902890130654404505f8312063c0a58476a02b43ec86b4f53822210ea74fc88721d625c274dc21d042a22326b5c6f50b9d22068888ad91101159e10e86f709d63d4c2b3485f8c3219a23c1c6190cd51b8687d8215041e217a36fd08d0f06417a049c1f703fe024c77b45818afe102c1f3428b8dc21b7c2c0828b1ad602241044cf7843640523faccf71d361fd420183ff1d3d405604d84b7202944e6238818ca26f08541058828a26b15dc2cf5133843a13aa272c6f709c944be08b843ea25b12fc35d512ba13e116a894c12f1f69449e08c8306a23b0dbc7e04f7d808a3df288cc02f00d144460ac910d95b225b2573c00b15cd327e69d8025193d440e7478cef080239d286fc6f5074935ae04690de92f3043409a4143828625e21ebc54507ad24fe1fa8d6a8c3f187c310893ea1f70874108821710ad43ae2318968a1bf160414550db895a25aa86cca291d9142962a283ce818b08b427b405b818a054402d4ec99d92429286bc881041622ba4c4c6f10dea262285cc57f07d542b604180810411429e005800d01a9427e02983d2a1331604143508b811a0822836cef720da005a844c00d050d421600a8134a0f3160414250718a7a1582836c12903110bc619d82f08b8b142428585c4921f243c486506988de28a282cc5770b41415e8578195210941462bb85a2a077069c1c550219d1239c42008ceaa03700d409a490f921e219a178c2f1208140162d48458a007068421f4f2583420762272c21d1e490f261e484e4a003100c67c4de7866a379a7f7c4ed0ccd3fa637784ea9fb7026c4514fd985da3d127e7c155064913a67f484e89f9b0d0433443c99eea0f227e3c3691f830bcc1834fbd8442227a7dcc2112031068e251849d034610f2792c4b71e4a3b9a271c6f309c51eae3d590592115266623089989f533c4c0ab4fa78c420cbc322490f88ca243a7cdc11304113e1e7768cf119c60fcc6734f85991a31d41fd8bfa9efb14ec1e547438e86059279ec1550645244648889129e733b2c69583f51d5d3a9e76e8d1f08023a9a3a5c1970e96422a0edc6650ac906e61ab8306836f06dc0ed81b89e2f0da41444f078aca0d2c0374ebb81063aea76fcdd7197e0fd46f549a79dbe269a781c1a706cd3bfe02c824a9dc7374485680b08fdf0e943f786449dbf227423289a29d9f015c22783d495b32b64443481b8c4204f440d4b9f8dde085c23284ea90d7002c5cf486990d6117c434491188ca118c488491390de246423089129d7707040554eb989da1aea752c4631fb532d610e8cb480cf00340334e9185f23d1273dc35d0511379e10a8465196937460eb80b0996b1bdc8348ee698df013c7d74bdd97ba37441fd8cb097bb10041f98cb4978f02140574bb79d663b3c1fa8d2e972b102c7b64b7d8be220525a4c04f07a52cc62f880fd05d52cbe07e82f6965b004414349df804a277a0b3c21702cd2c861068efe8ed30a4c3b44b198a2644aa58bc6f520752bf685c8fc095f70e747c24ae581d22a1a56dc52b15b52b8628a900687830e641e04add8452426256cc46512e12b4e060906c84ef0a4c13b4351805a0d423ffc20f0ffd2b3e115905694f30a6c78b427780ea15bc13b4a3f8a3e0eca51cc48907d928a631a9088944b149c32c8fe0944714f429f86e2942b150c79e40ef802a003c07781cd015927d602b83d083df07dc0f781d893af15141e949ab80a60822466c2e704aa2892465cfb7049a051c802489f89be03241044821841e086410a8820871f1bdc1c748998b2a1b9c2e7485d845e1c2427b480f811e12441f64727810a0a22389c6f90ccd11061a4818c879308440da42f78be20ba2091c12308820bdc51f8c6d177a0fe45ca8a6708062f1a17bca890e260bdc6368bae85ef1c4c58b844105ee048c2a98551088a14bc10184dd03ea07f46368f8b142a07641e48fe5031628040af885c8793290c011809b07923f9450043c98086057c1e4872700c51c4e58b844105ee136426e81f503fa136c2538713088a3e2c0ec880f096e12c44d5480f89b2137426d88cb09522332389c4a708820bdc5448123077a07d40fe855114721ecc08c81d90e26013440781591d49203e22081f5094e07f42a88a8914721ecc08c81d90246080c44c830103191c4e08c820303ea062c4fa815f1131110685b82f78246136c26f855114f20bdc3d98a23088228fc5e383f31ef22e52220c7130aa20bdc50a8a85024629e42a887b3142a2c5c1de844114a6)))) (q (q (q (ReplayFast.packedGroup 6 0x80c36d85070a062b9457582b7205e09245008321100a09845de8a4b0cca3f82572c25504a6292c85f8a008ad3021401491d10a420a345a08357175e0a2414185690a0e0adc57590c50ea21ce479881ab04a62b92862c4dd09be14ec1e78b80963f02145d88b99051a2d9458f8b1d06ae34f48624b1f94ee2f448e78bb1173247441468b1f218b0fcc5e74b1f8052148469e834f05d643143ba4a77a3aa292c53b85250afa0a342f085a294ef29dc5e782951486074458f51d594ee0a342a887b3148602140e880f121052b965728a008847290c2118bcea3a714942f085a0a39f03fc07e91ce877b292c12f826104aa2cfc5008123077a2f448e890c70c7a433c5de8a1d16c947462f885ef239f2c745a08bae886717bc21951cd859610828e5c62908a547262f4866ea38f15041e750a1897e3c8a0d2c1a52141467e017919ea38b14ac2cf51c38a822b328e0c06f13c146fe293861ca37b3c9c2b145758a5615d246bc8d712e546ee1a4818ea37307e425251b79c562e3a341c6830d0e14320ccc2a9033146d688383c4a347147c8d15085801a42128d9c53f0c5a14322bac57b0a1901fe26b84d300fe15d41f051b18a0e168a8d7c6ff0c52199a8d6c013026946ae5da8e2b14fd46a601990eaa34f0a8c0584199806a06628d2c3b315da119a7accf590765468e1d98f592343134c26a85ef0859467e0438016a33b057c2344af789ae135457b519b8f8a11a28cccf59232f134c26a80ff085d4656086801684f3010c1e2419983a2405a03ecf0f00fa09e40cc8390a32717cc174406580ca3ec215ac47322ed030606082b4a3230e6c31586e28073024401c518d80b246328c7c6290cd13bae775824e9fb702747ed518d8a9a0f4a22cc63108b1423e1af908ea317140c2b150c78a42431a8c4c06110b117fe2ff85fb0dc5461e31686e30bfe116a7b3c543049917de2fb85f50dc506d6106809903692cee0608f66966f2cec59b8208836706cc3a287890741461631386250a19037610c80dca3070524115862b20160d0c0c682fd216146061a48564a2ff0d0c81950238432018406ed02301b945f61f28412a2f71be435d46c38d8617428bcc2e7155e09545df51778c5211628bac3cf214a45ce2a486e2a2e3288c2ae516f9f4207628b1c70108ea13da831cfab05851dbe83183248b63014c1e842b58b6241ac3b782b4a2bb408c06d515b82920622794c6710585046e794811aa2b317e421c514f8b5a04928a1c5010a0e168289bc289058543ae027806a8e97083404c874aa06f160c1f34f8d8af216823b7c7b10edd048e0918a4a824b1bd481b83a2823f0494001811e9e0f3c1c1704f3d8a82158277fc5250a0e15e4327855e9d730a8c554474f853a1d3a55ac6f31569392e07f80fd1cad392629191589c57074c8a74e198b1643aa109c213226d2e560108a3e85e318bc17849d78c6a3cf2499c54d1dfd244e2bf8b94880f135c203414181fe050218bc39d062d04e609e81389223170c2dc82d8865b244419683331265244649e832912ad175620789d68a7b175429e4869922624444344da1852a367a6cac25904be3652486ce191d1609546e5490b92da25c422f896890cf219c486846112153346668829505263682668ccd1052232c26b5c7610f1535a67008e4b1a55268e02789d6913b22744d14d478a5a3f9269bc08f092e06a254ec0f3153934d669a8d4704aa35a2666cccd198209546964a9d8bba2a7266accd51c9130c689f90d4953b0e1454e44e38de634dc2714999a2ba30c22a3c547049122764cc889c8b9f1bcc7c685ce953b35ac54e8e2b22861b5436686191d7244f28a1ca9d0aca458a715c37b1b3b0b642e1841c953b35ac078868f1c562a7430c834705ea0bfc8a1917111f618e4193913f1b3a199466a4a9d86f638ac8b88387153944fe89f8be8953b15942d5915b120a23b448188a30aaa2a727fbc8ed071e2402715c37b1ad603c434791730c72186417a82ff1fee19948a191711c5645bc47d51738aca3fda8b8c2bb05b130d661a8dcf22e2309261ad17322e2094461a517398c2094c70e517184ba095c6cc4e3f9b9e33c41478e3ea2db32046178255183d456e0788be9228644fe8a0915b0526457a7fbcd6b22864352780c0fd13bd36766ce8be9a2da2fa26cecf0105260a546ce8d311fee36b2780d13f1e0233047fb8caca27f094c89f4c3d8fce30f266accd51b4a0a4c65c516f936645c48b78d411b7a38147fbc0fd0be23fda8b8cccb04a632fa8b7c253051e3832715cc831c56094c6fb516d85260a546084e499c9234841478df6a1ab43547178e0104a6323286ad0d5184a095461a50d584c243528b1d143181d1fee3fd9026a0731fec1d04ffb843a08444564d6b81e20dec1c386b9228614f42c585ab20a214b416c82bb22da30c48b79163120623b481c88a28ff71fec6b54ff7900a3fec30546079fee181a618cc3118420954643516f982e0ffc5f2516da2ba45b48b5916f07fe37528b7d16b04a60ffc710516d84b6098465483ff1b1945768ae825304c238b28b5ccbd04a633228b4c2571b35459e0058134a2cb011443d5163a2c20a3c614516197ce09545fd515f997a096c654515d9bf6096c6ca515ba282094c130828f19913f9e77b8fe69b1f37a412d8d8ea1ab366412d8e009b2f0ccc86a4c338042) (ReplayFast.packedGroup 6 0x100c72d84ed1cb213c427783fb1caa122424784910982395c2b184050812394c29d8045088a0f2c3d4875f0bf73d1c6d845638802002458a80471cae39641fd8e550ac6394c22285e703fe11544b445e79cb22c54023856314463c4c10485e70bf604d48428e9f001642e48c887588bf7011c58a8f3302d6311c12b8e4e8bcf114c7868629210a462c1f54563944645d47d7909f02a608222aec0090802383c0238b150806396c1fd8e550aba120c244848f1cae158c3a18f271cbe17bc78f8e5921e610142048e530a76011422287730795158e2ec840b08391576201840100122c3472d432f8bfe08f2036c401001239740238b150806396c1fd8e550a8601b472b8489047a160428285ff0bf6179c277855d1ec61312036c3fb0802002472a84031cb62c540238e5d00da0cbc2b149b7891e40da3efc491037e131a3a1c5e90ac90cbe20080091cba150c08c83fb1caa011c58a85ed0bde0cbc72f850d0afe160c8de45638a863c140048401188e006c19a8db1052a17a42b28639218d01b62a1806d0ac6140c4074563809a00c48178a7300d6031c799406d806201345298f5f00da3fc42b146e581e618ee2f484208c1f150c782460990f210241dd800b001a442c1e9438d808611148da842e8013002400783b68013183c1c683fb080618ec1c690ed076a0edc00486091cc518ee31d86e50ae243b473046e5a1da399231dc63b0ae209846dc463b84c236ca307c505076918261308db4871b0fec201838c8ae717e42b8c489087d0e361da8f55076e140c6268c49001a002451c8c4a865f0cbc19a8e671f16397219ac5270a52397a197cd550a4e355a09dc62b22fd04e6176900a80f72abc03d804705ce04e4019825313ed04e68bc807b1e12011a03dc3b100f604e4182810082732a5c5e1807b07ea1ad42958b910af6182203dcaaf02762a5c5e18523179201ec58d802d21ba2c1414782330eba1e6c1ff8bb90d721d6c3f0873d0eaa01d42f882e7136e0e3486383f50c1e2e44372857b03322efc5a5853916321fc431d82ff0ea229bc2b8857301fa1f2409087df035a04e43a141998a4a177c2cf413b952e2f0c1d88a3b020204ec0cc8bb907e22e4203dc2f921d22ea417d8bc90bde0ec403d802d152e2f0c100820503e607ec1cd839714de437417a8b05166e0a3c7ce90c7066a0cba54bca9708020fcc1fe8a3b17222ee455cc035010e074c8924a9788020ec40804a798a1610fa53bc4dd20dd29862fe82f2948714142cf4a2b8bde03fc86846c3857a092a0eec35905e5037e018919481b303640ee80de8c8b1bb43c5878d100e1f9436186448e3b0e4c09e871c943b07cc100818a942b40a40ca9096940309241238507165924d62f285a491cf0a0c044908a91cb0ce44eb48dd8c3219b246dc34111b318ac33748d1a1f622a2413c10523251dd62bd83ec8eb33ea4104432f865e24d236ec5230a2e39d2243c51b0a2a147c77242f7804a08cc3ac80a085cb141c281855c84df28a449989d6829b0e6c0a68f9b047718ac190423999a2390c6eb828f19fd042e27687f4808f0b9c54b810b05320a8c1528aff14562db47a387e70eaa1dc411c8b73008e094459282ff14c203f411b82f6808f08e45b98a9702160a8c51582a516da3d1c3aa851d05322bfc2b78025051a0b9c1cc839b1622439c3ba8b5b0bde094c0234239952e0b9c18091308217285454b82e7090e2a5c1ce8397004a042c7a3823316da438c87c410b84de2c4408580fd104e2982085c755152e00945aa839b02160e7446882e704720e42085c26f1622042c54b82e705ca0c2c59282ff060229840808b7300522d543e8875505ce08ec1c8426fa22e23641cd839921ce2d6c07f807b152e0b9c10086dd073a0e5c137825505ae0b645af841b08ae2d9c2f088e711ba239246cc39b0732439c5ad80ff00f62a5c17382010dba0e741cb826f04aa08dc16b82d916be106c22b8b670bc2236c46c88dd96da11844ef410b85ce0e641ce88dd143a0404500810a943b23741738399073a042c1738a0100f62c4418582ff164923761cc839b11ba285650088270201280654b8095052a43fc8698b6c904f2a5c17382ff22611dd61cc839b21ce0be45ad80ff14c11cee2048c6e8e73196480e4569842a08644134423867640ca1edc33b13ad0ef60438f50847f01d41c8404180822ae203bc4dd09be471a020cc411486009402083bd0bd2137c03b8a0109b235fa03bca4300ee2e640128041077a08fc5b2852909b6137c79a83e8847f10045338bce80ef290c0128041077a094c575854300ee35e2091c79d0ebe26d203bc5291e09010603b8a010082094c12e812315d62cfc2a185e91ed101de0208077047e048a0cdc0f305b501de26c84df00ee290c07585e9084901de0208527051a0a541478bcf160e1ad42ef8d38808301045838291051e108a020cbd1051a2ec45cc8a770336290c14a8077179e01046bc423f84aa292a020c57d0052473c8e8820309ba1b6c26f80410ffa2b945758ff51faa0adc39d8b8106ae0f6c0088775142a091c38a8a4b0642010c11f8a01143a2ef2020c77107220f6c7ea8aeb008a01046b743db869e0d5c1758b1c83372f4453b91cf23a214841468085163e15a458e87390ee2066c1758533218a0d3c1ed8aea8e731ce45728a7915d51ce639c8569239e)) (q (ReplayFast.packedGroup 6 0x1ebe20a82e08d7b036c35e87af0e5d385e20a841705c1034606880168f570cec83d41218dd616643d54001800200140904e0f9f560b1c8874e0d8db21b3433448c3896a230a703c5430ac137fe2a291729bf300a487a4db98be2431a6dac3fb0802387a220c629088211cc182866a9b6702dc6374cc385220a546614d939952364c6cc4db19952364e1498d868f0b03f42f88784999738341478cca985345046148c109b2309646d44d7f85ce2aec12c8a909af3381c12a8e3c9aab331c12a8cee961f07ec5874c478666311a582c02f1609268e38189a2985735546154d6f8dee44ca0eec11303b90abe19f82ae80cb051c0324569843a15a214fc085053d206e1c9881a9aab097470d4d538f1e0e8269cc2571b2517462aa85d0856b052c15a4d1381720372685ce1d1d1e09546e74d019c2e09547434cff866a11f267cca7322c22f92668c0b920e531be1989022989b12dc7974c4b8b7e0b0a624c6f101b9311e2aa8ac489cf082c85784b90f02415c3ec816109cd2fa62238670961716145854ac5843a16b45624bd3856e0b6232ac6490caa1b8a5e8c1d3179f021c81f4bc9930e12ec45c4bc389d240ca5dfc7d10052046a5dec6d90d9a199a2a7c6270a9d2ee6019806a8d2f1bac34b83a291b7236c68b83fb1d7d2ede25c838e86eb0dd42654baf84b636425d4c53b22c92106108820f041a21025ccc4a5093e19fc2674b9183fe0334068819101be0632562c6f515892e06292859e96e703cc1704b6d96ce204240ac5ef10292d9e399878d07410a7e14f908e96cb435c6304b5f88ea460a42fc6f910bd2d6e2f48c0e93672fa44d944e78dd2139a5aacef319d92d2e5db8d131d420fec680412d817204b259fc21521bd2cb62538f2e964b07dc0c64b1f8192104a58ec6eb01b92c6e1fa8e96895b065c2564b15a12a42ba588c2cd00d52c3e0fe86e2961b0a546754b078bca0b8218fc62b063d2c160eb8f48886b1354269843495ff427457f8e9907f633e257fc3f30802342a575caeb1c52094c6fa4aeb84c2096c6c940b3853202ca572ce8507652abe36986c90cd51e0e37c8782952f0c4c126413f827e118482a4a73a2be09848b54a6f8296115251dc22b22c527de0698ee893470d04315839b06420c7c10181511ef61b8a46dcea320563b52461c5930b9d1e9e5ee8ede8ee7087c7924441829611cc2204769801e00340e281a88ecf1b8c24a82ac8d431ab435086e289d3152431a8acc895b084425684e88e5b44845e9472b895212dc46147298972084479d47258a9218a456647218b72268a386c5770af21b8a372c61b0a611b4636c86cd0cdd18ee8ab8e491bae14446ea45fb8c26185c28645638e06236a2aec62908ad056e24484ca8187032406183ea81f3056c07c8df888671fa41db442b84363fa2203c1491e350f1e418806110c90cd631a8fce865f122487d42af8452456a03ec11109123d4c2b8844b0a160cd2036c77321950026200800900da0abc19780f51e6e01f21c6cfdb10610cbe004840100da0cbc157c2af188d0cbe004840107f6395403e808f008e2c5400680f31f1d0c3e324847680fb0024200807d1c1e01b412a8db080fb002420083fb1caa03dc72982350806396c08e806d008e2c5418785071f6e203c1f584ef0bd6103421380f501e608243688c47065e1d9c03e824704c60c44727430f801210041878f0f0eaa17ea19ac80f04110cbe3d385370a22100c20080091cb60fec72a801b00863d34865840501823c641f48e33091201d43b48e5708561c52187c401001201f48178c470012100403682af84c236c203ec00908020aac15b82771c6501b620080090806396c1fd8e551cba01b46a9807d1c1e150c2f485610a060cd46d882950fa21d5478787b5055e0fb451c84831c9610cc72b42af87f610040048e55002202441258e33055609da08ec583091e0fb207bc409231902862ad918480fb002420083fb1caa01f4206856301ca108203ec009080201b46a98e5d0806396c1fd8e55065e394c29d804500fa101420580a11c66161c04880391472120c2478e4b1cae17a407b842709da3964222811d079503de72b8d531c96011c58a80f3188e159478f838d1cb1028620080091cba17a420080090806396c0368d5300460cbc729807d080a01d41fd8e5501ee0a4c05040f7808a14ec187870c8143102c72584891c9603dc0238b150142109c27782ad8bfe10fa0d6d19b0f49028620280450a76008c06b84171bfe028488a872880fb0024200832f1ca6011429d806d1aa6008c58784031cb60fec72a8f191c660a4c03a856f0aba13b472c85630842035c0798c4702be018c39087251e1e1c3c03e83910e5609dc1e380f901420ab415781ad080d158e00484010bd239722aec009080243cc72e432f8012100472e8047162a100c72d83fb1caa10247d7801100ae0fa4248820909e243ca036c401001239741fd8e5500da383c2ae85630bce0cbc72984091f5e00441f445e7811610341f4432f801210042018e5b0aba0fec72a8e0f0ac60cbc047880f07d2141c28184150ac10cbe20184010012396c2788047162a13b472c83fb1caa13bc2b18581065e395c22280391c6601d414989f7206e179c0d586e5188e006c78a87a90e5a028406b863a93ef011429d840507961ea43af8009080217ea2b1c0090802) (ReplayFast.packedGroup 6 0x1a16342850c94ef29dc318850c8b4f14142d34d7b8a0e3c82686cd7b181605846414be39a1a2f8c0b08bf69e6b17fc799c11108791ac635884d89aeb34345f64ceb99d618f4677493f927e35d264ecc9b194a0fcc64e4f3194960f4a317c6330c5e1432793c39d04fe0d7477b8208894706942514f258b061362790c50b0c6d195e325865709b13c7e00a81569e2b0d741044207840e254a789c6a30d5e1362784c6510cc61362783c39d1dee2cda33dc67b0b4d1cae395896c9e0b46143344eff813e02744154ef982da05e41044eeb8c5619a2774c50104992a5e2a58a968d131a242d04d7b82c605746bd4edf846a0b9c2fe83190e1a14325cccb99098d3ab612690751df208220e6c6d30d9219a20e1c1cd038608225e3c037178d3a8e10f8f0c8d134614344416f830205bc1044ea182e2060c1044e71a0ea0822722c0ed01c208226ffcef71ead369e1cc837306be1c2c4414da3834a1282669c359035132ee2d4845499671f142334c6d811e022c46543ef89360fba5d1cba318da34241478e4498db0a4414a8cd29883176c83843ef8b060fba5f0c499161d2f661b28288974f32bc6e581af1a652e8e6598de10526368a5c4cda719760a4c6fe4b71920a23f422f890096d712e425588b6969f1aec1c54ae3806a05a40ba89ef15c602b40dd86e2968b07c48264b41873605241044b3d825204c47f94b37844e031c1044b35a3664012594c3e30d0e46e42094afd8bbe149479e4ae393de00d409380ac95a31bf425f84f695933d54806818a958708ac0a5913895673fcc1614aad856e386a550c05500a2082254dc5e901e63c1a1b1c36304112a562918ffe951f275c49b4a8b8a3e401a3e4c7c91f2e28fa544c08d04112a163158fcc94cf29844818593120d29862cb85991315297e2928f6f1f19296629586b5054a17840cc8f8d20b2154c172474b8e96295652a816302be34ca52acc1502c230023a5ce71183d007e00f874a9497007c6ff4655803e1952386c01f0e191d9e00f8766855b007c15646a1803e1a823acc01f0eb128be00f8f1e830b007c0c248e7803e239a511c01f14c101f600f807c829b007c0a64a1b803e3d4a505c01f230d27ee00f917093df007c85645ff803e17fa2fbc01f0bed278e00f917493bb007c77549cb803e3e3a4dfc01f1dfd254600f91909197007c7994897803e232a441c01f14450f0600f83c080bf007c02f45fd803e17f240ac01f1e9d044600f81108f67007c83e4317803e0c5a371c01f1d5919f600f867c8db7007c7db46cf803e2bf2052c01f0149193e00f864e8d13007c7c44553803e3c9a26fc01f0d11137600f8f2089b7007c78944d9803e1b8a104c01f041111ee10f81ef031908de2a08ad0840703cc5a041fd82b23e0a0fac5e92301030611b80c080ef0da4142401f95c6007a020c5090a0a158200fca2f008231b403b801f064e080c36784d909ba07d436d81fd032219ac75041fd89b2137c0fe90f317b107f600f8327110501de00f825d139601dc559801f02c60c9c10181f50322137440a82571542225a03bc01f064e080c0fa8077023206245b5407780ee18e44e58a5903fa292c32c90e1159226fc54d407789b21b6c23d8a4b00ee136c52c8a85228d136e00f8327174d11ee00f83270406136426e81f503fa062423d41fd8aa204643d984db1435007e0fe8fe312a2007c0fe8aad149627745618511151618e432e8ac9151e154c30687510ff926fe547915292a307f400f89511fc6199476f4951988226fc4a889e3168a27bc4ee83fb141527765178a550081254662089bf07ea10044f78a671415136e517804109b2136c5f041fd83fa27ec55984d909be09848798a4a85d717cc175488987520d320fec1fd003d081e4a8846110fd07f626c84dd121625b44b4834908c2221a00fc1f50406007c08c818913ba2a5410384dd03fa2dac59b8ea317462a2476f8889166a01dc5c448158d9e136426e86db15122dc200fca9513ba081c10184d909ba07d40fe8a5f167a2cdc23b8a5f150a2cd400f86391dbe19648708b4f102a2ca276fc26114952cf6517804104061b3c26c84dd03ea1b6c22e81911d922cf43354ed58a3e3ffa751c20704061b3c26c84dd03ea07f436d866b1d453afe2f789c4955b136426e866508ed2a86556844515413a8e7648b369d433b244fd4bb1888a2ec488390c897af2f5c1f74e99856e0a6c16d4bb1888a3c525a0c17b00dd2a9e290915092f7117c4bd4a8f8bde17c45478aac951715b42b78aa717622a2a547cb41151d399607882da98070b8416f829905852e8e0af816113b92dc63358ec8959703a4506c02f141a01aa51ac50b0a0a168a517cacb09be136c51783e709b217946018a34945f17945174b5980162832517ca2f146a39945ac8ba307e22dc25acc3fd07ee2d62732c503201d293e14d8bc6946b28d452783f9174528d620183f7146928be26d84df1ef22d147328b71080628ba732c3fd07fe293a731c3b7076a002c7a04e5d84be09747c24e4d895202a26bfce550cd523364668d7e9a5f34bc1478e4c9cb70e0c72cc37905b1395e25a838e9cab186c30a850c9ca702648304e4985263812721c593207106d63a281b49c673bdc0c549ab8a4a16823a5c057135512ce259874a903b026c40e4e29896a02a270fc0990c01386e0488587050d))) (q (q (ReplayFast.packedGroup 6 0x344a5c8cc9f004632e2594c515190a0eca257c37706990486257812088830d242204ab583e22e423e4c02b0f9116f62de8b288b3b00b4854459b8912140c1f680150a0a10fa286c59d0b36143236dc2350db506ce19881b2937f03cc5754925896e2ad2464c21f22dd15de2bb89be906b23245e44827906a249441350618f2a0eca7fac5071cfb00441254d7f87e639f2089c113041102862ac86ff014235fa76cc6ff0cd137ce629840118c1248e4918cb898ff3b646f9826118fd31de7ef8ff497e731dc5f983f317f931de20083f518ed416608882ac94ef29dc26c4b37880e089c5508b3704953ebe183837305e53dc604783e890c312d447b413386620ca4430412b825604cc00b4aeb95d645b26cbc6f107450b4e3698fae825304c40948016817f0b4c05f88fa91d323a47b74a9188ba3dc45b849d985ce276412b8251138d23a66cb88f5065223a24ecc2e713b2094c54850579efe314a814cdc91d0e098462d486fa05223d4198886ea0530ccc19b8862985f09741288c2ea04723b42b389008b6b16d42db8e551c193fe631a84769fc7228c86d89009fb308d412486db85ce1b6a7e6c45d1edf3dbc4804f9b838239127c8ca4b1f113d3e7bb8f4e9edf32d44764e8b891e1312318c63110fe0ccc448449f834a127a704cc5d1d1609846e5461d86c20e2c0d08f908bef17dc30e45a78a16169a05fc5e5017d363e0168cae9b1b38546e082551ce9355612c825f1b19335e6aa8cae999738dc671828f1b81233e70482551c8121ee4678bc884e309c443d4c3199963662539c291052a335a505c1c106b20e2a4f1cd8f183525ee28085090c391a2e7f1913a8c630cdc198895689cb0e2c17a868a88373bdc00b84db0319106666789b304ba095c6d88c3486c72f8c7ec8d0c864b0b5461a8253052a331a16acbed182a0a5463042cd852a39da05fc0f1059a17a41b180bf01e626cc19e8499199d0b3605f83630dfe0a3416685dd1e06254205fc0f106c61bfc20d8419017e0b3407985e905aa17744d9832508ba30c4124824715e2141c00882350c4e0fac17384d90f4e09846b485991ede0f6a24cc26304ba35a41ccccbd052636a2192c0bf0bd203cc16683630dfe0c9418086ff0cce189c1248c30864b3e9419240bf86c61bfc20c828d1e320b3407985e90bba03d424c897b0ca2139426c8399220202fc86a87a705fe0a5408044e5851a3c0a24cc0f505aa17a407982cd06c61bfc20d828d12f6139424c45858602199a272c327051a02fc578837121aa0dcc2cc898712b2139445f4499851a0d8c37f84191e320b3407985e901ea25ec18086ff0cce189c12484238f4e435414a8a7322c10f6e4c3856712b10e6e4a7856712d90d8e07a85eb0bba17a407280f3059a03c420d84190c620e6c1b189e3093246341ed85850845126607980f10832106c16680e50bd217742f580f50c620d8c4f18b411f3611dc0a4839b0c6a22a450584d9022a12627cdccd518624634514890a93c7278c2408cd493c73cf48c68c308b0b1b4c4f14363851a0d8c2c2839b1e060d747d44e33866a4634514458587360a1447385851f350d8e1cd828d1c662d040a48f9f11ce0d8c23b4e339e320a347198fcd017d0d8e1cd83629fb30a543a54fcd9fb211fc7648b0d1cba3a266fa8263183d38fe6418edd04c237da719cf1907360a347198e3f06c705541b18f449c7f11fc7648afe9c670a1414185070022092c607463181ea17ac16a85e901e60b34078841b083218c471f8e3315e230c2719c34d05fe30c401d8235231a0924123854b05ce142436d801100262a847198477093307dc22d8499087d38fe078832d199d36865118306999f38fc66782931b41333e6578291199d2c367448b0d1b9118c607a85eb0bba0b542f480e501e60b34078841b083218c24bdcc0f119a0c9456a83651ef518c678c828d20460d34318897b1ff23f341cc80bf850a02fc1414fcd9e063f3426c4ff98a02141c7fc4fcd9f9a40a24bdc50b0a0a3fe2318c34d05fe0a343189101008e040420090d48c630a3478184d920ae141c31882851cf60dcc0c286db21aa166457f898d12f6261a82bc28d1e061364193902906ba3c3482ac90b209b253c65a896ca0530a14473850b029618da811c28d1e060c9660788cd0db60922176c1550c6a0bb4192501d8c52055a6bad085151918be317904097c72f8c6ba468d8af21a32807c1f103fe033c0c8818d006201aa73dc08d1cf527767e2915b13b93fe684483ba9feb16242864ff383e608040c4436786ce0e2a7f8c08d05113fa629285a29fc700d40c74ead8a862a847564e198a3e148c70c8e049fb7021c20949dd8a8627727e7c13120d93f361ae8f0d0c6d1abe292881f22861abc35189fa9f6f0bb41c546858db21b3433544df8732136426f86849f5f16248d94f159e2a239a7cbd1850ccd1da6750806689270d84249876886cf0bd41b34f038b0a3e5a345c68b1e053c7e0088f1e9f5308247cdc31509b13e5e1af82849f1f17fc21e4d239a3e18fc6914a858e062a127c6c7031ff13e2600f83d49ef72a841234221844207627b7c6a50cfe40dc3fa4f638db62772358c6a50d613d5e19e8e550cd12fc60068bf09ea71c0c26c4f4f838a1fd27a4c62b067a217a7a0c6f912a13ba60058ee89e7b117486c4f3b8db60932790c31309b1) (ReplayFast.packedGroup 6 0x38210bcd8b176236ba076c5c313ee034c83140a78df241ec86d40a397c2082203dc8fb014e0c6c05384990b96028c03d80ec814711843a58285014e3354053874b0a86172c24c807b0146186c2b040a3842e028a3a5c0a70e4f30bc8a4461583a202c2191c9d7079e27d42a483228bfb0dec2d245cb88c212642b242c18b860b0224cc5e908c3029c18d4459817e02c21acc48f1f250c6e8148e8904be3202160c0d30585029e053910c850b0adc16b8369050a3fd41414257856e09bc0ee41b397c6343414a8a548157126466740a78366029c05584310c56158c43b41b3a18e029c37f80bf015610c47d2862b181e077479d800b002217940578cce815717a4053c0ab014e06cc3a5888683670c140d941dd856e28020e5c01103522a820d9c0ab08c104d600591ac81c3095c3209169184d02ae2b281b3058202ac2938619215230d407086d5053e25cc2b085950a8222748bb81ff05863992070d0c70c2a149c0e585528157431c5578685026a0c1c84c870306f20da44a8845914460384040800f0155028e1838685155e150c0ee80a30636014402a886b1c8a0d64505845988b21c0c2fe41b383661864530909e8367029c16085cb0e4e06cc61a86af0ea60d5c7d58bdc8ea7029c31c82568367431c0d94727865618e411c89b30832058c12e8543111e158472a87a70b2e184443c841d1bc22e548a9840500861e5427e911484af431c0d98c350d5e095c5f28c17184e304c0138b7c84af095c7bf8d891866366a357c25104ba0a545f34611998239246d645cb8a520cac2b083b9139a0eec2a18307001a1d4c20c40638042018a2d4c0f1178d157e28a851b1d1d1196447855511211186336910c8397170473240a386f2396c0eb81cb03820b8415e8efb01463ab2053c0a7110d0c6e83d8fb71ecd07761bd87831e820b843128f1b03ba3912172ca8f21cd04d60e890c702690b0686386af01db296434285a0814f431c0538c0f058229540768f81052206cc71c42c1814e03b460790c710b606ce5e982b706d20ebc1d68f0315aa41e416084d906363c52076c5a512da029c076846506f60e1c4ae8c4d118d03b6607874714aa172c7c0829505222f8c71c8bd30b9a3a62053c6110366295468682911c72029c17290d90e4e149c1b48da70abd029e0d986111a1a29541488e39052a2f8c0428d39053e431c2a9896d0c2206cc6868a55052a2f8c1488e39010a0a7c2a890c70d0a436418381b90a16433415c80ed08b20e2c17088a1014e16a47cd44598e060eb44a8810f05e503b6183837b1e823ebc17080ed021d06ce308896d08ca431c0d982e5134e116423089a888b3154423290c708b216544ae8c3506d23f5442d4461870e0dcc42d9085051106ce18281b30aa225b423090c7155e1a144b9896912de11643148f53129d216e667821783a204d601a8d75026a038407684da83670464308896d08c2085c3c186190c523f4425381d506f60dcc42d895b129a06540d946118c2241fa7dbc7031f6d43761bd90db85c2436c16b4611a1ba1842450c4611142227422c895aa1bb1e0c314896d08c20dec1c3895b189a216a604c36905051d2e0b1816118121d2a86dc0e5058532ce3cc863d19654366686874b0e4e0a440dc8e38a13303c417047279a1a1d2c14a829117c61c9c71c507fa18e1aba7c0ce8f18c209846e74c0984be3022686cd0d1f011d1e182866c8b9719b430c85a4836f1b9c2ca809f097606dc3a387490fca205c83f85ca8c230cac4d5460b8c2213ec30544b38b2a1b9c2594cf3859624ca675cceb19e5320612e8c809a730aec84c4c2f985e34e2773cd4504a63012492c5af1249219e3148866893312644d944599dce1e343f284589b87161c1614bb19b862ec46e350d19e5a215422984550a963c6a864c6290861431e1cb839d05ad158e37f8c0f1f4a158c1658fd8a18b18ac21845cd981e3e942e650ad81e21062854c5271c0d427e4ec85270ca6191c838856109b2150c34d8c348b9b1c0c2b182c91fb111662ca85cc82a709bc12389330492054c22c509d8e06427269ccd39183d168619585250b42158429fc53f1e25427637f82e0a0eb17a417042d9a0ea25b216bc2d7017e0b6284bc9570aaa255284ac96d071e253a83aca6b129d269612a8e30933b141c7dd8c4a91432694450899c9937326c11943d78586170c1eb4ef3839e071410444a5834a12926b2c69f1105044e0e581c10411043e087811291b31c0446c4ce78db640ba5aacef316aa41d41f88ce6993b24142aa8902927f327449f83fb0802359234dc52b0e1a1a6c2d043e78aba0f9a2b8ca390a1615c25f0cbe120b1422e37c88829e4b15741f6457f8afe160c32782e4899317ec264455d8afe3c9221bc4370ab92a06540888691bf42e446f50898afe160c784443b891210ea83ec69f1af541ee4a88f3a93fb14044fe48fd91fa21942318904a0eb3bcc6714c9b805a326a708ccc500123842837c32b17013fbe204910b16913dae3808fee91bf3dac26c48638aee3fa2319c633205d0cbe7a2832f11510cae28385030ac104ce09988df0656218a7dbcfb7060d326e0128029193541b636a8a9d06cd35ee36986c90ccd2ea67428c6a918b15bc5d448c19af6136242dc8c51182118442d4fbf8a0246c2521c50b1485344e0078fbe990b2a747894bc98dd6)) (q (ReplayFast.packedGroup 6 0x1b641694b7d83823d3a4eecff313b92cde3158f568e3f02e438f4ad59a721362052c23505ce02922b1ce090ac60ffc2e547e98066278c3f48ad4962f01345dc454790aa27dc2a34b0d845642d2547c4f30e150a2e14584128147112c22480a294b7013c2ea4a4392de15544b849fd9382467a1d5c3ab0e1526b600f8a8e928306cc125482986961592275c21109d5203e4b584b111651c364958b1712dd188e7968e9e8b3f13bc386859e895712ac4b94575948627f42958575226a104a2a3c933048e151c028841281a30334068410f821e288a30fc61f1282188c4d646078c0e296a0e4c80f105106fe0e481bf04112b5663882531c492a4667f834c951f11bc1e849a993520b7a255c4ab12d52a264438061108929663658a5894c320d44cc4a598da61b6453b4a55926609247bd85470a9607dc0fc8be108b5282e08a8d369403026c06c49f581e60b7a4f7c3491f0526a6160885513ed269e5f28263197925761fa84011d95160e2c18f6c92b73e54634840317dd253612e82631bf506f60de8fc4924b23ec4a7884512e633444af491b8c82190c69648ff8436394a47bc2d70bba0b0a463cd650e712286115915a913b0224544489793de420a435c3cf07a2202e283880a871b3bfc1c64829881a08223c1c8f7196a246a063c627018d1d662008c668ea702047ed436b86d61d2e3a583ff08023a323a5ccf107fa33b2379c09d013e20b42b3882889331bcc24c83fd1afd1bce73b8e8d07e23a022edd0151ced173604380ae8b47004408e45639cea314c1308dc0895b0b1c49944999ce60fdc736441993de02b21b5ce771ce6100c67143638bfe10e212bc00b07a9085e4e6866c836f40340c741b38026072a0b1cf7b181d03865338c3480e301c447d40a19be62fb2038c0a100e2095c38080e10cda0c942f282e1018a1acc2d240e1814214942f0832b0b450286050874b01c2058c3a580a104ae12b42e682da82c71d2c12b80a10ac6038625682d6814343b40b180771f3e01c41158b410322051c7b380e1159e1a2c0c782570bd201047d986f30366028470b82f91e321c9c61a8753042d06ce0b180710bd201dc7cf822b168206440a38f6706f6298461a4163a18e01c412b870102c60b5c2f486f305c2126419580e5018a06cc0388257216218ac43b90c700e2095c85886290c560b841168ccf17a639ec1048f1f051230d41b98a608367149c2a986b70ac2150c161835f1f2613041c5416380e217a419585db10ba0eb4863855104ae106485886290c5606cc1b5837b06c604640ea8759136633540b18859111e06dc44947599cf6082478f8f1686d7039416d80d3239906ce858862b0c52176c1d68ccf1ffa39ec1048f1f05120dac0d9441984ae01c42f484990bb6431c32385270aa615842a1854108320d7c03d8fab059227dc8e641b3961a333c7fe8e7b110e08240d9810722ce1d621b1c363110d095e03887830e96095c42dc7430155095e3a1825700e201dc7cf822b168220560ee8c0e84af01c412b8783864a17947ad82e1018a1bf42d243259eba217212bc7430e9602ac3a1831b0e86303c12b8e9e842f0c9410b474b80e21bce2ed80f105c21c1477145db926221722d0c1d301610c8e8c68322895b303c15b80aa88b3170c79489f687030c140c741f38d6e133a070c1f304020642063c6d30c4a31da03dc3af1e06136203bc1f11e7d01c6038807b031e1d1c22c407188b2431c038858b0a4a178484f832b0ac22abc84591d280e301ec03b90c71f3e1e0c03d818f00ee1164050812f00e1028605080bf0932436a038c07100f6116403b82d70572031c05f80651f62089c020814b028a063c08c8131060a3c9c21e8aaf214612b2050c2d705c2403c050407180f6063c870807b218e063c22c807700e2031c11380bf00ca1c9c20c83051f9e03840488f86818f01dc83a407185ae00d403880bf00ca089c06384990e9501c616b82e1201e01c4050c5db058501de22c90c700f63e7c11486790e0601dc7d28897181d01de03d90c70452028433c8191028e3d9c03b8381186a17a45334077a18e02842a880770b4202fc16488d51206228c49289008d1715047c445a1a18e116403d8679045206440a38f6703fe17a416d84990d160b0a256c9031146240447f86f3095902862f0853d0b4101de03d82290322051c33c8f67014202fc16490ad065601da050c07b045206440a386791ece063c0ff8459102a10648418087060a2abc34285890586028416d481580f6116486385e905b61a2e1148191028e1c0c7b9818f1f3e3f3c1828091155e3e4442d44998d0a149c838445980f63e7c863849905ae205422c82bf0d1602fc59b854b11391a2e24c8b0708b323ec24c807b0d1605247d882e105ae20547788743056e1164055468b91f601ec7cf90c70e86126416b8815057a0c6c45082b710d61a2a450cea3121521ae07880aa8d17126416b8815056e1d0c0558855063601ec435824d0a96421c48544998e86431c03d8f9f045219e40c88147093220540ee88551ef63c6c16482bf0a961a2c44ecf1322851a2e18d8a9101561a2c043885b93ee109240ac743181d172e2e58bec8f07150c59b90748ea71e9c128825d1b6a2f9a3a5c81521b51abe1288c2c85030a0416145cb99de09846574499859611861238c0e81c330d420c86af05f2) (ReplayFast.packedGroup 6 0x3c3402d890b15d5024e07980bf23020ea430e841701260c9c05f81928c9b299c86a463794960f5230ec09301e20bfc193805b044e42d40c58149237602fc48588e9137e24645ee8bd31bea0a3c723409381e603c417f809286cb0fec76140938676089c162805b1f423dec0c590b5017e0a9407291810692056418082f50532024c1b28a1b0912290c6b2436582b202fc5218cd121aa10048a68d351c96277a16cc87b1331024e0b5809282c72fcc5f34063930215544bf405b80b6058c079822706ca117403182cf02c611d4459896d096e0b622cbc40b06db023c30e8b0e82c703940788063058a03cc02d822702c605248ad8b41201a193420b84770b2e18d4499845b06da123431b464d80b6089c079816322b6403405f80f100c6163431bc0bf0aca03842b182a512b6098c12e8bd71979058e05f856501ca03c403182cf01e6016c0b1900d0c6e105c1968c0f13b2158c2a387df1df118de0b1900d017e15940788063059e03cc02d858d0d91058e05f856500c60b14079805b044e3f147f9816285b30fbc16c460787de413227fc953065224ea1f7c9390652253a1b2c8c122b50916331865108263c24047836480b70d24180805b030e03940c282e7017e159412280bf14850bce45e85551175091650181fb84a62aea02dc063054a016c0fd80bf0aca061c0318227058a0b3c20b847706760e14385848514aa29820bfc4ff1da5016e07881fb017e15940bf8187083a13cc276847105e600ec298810b011e3dc41f58c2d07de21ac283850b0aba368c31b80bf030e107427981fb0022016c122831311be042a179c0bf03f2089c20e847109da13cc03182c503f615941d883b7076a10cc006800f0a060bcc1f588db148613fe68c84031dad136e667839904b2097c6c9406381e6018a1b6c8d11e89064e203894f032625ba031c0f100c5068e354869d161d064e8a7895e814f38640c94059929e25b44b8896f188e257a00bc059002d023627f8c0a80c702fc0d1806308ea1592031c1a3014e039405f808d014e068c1b6857d23a6434c031822720be193429e8f1286db068c05380e5017e0db4046c16d0c0e193432f808d072e136a046d0c705ae0cac77c82bb011a2f6426c4607817e15921b6c1a3014e03940318227017e06247e28ff302961a2c876841d00763f9c048841313ee41e4303836d099e1fd2303c9110825068e86380a701ca018c05f81a302da136c5e98c0e89b7089c1648f148347018c053822722b62052053c0bf014e11d42b281a286b7023c1f541a3814e13b420b8063159e039411380bf218e0d6c2d28a351e66181c0d1880f01c1072e1da85011e36303a053c0bf014e1c8c32c856481c3253470440a7a18e03940538ef9017e038439185651c0e072c26d461d89360fb226dc5430c9a431c031822709b618741648369128118767e9861d145d136e0d3838b05f20b248208fac839702fc2b28543218e039411384db06f63f4c517867f0d02072c12688c185f2402a391c0bf06b616941cdc45d06f60e6a364c32d0ac50d6e03180ab11f5038603180bf06b61b2419591d301c11b260318c0e8b2f275c09d8476880f23ec2cb896e86b702fc1bd8a9d21b50bce79985c51f1d029e03182270312051c8ad80bf05e6029c1958f670a7a43748e940a780c6089c0c482f320be051c05f8e0d039a029c2d242b3856623ea179c063044e06240a280bf08ba101c02090c720be456c18382f306b60da46ce8a2e880f089c82f81890d92101c7c680ab20451b2605f82270312417c706814522b6431c86d870306d23682159c92b128a25bc1598972814f431c1bd80a686cb126c79241a38cfe068a0edc8b90ace22b2049c03b0125018e391847508e2431c0b9822701ca13cc0c28063011a34e40ed833f0592239c14383651181076e86380e5030a018c39184ed09e611d4238808d0d920d748478301169d018e1d490c701ca1c8c27680bf03b611d4238806305ad35965eb8cd080c7018c364c0bf146a16947df833b0d91018e66c815901ae359447d863b13662e8c11c804300c5359619d83b5076e1404005824d184d35267d58d37834e00e2391c3450a2711741cd4511857e3c82243c4870a223ac428c8eae8a2314442898eb280c7018c01087229a1b13bc1d54cff84a23882676c4911ee125764ae83fb1d39336633882c305824292668ccfd194634b476a8cdc8e2f147c38b4c8197ae33f469583fd1a492f5e5eb8eaf07fe3b825ebc40308023aaa364c6371909045608a8bd68d371b4c364869a97af023c24b8bd6986730cc4864c6787520b5a632cc651c0214647014c658a2e144c2888e048d0f3194692449da1663eac14486870939319677083fb1d8d29ce20183f91d89246647a8cb5212d23d64c2855513050e666b4839914e635a2452c8f5114a313448c4c339bf609447164c2f85223362616c49707d1218665a8860984f266467c840321a9301e7028dbd1daa35025f3cc6918ca0fec5f74be3868a0b825d7cdef175e3072554c2a510af179455448219042215a4cac4d109aa135c4ca4be182ee00d40b5812f08312f7668f8bf704c232e25e3cd4904a6301a5dcc1f103fe2cf40c6494d929a321c12f8c2093bb40c44ee49fd95ce27f221bc5e903b50a0615382dc8197032c140414f829e10da1f7c08f07dd2ec625387f485a7))))) (q (q (q (ReplayFast.packedGroup 6 0x95a274c5291c0d112e2258208820f041c72240d181a213a48244325806206320e5c1cb0bca109c1928b0689ef24346ca8c3285db0da40d441cb81e601c42f285a50a4a0bb48a286290c3a0c9c02d81cb0bca169417686f901ea3d6c27b42ed8bca169486380f501ca187402d85250a060d34176831319090bb68638a9d00b6436c4df86231d920bb40aa8ff10411188e56886fd20b2188a322c3870b4918ce17f81d88c3b03cc1d4807089d31b6427484128b1b11444fb4577a12a12ac4b6451180b611d421344f38bbe3fa220ec9512039089e05f806e83cf089c20e41e18fae079480f4167a136059c0f281e103ce1c62271c5ad1c85130e2bb8688859b37041668ce28963423c56a44a98aee26aa211cc97194a0a44649441f962a1ffa1b0c3611a390eae20083f31a050e8e1d48d6286c30d848008ea886cb3bf406c436380de01c21b0c3ff07fa34821afc1110ae50cd6426809911790bde276858d044f02fc20f422181e2109a0abc44f02ad06f60c38f8280d7003c009806a81ab012406a419f81621694261842681af216425d8892818b0c4c1244073850a2baa031c227018a06ac193805b017e035c1bc838706e20d340788c6701ca0cd438580631de6055418a831119f243541fd819f05763eac26c89e3211e147414a807305ed067e02d82c3227e16ac0de886909c5018e062838706f20cd411380e518ce0dc402d834d01e20bd419383a3044206840cf81ef017e1c2c02d834d064e1dbc1898f2506c2016c05f8c9d212e23d431984a900c50cd6062822701ca0de402d834d01e2105c19a8ef309da05541888e9f15d50cd61c380bf04423ddc1b08c9d0d020d8405f89b314ce09846f58dfd07f232fa113c383018b089c17a80c506be2a741bd837306c603c401d80f100b60d3419380bf07560cd486d8fab06c90eae05f841d01ca319c07a80f100b60d34193831106262f4c12082090d6206941d584090fe90eae02d80bf1e7a24641cc86a086c7016c1af837b069a0dcc54e80c505ea089c20b80f101ca12c41428fab066a108c1d540c585ea089c193805b06be0dec1b9834d01e203141b183a3850a3eac19a836580b602fc23f8ec912320d921b1c0c506be089c078837b064e016c05f836307320bcc48c8881189a23d21b1c05b017e06f44528c9d121e1bb432283a311d9031607280f100b60d7c1bd834d06e62a7417a8227082e1bf425882851f560cd406284ed097e10cc74f83630c3a3b42062c6fd00b611f406243ab80b602fc64e88fd06ca13b41d544b18dfa319c02d834d017e0b0c18985110d6219fc81b83ab073226cc179826100c612c45c443ab817e32741b0c6a90d0d0d7e113805b017e0ea463380e501ea0d341c584f307560d8415d835d06be3ea21b0c0bf07560ea41c580f5083a0b04188851106c2227a279c0bf09e61a06142864c89e7016c1d4834d01ca319c17a84f30d0207dc3b744f38752139420b838b00b60d3407a80e501e2319c05f831106260afc1048f7106c22c3c68684f31c661a7452183988d3b016c47e869c8d93058c13087a6844f0b141bb8385017e089a354c6a907f2100c76546a99a1e0fdc69546a19fc6240453588ec82af015c0ab43659dba0d9468f4633871e3a6c4c3812112f9138e3c185930c66138c09288f08c67049443088f08c3b34541fd8ebc8a7b22f445a846310b11316314871288e733d474a83fb1d2d112e2258f32844f253c46b870d1165072e540904c8187157406141bd80b602fc4368917123a379c479417387060b5a02dc17300b60e0c8634193824e06320b9c0f302e505fe2b2832b0a4a14f483791850d4105ce02d817f02e60e0c0384173817e46040b9417f817e05cc2b2804100b6089c3328659037a039477c8209028a2d041b88fc082e703cc078805b025e05cc8dd805b06f2064c113818922b6072c02d8193017e3f14110858d02fe2444113915b02e611d423986b70caa13142478547181d11ce113817308e6064c5a2818900b63f1411080bf0b1a05fc488861d05ae3d6c23a81cd044e06240a3805b1f8a088401d85311e0e18cc37c84c507ca0f7a319c1cd20f6032c782461d80fa3ccc20985091d9d064e1a4817282ff0e0c02d417380b6089c0b9818b0292232405f837107063d6c0bf83b5076e1404281800d1e360a2486a913f11f505fe05f805b02e62324113818f07063d6c1d48327216a05fc20b819282ff290c4858ea682e7016c11381731f8a417c276822082e702fc1a2805b070e0c0417a8383044e05cc19385a50c3a1dcc0ec819d0c660ed42198505087e290c0bf4633844e016c0ec80bf0b4a11740ac8b7d082e24646b2461d80b6089c05f81c5113e16320d8d077036111862a780cb1ca9080618e86332081024e2988f9680cb1cac4cc405b81e6089c032820100b6064417f8a1c80cb03cc049805b00e2089c049805b0322052403284611ece0a9461a80bf070a235a230c09300b6089c0c8806502920b142304093817e4604079809320a6089c02d8ac9029607fc1da85051e66140478e902b0866187447d8cf921aa0a545d7469d97ba29cc63f4681817e41b486d461d80b6187417f8fa08c3b089c04980e50412051c19d82c5048e03c47868349054a187420b83b7076a0034281850507d63ccc1db865f99f243541fd87e88c3b089c1048147048e) (q (ReplayFast.packedGroup 6 0xed4006850305120d3c78840fb939a0edc1da81b917e1001e08f83f307f61a8c67e857d089214742b6800701f3403465140078a76347c00389cd1a59001e5228a490fa205043aa875d1a321e7c39e87c701f23d545fd815f100a000400380fb01fa337449b90fb0886120c1f084690eae086c38f453b876a3d544e683b708660bdc280850517f634b4005800f1a32101421e87d10886111c3aa8d0713ee1c3c02183cb0a76092c66440b3810a075c0594719820e406a361c59922951a8e498857d823e0fcc1fb8eab07f6414c6924449823e0fcc6ea811f07f6414c65e411f9bd2047c73f857d1a1e162c4ae8f551cb9047e17f8d73023e15f468784031d8e162c4ae8de9052a10cc7608f5518ea112476184ed076a273417b83b708f2140476684050016110c22387d11d6a27dc3aa80430e1e0f2c29d824b1c4d11262c5857d1a1e25746b98de90a3a0a547aa8c750046057c4ef8007000a0bd4351411f8afa343c2c5895d1eaa15f4687858b12ba403402d857d1a1e100c763858b12ba2e6c08f84ed076a0edc21982f7084e14140078ec10b7210f421f8449091617ac26c411f8afa343c2c5895d08063b1c63a8d731bd20a5428e801b00b605645cd90351f42273476687d11f3a277c3ae8ec1000e001439e86a3023e24dc04d8f0d068a13c43ef46a39bd235cc73080fd20cd16fe2ee84268afb03c48d390531d3a0ff40eb8ec6820f042408389c088b303c452741418eb61f843ae80290bde050438c407b853201ea102c0d308b1030e10280c28a1f446c57144578dfa115a028c0510d85142e066917c819716fc0654065817e0192274c6ab118d01ee1cb807a8987446c44b44a3864628a222bc67f22590aee0f18cf683c3078484d42a184160834107882280cb019414e81cb0e9d019615084c3056e0aec1ce80f300ca1a8c27440658a1e0a7426184570a160adc7d58d3d001a004407982a10aca1a8c35c84a300c9143e14e84c30a1615f407982a1056e0b241ce805b045a1d947f48c0f069a0c54642450b86e60a82274ca2f1e12303a261c4c3053a319a261c57d053a0a1c82e8457143e016c84281b888af0e1c15043d388ba4042176c37905d90e8e22b84550a920f4a15accff1ba904460948fd681df2b7c244850b0bce10fc0778110854f13a46b682a71b0a0ad42008ca6856b350c26182b507463032261cd830986358c12f8d428987130c2878c0d01d23ae21d1c25304ba352c1d18d628cf7102417b44a988122d22153c2a51a860a9c0798c0d095209846c144a9854e03cc60684c3150612a46be84dd8a4a3efc828867b09b90a9e4098ca705030a9c1404829854a01c2409c2a5098614fe2d28387071913a687684e91eaa3032274c50f1b05130e26184e90a1e3032274cf551a860ad46c182551a9601346b68f43005e329c20084e88387021c01789fd0b623bdc0e144e98bca3612261c5e91b050e8e26185e90745130e2a18249098636142f088291025130e2f484e918cd0e8e1938a8305560adc15f8d510746130c6c2853f05c2350c3f380f1194d14fe54182bf09863614274c2a3194e13a429f44c38a860a94261482986822c0a40ac2a318cd193e0268f428b0328bc3278070856b20542f48565008203cc037806b1afa0ad40798afd21d636140178581194d0ad66b882b5087a323c6bb48158bd21594356c0f30a2201ba2e6c02f0b99160607991a90a7f10046b642818bca0a02254c2a508ba017403885250bbe2a0c2b090710a7e12a2156c57b091228e42c08015087e0ab428286ad0bc6439202fc5b900bd16c688c89d30092012c0e1431d8ce20b042d88cd882a3054418e466b8dfe19aa407c8f705c11fbe161829905c11f7e4298f2f107d1e0e20a89248edf35546c647658afa2274144472380b610fc21c8fc300d642d2062c6d30d961b6c06247198bde1832386c6f106661fba385cfa50da241ea192c2c3156607c40ff832488a72964229467b8af219ea354c1f103fe06320bcc05b02f205b420c46a1809a00cc7a1469d8cb61592344c0f321d5015602a8e131b7e094412982551ca231447338a9b01e61a2403785e91cd205ec41490bf0a3a355c16f8e5f00520aac1d987951e1e0a8c14c869d19c119160438f4a8c5f0a9c140c6450501067e152819e867f00c40be897880ab0154152833e80ab015459182bf0c5e399c2a186a1098639a40048ce10d521ac60788eb88d5318bc2f48e668987178429284c31fd51a863508c511b7e097472846a18d42258467046a180aa0adc71a82ab0d52314402686b10d4239a2358c62f1cce3d7c07985430bc23fac1708a5f13451aa63178e6700aa0afc591805d00e21d0c51780091cd2178452f462f9b7e18bc354804d00aa0adc71a82ab0d411aa60268e690d123d0c01883068d433d0c6df802f0fce338211dc76504ed015602a8e671b7e08ec317c26118a108ee7c1823b1b7e0154733826118a240bc81e85010a0e18bc344833f9cd20a8c0048ce084771a8416b823b18a240bc81e85010a0e0cfc31746a184763e0c628423b80aa399c1308dbe80ab015467085e90546399202ad02d00aa150c1248b23001239a42f08feb04760a94431469d84ee38d2344c0f31551023e04787688d0f00bc75d8a8d0102232c03346818cee1ca2311cf25002a0ab230ec5690749095e1da83b70a02) (ReplayFast.packedGroup 6 0x1e542ce413d854a04f23c0c2a51ec11916563879716ea19142008a5084f3135c26a82788c8b1e045ed864501e217a412e8eb916991e5e3c090ed17b51e061308645941e03cc507864514a21e042008b74811f022c0474781a17e2f6c58b825515f119163228f5516e919161f98ba5005e03ac322477f8b0201ba3bec3571fb91d9602d88768e330acc1c186f985ae016615580588cb7224c19889588b8337042008dce8b030e0c1bc858100b61eba2c0c05b0842160416382cb0b5b0e1c492458186f205ca08dc029023608ca2b3c21922b9072e1d48b72837f27dc0e54193801600440a381bf1bfd033610f81ff009203340c9428b8822013c14544b78e320ad2203c14b08aa2ad4209414f9256016616280bf12de016c3b284071d36196c02c40a988ba159a02cc05b110e02fc3b290df0f1a1f9420388fb073e016c495896d015201644af8cb50b5a2b1422e8a811132154431489730e263e0c2e040a992da437c3c787d900b6170c71489730152393465a84a7096e25ac22e9111150222cc0d0814f20263c8c31486f90b01101e3b2805b080e196e1988886880f016c20b865b080e1dbe10a8886880f257c2d680bf080e40e232dc0bf12dd170630986170b8201c432d907d0bfd1da637388188ecf16cc31045cf8b2a173a3b2c2b3129d1d5e16280708d3b17a434e471f8d3e0e7227bc42305260a546984353832a0d4a0d1c71f037a03cc14081a31a8e13dc15a83ff0e9f1c7466b42b5856a363239ec7111ea11c7e0de873d0e3e3d5415ac76f05691c7e39e81bd1eaa363212cc71f04b11cf60de87190e5b03a41518a0c8e3f094412f8e2e8e3b1c7c128825f19911c4604080830e211c6638e87190e3e100412cce0104b2366238fccbd04b232a238ecd0b0802335a38cc25104be33242008e2e80c7325464982551945011e0238062807f011c01f40ef808e03ba0b7c04702dd041e0238106855b011c1564717808e3ef202fc04700bd1c46023876889bb011c26e41c3808e070a2d8c0470b611c360238c6c82f3011c0bc4687808e1a1a047c047011d1c2e02389ac88a7011c22946ed808e1c2a311c0470c4512c602384b08c6f011c31b435f808e0d7a371c04717c10916023824482ff011c0bf40a3808e028a20cc0470831167e023859e837f011c0df410f808e043a0e4c047039113a602384e88d17011c34541b3808e06ca36bc0471e491b1e0238ef28aff011c2bf46c3808e422234dc0470d35044e02381128abb011c2ae43e7808e0f9a35bc04720f51a4e0238a768d23011c78a45f7808e17da20dc047083519f60238f888cf7011c7504657808e3cc232ac0471ec518860238f3a8bff011c32b45d1808e3c222e4c0471ef517160238ea28b67011c550401f808e007a2cdc0470ca916060238766830b011c0c2456d808e239a2b5c047144501f6023807c8aa7011c4fd4535808e272a27ec047113d13660238f0c8937011c441444b808e1eca220c0470dc51096023867c87bf011c2a9439d808e1362104c04704110e5e0238f348727011c2254391808e1bec33f888286ab013c1ca430f93e246fa177c4b9042242347ba901885db10f402385c50bfd0b9e0ff912a8277052409d900b0686016c5af82ef05ce1c0c114844105f60be45428f8d15ba27740288a7d1e6e0afc18b82cb12a20bb424d820508490b9e80582fb0c560d0c02d82e10bd23b62158c0470b010a8602387188517011c10f8e708427102443541fb80661a220f5c04700b6060c4e541cba21e0a2a09ec1cb0891027e1c6805b10b2027c432410185ae0acc16d404782020edc0234101808e00cc09e89c7020207ec55d413d82020b9c12a825314050406876804681770a841098820808f02ec08080472236291a023cb85008e025408080bb0e590406023839d072e040416b82a5224604f2080c2b103d6040488d820313750ac605d88cc83d702ec0f581fb84b60b9a0f5c1fb05cd068e2f29112817702ec2f482ff13b20e741cb89f4817742f486382a5008e040417380bb04a604f62008abe81771004503407989da0bdc207841101760c3c23b84790ce201e432c865d0a222d6c4668ea081770bdc208840f0cf613b4223844f089a01e45cc8ef30dae1adc1ef40798346121201fc8830cdd007628c85f1003a13f4545912f0d261a443ca879d0f2e1cfc01f4063817e15940314039891200e201fc7c91daa082c3b88b31032a2cbc2f880fd0056201405d83550ade1d4401f856d0a6a206a01fc03f00f20e4205dc621072604f407e802b0efe1e043be8779100e07ac3638a171f4e02ec29a85c90ad60ac42d9457d804600740158bee8ae30864310870c8adb1c744068fa68a77083c33a419d833a125c53c8eee89fb1c5c51f4483a31220aa224c57b0e210b3e0798f371fdd0b2625b88a285670da405f837b05920b3c15943e190ce243a1ddc6ed0ba10a2627681d703e506e6009800f1e8503e607c8cbc8283166c1dd800d001e15c207dc51d0f7e1ed43af87fd0d8608ca07cc0f9000e1824683858b1eaa2fec02189cd08660edc1da8d2d1a32003400785030a0a166c1f5843d1a4a101422181410fa203ec67c41418eaa1d6c38787e1023f0f2c27e87f681f70a345568398800f162c08f83f307f611243518cfd000e0a342cc83990a3a403407d830105ea33746968ca3076e))) (q (q (ReplayFast.packedGroup 6 0x13c8e1849f00d211c44cf42ad805e05fc01583fd00da0ab43d78bc5170e013c0348187168e1ecc08acbb5022a16822d8c57f00da0ff453f8a09158225841018af304a22d1a2d0c3f1174115fe01c80fa83a700e404781d301e228b2214c2791d0a2a2a0e9c0f101f7023c0368a4d07fa290203fc9ff07fa282201cc4d1007203ec0e98b6100fe298c214805b01d627840af889b00b6135c20b8894885303ec54c8429007202c4146817f01f6074c5b0807f14c6135426887d10eaa1d743cf87c701fe2a1c8ce89e081ff021c04285ec80ff01fc07d80391c56016c28786e30167278454c825d164d01fe01c80fb01fe298c01a817f16ba46843dc87ad01662c0403f8ab916ad03fe0bf81d301f62d748d087bf0e7e2d8401c80ff100a27840758f37160910a60eb803883a700e40eb80fb0072074c531817f09a62a6421487550f3e1ed47958b5d01de2d5c03f8b0105360b72214c03902fe1f4414682dc85431d7c150433f851a0a863e88a9883a700d40e98179054103ee07d84ed04db13444b640fb807203ec13689f9004201b45e2833f02fd09b607d803902fe09b402d85a1085200d40e98e2b0afe405c14685b1219e27222d8c0212346433c555457f93da2e3c01091a28853016c2d0817f0a3210a44f681d514d11466010802b138510a605f817f09aa134415691a3147e1e643e284670c8214640ea877514da29742bf8ade84db03ec01c84290b4209b44f68bd10a33270c0bf802b055a281426a84d11516468c3ca879913e61c3c3e2848915be119c7bc85030c7210244f3883f1fc2273a136c17f00422e540ea879523461c3c13c85190b6229a41368a6c8b632f448db45a182fe01b42d0802103aa0fcc8d191aa8b4301b41f98a08885305fc07d806d02b2168450483f302fe056407d85a1007227b45e884291385168626a84d116122e5228ccb7717a229920e5c4d709aa134423487c10f8a1c3c3cc81ca885305640bf84d509a211a45768a8a847b1a245c341c381d616c44fe81c30b0210340f340fb80da03ec5e2803902fe08f4538802b067f468c1f98bab01de2e4a11ec0eb0b422ac40adc28d219d03ee01c80eb01f6074c28789d281f703ec0368a7f02b60fcc534415b807200bc0438fef01de29945368cbb191d03ee0bf803901d613542688a8b0f321f1423481590b6100e6047806d149a28b407d83f31466056c01c8a2111a628620eac4d509a22e540af8b0882b7023c0bf8a2d142600ac8d18a3681f7023c50c80fb146e07540ad8a3c83ab023c0ea89bd04ba0bfc51341d5811e05fc07d8a3700da293428c8203144e19042ce87990fc20fcc306823d146503ee016808f00da293407d817e82b7023c17f81d5144e0cfc12e89bc811f023c20087de817b00c4344408f82fe1f7c430815b0d1e023c41184030fbd023e21484d709aa1344253900d028217bc53490ed076a3d541db80bd173a14144f6800f0eaa1d7421e870f0f8e3d343e48447011e214a347c15b10c21f7c0bf868f171e46843df875f201a29a405e8aa48d1f056c43087df02fe182434784d521da3d542198bb3104227ca347c7a90f4a1d7c3dd91a1080617bc05e881a82b721845ab87df02fe2a642018b6310c62d74244815b21f62c4a0adc17f15321f7c4308b5710c62d742018b631e8e1d6c3f08489052a00942698db9154e1a3c2c989a1091205fc3de83830bd2056c5b484ed0c7a2d82431c02501f703ec8d0486187f61f7a429cb6102820fec5c9483f89ae13547be482389ae2adc7a387550e1e0fec5cb860921da3d545bf8bcb1e9a27fa410d0cb16f1206e8068a6c90270a6414247df80da1f7c5b7806d158243b47aa8bd504c228223efc06d004e1f7c5e283f5174220644098b86903301b40bf84d509a228fc3ca87990e1e1f1413c846903fa2822409c4d7101b10244af4115888e10241e88995022a13d400f47df80da009c0bf83f523462e845da87df100f0ffc5e647df89a61344276848912f91f265bb814116fd1dd65e084d509a2467453d45ef954a2adc0a08aaa891b12341c945ed960201fc5ab45d79c0e2b5a279c4ed12d9072e5a983c4827b175c828406da05601b41528281027a072c5ab8f5d08930ffc5cb42ad89aa13442f641cb85020a94036902b027a0fd41fc8f5d16c504f65168a330bca0fc47ad8a40811f18f4233406d8af60a9414084f3089214b42f2806d14922da41ff8f5b179501b6152817f050204f4224852d10f2179428282ad15322d440368b5d04c22784079808f084e10843ba84f5081a125c1c9406d8bca134c26a85ef00da278412f81cb164d0ab615687c9004e1ebc8d18b78855b0ab43e4ca31143200b43d742ad855a009c3d783ff16fd1ef626b84d309a2242420a89148f6746842f787b50ffa2c62109c44704251ebe51f86459d0a2bda2f6ccb3147d08f62f6823c8a4b14944e482631579149612f825d140905fe3228bdf02fe0a04528417f958e05fc507864517be1ebc292826117b51ebe3d78ba50c8a2f7c15284488f5f19145ef83f520562dd20bfc64517be1ebc5d28d4716ea05fc1fa8a5082ff19145ef817f009e03ac3d985e5084d1ece07591190b021ef23d7cac702fe03dc39d8af904aa2f6a0bfcac70c8a2f7c3d78bdb01e6177c2138f830e8605fc51d47af971619145ef8d4716ea1e7657b87978e1e) (ReplayFast.packedGroup 6 0x1fe01c808f07e60ff403f8289172d01fe01c852b0a0617e4047891301de3d947b68ab7092a125c206859b072613d407d826100fd03ee33d8480800725840d14001811e09cc001800103aa298a000c23700062d848cb87bf0f6e1cfc3d0883f15ae135c26a80fb16d208f429b815900020f2a11ec83f15ae023c26b8b691e9a247c4f041d5846e000c5b0808f047a05fc3db87a1107e2b5c15081d513c10a8601c84d709aa010c86583cb16d214cc39c423d80720bf458942378006023c26a84d1047a1edc3d087c3107e08dc0368a6315ae01a44f0899b08d109ce85b8038846f1edc3d0800300723e2c11b423d8006465c0bf8039047a0bf47c58b12847b023c01c8005a16e298a001c4d709a6135411e842f085a000c002423d89ae13543db87bb0f421e641e183c509f22d4a0eac0eb13c903ee512803881bf09cc01c408f81f60a8406f808f03aa009c26b84d309aa08f4217842d000b001427d8ae5078908f60ea82a101be023c01384d709aa1edc3dd87a10f321fcc1e140fb8542037c01c833f01f609b4278835f022a0754536811f047a2eca150c33f01f609b427884ef081233b44db82ac81bf00e419f80fb04da13c41af8115011e07540138a6505422de406f8b8286bf12242f3835e854300e411ec52709a625ac13680fb09da0cfc01c84d5097e122411e896881f7023c0ea811501f60ffc53a40fb867e075426b80fb05422f2c08f880d16fd0a860ea83ff011d03ee19f803901f60a821fac4e921dd0cfe19f81d5011e0fd40ea808f085210045d0442989ae257c1368429097e10542e9442984da13b40ea808f0072135c26984d507ea10045d0852b0d66265c4c7842913d618a42cf44298d6614ac05f85e30b7217842fb8aa921910fde785817e867f075404783f508910c3e359857b23890ab600f8656854307540478401100d088e1958ada83d31a7c2ff41df8982068411281d883ab07540368a63011e00e426b84d309aa13440f4822316c606bc45888b9116e105c20a83f908062d5c5b783e30a564394353867f03bd088e0f4808f09ae088c150841712bd0a86422809b1165088e0f481f3007107a60ea806d14c613440f4896d09ae134c27684c10b022d844b1888b082e057c8e041e980da023c26b84d116c607a4150822312c90a860368b6303aa023c26b84d3044a07640d08963044710241fc8b5683d301b45b181d5011e00e426b84d303d20e1c11281d903f206844b184150aea100c5b741e983aa07bc26b84d303d21afc268897d12ca06843b9871703b22234425822318de254a11ec4532396040a109cf8b16a1075610981d4846f135c26a8279078a278401e8af4842700e429381ad042627841018b27153209442f485d6842706b401c85e9153209741298b2715ae150c7b441d5835a2da40ea81eb83a627820efc421070e102c34988b483ab2da454c825515ae097c5298b2683a7098454c41ad9f1600e20cecaf704f228120ccc54121ee00e20bfc5f3020a10d2047c08f14260456182803881f715ec35a819881bf14547ac9196811f00e40478a4101f6045452490ef0d6a29341fe80de822b0454518806d023e28b208ac08f148200e406f84d712be0fc42048a3281f701b4516808f14821b1426b81df03d21afc26880fb01e625b44af8845082a0ff439b896e81f728f408c84d509a226f40af896d12d22c3444340df939a28b2047c03900da28b404789bd01f628c408a8a4d0d66037c08f8a4881bf14ac2ef913501bd047e3228ae0822b0fcc51984d709a613444af896b12da122424884152142235a07dca2d14b6135c26880fb149a0fcc51984a9081215244c889b709de0e7207dc0390d660a9449a40df8bbe0c3c5c0857907bd023e0368a2d09aa13440478a3100f228f40af84690f8a1e642ce8a1880f301e401c408f89a201a42798a3c80db273401cc08f007201b48768f551432292413089bc80db414c01c406989aa13440af81ad04f100e6034803901be04540ce806d04ba047a036c03901be03ec0e9811500da07ac5e6411f80da0ff417f8b46822b00e406f806902fe047c11e81d508521ed411b91a100da084c1fe81151789084e0368bcd17762eb41f98213172d08f606f8069004205fc28f9060846f01b45bf83fd170d06760368ab707fa2b0208fc06d14ea0ff453f40df83a600e4047806d02fe134c2688a2d16de2d8c34a83f716ae037c3aa87cb097a06ac5e780b1067e298a06fc08f145a05fc0368b6f00722d8c1fb8b570d2a074c26984d1023e12f40d58bcf0162298c06f828d0542200a08fc7cd1002037e0bf870f00da2dbc01c8b6307ee2d5c34a806909ae134c26880df16a210244c8898f08ae264a06fc4d709aa010c08f406983a600e4047806d02fe134c2688069145a2dbc5b189e10d2a0fdc5ab85cd13fa0a340d580df097a298c15087ce81bf134c26881ab0376071c25e84410f961e7c3da80ff2342037c5ae40698afe074c01c806d00d22f344ff819d14ea07ae1f98b9703a22f3a0cec06d00722f340e9817f07e62e5c04385cd1fde0a345bf896115d220fc3d4875f0fa22ada034c57f00da16c401583fd141200bc0348bc5103208f2034c06d02fe0ff40e982ad17aa2584579802f09a601a45c3883f0f4a1eec7958bb507e22e847c181eb033a27f2034c1d30072134c268873b046e)) (q (ReplayFast.packedGroup 6 0xde15185e9017e02c41a38037082a16b201bc6ff0bca02fc5ac83470006079c2df875305ae02bc4fb80d3006e0d1c28986e50602199c7cb8a971b85015e33481cd002f18ac7ec40038bd202fc0b580170dfe015c0a985d502da2d6c42f86690ce2153467984ad17d2186c22784df020e000a0b6c6ff00ae17540b58153073a02fc19e834710aa0a7c151880f05ae07e40f880d30e16079a0b5c0570dfe054c2f485850861015e05f805700a6044c57341618bba0e720a9c6d30c5218da09ed0c30cd9049e28686ba823f054c60741158092104a086c39d0d061b5a073c9231bed019e033802f22323aec0738440820f116c20882e68207103406a40ff9202228c4759043120d03ee1158b4081df079c2de84c681bf021484840b381da0b6a056c19b00e1029627a8230811f149c24d856081071b6c125408185720a0a009c3190a960934009856a80ff103c1e7401d82d605a40b680708003000400e40798d561c7a025c04b1fad01b62d9824c80d3073435b403d88fe0d8a00fc6130c2e3f7c0f4801e80730e8c1e8401f8d3e185c3098fdf0b361bfc7ef839d0c4e25442f2801f18ee0a8c05f85cd00e1007e31380bf053602145ac8f511a4e2d6a002c2611809000e089838a800300040cc800480030004047803900062dec00f828916fd007e000800316f6001406f8b87011e40241fe8b50800b00040028b83003e098454f4005807a007c02e80030636001400f803d168601742924005800a098400f400580f201b4034801f011e135c26984d5157a2aac0028a57006a257c4b4896b079a102424f406d807a007c0368abd04c62a4a036c01f007a0174001831b17d230aa034c01f00da03ba01ec3010071007e01c830100060004047801f1672276c59580eb002d007e292801f000600f412f8ab0807b023c0758711015a023a00fc001011e2e0c1aa8a04802f1c4400f4005a3321fc2001c017000a00ac01e84d509a2057c23487c50f320ecc28d8003011e0a04560403d800601a44e44003807a01a401c8003140a149c03f89db0bd2381c12889ce80ff01fc001c005002e057c001407f807a01a401c869d140900f60348005007200f40af81610602276a01ec005002e00ac26a84d11612344200fc0eb007a00bc00f406980d20d540474069800201a44f38017153e07f400140698002001400b815f00062a7a00bc001011e00e400b90b716a1007e77b8a870b020a2c0f3401780da023c00b835513c1005e036801703322da200bc06d03a50016047803900d20014034808f003e071c00b908502ea05dc0d680b2802f023c0e38039002e023c0e3805b207d007e034807f011e029404080830376007c093408380d2029402d808f207e020604780390102020c26c82fd0faa42dc07f8b5d07ee2c4a052c08f014a074484240a58072029400bcf8b0072023c01a897916ba0bf41818b13164e01fc0478035020a17cc0bf87bf0eee0ba41858107002e2b5a052c1d1011d01fe0008213007101a608a808f01e213444b6845d09ae257c0008a65011e102420a8a69033e0fcc53f403d809e4462001c4d509a22c242ce4001822a0004052851900fe067438787951a22000403f8003178229ec0348a04800301fc0018001077e00e426b84d501f6040c5d98a7b0bf23ecc514810d107e0f141e18aef007a14cc126410d80fe040c55e87970149040e57b87a50f8a040c07d810d023e13542688a930c86119a08fc0390606295a086c79d0149040e07d807f000600e45e08a7115620c0c12f8b3881f7029403f800301f6047c5e040fb814a01fc08f8abd014a047c03f808f0a4616740e5879502b21c3c41f891f15dd03be0e98b68814b01b403f8b6903d601b40018b6100fe2da457b87a50f8a029456b82551531029604780eb005e1354268804d171a11a203fc039011e01fc2f082a90a4e04f47df869b07be207a03fc00300fe2f1404784d509a20294504896115e620fc3d287c503fa11a2052c07f00062f1408a806914fd01fe0368001011e01fc0528b5d07e62e3c1fe81c31759029601c85f900fe03cc2c5852700060efc04780a5138227f44f489d3087a0b4c84340a581e600e4052806b0e990296079808f014a020404185c500cd0296047802f0072149c00183bf1ea2401459a83890c52040a03fc07f07e60ff428d8001014a00845728278814b023c4f989ff01de27b203fc0390a4e000c0368001011e13542688b5d16c2278413c87a50f461f143d680ff00fe03ec0528a6302be11ac31c8fe0814b00d4086903f014a02ba07dc0390a4e02fc703407f80da27840368ad704a62a62001c00100da000c5ae807f171e0fcc0478281176901fe0008003011e021c03f89f3015b0a8c7a8407f8002000c555826104ba2ecc21b8b32800701b401c800300fe278454c826107ea2da203fc08f01d61c4401780390bf202b413684f50b02446468990030881000e01c808f00fe00bc07587111ea202b4001838921dd000e001807f807201fc07d81d521e2135c26984d1046e1ce42b2839112fa10544b1423781f600e429283011685075601c865d0cb214945a140fb81f61544001c003011d03ee01c81d501f62724181825f13b5075657b870f0f2a1fc207dc11f138501fe03f80390a4e14ac0478bd50d460ff40778bca80ff00e42958af70e1e1e5403f859d1581) (ReplayFast.packedGroup 6 0xe3414d434b86fe0d2c1be88b286ff0fc41a5837f12e50d2e1a5842687e30ddc1f8834b869628ea1f8c96d06ee25bc14e88fa85630d2423a861911ba44f4557838500820ac21eac4b51de90f4610c8810879f21fc20f887c878b0a941e28856879b013c31b43c5854a0f121e5c99919f20fe43f443c585661be21dfc3a901a90ece1c2838310690e8e115847121690226044809108250b6626582d8872f0af45a0806c87272b347cf867c8447178411140df81d2037a1c8c12f08f506d625c81b4869711d46e8834a867f0dec19f434b8e12160402d813b069601c41b28fa50d9e0e343a7417982f240f214ac611052a30ba1c4c703231d06ce70281b300623d0c0268e3104a2080c74941b383660d9477241b387123814759825f1d263e0c0ac81b305ea01521c4ce05006642fc7a18ee5009a26921b6c28d15950d962f4804086ab147461142e5a01a27340e182c500b643b41da83b70a02140c282800b001e092c183911d06de0b94454847d0e022cda0d6c0f5035a436a186c9a704be09745fd429f8a2e37e207cc0f91a55095e25d881c8223098c12d830c81d716dc36a86fb05f6049a06ac355017e0b4416587090222217420a85e90bca3e0c7aa80eb1e6e035433d823d205e01342a582570fe904462f482d1017e0d94058835509da3e0c79b836d0222013414f436d86aa3e0c11782d1017e02c4165810d02fe172414fc29f0e9d0d961aa80bf0efd0d561bc85e9017e0b445ad88fb102602c42f280aa867f0e1417040fb8602115a03bcf9f00ee03ea15dc6e90576424a195c04d101d0c966628cdd04aa32b2190c4bb13710c2e2a88ccf10260ae217ec95b05f90c0e19e8f1e85fb2fe43ac8c88818f179406342e99bda098463c404180821592173c5bb1565040e151861481d703ac39e40e381c6040a009c6cb002503360668076807f189c01f42db8aba0db2042c00d0109074637a81d080ff151403f408181120202169c41d073909160fc82448573096468542018aba165a0bcc1490401028e0518396806b00d40bc42ad8bca0ab41528b72855b179415285fc8553103433d42a18752333a14fc159013d06d647f908d03c606d43e9429d842212e42ca85cf0d821ca20dbcf55036d085e8768216810b00540428ab28537164c3b442138e023baa0d0c6d305f20c82020c5e901e601043808426808303cc0378349034217a4020861b20e2381c14d86a918060d24079837704250a6e182804181e601bc1a481a10bd20cac79b806b155e1a144a88f5f008205d422581f905360da41bb913705b50a6e0fc8c02808303cc037834903421a1455789511ebe17a4020806b0d523f1c3f790ba834317a4356401b83420d4460b801b19610a3e1bb810082531c34094404b82d2012a145cc9f00522e42144c5bb0b6e16e473e90b884f331741fe83ff18c20a045f6427384e640ac667427384f209cc6658289051e0ffc71d4289999609cc13c83ff1b9509e6667828d1eb909ce667828d0bca3d6c667902b0bca0a345aa8f610b4a33bc657826117da03cc1bd82e084db03d427e42578aba45541b642438da2153a11ec5e5096d04560278114846f016c28741fd80b62f8a0f7cb71013a21420f5cffb108222ba0a2c1eb18b608dc026839503de08dc0f58c5b03fa03cc583814506c508de0fe81eb18b61c6c6e480f31a02084e2f48f830e863104195806b1e6e0b6c84e918509620c920fec2a3054a07be0f58c5b0e363f9481041ed8e021bb20f5c05d0e4e07ac743871b0c1d07ae2a8805d063507a67c1807083ab086405c86bd0c01074e0f78fb483a31bc437589b0839b13dc2118d41051e353a0e5c5f101fa23120e3c3ed023a125424e8afa8073104401c41c3a05643b40e381c308663b5c0e58f5518f9072e1308df0838f111c12b41c39eaa414c21983b50a020edc00583d5088e070c65b860907f637920e1d053086643b41da8501076e002c1ea84470c12070c1fd8ec104c231c20e1cd19196e09845fa41bb853212c20d9ca95054d06b60d9824c8247330c61840219b9e37141fd8cae800b34cc0918d5f004200146ac4123804243b46ac4021876206b46b08123180a00846af81ad1ac2048c0dd41ad835a10044988c988043008469941ad835a32640e18d5d07fe35620e1cd33038e17a40e141c79abe00167aa8004838714a470390bf1dcd06b614081ac837706ec60241ada0a635746ac83fd1ac1048e15280f30bca18bc29f8c988043356401082a3054a32642008d608043070c6a68d590042071c6b081ad0522048a0e3c5e91ab216947b086b91ab60fc46ae41c3850a094c6a241bb84c234ca0d6c51b076506860138021005a2f920cfc1a10411067631a88a9073a1254311419b85a204ea0ccc59520b505fe0f68b2480cb179414e80650bfa2c1a0bbc6fd209505b60e6895082d70a64160414582a60134114810d031a3d7c7dd81450a120dec7e3897b0e061bb20a9c04d15e90436114814913a1041e20581e6806f0d94215401f8b324352001c5e9006e02fc15180b106f22d6400186ff0b6a0b5c08381530dda02fc01b82a301620de42da8107003e1e0c05f82a3006e16d4083864908ba000c058837905ae054c30d86ff03ce1d4c4fb810d0486181a0a9c5b516b611847a84107817e2d6437f866d00d21cf45ad40af83ce01bc79b8581150d)))) (q (q (q (ReplayFast.packedGroup 6 0x47e02385e5054a14fa02dc34900b5045e2908354820f087c2e2868a81ff00540068ab304f60b8202dc05b01fe19b47c5852f1fca063a07fc05b0a520ee407f405ba1da11d402d8f55076e273400584270b7e1bfc0348c0e81ff063c85f813c81eb20f4198882481e7242c23b814481cb0b4407f88308193011c16f40b5a21a32d2039c27f0375011e05a80e5058a01cc38c804701ea20d4797407381921c6402d804705661b8408380f500e616bc461805b0cb501ce064871900b6011c15986e1020e03d4072807301e6229c4938871022e0dbc4904117a11a1f4c3f1874509721a04177867709ce3fb47d18591012a15f47cc40c98e32011c41a80c8820f03d438c82b300b602fc4c588bb111e25541988bb681eb0acc0838047130e03d438c805b008e1b84072811f029a0cc408b414d808e40e42d782c51259047e2c980f4822f011c02d888c81eb02fc08b40e5817e039407a8117808e260a072c0f50e320acc0724107808e254a072c04700b61b8405f89af12a61fec36080e481eb0acc05f80f512e61c64083829d09723cbc4aa4107915a12d479740f5920e1c64451908d0fba1e443ff82b311d903c6340908d0fa61d1425c8fb905261b7a072c901130e20d40cc40c98566011c84a40b5817e053c1558385020102360468d80812344247024073939a02d407980c901220f1487680bf067a03940398aeb15e20b145338e3e80e70cf46bd8bbd05660f1402381e7070a1c4c8bd862706e60e1c07980bf15d601cc2a38a9701ea06b424885b281cb03248768091008e016c07284c515010396023805b1502032405a833d01e60244876804701ca03c48bb84cf10aa2982078c0e5019202d419e90ed012235ec5de80f30566011c0f380bf03ee03c42288b1f028220d44cc811f17a60d9a078d1cb21a2102482282d881cb03d407880b501e602441e2804703ce43b405f80e503ee18cc1c18c67020e4344326410782821632072c0b521da0244064833d01e60f1405f917710aa43541c18a6681930fdc05a4091808e016c24080b5067a032405a81c30566011c0f380bf01ea0b5c48889f7048a1744361805921b602440e3405980b201b2064c0b5067a198c82980f3078a011c0f380c921da016c0728117023e0edc1da800b001a003c28085030a0a093467c83fb01ea05343f481c9020e0474169414d891a10fa08fc11f1331045e02383b281cb047c86a40b5808e43b4079805b01ca045c0a680b508f10536607811f858a2bc208bc0f321da0394023805b022e085c76482c5023d045e07990ed063503960798071008e016c23c81c3008e079c06490ed01ca27dc2e183b7076a002c00685010a060fb40798c0f01ea0adc1268f451152125c18b40e5816a2734876804700b602fc24083b7076a38341c4800b001a14042818287049e436a05ac9cd0386011c0f380c921da016c7a281551152045c3018481087e3834209849704d9016628083b4808f0acc02c82d7054a02fc05a856501ca02d402380f1056603cc02d863122060284130808e81cb039487680b5008e016415980f300b618c40a2811f1d3d0396023805905660b9416b40b5808e0acc02d8701016a039487689cd0cd218ac43b40e5816a011c07882b301e6039417e84ed0605039605a82b307021d9420b80f10f4e0394380804700b208b405f83230c560534834825307ce1574276835b05da3c8c1e58dfd197e0ffc6eb43cb817e235a1c0c25d01690c0e02d887704a723643158079216102d60728701008e0164078822d082e03cc05f830306d63e1c050808f09da26dc676803f016a094c4a8865507010c0e3808047045a03cc87689cd0cda383405184331b8e3a0c1308c5884971b24061c0071e71011e1168047064e0acc20b805b017e053c4b7888712be253c10a8b3f09c61e3c4b987b115a22b4c4b54047808e1c0402c80f1082e03cc05f84ed08de199406183b5076e1404281800b001a003c12583eb05da0f2a061c047082e03c4328846f0e020f14116805b02161b0c06183eb06b60c0c104404785fe011a1fbd00d008d0fd6640826305f9048e61881231b61011e07983c5008d0fce74f814485d70a346a48272820b041417543f181d225d21e7c075210209da1c0ccc71c3a100470a437f81ea13c4213434b96aa0dac2f287810ac60cfe156836a861f0c3c7eb40579eaa0cfc1a58057184a100c1fd8c21183605042198c1c8697414c7c28c8d0806321c0a0843318f5015e1638f55067e070c607825f18c217ac20183fb139a2bc40708c5700ae13b41978476867f414c18fc30d0b950c3e0ba803102f605f4386840d0835057e02d833e81af01ac29a8f37035102b62c38c4a811f17046574087879e224a03cc7430bd20d2c0568377069602b416f80f3063e191c329830f0a4e310404780790ce60c141c18877061e1a741fa8605010e0514002815f01ae21fc34b8892815b1a741fa80ac863f1a742938e0705f60c7a1becc1f190630f45fb434b861e1a741fa85271f06381c038875702d61082187c36507ea1a741c0429b8e0a412a111c81d1aa5088610c820f105d021e1118c6121da314c1fe83f318ba315c8768c5305363184043840117d9021e2f485271226021c110811d09de0f7c2a9429b8bbe0c3a032c06504e5082e1bc837b12e60da44a2896f06ee22cc1a588870416) (ReplayFast.packedGroup 6 0xe7c31c81c7008e02ec33a878f0e6a0d8c0a284a3058e14f4096809b0199013e05a80a9073e011c027884d109605fc07a80f2809f02d4054821901d205d40278985111a0e1c19880610bd2261c58e84310dd607941e9404f81d205d405a839f0bca1c1420a838701d6000c07985e9009e094c4e6810b07ce0c140ef40f380061c142f482530cd213b44e6834a81d70e7c0e380ea81d3086405a80a9073e03cc0c681c7130a10545b380e8831b02d4054818d0bd225b437f86690006011c03785e509da273409cc3f506d503ce1cf904105c603cc0bf88b902fe04ec09c8947083e0e144c3418d8dfe47220bfc475015a01da079c1490bca071c0798984829705d40a485e5109603ce11580ad114206442768035201a0daa05ac0b502ea0e7c31581c70c6a052c20a80f282eb05240bf414b8c5602d409ec149073e071c0f3822b015a22840c88035201a13b41a5412d904a118c4234127910a04b443240eb808e21344c68fcb1792259a05ac39f0c56071c31a847d0c5618d41f940a9815202d40a4817f01d502a60548cb508ba02d40a58126816b02a465a845d016a13840ba8343027a2a020bac33b024f02a456c8cb481d7087437b80a9074a1e3c3ec8cb508ba0e3c05a84e1029603ac31a8c4d03a503ae25386fb09c2410417880eb024e0e720a5c5e9218902a61cf8327038e17a431580a8816b052c05a814902ea0c9c0bfc019225102d6270839f02fe071c05a417f8c5605d419385e9015302a421841759cae25ca0a5c973208e05d40a588590662395a0bac4e1073e071c41a838e829725cc0a58b6b1e5d052e0a58327000625cc823818d02fe18ac0548174831b2cb40cc417f865222aa0bac6ff0cde19ac2ad85590bb21a0c1ef414b800613841c784a7029612ac1c7414b833220d209ec3870bd218a438984310bba0c9c2ff838f024f19fc3954107858e24b2074c8bd03ee259a066c14d01b502be6cb83a104322132044c8310b32213a043c0bf0f050206023842680d7004c16d404f8c62084c43b404b810e2162015c0e90d0d00661c188fb001b03bc1b680190bd2179426d80bf1e6e0034015828d18120b5a00cc04d072a02fc58b85e9015e0a3405f8019009a0adc79b858e803300342f485e5009a089c2e3839904723d0c00c804b205e05e429982fb04be184431f8b2880970034015c2cb038d00361468acb051a089c077800d030605140358227001a05d40f880ad03ce16e420280ef011202fc2098f5504e61d0c002828d071a33946718cef155a00ac6888ba9198d003600680ad03ce16e414682270bca012c0b8812701a6333c040836905ad012e025828d044e17940bf86a916823d5413981dd0bd212da025c0ef0096089a006c0ef044e0034025c17d00960512006c0ad03ce022414682270bca03340068ccf0822423c027814b09b206343488e7b06ba113416584250715013e02785eb0c6d033605f90ea81133d541468089044e17946678813015a079c066800d211e104409e8107096d04f62dc812f02fe17ac09e40cd8bca333c1468089009e2c4470d8f868113089c10f80ad03ce03bc066814502e209cc2dc8089024e034c1b88282824f08241758412819b04bc22e80cd02fe049a035c22708ba012c354817f015a01ac093c5c5121501ae11385e5017e333c4098bc303f61c84035804b000a05641c68ce3195e2a5466d83570bd615aa025c0bf006243ac1138175006202fc29a806b00961174056890b210e115436c862d087e125c20381e681df17a4057cf55044e02b437f800303ce179407787f5081a02bc33d82010da618ac36781a2815f000c077833f015e0b44218862b07dd03be05f80ad015e01ac0f380ef086219b439281930ae60e0c13640ef844e02b40f381710306064c07782a8815f02bc1658227027640f4001823c815f089c0ac80ad0dfe000c05f85bf03ce179431c80af08ba05f40b881830326103433d80ef0146080436986490c4e18942438127204609ec3798835194233ec6948d17005628aa13dc13b0dfe02fc1b88e0f0d9e203a077c1e7081a102403e81c901de0e1c2424193800617940618f8704be1e9a057c227015a02fc2df81e708621c940578089032609ec4fb8413050e033455a80ee84f73eac1b8827a8327000c2f287f5155a08f2057c4310e4a3e9437f803f0cda432411380ad000602fc2df81e70bca02bc0bf86a90826064c1b0839104fe0a4c1f18e54852710c433685f5219210e213fc4a10e560e3468b8c8f1a09064e2188725015a02fc37f85bf03ce089c354841304f6064c376880e84f7131c244826d9f4a1bfc01f866d098e16f42fd84ce815f04bc01887d5015e04543fa8589094a1322057c30f081a0caa056c0ad1eaa089c2768a3b01aa09b401780ae84db02b41138f5502e213b451d858109ea035405f8419015f071c19f40ad9eaa02b42f480bf082a02bc11e80d50e0a013437681c6849f388c12a8eae815b3d542f480ad058e02fc037829b1e6e105405787050bca3e1c25b83e9091e339a056c0bf00de3cdc7aa8415015e0a6c11580d50bca3e1c16b83eb1772141c6768397015908b614c8c66842f1b1c1c541f78136413a0e9c8bd116a22e422f8d6e838f253c1998970835b04bc0e94199825e1dca0a7c48f0995053605b80b9125104f61ce844d0799047e08f82811959)) (q (ReplayFast.packedGroup 6 0x36f20b3c1b3192101a62f2914280a71bfc034403980a600e20a5c5e5029503b606a828e81d30e0c0fe806d8b02087c1d480e9038a075c1a4817503ce16e41c1833b070e0dc40b980d30d8e06142e281470bd617a40b3841301da01b41ac862082cf19c4575816719f105d607481c502de0ea42c081e701a605ca0b0c5eb02c103a62c08387010a0ea419381990aed027e0748ffb013e05d2051c0a3115106860528208833f090c72a419b99d6246c691415f82be3e0a096c12d1209010623a8041031d044e6bc8d9e813f086404f408583361ac41d488e303820c9c00180850226171482a41138336044c40a40858d62000c2f5819b102a0ea4471834d010a044e06981e6810b1ac440a85bb05460ea40898311062a02120cdc6b10752238c2c08003032b00341a64085827a02140dd40af800e3b72023c047015d03fe02380fe8327011c110418d808e0c3a06bc04701ad05fe023820a8207011c0814175808e07aa0b3c04703dd02ce02380b280cf011c03340a5808e029201ec047007905960238a88829b011c241414b808e14fa09fc0470fdd04f6023880e825b011c19a4121808e26a2083c047071903d60238b5881e3011c7e540eb808e3cda074c0471081039602383c681bb011c8e640db808e14d206cc047214d03360238230817f011c41d40bb808e20f205bc047109d02d602388308163011c42540a9808e213204fc0471059026602388368113011c210408784c238f41488e8e80df011c8894061808e0b8200bc6ff00e210c47d282c7002d013e30882951a5d00de05f8387234d003600683bf015100360238037064e01bc02781750276071c006837b06d20392006c04f006e0c9c037813b038e08a42ee8707029200340c882af03423fe41ce404f80de013c0238087107a254c044806111d9021e1bc806f008e021c04c883111462404821836911d502660438047013222e441584830161026604380470132212c07883691071026604381b5111a2c84397836905961dec4a390ab1259021e043837b1125021e1b48037066e02644a580871291026601b833700de0264483808712090266023803700de0c9c1b1845d06f622fc4c3884f032a026441a83c880df0b440544037809e00dc168894e806f00dc027804700de20f44a988ed013e018643f8061070e2564058c6e907a9027e01b833b02e901ee058890080df0de401bc0a9006e066c05482d1015200dc1a0862b0006011c03783c704e60b2c2ee807a80df02a401b8341008e01bc001838d17d900de05482d1006e011c054809f111a261442580611172083408387310e823a944bb863500de1c1c480809906720b2c2ee839d0bca2fb45858b64813f0ea41688229059602d448040378152011c01b88bd013e0ea416882290596228c05ac0b50175027e023882b0436120c04f8858806f02a41688036813f07845cf4037808e027c03780a90bca02c401b8825109a1bbc5448047027e211c19c88e518c20a1486b4037813e443404f80b101320844054803700c2224421587d70e6641941658872806f026401b89708163011c418890f10ca24141e386ef02cd027e10880a9008e05641d482d104520b2c05887d70e6602d405d883111aa02dc04f80da817708a416881490752003413984c3055d02d60a488130efa15b2058c3a905a20b2c05884eb0dde25c2058c45d00e209bc0068b708153013c4a74089808e013c456883d10fe0184500804f10fe22b44a987330fae42345cf895912ae021e2f48f48809f011c1cf80a9009e0c9c0438089017602c4425888d00c22d9c08340b1813a10541cf8047010e022405d804f064e02c41d0878f0e6a03a450040b1873e011c05d848316da22c204ec0471089022619d804e810f013c19d80a9010e011c425888d00c215a40278327067a261433a8c490f1e02dc39a892d01b202740bf4087809e0c9c0238415070e021c04480eb0de225cc05880dd20e60e0c1e340b1810e08640278327082a0e1c04480eb0cea1e3c39a80b9110a018406c809d070623e2044c33d009d021e027839f008e0e1c4128215044a01bc2f48173109e0c9c2f282c71062022409090d510920c4415e819e809f02a41cf85e5008e013c31c86f1038e02c400c8175016a10541c38087104a210c10a86750f121dac2f480cd10660b1c418808918c23a3c130830b012a0a5a066c7870eda1e2c3a08047167603d411a8ea513ae211a043c415010e1bc41cf8639038e03740238567013a0f1c10c86750bca17a416380dd18de221407a8872810f0e7c1c38415029a0b1c04340b5808e212c2b4888d0c3a0184637878b03ca02dc3a08165125a1174163836281630e7c0278639038e1bc405a80a9008e02c48199041029608d417182190cea1e1c3b6877b025a22e409e896501722cec70f80cc82ff0b1c480413d843216e404d856703c60c844c386fb07820e744a3867306a504b620a813c820f280445c40b1873e013c31c81c70152011c05d86750f1e1cd4058884b111a22e40308b210f26033608389008163013c1cf8639038e011c05d8675082a17a406684ed008e01bc2f280b118c231741fe840318a6414c5f640b18f1e1cd4023806f0bca120c074884301ea20cc16380b1071a0c7a07ac7870eda1e3c3d88b3b20d6096c1ec80f3800e3a3a074c1f700c22212066c415009e) (ReplayFast.packedGroup 6 0x5bc1468ced0186003481e803100061794019893f0f4e3e0c0ac82f504aa384407e829e818f000c2f28472812b0d741c58ad10351021e284848b0e4500de2f48f43009a00dc1db8003047900de04381e71e86012401b804d1f060c9c0b783a9011604f41c288352129022e69b8e0e810f17941db808b0a6202b40438f4300923e0c0b78173082a1c148258ced000608b404a8b4b15fe27540614095818e3daa045c3010159021e7c18173058e3d0c02480ad02de01340dc82e70e0a412c11583bf010e12fc81d40879e8601247c18f2701ad00de2dc811480071cb400140199f0601b400c4003810a000c151807120a62d6c2f585e5006e035420a84ed01ea071c00686210b06126201bc8e306f2071c151807116b60b5c15b85e908ba00dc05085e51ede021c6e7859907b5020e1ee8be480fb26cc0428108806b08ac01a4067809e18f466a405f870e079c745805e80cb3e0c050402f851a24d2013c74f004e00bc1d88f86804f32bc677802f19e2009c00685eb04c21d2c05080eb023a1b3a017c2ad063d009e2c5874b010213844b7802719de145407b8ce506fe13b40a2802f06be33a42228555234900be0cd866d12e1009e0138d8e80570d94050402981420d94012c0bd014200946718dc11cea258412a8e14804b03b403e80bd0142009471b8029077a0d2c015810105ae0ad405685eb06f601340a7808280570064080402980ca39dc1de8ce301b63702012c07d125e01f405e80a10052009471b8aad056900966e083bd19c6019473b8e4f011600c40028f470eba1d5478780fd004a1b7473a80750ade09dc15580671c2a14e4015802e80cf0aac0bc8f82805f100c04a402b8ee217cc08289c5069e3eac71b4029817a01f4050802f1b821b7473680ed19c6019c71b80df046600a401540df817a338c03e875501be0b72015c02b0009037e05e80a100fa00bc00c8f0f0fb60aac72c40679c9e00bc6e086dd07e2037c00281ab01fa046c0ac806681db02f40328eec812b39bc73982cf091239ac29b87150ea201142f88e151cf240f4197915880fb02f4050807d03560a8c1a58dc100ca39dc1518ce3053238dc1bb83850fce133c15580ad0191022e32782b480fb02f403e82a319c501f605e80a1012a0d2c03e80651dda0ad402681291bb901f6032802f000a03b42768dc105ee020400c8227058e3bb40f9815902e2060c0dc80eb011639e45df81c9041201f472583e319a503b66e080651cee3bb4076911f0f5103b607684051cea0b3c7358537021903b60768088821b051463583c31c2a110c222864f1cde003c21d406585020a940a58ce2805f00bc1408064805f0b342ed802f08b103b605681e6817b3d54050c0a118a602f48158c60817b02f460a40db85561f9a05ec0bd021a2fb42c581090142314c6318119000a1f443aa80ed18be30ac0908c390fce100c1558c5d1266315429b8ebf01b5048607680b2823302846298c63021a2fb42c581090a3a438462f8c2b19161d5417c80b3188a30e42f8856f0fce0aac49988ef18a90436050905318a504260508c53051a0b542d48b6481b7036c62c40ed814243b462940db82820fec62b40bd8142273462940b3902630aa050c0a118c209e435c8935051a433c60a40a18762162c0508c5312620ff462e4035829200d40c4403d807a0034040403d86ee0da405e80d5007a02cc044403d807a0ddc08480ed06f20da41bd80bd13ae0c747d580da821304340f440db85ba24d427681c30fe9034604d8593016d02f601e837b06ee0de405e8149020e0ddc1bc80d502fe3e0c16e89350aca299c6528cf11a562ff40ae8464817b03b415e837706f20dec1b480bd1026035411783090412034418c862b0112081450580d50aca0b7449a810712de299c68d8d2b19be32741798555104e263425980a881a303b415e822f04120afc05e867101aa1c2416d89f7011102f606a822f0e1200f431a815515860dec1bb837901da174c0f482dd057a0afc051820903860b6c085403d9d22036c06a82d101a202f401e40d181b60b4406a80ef01a211e403840db82fe020406d803508f9036e040803506ee07a2068c377027502f623b867900623d0c32782f902a1027658d8eb680ff31cc5fb83fb190500d617f801d803a13b400e84750e86007423a807f017a160401a81c706ee041c186407f803a00d4806834a803b160400e829b02ee21744a7896f12e622cc03bca110139007611580bd0b0204d403b819100fe2d6c00e82c7048d01fe05e822b026244ec18280d1094e01dc08c858100fe0dec568832d12e2253c459809d12d614ec107809b032e06c203fc089017a08ac098913b0b022b3c26680db00fe19c411580bd026244ec0c8801d06ee03fc06440db87ca27dc07680c881a32b3c11585810e0205d433686850bd2022428582b1099902f6115803101b605ec0568169006205f41158581021202f482580890242057c7a1804d01d61a240fc80d0824305ec05680890062193c056868906ee0da405940d1899a069c24881bf01a2048205ec1f902f608dc36586cd0e121c040c384ef017a104c0c6804d20664034196834a830f02b40444175872615042a4866e82e7061c05641358016004409a822b227503ee2f284dc807307fc01c40e3878a03ea045c08b01c5004e36c8012806b04bc01a411f823e))) (q (q (ReplayFast.packedGroup 6 0x2bfc0de85e9049500360038021001a06f4074833b0bd200442768017002b0edc77483b48023001c0de85e90022319c5788385004d00362f480010bca3e0c00685dd0bd6001c00a83a905ea120427a834d03860ed423e8a910a0201440514015800e0d2400f8021003a001c32886ff02c2079c00080030bca0cf41cd85470056319c4fb80d30582004484780730fea00540ab821680570e0c000801f03ce001c19e854700420e6c2f48019004f133c00b401f8002007c01080190bd2001c00080030bca11bc08583b7076a002c2808943002e0cf41264021803217a400085e5001b02bc006826100061794073401f8006179423a805b15fd00761d480078032000400185e5000e3e1c05090ed0042098407940118002070c4fb81e6800f000400185e5000e00742f480c2800f004413190ed0032000400185e5000e3974700401d84c6004600c8001000617940b190ed1cba000c2f280831849003600185e500fd00062f4801d0032000422e807105a20044021800d003a00645ad800306960b1c2f580268023007400c800108ba01c40358c0e8003007400c8b5b003e004400082c70bd6007400c8b5b003e00340134011803a1c1c165803d004d000600884150002408a00fc01d0032013c0158011082a007400c85b9181e0c6c80689cd003e073c0e285b300be014c82f401f8022007400c8c0f082a16e40008003035a17ac01a8af1058e0b2c099801e806b27340b68480805700740088415003216e400080030bca00ac18f8c0f0636070c806803501c2100c2f5808d035e228c163819d15e100d60e18141099e0edc45486fb0d4a002c310402b803a00ac0db802b0022105402d84768057007400c831b0022105423c401d805600742f480110b72105400c80350736174401b80170706053a01bc0110b720074204824500560b1c1a48347067a10542e48383019900d62f4803700560b1c00c8aeb018a00d201bc01d00560b1c1a4834700221054193845d070a25cc01a8629040e395c37580b1125a36cc4464035803a17a437f8584805700741a48347002217a420a8327000224047fb8f6f096a11741f0914512e50076008801d05a21054193802b00da00d401b8973013e00e402b8953044602c202bc38f057602ea01cc8ad071e22e201bc385003900d61c28834805700741688194803b004420a8001064e240403d801d00da0b2200ec32707523fda008c011058e0f64006806712bd005e00185e5184d004600080b5000223e40f38705002e00041ec800d11c2030446a80dd003a00ac81b83e900221882015c8ed0172038c0ea8907020e1bac2c08c6f024d00760f38f190bd203742dd8019000604f457d80cb19f2179c06781070256077a00bc5e90032079c06a803716b6007400b84750056003443b401d803200dc5ad81e701aa1c140018039006a08ac00e8fc50ece071c4db834a807300645ad81e701aa0004045808e806f00340f380370126015c06a8019000200e443a82c7010d024e00c8035201a08ac7e2805880af00dc00c805700e201ae163800d15e1015e0f385e9006e0a2438282f7201a13d44e6830700ae3dc40d3806a80af273400c80030bca16cc0ec8053063e04b40788056811f21bc043408b858e003401c408781ca0282033c92b018224e2027c0030bca04e2021cb5b002e071a01cc2491016091a00fcfcd00e1000600c801f0bca000c2f480ab0072000200dc5e50006013c1468cd500ce44240968cac8003179400f80030bd20e64043800d000218245d18537003618e42f2800313660e642e3830105ea0984632804f0aae1fac3f090c10c16166408f401b8bca000c1cc85371366010c146834d00da0bfc18082f504c2041c76d81cd18ca013c6558cbf195a15bc07e85f104e21e12000c5e5003e000c2f4800d13660a3404383990472006c1a6806d05fe0c0417a8261020e07340278cbf000232b200dc01f0bca000c2f48399001a171c4d9825b024621545d185370472006c31c8b28810f0a341658c670bd2007c00185e5003202aa00fc019051a3eac2f285e9155a0dcc00f8972806f00645ad402b8032000c2f280a1011e17a41309102804f3f642d182468033000c2f2805d01d6006401b80330072021c0148f87069600ac08e80270802003415c85eb0d9d021e01c80ad03ce16e400c8037006600c40dc8003010e0b2c383803d207a0da42b5830700f208f2043c03901de071a01cc019006e00cc043803907520c9c2f2800317624252043c5e91f0600e40f3840d02de03ac7f783a9037a006401b8033001606e400185e50bd6022c1008a97027a021c1b0809507c6125c537890b0c96024a04ac01901d606e41b781a8810f12441ba81a880733e0c1d481bd003203ac38284152096035c16380391e320fa425f84e4807306f42f48f83003200dc01985e50c7613840ac80030b8e2bfc06180390a6e021c2ab87ed0f8e11b2043c0030bca18f41808b4a807310543828019006e00cc00580030bca00e432b80c70756027468440399f06006401b809502de035c00185e500660b1c0838039018e0eac6844039837a3e0c382904b082a06045a48087007102560de80d7058e3e0c2ee8705209606041d48019006e03ac0dc800d012a124c367409583f2025416140d79f0606f42f48019006e00cc2f287052096105400180d918ce) (ReplayFast.packedGroup 6 0x1fc009807100160dec01782330eaa3c3c1bc8007001a01e4183810321da00a400a802b04ba012c018402ba1da001c0154013803a43b4003800d00f20c1c081807f05560a640148351014e0a3411987551e1e056c0038029007a09740098ce2803b001c03f82ab0066012200ad0fd0695001e03d83a9001e001c0b58010800f001c00a8349064e15441d4894f070608d40b28082802b1d0c003c3a9001e0aac17f8029010a3b6c14c8301051a045c11987551e1e00ec00a83a9001e02141558299051a0bfc0148edb0602045c11987551e1e013415f8383070a00b4003833d03860294008824500b1001e0e183a9001e0afc15e84af06260c4400e800700220b6c4fb402d87060ea400a800f010a0aac14c828d05fe00a476d8301022e08cc3aa8f0f009a08d43ad87e1064e253c02b878b0ec20e14016806112e601dc0a6402d801a00a4023837d04d200b43f38c43220a30da00ac3a9001e02141558299051a0bfc0148edb0602045c11987551e1e005401dd0cf0075005604283a9001e0aac14c828d05fe00a476d8301022e08cc3aa8f0f009a0cec00a4049805202cc024404d805230a486a827719f10126014831f009a012405040518e921dec3f1806a80970aac15b803c808f00340148167191a313c8828c82805b00340148bff17d644145fb40139c6e09dc73b400d805a43b401482f52056004c00682ab20a6011c409831f00960136014825f04ba30fc3f38c8c802700b481590ed05ea0a8c14c8377001e0aac009804b817a0126014831f04c23a3c3f38e3c80270dbc01682f505f60ddc0248013038e43b433487010011012601690ed008f00a4615403b805200f41308046805b0be417d802d00670a8c04040318052415c7bf86ae805b0bd4014802d031e00ec05381e9005e0a641bb8c9b001e1d543ae82ab1e1e1e6c2ce802f0052063c01e8033006100f65f78c6904ee30ea01dc029105100ce3308d66806321941bb8385009500b6014802d004a0a9407d85a700d200340058c2b0166014415f8369075a0ebc01d810e805700ac12e8030805700a4015402d805200ac12e8037069500ae01b82fc800705ec001800e80530d9402e8049005600a401e806f136a1d743cd802d001600cc3968d11054a440a018c0370e9500ae01e8031038e00ac7c140319f06012401e800f038e2ee43688035009a07b40044003806205f459e81530d12000c033819e80933e0c193803d129e017400583490706015c3c58761009208d400f8268809300f40378f83069205ec019800b078a1cb40248301219e253c1c2804305ea003c155815903ea029c1278063119d012601e8299001500f6024803d010e433a024c377001a0aac01e88131f060d1415680330e5a0174014825f06ca011e757805319f900f67c18345055a00cc3968365096d00ce7c1872d00ba0ec48768d4700660d141bb83690052097c12886a105721d3c00682ab0fce01f47d583fb1c4d00ce0198d4721da0ec47c181590e5a01747a186a10092003c0058299006a0aac04585ab0052080c02d894f008e1e343f28061007a0c0417a838306de0e141dd8125022e018c039897280c7253c037856f0fce018c66683250fa203f42f887550eb6046c78787e104ea1fdc404408b864e1c7412c87e700f9020e1348d6b00af0e84551805680d719dc03586051f4501f6089807d04be0944705407f801a0ddc007404b860e0b8c1c1836f009501ce0308957117a01fc4a44027864e0d1419d894f14d6009c05889850ae224ea036c6e70b26020a029c7e71c8100be039806f00a60094036802f010e1d0c15c4087805e021a01dc241060e004c18b8edf073a14b4346803b0349021e0468087011e022c146800b00a6216a047c087051a002c409805306ca007c1cc402f804a00ba045c087051a0c9c1e2800d056e022a046c28d0509022e14682a1001502260128934810f0a34040c08105b9020e25d82570ff2205c812408186f2002a03fc677142900e601c816b001d00961c2837b00150016012855f200e001203ecd871b22044a03dc3a9001501ce1d4806f851a002a036c9730b2a0182035d0af1fda0b8c893406784fa312a020c2ab001d0006000804080c300044b7405f800203fa02bc0010325014e000817e809f000448140438002074201ec001131100e60008b72806f00040374035800204fa015c0010a21009e00088f480430004179401f8002290a00ec001151d006e000861e8033000405f401780020262008c0010111003e00080c8801b0004080400b80020182004c0010101001e0c281a0800727bc3364001801a001c17f82f50032002c0ac85e90002000c2f28cf921aa0fec00489e31e022f1a006c003003200042f285e9000e092c00582ff05ea0c0419d834915e2204c1638011001e003448240118006006400085e50bd2001c125800b06762bc4163806d020e03e2006c007001603a41a4800d08ba0c9c00185e5039a01f4130801a801f00342f480010006179431e8011001e098400b8cc0801f000c2f2801d17fd002e00f85e90dfe003422e80070bca000c00089ef049627343338625235e0edc005800f152e10f432f401f9f060034886801f000e003422e8e9f1452222200fc5e9082a000400185e51cc6092a00ec3fb02cd005e1fd8e0480230ba4766400d80021794001800d000e)) (q (ReplayFast.packedGroup 5 0x1c1bb800506ca000a002c00900f215440038377000204c40068011000204bc0038385106a0ddc04f801b129e01844b986e7001a0dbc17c83a7000a402c3c5845d0ec21a14797802709fe08d4007401180f204bc115847504a644ec34281351ece00a2004c00706ee0004098812f001a253c0048385001a0dbc015845d00090026097822b08ea1c0489d86d1026a1bb401440078e8600341bb81c7003e0062000c0010011001604f806112e620d40ed90271f921e3c3c3878900a2251a000c00d000a00043a1400585460a64152837700821604006800508ea071c00c802109da001a002c22b06ee008c0c787ab003a0174002832d0cda3e94380803f1ca900160028013002208ec00b400d878a003401683a9129e154419380150ec61e343b783a0802b059400a402d878a07d4006402b85fe1d1a014c05f00fd009e01a807e80472ee403f401d933a01fa00dcb3d00fd001e0038ba68033001c6e64017800e32ba00ac00704d5004e0038dce8023001c6cf400f800e099a006c011037a0ea4005894f00220c9c1c1808500ae1e2c3b0800d001e08d486a8cf9080600dc4cc400f800e0c9c0b28264801b0c9c0058383129e015c3c58299010a0e1418082ff05ea003c008845d06760d240068471106a009a006c7611db60aac18e8029002608d412d800d19f1004e00380610ef21d841338555028624f2008c07b000e00444f7805d064e0bd417f830100fe0e0c1bb808505323e0c63282ab129e056402b878b0f1e1d8439a826504d608d401c8015002e004c6038dd68027001c0098cb90802374a00bc00700aa0a9c7ff8dd880270c9c1c180570f1e1cd44f78012802b001c0fd8015197e06cc6fb811f1a8236ac6f0910501fa008c022823f0ff9005600380151972004c6604015800e07ec00a80131b4a34ec6ed8db70516007200ac0071b5a01541538de301fa008c02283ce8027017431e80a907a2259a008c07f010a0054003832707060ddc4a780570f161d841c2830105fe0bd4008816b046a099c1328019029a004c0688060802b0e0c1bb894f00fe0dbc14c838506020bfc17a833b069200240039035064e015c3c487e30f161de43b080851db60aac63283a30456062c09b8147002a00a4009800d002e008200cc0071bee047c0488d40801b001c6328e011b5201d400640178086025c04d80b7097601dc00d80170032044400686988053001c76d8be504ca30946098c011822306400ec04501fa0f3a00ac85507ad004e0038c93198232b465e91091971003600382671c0636ec69f8da90396377a003c007054a0224003c029003a43b4003800d00f20c1c0818351014e) (ReplayFast.packedGroup 1 0x17800506f2001c000802512e601b400140018002013a003c00111450016000800a800702d4000c377000200344a788870662059403240018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27588 : (runProg 6 (evenMask 217) (s27588,get4 s27588 0) p27588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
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
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h36 h42 h82 h84 h88 h90 h94 h100 h102 h104 h106
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4561 u36 36) u42 42) u100 100) u106 106)
  have u81 := (R (R (R (R Z4562 u36 36) u42 42) u100 100) u106 106)
  have u33 := (R (R (R (R Z4563 u36 36) u42 42) u100 100) u106 106)
  have u97 := (R (R (R (R Z4564 u36 36) u42 42) u100 100) u106 106)
  have u38 := (R (R (R (R (R Z5754 u36 36) u42 42) u100 100) u102 102) u106 106)
  have good : Claims4 f s27588 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3848,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z752 79),Z6016,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1943 38),(R Z6731 u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2956 113),(R Z7290 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z221 65),Z5008,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1065,Z6164,Z1065,Z1065⟩,⟨(R (R Z2294 u100 100) u106 106),Z6875,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R u127 Z3154 127),Z7665,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z5378 u36 36) u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z6311,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u113 Z2525 113),Z7000,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3296 127)⟩,⟨⟨Z608,(R (R Z5781 u36 36) u100 100),Z608,Z608⟩,⟨(R u94 Z1542 94),Z6588,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2739 113),Z7170,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z786 79),Z6043,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z6760 u82 82),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u63 Z3025 63),Z7359,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z268,(R (R Z5041 u42 42) u106 106),Z268,Z268⟩,⟨(R u94 Z1111 94),(R Z6200 u82 82),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2344,Z6897,Z2344,Z2344⟩,⟨Z3211,Z7747,Z3211,Z3211⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z5443,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1390,Z6444,Z1390,Z1390⟩,⟨(R u49 Z2550 49),Z7029,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3351⟩,⟨⟨(R u79 Z648 79),(R (R Z5844 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z6623,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2801,(R Z7192 u82 82),Z2801,Z2801⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4855,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z960,Z6087,Z960,Z960⟩,⟨(R Z2135 u97 97),Z6791,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3087,Z7450,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5172 u42 42) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1167,(R Z6227 u82 82),Z1167,Z1167⟩,⟨Z2378,(R Z6916 u82 82),Z2378,Z2378⟩,⟨(R u63 Z3238 63),Z7805,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z530 15),Z5650,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1427,Z6482,Z1427,Z1427⟩,⟨(R u113 Z2623 113),(R Z7051 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3434⟩,⟨⟨(R u94 Z705 94),Z5958,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1785,Z6679,Z1785,Z1785⟩,⟨(R u127 Z2850 127),(R Z7228 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3725⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4939,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z986 20),Z6130,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2249,Z6827,Z2249,Z2249⟩,⟨Z3115,Z7609,Z3115,Z3115⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z5342 u36 36) u100 100),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z6272,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2454,Z6970,Z2454,Z2454⟩,⟨(R u127 Z3261 127),Z7849,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z581,(R (R Z5762 u36 36) u100 100),Z581,Z581⟩,⟨(R u94 Z1483 94),Z6551,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R (R Z2696 u84 84) u100 100),Z7116,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3510⟩,⟨⟨(R u15 Z731 15),Z5991,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1897 u33 33),Z6712,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u88 Z2898 88),(R Z7263 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3861,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z757 79),Z6023,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2004 104),Z6745,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2987 u26 26),Z7297,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5015 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1074 u81 81),(R Z6174 u82 82),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2326,Z6879,Z2326,Z2326⟩,⟨(R u127 Z3165 127),Z7680,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z437 65),Z5392,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z6338,Z1341,Z1341⟩,⟨(R u113 Z2531 113),Z7007,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3300 127)⟩,⟨⟨Z612,(R (R Z5786 u36 36) u100 100),Z612,Z612⟩,⟨(R u94 Z1546 94),Z6596,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2750,(R Z7175 u82 82),Z2750,Z2750⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4757,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z790 79),Z6056,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2083,Z6764,Z2083,Z2083⟩,⟨(R u127 Z3050 127),Z7389,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z287,(R (R Z5095 u42 42) u106 106),Z287,Z287⟩,⟨(R u94 Z1122 94),(R Z6210 u82 82),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u38 Z2350 38),(R Z6901 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3215,Z7761,Z3215,Z3215⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z5465 u36 36) u100 100),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u20 Z1399 20),Z6456,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2570 113),Z7033,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3372⟩,⟨⟨Z669,(R (R Z5852 u42 42) u106 106),Z669,Z669⟩,⟨(R u94 (R u88 Z1643 88) 94),Z6654,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R Z2805 u102 102),(R Z7199 u82 82),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4863 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z6091,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2218,Z6810,Z2218,Z2218⟩,⟨Z3100,Z7481,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5177 u42 42) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u88 Z1216 88),(R Z6232 u82 82),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2397 u106 106),Z6929,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3248 127),Z7813,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z5670 u36 36) u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1436 90),Z6488,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2634 113),Z7060,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3456⟩,⟨⟨Z710,(R Z5963 u82 82),Z710,Z710⟩,⟨(R (R Z1789 u33 33) u36 36),Z6686,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2860,(R Z7233 u82 82),Z2860,Z2860⟩,Z3739⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4946,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R u20 Z995 20) u24 24),Z6139,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6846,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3119,Z7632,Z3119,Z3119⟩⟩,⟨⟨(R u88 Z391 88),Z5350,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6279,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R Z2478 u40 40),Z6976,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3267 63)⟩,⟨⟨Z593,(R (R (R (R Z5768 u36 36) u42 42) u100 100) u106 106),Z593,Z593⟩,⟨(R u94 (R u90 Z1527 90) 94),Z6559,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨Z2700,Z7134,Z2700,Z2700⟩,Z3525⟩,⟨⟨(R u15 Z739 15),Z5996,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6716,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7269 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z762 15),Z6030,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2010 104),(R Z6749 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2991 u26 26) u42 42),Z7330,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5019 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1083,(R Z6186 u82 82),Z1083,Z1083⟩,⟨Z2330,Z6883,Z2330,Z2330⟩,⟨Z3182,Z7686,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z447 65),Z5404,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,Z6410,Z1375,Z1375⟩,⟨(R u49 Z2542 49),Z7014,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3319⟩,⟨⟨Z616,(R (R Z5819 u42 42) u106 106),Z616,Z616⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6610,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2764,(R Z7182 u82 82),Z2764,Z2764⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4789 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z810,Z6067,Z810,Z810⟩,⟨(R (R Z2107 u33 33) u42 42),Z6775,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u127 Z3061 127),Z7397,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z5149 u36 36) u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1148,(R Z6215 u82 82),Z1148,Z1148⟩,⟨(R u38 Z2357 38),(R Z6907 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u94 Z3219 94),Z7767,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z5591 u42 42) u106 106),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u20 Z1411 20),Z6464,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R Z2593 u82 82),(R Z7038 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3394⟩,⟨⟨Z693,Z5872,Z693,Z693⟩,⟨Z1712,Z6662,Z1712,Z1712⟩,⟨(R u63 Z2826 63),(R Z7217 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4883 u42 42) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z972 20),Z6099,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2230,Z6817,Z2230,Z2230⟩,⟨Z3107,Z7577,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z344 79),Z5314,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u88 Z1223 88),Z6246,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6936,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),Z7835,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5711 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1464,Z6535,Z1464,Z1464⟩,⟨Z2647,Z7081,Z2647,Z2647⟩,Z3465⟩,⟨⟨(R u94 Z714 94),Z5968,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6700,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7249 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z4955,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1031,Z6151,Z1031,Z1031⟩,⟨Z2275,Z6857,Z2275,Z2275⟩,⟨Z3123,Z7647,Z3123,Z3123⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z5369,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u90 Z1265 90),Z6286,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u104 Z2495 104),Z6980,(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R u63 Z3271 63)⟩,⟨⟨Z600,(R (R (R (R Z5772 u36 36) u42 42) u100 100) u106 106),Z600,Z600⟩,⟨(R u94 (R u90 Z1532 90) 94),Z6564,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2713 49),Z7144,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3553⟩,⟨⟨(R u79 Z744 79),Z6006,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1929 38),Z6722,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2921 49),(R Z7281 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨(R u15 Z766 15),(R Z6035 u82 82),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2066 104),(R Z6755 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u90 Z3004 90),Z7339,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z261,(R (R Z5037 u42 42) u106 106),Z261,Z261⟩,⟨(R u94 (R u88 Z1104 88) 94),(R Z6195 u82 82),(R u94 (R u88 Z1104 88) 94),(R u94 (R u88 Z1104 88) 94)⟩,⟨Z2340,Z6889,Z2340,Z2340⟩,⟨(R Z3201 u30 30),Z7743,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z459,Z5413,Z459,Z459⟩,⟨Z1382,Z6428,Z1382,Z1382⟩,⟨(R u49 Z2546 49),Z7024,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3325⟩,⟨⟨(R u15 Z630 15),(R (R Z5840 u42 42) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6616,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u38 Z2773 38),(R Z7186 u82 82),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4839 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z923 20),Z6080,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6781,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z3071,Z7429,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5153 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 Z1158 88),(R Z6220 u82 82),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2364,(R Z6912 u82 82),Z2364,Z2364⟩,⟨(R u94 Z3223 94),Z7794,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R (R Z5610 u36 36) u42 42) u100 100) u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1421 90),Z6475,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2598 49),(R Z7045 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3412⟩,⟨⟨(R Z697 u30 30),Z5943,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6674,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u127 Z2840 127),(R Z7223 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4911 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z979 20),(R Z6104 u82 82),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2240,Z6823,Z2240,Z2240⟩,⟨Z3111,Z7592,Z3111,Z3111⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5321,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z6256,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6945,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),Z7843,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z565,(R (R Z5716 u36 36) u100 100),Z565,Z565⟩,⟨(R u94 Z1479 94),Z6540,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2678,Z7108,Z2678,Z2678⟩,Z3491⟩,⟨⟨Z719,Z5982,Z719,Z719⟩,⟨Z1871,Z6706,Z1871,Z1871⟩,⟨(R u104 Z2891 104),(R Z7256 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4984 u42 42) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1048 u17 17),Z6158,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R (R Z2290 u100 100) u106 106),Z6862,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R u63 Z3140 63),Z7651,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5374 u36 36) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6291,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u49 Z2509 49),Z6996,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3291 127)⟩,⟨⟨Z604,(R (R Z5777 u36 36) u100 100),Z604,Z604⟩,⟨(R u94 (R u90 Z1538 90) 94),Z6579,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2731 113),Z7164,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3575⟩,⟨⟨(R u79 Z748 79),Z6011,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1933 38),Z6727,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2946 113),(R Z7286 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3849,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z753 79),Z6018,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1944 38),Z6735,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2958 113),(R Z7291 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z225 65),Z5010,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1070 u81 81),Z6166,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2295,Z6876,Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z7675,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z5379 u36 36) u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1330 90),Z6314,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2526 113),Z7001,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3297 127)⟩,⟨⟨Z609,(R (R Z5783 u36 36) u100 100),Z609,Z609⟩,⟨(R u94 (R u90 Z1543 90) 94),Z6591,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u113 Z2743 113),Z7171,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4740,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z787 79),Z6052,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6761 u82 82),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u63 Z3037 63),Z7360,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z275,(R (R Z5078 u36 36) u100 100),Z275,Z275⟩,⟨(R u94 (R u88 Z1116 88) 94),(R Z6202 u82 82),(R u94 (R u88 Z1116 88) 94),(R u94 (R u88 Z1116 88) 94)⟩,⟨Z2345,Z6898,Z2345,Z2345⟩,⟨(R u94 Z3212 94),Z7755,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z5447 u42 42) u106 106),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1392,Z6446,Z1392,Z1392⟩,⟨(R u49 Z2551 49),Z7030,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3352⟩,⟨⟨(R u79 Z657 79),(R (R Z5847 u42 42) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1628 u24 24) u30 30),Z6624,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R Z2802 u102 102),(R Z7193 u82 82),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4860 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z961,Z6088,Z961,Z961⟩,⟨Z2189,Z6792,Z2189,Z2189⟩,⟨Z3091,Z7451,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5173 u42 42) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1181,(R Z6228 u82 82),Z1181,Z1181⟩,⟨Z2390,Z6917,Z2390,Z2390⟩,⟨(R u63 Z3241 63),Z7809,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5656 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1430,Z6483,Z1430,Z1430⟩,⟨(R u113 Z2624 113),(R Z7052 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3437⟩,⟨⟨Z706,Z5959,Z706,Z706⟩,⟨(R (R Z1786 u33 33) u36 36),Z6682,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u127 Z2852 127),(R Z7229 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3726⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4941,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u20 Z990 20),Z6131,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2252,Z6828,Z2252,Z2252⟩,⟨Z3116,Z7620,Z3116,Z3116⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z5345 u42 42) u106 106),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1235,Z6274,Z1235,Z1235⟩,⟨(R Z2475 u40 40),Z6972,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3263 127),Z7850,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z585,(R (R Z5763 u36 36) u100 100),Z585,Z585⟩,⟨Z1490,Z6555,Z1490,Z1490⟩,⟨(R (R Z2697 u84 84) u100 100),Z7117,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3512⟩,⟨⟨(R u15 Z732 15),Z5992,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1911,Z6713,Z1911,Z1911⟩,⟨(R u104 Z2899 104),(R Z7264 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z759 15),Z6024,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2006 104),Z6746,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2988 u26 26) u42 42),Z7304,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5016 u36 36) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1075 u81 81),(R Z6176 u82 82),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2327,Z6880,Z2327,Z2327⟩,⟨(R u127 Z3166 127),Z7682,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5397 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z6344,Z1343,Z1343⟩,⟨(R u113 Z2534 113),Z7011,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3316⟩,⟨⟨Z613,(R (R Z5787 u36 36) u100 100),Z613,Z613⟩,⟨(R u94 Z1550 94),Z6599,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2753,(R Z7176 u82 82),Z2753,Z2753⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4758 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z791 79),Z6062,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2099,Z6767,Z2099,Z2099⟩,⟨(R u127 Z3051 127),Z7390,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z294,(R (R Z5117 u36 36) u100 100),Z294,Z294⟩,⟨Z1129,(R Z6211 u82 82),Z1129,Z1129⟩,⟨Z2351,(R Z6902 u82 82),Z2351,Z2351⟩,⟨(R u94 Z3216 94),Z7763,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u90 Z491 90),(R (R (R (R Z5466 u36 36) u42 42) u100 100) u106 106),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u20 Z1402 20),Z6459,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2572 113),Z7034,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3375⟩,⟨⟨Z671,Z5853,Z671,Z671⟩,⟨(R u94 Z1645 94),Z6655,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2806,(R Z7200 u82 82),Z2806,Z2806⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4864 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z6092,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2219,Z6812,Z2219,Z2219⟩,⟨Z3101,Z7486,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z340 79),Z5178,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u88 Z1217 88),Z6234,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2398 u102 102),Z6930,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3249 127),Z7815,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z5671 u36 36) u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1439,Z6490,Z1439,Z1439⟩,⟨(R u113 Z2635 113),Z7067,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3458⟩,⟨⟨(R u94 Z711 94),(R Z5964 u82 82),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1791 u33 33),Z6691,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2881 u24 24),(R Z7234 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3742⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4948,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R u20 Z996 20) u24 24),Z6140,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R Z2267 u36 36),Z6853,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3120,Z7643,Z3120,Z3120⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z5353 u36 36) u100 100),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6280,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R Z2479 u40 40),Z6977,(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u63 Z3268 63)⟩,⟨⟨Z594,(R (R (R (R Z5769 u36 36) u42 42) u100 100) u106 106),Z594,Z594⟩,⟨(R u94 Z1529 94),Z6560,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2701 49),Z7135,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3528⟩,⟨⟨(R u15 Z741 15),Z5998,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6718,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7270 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),Z6031,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2029,(R Z6751 u82 82),Z2029,Z2029⟩,⟨Z2992,Z7331,Z2992,Z2992⟩⟩,⟨⟨Z244,(R (R Z5020 u36 36) u100 100),Z244,Z244⟩,⟨Z1086,(R Z6187 u82 82),Z1086,Z1086⟩,⟨Z2331,(R Z6884 u82 82),Z2331,Z2331⟩,⟨Z3188,Z7687,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z449 65),Z5406,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1376,Z6411,Z1376,Z1376⟩,⟨(R u49 Z2543 49),Z7015,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3320⟩,⟨⟨Z617,(R (R Z5822 u42 42) u106 106),Z617,Z617⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6611,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u38 Z2767 38),(R Z7183 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4803 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z889 u17 17) u26 26),Z6071,(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨(R (R Z2108 u33 33) u42 42),Z6776,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u127 Z3062 127),Z7413,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R (R Z5150 u36 36) u42 42) u100 100) u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1153 u24 24),(R Z6216 u82 82),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2358,(R Z6908 u82 82),Z2358,Z2358⟩,⟨Z3220,Z7768,Z3220,Z3220⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z5598 u36 36) u100 100),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u20 Z1412 20),Z6471,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2594,(R Z7041 u82 82),Z2594,Z2594⟩,Z3395⟩,⟨⟨(R Z694 u30 30),Z5875,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),Z6663,(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,⟨Z2829,(R Z7219 u82 82),Z2829,Z2829⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4885 u42 42) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z973 20),Z6100,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2236,Z6819,Z2236,Z2236⟩,⟨Z3108,Z7588,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z346 79),Z5315,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u88 Z1224 88),Z6248,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6937,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),Z7837,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5713 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1470 u30 30),Z6536,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u20 Z2656 20),Z7097,(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3467⟩,⟨⟨Z715,Z5970,Z715,Z715⟩,⟨(R (R Z1814 u97 97) u100 100),Z6702,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7252 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3759⟩⟩,⟨⟨⟨Z194,(R (R Z4956 u36 36) u100 100),Z194,Z194⟩,⟨Z1032,Z6154,Z1032,Z1032⟩,⟨Z2278,Z6858,Z2278,Z2278⟩,⟨Z3124,Z7648,Z3124,Z3124⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z5370,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1287 u81 81),Z6287,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u104 Z2497 104),Z6981,(R u104 Z2497 104),(R u104 Z2497 104)⟩,(R u63 Z3272 63)⟩,⟨⟨Z601,(R (R (R (R Z5773 u36 36) u42 42) u100 100) u106 106),Z601,Z601⟩,⟨(R u94 (R u90 Z1533 90) 94),Z6566,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2718 49),Z7149,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3559⟩,⟨⟨(R u79 Z745 79),Z6007,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1930 38),Z6723,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2932 49),(R Z7283 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z767 15),(R Z6036 u82 82),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2076 104),(R Z6756 u82 82),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u90 Z3006 90),Z7340,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z5038 u42 42) u106 106),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u88 Z1105 88),(R Z6196 u82 82),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2341,Z6891,Z2341,Z2341⟩,⟨Z3208,Z7744,Z3208,Z3208⟩⟩,⟨⟨(R Z480 u26 26),Z5414,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1387,Z6430,Z1387,Z1387⟩,⟨(R u49 Z2547 49),Z7025,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3326⟩,⟨⟨(R u15 Z634 15),(R (R Z5841 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6618,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2781,(R Z7187 u82 82),Z2781,Z2781⟩,Z3639⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4846,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u20 Z925 20),Z6082,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6783,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z3073,Z7430,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z5154 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u88 Z1159 88),(R Z6222 u82 82),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u38 Z2368 38),(R Z6913 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3224,Z7795,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z5613 u36 36) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1423 90),Z6476,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2610 49),(R Z7048 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3417⟩,⟨⟨Z702,Z5954,Z702,Z702⟩,⟨(R (R (R Z1762 u97 97) u100 100) u106 106),Z6675,(R (R (R Z1762 u97 97) u100 100) u106 106),(R (R (R Z1762 u97 97) u100 100) u106 106)⟩,⟨(R u127 Z2841 127),(R Z7224 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3703⟩⟩,⟨⟨⟨Z139,(R (R Z4914 u42 42) u106 106),Z139,Z139⟩,⟨(R u20 Z980 20),Z6106,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2241,Z6824,Z2241,Z2241⟩,⟨Z3112,Z7593,Z3112,Z3112⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5323,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z6260,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6959,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),Z7844,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z569,(R (R Z5732 u42 42) u106 106),Z569,Z569⟩,⟨(R u94 Z1480 94),Z6546,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2684,Z7110,Z2684,Z2684⟩,Z3493⟩,⟨⟨(R u15 Z726 15),Z5983,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1873 38),Z6707,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u88 Z2892 88),(R Z7260 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4989,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1052,Z6159,Z1052,Z1052⟩,⟨(R Z2291 u106 106),Z6871,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3151 127),Z7662,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R (R Z5375 u36 36) u42 42) u100 100) u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z6292,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u49 Z2511 49),Z6997,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3292 127)⟩,⟨⟨Z605,(R (R Z5778 u36 36) u100 100),Z605,Z605⟩,⟨(R u94 (R u90 Z1539 90) 94),Z6583,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2732 113),Z7165,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3589⟩,⟨⟨(R u79 Z749 79),Z6012,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1934 38),Z6728,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2952 113),(R Z7287 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z754 79),Z6019,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1977,Z6736,Z1977,Z1977⟩,⟨Z2965,(R Z7292 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z5013 u36 36) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1071 u81 81),(R Z6170 u82 82),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2300,Z6877,Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z7678,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5380 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z6330,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u113 Z2527 113),Z7005,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3298 127)⟩,⟨⟨Z610,(R (R Z5784 u36 36) u100 100),Z610,Z610⟩,⟨(R u94 (R u90 Z1544 90) 94),Z6594,(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u113 Z2744 113),Z7172,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4741 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z788 79),Z6054,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6762 u82 82),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z3045 127),Z7371,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z281,Z5086,Z281,Z281⟩,⟨(R u94 (R u88 Z1117 88) 94),(R Z6203 u82 82),(R u94 (R u88 Z1117 88) 94),(R u94 (R u88 Z1117 88) 94)⟩,⟨Z2347,Z6899,Z2347,Z2347⟩,⟨(R u94 Z3213 94),Z7759,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z5457 u42 42) u106 106),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1393,Z6454,Z1393,Z1393⟩,⟨(R u113 Z2568 113),Z7031,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3353⟩,⟨⟨(R u79 Z659 79),(R (R Z5849 u42 42) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1629 u30 30),Z6627,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2803 u102 102),(R Z7197 u82 82),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z4861 u36 36) u42 42) u100 100) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z963,Z6089,Z963,Z963⟩,⟨Z2191,Z6806,Z2191,Z2191⟩,⟨Z3096,Z7459,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5174 u42 42) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u88 Z1211 88),(R Z6230 u82 82),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6919,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3244 63),Z7810,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R (R Z5665 u36 36) u42 42) u100 100) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1432 90),Z6486,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2632 113),Z7056,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3452⟩,⟨⟨(R u94 Z707 94),Z5960,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6683,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2855,(R Z7230 u82 82),Z2855,Z2855⟩,Z3729⟩⟩,⟨⟨⟨Z172,(R (R Z4942 u36 36) u100 100),Z172,Z172⟩,⟨(R (R u20 Z991 20) u24 24),Z6135,(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z2261,Z6840,Z2261,Z2261⟩,⟨Z3117,Z7627,Z3117,Z3117⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z5346,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1247,Z6276,Z1247,Z1247⟩,⟨(R Z2476 u40 40),Z6973,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3265 63),Z7852,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z590,(R (R Z5764 u36 36) u100 100),Z590,Z590⟩,⟨Z1493,Z6556,Z1493,Z1493⟩,⟨(R (R Z2698 u84 84) u100 100),Z7129,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3517⟩,⟨⟨(R u15 Z735 15),Z5994,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1912,(R Z6714 u82 82),Z1912,Z1912⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7266 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),Z6026,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2007 104),Z6747,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2989 u26 26) u42 42),Z7305,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5017 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1076,(R Z6182 u82 82),Z1076,Z1076⟩,⟨Z2328,Z6881,Z2328,Z2328⟩,⟨Z3175,Z7683,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5399 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1366,Z6402,Z1366,Z1366⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7012,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3317⟩,⟨⟨Z614,(R (R Z5788 u36 36) u100 100),Z614,Z614⟩,⟨Z1553,Z6600,Z1553,Z1553⟩,⟨(R u38 Z2761 38),(R Z7178 u82 82),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z793 79),Z6063,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2104 u33 33) u42 42),Z6769,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u127 Z3056 127),Z7392,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z5138 u36 36) u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1141,(R Z6212 u82 82),Z1141,Z1141⟩,⟨Z2352,(R Z6904 u82 82),Z2352,Z2352⟩,⟨Z3217,Z7764,Z3217,Z3217⟩⟩,⟨⟨Z496,(R (R Z5469 u36 36) u100 100),Z496,Z496⟩,⟨(R u20 Z1403 20),Z6460,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2573 113),Z7035,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3380⟩,⟨⟨Z682,Z5860,Z682,Z682⟩,⟨(R u94 (R u88 Z1646 88) 94),Z6659,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u63 Z2814 63),(R Z7201 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4866 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z6095,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2223,Z6814,Z2223,Z2223⟩,⟨Z3105,Z7488,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z341 79),Z5179,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u88 Z1218 88),Z6242,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6931,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3250 127),Z7816,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5687 u42 42) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1445 u84 84),Z6491,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2636 113),Z7070,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3460⟩,⟨⟨Z712,Z5966,Z712,Z712⟩,⟨Z1809,Z6695,Z1809,Z1809⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7235 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3747⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4949,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1023,Z6147,Z1023,Z1023⟩,⟨(R (R Z2268 u36 36) u42 42),Z6854,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3121,Z7644,Z3121,Z3121⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z5363 u36 36) u100 100),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u90 Z1262 90),Z6282,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u104 Z2491 104),Z6978,(R u104 Z2491 104),(R u104 Z2491 104)⟩,(R u63 Z3269 63)⟩,⟨⟨Z595,(R (R (R (R Z5770 u36 36) u42 42) u100 100) u106 106),Z595,Z595⟩,⟨(R u94 Z1530 94),Z6562,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2706 49),Z7136,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3536⟩,⟨⟨(R u79 Z742 79),Z5999,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6719,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2912,(R Z7271 u82 82),Z2912,Z2912⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z764 15),Z6032,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2064 104),(R Z6752 u82 82),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u90 Z2995 90),Z7333,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z247,(R (R Z5029 u42 42) u106 106),Z247,Z247⟩,⟨Z1095,(R Z6188 u82 82),Z1095,Z1095⟩,⟨Z2338,Z6885,Z2338,Z2338⟩,⟨Z3194,Z7733,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z450 65),Z5408,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1377,Z6412,Z1377,Z1377⟩,⟨(R u49 Z2544 49),Z7022,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3323⟩,⟨⟨(R u15 Z621 15),Z5824,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6612,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2768,(R Z7184 u82 82),Z2768,Z2768⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4831 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,Z6072,Z917,Z917⟩,⟨(R Z2109 u33 33),Z6777,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z3063 127),Z7422,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z5151 u36 36) u100 100),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1154 u24 24),(R Z6218 u82 82),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u38 Z2362 38),(R Z6909 u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u94 Z3221 94),Z7773,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z5601 u42 42) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1413,Z6472,Z1413,Z1413⟩,⟨(R u49 Z2595 49),(R Z7043 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3397⟩,⟨⟨(R Z695 u30 30),(R Z5887 u82 82),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R (R (R Z1759 u97 97) u100 100) u102 102) u106 106),Z6667,(R (R (R (R Z1759 u97 97) u100 100) u102 102) u106 106),(R (R (R (R Z1759 u97 97) u100 100) u102 102) u106 106)⟩,⟨(R u127 Z2834 127),(R Z7221 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4887 u42 42) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z974 20),(R Z6102 u82 82),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2237,Z6820,Z2237,Z2237⟩,⟨Z3109,Z7589,Z3109,Z3109⟩⟩,⟨⟨Z349,(R (R Z5317 u36 36) u100 100),Z349,Z349⟩,⟨(R u88 Z1228 88),Z6254,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6941,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),Z7838,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5714 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1471 u30 30),Z6538,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u20 Z2665 20),Z7104,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3488⟩,⟨⟨(R u94 Z716 94),Z5978,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6703,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2886,(R Z7254 u82 82),Z2886,Z2886⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4980,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1045 u17 17),Z6155,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2287,Z6860,Z2287,Z2287⟩,⟨(R u63 Z3127 63),Z7649,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z5371,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z6288,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u104 Z2498 104),Z6992,(R u104 Z2498 104),(R u104 Z2498 104)⟩,(R u63 Z3273 63)⟩,⟨⟨Z602,(R (R Z5774 u36 36) u100 100),Z602,Z602⟩,⟨(R u94 Z1535 94),Z6567,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u49 Z2719 49),Z7150,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3560⟩,⟨⟨(R u79 Z746 79),Z6008,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1931 38),Z6725,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2940 113),(R Z7284 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z768 15),Z6038,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z6758 u82 82),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R Z3012 u106 106),Z7341,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z5039 u42 42) u106 106),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u88 Z1106 88),(R Z6198 u82 82),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2342,Z6893,Z2342,Z2342⟩,⟨Z3209,Z7745,Z3209,Z3209⟩⟩,⟨⟨(R Z481 u42 42),Z5415,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1388,Z6436,Z1388,Z1388⟩,⟨(R u49 Z2548 49),Z7027,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3327⟩,⟨⟨(R u79 Z645 79),(R (R Z5842 u42 42) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6619,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2790,(R Z7189 u82 82),Z2790,Z2790⟩,Z3641⟩⟩,⟨⟨⟨Z88,(R (R Z4849 u36 36) u100 100),Z88,Z88⟩,⟨(R u20 Z926 20),Z6083,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6788,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z3085,Z7431,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z5155 u36 36) u100 100),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u88 Z1161 88),(R Z6223 u82 82),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2371 u42 42),(R Z6914 u82 82),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3234 63),Z7803,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5615 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1424 90),Z6478,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2621 113),(R Z7049 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3418⟩,⟨⟨(R u94 Z703 94),Z5955,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R (R Z1763 u97 97) u102 102) u106 106),Z6676,(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z1763 u97 97) u102 102) u106 106)⟩,⟨(R u127 Z2846 127),(R Z7225 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3704⟩⟩,⟨⟨⟨Z141,Z4915,Z141,Z141⟩,⟨(R u20 Z984 20),Z6123,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2242,Z6825,Z2242,Z2242⟩,⟨Z3113,Z7594,Z3113,Z3113⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5340,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 Z1232 88),Z6264,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6968,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),Z7846,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z579,(R (R Z5736 u42 42) u106 106),Z579,Z579⟩,⟨(R u94 Z1481 94),Z6547,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2694 u100 100),Z7114,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3495⟩,⟨⟨(R u15 Z728 15),Z5984,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1879 38),Z6710,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7261 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4992 u36 36) u100 100),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1053,Z6162,Z1053,Z1053⟩,⟨(R (R Z2292 u100 100) u106 106),Z6872,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u127 Z3152 127),Z7663,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5376 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1324 90),Z6304,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2515 49),Z6998,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3293 127)⟩,⟨⟨Z606,(R (R Z5779 u36 36) u100 100),Z606,Z606⟩,⟨(R u94 Z1540 94),Z6584,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u113 Z2733 113),Z7166,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3591⟩,⟨⟨(R u79 Z750 79),Z6014,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1941 38),Z6729,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2953 113),(R Z7288 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z755 79),Z6022,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2001 u40 40),Z6740,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2986 u42 42),Z7295,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z5014 u36 36) u42 42) u100 100) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1072 u81 81),(R Z6172 u82 82),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2319,Z6878,Z2319,Z2319⟩,⟨(R u127 Z3164 127),Z7679,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5381 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z6336,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u113 Z2530 113),Z7006,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3299 127)⟩,⟨⟨Z611,(R (R Z5785 u36 36) u100 100),Z611,Z611⟩,⟨(R u94 (R u90 Z1545 90) 94),Z6595,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2745 113),(R Z7173 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4747,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z789 79),Z6055,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z6763 u82 82),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u127 Z3049 127),Z7374,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z284,Z5091,Z284,Z284⟩,⟨(R u88 Z1118 88),(R Z6204 u82 82),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2348,Z6900,Z2348,Z2348⟩,⟨Z3214,Z7760,Z3214,Z3214⟩⟩,⟨⟨Z486,Z5463,Z486,Z486⟩,⟨Z1394,Z6455,Z1394,Z1394⟩,⟨(R u113 Z2569 113),Z7032,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3359⟩,⟨⟨(R u79 Z660 79),(R (R Z5850 u42 42) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6628,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2804 u102 102),(R Z7198 u82 82),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3649⟩⟩,⟨⟨⟨Z113,(R (R Z4862 u36 36) u100 100),Z113,Z113⟩,⟨(R (R Z964 u81 81) u84 84),Z6090,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2217,Z6808,Z2217,Z2217⟩,⟨Z3099,Z7480,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5176 u42 42) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u88 Z1212 88),(R Z6231 u82 82),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6920,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3247 63),Z7812,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z5668 u36 36) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1433 90),Z6487,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2633 113),Z7058,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3455⟩,⟨⟨Z708,(R Z5962 u82 82),Z708,Z708⟩,⟨(R (R Z1788 u33 33) u36 36),Z6684,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2859,(R Z7232 u82 82),Z2859,Z2859⟩,Z3730⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4945 u42 42) u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R u20 Z992 20) u24 24),Z6138,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6844,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3118,Z7631,Z3118,Z3118⟩⟩,⟨⟨Z390,Z5348,Z390,Z390⟩,⟨Z1248,Z6278,Z1248,Z1248⟩,⟨Z2477,Z6974,Z2477,Z2477⟩,(R u63 Z3266 63)⟩,⟨⟨Z591,(R (R Z5766 u36 36) u100 100),Z591,Z591⟩,⟨Z1499,Z6558,Z1499,Z1499⟩,⟨(R (R Z2699 u84 84) u100 100),Z7132,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3524⟩,⟨⟨(R u15 Z736 15),Z5995,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6715,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u104 Z2902 104),(R Z7267 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z761 15),Z6027,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2009 104),(R Z6748 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2990 u26 26) u42 42),Z7322,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5018 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1082,(R Z6184 u82 82),Z1082,Z1082⟩,⟨Z2329,Z6882,Z2329,Z2329⟩,⟨Z3177,Z7685,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5401 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,Z6409,Z1369,Z1369⟩,⟨Z2541,Z7013,Z2541,Z2541⟩,Z3318⟩,⟨⟨Z615,(R (R Z5818 u42 42) u106 106),Z615,Z615⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6607,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2762,(R Z7180 u82 82),Z2762,Z2762⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4765,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z794 79),Z6064,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z2105 u33 33) u42 42),Z6774,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R u127 Z3057 127),Z7395,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z296 u102 102),Z5144,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1142,(R Z6214 u82 82),Z1142,Z1142⟩,⟨(R u38 Z2356 38),(R Z6905 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u94 Z3218 94),Z7766,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z5493 u42 42) u106 106),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1404,Z6462,Z1404,Z1404⟩,⟨(R u113 Z2575 113),Z7036,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3392⟩,⟨⟨Z689,Z5870,Z689,Z689⟩,⟨(R u94 (R u88 Z1647 88) 94),Z6660,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u63 Z2815 63),(R Z7215 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4867 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z969 u81 81),Z6096,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2224,Z6816,Z2224,Z2224⟩,⟨Z3106,Z7568,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z343 79),Z5186,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u88 Z1222 88),Z6244,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6934,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3251 127),Z7817,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R (R Z5710 u36 36) u42 42) u100 100) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,Z6492,Z1447,Z1447⟩,⟨Z2645,Z7080,Z2645,Z2645⟩,Z3464⟩,⟨⟨(R u94 Z713 94),Z5967,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6696,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7236 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3749⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4950,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1025,Z6150,Z1025,Z1025⟩,⟨Z2274,Z6855,Z2274,Z2274⟩,⟨Z3122,Z7646,Z3122,Z3122⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z5366 u42 42) u106 106),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1264 90),Z6283,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u104 Z2494 104),Z6979,(R u104 Z2494 104),(R u104 Z2494 104)⟩,(R u63 Z3270 63)⟩,⟨⟨Z599,(R (R (R (R Z5771 u36 36) u42 42) u100 100) u106 106),Z599,Z599⟩,⟨(R u94 (R u90 Z1531 90) 94),Z6563,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u49 Z2707 49),Z7142,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3542⟩,⟨⟨(R u79 Z743 79),Z6000,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1923 u97 97),Z6721,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2920 49),(R Z7280 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3878,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u15 Z765 15),(R Z6034 u82 82),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2065 104),(R Z6754 u82 82),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3002,Z7338,Z3002,Z3002⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z5036 u42 42) u106 106),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z6194 u82 82),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2339,Z6886,Z2339,Z2339⟩,⟨(R Z3200 u30 30),Z7739,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z452 65),Z5412,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1381,Z6416,Z1381,Z1381⟩,⟨(R u49 Z2545 49),Z7023,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3324⟩,⟨⟨(R u15 Z622 15),(R (R Z5838 u42 42) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6615,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u38 Z2769 38),(R Z7185 u82 82),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4835,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z922 20),Z6079,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2122,Z6780,Z2122,Z2122⟩,⟨Z3068,Z7424,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z5152 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 Z1156 88),(R Z6219 u82 82),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u38 Z2363 38),(R Z6911 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u94 Z3222 94),Z7774,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z512,Z5606,Z512,Z512⟩,⟨(R u20 Z1414 20),Z6474,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2597 49),(R Z7044 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3399⟩,⟨⟨(R Z696 u30 30),Z5935,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R (R (R Z1760 u97 97) u100 100) u102 102) u106 106),Z6668,(R (R (R (R Z1760 u97 97) u100 100) u102 102) u106 106),(R (R (R (R Z1760 u97 97) u100 100) u102 102) u106 106)⟩,⟨(R u127 Z2837 127),(R Z7222 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4910,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z978 20),(R Z6103 u82 82),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2238,Z6821,Z2238,Z2238⟩,⟨Z3110,Z7591,Z3110,Z3110⟩⟩,⟨⟨Z353,(R (R Z5320 u42 42) u106 106),Z353,Z353⟩,⟨(R u88 (R Z1229 u84 84) 88),Z6255,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6943,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),Z7840,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z562,(R (R Z5715 u36 36) u100 100),Z562,Z562⟩,⟨(R u94 Z1478 94),Z6539,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2668 u36 36),Z7106,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3489⟩,⟨⟨(R u94 Z717 94),Z5980,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1817 u97 97),Z6704,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u104 Z2888 104),(R Z7255 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4981 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1046 u17 17),Z6156,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6861,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u63 Z3128 63),Z7650,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z406,Z5372,Z406,Z406⟩,⟨(R u90 Z1318 90),Z6290,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2503,Z6993,Z2503,Z2503⟩,(R u63 Z3274 63)⟩,⟨⟨Z603,(R (R Z5775 u36 36) u100 100),Z603,Z603⟩,⟨(R u94 (R u90 Z1537 90) 94),Z6571,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u113 Z2727 113),Z7162,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3561⟩,⟨⟨(R u79 Z747 79),Z6010,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1932 38),Z6726,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2943 113),(R Z7285 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z785 79),Z6040,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z6759 u82 82),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u63 Z3024 63),Z7354,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z5040 u42 42) u106 106),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u94 Z1110 94),(R Z6199 u82 82),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2343,Z6896,Z2343,Z2343⟩,⟨(R u94 Z3210 94),Z7746,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z5436 u42 42) u106 106),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1389,Z6438,Z1389,Z1389⟩,⟨(R u49 Z2549 49),Z7028,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3342⟩,⟨⟨(R u79 Z646 79),(R (R Z5843 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1606,Z6620,Z1606,Z1606⟩,⟨(R Z2800 u102 102),(R Z7190 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4852 u42 42) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,Z6084,Z936,Z936⟩,⟨(R (R Z2134 u97 97) u106 106),Z6790,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z3086,Z7432,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z5156 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u88 Z1162 88),(R Z6226 u82 82),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2377,(R Z6915 u82 82),Z2377,Z2377⟩,⟨(R u63 Z3235 63),Z7804,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z519 15),Z5640,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1426,Z6480,Z1426,Z1426⟩,⟨(R u113 Z2622 113),(R Z7050 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3420⟩,⟨⟨Z704,Z5956,Z704,Z704⟩,⟨Z1765,Z6678,Z1765,Z1765⟩,⟨(R u127 Z2847 127),(R Z7226 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3706⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4917,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u20 Z985 20),Z6124,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2248,Z6826,Z2248,Z2248⟩,⟨Z3114,Z7596,Z3114,Z3114⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5341,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z6270,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6969,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),Z7847,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z580,(R (R (R (R Z5761 u36 36) u42 42) u100 100) u106 106),Z580,Z580⟩,⟨(R u94 Z1482 94),Z6550,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2695 u84 84),Z7115,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3496⟩,⟨⟨(R u15 Z730 15),Z5990,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1880 38),Z6711,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u104 Z2897 104),(R Z7262 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5002 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1063,Z6163,Z1063,Z1063⟩,⟨(R Z2293 u100 100),Z6874,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u127 Z3153 127),Z7664,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5377 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6310,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6999,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u127 Z3295 127)⟩,⟨⟨Z607,(R (R Z5780 u36 36) u100 100),Z607,Z607⟩,⟨(R u94 Z1541 94),Z6587,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u113 Z2738 113),Z7167,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3593⟩,⟨⟨(R u79 Z751 79),Z6015,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1942 38),Z6730,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2955 113),(R Z7289 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27588 ok27588)
