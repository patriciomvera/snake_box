import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s31075 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457321) (lf 1098968476816900132) (lf 57349)) (node (lf 319523) (lf 1008916280780783688) (lf 319523) (lf 319523)) (node (lf 127008023109831) (lf 7822320312737077985344) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258149) (lf 1099000918181838922) (lf 7047258149) (lf 7047258149))) (node (node (lf 40133852274697) (lf 3260753) (lf 1062940778773151782) (lf 40133852274697)) (node (lf 3288686629) (lf 864786790262095888) (lf 3288686629) (lf 3288686629)) (node (lf 51132458639373) (lf 1117015860944044108) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911055) (lf 7674611221371986198536) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 3441023) (lf 111057654333488) (lf 10134659219)) (node (lf 2007219) (lf 783709903146827800) (lf 2007219) (lf 2007219)) (node (lf 51132995625029) (lf 990868890211549196) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693423836756623464) (lf 8707601870102859120652) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 1794203) (lf 1134999476013858856) (lf 134153572876356) (lf 1794203)) (node (lf 8389140541) (lf 8265123222106065813544) (lf 8389140541) (lf 8389140541)) (node (lf 68725718605901) (lf 107758515421232) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023663) (lf 6272640663966070390804) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335435) (lf 3408183) (lf 108862657576996) (lf 1335435)) (node (lf 30239724216359) (lf 963883583041880142) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120437257) (lf 8265096213702441074752) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 852063) (lf 7047274535) (lf 7047274535))) (node (node (lf 900812294652502150) (lf 3440987) (lf 846770195413827626) (lf 900812294652502150)) (node (lf 4093943821) (lf 1008906378532012048) (lf 4093943821) (lf 4093943821)) (node (lf 131405666967751) (lf 107764958093380) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846332147) (lf 7305757404690416893960) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268876947) (lf 107214866432016) (lf 1098999263142838320) (lf 10268876947)) (node (lf 65424633258007) (lf 1116976278525280280) (lf 65424633258007) (lf 65424633258007)) (node (lf 117112149942421) (lf 14966489108) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315707) (lf 909804095509233676) (lf 16846315707) (lf 16846315707))) (node (node (lf 14832279693) (lf 837769597188259894) (lf 945866979402203210) (lf 14832279693)) (node (lf 1564859) (lf 8043645202929371578414) (lf 1564859) (lf 1564859)) (node (lf 1135030266232520916) (lf 12819251250) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249050849) (lf 990873288056373268) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 8707854084876131860516) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1008923977362178134) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 1008916274136842312) (lf 50033081294923) (lf 50033081294923)) (node (lf 108807751456828358694338600) (lf 630578717843881992) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1155085) (lf 3195235) (lf 129753781469226) (lf 1155085)) (node (lf 131403384971431) (lf 927851479636181008) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523123217) (lf 891817738707189768) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712114419) (lf 108860778528776) (lf 16712114419) (lf 16712114419))) (node (node (lf 3691175955) (lf 138549404860432) (lf 891816087292264508) (lf 3691175955)) (node (lf 1581225) (lf 8264979106917989695528) (lf 1581225) (lf 1581225)) (node (lf 103367511432038389123694614) (lf 14966620196) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139105067180221) (lf 107761535320076) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778263) (lf 107214866579514) (lf 129756465823826) (lf 778263)) (node (lf 680003) (lf 8264979114614571089974) (lf 680003) (lf 680003)) (node (lf 106390194929471084095471648) (lf 891820484734795844) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3211529) (lf 120956211920916) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 1098969576328527910) (lf 10134560903)) (node (lf 11342766217) (lf 1008889885857349648) (lf 11342766217) (lf 11342766217)) (node (lf 51132727140427) (lf 954876376337989708) (lf 51132727140427) (lf 51132727140427)) (node (lf 1941613) (lf 90169080578056) (lf 1941613) (lf 1941613))) (node (node (lf 26939175837705) (lf 3408249) (lf 1098981670956531760) (lf 26939175837705)) (node (lf 35737416572945) (lf 1008922871206674448) (lf 35737416572945) (lf 35737416572945)) (node (lf 50033618231379) (lf 860285394758287372) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147447) (lf 6051198665889813790732) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261021641035644936) (lf 1135014318682636312) (lf 7674737355146901635140) (lf 1261021641035644936)) (node (lf 94905178124558541550665754) (lf 9150485872852442087464) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139091) (lf 882798991828877354) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056863) (lf 120955675049996) (lf 1056863) (lf 1056863))) (node (node (lf 1826959) (lf 963877535526600768) (lf 1826959) (lf 1826959)) (node (lf 125908377182341) (lf 7822284280641524072506) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876131) (lf 945864786217418822) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 7305676355290286866468) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155655) (lf 3391789) (lf 103365099356196) (lf 155655)) (node (lf 1368227) (lf 113262784528460) (lf 1368227) (lf 1368227)) (node (lf 7896134315035445444742) (lf 9150485886046581620800) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852564549) (lf 14093639762) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760605869319544422404) (lf 3227987) (lf 909820588183650346) (lf 79791760605869319544422404)) (node (lf 4093992997) (lf 954858784151683088) (lf 4093992997) (lf 4093992997)) (node (lf 100344827939109294114897932) (lf 8265123242996786741326) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17248919761) (lf 8707628889501600137224) (lf 17248919761) (lf 17248919761))) (node (node (lf 14161207443) (lf 92369916026920) (lf 13959299120) (lf 14161207443)) (node (lf 16443138197) (lf 8265006119719660945432) (lf 16443138197) (lf 16443138197)) (node (lf 46734814781461) (lf 1098983321835044876) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200477940) (lf 91268860657676) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14698373275) (lf 864786796906020910) (lf 1098986069003403332) (lf 14698373275)) (node (lf 1548475) (lf 9298167911833444024360) (lf 1548475) (lf 1548475)) (node (lf 68725718556749) (lf 114355585286192) (lf 68725718556749) (lf 68725718556749)) (node (lf 1958079) (lf 765693303735009300) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 8117477209723059650596) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 1008919579315667022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532530700077006856) (lf 8265105220901695832128) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040911015) (lf 15839518828) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033271307) (lf 3195229) (lf 107763548586026) (lf 5033271307)) (node (lf 11068316686594471133196) (lf 1116994970222805008) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 131405532717199) (lf 860268901815189512) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 103363220307976) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408787) (lf 109962102112272) (lf 8707709977384637136946) (lf 14295408787)) (node (lf 12282388647) (lf 7084333443002902364200) (lf 12282388647) (lf 12282388647)) (node (lf 134705007206549) (lf 122606552743972) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298289549712696230074) (lf 76972793659404) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 990879889287708812) (lf 107214598144054) (lf 129755928952906) (lf 990879889287708812)) (node (lf 11806208975238779502624) (lf 900815588086579246) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 778327) (lf 882810542942093372) (lf 778327) (lf 778327)) (node (lf 2105569) (lf 7231970434992514236436) (lf 2105569) (lf 2105569)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 765703199339659302) (lf 10000375941)) (node (lf 57727112241189) (lf 1117012567442522202) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233316286277107722) (lf 8043708267617806041160) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255266891) (lf 7453115184498247565320) (lf 8255266891) (lf 8255266891))) (node (node (lf 1171471) (lf 3178857) (lf 1098971775352242218) (lf 1171471)) (node (lf 1071961176664260750) (lf 1117002666804314128) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395921) (lf 14966390792) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104933028069) (lf 114358336749576) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282175639) (lf 837759151089598488) (lf 8707773033276978577468) (lf 12282175639)) (node (lf 2039977) (lf 864783492532666408) (lf 2039977) (lf 2039977)) (node (lf 135804116066455) (lf 1099000915631702052) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224653501) (lf 9002893890470824935436) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1319063) (lf 1008908582051905594) (lf 134155183489116) (lf 1319063)) (node (lf 1728707) (lf 7822284278442500816950) (lf 1728707) (lf 1728707)) (node (lf 1153045214564941984) (lf 1004418178778546244) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408145) (lf 1062930883168501780) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 846767996390572070) (lf 13355835527)) (node (lf 3959808043) (lf 864783491727163408) (lf 3959808043) (lf 3959808043)) (node (lf 59928551710789) (lf 1117005965339246668) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980484331) (lf 6272640657369000624136) (lf 16980484331) (lf 16980484331))) (node (node (lf 82208726765350394861289480) (lf 3506553) (lf 13153894448) (lf 82208726765350394861289480)) (node (lf 11289920815357227327522) (lf 1008923970718318608) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 120410953392339) (lf 882782499154460684) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130775) (lf 81373255860236) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893321) (lf 837761900606865448) (lf 7674755369545411149892) (lf 10268893321)) (node (lf 138001394393259) (lf 963862685006004264) (lf 138001394393259) (lf 138001394393259)) (node (lf 120410684874907) (lf 936842187357421610) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 8707854071681992327180) (lf 974959) (lf 974959))) (node (node (lf 4362346521) (lf 1008913531800387648) (lf 4362346521) (lf 4362346521)) (node (lf 8412670170696942895236) (lf 8265042167208377647162) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 14966898758) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 8707628904894762926116) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3440943) (lf 7674728330355460833316) (lf 1204357)) (node (lf 2751766533) (lf 119857706909772) (lf 2751766533) (lf 2751766533)) (node (lf 1646665) (lf 963875879145537600) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 115461539561554) (lf 15906676933) (lf 15906676933))) (node (node (lf 92919001325701) (lf 3424597) (lf 1062942977795948586) (lf 92919001325701)) (node (lf 7315365931) (lf 1116988373152940048) (lf 7315365931) (lf 7315365931)) (node (lf 61028331806735) (lf 8265123246295321624660) (lf 61028331806735) (lf 61028331806735)) (node (lf 140753462198480) (lf 936823494652854280) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1220629) (lf 138549404860483) (lf 1098992666072973360) (lf 1220629)) (node (lf 1351829) (lf 8265042148516679974936) (lf 1351829) (lf 1351829)) (node (lf 64327672045589) (lf 105013292957716) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615707) (lf 7231889365801174908940) (lf 8389615707) (lf 8389615707))) (node (node (lf 14832328845) (lf 927837191689322542) (lf 115462009143366) (lf 14832328845)) (node (lf 16980123837) (lf 8264961095818015064110) (lf 16980123837) (lf 16980123837)) (node (lf 15101305051) (lf 778288) (lf 15101305051) (lf 15101305051)) (node (lf 8658067577) (lf 8117333085738890510356) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 8707800041680603316260) (lf 2483101701)) (node (lf 127005338443943) (lf 963886881576763476) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912455598217) (lf 9298140903429819285568) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108016365720617126) (lf 16376389748) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10403029131) (lf 3375457) (lf 7674737340853250474026) (lf 10403029131)) (node (lf 26941189349415) (lf 927847081589604368) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297806) (lf 860280996443275272) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224480056519836713138) (lf 9002857859474782650376) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268876933) (lf 113260637044752) (lf 7453367414664683094076) (lf 10268876933)) (node (lf 16577388711) (lf 9150368779262130241576) (lf 16577388711) (lf 16577388711)) (node (lf 1098999269653364884) (lf 882810541331480612) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329235005) (lf 7231970430594467725324) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 990895282853150860) (lf 981891933365026870) (lf 1062960569982451786) (lf 990895282853150860)) (node (lf 11806492703664705503264) (lf 927837185985052718) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1827031) (lf 1004418178241675324) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 107762072190996) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 93469628776486) (lf 13221666949)) (node (lf 26940786647049) (lf 1135030262339436640) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206509461643) (lf 8265096218100487585864) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906726091) (lf 666607514862911496) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301739535) (lf 3285391) (lf 936846584397054000) (lf 5301739535)) (node (lf 4362477615) (lf 117653516156944) (lf 4362477615) (lf 4362477615)) (node (lf 12396576851988690042896) (lf 1099000913752653832) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712114389) (lf 120955406614536) (lf 16712114389) (lf 16712114389))) (node (node (lf 12282159239) (lf 900809545872900120) (lf 120958896275516) (lf 12282159239)) (node (lf 16711688345) (lf 8043645199630836695080) (lf 16711688345) (lf 16711688345)) (node (lf 1108007568553853078) (lf 14966636582) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104127525053) (lf 111060070252556) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1269911) (lf 900827140743299136) (lf 1099008059235991656) (lf 1269911)) (node (lf 97926681115943860034904130) (lf 8265042165009354391606) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 827459) (lf 990899676537126980) (lf 827459) (lf 827459)) (node (lf 3522833) (lf 7674593222366639472676) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122313) (lf 3539277) (lf 9002893904764476096550) (lf 1122313)) (node (lf 102816082649227) (lf 954855485616750608) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928551710733) (lf 1008922871206674508) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960527) (lf 7674593206973476683784) (lf 7449960527) (lf 7449960527))) (node (node (lf 82209907429036952849072136) (lf 3375485) (lf 1098986069003108400) (lf 82209907429036952849072136)) (node (lf 16308953267) (lf 1135030259721961488) (lf 16308953267) (lf 16308953267)) (node (lf 120410819158163) (lf 909832137485139980) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577781943) (lf 6936714439023520940044) (lf 16577781943) (lf 16577781943))) (node (node (lf 720660063086346376) (lf 92369916100648) (lf 8707773037675025088580) (lf 720660063086346376)) (node (lf 9224227824150620029098) (lf 1134999473396219944) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 14966669354) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 6272631656766815633428) (lf 2105591) (lf 2105591))) (node (node (lf 6510092321) (lf 1135014321366990912) (lf 6510092321) (lf 6510092321)) (node (lf 56630687899719) (lf 1135009369000869946) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990851) (lf 1004418179181199434) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 882795691481890852) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3195187) (lf 882795693897973796) (lf 1204359)) (node (lf 15369314469) (lf 136352529055820) (lf 15369314469) (lf 15369314469)) (node (lf 57729796874311) (lf 1135012667535753280) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 14765514844) (lf 15369543845) (lf 15369543845))) (node (node (lf 756688309476966532) (lf 3490135) (lf 801734199140040746) (lf 756688309476966532)) (node (lf 7315267621) (lf 900819985864507408) (lf 7315267621) (lf 7315267621)) (node (lf 100949364644900102929465358) (lf 9150593986731289870426) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 1098953083654111240) (lf 7852679251) (lf 7852679251))) (node (node (lf 1243039678253408274) (lf 95668450738192) (lf 852016) (lf 1243039678253408274)) (node (lf 16443220117) (lf 954846689524023320) (lf 16443220117) (lf 16443220117)) (node (lf 121510330785989) (lf 909808494965243924) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980599019) (lf 765688909446594572) (lf 16980599019) (lf 16980599019))) (node (node (lf 12684894349) (lf 1008913530592428078) (lf 114362765934666) (lf 12684894349)) (node (lf 516155) (lf 864786791067549742) (lf 516155) (lf 516155)) (node (lf 139103322218709) (lf 134153237332016) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034753) (lf 846758097833033748) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 120957285662756) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 1117009268907638868) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 110514207752328) (lf 927851479636213832) (lf 110514207752328) (lf 110514207752328)) (node (lf 66527500738601) (lf 134153237332072) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624270987) (lf 3490145) (lf 9002920928561263624234) (lf 13624270987)) (node (lf 91276186993368266130636814) (lf 1008911876090232848) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535523156041) (lf 860285394489851912) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727597867093) (lf 107761266884616) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1745045) (lf 119859854393360) (lf 882808888037507132) (lf 1745045)) (node (lf 1499289) (lf 7084387486198430908456) (lf 1499289) (lf 1499289)) (node (lf 1761367) (lf 945846088077295652) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672121417788) (lf 846753702739410956) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778273) (lf 864793393975787578) (lf 13959495760) (lf 778273)) (node (lf 1597507) (lf 8265123225404600696878) (lf 1597507) (lf 1597507)) (node (lf 53332555735073) (lf 1004423675799896124) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293443) (lf 8117477200926966628372) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 882796790993518630) (lf 2617319431)) (node (lf 10920940892388331929608) (lf 864774695634010128) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1053955576127045770) (lf 9298140907827865796680) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250187) (lf 738665108900970504) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222791) (lf 3309941) (lf 936852081955274800) (lf 11745222791)) (node (lf 35737416622097) (lf 138546787221520) (lf 35737416622097) (lf 35737416622097)) (node (lf 15101206735) (lf 860280996711710732) (lf 15101206735) (lf 15101206735)) (node (lf 16443547861) (lf 8707854069482969071624) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253401) (lf 927848735823216664) (lf 8707854098070271393852) (lf 1253401)) (node (lf 33539064487979) (lf 900812289551695912) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357961242) (lf 1004400584847409194) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513899808129212) (lf 114358605185036) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1237135) (lf 927848738507571264) (lf 1237135) (lf 1237135)) (node (lf 97926681115943859833552900) (lf 8265123229802647207990) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 1062972120760156228) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 765702099828031524) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541666164741) (lf 3490127) (lf 120957419880486) (lf 22541666164741)) (node (lf 1053944579064422562) (lf 1116985074618007568) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59929625501773) (lf 1135024762163740748) (lf 59929625501773) (lf 59929625501773)) (node (lf 1958095) (lf 6567806576947399835656) (lf 1958095) (lf 1958095))) (node (node (lf 1812111379) (lf 3506557) (lf 936859778536783920) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 756688305382555672) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929188018558074372242) (lf 1004418175020449804) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528440393833) (lf 7674584201973245181964) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107389979) (lf 963862690173468712) (lf 115461874925636) (lf 6107389979)) (node (lf 1548349) (lf 9150539916047970631720) (lf 1548349) (lf 1548349)) (node (lf 53332555817037) (lf 1099000916034355242) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056439) (lf 7748371182666264117268) (lf 2056439) (lf 2056439))) (node (node (lf 15100813465) (lf 981894683016511560) (lf 15100813465) (lf 15100813465)) (node (lf 118211393167559) (lf 9150593969139103825978) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876069) (lf 1004423676739420234) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 11006246948) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3506473) (lf 7231970443788607258660) (lf 90117)) (node (lf 352291) (lf 1117002671837872200) (lf 352291) (lf 352291)) (node (lf 118211393151111) (lf 7896107289032050409536) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852630117) (lf 13959422032) (lf 7852630117) (lf 7852630117))) (node (node (lf 40134926016521) (lf 3342673) (lf 801734195516145706) (lf 40134926016521)) (node (lf 4094042155) (lf 900815587817930768) (lf 4094042155) (lf 4094042155)) (node (lf 59928551661581) (lf 1135030259721961548) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 93467615510536) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 3473791) (lf 1062960569982206000) (lf 10403094675)) (node (lf 12685041813) (lf 7379562404179991855128) (lf 12685041813) (lf 12685041813)) (node (lf 64327672045651) (lf 105012756545548) (lf 64327672045651) (lf 64327672045651)) (node (lf 1693423836756607080) (lf 6272640659568023879692) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 14698111123) (lf 1135014319756378152) (lf 8707854102468317904964) (lf 14698111123)) (node (lf 12953559227) (lf 9150566937645734903848) (lf 12953559227) (lf 12953559227)) (node (lf 53332555767885) (lf 122608700391472) (lf 53332555767885) (lf 53332555767885)) (node (lf 2023647) (lf 747678905225494548) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597579) (lf 3424567) (lf 8707755005684329529380) (lf 1597579)) (node (lf 56628003282983) (lf 981897979403911246) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729259970569) (lf 9150539929242110165056) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 1826920) (lf 7449927751) (lf 7449927751))) (node (node (lf 900812294652502148) (lf 3473755) (lf 8707709972986590625834) (lf 900812294652502148)) (node (lf 7315365925) (lf 864793387331960848) (lf 7315365925) (lf 7315365925)) (node (lf 114912858267791) (lf 12818645087) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662547) (lf 7453331357280361742344) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268876947) (lf 105564055535632) (lf 129749620686896) (lf 10268876947)) (node (lf 11437512784544503578662) (lf 1134990677303197720) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 134704470319253) (lf 1062930883168428052) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846250203) (lf 936825693676109836) (lf 16846250203) (lf 16846250203))) (node (node (lf 14832607381) (lf 864791194952532022) (lf 8707809069770579001418) (lf 14832607381)) (node (lf 1564855) (lf 8265006131814288850990) (lf 1564855) (lf 1564855)) (node (lf 1826911) (lf 11946156082) (lf 1826911) (lf 1826911)) (node (lf 17249050817) (lf 81370840170516) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 1062939679261524004) (lf 10000343173)) (node (lf 1384489) (lf 1135024766928781398) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385855918146) (lf 1117002666804346952) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1925227) (lf 6936606350433440595976) (lf 1925227) (lf 1925227))) (node (node (lf 1140957189) (lf 3260771) (lf 134151828045866) (lf 1140957189)) (node (lf 131403384971407) (lf 954873077803057168) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412305) (lf 1004418174752014344) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104664576213) (lf 891787499989942280) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5838921751) (lf 138551552344080) (lf 7748542341442337062972) (lf 5838921751)) (node (lf 1581209) (lf 9150422822457658785832) (lf 1581209) (lf 1581209)) (node (lf 135804116164807) (lf 990882084351082532) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719085) (lf 8117450174931155845132) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778255) (lf 927843788759089210) (lf 134154512400466) (lf 778255)) (node (lf 1614019) (lf 7379562420672666271798) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450596896) (lf 909834883244310596) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3293449) (lf 9932963860) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3195211) (lf 6936777503711955402790) (lf 11208302727)) (node (lf 11342749833) (lf 783718697226534928) (lf 11342749833) (lf 11342749833)) (node (lf 59928820162635) (lf 963883575726948428) (lf 59928820162635) (lf 59928820162635)) (node (lf 8389501035) (lf 738665112659066888) (lf 8389501035) (lf 8389501035))) (node (node (lf 44531361882121) (lf 3424633) (lf 891820483057057840) (lf 44531361882121)) (node (lf 1466419) (lf 1117009263874179088) (lf 1466419) (lf 1466419)) (node (lf 102158438020456222141603906) (lf 860290892316508172) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986667575) (lf 666609713886167052) (lf 7986667575) (lf 7986667575))) (node (node (lf 1261025489527685128) (lf 783718705078321192) (lf 108864805060676) (lf 1261025489527685128)) (node (lf 94905178124558541550600218) (lf 9298059825442386935848) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439131) (lf 1004410480452206634) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007735) (lf 9396092940) (lf 1007735) (lf 1007735))) (node (node (lf 8191210140627507527822) (lf 981890282822516800) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1026937276696404162) (lf 8265006138411358617658) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925351) (lf 945864779774967878) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 7674611236765148987428) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 846766896878944292) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 116561319460940) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 9298059838636526469184) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 14966997074) (lf 7852564517) (lf 7852564517))) (node (node (lf 92919001325703) (lf 3277139) (lf 936842186350526506) (lf 92919001325703)) (node (lf 2885984269) (lf 963865983540641808) (lf 2885984269) (lf 2885984269)) (node (lf 1695823) (lf 9150593980134220103758) (lf 1695823) (lf 1695823)) (node (lf 140753462198480) (lf 801715503818473480) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 14161240211) (lf 95668450910254) (lf 990906273405468720) (lf 14161240211)) (node (lf 1548453) (lf 9298023787849274884120) (lf 1548453) (lf 1548453)) (node (lf 64327135158293) (lf 1099000914021089292) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056315) (lf 8707610877302113878028) (lf 2056315) (lf 2056315))) (node (node (lf 10403094669) (lf 878307492130979886) (lf 9003074065242245660740) (lf 10403094669)) (node (lf 16980091067) (lf 9298275998224501112872) (lf 16980091067) (lf 16980091067)) (node (lf 105181121531399715726983244) (lf 122609640030256) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1827007) (lf 6567806583544469602324) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1089541) (lf 3391803) (lf 8707773020082839044132) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 1117005970372755534) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614661) (lf 9298122889031309770816) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 16375513151) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033385995) (lf 3244381) (lf 882798992432857130) (lf 5033385995)) (node (lf 11068532865974057385996) (lf 1135009369000722448) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 131405532684431) (lf 1004384089891045384) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 8117414143935113560072) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268876933) (lf 109964249595920) (lf 8707746006181656166450) (lf 10268876933)) (node (lf 12282388631) (lf 7379481348182792060968) (lf 12282388631) (lf 12282388631)) (node (lf 134704470204565) (lf 1004400584444756004) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072701) (lf 1062926485121531916) (lf 2072701) (lf 2072701))) (node (node (lf 990895282853200020) (lf 927848737836482614) (lf 134153975529546) (lf 990895282853200020)) (node (lf 11806492703664705601584) (lf 7600959373956556062766) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 778319) (lf 1004410481660166204) (lf 778319) (lf 778319)) (node (lf 2105537) (lf 103364025614356) (lf 2105537) (lf 2105537)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 6567806593440074252326) (lf 11074117765)) (node (lf 26940786663433) (lf 1135026963804553306) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 8265069196502723313736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 76974940848136) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140973579) (lf 3211625) (lf 9003074050948594499626) (lf 1140973579)) (node (lf 1071961176664227982) (lf 1135017065582231568) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750363153) (lf 990896930509520904) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104933028053) (lf 936823496263729160) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429659287) (lf 878304192119652376) (lf 9002920938456868274236) (lf 14429659287)) (node (lf 2039961) (lf 7600923341861002149928) (lf 2039961) (lf 2039961)) (node (lf 1108007568553951430) (lf 882796792805621798) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664527069) (lf 108861046964236) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319055) (lf 1008913531397734458) (lf 15838576744) (lf 1319055)) (node (lf 1613893) (lf 8265006136212335362102) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005126304) (lf 13154902084) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440913) (lf 747687701318516772) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208417415) (lf 3375437) (lf 8707709970787567370278) (lf 11208417415)) (node (lf 7181033515) (lf 900812289282998288) (lf 7181033515) (lf 7181033515)) (node (lf 42336231399437) (lf 1135020364117164108) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484325) (lf 747672308155727880) (lf 16980484325) (lf 16980484325))) (node (node (lf 82209907356971112272592904) (lf 3539321) (lf 990899676335603760) (lf 82209907356971112272592904)) (node (lf 11289920813158002606098) (lf 1008926169741606928) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 133605092925651) (lf 1004410478438940684) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880279) (lf 8707529812508821061644) (lf 16577880279) (lf 16577880279))) (node (node (lf 88520954912905) (lf 864783498371137576) (lf 7748542345840383574084) (lf 88520954912905)) (node (lf 102816351084699) (lf 981877083783921704) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675210) (lf 1004418177033715754) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974943) (lf 1062926485121990668) (lf 974943) (lf 974943))) (node (node (lf 6509830169) (lf 1116998271643877440) (lf 6509830169) (lf 6509830169)) (node (lf 1026937276495052932) (lf 9298059835337991585850) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990891) (lf 990900782491205702) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 9002776810074652622884) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 7748515306650433257508) (lf 1335429)) (node (lf 6778331173) (lf 119859854393420) (lf 6778331173) (lf 6778331173)) (node (lf 44535120453701) (lf 981890277923455040) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 1062964968028889170) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187370117) (lf 3359063) (lf 1098971775351783466) (lf 110511187370117)) (node (lf 7315218445) (lf 1135002771930857488) (lf 7315218445) (lf 7315218445)) (node (lf 61028197556295) (lf 8265123247394833252438) (lf 61028197556295) (lf 61028197556295)) (node (lf 17181819088) (lf 9127198728) (lf 17181819088) (lf 17181819088))) (node (node (lf 46730922074131) (lf 89620398407696) (lf 14093533232) (lf 46730922074131)) (node (lf 2007205) (lf 9150485864056349065240) (lf 2007205) (lf 2007205)) (node (lf 64327135043605) (lf 882810540257738772) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615675) (lf 7305676342096147333132) (lf 8389615675) (lf 8389615675))) (node (node (lf 14832607387) (lf 954870335063883822) (lf 120959567364166) (lf 14832607387)) (node (lf 16980123837) (lf 7084387489496965791790) (lf 16980123837) (lf 16980123837)) (node (lf 139103053766869) (lf 1826864) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067553) (lf 765693307493105684) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 9002947946860493013028) (lf 4630585349)) (node (lf 100617059360903) (lf 981901280086278228) (lf 100617059360903) (lf 100617059360903)) (node (lf 114362699792580) (lf 9150593972437638709312) (lf 114362699792580) (lf 114362699792580)) (node (lf 66527500755017) (lf 1062970465587028060) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476770955) (lf 3408225) (lf 8707755008982864412714) (lf 11476770955)) (node (lf 26941189316623) (lf 954868679756480528) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125265038) (lf 1004396184519131144) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007157) (lf 7305793433487435923464) (lf 2007157) (lf 2007157))) (node (node (lf 14295441557) (lf 113262784528400) (lf 7674728343549600366652) (lf 14295441557)) (node (lf 9076653868811560468630) (lf 7084369471799921393704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098995421161226388) (lf 1004410480049553444) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 114852675792889672658419804) (lf 7453331359479384997900) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270363) (lf 1008906383028650038) (lf 9003074068540780544074) (lf 270363)) (node (lf 12953559201) (lf 1008901980485681198) (lf 12953559201) (lf 12953559201)) (node (lf 1827023) (lf 12819333180) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 108861583835156) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 9002776811174164250662) (lf 13221798021)) (node (lf 57727649128485) (lf 1135030264486920288) (lf 57727649128485) (lf 57727649128485)) (node (lf 129207314768011) (lf 9298113886230101524552) (lf 129207314768011) (lf 129207314768011)) (node (lf 15906726059) (lf 81372987424776) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301985295) (lf 3482023) (lf 11945787440) (lf 5301985295)) (node (lf 3288719377) (lf 119852807847952) (lf 3288719377) (lf 3288719377)) (node (lf 12396644407632502292496) (lf 860268902083624972) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 139104664461525) (lf 9127657480) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14429642887) (lf 900827138058944536) (lf 12617318460) (lf 14429642887)) (node (lf 16711491737) (lf 8265006128515753967656) (lf 16711491737) (lf 16711491737)) (node (lf 9076798001593970114710) (lf 105014769352746) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345131228) (lf 8117477196528920117260) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269903) (lf 105564055633984) (lf 1269903) (lf 1269903)) (node (lf 97926090784102505085681668) (lf 1008906378532192310) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942183) (lf 1004423676336767044) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 91270471270436) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13745036271623) (lf 3359055) (lf 8707773021182350671910) (lf 13745036271623)) (node (lf 129205167055019) (lf 963862685005709328) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132727140421) (lf 1135023662652096588) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449731119) (lf 747672311913824264) (lf 7449731119) (lf 7449731119))) (node (node (lf 82209907429036952849055752) (lf 3391869) (lf 936857579513495600) (lf 82209907429036952849055752)) (node (lf 12550824083) (lf 6420223625954293252120) (lf 12550824083) (lf 12550824083)) (node (lf 120410953375891) (lf 909804096918732812) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 7231862344203410636812) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 107213658619944) (lf 9002920942854914785348) (lf 1269787)) (node (lf 9224227824150620029082) (lf 8265069178910537269288) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 990885382885965866) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 738671705970737172) (lf 2105583) (lf 2105583))) (node (node (lf 1319065) (lf 109962102145096) (lf 1319065) (lf 1319065)) (node (lf 98531217821735768226848834) (lf 8265069188806141919290) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990819) (lf 13556768842) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 891802890870849572) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3309875) (lf 8707745998485074772004) (lf 1335431)) (node (lf 15369281669) (lf 138549404860492) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453641) (lf 7822347334334842257472) (lf 44535120453641) (lf 44535120453641)) (node (lf 1099008066820014244) (lf 14764728412) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 900803497552822404) (lf 3539287) (lf 7231970447087142141994) (lf 900803497552822404)) (node (lf 4094042125) (lf 100060658843664) (lf 4094042125) (lf 4094042125)) (node (lf 100949364644900102929432590) (lf 9298167939321234718810) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 6936777487219280986120) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981044251920580612) (lf 107214061027344) (lf 15838576688) (lf 10182981044251920580612)) (node (lf 16443023509) (lf 963853888912982040) (lf 16443023509) (lf 16443023509)) (node (lf 134705007206611) (lf 945837291984273428) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980599003) (lf 8707628891700623392780) (lf 16980599003) (lf 16980599003))) (node (node (lf 14832377997) (lf 1116999921649516590) (lf 8117504252211544850506) (lf 14832377997)) (node (lf 516151) (lf 7600923345159537033262) (lf 516151) (lf 516151)) (node (lf 15101305045) (lf 134155384815664) (lf 15101305045) (lf 15101305045)) (node (lf 8657838145) (lf 882786895388868628) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 11006705700) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 1135023667417153620) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114362699792520) (lf 954873077803089992) (lf 114362699792520) (lf 114362699792520)) (node (lf 66527500509225) (lf 5460866824533992112136) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476885643) (lf 3514795) (lf 936842187961401386) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 1116998268757737488) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412365) (lf 860290892048072712) (lf 53331750412365) (lf 53331750412365)) (node (lf 13724918087124272316500) (lf 882780300735184904) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1237015) (lf 123156241842192) (lf 8707746011679214305340) (lf 1237015)) (node (lf 2039991) (lf 7379535391378320605224) (lf 2039991) (lf 2039991)) (node (lf 12617996332616565440534) (lf 1004418176631062564) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 114852675792886373586534460) (lf 8707709956493916209164) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 221207) (lf 878307492936286266) (lf 1062963868517335120) (lf 221207)) (node (lf 565315) (lf 9298140893534214635566) (lf 565315) (lf 565315)) (node (lf 12987084341976450695248) (lf 105015977771068) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3326211) (lf 8707773011286746021908) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 891803990382477350) (lf 4764803079)) (node (lf 10920940892388331913224) (lf 900803493189845008) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1053962173196812426) (lf 9150593976835685220424) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250155) (lf 6936714436824497684488) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706439) (lf 3342709) (lf 12616958000) (lf 13892706439)) (node (lf 4362477609) (lf 954876376337989648) (lf 4362477609) (lf 4362477609)) (node (lf 15101206729) (lf 765688908842614796) (lf 15101206729) (lf 15101206729)) (node (lf 9298276040563618513108) (lf 1062924286098735112) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13745439023113) (lf 954870333587488792) (lf 1062952873401057340) (lf 13745439023113)) (node (lf 33539064487963) (lf 7600959370658021179432) (lf 33539064487963) (lf 33539064487963)) (node (lf 104576584825608357357895706) (lf 1004406082405629994) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872510601273245884) (lf 936825695286984716) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1564823) (lf 954868685058244672) (lf 1564823) (lf 1564823)) (node (lf 125908377215173) (lf 9150593966940080570422) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 1098986074036666436) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 6567806592340562624548) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40133852209157) (lf 3178833) (lf 11140923430) (lf 40133852209157)) (node (lf 1053937981793255562) (lf 1134999473395925008) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132727140365) (lf 1008926169741606988) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958063) (lf 6936741458422261956616) (lf 1958063) (lf 1958063))) (node (node (lf 3422724115) (lf 3539325) (lf 945866977925742640) (lf 3422724115)) (node (lf 1548467) (lf 7895963151853741735960) (lf 1548467) (lf 1548467)) (node (lf 8929206032956583854226) (lf 12818939916) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 70926621122665) (lf 90169349013516) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1269907) (lf 963877533915988008) (lf 120959433146436) (lf 1269907)) (node (lf 4362575931) (lf 9298113868637915480104) (lf 4362575931) (lf 4362575931)) (node (lf 68725987057755) (lf 105015306240048) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 90169885884436) (lf 2056431) (lf 2056431))) (node (node (lf 15101075617) (lf 1008916274136809507) (lf 15101075617) (lf 15101075617)) (node (lf 127007486189767) (lf 9298167921729048674362) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315726437) (lf 1062960575552520266) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 990882084149395492) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3522857) (lf 7305757420083579682852) (lf 155653)) (node (lf 417827) (lf 1135017070347386952) (lf 417827) (lf 417827)) (node (lf 127007486173319) (lf 8043681241621995257920) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315693637) (lf 14966980688) (lf 7315693637) (lf 7315693637))) (node (node (lf 40134926082057) (lf 3162451) (lf 846770192460939306) (lf 40134926082057)) (node (lf 3288686605) (lf 95662612267024) (lf 3288686605) (lf 3288686605)) (node (lf 100344827939109294114947140) (lf 1135043453861691468) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040714415) (lf 8117333079141820743688) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013707411) (lf 3506559) (lf 1098989367538040880) (lf 12013707411)) (node (lf 12013838485) (lf 864774696439644184) (lf 12013838485) (lf 12013838485)) (node (lf 51132995624981) (lf 1062954524816015372) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130805) (lf 747674507178983436) (lf 16712130805) (lf 16712130805))) (node (node (lf 12550627467) (lf 819750800632234030) (lf 9003002007648207601732) (lf 12550627467)) (node (lf 12953559227) (lf 9298140890235679752232) (lf 12953559227) (lf 12953559227)) (node (lf 68725987057749) (lf 108864469516336) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023615) (lf 6936723450620822208532) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335443) (lf 3506487) (lf 7748542328248197529636) (lf 1335443)) (node (lf 30239321546759) (lf 981897981551394894) (lf 30239321546759) (lf 30239321546759)) (node (lf 57729796874249) (lf 9298113881832055013440) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 15839256684) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 3490139) (lf 7453367404769078444074) (lf 1138699)) (node (lf 7315169293) (lf 900822184887795728) (lf 7315169293) (lf 7315169293)) (node (lf 131405532717255) (lf 129755190755423) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 7674692286165279014920) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220755) (lf 105557613084688) (lf 134148204068912) (lf 1220755)) (node (lf 11437512784544503578646) (lf 8265123213309972791320) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134705007206597) (lf 1099000914557960212) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846250171) (lf 9395634188) (lf 16846250171) (lf 16846250171))) (node (node (lf 14832607373) (lf 878307492667850806) (lf 9002956974950468698186) (lf 14832607373)) (node (lf 1564847) (lf 9150449847353957941294) (lf 1564847) (lf 1564847)) (node (lf 794719) (lf 14966734898) (lf 794719) (lf 794719)) (node (lf 2105593) (lf 1062930883168043028) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 1098968476817358884) (lf 11074084997)) (node (lf 26940786663461) (lf 1008926174237950042) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 1135017065582264392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742795) (lf 7231754255613330292744) (lf 7315742795) (lf 7315742795))) (node (node (lf 5167521805) (lf 3309923) (lf 9003001993354556440618) (lf 5167521805)) (node (lf 855780147877691534) (lf 981894675969933328) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750395977) (lf 12818907144) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549875) (lf 111059801817096) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268893331) (lf 756694357796782104) (lf 111063291478076) (lf 10268893331)) (node (lf 2040001) (lf 9297996775047603634216) (lf 2040001) (lf 2040001)) (node (lf 118211661586583) (lf 1004423674189283364) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719069) (lf 882782499758440460) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86441664369572614215221262) (lf 927848738104918074) (lf 14764802140) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 864791189114060854) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942032) (lf 1004413780731969604) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326217) (lf 129752305074196) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3244363) (lf 7231970444888118886438) (lf 13355786375)) (node (lf 92919873962120) (lf 819747494782369808) (lf 92919873962120) (lf 92919873962120)) (node (lf 44535388921869) (lf 981897974504865868) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501029) (lf 8707601867903835865096) (lf 8389501029) (lf 8389501029))) (node (node (lf 44533509398541) (lf 3449251) (lf 909834881834975280) (lf 44533509398541)) (node (lf 32439284424723) (lf 1135023662652096528) (lf 32439284424723) (lf 32439284424723)) (node (lf 102158438002440724053245970) (lf 846753702135431180) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130803) (lf 6936642381429482881036) (lf 16712130803) (lf 16712130803))) (node (node (lf 1261025489527668744) (lf 819747502097350696) (lf 891820485338775620) (lf 1261025489527668744)) (node (lf 103916399648939) (lf 927833887450169384) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139083) (lf 891817740988891178) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007727) (lf 129751768203276) (lf 1007727) (lf 1007727))) (node (node (lf 1318945) (lf 981891934036115520) (lf 1318945) (lf 1318945)) (node (lf 954873085387358340) (lf 900822185156345914) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1990887) (lf 13289119814) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 93469494558756) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 8707709969688055742500) (lf 1106053)) (node (lf 1466531) (lf 117658683621452) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 927847081589702720) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 990907373118521426) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187370119) (lf 3293523) (lf 11408900138) (lf 110511187370119)) (node (lf 7315218469) (lf 981880382318559248) (lf 7315218469) (lf 7315218469)) (node (lf 44535523139655) (lf 9298167932724164952142) (lf 44535523139655) (lf 44535523139655)) (node (lf 17181819116) (lf 846751500763267080) (lf 17181819116) (lf 17181819116))) (node (node (lf 14161436819) (lf 102265520676922) (lf 114356189265968) (lf 14161436819)) (node (lf 1548437) (lf 900803493458673688) (lf 1548437) (lf 1548437)) (node (lf 64327672045637) (lf 738671709124853780) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615731) (lf 765688905688498188) (lf 8389615731) (lf 8389615731))) (node (node (lf 14832328853) (lf 900827139535339566) (lf 114362497499206) (lf 14832328853)) (node (lf 16980091067) (lf 7084369475098456277038) (lf 16980091067) (lf 16980091067)) (node (lf 123709890978005) (lf 516144) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445859000902036996286) (lf 7231889370199221420052) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 872488965) (lf 3440955) (lf 114360215797796) (lf 872488965)) (node (lf 100617059377319) (lf 1135020366734786638) (lf 100617059377319) (lf 100617059377319)) (node (lf 110514274869385) (lf 8265123235300205346880) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 16376127604) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033517067) (lf 3277149) (lf 8707746001783609655338) (lf 5033517067)) (node (lf 11068532865974057336844) (lf 900825483422728208) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 8781650092566125297862) (lf 860277697908342792) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315699) (lf 846751503716155400) (lf 16846315699) (lf 16846315699))) (node (node (lf 1253525) (lf 10939367440) (lf 115460666966066) (lf 1253525)) (node (lf 16577388723) (lf 7895990182247599030312) (lf 16577388723) (lf 16577388723)) (node (lf 1098999269653364932) (lf 860290893927120932) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329366109) (lf 6936777489418304241676) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990895282853200012) (lf 954870335600754742) (lf 8707854105766852788298) (lf 990895282853200012)) (node (lf 11806492703664705601568) (lf 8265042160611307880494) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1843423) (lf 891817742196850748) (lf 1843423) (lf 1843423)) (node (lf 17248821441) (lf 8707709960891962720276) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 6936741474914936373286) (lf 13221601413)) (node (lf 57727649128487) (lf 1135026965952036954) (lf 57727649128487) (lf 57727649128487)) (node (lf 129207314800843) (lf 9150512912042392404040) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040960235) (lf 8707493781512778776584) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973575) (lf 3309929) (lf 846774590507466800) (lf 1140973575)) (node (lf 8781505959233624260750) (lf 113254932774928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396644407632502292552) (lf 1062954524547579912) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16980582645) (lf 115457848393736) (lf 16980582645) (lf 16980582645))) (node (node (lf 12282159251) (lf 864780748853870616) (lf 936852083566051388) (lf 12282159251)) (node (lf 12953395353) (lf 7822284270745919422504) (lf 12953395353) (lf 12953395353)) (node (lf 999917328870719638) (lf 12819152934) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664527037) (lf 8707754992490189996044) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1564833) (lf 1135009371618508858) (lf 16375513192) (lf 1564833)) (node (lf 46734412161093) (lf 9298023804341949300790) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564843680) (lf 13154115652) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3457297) (lf 6936723459416915230756) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3391821) (lf 9002857875967457067046) (lf 13355901063)) (node (lf 3959775243) (lf 92364077334544) (lf 3959775243) (lf 3959775243)) (node (lf 59929625469003) (lf 963886874261880908) (lf 59929625469003) (lf 59929625469003)) (node (lf 138554371817700) (lf 6936723444023752441864) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 82209907429028706310520840) (lf 3187075) (lf 107759119401008) (lf 82209907429028706310520840)) (node (lf 11289920815357025861650) (lf 1135026961187029008) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 118211795902611) (lf 891817738975625228) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880247) (lf 6272631652368769122316) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268876937) (lf 900812295390167080) (lf 111063828348996) (lf 10268876937)) (node (lf 138001260109995) (lf 1008898681950797864) (lf 138001260109995) (lf 138001260109995)) (node (lf 8191345281055680184474) (lf 12819185706) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138689183988937637950) (lf 9003074034455920082956) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346513) (lf 1116999922857476160) (lf 4362346513) (lf 4362346513)) (node (lf 1630279) (lf 954865381221695546) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 990900776048754758) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 801730896981262372) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3506479) (lf 107763145932836) (lf 1597573)) (node (lf 10773348921001831055364) (lf 123156241842252) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729259987013) (lf 1008911876090331200) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 1062972121699680338) (lf 16443547845) (lf 16443547845))) (node (node (lf 110512261111941) (lf 3408215) (lf 7231925411090868355114) (lf 110512261111941)) (node (lf 4094042149) (lf 837769590141796368) (lf 4094042149) (lf 4094042149)) (node (lf 43435743043599) (lf 9150593984532266614870) (lf 43435743043599) (lf 43435743043599)) (node (lf 17181802704) (lf 74773770403848) (lf 17181802704) (lf 17181802704))) (node (node (lf 1243006692703223812) (lf 92369915805712) (lf 1098993765584617520) (lf 1243006692703223812)) (node (lf 2007189) (lf 9298059816646293913624) (lf 2007189) (lf 2007189)) (node (lf 12544200348022960848916) (lf 1004410478975811604) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8255135803) (lf 7674611223571009454092) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805747853) (lf 981891932828155950) (lf 13288407110) (lf 10805747853)) (node (lf 2072765) (lf 7822257252446690033710) (lf 2072765) (lf 2072765)) (node (lf 14832853205) (lf 120952655151152) (lf 14832853205) (lf 14832853205)) (node (lf 8658067521) (lf 8707628896098669903892) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 115459727441956) (lf 1409392645)) (node (lf 127005875364007) (lf 1008922875703066708) (lf 127005875364007) (lf 127005875364007)) (node (lf 936859236700815496) (lf 9298167925027583557696) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500754985) (lf 1062972122370768988) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624254603) (lf 3440993) (lf 7674755355251759988778) (lf 13624254603)) (node (lf 61026184060967) (lf 963875879145439248) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092016033906830) (lf 74773166424072) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867123) (lf 7453367386077380771848) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220741) (lf 116561319460880) (lf 107764756545596) (lf 1220741)) (node (lf 1581239) (lf 7896026211044618059816) (lf 1581239) (lf 1581239)) (node (lf 9003002017000365523092) (lf 909817291058266148) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792889672658419772) (lf 103363488743436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270359) (lf 1135007172595253302) (lf 115462680232016) (lf 270359)) (node (lf 17248559293) (lf 8265069182209072152622) (lf 17248559293) (lf 17248559293)) (node (lf 1843297) (lf 12617244732) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 7748542319452104507412) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 801731996492890150) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 756688302966505488) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173398212802) (lf 8265105225299742343240) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943819) (lf 6125057697579801018376) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222795) (lf 3178869) (lf 97863514603568) (lf 11745222795)) (node (lf 35737416622121) (lf 123151745384464) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396644407632502259728) (lf 860277698176778252) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16980549861) (lf 129751499767816) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429905047) (lf 89620398833688) (lf 129754989428796) (lf 14429905047)) (node (lf 1116998272919339160) (lf 9150449844055423057960) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 1794139) (lf 122606955397162) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131196) (lf 8707773006888699510796) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564827) (lf 107215269232704) (lf 1564827) (lf 1564827)) (node (lf 97926681079912863791333380) (lf 8265069186607118663734) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942115) (lf 107764958167108) (lf 942115) (lf 942115)) (node (lf 3195157) (lf 747687705076613156) (lf 3195157) (lf 3195157)))) (node (node (node (lf 40133315338247) (lf 3408207) (lf 114360350015526) (lf 40133315338247)) (node (lf 129205167022219) (lf 981877083783626768) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928820162629) (lf 981902372551442508) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958123) (lf 8707610875103090622472) (lf 1958123) (lf 1958123))) (node (node (lf 1204243) (lf 3416479) (lf 13288128560) (lf 1204243)) (node (lf 16308986035) (lf 7084306412609045069848) (lf 16308986035) (lf 16308986035)) (node (lf 8929206034056162730178) (lf 1004417075508805644) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9150697582724241866934) (lf 7305649320498383061004) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959644179) (lf 927833893154439208) (lf 114362363281476) (lf 3959644179)) (node (lf 9224227824150619963546) (lf 7896161319033439420456) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 1004423674591936554) (lf 1810525) (lf 1810525)) (node (lf 2105567) (lf 7231862348601457147924) (lf 2105567) (lf 2105567))) (node (node (lf 1581217) (lf 954873085252239432) (lf 1581217) (lf 1581217)) (node (lf 98531217785703672605851654) (lf 8265105217603160948794) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1597603) (lf 14966931530) (lf 1597603) (lf 1597603)) (node (lf 3162407) (lf 936838887815643172) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3326259) (lf 9002893903664964468772) (lf 1597575)) (node (lf 1026913085091496068) (lf 138551552344140) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259986953) (lf 8265069192104676802624) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 14967079004) (lf 1892455) (lf 1892455))) (node (node (lf 900812293645844612) (lf 3359067) (lf 7674692304856976687146) (lf 900812293645844612)) (node (lf 7315365937) (lf 927841584031383568) (lf 7315365937) (lf 7315365937)) (node (lf 114912858300615) (lf 9298276029010826690656) (lf 114912858300615) (lf 114912858300615)) (node (lf 7718199347) (lf 97865662087176) (lf 7718199347) (lf 7718199347))) (node (node (lf 1243039678052057092) (lf 100066497314832) (lf 16375513136) (lf 1243039678052057092)) (node (lf 1098981675118133396) (lf 981868287690899480) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 121510330785941) (lf 12819005460) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980598971) (lf 846753699786522636) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832607393) (lf 1135002774548742190) (lf 115462277578826) (lf 14832607393)) (node (lf 516143) (lf 7822284274044454305838) (lf 516143) (lf 516143)) (node (lf 16980386013) (lf 1004406082942500914) (lf 16980386013) (lf 16980386013)) (node (lf 17249050873) (lf 936830091722620948) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 129753378816036) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 981902379597906006) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114362699776136) (lf 963880277192048712) (lf 114362699776136) (lf 114362699776136)) (node (lf 13282196222757368004680) (lf 6051162634893771505672) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13624500363) (lf 3539297) (lf 8707800044979138199594) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 1135012667535654928) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523155985) (lf 882810539452432392) (lf 44535523155985) (lf 44535523155985)) (node (lf 13724936101522781798484) (lf 8707745983091911983112) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3691192343) (lf 123158389325840) (lf 9002893916859104002108) (lf 3691192343)) (node (lf 12282306713) (lf 7822257249148155150376) (lf 12282306713) (lf 12282306713)) (node (lf 12618104422856248672278) (lf 12819136548) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067245805) (lf 9002857861673805905932) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 221199) (lf 900827140340645946) (lf 120960372670546) (lf 221199)) (node (lf 581699) (lf 9150593962542034059310) (lf 581699) (lf 581699)) (node (lf 12986944728738600452128) (lf 1099000917242314812) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3350935) (lf 9002920916466635718676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3457353) (lf 11140464678) (lf 4765048839)) (node (lf 11342766245) (lf 83567984181264) (lf 11342766245) (lf 11342766245)) (node (lf 8634058124478159274122) (lf 9298167929425630068808) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 7231862342004387381256) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892968591) (lf 3252619) (lf 103361072824368) (lf 13892968591)) (node (lf 3288670225) (lf 1008919572671741968) (lf 3288670225) (lf 3288670225)) (node (lf 123159329751240) (lf 105012756086796) (lf 123159329751240) (lf 123159329751240)) (node (lf 2023543) (lf 1098953083654569992) (lf 2023543) (lf 2023543))) (node (node (lf 18143619751945) (lf 981891931351760920) (lf 9003074060844199149628) (lf 18143619751945)) (node (lf 33539064422427) (lf 7896107275837910876200) (lf 33539064422427) (lf 33539064422427)) (node (lf 104576584825607806998102042) (lf 882798990016897066) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1056887) (lf 8707800028486463782924) (lf 1056887) (lf 1056887))) (node (node (lf 1826967) (lf 954870336271843392) (lf 1826967) (lf 1826967)) (node (lf 117111478853765) (lf 7379562422871689527354) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 1099000917779185732) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 6936741473815424745508) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134925950981) (lf 3211601) (lf 129753513033766) (lf 40134925950981)) (node (lf 1053944578863022218) (lf 819750793317302288) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928820162573) (lf 1117012562409111628) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943823) (lf 7231889363602151653384) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570207763) (lf 3359103) (lf 13556596784) (lf 5570207763)) (node (lf 1466533) (lf 9150341748868272947224) (lf 1466533) (lf 1466533)) (node (lf 8929206034056095482002) (lf 9396019212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1693423836756623476) (lf 8117306059743079727116) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1269899) (lf 1008898686447255592) (lf 13154189380) (lf 1269899)) (node (lf 68723839311931) (lf 8265105207707556298792) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398294605) (lf 122608163455024) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056415) (lf 8117306064141126238228) (lf 2056415) (lf 2056415))) (node (node (lf 1335331) (lf 1008916278633300040) (lf 1335331) (lf 1335331)) (node (lf 113812943986823) (lf 900825483691229248) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852597349) (lf 1062960569982378058) (lf 7852597349) (lf 7852597349)) (node (lf 3375401) (lf 90166933192740) (lf 3375401) (lf 3375401)))))) (node (node (node (node (node (lf 286725) (lf 3375405) (lf 7674692301558441803812) (lf 286725)) (node (lf 1351843) (lf 113260637044812) (lf 1351843) (lf 1351843)) (node (lf 8486466157489772093634) (lf 8265042170506912530496) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315693605) (lf 14094426194) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605864921497911300) (lf 3195219) (lf 882798990016774186) (lf 79791760605864921497911300)) (node (lf 7315267627) (lf 927837185984806928) (lf 7315267627) (lf 7315267627)) (node (lf 100344827939109294114947084) (lf 8265105228598277226574) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960209) (lf 765686710423339016) (lf 16040960209) (lf 16040960209))) (node (node (lf 14161191059) (lf 3539327) (lf 945870276460675120) (lf 14161191059)) (node (lf 16443138213) (lf 7822284261949826400280) (lf 16443138213) (lf 16443138213)) (node (lf 64327135158341) (lf 1062926485121916940) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249018101) (lf 6936723446222775697420) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698111115) (lf 837765199141748782) (lf 1062957271447568452) (lf 14698111115)) (node (lf 139101174472891) (lf 9150593959243499175976) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725987057741) (lf 122609103093808) (lf 68725987057741) (lf 68725987057741)) (node (lf 1958111) (lf 91269397528596) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597587) (lf 3522871) (lf 111061680865316) (lf 1597587)) (node (lf 56628540153895) (lf 1008919577168183374) (lf 56628540153895) (lf 56628540153895)) (node (lf 12101532530700077023240) (lf 8043744292016778559552) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040911047) (lf 15838576735) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 3539291) (lf 7674728333653995716650) (lf 2885787659)) (node (lf 7315365901) (lf 1008908577555300368) (lf 7315365901) (lf 7315365901)) (node (lf 113813078204559) (lf 860264503768612872) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 7748479262460251439112) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408787) (lf 107215269134352) (lf 103366038880306) (lf 14295408787)) (node (lf 11437512784544503480342) (lf 9298140881439586730008) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 121510330671253) (lf 105014366699556) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846119099) (lf 990868890009862156) (lf 16846119099) (lf 16846119099))) (node (node (lf 846764701211852940) (lf 900827140072210486) (lf 120959835799626) (lf 846764701211852940)) (node (lf 1581121) (lf 9298023799943902789678) (lf 1581121) (lf 1581121)) (node (lf 778331) (lf 1062972119552196658) (lf 778331) (lf 778331)) (node (lf 17249018081) (lf 1098959680723877908) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 9003074047650059616292) (lf 13221568645)) (node (lf 22542605918217) (lf 1008926176385433690) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 7822347338732888768584) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 7305541231908302716936) (lf 7315742763) (lf 7315742763))) (node (node (lf 9463480452) (lf 3342691) (lf 1062942977796407338) (lf 9463480452)) (node (lf 1071961176664260774) (lf 1008916274136809488) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535388905489) (lf 9127583752) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662549) (lf 8707773004689676255240) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268893319) (lf 783715955561054232) (lf 8117477222917199183932) (lf 10268893319)) (node (lf 1384601) (lf 7379562412976084877352) (lf 1384601) (lf 1384601)) (node (lf 135804116164759) (lf 105014367158308) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224653533) (lf 8707745985290935238668) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319067) (lf 954870335869190202) (lf 129757136912476) (lf 1319067)) (node (lf 1663171) (lf 7600923349557583544374) (lf 1663171) (lf 1663171)) (node (lf 1013431976714698912) (lf 1004417079266902084) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375377) (lf 134150351650836) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3260747) (lf 103365233573926) (lf 11208351879)) (node (lf 1400875) (lf 837761893560287248) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 1008919572671742028) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389501005) (lf 9002749773083725561864) (lf 8389501005) (lf 8389501005))) (node (node (lf 44533509398537) (lf 3473785) (lf 936856480001851440) (lf 44533509398537)) (node (lf 63225878470707) (lf 981902372551442448) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438020455122562727954) (lf 882810539720867852) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130791) (lf 7453151215494289850380) (lf 16712130791) (lf 16712130791))) (node (node (lf 84122774184073) (lf 878301994170105896) (lf 9002902928456405270596) (lf 84122774184073)) (node (lf 103916399583387) (lf 954855485617045544) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407855819) (lf 1004413778987139114) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007711) (lf 134149814779916) (lf 1007711) (lf 1007711))) (node (node (lf 2214797329) (lf 1008911880586788928) (lf 2214797329) (lf 2214797329)) (node (lf 1026930679425286276) (lf 7822320309438543102010) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892547) (lf 13288333382) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 765702103586127908) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 7453367401470543560740) (lf 1138821)) (node (lf 1351717) (lf 117660831105100) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 954868679756578880) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443613413) (lf 1004423677276291154) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261111943) (lf 3342675) (lf 93465468076074) (lf 110512261111943)) (node (lf 4093992973) (lf 1008901980485435408) (lf 4093992973) (lf 4093992973)) (node (lf 61028331806795) (lf 8265105231896812109908) (lf 61028331806795) (lf 61028331806795)) (node (lf 15973843152) (lf 882780298319101960) (lf 15973843152) (lf 15973843152))) (node (node (lf 7748434236364146507923) (lf 107215269134371) (lf 1062963868517138480) (lf 7748434236364146507923)) (node (lf 2007229) (lf 7600959361861928157208) (lf 2007229) (lf 2007229)) (node (lf 51132995510293) (lf 860280997248581652) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615723) (lf 6936741460621285212172) (lf 8389615723) (lf 8389615723))) (node (node (lf 12684845197) (lf 95668450983982) (lf 936857581124190278) (lf 12684845197)) (node (lf 1581245) (lf 7822239238048180518958) (lf 1581245) (lf 1581245)) (node (lf 139103322218715) (lf 1564720) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105473) (lf 7453250299084138692628) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 936838889426518052) (lf 1409359877)) (node (lf 96218610196615) (lf 1135020368882270286) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912455614601) (lf 9150566950839874437184) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 16375513183) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3318163) (lf 9002893906963499352106) (lf 9597722763)) (node (lf 1433647) (lf 105558217064464) (lf 1433647) (lf 1433647)) (node (lf 8191291231262545068174) (lf 1004392885984198664) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16309182643) (lf 8707709954294892953608) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295441557) (lf 13086851088) (lf 1062947375842918450) (lf 14295441557)) (node (lf 12282290327) (lf 8264925063722461151272) (lf 12282290327) (lf 12282290327)) (node (lf 990909030104334484) (lf 1004406082002976804) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329366077) (lf 8707664920497642422284) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 990895282450497676) (lf 981884785264377910) (lf 9003002010946742485066) (lf 990895282450497676)) (node (lf 96718788228421268288176160) (lf 9298059828740921819182) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1827035) (lf 1004413780195098684) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 7453367392674450538516) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 7231889380094826070054) (lf 11074183301)) (node (lf 57727112241161) (lf 1117015865977405536) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416439435) (lf 9298086864632337252424) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846266603) (lf 6051198663690790535176) (lf 16846266603) (lf 16846266603))) (node (node (lf 3154255887) (lf 3342697) (lf 882803388063301680) (lf 3154255887)) (node (lf 3288719401) (lf 116553870311440) (lf 3288719401) (lf 3288719401)) (node (lf 101553310987325458780586000) (lf 1098983321566609416) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712114405) (lf 8707809033486695284744) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642899) (lf 878307490654584856) (lf 115461338054716) (lf 14429642899)) (node (lf 16711688361) (lf 7896071247040891846696) (lf 16711688361) (lf 16711688361)) (node (lf 1108007568553951382) (lf 11140849702) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664395965) (lf 7748542315054057996300) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1826977) (lf 1135014320964337722) (lf 134156257230956) (lf 1826977)) (node (lf 55531042086981) (lf 900819986133090358) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 14966882372) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 7231871364596804927524) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3457357) (lf 107763280150566) (lf 13356032135)) (node (lf 7181131819) (lf 927833887449874448) (lf 7181131819) (lf 7181131819)) (node (lf 51132458688525) (lf 981901273039798348) (lf 51132458688525) (lf 51132458688525)) (node (lf 1957999) (lf 7231871349203642138632) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429036952849072140) (lf 3219847) (lf 1062957271447273520) (lf 82209907429036952849072140)) (node (lf 12550856883) (lf 1117015860944044048) (lf 12550856883) (lf 12550856883)) (node (lf 133605361361107) (lf 891789698409218060) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781975) (lf 738667307924226060) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780617) (lf 900827139132686376) (lf 8117477227315245695044) (lf 10805780617)) (node (lf 7010609527555859234970) (lf 1116985074618302504) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675162) (lf 11409285162) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 6125057704176870785044) (lf 2105595) (lf 2105595))) (node (node (lf 6509830161) (lf 1135012670153392192) (lf 6509830161) (lf 6509830161)) (node (lf 47834058006599) (lf 1008908577555447866) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925283) (lf 1098987173548294214) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 846766893926055972) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3162419) (lf 8117450188125295378468) (lf 1138823)) (node (lf 11342749829) (lf 123158389325900) (lf 11342749829) (lf 11342749829)) (node (lf 40136939708425) (lf 1116998268757835840) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 1099000918718709842) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261243017) (lf 3424599) (lf 97867943788586) (lf 110512261243017)) (node (lf 3288637453) (lf 864791188308672528) (lf 3288637453) (lf 3288637453)) (node (lf 100948774286038799349235726) (lf 9298167937122211463254) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1990771) (lf 1062924286098276360) (lf 1990771) (lf 1990771))) (node (node (lf 10182981044251920580612) (lf 107213658325008) (lf 14764703792) (lf 10182981044251920580612)) (node (lf 12684927125) (lf 927825091357147160) (lf 12684927125) (lf 12684927125)) (node (lf 12544308438262509764628) (lf 891817739512496148) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980599027) (lf 93467883945996) (lf 16980599027) (lf 16980599027))) (node (node (lf 14832378005) (lf 1008901984982138926) (lf 134153707094086) (lf 14832378005)) (node (lf 532543) (lf 7379562416274619760686) (lf 532543) (lf 532543)) (node (lf 16980353243) (lf 12818645040) (lf 16980353243) (lf 16980353243)) (node (lf 8658034785) (lf 9002776801278559600660) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 8117513238520078680100) (lf 2483134469)) (node (lf 127005338427527) (lf 1008922877850550356) (lf 127005338427527) (lf 127005338427527)) (node (lf 936859236700815496) (lf 9298276011418640646208) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 57731273269289) (lf 1099000919389798492) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 11476787339) (lf 3473761) (lf 909820590197129258) (lf 11476787339)) (node (lf 61026049810471) (lf 981890277923356688) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712209) (lf 122604673695752) (lf 1712209) (lf 1712209)) (node (lf 68727329415253) (lf 7674728314962298044424) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14295408773) (lf 119857706909712) (lf 8117450201319434911804) (lf 14295408773)) (node (lf 1499305) (lf 8264961092519480180776) (lf 1499305) (lf 1499305)) (node (lf 1098999269653250196) (lf 1004413778584485924) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 114852675792889672658288700) (lf 8117414146134136815628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270351) (lf 1135014320695902262) (lf 120960238452816) (lf 270351)) (node (lf 1153027620231151776) (lf 8265096203806836424750) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 70925010313297) (lf 14966816828) (lf 70925010313297) (lf 70925010313297)) (node (lf 3285391) (lf 111060607123476) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3260743) (lf 846767993437683750) (lf 1105927)) (node (lf 57727649128457) (lf 783709901133381648) (lf 57727649128457) (lf 57727649128457)) (node (lf 981897982089117834) (lf 8265123239698251857992) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943787) (lf 6272631650169745866760) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706443) (lf 3277173) (lf 882808885621522480) (lf 13892706443)) (node (lf 26941189333009) (lf 136347495530512) (lf 26941189333009) (lf 26941189333009)) (node (lf 14027448521) (lf 738667311078342668) (lf 14027448521) (lf 14027448521)) (node (lf 16980549845) (lf 134149546344456) (lf 16980549845) (lf 16980549845))) (node (node (lf 7896026202252887867526) (lf 107212584878104) (lf 134153036005436) (lf 7896026202252887867526)) (node (lf 1531963) (lf 9298023796645367906344) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 860285396771553322) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345000124) (lf 9002920912068589207564) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826971) (lf 927847087293972544) (lf 1826971) (lf 1826971)) (node (lf 97926681115941660810297348) (lf 8265105215404137693238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 1062957271447494724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 8707610890496253411364) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13745036271621) (lf 3457359) (lf 936839988938145830) (lf 13745036271621)) (node (lf 837765199679471754) (lf 1008898681950502928) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388872717) (lf 1008923970718318668) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958119) (lf 765686706665242632) (lf 1958119) (lf 1958119))) (node (node (lf 1543675923) (lf 3441021) (lf 108858631045168) (lf 1543675923)) (node (lf 133603213631667) (lf 7379454317788934766616) (lf 133603213631667) (lf 133603213631667)) (node (lf 8043744303020015894674) (lf 945832893937762316) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039929) (lf 7453223273088327909388) (lf 2039929) (lf 2039929))) (node (node (lf 3959644171) (lf 954870334661230632) (lf 936856481612562500) (lf 3959644171)) (node (lf 9224227823600260169882) (lf 8265096200508301541416) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555817045) (lf 105014769811498) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105535) (lf 7674584206371291693076) (lf 2105535) (lf 2105535))) (node (node (lf 1843361) (lf 963880284506996808) (lf 1843361) (lf 1843361)) (node (lf 98531217821732469624815622) (lf 8265123232001670463546) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 990902975072010314) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 945846087204601892) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 7674737337554715590692) (lf 1204363)) (node (lf 1368103) (lf 954876383787122766) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 8043735284817523802176) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 1564776) (lf 7047274567) (lf 7047274567))) (node (node (lf 7379454317793297612932) (lf 3391835) (lf 103365502009386) (lf 7379454317793297612932)) (node (lf 7315267597) (lf 954863182198259728) (lf 7315267597) (lf 7315267597)) (node (lf 114912858300559) (lf 105012756471820) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577896691) (lf 7231970428395444469768) (lf 16577896691) (lf 16577896691))) (node (node (lf 1243039678253408260) (lf 102265520603152) (lf 1062970465587003440) (lf 1243039678253408260)) (node (lf 1499191) (lf 1008889885857775640) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 9932890132) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315739) (lf 882782497342357516) (lf 16846315739) (lf 16846315739))) (node (node (lf 12684796045) (lf 1135014320159031342) (lf 8117513259410799607882) (lf 12684796045)) (node (lf 1581247) (lf 7896071250339426730030) (lf 1581247) (lf 1581247)) (node (lf 16980353237) (lf 1004410480989077554) (lf 16980353237) (lf 16980353237)) (node (lf 2105597) (lf 9932505108) (lf 2105597) (lf 2105597)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 134151425392676) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 1008923975214694486) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 981894675969966152) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 6272523563778688778248) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 120957688315946) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 109956263641104) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412361) (lf 1004410478170505224) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104933028083) (lf 7674737322161552801800) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838675991) (lf 136352529055760) (lf 108864268189756) (lf 5838675991)) (node (lf 16711606441) (lf 7896044225443127574568) (lf 16711606441) (lf 16711606441)) (node (lf 12618104422856248573974) (lf 11006631972) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105067180253) (lf 7453367388276404027404) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 188431) (lf 102265520750650) (lf 14093713490) (lf 188431)) (node (lf 614467) (lf 7822257256844736544822) (lf 614467) (lf 614467)) (node (lf 12987084341976450695200) (lf 891820491177246788) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178761) (lf 115458653700116) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3490121) (lf 91266444820518) (lf 9597689991)) (node (lf 92919941079177) (lf 954846689523597328) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921925) (lf 9298276015816687157320) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234301610) (lf 7674584199774221926408) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 927837190347636870) (lf 3375481) (lf 1062952873400696880) (lf 927837190347636870)) (node (lf 4362477585) (lf 981901273039798288) (lf 4362477585) (lf 4362477585)) (node (lf 1728595) (lf 76972189679628) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 9003074032256896827400) (lf 8121147479) (lf 8121147479))) (node (node (lf 1261025489527685140) (lf 1134996726496591896) (lf 7453376426261984362564) (lf 1261025489527685140)) (node (lf 32439015923739) (lf 8265042157312772997160) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733439179) (lf 882810541734133802) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056879) (lf 115458116829196) (lf 1056879) (lf 1056879))) (node (node (lf 1564815) (lf 963875884313002048) (lf 1564815) (lf 1564815)) (node (lf 125907571875973) (lf 864793388137316410) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876163) (lf 909835982755938374) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 7231889378995314442276) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541666230281) (lf 3244369) (lf 134151559610406) (lf 22541666230281)) (node (lf 8633913991695749628042) (lf 837765192095219728) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59929625468997) (lf 1135026961187029068) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943791) (lf 7453250292487068925960) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570453523) (lf 3383707) (lf 990902974870536240) (lf 5570453523)) (node (lf 1466517) (lf 7084333434206809341976) (lf 1466517) (lf 1466517)) (node (lf 1744981) (lf 14966423564) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583272) (lf 738667311682322444) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1532059) (lf 1008898681950724136) (lf 129755526299716) (lf 1532059)) (node (lf 8389107771) (lf 9150548923247225389096) (lf 8389107771) (lf 8389107771)) (node (lf 68725718605909) (lf 107764957872176) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056383) (lf 8707601874500905631764) (lf 2056383) (lf 2056383))) (node (node (lf 303139) (lf 1008916274136809539) (lf 303139) (lf 303139)) (node (lf 127008023060679) (lf 7600959383852160712768) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 1062972121162809418) (lf 7047258181) (lf 7047258181)) (node (lf 3424553) (lf 1062939679261065252) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p31075 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13f227bc3c909ed08e61048238881b0f1420645538b62154a2a8c5b10aa1153e2d8854ea3e70e848f942f9841a0be213fc20b04fd103e1e2840e88170f142054407878a101a204c3c5081111661e3845888b70f1c22d44fb879213ea2a5c5b10a9515362d8854c8b9316b42e445738b5e15ca2b7c5af0add15b62d7856c8ae316bc2b845c78b5a171a2e2c5ad0b89172e2d685caa5970f14965529f8c26493a947c3c9251d49f6105927c8beb17d494f439383ea0e4a90ec5b12439481e0289206a5e319ec34952ef81f60bac92f811ca5db019c11e52eb82be4ba645a87df91ca1f7a973c2691fb14b968fa8438a5c7041c080927524a14b8601e83d6a5bf047496ed26b07ad1ffe47287fe913322ec44c482391ca208a96dc67b0d194b6635d83d7109a236296bc0fb25554b560fa83b6a5a71f6446c52d18c220faa967c6690cd617da966c06300de10e2965c06f0c5e103a964c20d0e3a1c5c17c52c781b2035401443d787760f5a962c0150bbe0872961c5a50f3616fa960d2c10a16141c7d852c19f7e144c8bc52bf8e36165c3ab44f9879213e27c3d06f0a263e1a95ec14b254d4aee103804525224ae62ec821c912b1e5c2d4901309c2227444f88ff11ea22c444a85bf036a14f2951c1f12545404e0bc871509c215627bcc71d06e13dd67bc90131eea141480b45c38b4a170a95bc04707d14ad633b86750bed4ace45a88e391ca238a958c063255f010c04c52ad88d2120c7ab52698c3249a2955c3bb007a046c93583d689f31abc27c52a987920f0c29952a78b621bbc1ff85509a4b349470b85091bb944568788fa70a12445227cc10d09f12c4e589807f15914a963cf9239251a17da951c5a50f3616fc91e91eea5430f1c32e85f6a53f179c00e823e86e70e841b9529d808a018c04c529b80a60faa94cc10709f54a5e00a801d01314a569469290a52740d4280901484e30be40148271030a0dd2948c063047d4a3e2d785b109e94a3631686290f190bae10282eaa5170a741538eeea06f0f2408384f89efb1c741b94f79a06e3de42808f7ca06f143c2849036a4731e7c91c5289879213e2943c61304394a1646687c3915e1f0a941c0cf05790dd61d08374a5030e8438e8374a4ff05fc0d6527d8cba02f413e42cb874a0b2a79dd27d1e363c3c1438f3a9e3747641418f1aa4fb3c3478e82911e5549ee2ff8640a4ef0b1c341c6830cfe17da1e9c3bb07a5173626d87a90b993da621e84390942103a7a9cf5322fa10748b14f538846105c8ca4f439ea649dc7a184691ed149de7a9927708ce3d1a93cc4230bfe0f5a93bc46d1ea73d547a9847f1e7d49d60a5854ea4e711bc2359182a4e300e4936526f838e07440b8526d8c0a0f62426c8af10991f6645787d8a4d7213c3edc8350fb549a6029821ca4cf178c2f28728a3eb18bc8fa52658f5a07ec1db439387261e8c1db43af8f260e5c0f88381075d498e3ca83aca4c30eec23a860507a9497e3e9881791da205a92ed25d0c16181c8c5525da036180c80e525b84a2092c7e752599fe2091c82c5257821a13f2192c39b064949563e08846a4770e5c91d525380660f52928c3c500d20374207524f80960872926c0b508ad492e41b880d91fe2032924cf73048e3e0a923c7190e2e17da10ec207043908f6104823ca48b02d422c51f5841247d2887d10f08d243e2258c5b301ba12c2921c0b508b5490638f84ef0add48fe2d281f12476170491ec83f117322ec45c523b83e20ec21b0c71502f20d8291cc6750f1948de2d6859b0b9148d62d783a10e4e1e32919c05107cd06c63658756835f06bc0e381b0a463144c917c0fb02390856300821487ef189402e83f6a45b021c3f687c191de1f02915c67b0d2148a60ff87eb0429489e38e878c8faf07fc10a47b790961edc3eb811ca44b1cbc35e52238f6e235c35e52218c1200f428983d8a43f142c07e811ca43b1bcc0aa854ea437047490cc7ef242f23443eb5215809a0f9a909c7e1117623a2908c6790d21483e32985f7004609f2905c67b0595028e0518299052e3932051ce3d053e3992050c0a3001a0282430c5ad0b991a561e388608d1f1a3c3b9869490c3197405e845882071c941b84101820604040f147f5a4161fd2258c68509610b261d282c890b316cc34284b48ff716cc25847bd8f7a1fea428c8af10b11ec64768860800f1ec44284001800e00043108228a41b2144905c8ed11911d6e3cf875a90df234c43752078786481a429c85310c548260a581e291171edc44548cb8c3e0fd23dac7b51195214e3da88528fef23bc3fb52078c2a14ac1f542c5874a0b12902c8ed0fe9480e0799201916e1f3646987cca3ff053c0a98028a3fb05440a68028828f051c0a28028876f0e7c1db51fb8e3606042b751f9819e0b6407851f78cce121e0628486a3eb01bc11f51f3870a07d41db51f1905223fc47851ef872e0eba8f6d1eb1e1a0a9484851eb85320a5c1408f1aa3d33bbc7ff82931fb1479e81e8ff9053e3bea8f2c1c903a206b28f1c1cb03a606b28f0c41508463b028efc7770ede05fc1b951dd898a131c25c8adca3b7019c03581e29c9f01341f54e3ba3b638ec01680311dc138ee8ed8e4f006e38ea8edc02f006a00ec71e51d9854e0a741488f0ca3af0a4414e82a31fb147568ea8f650902471a8eac48308fe3d828e9c1f10759) (ReplayFast.packedGroup 6 0x4ec63da88c0a5f3037497c53af8f6a211a9d6c1f70b8d4eae05e827aa75307dc2e653a7809a4b429bcc3a126f14e968ab8fab0a2644d29d1d27301314e8694592f6a73f011c1f2539d8fbe20ec1d8539b8c561032984c1f12611443e88790e6a7330ff4259539787f210ca738cecb1cbe0924738539581a203ba3d0d34907ad172e3d085caa7271ea4430539181664e3e33a827aa71b224c45885c28d531aa437a530d8f424c329c5c17b02fa00a299bc37b266d227e3e8887090eb227c43a538982fe4a02974c5c325d205929c3c79507024cda9c2cf271e3e119c790538384d242129c0c46b21dd4dfe375878ca6fb11049bdc67309314de6390837326ef1aa43c6537583ea4dce3d583b6a6e319cc15d536f8c824db63da87eca6d720fc45c85c2a6d34da4240846f21c94da6875846b21fd1c963928374a6cf1c4c1b153658ca609e278ac2971e2948262d89208a6c71e549af53618f561a4a9afd1ef26bb1ce49adc8d710714cde0f682df018a4cda42ec85d116d4d66095812100514d5e1348362a6ab0204078535383de02049a8c5c325d2058a9a7c04d07c919fe16282cb0cfe09f29a6c1630fbe1f2a9a5c7d726931fcc4275347901a1f1a2adc7150882156a9a2c3ad260a058a9a1c0d309354d0625b85c4a67f1c9c2b9533d8dc64cee0a1853ea6733be478a82811e454cde8f7930f01dd4cd61528f14a66705e438a8362a66305e42ad532f839607640b8532d80c608f2995c7930b0e199c94ad2950b814ca630883e2a64f04fc0b145cb83ee16742e5532583ee2182991c1810ae14c8604180f0a63f18bc206531d90be23e298dc1f3025e06a298cc1bd05160d8a98bc1890e4e15c298ac7810aa14c4e1b1826705914c4613482baa61f1f3c41f530d8b3a4c0a985c79b23dd4c263cd91ef260f48f42e048438f36210a982c7e1107d4c0e0fb85c8a60319b496d52ffa4e6027297ec8730f8d4bee33d82c8a5f31a1416442bd8ce60af2971c873093544569609114a54b222c42545598e22156294ac7392517235c4595283a40203c293cc13f02bd49de46188b0a40707bc26480c524061702939c05f00c2078a938c7b90fcd49b633c84b2a4c7005c04c525b8c124b6292cc3f90aa1494e06880f0a47f19e434952399fe2182480052318cf60b1a907c3a525c547e610492a484e3083413848958dbe22528e9c3a524ed404e10492949e370a6c78d4907a4b649622dfc7970b7d2416105920e92070e5c91f49018b4e404a47fc47124e523d6241927091e700cc93c47198e3248e21f5c3c707d523be151928a91db0e7494148e5872e498a46ec3bb24d9234e1dd925291971eac34848bb877a232a10ac1ff042922be01e923083631e740d843b1872e0ec215dc39d0575112e1df844a914b07b48fc45c18b4a17021f9c3bd07e50c9e1cd8326845708041154229840208a215ec39d05790ae61ce82b8888f0efc223432387360c8a176c20505d90ba610282e890870e5c8e943ad872e0eb21d5c39707550ea61cb83a887ab0eec1ea43d187760f421ecc3bb07b113961e084e487eb0ef41fa44e38782138a2adc5a70ab512662d584988fcb210c3f2484190862102419c8431065209e4218826900b210c40247d190861f420e2c8bb038921e645d887890bf22ec45247cf91761f3a41ac8bb10bd1f8645d87e0801720d400547f3906a1fca3e2c8350f89207641a881c8f7322bc3dc488d915e223243bc8d310ed2176469885c9027234c409480b91a6202a400c8d3100122464728890912f239444b48d791ea23ca44fc8f5113d21b647a886c905723d4415480991ea2022461c8ff11851eee47f87ba913b23fc44e489391fe224a439c8ff10e520a647f8828903f23fc40f48d191a2235a456c8d1115922ae46e88aa90ff237443f486591ba219243ec8ef10f922fe47688be8f5f23b43d7488591da22123b6c9030ed923f6483876c918f24143b648c592021db2461c8fd0ed9175e46185d6918323042eb48bf917e175a3f4c8c70bad1f9e46285d6838b1f9c0e247e58fd207123f1c7e503891eee3f181c480171eec00547b98f72002a3d9c7b300151ebe3d7800a8a4f014429392f286c70e641b1455d8b4e15722acc5a70ab114f62d4853c8a8316a42a0453b8b5214ea29fc5a90a7d125e2d58496893716ac24d4445877e1112224c3bf0891110e1df844289cf0f0427352f78b4a16fa2ddc5a50b7516f62d285bca5a30f0c96852c383e24b0a95dc25f25753de61d08f78a56f0f0c95b45cd8b5a173294ec25f25394a4610492909c9f0f0c727529b87864a6a93ac5b124e94a8610592a09efb0e847be529987924a6291dc79b247549361e3924ca4af1abc92b5243878e490a910c3bb244148de0fb923686c30e641b05245878e49121fbc3bd07ed48ce1e19232a42b0f0c90a52418b5e4902905c3a52415040e1d08102a3f7165c8fd42c7874a0b1a166c3a5059912d62d984b484ef082c13b427b841609ea13cc20b04f14bd61e38e4e87d30f0c1f443e787860f9a2b5c5af0ad50f961e183e4a5e70f0c1f543e387860f8a22ec3c708b9115e1e3845688ab0f1c22a44af8b6612ba256c5b3095912ce2d984b286670e8c19944f5879213d21bbc3a106ed0dc61d0837086df0e841b7423f841208fa11dc20904750906104824084fb082c13e44fd8792)) (q (ReplayFast.packedGroup 6 0x34f4716839f1b5a0eec01f8ca90fae1fc43f687c3109a1ed465c842311e6144c286863f28e60e8c1d2861d0c3e090468b8deb00ae361404380e1034233b265cd46f198932a61d183a50486095411c823b288a005c2ec85e307420e9413f8cb1051232ec1ca866c873f3534053839f1b9651cc6f2439f9a9a34f471683a3074a0e7c27f8ca9007e0f5c42787f30fae090c12a823b288a17642f18ccf0dae19b2654c0a71a9a376c30786d71952090c12a9445197932a66a69473014e36fc30f8cf107460e943eb8031197a19b40318dfa873f35340538d3d1c5a0e7c6b288cf0fe61f5c01f803b1bb6344ca2983191abe0a246d4439f87460e941cf824304aa08eca229483199e17642f28cbd19720c541aa86db195205643a580fb1996143c9554d659aca36b60538dca9acb353469e8e2d28e600fc3eb87f1109a0f5ca4d8def28a635946f08d1706320a246d64de18c1e14242878de11bd61a8ca48549b8c3e18faa4cc3a10746041417c5497a426057aa4ac6512489524e30794918e961b6a96bc51325ad522e01f948b0fad022602d8088a91f1a8c08385232511523612a948980625222a45c7ed289f1ed4a2747a18f421f5aa41c3a107460e9411c823b0032520a66accd5108d52266788214a90f187c6785229816609fa6f2c4151bc938b63c487770d1937ee2f18240999b197405e827e814f3534a3980a70bf2186430a8611074a0e8c2ec823b0486090403183a10bb6005c13f85dd00320be466680571c3e37941d083a504fe35b469e841d006238b4101861f077a48a410a87eb000e22fc45d864b0c8e122c22c8dfaa4531a6c6d04ccd999a32b41468cb08c83190446787f328f5029e0539228a90300341f3547f8fb20472a3cc64b088d48a63c48777198a011c1f387ef88621a4a053cd4d014e01c4a3c922904ba1fbc69e522987460e9411c8d03001a4bca3f7ce1f0fde347420882550c0251cc6f2861f28fe52023f7ce1f00e251e402892070a4e4bcc7168e1909fe14842fe8e070d320c446818d3d04860c343f74ca780224bca053c07128e60e841d183a5246648541f3800d001e004401580530472090412185e30bca09fc17c8ca71c3e379469e8d1d1ada36841de805b03fe180405380fb0f5e48a2a42c7890eee1a4aa41c5e505f151e60ed81cd02e20144a3c92f2a903233c31f547f805e090c3f9825d042a34f2a3ec88b10ad4dbe300936f04291fbe6d98031042a1cc491187eea8f700c410a547983b607349fb54778f3615e44814d038eee0e8c3c2839f06aa1b44384411b81f6046a678c7ed19ab1ed431f4ca787420e9413f8d0319da329c66a8cf1083a016c22c821509161fac00388baa8eb22343f84cf19a06334c6768ce119e2329c66a8cd9077a081407d805b015a08543dc87f0a7c34f848ee8c4b097a2b1a3bfc77f03aa147c292856ea8e70e8c1d294718c5e01bc120546f84c25112a36c5e328d7005c12054698ca2490aa33c42d256d519624e869487e7187c1f954638abe490aa30c0650819517e056864b0891517630a85251c9d516e1d083a328b3043435782f8a8af011c1f3545585a20b7c548545187420e94a28545387420e949b248d191a21f5aa28c0b304ed046e08d92190429513e20a861f24f5513634e80ff09c9234635d88d10fdd512e02392f2a8931a8c94c5447a40250a2a22c3a3074a018c11c539389b24e4aa21c3990e26230aa20c81f106d4dde1058209058d1ab63569376a87f132c54b543d8e261ce2a1dc615242950e63308690a6f7034c9bd5437829605c2a1ac7710f021a32a19c6df027e14fa9e9c1ef01a24f4c2e153cb8f264f2a987d30f076150c63788332a85f1e4c2bd85c0a33715e422084bb233550b63cd9428a85707bc2619394a85307bc26585c2a84f04fc36f853c905b208c416542585c61acc18e5423a2463b6c1289042a84315ec63e541f8e264a52413c5c32836209c45e541d85e60dcaa0dc13d0dc20c9a8ead1d5054a0a7c7fe51d59e520a6477f4f43a3ea12d247fcf4311fe47548b651e7a3ce506c15282991e49506e88d82971ec950660aa8552a82f1c4494a541583d6058aa09c6df0df9504609e9404821705ec0d34109821604240f1540f8e264caaa06d1a91eca11ac8bf540b853e4102a04c4e90a95501e09c81a6a73f10c49cf54058f2e4d460f59350a80705fc1c481a6a80307dc2cd85c6a7ff1e54388858126bd4ff61d0817f03c54e6606d867927314fee0bf8374a7f31dbc34953f7825e05c29fac68501ba12ca9f9cfef1e3a0a2c84253f1885a09929e0c14327814fbe1bd93ed84d24cca985c26906f61c540bc930b06c620ac41c53eb81664fa6329827aa497492c15d5389871a4e229f3c1f126154f9638a9330900f09a41bd82ab100e202c406883d05761d7c8f753e3a7c22b5c2658c42a7c312ec26484c5158149fe2ce81f724fd08ce06c823305954f7e274854ea7bb016411553c58d0a4f129edc1d906654f6632d827c837706ec1b153d78e221ce29eac04301354f4e24c93d190ee22da9e7c58503d64f2a9e6c1550aa14f2e97b928b0e6d4a563c99294a7934b1c16553c787920f1c2b653c581ba0b2a9e1c17f03554f063718324a77f12c493e92f8a76f4edc0b153bd8ede1dcc9ddc5712773074c3fd53b78fbe1f8a9dac0590c4249c29d9c1d30ae1) (ReplayFast.packedGroup 6 0x21144428d7f0612369a695c5230a5613fc7118d9d063634cc6a28d3b1a6e17fc01c94550aae21144428d7f061234aa6cece2309fe14ac29180370c020a84a5b8dab1b7236c46d7855728aa21144428d7f06123672a5bc60f0e9a37aa3dbc7b707a552d62d785b3249952cea2e81cf03ae481c0d354b18e9e1682a57c05d0c4a0fd2a56c69925a6487a959d2b30e0152ae09f81eb0f264bac97b54a98efa1dd42d685af0b4206943aa54a78a3e4c7aa52c5b10b665292911d223109519062ec8640a94b019421684088a531d2c2d685af0a521682a51c6110a4d528623583d8a93f10c4a2b549d8a42342aa4cc5b10b5e16cc22b8455003e17ac27e445d8b5e16cc05e865d08b952461ca8754a90716bc2d9845708aa003c2ed92f2a8f71d7c2e0546f91c61c02a36c5b10b5e495aa2ac48107b14b4e96986bca83304e40d553dd8dae1df43ba9385872a1d5a9b8c0d326e131e62d885af18ea15ec63c4117a4d6045a9b4c0d30ce6492a9afd35b0e6d4d26211841d1b9e37a42048407001a17641f34d0b8b6216bc9854cf989fe144c2848d0b19f24c7e351928ea617041c27b52b987ae49fe42787db115d495e1e49256a4f7211c3da949aa4bf16bc2d9922f8ca21152914c0650811489e3c9873aa44b1b7c09f8799076220ec3ef889711c6058c29f841d0e01486e393818906e947563ca871126bd472e9b493849dc301bc98f4e538b4a161435c85bf25661bf271cc38b1ef9387e3cf92269bab497c1764d5784ae18fa2ebcdd50516175c1508e1f008e003c741827d06ca3aa22ebce390bae182c6ab8e1f0d320f84023800f054a0a2c7294e9d86ae09f2729c4ff1d3a3a0c13e835705da205c46a86bd0e5619b476a4e4980ba08a2723c329048138e6028804701fa394a70fcdd5054a011c14582971d2e011c3298e76889302a423784489c330a2c7444e11910a1f4a6abcd571c2137ee26f85751bf5384602380511ca537963a88dea9aaf355c2eb8de51ba9381e38d856a9bf715ac2ab846f18dd37be2ab8c6e9bcb142c34c80fd07c2011c015860b1bca487c3e987d9110a236427386bd05161cac33686530ca23a142ab8e7e9bd7194c3364de58c16142c07e802b243e1a641f083e30fa61f6444288d909ce1af42aa872b275216826f0c6ef0bed376e32884589aaf011c6ab8dd5808e014c7304dbf84f6178c11e4da98cba116a2ebc0471dad0f86026804700a6014430a861107be0f842eb86630a163d9c331850b1b5240fa6d6c257200136a633182a50a16473a6b2c5a119cf06042b947f784aa51ea2ebcce30bae198e3318eeb1dc20a6477146639f8a0a947bd45d78bb617e42ec802b001e00343fb8ce71cc21a6407e83c103fe355c726866309ca139c29c8555081a116c7238e490c3e19142eb9217243d198e0ff888f111622143f988d5042a1af435d86350cc6175a6abc2a51da9339e2fc8d5719ce176c2ec8d649b43187c20e805b07e9333e6658ccf11b135966b2888f0fb6487a6b2c69901fa139427385390aaa103422d903d204e4084238841d1875355e77d8ce784aa339a68ec329047d341631093dc8fef3d9c68291ce8f671fdc3d94d05854a40fa671d1d52395338636a875499bb1bcca0c4cd9880e103c032843c99a70e3493f4bbf8fee1fb25c7c55f25310c0e69e8303171e372c5df8cd319b2338a669cdb3007e18346b287f10fb2368468e84ff245d2efe69e8b8f09fe0c0c6ab8ce119a62efc07d80a719ba34126abcb8f061e069429b4b8f971e372a687c60b0d361f5c17588170fd53426137826d0449341601d860b17292e3e6828d3d06062e3c67d4bbf861e3422112c201044a089c9384b8f971e2efc2878d1c977f069470c4b8fa8a22e3c68794511aae03ec306803f014e486c3eb82451aa52e3e5c78da0972b486c3eb4b8f977e2e3c18782811b312e3e07d860d007e0eec053820107420e9434d8da90fae2e3c112822704422e54136826f24e136a63f88d118fb222ba5dfc2811a212e3e1d083a3074a2efc1348b8e9b2f1d346cb4d7f81fe1a742734d059b6635fc67d4cd985120a8c66c94531a0935fe6bf8d3c9b2f183c6c2c6510cd935fe14494511ad9359605387d7048a0a24a288d529abf1bf41d88d4d908223aa6a3c799076134c62ed85eb0db5345e2ab84e686070c0c17e8d3c9a270a0c6c74cc1a8aa2e92181c3030c1a372a181cdcb060633046894cdd848a3372689d45b014e34747088d131a2e09146cb4d17807e339a689c3011c7133c600f8011018d33b63a8866c99cf1f5c3f88ccf8fb2487a665c50b0d324892181ccfb060652642f58ccb1ada0a246d94ccb87420e949144cc185fe3302662c5070d75330668e8cc1007e029c124821528b6381c3f887d901fa142408e4cc199ce38b46608d5f050235fa660c3a1074a194c91444498aae112265ec087250a18fa429c2d12615111e429844699731f5c9a483d4995b00fc0198cac995300345f3c017018d029e6a680a704ba0e8c1d28239001a0e8c1d292b9047519062f1866c873f0e841d183a504f251b413b40a7814e0e7c32086010bfe34c2320cdd50c1a351a1cfce1f1a7a38b41cf8d4d014e19023e1c35917cd190637b947307460e94a378349047618743e18dbf197a095420e86408f8751cc01f8ca90fae522c3f68cc10f6a108c93d439f9a9a))) (q (q (ReplayFast.packedGroup 6 0x156e0bc855a8b7f16942df54af8c1a52ba682c24f1a0923ce1dd88f2a89304446be45238a4651229ccc4d7273147ee2d791faa95f00fc1ea509d852a0a0484e54a988324082a53c2cf122952960bf83769ab3142c6ac4b6596ca130c5b6549d8abe116a33fc67f04ed4f3637993cca7ef16549fb43258dc20c92a41c5912759515605980af05914f462e093d109354fde27493b1830215ba9d7c1f327ed4e363c0877b0d624ad29b6c06d081147760e881c903514586313840a9d9701a40f14ec3a3ba3b0c56a84c118cd3b0e26584bf15992f565ea84c117a13afe06884c3092d3ade75b8ebf01c6039c7924ebf9c9603947494eb7a2123b240708f589d673acc75b8ecb083a3b0a75bceb31d7e3adc20c8eba9d674584759534b84c602828b0cecb22c23b0a759cebf1d654586765842522c14c7e19d834904753b0e76191769d971084765518f882a107c80f463581f618d28b2c62104513b2e2118417231d3b0e212841b22c93afe7618ecb082a3afa761c41f08263b0a989c2ff05f606aa970c1e902bd22ae10483c50c5e491a444c8ab11114b662d285a919294ade5de80cf15dd4a6e33b8240a4f319f42fb4e9d8ef61fea481c79b120538de059827c9c1f1dcc3bd87529ba71e74384417382e6074c9894daf8f2e504a6acc03b2959355e700845d1af134ee34d82ea9a2f1e5c0f5938d284d1f0620a92e08153073c0eb87c1015233fc0d18111089206a2668c57b164502a63e0804d0c2a4bcc05486010bab0c4c6a040a98f8218546a2945d1c3a52d46fa94a71c16155c0548e05293e3324a1d84110baa23344828d571b2502a62d785b3015117563e094a71c1614ac69080fd09fe517470e94b51bea155c30a8d450b5e16cc4468cc30baa334470280a9891a02a2668c04d077a527c664805b005e1ee405280c6998703f468b47c18f82374a653d24d1be92e5635184fc8f83373c0448d451b5e17fc01e83d7108e1ed4482863f062635041298d928c6b00ec5ca425f8c0218fa089c25f013902a62308c64811302240548dcf0a2638c2054c0a909fe3562054c0890a12373a044c4ff0112177430a8619251e02a46a4850b1a7502a604484ff0bba4a3c30a8e0f0c2252a467f82a51c5102263c3808909fe4adc2188775008e4b44345408989fe35142d885af1d3a49e47278089194e13da044c0891986142c2248cd08113044471d84ff2906350402d841d077a180412a80a901121f043f686348153095430081ff02261f5c3f587af1bea02a467f4e0fa53638dc2858e0ea53714442828e16a4f313fc93c931f1c3a144471852799c3a14147054e9d89fe4a6a468c817040a22fc17686431d3918de30082531b724db43eb463584aa1f5a2e7c5cf0ba618dc96c83d70c6a4d2a31bc5cf0ba618cc31b88d08fab1f043ea4e3584c24a4270ad2050f7d37fe2f585dd0cd91e8601f87a09bf702cc13d4df984a6095465b4df18b6216cc9144dd98a02119c6f74dd3862a34826dec611242936e630082530c7d36c69d8863e9b5f10546e74dab9192001c1fb4d7d862234826adc139274d35563c387750d2534be28d931e920b188430f8d448a534ebc1ea41a383460c5e92f83048347068c14b8d92860b1e1c3ba868c842b186494d41a39b5638a429486b3042a34846c583051a520a6c0d18d2e860b1df40eb8783009e0c5c309821d060a0dcc35889051ab60a6c1478d549ab735f41428d5a920b1e1c0f0865304f2241411882ca9b371234a5745299a4208543c387750d1a14a46cd829b1b5e068c18d8d2e9b5f352418b8dbc9b571e1c3ba86610d19219e43388469b4f188402c824f045136762ff8d9c9b43194c13e4d9d87aa107c7024d8b8a3a342a6bac64b117d34ae0f8879b076248f49614c7d882a0f5a224c5ad0b5e1494a5894b2842b34842248e1d042a37d4695949d0eea1e0c384846f0b5e382c2ab8c7c9a57387422482151bea11bca4e8e230b6216bc6958e310df6382c2ab8d751b3a362c63a8da10b85362e2d785b318ca123425f8de91b1630fa6d0c5af1b3a22d43ef812f24f22c726cec1eb025e2c726c5c5af294a10ac6648e0501c62b4a6bac5ad0b5e31ea695ce310efa382c2818dfa842b373c2248e1d1c4617fc01c8d2b28aa211442780070fe635d41888d41049208526bace230b6216cc6a892cb1aea10e46bfc16d04c24ac26bacd451aa237d404f8cc91b4212346b5ce051acf16b42d984dc9a8b16c42d98d51259637a204fc04302da0984031809e9a57143471848f580a24b42224c4491a42481c70e88f50efa34ac6a28d59a63e382a6a2c5011bf534ae237931f01821df42d681cf03ae16bc6e485571bf631ec2c28c7f035a1d346ec831b054a34ca47ad31f018237c46fc8dc5090214046d58dff0b5a073c0eb85af18de31c42bd8c730e9a06b2224c4491a41219e3da863c8893387471184ff0a56148c47a8d2b1bea192c2248dc90aae219a224c64b08de17fc01c83d9108a1ec4224831b1a760a046c54d2b9ac6359c6b58d750bfe00e42ab94a1108a22146bf83091ab123d6291852b09fe34ac6ce88f51b9237146e985570c8a219e2248867111635fc1848d9e91eb23d4152831b1a8923d61dd88f5108a1ec46d38df49b570a9418d8d369b4f191422482a5063634ea6cece231bfe38d470a8dd908d6155c2ff803907b2) (ReplayFast.packedGroup 6 0x531c9cf94c31de547aea8380a2a31f1a3c33d85db0bb201c413294e92a0a37ec671841d2a3942c633d8bb3174a55ec91387730f2242c40f482d107022a141d686671072235c39d9237151142c6ab78bb3244e2e949d4867915622abc5568667097242c410c90a7aade19ec2ed90a7231e531c13d94c31dd9463e0518e651bf642ee1408e88a16355bc5d98ba5155e19e45588aad097219ec2ed85d90c26184434391eb109a531c8c7827b050242c485d51eb9d66539c13250a780e21a3c33d85db0bb20994a7494e305020a5c8538dfb2a751cee3c886b90e752e96ab79227176619ec2ed877b0ee60b7c1698aff04320d245d29585174e19ac36a816507161d4c0d282791ddb47ac77655858cf62e640628679173612f406881e70cde1e0433393a9172e020407587cb0f8e1f2444b887310da14fc24d8499173e0fb42208ba12af250245ce55798b1253561e68488a9a71b4ca695227976619ecabc957f0cf62eccabc957b0cf207ac91382d1150a55d4a6a837907022a4c3358164a44f19ec5d995792af607acab786790bb61dec3b98aaf2b0208641a48abb2ae222cc46b95850d1e1374aa28ab3244e2af436a81652a221d4a913c5830cce1ae49138379052a0a0ca5c8dfb1fd156165d98679156219ec54080d30cde55ec0f5956f06922aecab888b110e6126c1f688b310da08642ed86610c2219ac3438abd0b0e10cc556918f1d660a0414b94c7091209ec20a90baab0707ac72986b90ec64f3aac0cab109762abaabfcab92afb0b44547557b94ae0b4452c5579976655bc33c867b05be0b4c57f8ba31736079c06884c304320d245d287972ae222dc3e68b99018a03ac0388265066e087c4138b8caaef165c991554baa961bf2abaca8709762a3aa4bd4970df955ce1b2827897670d04ab74bb197622ecc25e8bb49763130c2648bb0aae31e5c2e141fb83f61732ab7c67b2adb558cab4d56914c655ae16d82cf1501298eab48a6305a229a2ab4c2dd05be0b4c594556795060b3c53550a7a182184434390bb0846429aab2c1550665558e1c79374aac312eca074b658b6a13245b253a1a742489a29ec1430a79557e0b6843caabb01c4132555b8f26161497b5559852a0a6c77d518fa31e40baaabc44122d93ece7d88fb3082a3f0a858d18f050242c420a90a6a31f463c808453f827e14faaaac2ef1c713aee80c82511d75554e09e8324aaa30b8c192554f8ae215ac0c19288a60f1e6c9838842aa9b1e5c413550ba9c20a04a85453f87de1b7c29f554b91ae2382413c1eb104d47862ce93849ea73d4c8f0554991ca4d6c9eb55479cbe4044211902e9c933924a4d473b8b121ceaaa2c3db0db2186aaa1c33704813b1eaa18ec708d63932aa1c4691d89484e0b192130df9392646492051c91550671f8f13083a3c62a9fc03f0fad54f600c809aaa773dac726841d1e9954de26587972a6d54e60f39416aa6f07bc2e19535a40203aa724c6251c91383e0d28e0eaa67207c1935531879a45faa97c10909f554b627091c299c312dc43041658ef61dcc670416182ca06d40b0552b90460c92a94c40b01b20b12a8dc0412a360104a6482c4aa4f1e649a2552580d608faa91d0431cca108c80d550b9ea63a0a776ceed2a1552a681694a92075548605a80c6a9df011c04d4f01a0363c04235902a9de75474671841529de0a7c779551f83d6505aa8ecef5053e408aa8dc0d5018d54663cb92b2aa2f138468b5515883a3bd2820c18906ed403e807902b2036119c820551380de08f272ace55049a398aa75c06b29d554460d291e6aa1f40f41438fe4aa1b06949815505aa0a538c1438fe7083a3f82a85cfe9050a3c02a84c0c729b70354a6d47f58c42369c3fa863eaa0f37eca82ce652a070a1c72b4eed853e0a1c77654418f3207a4a2054d38ef61dcca6951cfa39e11a48c055018dc2394a8f0ced323c23ae2a7fc3ad28df51bc41d54fd81ca3beaa7dd03b049a3f4aa7cc06300c20ccaa7bc365066553d63cb81eb0b8553ce966823ea9e312eca6e54efa086408c20a901aa9db1fe442883f6a9d70cbc11f54e98942539e037840aa9cb07e443054e3a086537c73254c7801e531aa70ce61202a105c8105441a83651041d6485d90ba170a9a2c1e92689537e20e9022a9bb07a4a6a54db81660b12975d2eb0b8553660f894d4a9af4b0c91e8842a9ab1e6c9b58842a50b4a1404354d38b321d4aa68c10909f946b62c084412359533e3b987810e114ace95985c2a02f1b84380500fa99e405c236900ea99f11a423f9028a4ab00cc043925511a553360bf8372a997532c80784711de5532e24184691ded532605980c6a9671b8440f94b2a98f005c04d54c5a31646cc2358f6c9c2b00cc21180591b4e385404354c38082031aa60cb5706fe2ce2426c06508150006310841f0c7e23244669205109a00041ea54bf86ae205c17654bd8d3603ec17654bb99aa0f52a5cd4b9053a0a6c78054b99de20a7c80654b781f634eaa5ac8c32967237c37e54b182f6043aa56c50b29594ba60f592e8900f0b4440353f98ef64fe22e7c03f0b9d394e3c88e52999f180c66754178af6505a08dc03b02354f4e26193d2a91717fca4553cf8f264f3a9a9c4cb26a5404ea229012a94f0b4ca5354a180761f5a70fc0392941330e2828cc28f8317fc3e043a18742387a9bec0d326f9)) (q (ReplayFast.packedGroup 6 0x10548865091a3ae42441448ffeab8f421414990dea3b30a3c8ec9090ab8b421486f828d1fdd570e3bd87730eaa05943629278ab8309a4788437587160dd2adfc10909ed56f61349370ab773c947fc828b21191ac63bd87810d6156e637083229a1f03ec68755b7a22e43a487e8dd9222556d620c841f21c54dae9b5923aab6707c4ad8c79b0b8648f49f34d5f8f321b846af41859ef206147be55ad97d2315c9f78bacab4356842398461226156868a3845f226d566e1e283c30871565e0868532ab030be418e53cb8d7216149e5422b80ba08aaabfc139035d55ee362831caae3164499151ad8f3246b25dac0d1019e2ed2ab3c4db0b8954c619782649a9b3534a09552b83de55c2a87c097275d53fe46b8732a9a754d42e05491821a13ea9e7d3e11d862afa95fc0410135489e0f7879709964aca8f0c7812b2e49e28dbc1070a5946d63bd878129a546b63c88c3490bb217421351958f320eb28c6c627081d42fe9028d049d831e64a7f441ba17e106c21284191d81106e769841b232942fe764918d083a46e285dc0fb0f5d42d685f82b120f142768a9913508463aa2820cec922ea108c8dc50078c4e101a7b4c5330b412e868cc9175236a37648db4b9f9ed2189c21c4b658d724612579c0b1015e078a543cb6515e629ba075c67b150e03ac5cdc3432ad12bfe028852125e52bce25d8a6c9527003400780de951f29dc25f8a6e951b01a42054a8bab620b4cab34a89a1763992543c34701d50d861718360897312e49138c0d097e2ff225ccc1d182a12e46034a5793d2275425d89d89237108c72547c9a13a401c1418fe28a7f082c10689e3208226e224dc7910b0e4bda167c71306fe4f3a075c49b01d60b4c1678a550cf60d040a9449b8cf603ac52b815305ba0d045794153aaf60b4c16f8afe81d719ec5d0956314c6330407582d305a2054c55c8923124e4ad455e86790cea1dec557866d0cce568c556849b15660f8ca98449b955e2ac4ac7859b156e11548d6415394c60b4c1688923124e4ad433c877b03d62af45588aaf2b02199cab888b1116621cc46b937d156e563cad6873b156503ae33a86770cf23304531877b0f0203ac48d8a8112322a4c95a838109362a3c54081e9152647ac41c88d71076225c1c08a870cda2a14ad186672a1e1cec29f8a8902a62a2a24dd58329ae2a242bd958f151903ae33a86770cf23304531878105be26244c592b509362e8c5cd80d1174e079c5cc866d097a199c06295a3172e020407587cb0f92225c436853f2af22e7c0a98b9c89373304337867905be2e6c26180d1174e1e44ad288b110e6126c45b87cd116621b40f383ed0cf20b7c5cd84c301a22e9c5cc85870cce031424480eb0796105c03884392a1d2e8633d8a630ef619bcab18679198242d495f82df17364784a73879727a62e6421f84412aee2e828f0c98913164ad43bd877323c14afe85a867b2ac6330433c8a63150e246c5408919256a4afcabf952b14fe0deca788a84a57f1e640f4891912364ad433c8a870ef61dcc362952b14fe2a141bd83ad107e20dc42f88292b362a342c795a10ea542d633d956314c61dec3b982d305a2248c49392b5216a2ae48f0c6c523c142d653182d105a6248c49392b50cf22ac43c087890f0e1c643b986c52a562a8cad78269072a524495f8687155e560455b8455088242d2660ccc105a60b4455d55b195060b74595532b89764caa7bfcf71050e3dfaad7c65704f14eae32b93aa9133226441f55ad86fe533455155ab818e3bb27cac29905023e52a66c38905ea5332ac7c5952b1d1ac636286b08fc30c94412881f11721f8446f85bf02be144437e4cd999b210caad4c3452ad14f462c393d0a9d3189ca7455a78e9619b2ad2c1ef0986170aad1c4db0d1d568634385c4aa570e2c33a877b05ea54aaa4bc13d0dc2525a9c2c6c32709567e0e4854eab3711040bc871506c2157426f82e3271954aeacd8371030b061413d47e3aa561f8aacec1c7076d566e33a877b06e60dd410682f504f6008c95a4e5383d6394aaccc17f07120bbc1b954918ef61dcca48559787f2562293cc68124f156563598532ab270bd41b955918f221ae437e558f89de4ec2ac6c17f1c71054e275854f0a96054c20554fb87920f142a5507b841a0f2435785f685ef0bdc1b94d17881e01b4199475d827e345ca09850b25d51c0ea7d8253048a41ea37fc7030eba1bfaac5c6df0e015626275854aab0f07e42e6556b972e0b4c5565505879a0fbc8b154e7aafe0b4c5d14ba58f26539a531ca630cf6541416e956a94c754145d2867b068e298aac2c181035155be1be87130d721cdaa8ec0df03c5543e5cb82df1505541e0a593aeaa0b0d0c5d254e78b0e16eaa71c0b704f521d62ad887526f9534e2b981d10aa53f567ea950ea68b04fc9a2539f87025362913c4bb098a2ffa8f5c38111c9463e3078708a16342c416d82cf172d42c659582d1168d429ea828fd585020a648604e7384a6091473944298c7610a2779c25120752ece12b824b04a23f525d2cef30cf62e94ab78bb305a20d245484bb39de62e94ab78bb306922aea779cba52ade489c33d90b1214e0b44549866b0d1e534c26d8ef31505429e8588ba52ade489c5d98abd0cd61a3ca6984db155a3bce10c92272ade1a3c26d84b70cf219ec2ed85d9214e0a648c791eb109a) (q (ReplayFast.packedGroup 6 0x38bcb448cfd0aea176c2e7847508be384a2e7c5ab0b4a5a342fc85ab0b4a173c42483d08b9f16ac2d284cd0bba176c2fc85ab0b4e21ec43e87b1108e0f5400184450b9d070e7108e2f2d125a540e145cf971e34620e1d4af08be17e401f92a50bb633f40d08d19007e16ac0dc81c10386169428983d70b9e213c42386370fb61fcc43e96910fee13549a680e8ad2b5a2423b94aead2711d42664d199a32518c68d56918a260012b47c51d25312e3e27f850d1c3638245c78df2ad1b212491056878b4e1694b43568b88ea52ba952c50707ae4a942714e139c66341c6fe94631c25138e2d385a90d32138ab44cdcd1113107c710458b8b4e16a434c85030b162224271458b8b4e169439685030b155a1e396858aad0b11d471356838ca25272b3dc5a90b4a12dc9d68a3f2cf55a0630c83e68c8b02bc05a87fa888716ac2d3864508850fce2d585a907e559fe61c8c410f524842b3ec5ab0b4a221c43e84ccacf74e6401454af8b561694a57530781ce573a175c69d05d51f8e0f8930681ef03e407b80fb0fc5044e022806302254f3e9e793e11882130c61c5679ab5e33343fd564f85be593a6d4c0bd1b5157e603795f8acef0e543ad5675839612cab39c0130042031a8edd1db048159c62f685df0cd959be7a08f4b082a3d8aafcc62f08151c0e38195f8acd31eac33d92db24ca0cd41a0839107061904b338da12cd159b63778550acd70f2427692c6a7b30da49ec56598cf6482cb2c82c6acd30b1c16480d9047d599e00b80d5047e482ab2ec6952cba1162b32c6ab0d4e1e32b31c6eb0f1a1aac2a956618c220f9ab2fcddb0d2a597606a82c8acb71464994565981aa09f2a57d4af1093212426651f1a3e20d8ab2bcb0d157e01fc5ac484990fe2122b2ac6a10d3e1e32b29c1ed1a9b1e646a683b0aca31c442bf8732ac9f07b41c091eea6430b840f684c1264159360938137258d592e0928135258d2fd60f682df06f647ba15ecc9706fa2fd2069c0d3057923b6339822111d9483641d883f112e22e4a1995a52936483445d56498dce1b942fb564183da5902b23c6e90e1159161fc925903b212cab21c1ed00fe0b84b20d30f01e158fe26c86792c7b1ea4349530580fe0b84a0a9305247558ee1fc843aac7312dc3494dd38d96374ab1bc44f096958d6010845a8e331e7c38c878d0e36490ab19c6bf1ba558c60d480c1060558be2a2806d081958b630488af0d364b4ab15c38927f558a67499627a232108c8745007880e401cb12c62b0f19588e93781a8ac4318441f4561f9dc20b2c3429006ac3b4ddc01492c700c60b2ab0dd27d05992e5629b8b950a5d58660f691eea4334c3c07747d780761f5c90c8114a24317945464fa19f4e43ac89085131f41585e04e805f00ca12cab0ac6f50f19584e032809ca8df51bc1d856118cb21152b07c77b0ede1a32b06c76f0ef21c229b5c1f126d5582e9b8937b10f220529c1c37b270502a60548e22823f1e9c43041198f4a1a4a002c11f000a0462b04c05b0bf6095c30f841d197944068768f2908d644026acc60b1ab1332e3018cca999f00d4667485383e2214a44ac577112957b630695ecab931984ae451ad8f2e46b21bac71d06e956263759588a68719cc9a1558f8e3e563aa66c721299955de38d9576aa2718bca89527b883a49ea5cfd59b173d18a6314867b26594cd625091609ec345ec7b0846b234d42f60229286a06311cc23090e49ebb4cd485e8f5d051640c2b03c2491971581632a8454aba3410cae88f6aac07454c1269066ac0301948b055ff82d2078aafecf59233211ac8ba55fba2a6419c1249008abf33fe488c824920b957de3089456a1e31dec3c0855303a215ba65cc60d007e32e2840d08121b93e9e8788fa70a1a3e6a878c5110a1e43c2840cfef0492415a76dd0811db542f699a90bcabeb0bf419955df8c5208ea5d9cbb32bbd57ce28c8214a66b57cc1469334abe73be41498fe2aba72d1c4818b5ea3db180420e805b245947a68f691e8a8f3508c74b82551ffd3f5e7eb95d2a10347b47f282931df53f5e14982a51cad3b6e8608f65051640f273ace752102410c1238eda9ceb3f5c73282491ce93f5e12a8fd6a44b07a49125271815a51e2739cf3520120a2c84f4e5580ba49c270ac2b11c292ece5d98e731ca957c630490449faf3f5c1279042abdf0ca418e55ed8c0a17fc82146078c02181c3069186a0e7117c83955eb8c5208f2af4c62126df09249b75239a472182c30690f09c2b093c70a55cf848e573aaf3d08d051a446aaf2d0e9223a144c7cf55e3863a0bbc1aa55e1abc23ab472d82491cd95786af0900b049e3f32af0c24704aa41a2aefce9320ba091c7fc55dda1ea43a420b8e92abb743d4749841d22315736ae68e91221a108c87355d99d26575e7fc825522311b5636a95d682cb1dec3b9875502ca575e36292b49fa30d5417d95649ce33f4473850778d9a374a7e8d077049e09547e85077a05e091c83b55d5abaa3ab474f841f1d495756aea8425084644caaead13908424532ae9ce3f051a38f2ae8c28b218d38667268e191cc9573e02c922ca3db0a348f655cd9d261084874522d806248b43eb5491807a144c92d46af8d5e5242ae5c6070fad5726302925cab8b43d487484152231424684895c4ab6b118c23a90e4a3af475cada90ed082643da8ebd0e721e6) (ReplayFast.packedGroup 6 0x12ca432c7a910b712dc992411f823e1ba4acf4857a6ba0eb242ad6350bed000e0018e208e331c6462b47b187c637323d3c5a70b4a16ac33c8c888e4716942d3871995d61af62638c7a8c6f12b425787810baf07642a944cf899e31522e7c71b0ae5162e25684af0ef64eca293c56b0ada1dec9dc44e383124cfa26ac9fd1276131c50a44cf898e31da266cdc308e637da225c45f08c23742222d1b50959110e38f87230bed0ff633c87fa87e716a42d28c7718aa131c57443eb8b4618ac651878c83871e042528552820f11e423e92f3009a3402001ce2f0006041c0e185ab0b4a12dc1fe84d50886133c2228e1b07d60fcc42a887f099a11f42258dcc87d737046ef851907d60f8c023843a888b13542d585a508f2133443d8007088a379a267c3fd09aa38bc00181071b9a138c2678e1a89ab10646f343fd9c5e000c08383fd1b9a135470d84e388f2162c70444d587fa070c2678411084a384a267c003038638bc2d585a51c12149c68f850b09c6221c442887d11aa1334665847d1b6a069467e43fd9c5e000c08381c31b9a0ff423c847d1c36112e26a8cfc87fb112c7178003020e37340e183fd19fa133c70d84d58a32393a267ce2f0006041c6e6804d038616ac2d284cf115221f426684d388220f9a1fec44b1c5e000c0838dcd038616ac2d283fd198e519c27f85191c365a1c454887d0b9e134a1fece2f0006041c6e681c3084a220c1fe84431a7e22046f98053115a133c70d851907d5133e3d89686889738bc00181071b9a070c57f41078bfa107c23a8b8f295e110c43d887d000e211c222922107a249844698507005600e467e8df3078e02d469f8de71a3e331c7048207020e0194014444588320fca1fec5ab0b4a10942224003a69a000c71384cf07fa4e9c67e43fd9c5e070c1fe85270a3213fc35e8cfd1a3e382490a84e3085a223c66387db005e487a1fec4ff0786070c71784b707fa011ca2b842d1c3633f46f383f310ae2154445886509c6382426a93f527d635bc2258df328d202d427884e92cf5135625b84d508c252546f944d58b56169c3d38c6487fb0f0c0e18e2f0b52169425b8e1b19fa331c026921508761354290863708c237cca3480b51bb613c427483fd0052500451f44d589fe14c470484e3111e1fcc18887f71a7d133e9a680031c4e070c71785ab0b4a12dc38c85d700a608541f384ff0876135470d8cc708f6216c0718521099e382468c887a89ab085427f8e2f0a323824271888710fa13546c847198786070c717804728ae4bcc21684ff0e32236470d85190d7b379c35e8e0891b3070c2d585a70b52169425b857508f614c43d38a1118ca31d463d91e12cea171a3d3c5ab0b52169427784e9141a31dc63185c724f259d238cc1c3008e4bcc27f8e2f0a4e1c622ebd34d0006389c0e18e2f0bae149c47a84ff0e33148470d847b2cfa138c70445d7a69a000c71385d71c5e216c3d384ff198e386c69f85190fee1c6470447a7a69a000c71385d710b6070c97993290f4e11940078cc701c623646ed8df291b3386c2d485a507f22ba42d385a90b222b9a3d3ce2f0b4e16a42d287a718ee31d42c88e1a8f4f16ac2d385a507f2319c6308c651c36163c63586b90f4e31a242dc3c3038638bc2d585a9096e15d423d863726521ec4636963b18c11ec62888d1e8c6f16ac2d385a90b4a14c431b87b1141a31dc6318c750b8a0fec27793bd109319442fb47b18b56169c1fc84e918c918de2d385a90c6d175e0e18e2f0b4e16a425b843b07ce0f8c919800f09fe175c3d8857508f618dc29845d78bae138c4478d731a7d1ec606085a70b5216943d88c3d188230fc274858d1c191ec63d8884907e60a5c42d87f30fee32d2424ccd71a72350c23296831a691ec66f68cef1bc61194b418dde8e3351d427146bd87e651f4271444581c6133a1eac47b1a0d000e9a68dcd1c4e38bc2fe81c3096e000c23b847308be0f546f985fd0b460f1c3289469248a19b433c879f2a42004c015804b00924a9418187191bc21114a3196651a8617dc3158848888b16a42d28e0d1a36163c2c98513191d0f562d18cf3193e3404328866d0f3e1cac3a8873f19ca11141ea86bd0f1a19ec9d58cdf0506336a35ec6970d4e33dc28384e30d7a223446c44458f3e327c2d185a90b4a19dc3c6862b0dde111425980b908b652742c7859319ee141c64744458b5616a42d284550b1e321a1eac3c7254217dc66d82070512335a001ce2f0b56169426685fd0b56169c43d887d0f62211c1ea802b000600e42228df32a4233f226ac5ab0b4a039426a444b8b56169c056864b0895378633686790f3e1c6c3c686eb1bc1591e1c4921aa69b070c208841f084a3734709d457198d220e2d585a5099a220c6b9c7f30fed110e2d585a508c6110c266886390fa218a0e1cd73038536563d296468f4f1e9cb234d738c2212dc3474d2388fa33f2686c5ab0b4a59fa31bcc3d09d230fa0e1cdcd1c5e5a242fc81c30c6e386c239850d1a1a0f4268cc88509c53436423887d1c4e2e3e2d585a52d2518de31b84731c3521269fa93eb1ae60a046ca4637ad12184ca578d3e8b9f03946c841c3ad1217e42d585a5038611dc01c884907a9070e0e18e2f2d1217e467e85cf0a0e4a94271803d1116212c1e884750c6e184c0d08d228c6f068468645cf8386173c3098d3e8b9f))))) (q (q (q (ReplayFast.packedGroup 6 0x16941f98a3509d221ec1fc84d4888b0f241e383c508890fce93c88ad1116110c2fb844d0ff6077c5c7878c87d7070c1ea885b023e000c2d385a5096e324428d83e910f5070e1ea885b0006169c2d185a5096e070c52283eb07e6100425289f30f62484223dc0030c2a5a221f9c3d5000612dc1f986a310f50fce25b85a710b616940e18a47148a0f5408f8c9107e649e425981d907d6000c43d966d0a3e1ec423c8c7a87e7000c2d385a5096e1854443843318ad0fae42d85a50b4e070c5228a4707aa000c25b83f307d618dc25686a324f10fce2d385a508c631ea1f5c5a50386216c2d383d507d30fe438c41c387aa216c08f80030b4a12dc0e185270b160f2435184e90a860fe42008c5107d2159c3fd43e9800619f41f4968883870f5442d811f0006168c2d281c303a6077c25484a72caa159c3bc86ef0ade13a451a847b18e1070e22683d510b6000c2d284b71422070c3bc877b0d421c6c25983f907d6004c2f08a1507ce19b42b243eb878e000c2d285f70f6218542b283f2838712dc1ea8a11078e216c08f80030b4616940e183eb07f212cc87884e90ad228d46388ae709550fae2d1800307aa070c25b8a11089a0f1c42d811f0b4a21843bf85f70c2a0fac23c8c708eff216c08f85a5002617843bf48618b46000c1ea81c3096e284442d811f0b4a183c3d880130eff28d41f383ea83871a8c2b781d103aa070cb2a43eb87aa216c00185a30b4a12dc274856f03a207540e1965509660fe41f5860f08f20fceb448c4087d70f5425b84b307f2284422683c710b6169426a85f687ab216c08f80030b4e168c2d485a5096e324c5208a3f191e0f544308c970d861c6c3699279277611342fb83f309660fec31583eb18aa1e3420f877f19410fce2d285a910b6290451f811f191e000c4308c970da61b0c2d38c93096e0f5438d92792776074c253856f07e6147c21948618e560f5408f885b0b4a16a46478a3f1482169c6498003096e19e457f958f030212ac2f184b7000619e457f866d2421133e33c85a50b5212dc0e584b315d20fec26744ab888617dc226857087ab047c42d85a50b52323c2d385951925047e25b811f0b8a0f5400184b70e9648421eac00309fe12ac37b83d50db61a7c350811f096e19e42d1878d039a218246cc8f711c65642424c47d08ee375a1eac003096e183c908411f89561bdc08f84ff0006169c2d485a519260f5442488890db61854307847918ed222635086a3276121261ea84ab0dee13fc00188d9292617ac307866c8a47062427184f90a450f562d285a9023e12dc00184ff07aa21243a58a3f1482570c25b868a9093169c2d285a919261c6c51f8a4109fe168c424844d0e361d64307818123f61a8ca4785f724f206ac0e581cd2c4a12ca1eac5a70b4a16a4649871b000612dc3a7874d109231dc23c861525ea041e08383d51c652126aa786a30a4d1c8e0c485238e4e0dca255c11f10b64b6400185a90b4a1acc3b381b90ec21b341a28c97185212ac29146bd8e6e162463b452398ee16249af83ac895716a42d28381192d047e25b811f03960764255852310c2169c2d28aeb19321c8c35e8c568e471ba492c4523896e16942d38003023e12ac444872318ae0fe406e8bb915d6077c0e581d30b46212495e887b279a476c5ec85231a9e50dc110809717012836219944b0875212600186b30ed6169c0dc81c10ec216945928a0d17b2484c03f80e71702357c4244a0d8d660cdc909807f17011c8e25587231113047c0e58ce08957047c0e584b710c2047c0ef85a3000612acb2a85a5096e159c5c784ad078e283426a88891115283608f84ab0ace318425b8b8f095a157c22686ef000616946318a0d0c2a10ca631c4ff08e511ee1e38003096e2b9c44544738006386c239847b1b9a33f430a92f498c312ac25b811f0ace21ec5c7c7790a8621f22b3c1df03b2168c25b878d0ace0f1420083f90006169425b84d508862bfe307868a8acf154c2b384ac8957047c0ec878109561542573c7b10c2a11e623c8afe8acb168c23c8ae70f1a159457fcdd108ea38ca573cca108ea329223cc47308f2375a1f4c61507d2004c2fb4a118d0210042594849868230b208fc679023e000c2d184b70ff612cc4f984011092198446cc4b72421215630a83e290930f1c0018e270c1e194442a47b1878e183c424411f89fe000c2d185a5096e19e43fd84b3078e11341fc840111120f8c46c87b11c4e27cc2fb92a104120b345088d611a96047c4cb82b11b01047e2e2855f023e524a508c5a5096e0f3499289fc93e759543518a108f6319e425b84b307f2222427f83e311b211d43d848d9896e12cc201840107f21fec22683c70006168c2d28a0d13e617dc46c8a118d3e076c2a749f38b4a004c50a89f3272607e404d8882941b0f1c351855f0bee171450a47b189660fe427f87b09113000c30a8dcd0006183c71384b708ea222468644638006183c30a84631bfa117c6eb48d988861e343fd86eb089a17da231c46308ea370a469c7730ee25912456c5e50bd2100444548a9896e48fa447c6790959060e0c1802888a713a4ac494090a9a1de437781d123fe17dc2298572911749e425684b3089a0764b3685f6910f37342098de6910737342108cc6910307440ec8e9d0ae521feb428dcc90fb074c253857290f715342a581d90f02) (ReplayFast.packedGroup 6 0x19b4463c79f0d2522b646388ac895346e42549074918f117c2358f58915b466423b8f50911703947b14889918e0d6c0e24887aac62c1a441c7710f021a4a440cda104f202dc165445188a21fea3d0c60d0f4121fe3d592f087cb19e48c643e187ca0f841f1487d82764d4243dc6531c6d21860a4952490b74b74002484986f23cec78d91d8905b0de44168295297120b64778fff05423caa408c6f32ac9139627292ca88a7078c0b780a0805b00b422947b3893a57e23d3cda925f2115a24fc0b9093e115a3bfc2b10451100e33c840309651dae13b80d72cf11d9e3b38db30ed651446898d6c8ed71d9c6d98cfb0536363a3b3c30b1a7a1dfc67d876b0efe33ec18587668eff51446b6830b1a7a0a046c7476b9c4a514c1458d6c8ecf0a9469e47618562369a3a2c5b126fd1cd62c392948e331ab417c46bd83b21532352c7a9264906de29b949d0a6503ce2a4840e81db03b40db80f28d4340e4288903e8d3f07340ed81708d2f2024407461785a6033c07746158e42564a0ddc37f0e2609a40dd81bd037e0d8c41683268be70374b32952e83770dfc1348713057220444078823105606ec19345e185c248ea2ebc9d513a600a22e3c95712aa00a20b0c16103d24e72175c0ff05d5162e2c58477090646ea2c5d18708fa45da2b7c65108b515a62f785e10cd9159e1c0837b17e115961058eda8a4f18142ff860923a1139e2ff95f087ab0f548b144e5a43a47d226ac3a50f5219ec3c644cfa716069a266d2b50d1908a63d982288953188431f44a79f8a45fc28491c0894b07a40f68a6088f720fc45c942d1076238c44b87df0f2e50cc09f958b1b5e4c14a0a85fd00b6483223cc7970c76088480b92b311be06d4a99447380a65a02231c2011ca9114e070960888971e1c3ba96610d190fa63c993a087ab465c2839190838303f4285869909cd06e63d5868c830f544c06e95f8823f06040fb85910355041e95a86928007047c00181b90a4a041c9d48854823f041c08f85ab0b4e5a240c393a9189106e625b93ad020d061e25b9483020d060e0c38182820f16a42d285ab023e321c0dc96891896041c1ff844a820f0fa40dc85ab0b4a047c2d38c89020e319c2cb81c11452289c00184430bee1a8c673924507aa19b4713444b8b56169408f81b92d12312c25b843287d317ac2d585a5023e169c64481070b2a070400184b70cea11cc34943d588fa11d467441b98382047c2d585a70b4a3224083859525e6003c001885528ba319c2cb8c8d1452289c25b83d508860fa43308ddb19ce1a8c36d85f7068a3074187865324362b740dc8bf287e7052c1f5c1f302e10fa66918e2687ab16ac2d285a9190e0ffc506410787aa07042d585a5023e28a451385a9190e169c6448107242a013497993f708a60ffc221410780060f5490385ab0b4a047c63385a7191207045148a270b52321c8ee93e107d24a9c22193f7020d0fa644481811452289c15e85e307d10f56001811f0b56169c2d28c89111206040e08a29144e16a464383d518ce11e415e85e307d20c648f292a727c10fa60d7874d0cd906e600186b30ece06e43b0837d0e6a339447d80e5108247ba1eac003023e16ac2d385a5191222240c081c10b56169408f8a29144e169c644800318ce11e422582bd0bc6491426642bd88861ec42b841c1857a070420880030c1e185c30a85db023e16ac2d2924507aa319c001860f0c2a21221eacd0719ae5a2c67442bd823e16ac2d2846318cd070600186150bb2047c2d585a51896221c4268882823f000c25b811f0c1e1a3a08fc4b7023e1dc41ea94fb038222b446983eb057a1dcc3b780030b4a11cc27493df07e60744226856f0bee1494b4489fc87ab0f5415e811f00060fa4239c7a50f3e1b6a1f4c11f07d616a42d28c7707d20f5415e8a3f1482070425b93bd089a17dc3b78003099e06049d881390a3e06ac6cb847887d30f542d483eb0b4a28fc52081c1057a047c3b9876f000612dc292851b07e611342fb83e92d1231521f4c4b707f610ca1eac3eb0b521694001860f0c2a21fc63b41c187d6047c2d385a503821e7c64d41c187aa11cc475884111be207c1f5811f0ede169c0dc81c10b4a11ec61683e9232911ee3d5811e88e7000c359876b0ec21bf21f4c37906fa2fdc8ef959905c60c945ec43d5823e1ea408f85a70b4a1e9464c42bd823e1ea42d282bd0b4e12dc08f87710ee6000c35185a919260fa40e142bd80061a8c08f87730ede12dc1f982bd07aa11cc23d811f0ede000c35182bd0ade07443b885a90b4a153c63b447b823e12dc3b780030d460af42b781c70b8d0f563638002857b000c363811f00061d143b381b90ec216a42d283d507d6325c64786b30f4a1eac64a8c29299a0af435e88fb10824652222d35b23dd0fce256887d0ff50fae3d4811e87ab047c00186a30be617c43b9876f0ee212dc0e183f910fa1fec227854f23fe000c42a802b0d461a9434b85a9026a368c7048dcd1a3e03ec28484e51c2204720e1c5d70965047e00184b710b60f5408f86a30d3e070c1f588810a9d0fae00185a30f4e27ca0e1c003023e1a8c1ea85a3096e27cc252887a823f0f5442d80030b4a12dc1f9861508f6047c23193971881047e25b800307e611ec1f581c307aa216c08f85a50abe21ec1fc86d918a10fce25b83d507d6111442d811f0b46)) (q (ReplayFast.packedGroup 6 0x6b63cd93c714661c540bc8357073231844ad8c7503d62c940d685a714624bdc458889d0f764cc464687730eb224d443d80cf01a2264c97c8a1e964b0f141e4813d027e2c92518c71502f20e640f585a7078a0f243bc877b25ee22c444e9331191a1eec09d813f0aa628c2646c3c5078e032425a8a1f0882282a63ad3c7146628ec2bd8c7514720d145cd89dc98eb31d44e393c7146628ec2bd8c6112b607ac2df88bd1082558c4ee837d1085322606e885898eb4f1c5198a3b0af631844ad81eb18ea27741a28a390b7e22d44118c8723be4b52643c2e305de554c4d64c75a78e28cc51d857b173531860f9812d03552fde0118015018d2e6e51d85df0bda282c33683810cce45620d6d3c7146647940d781ad022204b40fb895b146e2e6c4e38bf7147615ec1e283c9295615345184bf79c721c74184888a973706b40fb8a37278e28cc1e183c717362fdc51d857b1e6e44dc8a3846b14152fde5cd81ad03ee28dc0fa89dd0f3624d40d7812d12b6478c1e283c7062a2fd441f88b917ee28e43ce87570ef612d4ad28a1e97ef20fc45c879b078a0f1c1e494dd08f6569425b8a310c6e287a5cdc1ad03ea0dec4ee4b25935a3374518488b8f3e1d5a302c5d90bca133227ac6ab09e90fa626d9482813f07d41c781aa8003000404f834b0141061e2c394d6813f00045cd8187014205bc04f43b5aab240220c3c62b111621348fa93c482e70df43898172813f00045cd809f0c0a4f1204fc09f000237c45cd83a507d2061c032809d001e0ed45928071081657e42ec85e318c2596406483a117ee31d416f8a6f14d629dc53d84bf273d31d65a38b5314d254dc0628b4897e72fcc53b4b25964a29e21dac3b526e52fde3d493008c0b47d419c80a0813f000404f8bf70c0a083c1298ce298d707cc9fe4c6585ba0b6c557460580022e6c1f48c652bf22fdc04f806500e20fb434792db0372027408984b70f6613643c787a5008e321c6358c750c09321ea658f0098cb027c0008b9b18c74f1434792db08a71ea426e4187a462061c164409f80022e6c1f48df1013e178c315862f2cb20e84320409f80022e6c63283a51be221349e280dd25f247d4329815518c609f404f836708a52fde0209612813f2e6c000884d278a47d44458c6501ba0fa49bb8155217a0f1404f854f17ee57ba302cad7157e2abc3cc81f10c0931d617081ef17fa181460b4c6d83e65612635cad505c23052634c37d2795319677093c52451318e007961298c34f148b082ca98931d1c39f878c97ef1a8c5ecc60f160d2e6e0008ae797360282549d66509f525d63d4930292e3128c549488b8c561bcca30485d8e82190223cc6e108f11afe1be943c8c0b18ec42e45298ac21ca2279c5870b062dea1f4c6792c01000657380010f4a10bc34987810e12183c32683c507d21814189866d0cf219dc32687a50d7e1d2c3a6820b12e225d42e287c9097625f2254c64d0c9e1e32000cbd907d21814217842d082213cc049804501d61a4c9b087a92ad20abc9e2800114ee29545348a6f2ab253c4536400197e6222c5fb8601095203942648f4100023c22254cf59018a222c7ac91750bfe00e429484a8985319cc9e844f380ca0264ac38bd907d22b9c21783c501d61a4c9b087710eea1e7cab486410ad2482c9e4925103a6072c93a84f3241e59ac2d081a897e70b7c5a94bf195e654725ecc04107d210bc07593612a1255a257ac6a3063927ce4f983b690ff19ec46343e997e2544c217887f00ca026402092b1253a2fcc5ec951315ce10bc6148c491b420fa497d837907f3074c0e581a687d30b74a8991f5243a15141fc867b0d261ea43b8879f0cc20fa49ef82df16962d4457a8b5716a6130ca9c4c4b85be2d22624d1f5185248742a283f92a2619ec21786930f521dc43cf806501320104958929d17e62f64573866107d24f7c6d092fb03a6072c0d494070aea0de46248ab914b22adc55e8aaf156212eca8f4c4985b6535c53b43e9aa2619ec34987a90f4a0fa2614d513085e2fcc9df92ca97ef53f48164bf3a3ea10bc9fc959897e30ce48fa4bd980ca47d40078b8f86720262583c6830bee194c16441b78ca206dc30787b10d8619b21f4d51310fe03ac349879f0cc20fa45838b2585ba0b7c5aa43e9964a0b74aac82df16a62d5c5a6858503de1ae41f44b25aab22c9455c8a59157a560c5594b2585b629c453b8a552b0629ea583cabb05b629e2574d009052e3cd2573c42f0d1d2b7625884e48d9306849d643b5a7b20ed43c6410d9022043490e445181ae1142303c6072bda406c2fd90188d7f1afc36485f694834f1434a44ed89da14ca0a7c14f0a9d28fe7af85071ecd28d631586e9081d162e2c58f6b0b1628d47ad488b911646e251ac58b08ea3d12302c703146a10b42088a3f1482181456e918706220c4c17e8fc923a244bc01e92b895bb0c2c14e96028c0b2b9c302860315b92b9e8c383130a4d290651a830b049a580c14e907c947f29045738a3f15d12b9e5208ae715d30c447c34ae7849a45f2520ca4115bb2b74126831323112b761899070948328fc189907e947f09341888a3f0626473251fc5131f8528d612190bd0e0528563d281069103194c4404a11897a30724fec60925ad27ce0e582ca92af12f45b948fb976255d247bd455018d23be01c85ff0c4252ea469c68f01d6) (ReplayFast.packedGroup 6 0x155c280896e93b31834a9f49d58c121a6c175881d11b633124e8c8c504c64b124dec7bb255228e21e8d22307a126ee0bf836e934f10444c6c8c5003a005404e498b82da026a4b7c8531465257626481ef2a6a16f2439c3c3078e21cc8c0494b87860f1c45695fd22da11947a04927a81a249c8b684711e8112067b0848122da11bc7a0492788d2249a495c5df0bda33b48f3448188ce12047a848c59296566c462892b05a60b7c1e7898c924f120c7a848c5ab360f0c1e295dd124e23147fc495388d63c924a7c1392551249e1e190e90c1a566c74983c52bba249c12190f500b60f248898349066e0d041a3922d0f42280c4d381f512a6141c284879903da525a493c96f2bae23161e183c906260c4488e92c10a6627d2448ceb91d8a11a476a48739ece11ac8d5486d87860f1c1e4916d0a0e4672115c62504551eee1e183c90e734b048c08fc70a12470a399c0c501d9173e4db8cdd1485154e33091e88a2f15e443a451584f64e220fac027003a008c00a85d70e6627c44938bf7118a253c0fa89d9191e27b426b81d3039607644e885170a2a167c4ee4517878e0f242e745158e6627c44f485750e7207bc2de88b511220f3428b88b310da0f141e489e510e6069c3dd81110ef214542a984e113c121ce399839513e11eee39989f10f3e1d5433080c529a9145e2ba86b30e9e145c08881a683eb253c4f489270e7207bc1e7898b078e0f243dd80c50c2e07d43e3826910e626ec9be8ca0929f2314399859d13e123165fb83cf07860f1c3dd91ca8e7312dc26189ed13b11cce399866713a91cce4ae8733096e27b452b473392ba27a44ea85870f2626f41e7898b0e66214c4f28ca313f222c4459887311ae4df439c89d906f2135c647892713a203240e981cb23c607bc46281ab018204bca698081129d328e1e389ed233627624f6c3c5078e223a399c72b12ba27b42aa85a113aa27e409c873293f325745d289e88e6725744f485870f2626f41e183c91166235caca873293db25744f489d50b0e26f41e383c913ca138c4dd89ed06fe4a524f6c95d13d207bc493495d996a27940fb89d512ea166c4ee89a513b211042e6895c937b0f1c1e48713194526961e283c70cf21364256495d93aa0f0c1e389d1079a45b24a5c3c3078a3d4a487c331047d228e4ae84e3129521de1e383c9137a138c4fc486b99ba26a235bc30b1db517d63cb85ba879f0f3c19a9375070617b41a085f52cb118f61e183c9238a46fc280917c8c470f1c5178a4d14a6466c50e449984fa0b2224bc3c70792381a243c4c9097a28a2242c7a3070e56747be43cf993e276449383c7079227541e789bb09c627942208bf7018a0f1c7a843cf879e12144ba89e8879f12144f48927193e27644ea83c3078a0f1c1e4859d13e20f3c0f3894f196a166cac389e513ba274422083cd22be0fbc5cd89e0879f1c4c2ba83990f52327c4ec84bd01a216ac48783c5079232d42cd89e513ba11042ad81791146229c44e87e510de21dc478813b092e12643af86230ce20f3c330922b09b627442a683ef13c112164938c9f13b2275425e85f10bbe0f0c1e283c7079207bc6658575090e279427189bb090a18f44f887930e26170445988d70d6e124c43589ed0b2a277436d86b90e6611a48b3486b890a327c4ec86b709261da46658575124e275425e81ef0c7a27c43c985c1116a225c19d89a52676329235bcccb0aea249c64f89d913aa12f40f7863d13e21e4c2e088b107920f1c24389e509c626ec2d594430d6e27b443589e10dc60cec4d2486b8dba53ea35bc3c507921b8436f89a519ba278231ec3c9090e47ec4f24485993e276449380d113aa12f40f78ccb0aea21ac24389e5121e0f1c1e495770b2a339c4f889dd0e161dbc3c985c1116222cc43988d71d7e12643118671079e198496d43cf87720f1c1e484850e660f341e785070d721adc45f88c90c7a4682243cccb0aea249c0f78c9f13b2275425e80d10882331c330848710d721ac4378873116e51ec24c4cc7993e27644ea8441199615d449381ef097a0f1c5fb8cd70b8222c445988b7113a21b43e6855b23ee26ec06289f11eaa331c1c68f3299af1e3c96d4ccb993e27644ea83c710a627942bc8441234d331e153829d285532d62c88852994b32444f04c9f8d0a327a651c9bb0e22328627189e4993f0f141e380dd096932560e881c9035523164ba8491118a325264dc3c30792321a64ac3c3078a464c8bd84152389324637494fa991f0f141e386790969323646285f10bbe0f0c1e486db190f46f48bd8507239131d61e283c91737052c2a64b2587860f248de917b0a123f02462c853118a291c2be8a16918b214c2c185771425222e3d4956690a706049e347dd8b1215f452647bb924e0b4c4c54491835a0604519817f138e074c01185ed12ea28dc9ba89dd04fa214c97d899283eb50ac9a39370835b06b451b81f524ca27720faca0b278e28cc0fa8a3b0b022e6a0fac1ad261a28da0d6cc6112b631d40d689c72aaa38e44d681f513ba1eec3cd84908f771c7444544918d661b3451c94b3190d07d60fa9312835b31844ad8c7503d62c949e38a330b4e0f141e3839902f21c540d689dd0f460d1404f8a3902220cd418a879702be4bac4d687570fba1f7c25b86e10ef61eec46284ad0922287a0d6d3c7146606b4518c5791415))) (q (q (ReplayFast.packedGroup 6 0x31a207fc5c3143a170c1e283c901fe3374521892700ba28ec2d3833d149a225448084e114a6228444b942713e9173e0d087ba867b170c02e8a3b0b4e0f141e480ff19ba290c2d48a03124e173c1cc8cb51066294c5178797097616ec45a88b1117a238c46188410ce6267c1e7875d12c20cf44c185e112851d760f887970eb9169e2ba88530fb903fe2e1805d147628145298cb5143a1f742e18a0514a632d4526892700ba28ec4db89a5145e28742d383790b9e156c4508897104614f45218c7512c2554c07f8974940b170c02e8a3b0b6a28142d08c8c940b249c3cb85a50b4e170c50185cf0732214c4198575145e287425d85bb1162230c339899f06f60f3a2d3c5c31406249c2e783990b4e32d44298a530aea16943cb8a1d106628bc25d85bb116222f446188410ce628ac4cf48338b8628744938cb514a6327c4cf89991285169e2e1805d1476249c5268a0514a6169c2be8a1c8b4f29342d38799079e26944cf8a1d145e21d425e89428b4f28644cf85a70ce6269451745a782f2169c50185cf073223f441993569433327c1e78a2f143220dc1d681ed1285286644e855b143928162e18a4d02f2280c493805d147615dc44a8a43140a22c445e882906c628644208a2b90860f3a50cc269133d28162df81eb18ea2582501c3c707921c2c38a8ce7149927d64b08c7514860f0c1e289a52b0e28bca828a048b87170c1e491fa934f269450445c3a61a170a4cdc3c3078e0f248b7919f0a123ee249ec6df0dc221ac50748a785be0f3a2e1c927114e291c5098797127213240f789990b86265445e83cf10822fd2453c8a7127a0e4c0fa4999899207bca9580c5116e1f3430b493d80ba24f449fc577146124f61bd94d6914f017449f8a17114e12dc4938799127a269c99b48a7924e1e6402e8a370afa27b4514855b114e21045fa893c927f285c51b857d079e266449f89ed145221d44fa893c927f0f3c4cc802306ae17b413f8a170afa0f0c00a84b710ea28a426b893d14020f3406380c52b8114f6270853c8a2f12ec28b4927927e249c5278a190992017451c858303de16f445b87cd018a185c4cd8c9f079e28ac16f942a924f28644d28a2b00ba28e41e183c7124e136c50183cd196a555c5244927924e2694515893f097a0f0c1e39169088232d4524492780ba28e41e6892714052576062895c994718ec9134ca18bfa1fd2592c6790d19295e26b89ec8b9f0f141e486df0b9d28fe1c289ba944304fc970449b83d6126a4fcd2f7116a238c6d749f5896e27b424349f1aac607d24f4c21f01a527961c493c293c3026c46249a781a2033c4d349ab918a007400a809a91470f1c1e488a2929f0f141e489ab19ba288202ec05d129d277603888c48b9f1b842e749d5a9fe22ca4dec7952c81269e5148c9f133125be2cd8a1e924f0f0c1e284db0865236e93281f49043235c41048d5848e0914745469d8e221e5439b40ff80ba0b8c4e888db01fe068418e40ff878644d402e91570792453c28380ff13a218241e391450d3a008c2f68f351ce6235470f48db91b60b8c2ef80230bda269c0d0892704fa56343364927924e0a841448f16924f274477d828f1fc9236e31e88db134e0b8c4e883c3078e0684493896f1db5269e02e82e313a20c724b7c0230bda09ec13e83cf2b1a0e0450e48db8792017434e89d1004617b41e183c722ae40248a79145226a455401f80ff0a0e0a3423488dd213e235642294bf04f91aee7ea95e71ff118f64e880230bda06941c4827d1db514167ea909087730ee478b829721190ee6140828b1e490bae0eb878c80bb0c3c4ee82eb07860f2418a852f061e124201bc03700ba274446283c30bce0f241758315061e14bc51c834506920cec36681f512ee38d451d83812bf50bae18a83c3079225bc59285050a1e45e202ec03713a223141e183c5079214b402e83d50f76326c0b69293061a0ee414a88c513a20f0c1e4929305d64a5a1dcc3c30792453c280913485d70f0c121863d291643a202ec8c511b628e41a49296806f08144e888c500460ee41e185e7078a0f1c1e489e50d3a00dc80a9027206a408481f80ff0c12275428386bb063e235471a8fd30c4a22fc468864b1fc900de4f283c900ba0a8414b803705d618344d387bb061a453c2839156934f0f0c1e295c507921a744f448db918a05b41a589bc85d70f0c874405d8792279434e8205118a008c2f683b90786179c1e283c711b601748b1916d22f2460407f860b0d76235440b82eb05da0c7c1ab8e3504fa41bc85486251ae901761e283c90c1a00fc02e82432a7e27843f69191289e46fa46dc3c307921eec0d08a3f1e8101761e4869d040a231401185ed07720f0c2f383c5078e269c8b1916d22f2460407f86bb11aa236c40b82eb05da0c7c1ab8e3504fa41bc02e90a8934f0f2434e89a713d30f5c422884f102e27a234ec69d0d36470a4f4c205118a008c2f683b90bce0f141e383c924b646ac8e1919701fe0bac176831f06ae38d413e907f2186017602e80ad0015279618789dc93c3008c1e18015078a27841eb80c72cdd27864e888c50bce211442788170fe60bac4ec831f1c6a1c0a4eec9d113ba3fe44e890090bbe17b414e95a7207927762ef85ed13ba0a5415195a7223527762ef85ed21b60a64ad3915492df0f0c1e383c91f6214bc7db8fbf1f82) (ReplayFast.packedGroup 6 0x3fc13f958d05c6009c1c38927073603fc13f871d035a56644d4439b83d61e5c370813d0fc103fe0d680ff13810e1e1c383ce804f0e1c0d6892700ba009c00e8023002a285c24885c7127e31d4507892f03de16fc45a81ad01fe27040bf827f124e1b7c02e84911416225c29e955513510e1e13f81ad01fe008c00a89c1018e334a13fc1ad143a12441c3839b124e1ae43c8827f0b5617c42ef805d0db606b41e283c90e22594428a83d51c5623c4249893d11850e1e1c3839b0afe12421c3c487070e17c42ef805d0db60e6c49386b91c56145413f83d509261e442d581ad078a0f2439b88f111861b7c370886b035a283a1eac3c3078a0f241ea44878be2177c02e86db0736249c35c8486879f06b450b43878e22124218cc70f0e1a230213fc39b124e0e1c1e781ad142e0e6c13f89270f2e0c642c2848f0bea22cc46b96510921123e2478491835a03fc1e383c91382138c509448f924e09fc1cd85850bea22cc46b87970be2177c02e86db0e221cdc243c9d1054640fa1e7c1ad134d0e6e0d6805d141509fe0d6805d04fe282a1c3c6b9063306b450e427f84fe162400184b70be2177c02e86db035a249c1e283c70792287450987910d721c4418c84e1141e337431b89a914120e6c370848f29690c661e491c286131b84729427f835a03fc1e383c909c627020d6c27f10ca01740d683090b4e17c42ef86db04fe12dc4f680ff124e0f0c1e383c9070e138c2d086230b9e1ae422f9184861309fc25b89ed035a03fc02e85f1004617b43cf830906320e1c9c483cf034209ec33d869129261eea1e7c4b712950e1e4e584bb13890c6613f84b70b950c2613f84b70b9609fc25b89ed090e0c2425d8932861309fc25b89ed092e0c640d680ff1396170c4cd85cf0612563218cc1ad0aea160c2be8491092e291a13fc1ad070e09fc1c383cf035a03fc493805d0be2177c1e183c707920c6436d85cf0b42138c4e786b9106646948b992ad0a1206847de4319835a0f3c18c85cf07860f1c1e485e122d645cc2858faf03423cfc31e8395226118f61e183c7053643922f0c3c7079217848d285131f6a06847a7848323461d4487d829b228517861e183c70a0e14247de81a11eae17843a891050536452a2e7c3c3078e0f248b7919f0a0e46ba18cc3cf035a0f1c2e7899b06360c648149147052a43fa2e7c3cf07860f1c3a5874f0b9e45c489883c3078e0a7487245cf8e960f3c1e383c90b9e468c1e383c9079e120c5fb8f4e8b9f06b43a583cf078e14242e78fbb09062fdc77345cf8e9e1d2c1e783c70636173c8a4902b054206847aa45cf879e0f1c24181a11dee0a8c7994387879e0f1c8cc83c3078e0e1c8b684db035a0f3407f8877003a005427089f718ea27822c4c05d0be2177c36d886d0a2b0f1c8d543cf879e32d41e789a5035a249c02e85f10bbe0f0c28a86db0b121ae4b3891ce8b1329342208a2e8a2b4c341e744918aea25d21e7c1ad079e09fe2ba827f092e169a1e7c3c9079e47ec49380ff07920f1c1e784e3035a01742f885df0db6273c35c85ce879f0f3c4f684d7193e06b407f80230bda12444e58a01079a14540d6892700ba17c42ef83c30db616845b28a5289230f3c0d6805d0be2177c24886db0b42326a248cc9f004617b428a8c8f019203fc2488920879f0f3c07f805d0b8616244e28a250c7a1d742d047dd8dc21bf23aec38d03e605fc0118015025a031c0d3463d924e1e5c0d6805d0be2177c1e1863d0db628bc35c87110fba461231ec0ff138a05fc1c68c608b13110449c8441124e1e5c2dd88b70f9a26640628995114e50aa248c8c500e225721e7c0ff0b120f3c4ac844111450f3e49385890b861e5c2dd88b511c606b424883cf0882545c4a743cf924e06b41e283c91362337451e875d079e26544cc89388b87291c2208a288b13295c4d54491924e2774a08438787920f1c8ce43858ef21d5a13fc5830afa291a0fac8d90e7506b602e81f504fe28ec07f89c702fe0e340d685750b3a28dc69582df126907d602e827f147603fc4e38927079e07d44c98387126a26649328a3684ff017407f89c704fe07dc24881f5070a4dca248c05d04fe269450f8935097a0b3e068938684ff017407f89c70e560f241e384e30b42017407f89c70712124207fc0ff059e199c16780ff0b12017413f89270f22170c2ef80230bda0f0c00a83c70c7a19b406388fe8c7b177c2f688270cda18f2413ccb51466160438988272662227447886bf11b5209e65a8a33088226944b7427f8b120174167892701fe1e442e1801d0bce0f1c51b858704fe199c42983cf03ea264cb388343066a0d044ad89ad048225dc1109073104d09fe2e1805d01fe249c3c882cf0b1228dc2c38667146e0d5c2f88027004617b41e18853079e07d413f838f2ce244ec856833506b20be489548538d7e4a2c9614833878e59c48d947dd8b0e117c23489d517491786a6292ad22e611c47a44589859e03fc2c489270d7217c42ef805d0b861b6c2e7cc9b0b9e21ca167c92701fe17c42ef805d0b861b6c1e283c9059e32d45058a130d72178466e952d141d178602e8a0b01fe0b3c4938cb5142626a4370857f0f22564447088d72ade27c219ec1b323e10b3e02e892701fe282c50b833d03ea0d0c07f892700ba282c35c8a17004e00740118015059e171a19ec71303e2)) (q (ReplayFast.packedGroup 6 0xb7c0628bf50c2e03bc59f8b2d019219ec0d882ca85d7087c054928c8583036c0144271872a06042cb8c60846f07bc9e541b18e3a0e2c10f80a7046e06c45a787a3066a08fc94681cf076d06c611b871d0716087c05395992b1a533411c823f05820bcc5bf82710f3a04d494681b11c4634840448b7485831e6459a86e1043e56341718323103e20dc53981ed05be0ec211bc71d043e0b045a7823716fe1e64acc958d166a0b8c49586e115f60c8c0f4881f106e0ec416f8a72846f05fc1c5871d0f3a1b343aa801704120dd430a93e9046e2282160c335068a1e8c00b871d058208ecaef85e30c5a09ec175837485831e8c38e838b043e029c11b9389058212141db82f5039e5852495c06300d607cc096817092530ddc0f182bf25d9249e16f8a6a92431e5433383812a91246605a8917809a031a489d4ed0455189e3139624802b005450a490b802a2c1a480c01517b1181600a860491ff00549e442bd802a0af2255c0150955110e00a8442899b00542664183802a060a267c015099d041e00a810691db0054b0e48db802a593246cc0152715231600a964891830054b2546d5802a1b520b2c01502c922ce00a9278914f00549c648a3802a4d62341c0150d05228600a92ce912b005495a4877802a47e2138c01504e121ce00a91d290db0054923486b802a47f20a3c015028d219600a91fe8053005401445f7802a17da429c85305023c52429cfe3050a3be2419c2090416423c1249048905f1e94908482784de08941348389134120960538d5103c50bae0ea82ea8e1b07b438645838f2a160a24bc381092d204e3708ca290173b0c9e747e181a24c823ddc2d711d903ce31580f28807036c20144e78c1a139a252c1f1094913562d684d48dcb1b94b19467da94e0892228c67d08a1000e0018d888ebb000c6b4474f8006380a38ac015055e089496346cb8f2a55ba31bc25523d918963cc90168b571c2c99145a9861e09ba1adc62513dd09be137871506f60d6a1aec20d041204f409f8965102225e21adc35b0e9e1b2c38a822512d60d744f3834913d626644e9435d8b561e7c11280210bde172c26c89d3096e11644eb957713c621d42be923713b50d6e3a786cb0e2a089416b875d06b618dc4d1435b841a082440883390eba1b2c4ef85a9048608943a780cf0e2a0e7400d8013129a02640f3807f027e4edc106820b06ba0d6c73c476d80e22eca31bc2210c6d1d761bd87148e9f1b2c38a837b12451c56106820b0b563de448f86cb1372089416c8207137e59cc062870f9e1a0a24777470d85b20ec2365c3930b55057ea7a815f11690c8640a8813038a0c843b646bf844a0b4416989228b57089436582690b56082c2b486bf21451b2e3659375044a081c10589b905a215a484846bf8416081c2d5822504d23f7414c870c867b1c4c3ca86bf067a4d8a386c661212116ae3869375041a082c1c089bb0b551c36112937513de0b4410586cb27062732365c20d041626ea29fc70b0e221c4c29f46918f52539231ec7a9246d18de1068209041641241ac90548c4b161c4e94623907e21e49bd45f1897a286a2e1d6730ad2170a2f6c92900fe25422f3c2471d19162635f91d50b1117861ca8c608bbf1e54b2745cf81a259022e3c20d041652922e1c207041603fa2dfc083010a244a2d5c9ef06fe26e22d3c7130b0211049984589926e00dc48f458386fa5862112c22504db08241059230844b09b411289890b12169c48c81ed0b0656c44cb4583931e246406285a72ce616242c185ab0b7e1d4479180210bde004c26d84d92cc211648e545bface615922d5c9192ce616244c782251312081c105899d0ad24e1c7ae80d109b226422d3c2250b4e26222c4d6730b11169e16f89188b13263c2b28589132e132448c45898b0615a43a8879f2681159610385648b0709b4137d673040e082c13785831de20a147ee458385020a5c787426f840e082c9f9426d844a26241bd8381130e160c4ce42258b4e090c1a189470b7e006c1038013071e08942d58918844b0e3c2df8209041608948268245210908961088213121616244c385bf066a26141c7826f04da0a042e185c705ce0b9411245c7841a43322e1c5bf0412415a2dfc589130e0dfc1c9899c8b57026403f8e5a8b4f0d044b14589841a082c51f41898ad23b6a01bc189006d160e106820b07163de229ec7992c8114560fb859b0351125e3ca82db075506c6365859f2cee0e5409c957f06760d2494f81b125920c72248c797202d057e370813d0fbe208c471815f2aa61bf40889424891f05e438a83630556202c417448786e60dbc32d8dfa88c71a1c3449654882f072c0e9859d071a06aa1eac60d0bfe3ff208dc24902350f1e3738630878b00f407e811707ad0f0e023809c87370e6c81890ff08be43aa1cdd0f92216119c873427f8c4a118a01bc20d04161c9c1bb40279e42439424191028047008c74f841d2271008e20b84151d59007630483d6802b00541a48026802b005400e839b0bce08fc4e88702802b26341cd89dd12ce245c01386f700460f0c00a83c5078e09fc4bd89d1006e10cc9e080c7104a25cc3e784b7090203144958efb01da0a5479a43cf8f4a1c221e4c79b26d50e6e19d8026870f1b8c29e427f9922009a0d6c0d109864a0cad240ff9fae386202ec77b0ead009e0d6805d1416) (q (ReplayFast.packedGroup 6 0x88c3288df508de33fc11186531ae2364c111822b1b7a176ca4f93a7085601346f485eb199216bc2d88cf109fa382c02d80c7014a16bc2d88cf109fa0efc2ba820302723482154c5fd0c023522101c2031c46044401780fd0a621ee405487f90ec108ae23382230ca6358c6c18d670456012c1408d3284d72eb42c38bae8457119c11186531ac6080c6c181e125f6178c2f585ef114216b42d885af082233c406384fd002e37242ab822b1bba02a41588bb90b0e2eea115c3bf1c4624142f186430bfa1a6445f87e71192223431f8cc30486094c1268d7d047a3f3a111c7750bb617bc2f584cc84274c0c57042118b0e240a106c0d10ce60b6415d41fd8d0a16cc1d285f2827b510409e821f2aba549a0c4c79326a505de2ad84bb113a22c45d24175801e005c05d809902de57fa03bc041274501ce2c387e280631b3c36085f68043544c9e6401b8c12143423f872d24462372009c52111e9001617c82fb2435000e0028003044a00c416b8207041620cc7ec400580e600140608564800b004c112826b00ee00840ba8177000a0622009c003044a00c416b8243041a006c1038209002641547f6822111aa2e3c413418980ee0084001822500620b5c13782090312067c1c48f831292088419c882683130c34771417780ee0084001822500620b5c1378389044a08244a48339134208842d49060800b03ec001822500620b5c137820703fa082434d82ed103620743ec8177034a045400282110a223fea0bbceef1e0a084c11187e882eb09bc1c4890c80ef000c01880730486006c009815900fe02642e140218006089401882d70486006c104820b002605d40108269209239dc110809906720d0c4d14021800600c40ba822505ae033c0f68077018203a43e7802082eb089416b8207041605d412392e682eb0894104820b02e901de001822500620b5c104820b00ee05d6134904880ef000c1128221006207b416b8073048609bc1bc801b0416004c1d48837105201dc04c82691ced01de1378379044a081c1058339025a26d4134855327de0cf44d7857518d900c6018826f044a09a41c4891e8063000c121867d0036081c104820b002641247ec8569048e0ce404c8e76800709bc03b8003072a2502001c26f072a000a010c269019e205441f822a800701dc137800303da0e3c4f7400380ee09bc00183891399000e03b8321044a033c001802104de09a40c4817702f205d4525838f13de00c43e387cd101a20f4115c2bb0ebe2fd2018c26f071e27bc112826912220c84067837903fa0d74a418a5127ce20dc41c880d10120ae4115880701d20aa401880590b050d7611284b70456185a0c4c22504d2033c105835d031216943ae84d914a10626112839d038a062419b89b486bb0894134826f06f2205441882bb0eca4d5a0c4c13d068e257a03bc72b040e082cb3981888007006c009807300ee0264001853f0b85000e03b80731302000c26b802080ef19f4112826f041a081c1058159071204b44b482691f123f6484180fb0fae182c187909280e70e541374003922a25140f3835d0036004c04c867d044a033c484826f06f20e7410381fd04160e3c1c4896b12d2000c2ef8269107e20e473b908b1fb2071440480e300e601dc0bb81750556160e3dc87f12b9515a611289150442247229fc53f0b7e17b229fc91512da02044a2438d8cf2135c349435f83f24e4a0d6c40d1d6500de2648587261100960f780ee804309bc1ca879d006e06b41378389071a089401b81ad096e00844eb89c305b2160c41b882927de288ca418a270992281a010c037035a009400d8021002612f42eb89bf03da1e541af438d8be228b201bc79d12460e344a08931035a12dc01b81f10d4a24ea01bc9230f2a0d7c48f80370b8e24dc3b7877b0a7e15d42bd93ad127514fe49187950d7e09bc1bc91ef1072235ca1c8588871b24c40d684b7125a12ec2e5893a86bf09bc1bc82250d7e09a49b491ee86b704f409f891286430b4c112422b818a286a0d6c26f071e22f43d1826f06f206b449d95b3124506b61378225035a08ac1908a51144e0e344e482692c164dc421f880f2aee20ac9f78a44864309bc1bc95b2845709bc1bc822513ae27bc1c689b904d2582c9b8843f101e55dc41593ed13c506b6112832106b616940f787930456275c29f89a30ce615a44b581ad040e08243b6422b84de0de411293e7261220fc41b85870af61f3c43c880d114a281c112820704124dec9a1937101a6517c43487bd0eda08aa1adc26f06f20894103820913ce1e54b0c883f0f9e22943b689b3066e25f2190c26f06f2089419089e7144e1e54b0c883f106e1f3c40688a50f7601c44be820704120992190c26f06f256cc0f7826f06f208944eb8321137200dc4f1942f282e22c445b880d0f9a4dc4149942a86430894339853f0f2607bc2d280cf073a0834104820b06b625ac11087bb209241541af832086b71e4c0f7872b12560d6c2e0492b840e082445b87cd2aba494a45ec79d0d7d15a6112839d041a0824408833f13be27ac36f92772a55026e1a3809a8acb15a42b247a3840e082cb39930d03111e761c7826e8d1707540e69630890b051c0b843b780da3b2a1bac8d9035102f605e865d04f50c8e3b7877b0d1506c65398393169e16745be81f10f362da42ba84c90b8222dc45e87cd1082) (ReplayFast.packedGroup 6 0x1e600483b7081500260d18317060a01e412180e1044642f47118079038a02a425b813f007a388c0e78d9d108a001c48281d71a8a022424683f500120772111c07904860c1c69b8e23015212dc09f803d039e367442387b5120a075c6dc8d8680f3088c0eb813f007a073c1e992210a1201e470e8e311a5e382a0e7c13f015211dc0e74223908e1ed40eb813f1c4624142ff863e83c3098c94341d7827e02a407085b10b66104420992291bd102a605484111ad502a609f80e11ad638142178de91c46088c70581a30a12078405481d70ba907860f08e30834701e470e8d210346068467f41e1827e141c3e0884f0fb60782111cd6b01c23814711842f1bd204fc03c8e1d1a5e362ca368e311a423694289927f0f81078609f803d243d075e09f82490f4104fe6e78d5501c2011c218844a81c315a40eb81e11b9e381409f8cc901c235041118cff045637d422e925f1db508ae071822b00f238742d98449159a38c4246860b2b9e3512111c56903ae07846e780e1044508ae03c8e1d045633fc02681a5299236dc1448d70845716bc2d9847d08ca38a49178df483c3381409f8cc901c235041e5860d086a0fb46a282472b9e32e407181cf839e33fa0ebc569027e33240708d4103ae388c30689052919075e16b8e2304aa1fdc3009486839f16bc2d9845f194d04fe66485b10b6610449a48e2281c30c4c0e782431afa09746a881d71b26388c2ff803d079624140f0878705960c4416c8cc904560934289813f1a4a03849478cf9293217ac6fd8e01064235e216cc1cf04ba35440eb8d931c4617fc48284ff049a33220ebc2d91b26014c30c81cf04ba081c03c8e1d0f0e1dd40eb8783067a35c4349868d089610ac3298de50c62220430a85f6867b33240e7825d1aa2014c71189051afa090c03c8e1d0b5e16cc017822b060a48bc96885191bea382c07e832085b3073c711890504ba35446be824306221e1c3be81d70b5e16cc16c8cbf1b0608ac18582fd1b3e0dcc07d8305245e371419088811ac50c861df8201015a1dfa0e7c1cf060f4a7c1858cff1b6e0a6c6c941cf86160c1c0e7831103ae069a183c30b06261df43ba875500f238742d685af0b4249a418885b10b5e0c8492b83070a650c8627f85af0b6649349348d7d1c4636946648dcf1c5237d407d842308d20772126c24d0846335447942eb803e09f2070c0e100b217fc2118e1524aa11ac6ab42d985b200f40198caa85b334540178cbe840700f442d41dd807a1eda0e2c24d049234a20a1c03b26dd04fe2d885af01ea03f427b8e16813f2b7c2c28aec80f315d404f93dd00f216b410182d906f2077426f85af18f616cc63385b118ee168c641838f07121c4460a8bef0f2a05e409f8b1f0696320436f834706722db45e98497028620ec41f8837112e217ca2185410926157209fc3970b5a16bc63d87110b66319c2d88c770b4604fc0f488e5107620fc44b885f038a14ec24a855c85b3027c2ba81cf03ae506204fc09f0641077604f81dc85771b5c29841dd8aea073c0eb8321027206ac1878530813f15d40e781d703b901e62ba81cf03ae01e404f81dd85d60b6204fc2030b5e0c842a986d10eea1e0c3844079840615d40e781d70b5e077403c8341040615d43c38775039e075c2d7813927ba06ac29f83792c72536203cc079040615d42d793dd08dd01e62ba81d700f20aec09c809e86372b642bd8ad28577080c2ba81cf03ae16bc0ee4079840615d40e781d70b5e01e40eec2bb06360b6203cc5750406077419e81f10f2e073c0eb85af027227949ee81a90ace31e415480c1268a210c36f82db00f220ec41c8ec10fbe225c47188090c72095451094271b5e0ab439694ac867b080c2ba85af182614fc2bb93dd181d0776101857503ae16bc19e81dd0ab6543c2b4c7870eea16b42d984dd0d25156e2ba81d7263607742ad93af0acb01045f3809c8ab715d40eb931b025e16bc3c381dd0eea16c49d78cf10fde2e522abc641047d154ea108c848a7f304c2bd8c1888df2dc42bd8b6a86bb005c04e433d8bc20aea190c2030b5a16bc15d8c7b190615fc638431b9a16080c2ba877d0eea16bc2d98e0b06361d4c718922f0a0637bc6fa431b9a16382c2d785b3240e0c6c6e78dd91bea497c22e924d1db50bae2ba877d0eea16bc2d9839502721d64685922f11ea373c7058dd91be90aee15d85850aee31fa15dcc730af631ba154ccd1163908ae02c805b1a89080e11585b30b5e080c22a8df4845708ac233846f08c21e1c3ba868d0b5a16cc15484dd1b8d0aa62d685b31b7a137467a422b860a119c23782030aea08ac15d82a9086233ac6c1832100820cf2154ce2319fe0c841548df91a52095c65742a99c46241420882a9196e34a430094888553388c208878703c21e0c1548d45043e18c4165842b27d632fc6998d630c020ac43fa42a98f161e1c3be87750f060fb431882eb055232fc657804d29920a0465942a99c462414154863f119e1fcc11187f71a65088e02694c904450aee2378cff0456119c101857506420aec21880411b060cf669994c90502358a15dc22b08ce0aec16b4321839e075ca2486130cda0b661ca81aa85af37a42158dce8577000c10185750efa1dd41f684390c224e9c2fb93850cd9088e6c98d7105023502101c203044608ae2308e048447088c3288df48407)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12d4a3493f71ef640fc81c86a10e62314a109c5d719e206c401187b30a863dd429a821305be30022a0c11f246e10d4270c73918a60e0460041878bae09dc2d980230362175c6de844104ee19ec34987a90ede51549b0826f030e031c3ce800d0056012427093f510161f248088e5f205e407c7bb86530bfe49ec14a85410c1e40ca270cdbd081a57e49df84b1299a51a43d893f7205a40547308f7b207e039c2898ac28883551c2208e5d084a4062220c41f0842398a0d8c5d704ee19eca2a89170bbe185c1378277074a008c33d8673278a482c0e593730bae5254918887b0bf2194c5d982650d1233c40e981dd28aa031c02481ab036219043e080d903b210e40b8840f1b2a578a0d8c8a1045655dc2cf86ef086a06c427082df18962d2c5a88441169913865388a6f14ea29b4220c4e108824092339c2770bae19cc3f1c04d0fb719ec47b47bb8336064407046738ce6177a3b6cf711fd613dc7ed4673804640242fc82830ce610e233ec22b246a1682339c277004619cc15f8fe48ce7185c2eb82770cf65154063804909ae4b2c31794950d12136c9ba800d19e2008c1d2826f25f6194c43d87b702fe07744508673262e14dc10984fb05be1ce46108c25181e161c81c467382fe066c07080f30a8a48d47b4421382fe06ac98b853703ca13ec39c821315be2acc5678ae50b0e248230bc5f90879177e01185df201117e62eb82770b6719eca2a94c284470c14111831c852b21fc336402385320a5401191548b3b1eec0c3c2db05ba2ab2011c6730bae02cc329829504ee0abc0c394c30eda245c2fc920b2992074c0e5804903561f04011906522723a7c89e8fa91b4e2efc2d940238ca6482c0e981cb03561f049e282950cfa104401184dd0c2e16743208a8c8f83183cad3467d852a1db433e45f9852a17e489a47b78c1e17b433645f98ce60a542eb80b329861edc2fc4617a282108c75045f98ce6175c0c3868910f609dc33d8653074a09bc2fc866d045618b42fb82232b1917e63078673052a175c05994c30eda1f8a0c3c6730bae02cc13b8653052a0abc43f8187122e19b4a6485f90c1e0104af095d50f82185c83287f51d3d1f067569069260e453230bd4c9008257543ed418784ee19cc2eb829510fe194c33686110cf61a4c30b95d50f524d843e091331d3e039c21e8aad158e2b2c0c38abe8f8321fc329866d0c2221ec33d869304de1e7430b95d50f82183c3f1d4c90fb7012433e47d983e648223ebcc4b14d91f06121876d00c634748ef45ed8cd61e7c22e873d0bd91ef6308866c8f77249c5a347b79d521dd621191528edb094c1288eac8d331d0c182467da74a1e821dac04d299109de34c83b5297209dc33e876d05060a747f48dfb0bb64854a919391037217ca33ec699076a52e433e8283053a185c7f4467d8d320ed4a5c900d050e185c7ee42778d320ed4a5c876d05060a747f4939103721a641da94b90eda0a0c14e8fe90eea55a41328dfb0bc602cc13b93910d1a19f4a644775a6ea1a641da94b900821a3cab494c90eea0a0c14e8fe88eeb402c3ba8fdc8f470984996479d8bb2178c2f2801511a51e3631c843a8f17530ca63878782de05a418b478382de05a407046ad80b2188412b80330bfe1ab21dac76d05061a641da93eb1fc90ed634c83b48efb0b445584775848610442188261085e400c7e690050bfe0ac4724476d8d3240223b2caaf05a22a123b0c3410be51d6646787f313b11d4e53582d316551c6613286bf8c820902356c7f50c7e0b4c94246998bae19cc9f58299052a455233ec00d1c8e477a339c281052a427a31cc33728e1189e02c86211979185e02094c88be755ac16f82d1150517c60e282408bdf0c5c06345ed838a17da17bc26f0ef6298c44a82f72535177e14e903c8baf556457445d58ce64f4a2e3cefd28163fea2e1cff51e460a8486c45bf888615aa2d9c60b294116c699c80c110a63fd4145908a8b5316a42d88f4d051642ca2d8c28d054a3c4a2d7c4430ae116b698b84fc8b533bd481182931fc1157608480288a932a3c26084cb16e505ae2a4939a82cf059c0b5855d0316075a2d2d1d72c0257322d1c2190cd9117e88795b52206117c877458989960f222c1c37b2b6515fe1d1814901c115a6a7a923d247504c690d86ae8247048c09887148ab34f5c98e85588ac71844485447d841e11f412882531db9157600183171145156e2a185610ac604fc1db933485db1c54166400b840a08a400587b9055e1fa440d864305da0d5c13c455380d6019c07045418bfa144c63e453b884609543d045078a3a4c2a01cc03909ed134e30c805309a50dae1b580e0829b50c40a684fc89ef144c457926b003912a60c580e0892b1d0433644938176038223ed001224a095474c4477885e1542004c00912510ede00483b680ef002403b44638012189a0bac00902e911760048462889700245f84449801212a221ac0091525104e0048c6a87eb002462443a180121c6219ec0092b7d0c860049662862f0024579430780125992182c0092ca90b66004900685af00248ed424d80124bfa115c0090741088e00486ac83c700249fe4109801204220eec00926f1075e0049272839f002443b41c580124a320d1c009202504060048100827f00243c640e18012078a054c0092cca5342044c59f0a6e14c427e89192aed) (ReplayFast.packedGroup 6 0x175e23984e1890e0a7c79c84231e61121e8ad84232275105e21184731e8d0bce2fc826f004608640d882cb058e074c440821711fe0bcc329881485633d8c48d8f4081131fecafc8eb28017105c1588023001649a4ab480890f7e011410e8a630371022620b82b10046002c93486a108224a1c85e800f0111110617e834501d60b2c16389f303a61fcc440441780461a840059231241619ec0e980b7082e011485e88ed043a4b6c2ed876f283a596220bc6a10016008c1589231241602dc0e9926904de1efc3098da10ca618542fb82fd101d0ac60058023009619ca109c287214103de551837f157902269f4883c8017002c270800b0046085c30b808902fa031a044c6a10016008c17e8311042e098c12195210426245c052877f0426245c05293a70046085ca9086a1069203ac00582c705fa121c1a0834702a6330418983110432098c1218411050602240d5859f20a23a0c141866d0c8620ac0ae80f681130a0c48b80a50d420d24075800b058e0d0429a8cf1274e008c10b952119820bf418983110432098c121841103ca07240e6819b056210ac3448531060e414404480f71d0502263ab80890ef2154207bc2830cda0b4c321882b1ade03da158c283014a03ac16384110d26234c3ae879f0c86414441582d301ee3a1473f84611d01084e350834901d6008c17e83130622085c10c82630822084c20b80c7002e0ac40d5843d09ae1a2435685d7062d0ac620886a10046098c188831305fa105c00584410562085c1a480eb058e0d0429a9521068e054c0cd81f72b4214dc9d28bb729ba2e723e2c7570ef218c44364441a14220c473d44179cda41948318f85082e41b2109c6a1069203ac00582c700460bf42438311042e086413184110506031c00b80af042606ac22081db087a135c34485d781e616ce22483f50cd903ce079843884271a841a480eb00160b1c1a084110486008c131831106260bf429a8cf1042e031c14195211982086413781e50336209c2d985d70e561e7cabb87570ef21c5c436863107fe13f439c82128baf0a0c2eb80a5082235bc07b82d385be0b4c5c9837f174d185e30b884e8427084c2d990972c5a42a2356cdcb19761ab46dd444181c220946e58d770d5a32c2005c34901d6008c17e83130622085c10c826304861a8420894c910d202f440e84410f8a0b4c005486984de0b2c47f81cb021520f6419839d0ff220f414290a110631ab484d47bf8d42104441888430f7e20f414f915b0d5a44ea42dceaf050e39ea427d155050e427a423d09b050e44ea421ceaf053e390a41ecf390d5a3cc2419c28305363c0c78c8e3f0d5a3c42418c29d053639347b58f0b0d5a3d1a3e2c29d05363dac7b68f0b194239323dfcf07053e41aa005c29d05363dac7268eeb1eda3d547978f0b0c42016401780fb0bfa1a6c1df808700161efc05288d089c31384141829b1e2d17467bc81030b450e7682682851e0d03de1008059005e021c3df87c5119e03dc85b9099077e42ea07bd205005e0164100862122ca341431f839d0566174407b87ae905708047c98f8b1f2e3e3c310869b0bfa0efc6d84827a09e39a47c09053082e412a40ec65327d2220405d88159c7219b2407ce390c811fe673d82851c851dfe8338fab1d52080402c802f22a64514893909f0c420efc07d877e8fd31bd422446a18bf21a849ba95688d431a8402780230bf21044188831305fa1fe49ba87e88ff34a7419c92ba8fd3008c93487f90fd20a7c7d6913b22ba00e489447f9853a0a6c7268f471eda3bac20b8f2e809f008c2fc86a1250e1fc402781af250e003430987c9043e029c33d92fb07ea37aa3f9c76f06e51fc613781d3039623040d34277a50e003413b47efa4f623ca3f4ce431e6200cc79c8e431e623b9479e8f2d0a2627f434d88f302b2496c42286f7102e0d5418f94b68f9318b4487416584de1e7c0b2868c85ef4fa43298279002e02ec33682f70cd24fa413c8017017608acaaa862d04811d96220829d05363d92350c023009617e4339d24f14c64dd406394552ad1185e141829d218117e612e80228bbf0b4c5c645d79cfe3a142338e7c8b673e347c884671f1d150622485f68a6b1d9416f82d31731138684f82851e69110679a829f22a9105e01984f684ef0cd411c4213a15e42e423390c483630d240754187803223b2011c5df0362175c01182771b7a061c9e294db2a36084c9ba84dd018e48c4905800d0092099443d859d082e5384320840a8427061c0d885d71b7a008c13b8265088219ec9b0859c830f175c13b85b30046061c80441e383a6072c0d541878bae09dc33d9455030e1a240d88dbd00460e9413780c7001a01240f194e10f6618bcafc92f901ba1364329887b0f6e05fc109819b01c205acb1785330cf9084eafc92f91dc219ec1d29317063a0db409f85430a6a409c80a90391bb240d20f1c02305063f942eb81870d1209dc33d826f10f605fc0ee81e3045618b445041e38bae21ec0c3868904ee19ec0bf81dd04de0e9432987b7057e51540638049001a4dd467881b11b7a190418e95ef06da08fc1a4813f0dea150426e82130336078c0b58547096a06dc2704213830e06c42eb8277074a36f433d868919e24dd4a2a80c700920afc43d826f0ca61edc18e836d027e05fc0ee86412bde003411f83490dea150426e80230426)) (q (ReplayFast.packedGroup 6 0x8dc39c81770b5610d2073c089087a1f8c03d40e581ca039c71e82811c7d08de5e48887184255346114177846e30545848c33179605dc61a423783de08da1cec4871eea0a0414c839d219515de3bc918f0c9e1c842fb45158b9213720c3c00d030d0bde3a286ef0bed0ace55694d9158d02260448263068e0bdc15980890016479c1d292bf031e06640eb44c3846238d217bc34705660224a638da10712002a159c2b301120254a6491e68567002c044867b04c20e24440427787fe18c2117c4c3181907960f7956083132b5c52e8aaf28822a6a044c00b061602220bbc71d0e75027e21c843d09ae4b2a044c08902ee027a09dc6ad01e72ae454b8abb2a9a296204fc00b061a0c3c04f80892a2214da04fc08925b61ea43b7878f00160e2493e8395061e0d1c1a48341061a099415f822d0462099c1d2837901e6479c0d2818f033238dc2b880e10bb604ec90a813d1ea658bc39c809f05be30846128189110d027e0f2809f03d2297a079c68f04ca135c0798177876a479a079d27d00160de48f38439034a063c0cc92cb0ae203842a2873902ed022600583950ca61ef4159800b071221ec186804f04ca0afc1a08349068e0c3c1ca927d1b42003c00f80f30a2a1984117822d043e19ec1d283790a6e14cc0ce859504ee03842a2885909ba202c04482f705be2f0c6038c092a9a2c0a17bca5b05ee07ac56342b380160e5415983098c2237aa159c265057e002c186834106920d1c1878389072a49f4027887b1b42003c00f80f3045e08b41d285370a6610e40ce82770a8a0382079c265045a19ec1d280f32c420acc3d481f70d2606a426c85912bf210d439c830905be3d4c60043099ea62b0a159c2b3027b002c1bc813d05be2c0c6008bc3180e30241848c0a827b296c5568ac9027a2a62079d2d101e5027e0f283ad106e20a404f8aeb26662a9a04fd4d7013e15dc2bd8ae483cb2ae45598a97157629641848abc81e719ec350866104ca08bc116821f074a002c1bc843d096e1a2426b843925960794385813f01e6150c0708739033a1bb424082df181d0796005837903ca03840d485450aea1ce438b86ed05be30820f2c00b03ca067400583790df2120416f8c19160a305c5e28c0f0612305238ec82128351c5ea6b86f103de08dc94a8c248de31bc437dc1eb14b105de37682df1842303c60d8c1f184a2f842c38176846f1bec5858237186d1bee2c29294846f08dcaa68bcc8df31bc4356d4d90d591bc65588ab9155e4cac55e46ed94be2acc5708acf29e22b6a356ca6115de04f455046a18f52136c3494673a7b204fa32cc3a508c64942324c04b29911856289851122f5181e231840a8bf30c2c00545d78de21bb42fb44e1830615c2243cf951efd114e67880c702ae0c5a220c659027d105e2ed8e36882b1c14383813e879b181c82190231cca1fbc80d439d8a2614448c14367a9520a5c7b18f4b08323d62169d66f052e40ec80a841520410ad620892f92bf2542a159c2b1052e0a76730903b0846405214dc881058d0a0e32985f684ef0e9415f804f1b42038400f815684273f9c1428efe80f70ee477d82851fc9013e1b380bb1b41008e3a08749027d002e02787650016013c011807b249e298c0dc9568822749a47a9400b809e008c03d9269001609bc1098113278a09dc96d920b0f5616747a98a8d0bb2493c14e41138426013c011807b24d2002c08992db0f560a0c42184e10b390a0e011867b0505084e027800b0426318a13bc045043a298c47f80190139084e00580230226013c96d87ab0cf6008c03d926904ee084c141c04b11ed09de03d800b0b39013e011807b250e003c85e929f24d209dc02793e905a60a0c14d82b4809f008c03d929f009e1fc49054277804601ec943800f217a4a7c934800b05664fa485882770ea620cc1ce824b0ff10bde5658ac7282e2b12159c02300f6184c33d83a5250e003c006800b0b3a11043d593730f92072c224813f25f609f438e866c853b13844214213853a0a6c7a38e4d08463daa0b5c06d02d506c605b80de80f7008c131807a82cb07cc0d3407b80f606c4005802302ca0d042f983cd00160bdc2f9416580f606c420b845302ca002c01187f90426108c23982b288a7105c03d81b10046085c00582830536114c0b2d3e901760592229ce3f1e32108cb308f1082cb06c4011821904de194c13c8615112a059220bc1b100161d821e6c5d710850bde011829d0536393420b8f6a85a71fe4109842305650ad671f8f1108463c62159cf31050a426a109cf39050a42820b2c21905ee2204329866d05fa38e203dc07b04c6008a03dc16500f606c401182170432002c1a085f3242a532442d8847090e108c10941658046098c0d88341001617cc6de909d00f706c40118217043209bc1a0807b02ca0acca6684cd0ede53249fd407b8046098c03d42b385a603dc168837b14fd01ee0118217018e02940d883410a6a54849f5800b043248542f985f90506090c188831305fa0d241a385d11982054c1e68d61209e42bc84a8d5d1cfa42ac7c690a50402188402c85fd0df61be407d869b00f602040ad815d077e08a43dc82d1056a0acc3f38aa30c9222221e6c3cd08a6432484c8e871f2658b4040872b070203da30bd2d30239114e2118e8285e719b438b85f68363002c0d882f30bf24f1434784530d19) (ReplayFast.packedGroup 6 0x3cc3a0874d0ea21d24001808900e200241bc8cc102a619ac33486a10d260a1425b84310f2e53d4a0894dd25d21d9c45a8111027e238c29b86dd0bae1bf430a8bc882ef4fa432994e302e904f60cc845281e703cc00483492ad901de0c7807681e703cc26b84b701d61a84ab180a388220224038800900160de4ab48cc1050a14d41218097066e46b40a980a303d65374a089405178e2f345c681bf06b630a2079c089001203ac9b0956904c2002c18580f307120a02079c00b05f6002407593610d420a140449569012e054c04a86930eee1e3c9fc807127d6063c1bb8199018e191418b813d10f9028e1428cc100160de40a994dd2a9a177c07940898bf202243478009052e05dc3d2868d0cea073c54580a3214e0a7c99a40a380122a2c044868f27224e3c05180172669073e04487a50d1a19d43bd80030c0a1a3c0048265039e53a41a780170be609ec8534177852e022400480eb037255a42f981770426479a0bbc009011203ac0dc956904ca087c14b85f30d1a1ea434784b7056a05da109c00b04ca022471681990426063c34780091bf60ed4a6485e31ea625c4120953101c10ad6142800b06f25364ab48347066e054c04080f2852f0a5c00487a50112000c302868d0ef619d414f95a9039f09940e78240853f003400b827b2b550a5e04486bb0012022407581b92ad21a3c26b8e2d0016479c1328dfb031e178c0cc8553052e0b5a14cc3b7081d022604480092ad90a06440807a8277118c20686eb114102261a0808881cf0da413c40e5860e4a22044c00b0616002c1ca80090016022419b94710502039407385f281cb00241a48cc101d60d1c0a983370016022410f83790d420a1407284b702765374aa685de81cb00241a480eb0d420a140058089066e51c414084370a6a1904184824110a64e64072957509761df214bd53108950a06005839505010a16a7382df2af904f629a800b06f21324aba82d102790a0600580090c8206640c78089043e0cdc05382d681cf039c1848f52845b0edc2064213831e154a0f2c5530471073e10f80a706620cfc075813e82ef2a2414c950281ab0e7c0e580d482270fcc37a40d5a9c6178c16b408986160992004c0890012079497d80d5022642f4a61807a8227079497d80d50012002ca61830b1dd9002600481e525f2022433d81130b3a59a426e93608227079497c8009246257e4044811303ca48c497c80092bf20ad43f180e782ee0a5c142821301ce107472b4009839e0cd40e78339011219ec35081e500124b6c3cf829f0d1e0a0433392f9045900260e7800b05ba0ce400442dd8cf60abc11283a5046f19a43cf866b0e8208d62eb813e801319840f292fb03b2072c0e981cf246208d433d86a125f202241d2822d0d261dbc28a82ef001108b600584b70712002c1bc84c30b55073e0f2808900160b740e783510799073e005808903ca4bec9188067047e1764185862d0bca0e941168eed039e02240f2923125f6019c2ab422d85ba0794044800b24624bec033823f257a17942f185d901aa07648fa867b08224be40cf924f050259740d280c719e24ebc015804d061e0bec9448395046e19b4807839d0dda08b216ec2dd068a002c04481e505ba0f3607582c70592019c1c8855703710b760f28089001648c497d8067047e17642f182dd0f4a1ab424a92da85bb02241aa41cf8e82073a0c3c017030d07960f2857f068a03ac0dc42db85f60cca0f2c00b0616079214fc3cd05b60b7455e41e58afe07948f340a399c60a7c051428198ca1f5a0f2c0b303ca530c19c81e5001619ec0cf8717265e0b2a0f2c00b0afe4b6c3cf818f01661ea43b8867b0112530c39a841703320a049e282cb176607940ec94f685030e9415f82808e6b02242bf92db0e3b1e941aa471781120ed48fa8f530872167220bd24f0712105a37ccb4729b22d7a378c031299d1bb61299422853f0a7c20e953b05323bd214fc297053e3d4c9348ce329be028a356c67b055e08941d287a5118a04fa2bfc00b0ca602242bf838b0e921d046d08017055e08941d2867b0cd60a1cb2c457f8112002c320857f0706368419a96668aff1904005804f01121ab41c481f31b4203542bf96668d5b194c336861300160c24330808906f20e2443d96590a2a12dc35685ab05b60b745518a59157a2abc55c871303d61cd22d5c5ab07991ab604484db09b21674afc82d28b57002c1bc8bf30b560b7c2528a6d281e299a2d5cb4914d22ce42c381ef283d145633d808900160de434993bf0f520794261c2db05ba04f20f2c00b06f20f345f98a8703ca0b7ca6e8a5483cb2d245348b3903ca2d2a243c1c5047d0f365ab82df14f50a1e09f81c50bae08fa140c32f01c102261a0808881cf3bd41428fe081130224918825d01ce02247ea423785320a1c3b68fde845b0f3414087a12159039e0738089246208b426140e780160e540734177aa820a0410995151c79039e044923104ba039a09ecabd15722a8c38986f081cf0abc112808925f6002c4608347246208b40e592f90cf60d2418780e72bf204f4344807b034a145209ec00b0d261ea403d841b034a36f429b813c81cf002c1878349055e089404492fb11820d1c918822d043e035497c867b074a1a8407384b70d1205dc03d410f821e00a20bbcddb0cc2002c1bc81a5122e33c429b813b05be))) (q (q (ReplayFast.packedGroup 6 0x1e542e740018f1a000434386890142135c218842f08221db400190bd27d2514c6d08187013200ac021848706761e8c1e38577082a1bdc34a8039001257940a1910080730024af2814321da3ff47948cb9054242041b295e50286449487690d51f4600e479441438ace1f5c82c8ff102863e6a2b3c5d30c42159a243c78d28a61db49f4865300021a1c3448003090e1edc18787bf13e60d52243c0010d0e1db43c693e9030e02640218da128a642f4344867306aa0e0c4f9831d06da121a339c0010d0e1db43c693e9030e02640219453217a1a243df83310ce657ba3ebc5ff10ce0f5a3d1c7a50006511403184870f92193c3db87088f1b1e3485e830b07651e3676d876d01421044000843109ae1e346ed80090f451efe050800109ae10c4208876d0f7e011485e8099286a0bf4a7c47bf80121e8c7fc8f251bb60a9488d47a3802a1e7687e895321d11e3694e82808f1707240d3456384da158a2f4c5e90f3914262c08920891f002424743c58a120f123a2c26d12151cd61368900899f09bc26747218012480a302c6510c09035615f80d48b0700242c144f7807a13da378c7990fb91b969bb88fe8c53144cb1645b184da21ca155c00905550ab600482ac875f1c843a24095886257da047c095011e000c014437780120eba114c66b0cd2000c2fb41c5843e0712100c201045106ee00481ba851707ccb11424f849e1fd2075cf731f120a2c77140018eda530c34790bd0eda1e2c3b6800126c219ec9c7868f217a0a0200ad1191ff243a4b03905c80030004001868f0dca000400180150d1d000634790bd0eda000433d938f05010006000835511061a3c85e876d0a2a03ac177829a80031e341aa93f90d1e42f43b680a10cc24ac431483290d421a4c3cf86410f4612c437892fb03a6072c1bb8001001216c41bf81a90aea08bc25292a319061cd45f7422f955e08bc60a400180020282378c6f11b411e3634790bd0eda000c6ed86790d261e7c6ff86410f621e343dcd3c50a291e3605093990132010c1aa868f217a1e8caf78389277d1e2e023809900be018c90585148eff2a1c5b641438c42050a056d0f5211a442487e80ad20b91df6792910908ca43f2246c3550eda000c022929d091a57d2000c43300020a7a3b6c00f24c50d46004835121b51d9606f80e087a701045f38098822f00f408b83d28ec345ec8c085111f610226001808882eb02dc0ba475d8a6614dc2ca84fc86bb003c1ae4753a35a1e4c61b43ad9de63b4a16ac3ad05aa492a13fc69b04fd1d1617a83708e6b1c4c38ec79510ad1c5e1b6831c8e1f21942a74089912a02222f9c7a50be61a322e0c79313aa1702382c66b0f3e228443687448dfb37fc08342f785ee04fa378d3f90d26566438e46ed84c21e32372c6e5052d1b764628dd28bcf3fbc2f390568d5b19ecaef468b8aa608f232fc25704a63982325c5610b41189e092813500511816308866d07ce1c6c007856e8bf3003494345f38cea19dc37845df8bae18c22e1c21f0476071605381c48043008440845ab887601b40b844678bfa119a2cecb6307022d1a018c70500610b7e30786da851f0b7c14782a11fc915fe18e940305f1159e7c190592922418200acdff0f4a0052184c309050100c622480308aaf064c29b40159106463c00a4535981e56cc6384305860a1b6a190c3212cda17da13bc6ef04ed0f4627383d088c311848844515a7d20a02230d0fd08c2445a268c9071d1d130e0048f1f1fe20a2c843406d80da052c207449587ca1912080c101021214ca146c28d054a3c62246c86b028e0d52233c24f0c4d115e2ec85e50db5111e24684d110c649c2056c64b015a12342238d9a84ff0ef413f445380122d1c5af858316750a4e77f82931fcd112e22a84570bb6003c10e4437abf2101c9b69430882f2044afc93cc879b2be45b68b6f0ad22d221d9c8490012571c79d439fa5b64e3a1cecfef21ba0954746437f8ace2f7c1bf8c188723167c29b436786ce302c1bf8bdc86d31e7c3aa436787020dec5f5435b80123ca4147908e86a7002486d4351a2360a8c7fc42898012354c1448d26869f00247fa828921150d3600485c2862f002473982df05420a3c7ec42df80121c3a16ed119083e43a211ac6690cd621b411a42d3801220b47f78f1d054a437a168c7410c9e19b2051c66b01450ad63209542853f22b487442978f3e19ac0834285843e029c120885d0be10a0600495ba842717fc2fd90ee82772ff41e48c4081e729e40408b6081d74f6c90540e78a8604fa044c65f0bed01de304860d2b92411a027cdfb0d75002e23391a880130224005807700122b9a005c089009e010400580e729921aea005c089009e002c03b80e71b7a06940cf868b0f15028e462870880f71e7c09d813e809f0224027826323cd013e3b380770112002400580e700f602f405193e9009e531c05b834d0be60d4c07580f306ce1fec914816f241103ce0048077069a17cc04486892bee04fc169816b02de0382073c2630111028e32d80e680ef0224004800b01e6028c10995691c5a0d4418583b300ee479a109c349014703ac07980a302a71e7c34640a381d603cc34781b90d4212dc26b80a281e700240798153072655a20a9c153001603cc3a680030cd619a446283ce82a7022404b800b01e60e440a941cf8ece08d20a9c0eb0016) (ReplayFast.packedGroup 6 0x1f5a1fdc3fb08290a86150854c817f0fe405f40eb801203aa11ac3a3046916be33485ae8dd71a5442346578dde2422294c64f0a5113c62ca84f081ab074c06a42c38cae0b0a32dc3370cb50a0e10582828bdb08243db42358f3e08d20bbd45302ed16be10485ec8b4b10442d242bd8c1e0af214bc2970d1d0f463759298878f16bc2ee9036854307440ec8868826f04dc1e883c704aa39041508e8c92533fd465c90e687a3002409b8cb921ae0a8478f41379fde3fc48008ffb1fda1cc4286869b07a1049e09b812700510a6634f82988f3b1e743c241858ca606149b2472391421c8c2f94927800210f22bfc10b0afd248e678938905f10bae175813e924318e4132434f869e436214cd26f087250dc14c491f948202f2161c2c329c524760b480930bdd246e38a89158d060b22489c579164d2446049890f811a00a228ec433087a019495740e78a3a039a486c09504c9242e2f882648a173ba47b3850b1ebd24261ff854a920b0044028958083bf077c3c487fa92030fec34084ac817f05f405f48ad87460cb422441db915a076ca2d86aa91ff3564883406380c60f0a288cf9f223a144488b487da3ea322443e48998962544c44c48b3858222cc3fd48f79ff24464749825511e744747cf8ff91a1e434a2d7d30b030216ba44ed5f909622272476c0431315182e008953c89cf182c273901d0bfa40622aec00302ea06c42ae48538692214a372c2c1096504c627f81308d5318ac354410d8dca043412b48e5a1da3e8c89289fd21a9236e2a188da8ab71d9c2ad45b18b6251c2467c52d119e13f22d8d2f90b610366b0f80d901ba10222d8c5b12bf21764a9448dda00241841238e988247048c16548db8ece1122467d1b70a6d11f623e90451b5a399a462d2e5176522f654f954d15c122c611e8bb2820304043ae48ad84ee0bda183cd9913fa35ea073c30701cd048e091932e84af4944165425384ae094c72e48a385fe1c8a450d2f91b5232220a6c5e524ae0532431cff121da095474744f989f2218c18e4131863a04c488a46398c72544a44ecee1243a51c244cc4af095a036caf545afa06e4c2c2f285ae8ecb154c19787648b634be4afc85b122420b12446ce511d1e3a2c27b8e9891131c5416448879f3e434c88e862921d121f6a8982392bbe21de03384b490e710049e642c181ae0b02436c067096501763b9805c8f0b2ecc1e643858ee20e12355c7850a9d065e0b88197031a0382294c73f0d5614a2073d68f0ac2039c4314869817e2192433c71b09e9182e273860b0c02462213bc77b04ed218e18390368a072264a194501990e140428685028a0314048c0485b8296153c42bc77110ad159e5c4856716a521660c0856c89e72d9c5bb84f31079215e3bc878105ed214e1a580008f0b1de43c0878505ed21269fa91f50599196e19c80008a07140c8bc413182625162235c6af15ea13ea1d0c46b090646c209ac135032a17ba1b6c8490d1d0bae32d836d05d60e82427c66716c50b3e6008c3b1586314c1678c4690932c9426e481594da188c2658b6c8e1b0edc070807901ae00a2249d33d169d02de05b849283bb077440a4699814e36ecaf48d2c827b031c00b813c8a7730d41bd8bfa83d73a447fa910d0a76439a0afc1eb02bd0df61be8ab88b83161c2e04623898e131453b45d59092175453b8b87165e2dcc5a991ad0c461c322eac2110f2629a459485d5169517fe0e588db035108a634c873d08c608a2127c5ff049d212653d8b8916ae13241e44847a7f6486cb0840f781ee0e0455e837b155513c627893b0907b2d346958b768eff20f43bf46d3962e4d0c58046c38d861b4c2fb414f85f251640a74843961a2f3c5fe9441188508be25d822e8d8f1b1c275c4eb0a6520f6543895714ed1496308852490671ea42e448318f525432416c44910571bcc207482782d612d2412c68519120374b0d42cd8d0a0b32410cb59084329ac2648b5e883f41042108ed3083e3ae2210c425084245f240ec469234d0b3606e82cc902b1c942fb480f827e118c37a47f9801243bc86b82a71e3d149629283e28fe31fc462840fd81f603f489647f5a4fa12c23f9cc0b180e15ec60247f19a5630023f7d2c90ead1f9e5d1822116a512ee3f384c909762ac23f3ca1115710df6578837d154d1c7e5d88a8489c7339c271871f05f11f7681a8f7b0a1640fa3ebca7116f62d3401b8b7685e30bc4abd478b8e861cf40e74583981e31c42c18bec8ae707443c5419d833a064c0704183830615ca3dfc199031e03823d1cadd2a2502b623080ac8e0f00f496f427784ee21b21e9cf9921ae438427b90cc80030f4c0004455a41655a2220c44108a91956310905a804f1c1c01344418caa11023bec77d01590416082959686434c54190478d8b3655fa38bc7231b511c1e38393811e551c1e23484711e3d19ce2cb81ae8be74be493e8c8885bb0b7488445d38cb64f6438b827c8b9f47d421945779b521c8c66645018a02470a2b3c37d168112362438b4d29b22dda243cb3d169a0df45bd4431a23a43a42869116839b07340d340318e0e00c220ac8b309650f1e7948ffd054243721cfd0e721a2444427b8f9c849341641248ff086cb13dc7f6409980123fe479282a121b5000600080990287000c2f9409980021e343b680990f560e7c0dc4099800250d424691e68073)) (q (ReplayFast.packedGroup 6 0x1a341e784410cea19dc1aa8219099a41ec36394cd063a0f4c131837f173e32a401344338d1a4b6c219421984325512219d5af1db5091626889071cba091473743f79cee0a44746425384a63aea015cebd1d6a11c47224015802a00ac131800904c2090c208825f9ff243a43ac825e87ab0f547f8860121d90fd6240843313b21fac3f680070f6a0fd487b83f720bd10ce2198ffc8903438c82c83f710a22334a4d90ec88673fcc7e58dab293510c63d2822887eb18fca4d865487cb066c2f742358cd619a42ef823486cb061418b432d8012043214cd5e5051109de29f8587108d095e0f786fa84570e0438e40a3993a142464c402b802a0d2400a800300561e7c334866b071a10f4343822b01460994188800306260c2c29b875704ee1c6c433922f04670024adb40a388721e7c45580a284570054001802b0f3e19a4335843d0d0e1cfc051826506220bf43a5872b0012221a051c439013e51cc17b402b802a10f426b86870d12136c21c86410486104419b82570056028c132886928e608ac09f85431aca0c142808298814700ac12b8015066e10f4343868909b610e42d1865104661d9c09f8543001235942b595b68057095c00a843d0d0e1a2426d84b7087200ac6ff864104861044001864f0b4617dc13288690c1e18e4051814f801210c414440a384ca087c3bc8347066e090c33e864b029e153c0ec92fb1c6e00240518303861a0262051d5e501461f5c2c180c51e3d095e00a843d0d0e1a2421c8243082213fc12b829980120a2687487a11ff1095e19b83130622168c299864f11b608ce6ff8767101d08aeb2f865128d61162086c0a31fe23e6c31a90ce81471e841b2900080570d0400ac01500561b3400a8853002a00ac0018313061e1b0430786f70822190401882831b9632b41448698805700541a58927002a1e94001802b0cd2028a015c0150676000426b86871b2a1e94320843929e65834207802b001a005c65492870a2900ae32c82ca802b0054001810d0c1e00ac3c086790cee2254351843d000249d466c41518f022044199815107c900ae00a88c700560004086830f062a0c4c30786411bfe08cc0edc283062d043e3b38222821b04341ca8015087a196c2e790bd0a3a10cc086866b0cd21e7c001831d021e0ffc0ed907b0f12216c000410f802a10f42198065021a1e7c114410d805604340008015026e42f41198159021e196c2e7838904ae514c1154257a17a1044918956901d748e4075422b82ea3682114c3e50d25043e015810f026f05b4000410f8056196c086835502de42f432d82331bfe15fa086c02b06860002073c2230dea1502015c43d002b000c3448687002a00ac073874b06260c5414c84390d3e08a2073c02b0006039c086816f02da023404990bd04ad0436015812d005649bc07385e10029039e01580150ea2039c0b7816d011a024c85e8233099d039e00186870d120054334866b0e7e1d4401584d7087204b40e7869f027e0bdc23186a9081e17e418e402b802a19ac33486870d12135cab1800300020d5421c83a30f1608d42eb81cf0c5e17941ff822b07ea1c6cb08829b119e13d4ab495b6802b1a1c34484d7000619046ff802b0c1e1ec433686db05060c4c18783150602005419c80e70a5e04341198316821b193c21c869f0892150c40740e78006146c073808d012608cc0874015805637fc18086410c1e0a0c187866d02060c4c36d86870d12135c26d9563096e104400083551a0610e4224810d06621bcc28d829b081e55a465485d5002900ae015812d026d0a660b7808d0126095e1198374849f42f4101c177062d04de015833909ae00ac09b84e702b237fc32086872ac61044a7980e7011a08cc127838911622204ab480ebabca03ac10184c2849f08cc0b7857e846705bc0608303123904de32090bd01cf07cc14c402b8c821a1c34484d709b6558c25b841100020d5421c83a30ac200ac18682ff021a039c127965f0466103c0aa81350902002409b424f86aa0e8c010840f09f232a4abf410d800248742728257081e55a400b8ca91bb61e72015c4d70d12558c1aa800108721584320868709b612dc208824f05f6043429b802b1766204412b9569086213ca015c4b72ac6136c20884d70d121a1c0008439049e0de40868537065a0bec1aa856107460c7c32092cd065e08f4b2f848119e21efc38a802b0002123600488f6865b00242188534821b558c20884b709b6135c3448687000210e412782fb06aa158418f8641034a015471d832d17660434ab488f2865b0e8c21c833109ca04fc1c48528849f0d542b08001065a14dcaf7831d176622b417796591102093c24695691f4d15861d18641250e184c006882d0cd90cb61d18dff0c8220acaf7831d17660cb445682ef027e596439485612ad21ce4299841490570e8c9438613001a20ac2d944a1887205c423184a100d922c619c83950712190411f829a860b183c18243658f420d947b945d5a39610fc6ed85d5002e22c2484c08d090922f60e28240821f15cc05f88d9021d21a604f8264849f445c8e2907922f63b4485a824e84bf446482e862104bd211e29f857918611476aaf851c8ddf07b498780e886370c6c575884715a90c6e377831a908f160457847d795c622f452f47b7a2a6188483346ef8b0e15e45764487857e06c220acb67090e) (q (ReplayFast.packedGroup 6 0xc74111800504860d24132813127d60afc17583210f660e440b584e30a661eec119413199524be449186be800b088c18e81310f920bac00241319b7a4f149f5956902620a2203cc6870d1236f467884b709b2047c91b81f726064c3421a81910c821ce403c8f53059d001643e92f928d208e400c80048477435474582551fd9071e2d186410fd1044e0c281c706720d1c99781130d120e0c11d92fb079e1d041c581c52cce36821e7c64110c20faa11dc23b10ba170a1c1c185038e49bc0b24113830a071c997834706860d2c19c815908aa1a243438383002a1844934809905f60b4409f81130ea20e8e288811a8707071c1a18347030a4cbc22a926f00060e0caf28289061605921c1d32f24161a1c344926f06720564308966108e64ca4007801109fe4fa40ee82f985f6046a089c6411bfe044a0eec31d04460be40ee92810c810a26b148bb305110dc693781f9076e0dc208dd05d023644621b8c4d903f250dc204432d8a660cb41c8813e865b14dc294853286130a0c14041c7838e0cb418583950611071e0c2832d061638ec0e383712ac6005417d830b06f21a240c284b707060cec38486e709ba0e8c8fa931f071217ca1d1cbb3278a55a4b1486f887070d5418f848c86e3090c1d1432d865a0dc41a0926901310dc619686870d1206141b8838324d20cdc1a48215085618440d785730b3e16ccaf9854d1bfe190437a4383865a0dc421586110d0e1a240c2800304460e0c11a8355079e1b9c0ed4235863a1a1c34495ef115a08d43de43838d0e1a24111831d0c220cdc4868317050618b41754371865a11cc04c432daac600540e386870d12061404c82fd07060024943800f001a184c25b81af2c5257942ba85b321b60cb43bc82cb27d20dc42cf8366870706140e3809905fa00543438689066e0d240048613096e06bcb1495e50aea16cc86d832d0a660e441fc859f088217441b341c7838e59a4932830b07064d9414041c7838e1a1c3508689246e4ca20e3c1c70d0e1a8426c8689030a002425b96292bca0e5491b82ce86430024af283f6838f1a1c35084d90d12061400184632cc2071c34384d90d4259840078ddb0d1211cc111801126520c842e48531039611b41aa89051b2a16b2236c31d2bde0bbc33f831686431a1c350932908e6166418187bc838f003c6ed847304460c7400693290c220cdc1a48265120a57e423685c90a624c5c0e381c924ae0c84329872488db1844b2d85b30ef218b42f886f50d7a1d12165c7790f920b2c14d81d306e5118e34386a109b2061400484b72c5257943c6930d059d06160c28049299204d40d0952103b204e49d380150d121a1cab192fb03b20c4498184dd096a18e41328455176658a412f43038ca60c5a0afc79702bd0616188830280df1374334866b0d0e000c0c2844b278a01bc455807a88971374220872329c5110626e84b50e4615da219c49316650ffe1ff8b4116e62cbc43a8b8087ff0f2459c8b291696145c5a84331827e0cc42f843f7abba0a221d9c46d22d90ebe8868ff51d2218dc87943ad8a324bca1d1c0092bca58a41444087823a1f5404341018a6e1eec43281008723150c31586a70de90cce3b9877b0ea90cb6600890318a100ae763802a84a7094c43142938fea212203bc07724b90a361fb8e968493149c12491890c06461a124c5fb0bfa462a081c103049109fe7f790d70bce1e82005c47f001509d67a98b588437182491140ff843603fc20e85a884e7000c2424257abb2197c1d64249875e17da10dd5d105260a34ae8421981f609fa08dcff921a6046c7cf41b1801244620a8c4a504ad045e252811703ce2ae20a6d0e920ba3c9447791188267000c43587650665045e25282571611041655b8ab90af62af2075c56701c22d442bd8b5681c30dec1c08b4481ab563c25540898d6e0eca013c027002a1a3a013c089026604143b88027029611dc1f94027820a1ddc04481330a6e16540f983910a660ce41a1834702b2135c27f80150822495c00488e504260534086831d118a155c0d28169011a024c070849f004e03ac0d880d50e2a092407a81170cc5053629b85950a66495c185844b07a6477c1bf802719e2493c2ee875c820b02240998533002a00240f9834702b2135c2088e2d2c1e1a3496d84a1123a023404984cf0aba0c2c0754089aac6135c00a8003027214dc299859f0b2a04141d183370cb610e40a887710ede1dccacc814d09da13ac0aa83ff01120d4417d81a5033a008402a966a81130cdc17e830b089600840448649001211c486d40899112086c044414d8872495c04f814d1a2d0546082865b087204e42998015066e0e8cb07868d25b6118c33a951302a20bf430d907a820b04e4ab184ff0822041418582fb09ce08643d2835504860cb210cc015020a0c2c09c8537034a0e242194105827214ccab1801508821dc43b787730f4a0d5410c8273085e09841318631063a0414a2c907b011e09d4b154273802a558c22087a506aa08643bb876f027214dc2ca859f0a66135c20880030872130c27583ff0a8a17dc24091df2c5609cc17e892089030d54a2c831d042e0f9424044c38f4a0d543bb84d7002a104492b886923be085c2408cf11952055c1f2448180120ecc1e9869508e3009c1bf4441802a002409c85370b2a167c299956309ae10440018e2d286a) (ReplayFast.packedGroup 6 0x8dc2f7859f027a356c64a4237923255dc334866b0b3e33c43cf81c9032a066411985e5254e13f415d413d800608dc09e423380061b0c11942bf8092031a154c2a90b0e244a150c1a10eb5059e3b38166853f4e9c00a429b8012171c79382a5223d0a6601e811d24d60f6209fc8830f524fe433d813e852b1ea4978410b83e6000c0b2810b122249ba0bdc1f3000606ac0d7926f016205ec020890e851f0a3c5c4858116d90a3e2bc846e851303649fa4285895a0b0c25742838f320b84a37427f8c76189213ec1d9026a17bc020932e84f72b0c61d8c47097a0b3a12fcac31876132462840df9dc24fd406f424f8ca248cc1f393290cda003c298859308b508d620880ac8467088c3ab866c8447193c179421990164422105c00527d1080e2af8da883f31e1c3b641dd903a471a0edcb3907922d020eac33302a5073625687fb085a4cba0e3c1212961068e0ea81cc833b07b40744187959e132c6384081810229b20c2c003002200646788374821b3e840864183808209320b5c47b247505460ec8826829b09e418b41319fda235482a411b8c7a137208bc0310d19044e34d80fb0c2d03ae26c921081cf07a46a640e5a40203b204dc20b028e09f413d8715082502662588c8909ae0362002c6530c260e940028294812b026404a824300620024ae6809b06220c4c17e825d073e202c33c86930f3e168c328829f0299026e04a803101320024ae683370486000c132809b0cf21a4c3cf86411bfe037c97c93bf096236a43d88299061a228a06fd47110da090204dd5cd101657e47918929018a0eba04cc09506820d2419b834700624fe444187a909aa04fc22480090cf2169404c85cb0b450266132821f0be2005c9f48ddb053e0a3c421409584c20d1c9a5824300620254004825e812b002416e40318ece00160028095002a026404d80e506260c041878005012a0054018865b01be0d1c07392f9278a1a1432991f50895039e0028095002a0394187831301cd037e05080df04c24f12073c0df068e080a06fd4c701bd0396002809501ca005401884dd0cb6039c0ac8343068e05b485e80eb05f61d043a481a3278a55a4af2811a81d7001404a8031002a13740738347217a0d740b4816d02de0c7407592f901ba0dac6d040eb812a005426e80e7068e093a073c01501424d2ca6382610f710396002809501ca0d1c85e834302da056404d865b0c8238d49e281772ad2579417c831681cb001404a8015298e026c0508261278a4fa49a5828081bf4fa418b409b8062001404a801509b900c60028095002a00c404cc0411952026c2b2407b8fde0c72018c005012a005432d86890d0e13644298031068e07e40b6816906ba42f42e49237261a500c18286411bfe3684948857f2462067402f80de806313640028095002a531c6ed934b0c161a1c34480030062183c22e807b0dae1d2c39e866905ee553c072823280f7183c037c641061100c600a80a104c24d2c018806f05360e2c04c4031802a4d2c27394c70142098412188530cb619046ff884d00de0b1c0c388ed0ba604fc37a8539001200c2037c0152696531c28a4031ab8a0fd2002c4b700060014187830106260c54307806f195201ec01880150856517434393a7123201341da8c950dae1b4428f885911b20dbc9d786410cda153434484d70fc6558c004864f01ce0cc419b8bb30f0a0ffc07590da806301ec0378ca9000a50ec26e868908ba1a1c018807b0d0e001422e868906260cdc13285af022500c6ab1860f062a0c3c00180310d9a1d2c39e8669039e0d549378c608063183c189830f0006190433682830062112497c86db0f9255a427f8bb32c52167413f407b800a000c986868908ba190498192370062524a037c0050c1e0c54189830f000601ec19b834900de0054215868704ca1a2422e85af0bda1b6c32086530ca20f7428f82a101cd044e30780030c8219b426e82830f62193c97c85b110ee17c203dc0050c1e0c4c180830f00f61b5c3a1873d00de005434392f3027e0034165836480df001403d811306260c04187806f062d044e0028313061e044c13283030bd9044e002830f24ca183c00186890d0e01ec36686690e961e2c2e481f906a901ee002845d061e183c189864103b500160018185022632a46788005002a1a1c9d386111232013448b88d9015e1a2403d81a5072a0b443df85311bfe04fc2b8854709f901ee00280150856044c34384db0d1232a4001804d11b20ed43088cf1030a01ec11a81dc80f724643438917015e12d43f19563014a0ed49d380c1253e0bf42e8834704ba002434486110d0e12dc330800300f61f143de86431f3e3a4c88e911920ba434c87a802f0bfa086203dc3cb0aea167c86d837f091221c443787d1116e01ec0a885bc80f7045c1be8bb501dd01e619b8284800b044c6de81852ac600140d2830b10620e540cc8389031e14dc26e864110f64be403c868b066e0b5a03cc265176655a4af28414800b044cab18dbd030a12dc03c84dd000a0cdc94f831d2bde0bbc5d993c52ad258a4229400582260614ab1807909ba1a1c3448dbd19e232a400180050c924a7c17e804b0ba20d24a9082c1096a0cb403d8dff026101ee001807b2aee1cfc21a82328263000c2d181c70c9e11242a181831aca08ca002c113030a558c03c84dd0d0e1a246de8cf11952))))) (q (q (q (ReplayFast.packedGroup 6 0x641598649027a1cbc314402b81fa11cc05d8019000a0acc18583131dbe3abc75e81011d1218a445787310fa6485c76c888510964884324802b1b52080c2aa81c11d9d0406189800500323b7c15980fd08e63af405d830b1d5e0d64a5e8d11103503f600280191daa00641858ea9082202ec00c82b306160c4407e81010d361cbc00e8103021204f61538e44821357cc0d7401d807a144c00e410380320014185864900120a32080c01906263b5a07ec01905660c4c76b8ecd199e0a4472586491d0502fe0cd80b50abe518c084849f0bd6040205dc2fd0012434a04ec0050d1d023612e91f48113180c304913a80af1d8430a850f239101163b381d6806b00d407d869b06b2375408e401984c600041a1826324d2196c95d80450032104404e961300be1154ae2401982de05a40ac80050626098c9348249008a0acc18582fd0622081c00480572bca17bc04487f9003205d4955808d01ea00a204dd17f052242a202bc3071b9500660228263013a006400b821d0bb60014000809b011100160f08313017649a412e80050486015c159830b05fa002474c8e771d1a3a2c7358e9506b218842fe94bd10321ed4269863e817700c402b82fd06260c4400495cd111902a67588e9f09ee3a6a02bc0310d4a015a052ca6b097a2d6a02bc3110616184c05480a5250e003c05d800d05fa0fe40188057002a0c4c07e864107fa102c40580be81fb0c2c18880a9035e1d1c39f8613014a4a1c00780bb001a068c1fc803100ae005417e831307fa202c30380bf80e204f205dc6510ade19cc33640a98062015c00a807106160bf41898311253e19241a0825d0ba202ec10b930d0152107c2ba80092bca1fc205dc01500d614da054c41f00120f4c7d090d30f86423200ec21b0039029602b8087802a025202bc207061649a41a08057274e0bf430980a504ce040c04389190062008c00490db08c20dfa043c2fd0c26015c9d384ff1b7a0acc03895f30062167c21d8917195219b43208451081e14e401780fd023a1f4c4428009222651348694057a4d2090c052826700a60acc01780710c260c2c17e8311040e00c41fc81af075a4b442cf8473087613fc0558641082202fc44183fd0e1e103c02b8eb701fa021a052d26901760acc017831304ba0014052803100123c3484990492116109405440a5800a097405d861305660bf41898919274e00bc48b80a5004619b43218009210642248499049040a03ec34d83bf0bfa4ed205dc2c3000a0024847400586160bf41058005006202ec9b293f906e50b0e159802f04ce0acc18582fd0626002486a90dd224a03ec1ac835b297a4e9c40d84ff28fd040e7bc86410205078602281e08577197438b8e36856b098c00042b3862200247cf427d9d3e0a4473e426d865e0792127d3710d2e0aaa11cc58d262d058603f82e102c108de2f28339047d02e605c82c108b108d62cf85970d5d04d63b3813481d71ea407541c789ae20ba0a2c145038d05463c0815081af035cb1b406780ce121a104c23f0bca08242ec8915047108ce0ca876709510866136891a822f045c34941ff8cf219d440587bd0029077e622815d8af630fa0adc54f0a9a18ac20540f983e60dd2055c6111b0900ee340803b095a100420284308077077c34084ad0c5e099401d405980b21e5c3cc8c0680b3316c3cd8c088077077c34084ad0c5e2ecc0ef86810ff6072c0ec81710bd2032425684010c5e0fb4480874f221244647cf90fd1b1a3fe482e8e93084a00ec1df81ff00b22bdc5ae8b6102ba056ca19889b0fca02ac07c87af0fd61fda0efc6810ff6072c25684051202077c2588219050209f495f40258996511c01242198d02178c05e94e30ff507ae1c48be48213518c2af85eb093e13ec0cd8108827f0104a9040dfa3223b3420e91be814f533c08c40958062521404a406b81be00c41a384ff290a0254053806b027e1f6c025859528d212c4004880b03d5029e95f805f00c21eea035c0df0046085c10f80a7012a086410f80a700ce01ac3dd421981be008c15a82178062000c1328dff0c82184c2d1831306220bf410b81070ca21ddc3d4809519e232a4459840b101604f67598009073d037e19b861108e60f9ca2b800d01be1dcc3bd87890cf6242a06fc61128ae1494b2d84731b7a0d0419b8031027a0e9409f8265110608c410c80d901be202c75b841b069a0de415942198c22152c127889c827b18441f3800d28ae11cc19b80230e31038e56b8a5d155e4894568402381c6008c018879f0d2619e400485c50431008e071802308e619aca2b826507ce003439f821f014e1e7c19b803110fe17c2011c0e300461e7c04a80310f121a4a097c6930cf21692071c0150062038c18894a30cd2000c33580130a56008c463867b114e0174ab9828081c70f7433586690f3e000c36b86dd0062234c07183ad071a041c9fc869310fe13bc3ab96050dda0e2c18593f126ca08d2071c669000619ac36e86d7004614c42c986690cd600c446984110f3e000c1c681070d2621fc91786b10dda0bf417a93f126ca1df2054c0e308cd008e3b3859f0cd619a43cf80230cee0e5411940238b3e008c6de81390dae14da011c0150b3e1e7c48b8919009a02bcabb82370bde008c054813d025e05ec3a685308047167c335866900061c1442b86570046148464a413d809a) (ReplayFast.packedGroup 6 0x19ac3cf800500064c342cb87510e7e490c0538693023a05d40e7802f09ba026410340a7801219e4343867b2722202c1a740a58f3e0754707868c80c304cc054800500ae09940b680a7002a001402b80a904ca029403093d48153029c002801500ae090c1308031012a068420f814e814f04e447a40a5802a04d404a4085827a08fa02bc39503aa015c00280310cd201761ca8003052e21fca66814c80af017402b8011072a012402992c900960134006872b0f3e0da43ab8031002a08d4004869310fe029c09786770cf2029202bc05d072a0e4c986800500ae014c05485750b3e066c3cf8133006253249d3818d124600540eb8ca9018e0d542f2810f020253acb3380090296021433c808b014a574a099c39503a902a61ca8057000a017403dc79f19e201ea053cff51f3a23fc888405780ba0e4c02b812d0062029c1aa405d8152017405781cb03a60e5400181970342049417f88c1070a0b040994197815201740ec81cb03a60e540eb81aa815301740e581d3072a0e4c9868041009a012402580532bde06ac11a85750b3e2ecc39c80091079017619d833919520e540018393261a065c0d0804900ae356c313805d2a42002401880150c8a0e6c40580a8832f00141ca805305e20cac0e096770062000c14b4057833e0a8201ac76100ae00d47e0418784be061c26284c715c106460049108814b08f404580a516b1048625b88c68017002c090418d8062063430787a500061b04083418d8062029a05dce71017501962178065257d017e9ea806100be08ca0b2c0c51901056e0048d9082571c9cab8400b80160ecc8bf412183ba45ea081c121080e040c0bf9266802f003400b8908821707b490c4069ab0e01a206fc16502fa042a034c12b000a07cc03480df068e04048f34149800a0b4a095c6910f521a1c08b41018082064408041098f521a32034c06901bf07cc41940698b36164406f814b00d215445cd83d107e5037e1a5812d07d649bc06f81f30b361644084812b261a00141a3814902b64d3c994885507c2142c3ee82a52381056e39c84571a6205bca7587c11766129c427827482930e9c1af827a81bf04b40f9859b0b22042493780df02b504ae2c8859b261a07cc1a1812d07e60fac9378109029204ac0c680df87c60f842ec816f01bd0636986859b0b220d0c09683f307d60524095815b883e07847a9412b9802300c6058c0517860e1c371889311be0d2cac88c088243044c20441098a0e4cbc08440698296000c0f983eb032e0484095818d00d20b040d6815b0bca5a3a10ec59b1829086e21d95130115085e00483c8805307b4014420bac4e5902103c8bd04c907e63b381f8840b1d9c13641e58ece1e0a05bc767016d060e3b3818283c31d9c1b841978ece065a0ebc76707c904ce3b3813283831d9c3dd41ad8ece1c320d1c7670f7d05d63b382f682df1d9c11641518ece079209fc7670fb104f63b38552823b1d9c2d941138ece0eda084c7670679040e3b382d882031d9c12640fd8ece482207dc767050d02fe3b3818b0c4e06541db40358a1e00d205ec1e726a902eeae98b6316b2161c5af40a981420f3400c8ec8813b00247fe82a32245026e1ee805481231e7c1b6408d8ece17ba045c0050e050226a38921d2595021620881ac80a7001418e403da7ea02f414240358a1a3f1a017c76700820f9409f8151261a1372016d2f3004619b2015c42d002900a631d8282803b090c6df8bb28037022c04880288033090cb2b8083010a2972002c02f0566006c01680bb0d3600ac01e872f003a014c00c80050c92026a00ec02b005a00f439780bb056618a4017800921d90066002801d0566006405d801b005600b40178313049245fc04480fb0a261c1c14c80351ea6108c2c583a128ca431a044c0fb1ed63d1c28984230e0d007601780bb005a1a6c015801905661cbc15382b1003a3d02029c423003900be15980bb005a00f4301821509fe006c017802b0e5e044a01ec0050012446a016c31300124472015c30b0626455c05480050616455430c805307ce00ac00d830b013a10ac8a9913f005a436a015c30b000a45541858089005611cc89a402b8112180c05d82b3003600bc185803d0056044a01ec019007a191c05f843b0c061cb421e80bb0d360acc00d802f01f60814185821509fe4bbc08e831f0fa602343db88bf07824544af9914e817f00f4159801b005e02ec07d830b0152014c30c83e7042a10ac27f811d0fa602fc1de913e817f191c301869b040a22fc89f861f22a502a6044830b2269022605d82b300360c2c3ba84f6807b0c2c84f86491e6900ae27f82152269006e15980bb01f60064002830b05fa0c4c07e84730056040475880891d3e144c00d803d1c860aec7518469053100f628980fb09060a6200dc01901fa11cc18581011d3e0c4c75882b30176144c002808901f60a64015830b0202006473d864701fa11cc74f83131d620acc01e80bb0d36006c755800501120bf423a848308d23a947218ea3017e3a9c7588e9f0a260eec34d8cbb040a066c0c880a9115e1f4c44288bf289a187429c83f1045a3a8205fc04b0032040418580fd08e63a7c01583131d620acc01e80bb0d36006c7558cbb0622081c05f410180320c4c18582b3017603f401581011dae11cc397862904f9040600c83131dae00ac07e84730176)) (q (ReplayFast.packedGroup 6 0x2242c384c5159502b60e581848153060433c840309d24fdc2b687790ede113c0e181270802110c57f8530811316d425b880b00f62b642c28acf01122afc33c80a903e6002408c93f927ee038a054cad90b0a2b3c55f800900f616d40c0880b0cf215d425b86930d1e4fe49de864101564fdc0b791d6811319e41d3814280f716d4017810f063501de5b7808916c2002403b8b8700f61eb4034930d15fa2e2c333966914f22cc406280cf015248dc5bc408980ee2e1c0fd807b80ee2e1c9868b8b00d22bf45b78b5514f207b40048667018a0e048f593ff107e2e0c3e7948307d212dc07980ec80f321f49e2407794f22dbc26481ef005e2e2c03b87ab23e64b545a18379281d01de53c802f17162dbc2648b550012084203ac075019a5902011c07700460d0419a8af9022e022a03bc3450045009e00c8e9280472c140118b1f0f362974004923b107e22e41e495a5096e2c5c33c88c700462c7c5828009247620fc45c8a5d0f36569458b8d2b0aea20ec471807712aa2c8c154858503022c6492080270d6601e40e38b2100f6504c58d402792aa01dc0118b1f160a00241e484b71a5615d491d883f117229743cd95a5162e0aa459185851632009c0c09241273200b41ee83db0646138406a84f1089a02e41fd407b92aa15d415484e90cae01ec1ed86d90a5901e632082bc80ef008c58f8b0514ba00242c48b0c8047008cb1f8b1680472c140118b210f321ea452e81ed0012122c0688077005a351c41f883710f220340448411098211cc29e810b00e2030496d80790da6099c1f680fe811301dc01695a3161901de58280231642022458684db14ba07b4004863d07d24c349d68b19163a2c8c2ba83810d7201da044ca5d09820344582802316421e64004820a80472974582800927522c3401184b709b22c5c04486e916360fbc0ab834915f1022601184d9162e12dc9d48b05069229740688009003226f483b8b2280474ea4011868e80f702241544023961a008c3d28009025d01e652e8b01041a2c5a037c07b2bd500b60188023805a18440119457242a3ada011c02d000600248848611029a01e401180c1122e32a401780af1bfe19040ff8563020e4d845d8878f045e033c3778071087601bc002892080df08f405640238c2201bc21d8a0d000a0a046f5887f004605da037c06f005901e601686110cf21a4c3cf866d01561144447891700df10b475b40479132022a016c00502ea184401683e3242a008c099806e805b00140ba82430c2206243cf887f004600b49798e4f001a011c18b807904c9062630881750822002488480ab1bd606ac84690fd088e06220bad26903462b6430880ab0cda37fc326865314da000c00491090116041c9b0821f11321ea41178acd10162b540f88377107e20dc45c880d2ab6034c567817507ba08646788280834729b400486110346515c55f808b10fe18e4aed41a38f3e4fe4045887f038a544c996843a831318441218189005a21fc6f54189841e18440d192f31c9e011c18b826506f2087c1a4834706820cdc0c441a3800600241078611026622540d190f52b7651542168920835700240028ff88347245c1dc402d8c224fa4329800f005a29b20cdc0092b79055e06880830fc259043e3875f25c504a6a64819f0a09004ea518012802300440068347066e055a056c08b0efd027625b888f1015022622193f680ef1e54222869c80a31e44aa587368057002404e90dc8027005418886110156000c0098641111616fc0288009011200ac3d18bb300ee445a044c051026e10ea028c0150c2202ac6f5841100a210ec6bf80090159014600180150c2202ac0098dff11ea37ac188805127e204a4459821901110206299925700a5013e02784388033595c00c808115f1065e5ff84bd155905d647d871e80ef0a3c5b58077170905b61c0837f01ee132429d416795a230f42658c7682b7188c210414d802a184400186a11116173426d87a90cea528c0e4814d0ea216642c78a0d25e608540068011045211ac35540e181c253020a9c1d30bfd00869e6921d0ab61abc01081fd082d05363d4800309b61bf4ad14143a6c22aba09ac2690571048e104808a813f0394a9540778b0e2e02033c18d028500963cb8024809f10ac00a814d08220014027824300ce027c0d2830f001201da04fc42b000a01b600a835080cf005417d8350809f04d4217842b09ae32a4002804f00da558c00a809f06aa055435d835100ce068a04fc015286a3f441a8406daac60054b07809f081e09942f183552b32596413c86ba809f10bc21584d7029a0014654801506720d1c1f583f323ea01b48c681230bc6013a0a6c42b002a0c440cf8003017e04f60598504826b1e946548135266a06343464135995206343d2800309ae28d438486c10d9e1332099c0231bfd045e35683550f56045a052cbad014a2b1a08ed1ad0e01017e0b3805e821f132c26481de808b4afc0c78199008902f6a6485048153131c05e889f2af1029e128824b1edd0296067810a8133000c44a407b855e089434140579ee63e941518faa80830104046402f805e015c30787430d8a000c44a811680c3056c47e405d82b6230a02bc153005e000c36a402f872a0754334802f000a00c402e402f800a018402b8395066e00bc03d407780ee0432017c0a500ae008c14f8ca90cd2) (ReplayFast.packedGroup 6 0x5c00780f906724cbc2428347016608240bd80090006003c0f98017061e2364989800502b20e8a007c1f3067201a4208809307e605c4937800500220d0c004800f13ca0a2c0bd85e12626013418792e5006a14dc20a888d11ba091409884f700f5003e04983f303e605c4008800524de4cbc0078017067200a4a018055034e0f7c1ca803f00a602a411f823700de178c24c4053a65e19fc76d403fa65e00c4055864107fa16aa014c09306860fcc0f981710022001419c8069034a01349728029005e168401f83531766038201fd21b123e148a014c1f30672024c1f98171002201349728015005206942ba8009068600141a580690b2a167c04086b3007e014c48184b70879014e0f6806300a6028c640406398ee324c2848c9680a70024b29403f8aea00fc5a9821d186a199c73a403f83de02b402989f9185e305c01f8c3680a707bc6088c27185600fe26487110cce1702014c093068607cc002834b24de0ce401f8aaf152e2aec37080290136069c5598379072a2af433381f4807f15d404981f3001200141a5926f00d234ac57787990052500c04d81a7154e01f4570839510722bc446b86ca80530694026806c802f000c00b402586720d2c1a38343025a01a40f9803f13ca15d4014802514d22ae454b8abb0c76124447488b90bea13145574025805204b40f9803f13ca15d4a0180c1068e05fc004833906960d0c0348053004a2f2c3708063098e3052031cb53010618ec00480ed0f96238c05b40258f2e132ca958025013e22d40648083112e238c07e8b33202e1074219405380ee30cc04180c7099603942de402980d20d1c1a58339001200fc0bf812d03e627942ba8d2b00c600a403b808308220354749402983da04b40f989e50aea34aca0180c1071205fc0348d47107e1f3c0298b37010600a407486df019203f45eb405383da351c41f87cf1076238c41187990de21894359805305c60c940df819d084a042a031caef14ee2a843cc863b0c4a237c475881f1082125c1d88af1036a554471c403f868e002419c806900c600fc3cc807100fa20ec4718075079229dc13f8aa080eb00243cc807d1076238c20880750c4a18ec025407da4760eac1bd8aa680eb12dc3cc800915422a54532923b03e212fc1bd863b106e2a74760882905261d8c3b48a7d26ae09a40de82d480e300fc0318411068e002419c834300d216240f68d47106e203403884b700ea2f0459b8bd500520a4c3b48b91019e4c4203ac4b7001207b46a3883b11c6225c2c484110dc218940148419084a15245a0933d05261dac5be8b2f08060b7413483c31ced01c60f68d47106e20a441d88e31046225c2c48799025a01a403a807d0dc21bc431280290d6618cc0ed897f06f6035c0618071083a4cf45be950716ee56445c4839504e2014c1b08b8081871b840f68d47107e1f3c41d88230a7a229407681bf0196030c100832680fb07b46a38837105220fc3e7883b0ffe16245e08b3706f618ec04180290a7a096c0768763263100fe0318339068e0d0c03480db007e01f45998083152d01f603480db025a1b840718a6915722a8c492863b00fa1e5ca8c9017036a06cc47488df11c222e440f8829101216ec06b8327064a15d412382e7005e03dc55e81050e2631b41b180c11a12199415640e38dc201c4034808316a61e5ca14922703de22d420e88970866541c5a69501005e2d5a06dc411096e12e4149802f01b61b8407180f309961f9a079ca6904422a02071c0e309962a8c54081bb1579038e5f18ba3037630d206dd43f179500fe031834700120ce40028343025a01a40f9803f16a62ae45e5863b0dc2036c12c88030ffa20043e7881f11ce03b4adc86ff023a030417186b3072a55ec2bf40db80d200fc1a1834716a6087c04540b7805e047201fc063068e002419c83430f2e036c5348aa3152e249431d86e108f2405ca8c8a8111d2237c47581b5036622e441a881f1052201419283270bea10a421380d704b60b9c10f82270aea183401f83ed1a12209455883ef156a052c05b82c5025a074c0f185e106f24d9c55e40b7879604b40f98159016e23443e981151f65036e004809f018a2d244098bc480c70d1c19c834b068601a403b806318662aec04184cb01b61f3445b9429005e02b206dc009157603b40628c1680c701dc004806301062bbc1e484c515ad018e03b84110012036c25b80e309964f8c55482930ed62a4413480631ced038e25b807700122bbc5ed8bf9098207b41bd8c8b07520a4c41b8bbd256e2034110813481b700241e48aef17f207b41bd83a9107e1f3c0b280ec81af0b940a0832480c71044045806305b903564f28101280503361e38858818f07c40f78aba815b1e6c3a94033806600fc72c40a983a20812053d23902190226004813a80f7029c924405f802a017a025c82102b6205201ec02f0b6a202c33c800300f616dc2dc8575096e022426584c9188a161461d80a902ce00f41f6804b119600245fe83b110761f7c44b933d179e0ce4056404b87da000c0548181001219e4ab18bfd076220ec3ef8897267a2f3c02580ad2636191406340ad8012008c0b5932718860cfc00c404b801a1904206403d896e202c00181810cf24fd425980d7175203240e580db024e078c05681a90dca0304025803d0cc2558c5fe880703d500f601e86ba8113))) (q (q (ReplayFast.packedGroup 6 0x1c02584d9261a00dc00c833b00621e640119387006e07b4004804b09b24c3419d80311a8e20fc3e78007003203445878b5b00fe1cca00cc009003230e401c8c44806f4c3456587950012296c0f483b1106e203402584d915821ea40038a6b0012003496d808b13d22a0a018c007001201dc5648c5f162600e46264023959607b40048007076220fc42f87cf10761f7c5b18c4500623164011806903ee2c5403f863d18a615f40b08163022206fcb2180e901821194a0193e517d5008e622800918ba008ca3b4031801200c462e8023079100c60038b63290601a425b84d9162a590c0688c4e80472b2c62284c918b9001e01a8049007600340048381006203ac003834714b6008c01b8b1080630124004834900760e9c3ca8381075620e446b8837101a20fc43c872b001a01443d492db00b601049c380690061016e3958abf15922b04541805b26f64df40cd873b087e2b14552823904f50126024800d0f524b6c0758349007600249868acb18be313c62280410f32031425e810a8093003401d8349068e02440048c5f00922c52023c009014900ee0178341008e301c6058aad06920034004804b096e2ff42c380c50cce447c7958005066e0d1c0d2803a808f00bc1a08aad00ba302c00680090f5203ac96d8bff00822ff45cb8197018a199c07780470f8e3014406805f049e066c133964717b9017e1bc83670dd604aa02ec1ef03ce301c0348b0280b72afc3338aca806b12dc0254031988a2ff4011800786920cdc0f491eb107e1f3c1c0800d001200d40038ac9018a00dc0188c5b01d63132003c38103d247ac41c8243066e00d433383a711ae1cac006873b000e1ea4075923704f5001e01a81e923d620fc45c849b17a21b8401a81e923d620fc45c849b1072235c33383810e761424404883b11c6208c44b87df108220dc3ca872b072e002402889fb13fe2b1c6288c5717a2001c062941b18aa0aac10f93f704ce1c2c166805d04560adc1354035874e07a48f5883b11c60e046218bcf0dc2564461d863d006a022202ac00d23cd014626e804b801a1a3a01ac0090069011e5ff8009032e4df497e8030808704b46364041819e03445d5403b980e2f0c604815f160500d6620803d254500ce0029478806312f49ca402d8cf60422003c051264e016c00340158b0e1c82003c795072e562ca1980e70dbe17f4a4d861f0d6a23243da8007117e0c6445d867100c10036019802f001a00549f58deb0c22021a00ac0050502003400a8031005e1844336891708a237fc04c963d0c82000c111962b068200b40558009221212ec0b68353034a118200ac005005e1904019800d002a00d41a38337012a4afc1208264806b32a401d4033808200540068031012a4fe414a80170322010c01980dd25f212c49df82890ca6490ca6693f70e6a00d40c3404380620a540c88041002a202a020c02f000a18446f587e3050100ee00680950c2252040068005068e0254a7782650c220cdc01780030c8237fc9948deb048202640358153059100ce11893c480273dcc12a8fa2801b00343d480312649003600480410066003400a8611096e1dfc33c8883005e04649b08013015619b40e683fd113211441aa81d30396076448b82db034d00ce01d800d002a12dc019891703f2086a019c02f006500ee0068015096e21fc3f18033801a00543088deb00bd0036025880b096e00ec0318dff0c8201b427f8043014219e400280090006022c08c83d505ba094c44c811700661ec418f832907ae11f411d88450d36205c1748d3b06ae03d49df9513047a003437240438cf20024001805506ba585c02181b7008d01b60318dff0076012c0028009030e01b43d282df00de015409b95e480df028412b406d9152202a01ac03504061ce2031c80b0cf2048201dc80b0cf2012c00284b700061844afb83e7001a018c3cf8669007603ec5d9403b8c2248cc11186050075018e025880b096e02ac023405f800a0a0202ac343068e01540178641000a01a40f983390062009404280bb0116012a02ac12d24dd013e027843c80a307a42818d4680933174695803d0ad101060189108807f014409681f300d2000c004804900820fac0128005182a301c008800f034a051ca6480b5005e015401f850480ab005422f404183e601440b4804080a7090c091404980d20124028812d000a00440078031034a02f2028c06900aa3084029837907120e5419c834b004a2f8c61a8bcb1866301c38986b90dc2017c2ba805080bf04b40084055805e01a40248069186a014c1bc8ab9025a01545f183990e260ce41a382fb069600440078bcb186615d42ca8c150dc246b461680c50cce05e49eb848f0ab223e4478826704d2137c42f805d174605149f285a70cde0bb438a843f1e86307202ac38900a701a40148049804a301a014c12d01bd005e15f83110166005c0cf80310a09005e09c868f033e06549b98049032a062c0cf826f025a0bfc00b8125053e014c0c6802906a9014e9e68155082e21cc0d64029a74e017c20f831504860c440d0814e802f062c0ca819f04de049400b829f005202fc0898495081100a636493a7033e09bc0d0804900521944a4a80b924d900a61e380cd013a2e8200bc311009204a2008c003001e07cc00b80f9011a004404b800303e6005c00780f903f2051a008c00303e6) (ReplayFast.packedGroup 4 0x22c129803300ae02cc00e821323ea21f41e282a30036228200bc00d0291004e19c834b006a0d0c1a3801318c205f40c0802f00d2008c0048017007e09dc88b402380a21e9c03c4017825a0d0c00981af018201a400483c9004a0164023401380d200941ca8001001a001414d812d068606bc0f981a902fe0d2c02c8379008600243f983ab004620dc009803d1052005a009c12d035e0de4004834303e606a40bf834b00b2010c3f983ab106e20a40118013002f56b45f4867b02e5004e09681af06f2010c039815c8003002401d8013082200dc0d28017009e0ad40008243061e00e201dc013034a005c0084013809612dc0338037031e069400b8199061e00ec00a80070616060c1c782fb06aa22340538159002611f412989fd047500ee01b818f00760114b14403b809601a4ae2805109460794b14403985f6029a01bc30b00630134a64800d0d7500b6045804d122e532404680af065e014a00dc55f1fed000e001801a803319e40dc4015866a006400a804b000e0ce426c8bff168e2ab4581807f01a2002402e80f10f8e20340458009001a087c069802d172d005600c8007066a2d1c5568c0706722c0c03f802f18161e4c00a8bfc80330ce410b80191882001c10b801916be2b1c588807f094a002419d8c5b1a8e20fc3e787328033)) (q (ReplayFast.packedGroup 3 0x1e00080050031000e00980090036007400f8003002e012c032801f000e245cae2401f802e02c405781e5298d00760028017001a023c05980010a09006e00f80132986005a009c013000a00c400b4019801a0ed428240138012004c0278016802758a40034011801a0062007c013025a004400781a5002f001402a400f802604b400781f304e60014006813d0051004e0348343002615d400b819300a20d1c01283890012012c25b95d30036037409f80d90be5006e1a38339032607cc0a8808a802f07cc1a38013002e04040348051067200142ba812d068600340ac8009004a32a402584b72ba60e74282802b005a) (q (ReplayFast.packedGroup 2 0x4003804f24ca0142002c0090002019c25b8007009e003c0178003001a00141aa831f002a3d4c14e8013094612740058019036222443fb84230fd642fc83740198c5e53ac0e0400b801a002a009c00306aa014400987a905fe07dc08f811b12ea00840814013882e10da004c007009e003c0018009004d) (ReplayFast.packedGroup 0 0x170002000c0fc94c28003012c0028011000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31075 : (runProg 6 (evenMask 217) (s31075,get4 s31075 0) p31075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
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
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h72 h78 h86 h88 h90 h92 h102 h108 h116 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31075 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3512,(R Z7214 u88 88),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4576,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,Z5710,Z1808,Z1808⟩,⟨(R u49 Z2545 49),Z6628,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z159,Z3692,(R Z7395 u116 116),Z159⟩,⟨(R u22 Z1077 22),(R Z4802 u72 72),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1942,(R Z5812 u102 102),Z1942,Z1942⟩,⟨(R u127 Z2849 127),Z6786,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R (R Z7543 u88 88) u116 116),(R u65 Z434 65)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z4957 u102 102),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2141,Z6087,Z2141,Z2141⟩,⟨(R (R Z3096 u28 28) u44 44),Z6915,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4250,(R (R Z7762 u44 44) u108 108),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u22 Z1515 22),Z5303,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2356,(R Z6363 u88 88),Z2356,Z2356⟩,⟨(R u127 Z3257 127),Z7053,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R (R Z7260 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z922,Z4628,Z922,Z922⟩,⟨Z1831,Z5734,Z1831,Z1831⟩,⟨(R u49 Z2598 49),(R (R (R Z6679 u44 44) u108 108) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3737,(R Z7441 u116 116),(R Z192 u72 72)⟩,⟨(R u22 Z1093 22),(R Z4834 u72 72),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2009,Z5915,Z2009,Z2009⟩,⟨(R u113 Z2943 113),Z6830,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4004 u72 72),(R Z7563 u88 88),(R u78 Z486 78)⟩,⟨Z1357,(R Z5027 u102 102),Z1357,Z1357⟩,⟨Z2171,(R (R Z6152 u44 44) u108 108),Z2171,Z2171⟩,⟨(R u127 Z3163 127),(R Z6951 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u78 Z715 78),Z4422,(R Z7805 u116 116),(R u78 Z715 78)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5459,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2395 u102 102),(R (R Z6430 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3293 127),(R Z7091 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,Z7288,(R u65 Z62 65)⟩,⟨Z969,Z4680,Z969,Z969⟩,⟨Z1873,(R Z5757 u102 102),Z1873,Z1873⟩,⟨Z2671,(R Z6717 u88 88),Z2671,Z2671⟩⟩,⟨⟨Z247,Z3767,(R (R Z7481 u44 44) u108 108),Z247⟩,⟨Z1168,(R Z4860 u72 72),Z1168,Z1168⟩,⟨Z2037,Z5994,Z2037,Z2037⟩,⟨(R u90 Z2995 90),(R (R Z6851 u44 44) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4046 u72 72),(R Z7702 u116 116),(R u15 Z524 15)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5254,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2215,(R (R Z6216 u44 44) u108 108),Z2215,Z2215⟩,⟨Z3212,(R (R Z6996 u44 44) u108 108),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z737 15),(R Z4480 u102 102),(R (R Z7835 u44 44) u108 108),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5594,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,Z6535,Z2478,Z2478⟩,⟨Z3352,(R (R Z7163 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,(R Z7319 u88 88),(R u65 Z116 65)⟩,⟨(R u92 Z1004 92),(R Z4747 u72 72),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z1926,(R Z5789 u102 102),Z1926,Z1926⟩,⟨Z2753,(R (R Z6759 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z365,Z3859,(R Z7521 u88 88),Z365⟩,⟨Z1199,(R Z4885 u72 72),Z1199,Z1199⟩,⟨Z2084,Z6050,Z2084,Z2084⟩,⟨(R u63 Z3025 63),Z6884,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4120,Z7734,(R (R Z589 u28 28) u44 44)⟩,⟨Z1470,Z5275,Z1470,Z1470⟩,⟨Z2327,Z6311,Z2327,Z2327⟩,⟨(R u63 Z3235 63),(R (R Z7027 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4532,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1758,Z5656,Z1758,Z1758⟩,⟨(R u113 Z2529 113),Z6578,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,Z7193,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3528,(R (R Z7243 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4592 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1813,Z5715,Z1813,Z1813⟩,⟨(R u49 Z2549 49),(R (R Z6655 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z165,Z3701,(R Z7403 u88 88),Z165⟩,⟨(R u22 Z1081 22),(R Z4806 u72 72),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1950,Z5828,Z1950,Z1950⟩,⟨(R u120 Z2899 120),Z6791,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3907,(R (R (R Z7547 u44 44) u88 88) u108 108),(R u65 Z447 65)⟩,⟨(R u90 Z1324 90),Z5008,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2145,Z6098,Z2145,Z2145⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z6927 u44 44) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z660 79),Z4326,(R Z7767 u116 116),(R u79 Z660 79)⟩,⟨(R u90 (R u78 Z1532 78) 90),Z5309,(R u90 (R u78 Z1532 78) 90),(R u90 (R u78 Z1532 78) 90)⟩,⟨Z2365,(R Z6375 u88 88),Z2365,Z2365⟩,⟨(R u127 Z3261 127),(R Z7068 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z7268,(R u65 Z34 65)⟩,⟨Z940,Z4636,Z940,Z940⟩,⟨(R Z1844 u44 44),Z5739,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2633 113),(R (R Z6684 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3743,(R (R Z7448 u44 44) u108 108),(R u1 Z201 1)⟩,⟨(R u22 Z1097 22),(R Z4847 u72 72),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2019,Z5958,Z2019,Z2019⟩,⟨(R u113 Z2953 113),(R (R Z6834 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4010 u72 72),Z7586,(R u90 Z495 90)⟩,⟨(R u92 Z1369 92),Z5211,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2181,(R Z6180 u88 88),Z2181,Z2181⟩,⟨Z3175,(R (R Z6956 u88 88) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u78 Z719 78),(R Z4436 u102 102),(R (R Z7810 u44 44) u108 108),(R u78 Z719 78)⟩,⟨(R Z1627 u28 28),(R Z5464 u102 102),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6494,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7118,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R Z7293 u88 88),(R u65 Z66 65)⟩,⟨Z974,Z4704,Z974,Z974⟩,⟨Z1896,Z5763,Z1896,Z1896⟩,⟨(R u49 Z2717 49),Z6723,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z300,Z3793,(R Z7487 u116 116),Z300⟩,⟨(R Z1179 u88 88),(R Z4866 u72 72),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2045,(R (R Z6012 u44 44) u108 108),Z2045,Z2045⟩,⟨Z3002,(R (R Z6864 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z544 79),Z4074,Z7710,(R u79 Z544 79)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z5259 u102 102),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2235,Z6232,Z2235,Z2235⟩,⟨Z3218,Z7000,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z743 79),Z4498,(R (R Z7845 u44 44) u108 108),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5601,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2503 u108 108),Z6548,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3393,(R Z7170 u116 116),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R Z7350 u116 116),(R u65 Z127 65)⟩,⟨(R u22 Z1025 22),(R Z4773 u72 72),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1930,(R Z5794 u102 102),Z1930,Z1930⟩,⟨(R u120 Z2781 120),Z6764,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z374,Z3863,(R (R (R Z7526 u44 44) u88 88) u108 108),Z374⟩,⟨(R Z1257 u26 26),(R Z4890 u72 72),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2110,Z6063,Z2110,Z2110⟩,⟨(R u127 Z3050 127),(R (R Z6896 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u92 Z599 92),Z4206,Z7741,(R u92 Z599 92)⟩,⟨Z1482,(R Z5279 u102 102),Z1482,Z1482⟩,⟨Z2339,Z6323,Z2339,Z2339⟩,⟨(R u63 Z3241 63),Z7032,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4540,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1762,Z5668,Z1762,Z1762⟩,⟨(R u113 Z2533 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3467,Z7200,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3539,Z7250,(R u65 Z21 65)⟩,⟨(R u22 Z876 22),(R Z4602 u102 102),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z1818,(R Z5719 u102 102),Z1818,Z1818⟩,⟨(R u113 Z2573 113),(R Z6662 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z181,Z3710,(R Z7409 u88 88),Z181⟩,⟨(R u22 Z1085 22),(R Z4811 u72 72),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1987,Z5843,Z1987,Z1987⟩,⟨(R u120 (R Z2909 u88 88) 120),(R Z6799 u88 88),(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨Z459,Z3971,(R Z7551 u88 88),Z459⟩,⟨(R u92 (R u90 Z1328 90) 92),Z5017,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2155,(R Z6114 u88 88),Z2155,Z2155⟩,⟨(R u63 Z3127 63),Z6936,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u78 Z706 78),Z4338,(R (R Z7782 u44 44) u108 108),(R u78 Z706 78)⟩,⟨(R u90 Z1539 90),Z5439,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u78 Z2378 78),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u63 Z3265 63),Z7078,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,Z7276,(R u1 Z38 1)⟩,⟨Z950,Z4652,Z950,Z950⟩,⟨Z1857,Z5746,Z1857,Z1857⟩,⟨(R Z2645 u116 116),(R (R Z6688 u44 44) u108 108),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z225 65),Z3758,Z7454,(R u65 Z225 65)⟩,⟨Z1130,(R Z4851 u72 72),Z1130,Z1130⟩,⟨Z2027,Z5970,Z2027,Z2027⟩,⟨Z2961,Z6838,Z2961,Z2961⟩⟩,⟨⟨(R u90 Z499 90),(R Z4018 u72 72),Z7689,(R u90 Z499 90)⟩,⟨(R u92 Z1376 92),Z5220,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2185 u108 108),Z6194,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3196,Z6982,Z3196,Z3196⟩⟩,⟨⟨(R u78 Z723 78),Z4452,(R Z7815 u116 116),(R u78 Z723 78)⟩,⟨(R Z1631 u28 28),(R Z5473 u102 102),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6512,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,(R (R Z7132 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R (R Z7302 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z982,Z4718,Z982,Z982⟩,⟨Z1913,Z5770,Z1913,Z1913⟩,⟨(R u113 Z2732 113),(R Z6734 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3823,(R Z7494 u88 88),(R u15 Z309 15)⟩,⟨(R u22 Z1184 22),(R (R Z4870 u72 72) u102 102),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R Z2053 u56 56),Z6028,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u90 Z3007 90),(R (R Z6874 u44 44) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4082,(R (R Z7723 u44 44) u108 108),(R u79 Z555 79)⟩,⟨(R u92 Z1439 92),Z5263,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R Z2240 u108 108),(R (R Z6276 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3223,(R (R Z7011 u44 44) u108 108),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z747 79),Z4516,(R Z7852 u116 116),(R u79 Z747 79)⟩,⟨Z1733,Z5613,Z1733,Z1733⟩,⟨(R u49 Z2512 49),Z6555,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3399,Z7181,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z141,Z3679,Z7361,Z141⟩,⟨Z1063,(R Z4777 u72 72),Z1063,Z1063⟩,⟨Z1934,(R Z5798 u102 102),Z1934,Z1934⟩,⟨(R u63 Z2820 63),Z6772,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z378,Z3873,(R Z7530 u88 88),Z378⟩,⟨(R u90 Z1265 90),(R Z4900 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2116,Z6070,Z2116,Z2116⟩,⟨(R u127 Z3062 127),Z6906,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4218 u102 102),Z7746,(R Z613 u108 108)⟩,⟨Z1495,(R Z5284 u102 102),Z1495,Z1495⟩,⟨Z2345,(R (R Z6332 u44 44) u108 108),Z2345,Z2345⟩,⟨(R u127 Z3249 127),Z7038,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4552,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1773,(R Z5679 u102 102),Z1773,Z1773⟩,⟨(R u113 Z2537 113),Z6608,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,(R Z7205 u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3555,(R Z7254 u116 116),(R u65 Z25 65)⟩,⟨(R u90 Z905 90),(R Z4616 u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1824,(R Z5724 u102 102),Z1824,Z1824⟩,⟨(R u113 Z2577 113),(R (R Z6674 u44 44) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3722,(R Z7420 u116 116),(R Z188 u72 72)⟩,⟨(R u22 Z1089 22),(R Z4828 u72 72),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2001,Z5864,Z2001,Z2001⟩,⟨(R u49 Z2920 49),(R Z6805 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R Z3990 u72 72),(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),(R (R Z482 u14 14) u26 26)⟩,⟨(R u90 Z1333 90),(R Z5022 u102 102),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2167,Z6139,Z2167,Z2167⟩,⟨(R u127 Z3152 127),(R Z6943 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u78 Z711 78),Z4356,(R (R Z7798 u44 44) u108 108),(R u78 Z711 78)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5455 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2386,(R Z6398 u88 88),Z2386,Z2386⟩,⟨(R u63 Z3271 63),(R Z7084 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R (R Z7283 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z964,Z4668,Z964,Z964⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5753 u102 102),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2662,(R Z6706 u116 116),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z233 65),Z3762,Z7467,(R u65 Z233 65)⟩,⟨Z1150,(R Z4855 u72 72),Z1150,Z1150⟩,⟨Z2031,Z5978,Z2031,Z2031⟩,⟨Z2977,(R (R Z6843 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4032 u72 72),(R Z7694 u116 116),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z5247,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2189,Z6211,Z2189,Z2189⟩,⟨Z3201,(R Z6989 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z730 15),Z4470,(R (R (R Z7824 u44 44) u108 108) u116 116),(R u15 Z730 15)⟩,⟨Z1659,Z5499,Z1659,Z1659⟩,⟨Z2469,Z6520,Z2469,Z2469⟩,⟨Z3325,Z7148,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R Z7310 u88 88),(R u1 Z91 1)⟩,⟨(R Z995 u28 28),(R Z4740 u72 72),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z1920 u102 102),Z5782,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2743 113),(R Z6750 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3848,(R Z7515 u88 88),(R u79 Z343 79)⟩,⟨Z1190,(R (R Z4875 u72 72) u102 102),Z1190,Z1190⟩,⟨(R u120 Z2064 120),Z6042,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u90 Z3011 90),Z6879,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z565,Z4092,Z7728,Z565⟩,⟨Z1452,(R Z5268 u102 102),Z1452,Z1452⟩,⟨Z2318,Z6300,Z2318,Z2318⟩,⟨Z3227,(R (R Z7017 u44 44) u108 108),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z751 79),Z4524,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1737,Z5643,Z1737,Z1737⟩,⟨(R u113 Z2525 113),Z6564,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,(R Z7188 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z155,Z3686,(R (R Z7388 u44 44) u108 108),Z155⟩,⟨(R Z1071 u86 86),(R Z4782 u72 72),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1938,(R Z5806 u102 102),Z1938,Z1938⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6780,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3878,(R Z7539 u88 88),(R u1 Z411 1)⟩,⟨Z1287,(R Z4928 u102 102),Z1287,Z1287⟩,⟨Z2133,Z6080,Z2133,Z2133⟩,⟨Z3073,Z6910,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z634 15),Z4230,(R (R Z7754 u44 44) u108 108),(R u15 Z634 15)⟩,⟨Z1500,Z5296,Z1500,Z1500⟩,⟨Z2350,Z6348,Z2350,Z2350⟩,⟨(R u127 Z3253 127),Z7047,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z791 79),Z4572,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1796,Z5703,Z1796,Z1796⟩,⟨Z2541,Z6616,Z2541,Z2541⟩,⟨Z3505,(R (R (R Z7210 u44 44) u88 88) u108 108),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3514,Z7238,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4584,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,Z5711,Z1809,Z1809⟩,⟨(R u49 Z2546 49),(R (R Z6635 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z160,Z3696,(R Z7398 u88 88),Z160⟩,⟨(R u22 Z1078 22),(R Z4803 u72 72),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z1943,(R Z5813 u102 102),Z1943,Z1943⟩,⟨(R u127 Z2850 127),(R (R Z6788 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3884,(R Z7544 u88 88),(R u65 Z437 65)⟩,⟨(R u90 Z1320 90),Z5002,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2142,(R Z6090 u116 116),Z2142,Z2142⟩,⟨(R (R Z3097 u28 28) u44 44),Z6917,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z657 79),Z4252,Z7764,(R u79 Z657 79)⟩,⟨(R u90 Z1527 90),Z5305,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2359,(R Z6364 u88 88),Z2359,Z2359⟩,⟨(R u127 Z3258 127),(R Z7054 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,Z7263,(R u65 Z30 65)⟩,⟨Z924,Z4630,Z924,Z924⟩,⟨Z1834,Z5736,Z1834,Z1834⟩,⟨(R u49 Z2606 49),(R (R (R Z6680 u44 44) u108 108) u116 116),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3738,Z7442,(R Z193 u72 72)⟩,⟨(R u22 Z1094 22),(R Z4838 u72 72),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2010,(R Z5943 u116 116),Z2010,Z2010⟩,⟨(R u113 Z2946 113),Z6831,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4006 u72 72),(R (R Z7564 u88 88) u116 116),(R u90 Z488 90)⟩,⟨(R Z1363 u28 28),(R Z5028 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2172,Z6163,Z2172,Z2172⟩,⟨(R u127 Z3164 127),(R Z6952 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u78 Z716 78),Z4426,Z7806,(R u78 Z716 78)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5460,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2401,(R (R Z6431 u44 44) u108 108),Z2401,Z2401⟩,⟨(R u127 Z3294 127),(R (R Z7092 u88 88) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R Z7290 u116 116),(R u65 Z63 65)⟩,⟨Z970,Z4692,Z970,Z970⟩,⟨Z1892,(R Z5759 u102 102),Z1892,Z1892⟩,⟨Z2700,Z6720,Z2700,Z2700⟩⟩,⟨⟨(R u22 Z259 22),Z3771,(R (R Z7482 u44 44) u108 108),(R u22 Z259 22)⟩,⟨Z1171,(R Z4861 u72 72),Z1171,Z1171⟩,⟨Z2039,Z6008,Z2039,Z2039⟩,⟨Z2997,(R Z6853 u116 116),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z531 15),(R Z4048 u72 72),Z7706,(R u15 Z531 15)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z5256,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2229,Z6219,Z2229,Z2229⟩,⟨Z3214,Z6997,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z739 15),Z4482,(R (R Z7836 u44 44) u108 108),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5598,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2479 u44 44),Z6539,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3357,(R (R (R Z7164 u44 44) u108 108) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3663,Z7321,(R u65 Z117 65)⟩,⟨(R u92 Z1010 92),(R Z4769 u72 72),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z1927,(R Z5790 u102 102),Z1927,Z1927⟩,⟨(R u22 Z2762 22),(R Z6761 u116 116),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨Z366,Z3860,(R Z7522 u88 88),Z366⟩,⟨Z1235,(R Z4887 u72 72),Z1235,Z1235⟩,⟨Z2104,Z6058,Z2104,Z2104⟩,⟨(R u63 Z3037 63),(R Z6887 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4194,(R (R Z7736 u44 44) u108 108),(R (R Z590 u28 28) u44 44)⟩,⟨Z1471,Z5276,Z1471,Z1471⟩,⟨Z2328,Z6312,Z2328,Z2328⟩,⟨(R u63 Z3237 63),(R (R (R Z7028 u44 44) u108 108) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4534,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1759 u102 102),Z5659,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2530 113),Z6579,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,Z7195,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R Z7245 u116 116),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4596 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1814,Z5716,Z1814,Z1814⟩,⟨(R u49 Z2550 49),(R (R Z6656 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z175,Z3703,(R Z7404 u88 88),Z175⟩,⟨(R u22 Z1082 22),(R Z4807 u72 72),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1977,Z5833,Z1977,Z1977⟩,⟨(R u120 (R Z2906 u116 116) 120),(R Z6793 u88 88),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3915,(R Z7548 u88 88),(R u65 Z450 65)⟩,⟨(R u92 (R u90 Z1325 90) 92),Z5011,(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2146,Z6100,Z2146,Z2146⟩,⟨Z3124,Z6930,Z3124,Z3124⟩⟩,⟨⟨(R u78 Z702 78),Z4328,Z7768,(R u78 Z702 78)⟩,⟨(R u90 Z1533 90),Z5312,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2369,(R Z6380 u88 88),Z2369,Z2369⟩,⟨(R u127 Z3262 127),Z7069,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z35,Z3591,Z7270,Z35⟩,⟨Z941,Z4644,Z941,Z941⟩,⟨Z1845,Z5742,Z1845,Z1845⟩,⟨(R u113 Z2634 113),(R (R Z6685 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3745,(R Z7450 u116 116),(R u1 Z212 1)⟩,⟨(R u22 Z1100 22),(R Z4848 u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2022,Z5960,Z2022,Z2022⟩,⟨(R u113 Z2955 113),Z6835,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4012 u72 72),Z7595,(R u78 Z496 78)⟩,⟨(R u92 Z1370 92),Z5212,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2182,Z6184,Z2182,Z2182⟩,⟨Z3177,(R Z6957 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u78 Z720 78),Z4440,(R (R Z7811 u44 44) u108 108),(R u78 Z720 78)⟩,⟨(R Z1628 u28 28),Z5465,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6496,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u120 Z3299 120) 127),(R (R Z7123 u44 44) u108 108),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,Z7294,(R u65 Z67 65)⟩,⟨Z976,Z4706,Z976,Z976⟩,⟨Z1897,Z5764,Z1897,Z1897⟩,⟨(R u49 Z2719 49),(R (R Z6726 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3794,Z7488,(R u15 Z302 15)⟩,⟨(R Z1180 u88 88),(R Z4867 u72 72),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2048,Z6014,Z2048,Z2048⟩,⟨Z3003,(R Z6866 u116 116),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z545 79),Z4076,Z7711,(R u79 Z545 79)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z5260,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R Z2236 u108 108),Z6255,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3220,(R (R Z7004 u44 44) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z744 79),Z4500,(R (R (R Z7846 u44 44) u108 108) u116 116),(R u79 Z744 79)⟩,⟨Z1712,Z5604,Z1712,Z1712⟩,⟨Z2504,(R (R Z6550 u44 44) u108 108),Z2504,Z2504⟩,⟨Z3394,(R Z7174 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3671,Z7351,(R u65 Z128 65)⟩,⟨(R u22 Z1027 22),(R Z4774 u72 72),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1931,(R Z5795 u102 102),Z1931,Z1931⟩,⟨(R u120 Z2790 120),(R Z6765 u88 88),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z375,Z3864,(R Z7527 u88 88),Z375⟩,⟨(R Z1259 u26 26),(R Z4894 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2112,Z6064,Z2112,Z2112⟩,⟨(R u127 Z3056 127),Z6899,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z602,Z4210,Z7742,Z602⟩,⟨Z1490,(R Z5280 u102 102),Z1490,Z1490⟩,⟨Z2342,Z6328,Z2342,Z2342⟩,⟨(R u63 Z3242 63),(R Z7034 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4546,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1763 u102 102),Z5671,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2534 113),Z6586,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,Z7201,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,Z7251,(R u65 Z22 65)⟩,⟨(R u22 Z877 22),(R Z4604 u102 102),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1819,(R Z5720 u102 102),Z1819,Z1819⟩,⟨(R u113 Z2574 113),Z6667,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z182,Z3716,(R Z7410 u88 88),Z182⟩,⟨(R u22 Z1086 22),(R Z4812 u72 72),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1989,Z5853,Z1989,Z1989⟩,⟨(R u120 (R (R Z2910 u88 88) u116 116) 120),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u120 (R (R Z2910 u88 88) u116 116) 120),(R u120 (R (R Z2910 u88 88) u116 116) 120)⟩⟩,⟨⟨Z463,(R Z3974 u72 72),(R (R (R Z7552 u44 44) u88 88) u108 108),Z463⟩,⟨(R u92 (R u90 Z1329 90) 92),Z5019,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2156,Z6130,Z2156,Z2156⟩,⟨(R u63 Z3128 63),Z6937,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u78 Z707 78),Z4344,(R (R Z7787 u44 44) u108 108),(R u78 Z707 78)⟩,⟨(R u78 Z1542 78),Z5443,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2380,(R (R (R Z6384 u44 44) u88 88) u108 108),Z2380,Z2380⟩,⟨(R u63 Z3267 63),(R Z7079 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,Z7277,(R u1 Z39 1)⟩,⟨Z960,Z4656,Z960,Z960⟩,⟨(R (R Z1865 u108 108) u116 116),Z5748,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2655,Z6695,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z226 65),Z3759,Z7459,(R u65 Z226 65)⟩,⟨Z1135,(R Z4852 u72 72),Z1135,Z1135⟩,⟨Z2028,Z5972,Z2028,Z2028⟩,⟨Z2965,Z6839,Z2965,Z2965⟩⟩,⟨⟨(R u90 Z501 90),(R Z4020 u72 72),Z7690,(R u90 Z501 90)⟩,⟨Z1393,Z5236,Z1393,Z1393⟩,⟨(R Z2186 u108 108),Z6196,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3198,Z6984,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z726 15),Z4454,Z7817,(R u15 Z726 15)⟩,⟨(R u92 Z1644 92),(R Z5477 u102 102),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6514 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3319,(R (R Z7140 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,Z7306,(R u65 Z71 65)⟩,⟨Z983,Z4720,Z983,Z983⟩,⟨Z1917,Z5773,Z1917,Z1917⟩,⟨(R u113 Z2733 113),(R (R Z6743 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3830,(R (R (R Z7496 u44 44) u88 88) u108 108),(R u15 Z320 15)⟩,⟨(R u22 Z1185 22),(R (R Z4871 u72 72) u102 102),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R Z2054 u56 56),Z6030,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3008,(R (R (R Z6875 u44 44) u108 108) u116 116),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z556 79),Z4084,(R (R (R Z7724 u44 44) u108 108) u116 116),(R u79 Z556 79)⟩,⟨(R u92 Z1440 92),Z5264,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2241,(R Z6294 u88 88),Z2241,Z2241⟩,⟨Z3224,Z7012,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z748 79),(R Z4518 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1734,(R Z5621 u102 102),Z1734,Z1734⟩,⟨(R u49 Z2515 49),Z6556,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,(R (R Z7183 u44 44) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z146,Z3680,Z7375,Z146⟩,⟨Z1064,(R Z4778 u72 72),Z1064,Z1064⟩,⟨Z1935,(R Z5801 u102 102),Z1935,Z1935⟩,⟨(R u63 Z2826 63),(R Z6776 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z379,Z3874,(R Z7532 u88 88),Z379⟩,⟨(R u90 Z1267 90),Z4922,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2122,Z6071,Z2122,Z2122⟩,⟨(R u127 Z3063 127),Z6907,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z618,(R Z4220 u102 102),Z7747,Z618⟩,⟨Z1496,Z5288,Z1496,Z1496⟩,⟨Z2347,Z6335,Z2347,Z2347⟩,⟨(R u127 Z3250 127),(R Z7039 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z4554 u102 102),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1786,Z5683,Z1786,Z1786⟩,⟨(R u113 Z2538 113),(R (R Z6611 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3496,(R Z7206 u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3560,Z7255,(R u65 Z26 65)⟩,⟨(R u90 Z910 90),(R Z4618 u102 102),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1825,Z5725,Z1825,Z1825⟩,⟨(R Z2593 u116 116),(R (R Z6675 u44 44) u108 108),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R Z189 u72 72),Z3724,Z7434,(R Z189 u72 72)⟩,⟨(R u22 Z1090 22),(R (R Z4829 u72 72) u102 102),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2002,Z5865,Z2002,Z2002⟩,⟨(R u49 Z2921 49),Z6807,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z483 u26 26),(R Z3992 u72 72),(R (R (R Z7559 u44 44) u88 88) u108 108),(R Z483 u26 26)⟩,⟨(R u90 Z1334 90),(R Z5023 u102 102),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2168,Z6147,Z2168,Z2168⟩,⟨(R u127 Z3153 127),Z6944,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u78 Z712 78),Z4364,Z7799,(R u78 Z712 78)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5456,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u78 Z2387 78),(R Z6400 u88 88),(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨(R u63 Z3274 63),(R Z7085 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R (R (R Z7284 u44 44) u108 108) u116 116),(R u1 Z43 1)⟩,⟨Z965,Z4672,Z965,Z965⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5754 u102 102),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2667,Z6713,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z237 65),Z3763,(R Z7471 u116 116),(R u65 Z237 65)⟩,⟨Z1153,(R Z4857 u72 72),Z1153,Z1153⟩,⟨Z2032,Z5986,Z2032,Z2032⟩,⟨(R Z2989 u26 26),(R Z6845 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z512,(R Z4034 u72 72),Z7695,Z512⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5248,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R Z2211 u44 44),Z6212,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3203,Z6990,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z731 15),Z4472,(R Z7830 u116 116),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5502,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2475 u44 44),(R Z6522 u116 116),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3327,Z7150,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R Z7311 u88 88),(R u1 Z92 1)⟩,⟨(R Z996 u28 28),(R Z4741 u72 72),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1922 u102 102),Z5784,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2744 113),Z6753,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3849,(R (R (R Z7517 u44 44) u88 88) u108 108),(R u79 Z344 79)⟩,⟨(R u22 Z1193 22),(R Z4876 u72 72),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u120 Z2073 120),Z6043,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3012,(R Z6881 u116 116),Z3012,Z3012⟩⟩,⟨⟨Z567,Z4096,(R Z7730 u116 116),Z567⟩,⟨Z1453,Z5269,Z1453,Z1453⟩,⟨Z2319,Z6308,Z2319,Z2319⟩,⟨Z3229,(R Z7019 u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z752 79),Z4526,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1752,Z5648,Z1752,Z1752⟩,⟨(R u113 Z2526 113),Z6566,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,Z7189,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z156,Z3689,(R (R (R Z7389 u44 44) u108 108) u116 116),Z156⟩,⟨(R Z1072 u86 86),(R Z4783 u72 72),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1939,(R Z5807 u102 102),Z1939,Z1939⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6782,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3879,(R Z7540 u88 88),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z4931,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2134,(R (R Z6082 u44 44) u108 108),Z2134,Z2134⟩,⟨Z3082,(R (R Z6912 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4232,(R (R Z7759 u44 44) u108 108),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u22 Z1502 22),Z5297,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2351,(R Z6350 u88 88),Z2351,Z2351⟩,⟨(R u127 Z3254 127),(R (R Z7048 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4573,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1797,Z5704,Z1797,Z1797⟩,⟨(R u49 Z2542 49),Z6622,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3506,(R Z7211 u88 88),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3515,Z7239,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4588,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1810,Z5712,Z1810,Z1810⟩,⟨(R u49 Z2547 49),(R (R Z6636 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z161,Z3697,(R Z7400 u88 88),Z161⟩,⟨(R u22 Z1079 22),(R (R Z4804 u72 72) u102 102),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z1945,(R Z5816 u102 102),Z1945,Z1945⟩,⟨(R u127 Z2852 127),Z6789,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3885,(R Z7545 u88 88),(R u65 Z440 65)⟩,⟨(R u90 Z1322 90),(R Z5003 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2143,Z6094,Z2143,Z2143⟩,⟨(R u92 Z3101 92),(R Z6918 u88 88),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u79 Z658 79),Z4318,Z7765,(R u79 Z658 79)⟩,⟨(R u78 Z1529 78),Z5306,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2360,(R Z6366 u88 88),Z2360,Z2360⟩,⟨(R u127 Z3259 127),Z7057,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3578,Z7266,(R u65 Z31 65)⟩,⟨Z925,Z4632,Z925,Z925⟩,⟨Z1837,Z5737,Z1837,Z1837⟩,⟨(R u49 Z2610 49),(R (R Z6682 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z194,Z3739,Z7445,Z194⟩,⟨(R u22 Z1095 22),(R Z4839 u72 72),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2015,Z5947,Z2015,Z2015⟩,⟨(R u113 Z2947 113),Z6832,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4007 u72 72),(R (R Z7565 u88 88) u116 116),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1364 u28 28),Z5047,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2179,Z6168,Z2179,Z2179⟩,⟨(R u127 Z3165 127),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u78 Z717 78),Z4428,Z7807,(R u78 Z717 78)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5462,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6432 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z7093 u88 88),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R Z7291 u116 116),(R u65 Z64 65)⟩,⟨Z971,Z4694,Z971,Z971⟩,⟨Z1893,(R Z5760 u102 102),Z1893,Z1893⟩,⟨(R u49 Z2706 49),Z6721,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3773,Z7485,(R u22 Z263 22)⟩,⟨(R Z1176 u88 88),(R Z4863 u72 72),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2041,(R (R Z6010 u44 44) u108 108),Z2041,Z2041⟩,⟨(R u90 Z2998 90),(R (R Z6858 u44 44) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z539 79),Z4054,(R (R Z7707 u44 44) u108 108),(R u79 Z539 79)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5257,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2230,Z6220,Z2230,Z2230⟩,⟨Z3215,(R Z6998 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z741 15),Z4484,(R (R (R Z7843 u44 44) u108 108) u116 116),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5599 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2501 u108 108),Z6540,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3359,(R (R Z7165 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3665,Z7343,(R u65 Z118 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z4771 u72 72),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1928,(R Z5791 u102 102),Z1928,Z1928⟩,⟨(R u22 Z2771 22),Z6762,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨Z369,Z3861,(R Z7523 u88 88),Z369⟩,⟨Z1247,(R Z4888 u72 72),Z1247,Z1247⟩,⟨Z2107,Z6059,Z2107,Z2107⟩,⟨(R u127 Z3045 127),Z6890,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4202,(R Z7738 u116 116),(R (R Z591 u28 28) u44 44)⟩,⟨Z1478,(R Z5277 u102 102),Z1478,Z1478⟩,⟨Z2329,Z6314,Z2329,Z2329⟩,⟨(R u63 Z3238 63),(R (R Z7029 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z758,Z4536,Z758,Z758⟩,⟨(R Z1760 u102 102),(R Z5663 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2531 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3463,(R (R Z7197 u44 44) u108 108),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,Z7246,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4598 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1815,(R Z5717 u102 102),Z1815,Z1815⟩,⟨(R u49 Z2551 49),Z6659,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z176,Z3704,(R (R (R Z7406 u44 44) u88 88) u108 108),Z176⟩,⟨(R u22 Z1083 22),(R Z4808 u72 72),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1978,Z5834,Z1978,Z1978⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),(R Z6795 u88 88),(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u65 Z452 65),Z3927,(R (R Z7549 u88 88) u116 116),(R u65 Z452 65)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z5012 u102 102),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2153,Z6103,Z2153,Z2153⟩,⟨(R u63 Z3125 63),(R Z6932 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u78 Z704 78),Z4332,(R (R Z7777 u44 44) u108 108),(R u78 Z704 78)⟩,⟨(R u78 Z1536 78),Z5432,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2375,(R (R (R Z6381 u44 44) u88 88) u108 108),Z2375,Z2375⟩,⟨(R u127 Z3263 127),Z7072,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R (R Z7273 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z948,Z4646,Z948,Z948⟩,⟨Z1848,Z5743,Z1848,Z1848⟩,⟨(R u113 Z2635 113),(R (R Z6686 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3746,Z7451,(R u1 Z213 1)⟩,⟨(R u22 Z1102 22),(R Z4849 u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2024,Z5962,Z2024,Z2024⟩,⟨(R u113 Z2956 113),(R Z6836 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z4014 u72 72) u102 102),(R (R Z7618 u44 44) u108 108),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u92 Z1371 92),Z5216,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R Z2183 u108 108),Z6190,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3194,Z6960,Z3194,Z3194⟩⟩,⟨⟨(R u78 Z721 78),Z4444,Z7813,(R u78 Z721 78)⟩,⟨(R Z1629 u28 28),Z5469,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6498,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3300 127),Z7126,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,Z7296,(R u65 Z68 65)⟩,⟨Z977,Z4708,Z977,Z977⟩,⟨Z1911,Z5766,Z1911,Z1911⟩,⟨(R u113 Z2727 113),Z6729,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3799,(R Z7490 u88 88),(R u15 Z305 15)⟩,⟨Z1181,(R (R Z4868 u72 72) u102 102),Z1181,Z1181⟩,⟨(R Z2051 u56 56),Z6022,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u90 Z3004 90),(R (R Z6869 u44 44) u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z550 79),Z4078,(R Z7715 u116 116),(R u79 Z550 79)⟩,⟨(R u92 Z1437 92),Z5261,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R Z2237 u108 108),(R (R Z6274 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3221,Z7007,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z745 79),Z4510,(R (R (R Z7847 u44 44) u108 108) u116 116),(R u79 Z745 79)⟩,⟨Z1723,Z5607,Z1723,Z1723⟩,⟨(R Z2505 u108 108),(R (R Z6551 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3395,Z7177,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3672,Z7352,(R u65 Z129 65)⟩,⟨(R u22 Z1031 22),(R (R Z4775 u72 72) u102 102),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1932,(R Z5796 u102 102),Z1932,Z1932⟩,⟨(R (R Z2804 u86 86) u102 102),Z6768,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z376,Z3866,(R (R Z7528 u88 88) u116 116),Z376⟩,⟨(R Z1260 u26 26),(R Z4897 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2113,Z6066,Z2113,Z2113⟩,⟨(R u127 Z3057 127),Z6902,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u92 Z605 92),Z4214,(R (R Z7743 u44 44) u108 108),(R u92 Z605 92)⟩,⟨Z1491,(R Z5281 u102 102),Z1491,Z1491⟩,⟨Z2343,(R (R Z6330 u44 44) u108 108),Z2343,Z2343⟩,⟨(R u63 Z3247 63),Z7036,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4548,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1765,(R Z5673 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2535 113),Z6587,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3489,(R Z7202 u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3542,(R (R Z7252 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R Z888 u26 26),(R Z4606 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1821,(R Z5721 u102 102),Z1821,Z1821⟩,⟨(R u113 Z2575 113),Z6668,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z183,Z3718,Z7413,Z183⟩,⟨(R u22 Z1087 22),(R Z4826 u72 72),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z1990,Z5858,Z1990,Z1990⟩,⟨(R u120 (R (R Z2911 u88 88) u116 116) 120),(R (R Z6803 u88 88) u116 116),(R u120 (R (R Z2911 u88 88) u116 116) 120),(R u120 (R (R Z2911 u88 88) u116 116) 120)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z3982 u72 72),(R Z7556 u88 88),(R (R Z480 u14 14) u26 26)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5020,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R Z2158 u44 44),Z6132,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3140 63),Z6939,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u78 Z708 78),Z4352,(R (R (R Z7788 u44 44) u108 108) u116 116),(R u78 Z708 78)⟩,⟨(R u90 (R u78 Z1545 78) 90),Z5447,(R u90 (R u78 Z1545 78) 90),(R u90 (R u78 Z1545 78) 90)⟩,⟨(R u78 Z2381 78),(R Z6387 u88 88),(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R u63 Z3268 63),Z7080,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R (R Z7278 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z961,Z4658,Z961,Z961⟩,⟨(R Z1866 u108 108),Z5749,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2656,Z6696,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z227 65),Z3760,Z7461,(R u65 Z227 65)⟩,⟨Z1136,(R Z4853 u72 72),Z1136,Z1136⟩,⟨Z2029,(R Z5975 u88 88),Z2029,Z2029⟩,⟨Z2966,Z6840,Z2966,Z2966⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4024 u72 72),(R (R Z7692 u44 44) u108 108),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5241,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2187,Z6203,Z2187,Z2187⟩,⟨Z3199,(R (R Z6987 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z727 15),Z4466,(R (R Z7818 u44 44) u108 108),(R u15 Z727 15)⟩,⟨(R u92 Z1645 92),Z5484,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨Z2454,(R (R Z6515 u44 44) u108 108),Z2454,Z2454⟩,⟨Z3320,Z7146,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z87,Z3645,(R Z7307 u88 88),Z87⟩,⟨Z986,(R Z4734 u72 72),Z986,Z986⟩,⟨(R Z1918 u102 102),Z5775,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2738 113),Z6748,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3842,(R (R Z7498 u88 88) u116 116),(R u79 Z340 79)⟩,⟨Z1187,(R (R Z4872 u72 72) u102 102),Z1187,Z1187⟩,⟨(R Z2055 u56 56),Z6034,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u90 Z3009 90),(R (R Z6876 u44 44) u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4086 u102 102),(R (R Z7725 u44 44) u108 108),(R u79 Z557 79)⟩,⟨(R u92 Z1445 92),Z5266,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2295,(R Z6296 u88 88),Z2295,Z2295⟩,⟨Z3225,Z7014,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z749 79),(R Z4520 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1735,Z5628,Z1735,Z1735⟩,⟨(R u49 Z2522 49),(R Z6558 u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3413,(R Z7185 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z148,Z3682,(R (R Z7378 u44 44) u108 108),Z148⟩,⟨Z1069,(R Z4779 u72 72),Z1069,Z1069⟩,⟨Z1936,(R Z5802 u102 102),Z1936,Z1936⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6777,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z406,Z3875,(R (R (R Z7534 u44 44) u88 88) u108 108),Z406⟩,⟨(R u90 Z1268 90),Z4926,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2130,Z6076,Z2130,Z2130⟩,⟨Z3068,Z6908,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z630 15),Z4222,(R (R Z7749 u44 44) u108 108),(R u15 Z630 15)⟩,⟨Z1497,Z5292,Z1497,Z1497⟩,⟨Z2348,Z6336,Z2348,Z2348⟩,⟨(R u127 Z3251 127),Z7043,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z4564,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1788,Z5694,Z1788,Z1788⟩,⟨(R u113 Z2539 113),(R (R Z6612 u44 44) u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3498,(R Z7208 u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3561,Z7256,(R u65 Z27 65)⟩,⟨(R Z913 u86 86),(R Z4620 u102 102),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1828,Z5728,Z1828,Z1828⟩,⟨Z2594,(R (R Z6676 u44 44) u108 108),Z2594,Z2594⟩⟩,⟨⟨(R Z190 u72 72),Z3733,Z7437,(R Z190 u72 72)⟩,⟨(R u22 Z1091 22),(R Z4830 u72 72),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2004,Z5871,Z2004,Z2004⟩,⟨(R u49 Z2932 49),(R (R Z6813 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z3998 u72 72),(R (R (R Z7560 u44 44) u88 88) u108 108),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1339 90),(R Z5024 u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2169,(R (R Z6150 u44 44) u108 108),Z2169,Z2169⟩,⟨(R u127 Z3154 127),(R Z6948 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u78 Z713 78),Z4366,(R (R Z7803 u44 44) u108 108),(R u78 Z713 78)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5457,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u78 Z2390 78),Z6408,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u127 Z3291 127),(R Z7088 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R (R Z7285 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z966,Z4676,Z966,Z966⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5755 u102 102),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2668 u56 56),Z6714,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R u65 Z239 65),Z3764,Z7472,(R u65 Z239 65)⟩,⟨Z1154,(R Z4858 u72 72),Z1154,Z1154⟩,⟨Z2034,Z5990,Z2034,Z2034⟩,⟨(R Z2990 u26 26),Z6846,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4036 u72 72),Z7696,(R u15 Z518 15)⟩,⟨(R u92 Z1428 92),Z5251,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R Z2212 u44 44),(R (R Z6214 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3208,Z6991,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z732 15),Z4476,(R (R Z7833 u44 44) u108 108),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5504,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2476 u44 44),Z6532,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3328,Z7151,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3656,(R (R (R Z7315 u44 44) u88 88) u108 108),(R u1 Z104 1)⟩,⟨(R u92 Z998 92),(R (R Z4742 u72 72) u102 102),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z1923,Z5785,Z1923,Z1923⟩,⟨(R u113 Z2745 113),Z6754,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3854,(R (R Z7519 u88 88) u116 116),(R u79 Z346 79)⟩,⟨(R u22 Z1194 22),(R Z4879 u72 72),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z6046 u88 88),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z3018,(R Z6882 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z576,Z4104,Z7732,Z576⟩,⟨Z1455,Z5271,Z1455,Z1455⟩,⟨Z2321,Z6309,Z2321,Z2321⟩,⟨(R u63 Z3233 63),Z7020,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4528,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1753,Z5653,Z1753,Z1753⟩,⟨(R u113 Z2527 113),Z6568,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3432,Z7191,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z157,Z3690,(R (R Z7390 u44 44) u108 108),Z157⟩,⟨(R Z1074 u86 86),(R Z4800 u72 72),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1940,(R Z5809 u102 102),Z1940,Z1940⟩,⟨(R u127 Z2846 127),Z6783,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3880,(R (R (R Z7541 u44 44) u88 88) u108 108),(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z4935,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2135,(R (R Z6083 u44 44) u108 108),Z2135,Z2135⟩,⟨(R (R Z3094 u28 28) u44 44),Z6913,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4238,(R (R (R Z7760 u44 44) u108 108) u116 116),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1504,Z5299,Z1504,Z1504⟩,⟨Z2353,(R Z6360 u88 88),Z2353,Z2353⟩,⟨(R u127 Z3255 127),Z7049,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z811,Z4574,Z811,Z811⟩,⟨Z1798,(R Z5708 u102 102),Z1798,Z1798⟩,⟨(R u49 Z2543 49),Z6623,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3508,(R (R Z7212 u88 88) u116 116),Z3508,Z3508⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3527,Z7241,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4590 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1812,Z5713,Z1812,Z1812⟩,⟨(R u49 Z2548 49),(R (R Z6654 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z164,Z3699,(R Z7401 u88 88),Z164⟩,⟨(R u22 Z1080 22),(R Z4805 u72 72),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z1948,Z5824,Z1948,Z1948⟩,⟨(R u120 Z2888 120),(R Z6790 u116 116),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3886,(R Z7546 u88 88),(R u65 Z441 65)⟩,⟨(R u90 Z1323 90),Z5005,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2144,Z6095,Z2144,Z2144⟩,⟨(R u92 Z3110 92),Z6921,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u79 Z659 79),Z4322,(R Z7766 u116 116),(R u79 Z659 79)⟩,⟨Z1530,Z5308,Z1530,Z1530⟩,⟨Z2362,(R Z6372 u88 88),Z2362,Z2362⟩,⟨(R u127 Z3260 127),(R (R Z7063 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R (R Z7267 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z926,Z4634,Z926,Z926⟩,⟨(R Z1843 u44 44),Z5738,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2632 113),(R (R Z6683 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3741,Z7446,(R u1 Z200 1)⟩,⟨(R u22 Z1096 22),(R Z4845 u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2016,Z5954,Z2016,Z2016⟩,⟨(R u113 Z2952 113),Z6833,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4008 u72 72),(R (R Z7583 u44 44) u108 108),(R u78 Z492 78)⟩,⟨(R Z1366 u28 28),Z5050,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2180,(R Z6178 u88 88),Z2180,Z2180⟩,⟨(R u127 Z3166 127),(R Z6955 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u78 Z718 78),Z4432,(R (R Z7808 u44 44) u108 108),(R u78 Z718 78)⟩,⟨Z1606,Z5463,Z1606,Z1606⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6444,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3296 127),(R Z7094 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,Z7292,(R u65 Z65 65)⟩,⟨Z973,Z4696,Z973,Z973⟩,⟨Z1894,Z5761,Z1894,Z1894⟩,⟨(R u49 Z2707 49),Z6722,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3774,(R Z7486 u116 116),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R Z1177 u88 88),(R Z4864 u72 72),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2043,(R (R Z6011 u44 44) u108 108),Z2043,Z2043⟩,⟨(R u90 Z3001 90),Z6861,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z543 79),Z4062,Z7708,(R u79 Z543 79)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z5258,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2231,(R Z6222 u116 116),Z2231,Z2231⟩,⟨Z3217,Z6999,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z742 79),Z4488,(R (R Z7844 u44 44) u108 108),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5600,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2502 u108 108),Z6544,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3392,(R (R Z7166 u44 44) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,(R (R Z7348 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z1023,(R Z4772 u72 72),Z1023,Z1023⟩,⟨Z1929,(R Z5792 u102 102),Z1929,Z1929⟩,⟨(R u22 Z2773 22),Z6763,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z372,Z3862,(R Z7524 u88 88),Z372⟩,⟨Z1248,(R Z4889 u72 72),Z1248,Z1248⟩,⟨Z2108,Z6062,Z2108,Z2108⟩,⟨(R u127 Z3049 127),Z6893,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z593,Z4204,Z7740,Z593⟩,⟨Z1481,(R Z5278 u102 102),Z1481,Z1481⟩,⟨Z2338,Z6320,Z2338,Z2338⟩,⟨(R u63 Z3239 63),(R (R Z7030 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4538,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1761 u102 102),Z5665,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2532 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,(R Z7199 u116 116),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,Z7249,(R u65 Z20 65)⟩,⟨Z864,(R Z4600 u102 102),Z864,Z864⟩,⟨Z1817,(R Z5718 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2572 113),Z6660,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z177,Z3706,(R (R Z7408 u88 88) u116 116),Z177⟩,⟨(R u22 Z1084 22),(R Z4809 u72 72),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1980,Z5839,Z1980,Z1980⟩,⟨(R u120 (R (R Z2908 u88 88) u116 116) 120),(R Z6796 u88 88),(R u120 (R (R Z2908 u88 88) u116 116) 120),(R u120 (R (R Z2908 u88 88) u116 116) 120)⟩⟩,⟨⟨Z455,Z3930,(R Z7550 u88 88),Z455⟩,⟨(R u92 (R u90 Z1327 90) 92),Z5013,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2154,Z6110,Z2154,Z2154⟩,⟨(R u63 Z3126 63),Z6935,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u78 Z705 78),(R Z4334 u102 102),(R Z7779 u116 116),(R u78 Z705 78)⟩,⟨(R u90 (R u78 Z1538 78) 90),Z5436,(R u90 (R u78 Z1538 78) 90),(R u90 (R u78 Z1538 78) 90)⟩,⟨Z2377,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2377,Z2377⟩,⟨Z3264,Z7074,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,(R Z7275 u116 116),(R u1 Z37 1)⟩,⟨Z949,Z4648,Z949,Z949⟩,⟨Z1851,Z5745,Z1851,Z1851⟩,⟨(R u113 Z2636 113),(R (R Z6687 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,Z7452,(R u65 Z221 65)⟩,⟨Z1129,(R (R Z4850 u72 72) u102 102),Z1129,Z1129⟩,⟨Z2025,Z5964,Z2025,Z2025⟩,⟨(R u113 Z2958 113),Z6837,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4016 u72 72) u102 102),(R Z7630 u116 116),(R u78 Z498 78)⟩,⟨(R u92 Z1375 92),Z5218,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2184 u108 108),Z6192,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3195,Z6969,Z3195,Z3195⟩⟩,⟨⟨(R u78 Z722 78),Z4450,Z7814,(R u78 Z722 78)⟩,⟨Z1630,Z5472,Z1630,Z1630⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6504,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,Z7129,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,Z7297,(R u65 Z69 65)⟩,⟨Z980,Z4716,Z980,Z980⟩,⟨Z1912,Z5767,Z1912,Z1912⟩,⟨(R u113 Z2731 113),Z6731,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3800,(R Z7491 u88 88),(R u15 Z308 15)⟩,⟨(R u22 Z1183 22),(R (R Z4869 u72 72) u102 102),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2052,Z6026,Z2052,Z2052⟩,⟨(R u90 Z3006 90),Z6872,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z551 79),Z4080,(R (R Z7718 u44 44) u108 108),(R u79 Z551 79)⟩,⟨(R u92 Z1438 92),Z5262,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R Z2238 u108 108),(R (R Z6275 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3222,Z7010,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z746 79),Z4512,(R (R Z7848 u44 44) u108 108),(R u79 Z746 79)⟩,⟨Z1729,(R Z5608 u102 102),Z1729,Z1729⟩,⟨(R u49 Z2509 49),(R (R Z6552 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,Z7178,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3675,(R (R Z7357 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u22 Z1032 22),(R Z4776 u72 72),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1933,(R Z5797 u102 102),Z1933,Z1933⟩,⟨Z2806,Z6769,Z2806,Z2806⟩⟩,⟨⟨Z377,Z3868,(R Z7529 u88 88),Z377⟩,⟨(R u90 Z1262 90),(R Z4899 u72 72),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2115,Z6067,Z2115,Z2115⟩,⟨(R u127 Z3061 127),(R Z6903 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u92 Z608 92),Z4216,Z7744,(R u92 Z608 92)⟩,⟨Z1494,(R Z5283 u102 102),Z1494,Z1494⟩,⟨Z2344,(R (R Z6331 u44 44) u108 108),Z2344,Z2344⟩,⟨(R u127 Z3248 127),Z7037,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4550,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1770,(R Z5676 u102 102),Z1770,Z1770⟩,⟨(R u113 Z2536 113),Z6598,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3493,(R Z7204 u88 88),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3553,Z7253,(R u65 Z24 65)⟩,⟨(R u90 Z904 90),(R Z4608 u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1822,(R Z5723 u102 102),Z1822,Z1822⟩,⟨(R u113 Z2576 113),Z6672,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z187,Z3719,(R (R Z7418 u44 44) u108 108),Z187⟩,⟨(R u22 Z1088 22),(R Z4827 u72 72),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z1999,Z5859,Z1999,Z1999⟩,⟨Z2912,(R Z6804 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z481 u14 14),(R Z3984 u72 72),(R (R (R Z7557 u44 44) u88 88) u108 108),(R Z481 u14 14)⟩,⟨(R u90 Z1331 90),(R Z5021 u102 102),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2162 u44 44),Z6134,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3151 127),(R (R Z6941 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u78 Z710 78),Z4354,(R (R Z7790 u44 44) u108 108),(R u78 Z710 78)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5454,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u78 Z2384 78),(R (R Z6390 u88 88) u116 116),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u63 Z3270 63),Z7081,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,Z7279,(R u1 Z41 1)⟩,⟨Z962,Z4660,Z962,Z962⟩,⟨(R Z1867 u116 116),Z5752,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2657,Z6700,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R Z7465 u116 116),(R u65 Z232 65)⟩,⟨Z1142,(R Z4854 u72 72),Z1142,Z1142⟩,⟨Z2030,(R Z5976 u88 88),Z2030,Z2030⟩,⟨Z2971,Z6841,Z2971,Z2971⟩⟩,⟨⟨(R u78 Z503 78),(R Z4030 u72 72),Z7693,(R u78 Z503 78)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5243,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R Z2188 u108 108),Z6204,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3200,Z6988,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z728 15),Z4468,(R (R Z7823 u44 44) u108 108),(R u15 Z728 15)⟩,⟨(R Z1656 u88 88),Z5490,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2468,(R (R Z6516 u44 44) u108 108),Z2468,Z2468⟩,⟨Z3324,(R (R Z7147 u44 44) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3647,(R Z7309 u88 88),Z88⟩,⟨Z989,(R Z4736 u72 72),Z989,Z989⟩,⟨(R Z1919 u102 102),Z5779,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2739 113),Z6749,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3847,(R Z7512 u88 88),(R u79 Z341 79)⟩,⟨Z1188,(R (R Z4874 u72 72) u102 102),Z1188,Z1188⟩,⟨(R u120 Z2062 120),Z6035,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u90 Z3010 90),(R (R Z6877 u44 44) u108 108),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z562,(R Z4088 u102 102),(R (R Z7726 u44 44) u108 108),Z562⟩,⟨Z1447,Z5267,Z1447,Z1447⟩,⟨Z2300,Z6298,Z2300,Z2300⟩,⟨Z3226,Z7015,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z750 79),Z4522,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1736,Z5639,Z1736,Z1736⟩,⟨(R u49 Z2524 49),Z6563,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,Z7186,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z152,Z3684,(R Z7380 u116 116),Z152⟩,⟨(R Z1070 u86 86),(R Z4780 u72 72),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1937,(R Z5803 u102 102),Z1937,Z1937⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6779 u88 88),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3876,(R (R Z7536 u88 88) u116 116),(R u1 Z408 1)⟩,⟨Z1274,Z4927,Z1274,Z1274⟩,⟨Z2131,Z6079,Z2131,Z2131⟩,⟨Z3071,Z6909,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z632 15),Z4228,(R Z7751 u116 116),(R u15 Z632 15)⟩,⟨Z1499,Z5294,Z1499,Z1499⟩,⟨Z2349,(R Z6338 u116 116),Z2349,Z2349⟩,⟨(R u127 Z3252 127),Z7046,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4568,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1789,Z5698,Z1789,Z1789⟩,⟨(R u113 Z2540 113),Z6615,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3500,(R Z7209 u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,Z7258,(R u65 Z28 65)⟩,⟨Z917,Z4624,Z917,Z917⟩,⟨Z1830,Z5733,Z1830,Z1830⟩,⟨(R u49 Z2597 49),(R (R (R Z6678 u44 44) u108 108) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z191,Z3735,(R (R Z7439 u44 44) u108 108),Z191⟩,⟨(R u22 Z1092 22),(R Z4831 u72 72),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2007,Z5879,Z2007,Z2007⟩,⟨(R u113 Z2940 113),Z6829,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4002 u72 72),(R Z7562 u88 88),(R (R Z485 u14 14) u26 26)⟩,⟨Z1341,(R Z5025 u102 102),Z1341,Z1341⟩,⟨Z2170,(R (R Z6151 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u127 Z3162 127),(R Z6949 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u78 Z714 78),Z4368,Z7804,(R u78 Z714 78)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5458,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u78 Z2393 78),Z6412,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R u127 (R u120 Z3292 120) 127),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R (R Z7286 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z967,Z4678,Z967,Z967⟩,⟨Z1871,(R Z5756 u102 102),Z1871,Z1871⟩,⟨(R Z2670 u56 56),Z6716,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z244,Z3765,(R (R Z7479 u44 44) u108 108),Z244⟩,⟨Z1167,(R (R Z4859 u72 72) u102 102),Z1167,Z1167⟩,⟨Z2035,Z5992,Z2035,Z2035⟩,⟨Z2992,Z6849,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z519 15),(R Z4044 u72 72),(R (R Z7700 u44 44) u108 108),(R u15 Z519 15)⟩,⟨(R u92 Z1429 92),Z5252,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R Z2214 u44 44),(R (R Z6215 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3211,Z6993,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z735 15),(R Z4478 u102 102),(R (R (R Z7834 u44 44) u108 108) u116 116),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5591,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2477 u44 44),Z6534,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3351,(R (R Z7158 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3658,(R (R Z7317 u88 88) u116 116),(R u65 Z115 65)⟩,⟨Z999,(R Z4744 u72 72),Z999,Z999⟩,⟨Z1925,Z5788,Z1925,Z1925⟩,⟨Z2750,Z6757,Z2750,Z2750⟩⟩,⟨⟨(R Z349 u72 72),Z3858,(R Z7520 u88 88),(R Z349 u72 72)⟩,⟨(R u22 Z1196 22),(R Z4884 u72 72),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2083,(R Z6047 u88 88),Z2083,Z2083⟩,⟨(R u63 Z3024 63),Z6883,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4118,Z7733,(R (R Z588 u28 28) u44 44)⟩,⟨Z1464,Z5273,Z1464,Z1464⟩,⟨Z2326,Z6310,Z2326,Z2326⟩,⟨(R u63 Z3234 63),(R (R Z7022 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4530,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1754,(R Z5654 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2528 113),Z6571,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,Z7192,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z158,Z3691,(R (R Z7391 u44 44) u108 108),Z158⟩,⟨Z1075,(R Z4801 u72 72),Z1075,Z1075⟩,⟨Z1941,(R Z5810 u102 102),Z1941,Z1941⟩,⟨(R u127 Z2847 127),Z6785,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3881,(R Z7542 u88 88),(R u1 Z426 1)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z4955,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2136,(R (R Z6084 u44 44) u108 108),Z2136,Z2136⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6914 u116 116),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4239,(R (R Z7761 u44 44) u108 108),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u22 Z1509 22),Z5301,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2354,(R Z6362 u88 88),Z2354,Z2354⟩,⟨(R u127 Z3256 127),Z7051,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4575,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1799,Z5709,Z1799,Z1799⟩,⟨(R u49 Z2544 49),Z6624,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3510,(R Z7213 u88 88),Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31075 ok31075)
