import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s37808 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 1098953083654209544) (lf 57349)) (node (lf 221207) (lf 107213927120940) (lf 1044953872215113770) (lf 221207)) (node (lf 68723839311901) (lf 105565196386356) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892515) (lf 1098983321566609416) (lf 1892515) (lf 1892515))) (node (node (lf 9740205143286557491204) (lf 3440955) (lf 990868890009960460) (lf 9740205143286557491204)) (node (lf 1035927981531652258) (lf 702640712344371216) (lf 1098987168514752572) (lf 1035927981531652258)) (node (lf 118211393151111) (lf 119861129461846) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 909832139095752740) (lf 16846250187) (lf 16846250187))) (node (node (lf 1187857) (lf 3162467) (lf 118757188403220) (lf 1187857)) (node (lf 32439150206995) (lf 819750793317302296) (lf 32439150206995) (lf 32439150206995)) (node (lf 16040714439) (lf 7084387492795500675124) (lf 16040714439) (lf 16040714439)) (node (lf 1135043461982863540) (lf 909832140437930040) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14429642899) (lf 107214061027352) (lf 972885282657959972) (lf 14429642899)) (node (lf 101717107957927) (lf 9297969746852769595420) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 1116998268757835840) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 120960775348316) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1204363) (lf 3473689) (lf 8560280116893024223240) (lf 1204363)) (node (lf 1564823) (lf 981891933365026870) (lf 8117477217419641045042) (lf 1564823)) (node (lf 1564855) (lf 117659958689846) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 882782499154460684) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 3260741) (lf 9002920912068589207564) (lf 9597722763)) (node (lf 129205167038635) (lf 7379472327789397770256) (lf 7748524331441874059332) (lf 129205167038635)) (node (lf 15638012103) (lf 9297969755648862617644) (lf 15638012103) (lf 15638012103)) (node (lf 7449731119) (lf 882810541465698342) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187977) (lf 3539313) (lf 9002902902068126203924) (lf 1187977)) (node (lf 8929061900174174208146) (lf 105558217064472) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102158438020455122562727954) (lf 927840484519936052) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 14496292924) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959660571) (lf 13087506460) (lf 1044953871812460580) (lf 3959660571)) (node (lf 35737953558553) (lf 7600959364060951412764) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294605) (lf 963883575726948428) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056879) (lf 6789032397843495747592) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 7748371178268217606156) (lf 4630814725)) (node (lf 319523) (lf 109964249923656) (lf 7305793459875714990136) (lf 319523)) (node (lf 614467) (lf 113262583201856) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 860278798225293332) (lf 16040911047) (lf 16040911047))) (node (node (lf 80999653353768227677749252) (lf 3490125) (lf 972867689397911572) (lf 80999653353768227677749252)) (node (lf 11611234445) (lf 79170474967056) (lf 9003056050843736145988) (lf 11611234445)) (node (lf 50033081294923) (lf 900814488574951468) (lf 50033081294923) (lf 50033081294923)) (node (lf 7718199347) (lf 93464864194602) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161207443) (lf 3391869) (lf 972868789983297572) (lf 14161207443)) (node (lf 31339638464533) (lf 100066027552796) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509764628) (lf 864791189650931766) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136905775325369) (lf 1044942878508122180) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15944730714125) (lf 12080930868) (lf 8117450189224807006246) (lf 15944730714125)) (node (lf 136351858475188) (lf 1116978477548601372) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832853149) (lf 105014367084580) (lf 14832853149) (lf 14832853149)) (node (lf 2023615) (lf 8559955857719852957704) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9597689991) (lf 3506479) (lf 9002776796880513089548) (lf 9597689991)) (node (lf 125906229502117) (lf 981902379597906006) (lf 9002956965054864048184) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 688204) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108541542600) (lf 990896931314827284) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1140973575) (lf 3408215) (lf 972875385979420692) (lf 1140973575)) (node (lf 11745419407) (lf 12482723864) (lf 9003002010946742485066) (lf 11745419407)) (node (lf 1053962173196812426) (lf 7084387489496965791790) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66528305913909) (lf 882810542271004722) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 83418980840616371656237060) (lf 864780748316999696) (lf 8560090981101837107236) (lf 83418980840616371656237060)) (node (lf 134702591025301) (lf 7379472334386467536924) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004270019068054) (lf 9298023806540972556346) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9445854496202495295672) (lf 118760813355082) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 121506572230805) (lf 1597524) (lf 990885382684377130) (lf 121506572230805)) (node (lf 1126004372998013082) (lf 136350985551916) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 876645) (lf 828737104602660872) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 8560054936911655288840) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155655) (lf 3408145) (lf 9002893888271801679880) (lf 155655)) (node (lf 778263) (lf 900827139535339566) (lf 972878686527619122) (lf 778263)) (node (lf 68723570745373) (lf 12080283700) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990851) (lf 860277698176778252) (lf 1990851) (lf 1990851))) (node (node (lf 900799099506311300) (lf 3277117) (lf 7453367388276404027404) (lf 900799099506311300)) (node (lf 1400875) (lf 98965710602256) (lf 1098989367538040892) (lf 1400875)) (node (lf 8486430125394151096454) (lf 14630649946) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980418733) (lf 118760074936356) (lf 16980418733) (lf 16980418733))) (node (node (lf 1224988445433233416) (lf 3178857) (lf 7305793440084505690132) (lf 1224988445433233416)) (node (lf 92487031319406406334308386) (lf 837768490630152216) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1695945) (lf 7379562419573154644020) (lf 1695945) (lf 1695945)) (node (lf 2023543) (lf 990896933730746424) (lf 2023543) (lf 2023543))) (node (node (lf 963870385950048390) (lf 109964249595928) (lf 972886382169604132) (lf 963870385950048390)) (node (lf 135802102669479) (lf 7379535384781250838556) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 927851479636213832) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658288700) (lf 134154915668084) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597587) (lf 3391773) (lf 6789068428839538032652) (lf 1597587)) (node (lf 2214830097) (lf 107214866579514) (lf 9002956961756329164850) (lf 2214830097)) (node (lf 70922862567457) (lf 105565599039546) (lf 70922862567457) (lf 70922862567457)) (node (lf 1876133) (lf 909804096918732812) (lf 1876133) (lf 1876133))) (node (node (lf 11476787339) (lf 3211591) (lf 9002956940865608237068) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 810727103401459728) (lf 972888583340376132) (lf 8633859947400709554314)) (node (lf 14564270277) (lf 9150404810258172526636) (lf 14564270277) (lf 14564270277)) (node (lf 16040911023) (lf 945860936248999974) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 3342709) (lf 972892978165727252) (lf 1812111379)) (node (lf 31339638579237) (lf 109956800512024) (lf 31339638579237) (lf 31339638579237)) (node (lf 1089990970752647314) (lf 927840484922605620) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926621122665) (lf 134153237332028) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6107389979) (lf 900827138327379996) (lf 9003056033251550101540) (lf 6107389979)) (node (lf 66524816023605) (lf 9298059818845317169180) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398229021) (lf 119852807913548) (lf 51133398229021) (lf 51133398229021)) (node (lf 1007711) (lf 972854494452875272) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13221568645) (lf 3162407) (lf 9002749775282748817420) (lf 13221568645)) (node (lf 1368227) (lf 117660831105100) (lf 8117450199120411656248) (lf 1368227)) (node (lf 1663171) (lf 12885819456) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 81368088805396) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720907) (lf 3440975) (lf 6789149498030877360148) (lf 86321394720907)) (node (lf 11611185293) (lf 79172354080784) (lf 8117513257211776352326) (lf 11611185293)) (node (lf 50032947060747) (lf 94563637755948) (lf 50032947060747) (lf 50032947060747)) (node (lf 16443662515) (lf 909820588183773226) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 3359103) (lf 7453250307880231714852) (lf 1220629)) (node (lf 64325524299813) (lf 10469605404) (lf 64325524299813) (lf 64325524299813)) (node (lf 12618104422856248573974) (lf 900819988549009462) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641238745) (lf 909835989198389318) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33537319477261) (lf 12483584058) (lf 1044953871946678310) (lf 33537319477261)) (node (lf 33539064487979) (lf 95669054717996) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 14497079391) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 738665109706276872) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208351879) (lf 3227955) (lf 828739301277106188) (lf 11208351879)) (node (lf 1026919682161262724) (lf 702640708586242064) (lf 8560280143281303289912) (lf 1026919682161262724)) (node (lf 47834058006599) (lf 16643981388) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925227) (lf 1098983322371915796) (lf 1925227) (lf 1925227))) (node (node (lf 3154239495) (lf 3539287) (lf 7231952420594004721684) (lf 3154239495)) (node (lf 12953444525) (lf 13825064984) (lf 8560280157574954451026) (lf 12953444525)) (node (lf 51132458639373) (lf 864786791604420654) (lf 51132458639373) (lf 51132458639373)) (node (lf 112434528969722038816768052) (lf 945860937054306354) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 85771907383428) (lf 927848735286345744) (lf 972878685588095012) (lf 85771907383428)) (node (lf 1098979476296319124) (lf 9150359765465805717532) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711885015) (lf 9150512904345811009594) (lf 16711885015) (lf 16711885015)) (node (lf 8255266875) (lf 1044946171204460618) (lf 8255266875) (lf 8255266875))) (node (node (lf 121506840682637) (lf 14362894422) (lf 7453367404769078444074) (lf 121506840682637)) (node (lf 68723839311931) (lf 105564793733166) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 882780300131205128) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 7305739390291907379208) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 8117459179931387346952) (lf 1138821)) (node (lf 1319067) (lf 107214061568046) (lf 118759201669170) (lf 1319067)) (node (lf 95509714830349899516968988) (lf 136351522422836) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7852597349) (lf 860280996711710732) (lf 7852597349) (lf 7852597349))) (node (node (lf 109960827576452) (lf 3440961) (lf 8560172032700990390284) (lf 109960827576452)) (node (lf 58827831894059) (lf 109960827043856) (lf 1098993765584617532) (lf 58827831894059)) (node (lf 57729259987013) (lf 16912449648) (lf 57729259987013) (lf 57729259987013)) (node (lf 16913350828) (lf 1044940127917113380) (lf 16913350828) (lf 16913350828))) (node (node (lf 9731956877) (lf 3539307) (lf 8117450179329202356244) (lf 9731956877)) (node (lf 100617462112403) (lf 98961684070424) (lf 100617462112403) (lf 100617462112403)) (node (lf 13826064528) (lf 9150449850652492824628) (lf 13826064528) (lf 13826064528)) (node (lf 16712130803) (lf 1098983324787834936) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759285257) (lf 13086916632) (lf 972888581192892452) (lf 31337759285257)) (node (lf 9076653869361651925158) (lf 9297996768450533867548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855771) (lf 927851480038883400) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599029) (lf 1098999263142838335) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 972858892767887372) (lf 1409359877)) (node (lf 4362346513) (lf 107214866874426) (lf 9003056040948131495986) (lf 4362346513)) (node (lf 11806492703664705601568) (lf 12482936890) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892455) (lf 118756651819020) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3424585) (lf 8560280119092047478796) (lf 13624500363)) (node (lf 33538124898341) (lf 837748701165731856) (lf 8117513256112264724548) (lf 33538124898341)) (node (lf 119310502109321) (lf 837764096207568940) (lf 119310502109321) (lf 119310502109321)) (node (lf 1657395039200723048) (lf 990883183862710310) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3422773267) (lf 3424633) (lf 990910675210174484) (lf 3422773267)) (node (lf 33538661834773) (lf 119852807847960) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995624981) (lf 1135006070466052148) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872496543863466164280) (lf 909834889686761540) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698127515) (lf 107212853379100) (lf 972878685722312742) (lf 14698127515)) (node (lf 11511308769138242387992) (lf 85769423781916) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 68725718556701) (lf 138546787516492) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 6567707497755597504520) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11074183301) (lf 3326247) (lf 8117315066942334484492) (lf 11074183301)) (node (lf 29140078338053) (lf 113262784577614) (lf 7748524324844804292664) (lf 29140078338053)) (node (lf 55531042086981) (lf 113263120072776) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642313) (lf 882786897200971796) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95118293049477) (lf 3162451) (lf 8117315071340380995604) (lf 95118293049477)) (node (lf 1433647) (lf 819740897712504856) (lf 9003002008747719229510) (lf 1433647)) (node (lf 99740291179273090748661770) (lf 94565516869676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846315699) (lf 118760074985514) (lf 16846315699) (lf 16846315699))) (node (node (lf 46730922074117) (lf 3473791) (lf 8560054952304818077732) (lf 46730922074117)) (node (lf 101716973740197) (lf 119857237147676) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 1135007169977614390) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956185273) (lf 118760544133190) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51131384569877) (lf 13423108168) (lf 828755793951522858) (lf 51131384569877)) (node (lf 94905178124558541550600218) (lf 105564659515436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2105565) (lf 666607518017028104) (lf 2105565) (lf 2105565)) (node (lf 8657969217) (lf 8560027915313891016712) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 7748461250260765179916) (lf 13356032135)) (node (lf 56628540203047) (lf 79170474541072) (lf 945863679390810172) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 13825343566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181262891) (lf 860288694903832612) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745239183) (lf 3490139) (lf 972878684514353172) (lf 11745239183)) (node (lf 105564794618000) (lf 917528) (lf 1099005866923688040) (lf 105564794618000)) (node (lf 1695823) (lf 95663149383726) (lf 1695823) (lf 1695823)) (node (lf 136905641320629) (lf 1098976173398417458) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 98966516703364) (lf 89619862257680) (lf 909817289648865316) (lf 98966516703364)) (node (lf 31339772796967) (lf 6862999529118679597084) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 900825483691229248) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 118761349439570) (lf 16980599003) (lf 16980599003))) (node (node (lf 990879889489084564) (lf 1335408) (lf 7453376411968333201450) (lf 990879889489084564)) (node (lf 33539064438813) (lf 11677630510) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892581) (lf 909801897895477256) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 8560117987306438590472) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 8560235080896750436360) (lf 1138823)) (node (lf 1269911) (lf 900827140072210486) (lf 972885283597484082) (lf 1269911)) (node (lf 516151) (lf 109963377180726) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 828739303625916428) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033271307) (lf 3547567) (lf 7748542315054057996300) (lf 5033271307)) (node (lf 90068884532266470469812234) (lf 119856431841296) (lf 1044956066809086012) (lf 90068884532266470469812234)) (node (lf 1477237857281687620) (lf 7084360466799689891884) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7584211051) (lf 860280998456541222) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731940489) (lf 3441009) (lf 7748524305053594992660) (lf 9731940489)) (node (lf 102816619585683) (lf 1135006070465789976) (lf 102816619585683) (lf 102816619585683)) (node (lf 63228026183699) (lf 900818887158333492) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880279) (lf 108864469516348) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428896601853558792) (lf 13087146008) (lf 972892979239469092) (lf 10330428896601853558792)) (node (lf 1515577) (lf 864776897878818844) (lf 1515577) (lf 1515577)) (node (lf 1126020867820241050) (lf 1117002666804412488) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16980549853) (lf 1099005860212703327) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 6789140486433576091660) (lf 2483134469)) (node (lf 12953329809) (lf 927851487487967304) (lf 118759604322360) (lf 12953329809)) (node (lf 1153027620231119008) (lf 136351925076026) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040927463) (lf 1044912086343999500) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957921293) (lf 3260747) (lf 738671706776043540) (lf 24740957921293)) (node (lf 11068316684945203691532) (lf 9150449830861283524624) (lf 1044953873959944260) (lf 11068316684945203691532)) (node (lf 15638012041) (lf 864785692092792876) (lf 15638012041) (lf 15638012041)) (node (lf 202318730371176) (lf 860285396771553322) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 10403094675) (lf 3539321) (lf 9003001981259928535060) (lf 10403094675)) (node (lf 64324987412501) (lf 136347495596056) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045637) (lf 9150422830154240180278) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554777) (lf 118760410701892) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14698111115) (lf 1135014318951071772) (lf 990883183661121574) (lf 14698111115)) (node (lf 136902151184565) (lf 8043708243428550230044) (lf 136902151184565) (lf 136902151184565)) (node (lf 12839492372788973043740) (lf 1135026961187029076) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056439) (lf 7305577260705321746440) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1105927) (lf 3391789) (lf 7748398199865981878284) (lf 1105927)) (node (lf 10773348923200854310916) (lf 117660831105108) (lf 972888582535069752) (lf 10773348923200854310916)) (node (lf 97926681115941660810297348) (lf 13422690376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835915977) (lf 945860935041040404) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 774704907278172292) (lf 3342675) (lf 7453250299084138692628) (lf 774704907278172292)) (node (lf 11142328850567594819598) (lf 1116978477548142616) (lf 990910678834053194) (lf 11142328850567594819598)) (node (lf 120410416439435) (lf 810743596075876398) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528306159701) (lf 1098983323848310826) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 83418980732527781374738436) (lf 878287698908119056) (lf 7231925407792333471780) (lf 83418980732527781374738436)) (node (lf 134702322573477) (lf 6641602571436743295004) (lf 134702322573477) (lf 134702322573477)) (node (lf 118211661586583) (lf 7379562422871689527354) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360888) (lf 1044943972181205062) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127663781805736280076) (lf 622659) (lf 8117396148228301717546) (lf 85837127663781805736280076)) (node (lf 138001260044443) (lf 11543412780) (lf 138001260044443) (lf 138001260044443)) (node (lf 1777825) (lf 860280996443275272) (lf 1777825) (lf 1777825)) (node (lf 2105593) (lf 7231889363602151653384) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40133315338247) (lf 3522871) (lf 9002839847275296391180) (lf 40133315338247)) (node (lf 127005875364007) (lf 7084252365015470014480) (lf 1098986069003108412) (lf 127005875364007)) (node (lf 113812943986823) (lf 14630469716) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925323) (lf 882810541331480612) (lf 1925323) (lf 1925323))) (node (node (lf 11745222791) (lf 3277149) (lf 882786895388966932) (lf 11745222791)) (node (lf 12886327440) (lf 864785690750451736) (lf 12886327440) (lf 12886327440)) (node (lf 12322920488879339913230) (lf 7379517383576880857140) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136905641205941) (lf 101161445589048) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5838675991) (lf 1335320) (lf 1098968476816998436) (lf 5838675991)) (node (lf 65424633258023) (lf 7600869292068403839004) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626072694859) (lf 927847081589702720) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 1044950569250971730) (lf 16846250203) (lf 16846250203))) (node (node (lf 270363) (lf 16644595832) (lf 8117477213021594533930) (lf 270363)) (node (lf 35738221977629) (lf 136351119769646) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876131) (lf 990896930509520904) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 945830694041911304) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90117) (lf 3293453) (lf 7748515291257270468616) (lf 90117)) (node (lf 221199) (lf 963877534184423468) (lf 1098997067743658026) (lf 221199)) (node (lf 33538661785629) (lf 109963242962996) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990891) (lf 1098953083654496264) (lf 1990891) (lf 1990891))) (node (node (lf 9740205143287027277830) (lf 3473723) (lf 1044912086343712780) (lf 9740205143287027277830)) (node (lf 1035923583015338118) (lf 9150287701274697891856) (lf 118760812396604) (lf 1035923583015338118)) (node (lf 127008023044231) (lf 14362214486) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846250155) (lf 909817291058266148) (lf 16846250155) (lf 16846250155))) (node (node (lf 9346855575561) (lf 3195235) (lf 990873288056471572) (lf 9346855575561)) (node (lf 63225878454323) (lf 864786790262095896) (lf 63225878454323) (lf 63225878454323)) (node (lf 13893165199) (lf 7379535397975390371892) (lf 13893165199) (lf 13893165199)) (node (lf 1117027414004498612) (lf 909828286174543928) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12282159239) (lf 107214463729688) (lf 8117450188125295378468) (lf 12282159239)) (node (lf 101717107957911) (lf 7379517370382741323804) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139091) (lf 1135012667535753280) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889558077) (lf 127557845901416) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1335435) (lf 3490073) (lf 9003001974662858768392) (lf 1335435)) (node (lf 1564815) (lf 107214598438966) (lf 9002920932959310135346) (lf 1564815)) (node (lf 1564847) (lf 12214730806) (lf 1564847) (lf 1564847)) (node (lf 15638241445) (lf 891817738975625228) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403029131) (lf 3293509) (lf 972892977628856332) (lf 10403029131)) (node (lf 102816082649227) (lf 774698305845559312) (lf 972886384317087812) (lf 102816082649227)) (node (lf 13490512009) (lf 6863008545114027376684) (lf 13490512009) (lf 13490512009)) (node (lf 16040943823) (lf 882796792805621798) (lf 16040943823) (lf 16040943823))) (node (node (lf 1319057) (lf 3178869) (lf 7748542319452104507412) (lf 1319057)) (node (lf 8929061901273685835922) (lf 105558753935384) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1089990970954113218) (lf 98961684267060) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 120959097602108) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107144219) (lf 878297595318222876) (lf 1098997067341004836) (lf 6107144219)) (node (lf 66524816023607) (lf 900805693018800156) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 981897974504865868) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056863) (lf 630578718649188360) (lf 1056863) (lf 1056863)))) (node (node (node (lf 9463472261) (lf 3260709) (lf 972867688861040652) (lf 9463472261)) (node (lf 352291) (lf 1135017070347386952) (lf 7453367412465659838520) (lf 352291)) (node (lf 680003) (lf 12885590080) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 747678908379611156) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000833945388945089052676) (lf 3539277) (lf 8117306064141126238228) (lf 81000833945388945089052676)) (node (lf 1417387) (lf 963849490866470928) (lf 8117477228414757322822) (lf 1417387)) (node (lf 58829174317131) (lf 7600959372857044434988) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577896691) (lf 882810541734133802) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013756563) (lf 3416479) (lf 6789167521225479897124) (lf 12013756563)) (node (lf 64325255864357) (lf 102265050841116) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 9150449851752004452406) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 1044942872669577284) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 33537051025429) (lf 13087703092) (lf 9002893904764476096550) (lf 33537051025429)) (node (lf 136352328261814) (lf 1134992876326518812) (lf 136352328261814) (lf 136352328261814)) (node (lf 139103053766813) (lf 105014501302310) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 9002677715489687502856) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10134560903) (lf 3522863) (lf 6789203536828359393292) (lf 10134560903)) (node (lf 810742502000967812) (lf 117660831318102) (lf 990910677626093624) (lf 810742502000967812)) (node (lf 1026930679425286276) (lf 14362001484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1117020816129425608) (lf 990873288258060308) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3154255887) (lf 3424599) (lf 8560090972305744085012) (lf 3154255887)) (node (lf 16040452263) (lf 12885426200) (lf 990910679370924114) (lf 16040452263)) (node (lf 51132458688581) (lf 837765193840148526) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727329169461) (lf 882803389875388466) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516339626131) (lf 900827137522073616) (lf 9002812838871671652388) (lf 99516339626131)) (node (lf 134702322458773) (lf 774704902915325980) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270018969750) (lf 900822185156345914) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2056315) (lf 118760812568650) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230797) (lf 14362001443) (lf 1044928579018129450) (lf 121506572230797)) (node (lf 35738222026805) (lf 138550008840236) (lf 35738222026805) (lf 35738222026805)) (node (lf 942181) (lf 105012487749640) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 9002812823478508863496) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3440913) (lf 7453376393276635529224) (lf 155659)) (node (lf 516111) (lf 107214061273134) (lf 9002839868166017318962) (lf 516111)) (node (lf 95507501207548606221221916) (lf 117659824472116) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1990819) (lf 738667311078342668) (lf 1990819) (lf 1990819))) (node (node (lf 900799099506311300) (lf 3350935) (lf 7748515293456293724172) (lf 900799099506311300)) (node (lf 32438747504683) (lf 100065222246416) (lf 118761349333052) (lf 32438747504683)) (node (lf 8486466154191170060422) (lf 136354072559706) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16913350884) (lf 118758262431780) (lf 16913350884) (lf 16913350884))) (node (node (lf 1224996691971784716) (lf 3211625) (lf 7453367392674450538516) (lf 1224996691971784716)) (node (lf 92487031301390908245950482) (lf 864790088797028376) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 13893181585) (lf 864790089602433076) (lf 13893181585) (lf 13893181585)) (node (lf 8121147479) (lf 990893079467360312) (lf 8121147479) (lf 8121147479))) (node (node (lf 13745439023113) (lf 10939367448) (lf 8560181053094384680996) (lf 13745439023113)) (node (lf 100617327796375) (lf 837755298235498524) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139035) (lf 109956800544840) (lf 138003542139035) (lf 138003542139035)) (node (lf 14020102025499227422780) (lf 134154915053663) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 7158066364012550996100) (lf 3440925) (lf 666609714691473420) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 927848738104918074) (lf 1098997068280528946) (lf 4362346525)) (node (lf 11806208975238779568160) (lf 109963645616186) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547845) (lf 945860934504169484) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3227975) (lf 990910674673303564) (lf 13624270987)) (node (lf 8633913990596238000266) (lf 9297969740255699828752) (lf 8117477227315245695044) (lf 8633913990596238000266)) (node (lf 15638012101) (lf 7084387488397454164012) (lf 15638012101) (lf 15638012101)) (node (lf 16040714415) (lf 118760074952742) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422724115) (lf 3252619) (lf 8117513229723985657876) (lf 3422724115)) (node (lf 31339638579221) (lf 109958679560216) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929206034056095482002) (lf 927840486801653812) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 134148203995196) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537361555) (lf 107212853313564) (lf 765703200144965670) (lf 10537361555)) (node (lf 66524279119897) (lf 927827290380402716) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718605853) (lf 7516880972) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 8117197971152999383048) (lf 974959) (lf 974959)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 6272640659568023879692) (lf 10000375941)) (node (lf 1400995) (lf 119859854393420) (lf 8560172056890246201400) (lf 1400995)) (node (lf 1728707) (lf 136352327729216) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 105013293056020) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049483) (lf 3457359) (lf 747678906030800916) (lf 95118293049483)) (node (lf 1417381) (lf 1134986279256752144) (lf 1044953874094161990) (lf 1417381)) (node (lf 58829174300683) (lf 94565516804140) (lf 58829174300683) (lf 58829174300683)) (node (lf 16577880275) (lf 909832139498405930) (lf 16577880275) (lf 16577880275))) (node (node (lf 46730922074131) (lf 3383707) (lf 7748398213060121411620) (lf 46730922074131)) (node (lf 64325524299797) (lf 113260167282716) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311441748167) (lf 9150485880549023481910) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641238713) (lf 909835982755938374) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51129505521677) (lf 13087752250) (lf 801734196187250730) (lf 51129505521677)) (node (lf 33539064487963) (lf 98967589650476) (lf 33539064487963) (lf 33539064487963)) (node (lf 778327) (lf 860264503768612872) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 7231862342004387381256) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355835527) (lf 3277107) (lf 7231952416195958210572) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 9663873040) (lf 9003002001051137835064) (lf 8412526040113556504708)) (node (lf 56630687948871) (lf 16912449612) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449960491) (lf 860278799299035172) (lf 7449960491) (lf 7449960491))) (node (node (lf 5301985295) (lf 3359067) (lf 7305739396888977145876) (lf 5301985295)) (node (lf 11745468561) (lf 688152) (lf 9003002015344788996178) (lf 11745468561)) (node (lf 12249052438445024641036) (lf 9150449847353957941294) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 112434676543674628493180980) (lf 118760075051058) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 98966516703378) (lf 107212048072720) (lf 8117396144929766834212) (lf 98966516703378)) (node (lf 1098977826827436180) (lf 9297933718055750565916) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762043081) (lf 1116994970223018042) (lf 136903762043081) (lf 136903762043081)) (node (lf 8255135803) (lf 1098989372571549770) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572181645) (lf 14631067738) (lf 972885283060613162) (lf 121506572181645)) (node (lf 33539064504365) (lf 109962840309806) (lf 33539064504365) (lf 33539064504365)) (node (lf 942147) (lf 891817738707189768) (lf 942147) (lf 942147)) (node (lf 3293443) (lf 7748461248061741924360) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 9002902895471056437256) (lf 1204357)) (node (lf 1319063) (lf 98961684193332) (lf 990889780730888242) (lf 1319063)) (node (lf 1564735) (lf 138550545711156) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 860285394758287372) (lf 7047258181) (lf 7047258181))) (node (node (lf 1138699) (lf 3473729) (lf 9002893890470824935436) (lf 1138699)) (node (lf 58827831861259) (lf 9664299024) (lf 120960775323708) (lf 58827831861259)) (node (lf 40136939708425) (lf 138555109113976) (lf 40136939708425) (lf 40136939708425)) (node (lf 138554170441900) (lf 1044925280483532836) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 9731956873) (lf 3285391) (lf 8560172037099036901396) (lf 9731956873)) (node (lf 133602945179827) (lf 981883680853491736) (lf 133602945179827) (lf 133602945179827)) (node (lf 50033618231379) (lf 9298023803242437673012) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 1098979471933562936) (lf 16712130791) (lf 16712130791))) (node (node (lf 31338296188937) (lf 117658683621400) (lf 8117477209723059650596) (lf 31338296188937)) (node (lf 9076653869361651925142) (lf 7379562406379015110684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407790235) (lf 8043708267617806041160) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599005) (lf 1098999268176199772) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 8559955859918876213260) (lf 2483101701)) (node (lf 10805813393) (lf 105558753960000) (lf 882806686598266936) (lf 10805813393)) (node (lf 11806492703664705568800) (lf 117660227125306) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 990896930777956364) (lf 7047274567) (lf 7047274567))) (node (node (lf 7453250302387237781643) (lf 3162443) (lf 9003001976861882023948) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 9150422809263519252496) (lf 8560235113882099269700) (lf 24741897609229)) (node (lf 128106595131529) (lf 9150422824656682041388) (lf 128106595131529) (lf 128106595131529)) (node (lf 202317723713640) (lf 1044940128051331110) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 5570256915) (lf 3449251) (lf 1044953870738718740) (lf 5570256915)) (node (lf 64325524299827) (lf 7516815384) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158341) (lf 9298122882434240004148) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259417144) (lf 909834883244310596) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12550627475) (lf 963877533110681628) (lf 882796790993616934) (lf 12550627475)) (node (lf 106115288719541) (lf 1116978477548535836) (lf 106115288719541) (lf 106115288719541)) (node (lf 68725718491165) (lf 1135043453861691468) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105591) (lf 6789068426640514777096) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221666949) (lf 3162411) (lf 6789167508031340363788) (lf 13221666949)) (node (lf 55528894341157) (lf 963883583041880142) (lf 972886383511781432) (lf 55528894341157)) (node (lf 97926681115943860034904130) (lf 13422461000) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 13282196226605860044900) (lf 891817739512496148) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 702640716170477700) (lf 3195219) (lf 9002758786880050085908) (lf 702640716170477700)) (node (lf 25841409253391) (lf 900805692213133336) (lf 9003056051943247773766) (lf 25841409253391)) (node (lf 99740291233316286277107722) (lf 1116987273641623596) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16309182643) (lf 118758665084970) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801155093) (lf 3506559) (lf 9002776810074652622884) (lf 46732801155093)) (node (lf 101716973740181) (lf 10469900316) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 963870381587464246) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956054201) (lf 990900782491205702) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 51131384569869) (lf 13423370312) (lf 7231952432688632627242) (lf 51131384569869)) (node (lf 102816351084699) (lf 109962706092076) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810593) (lf 860277697908342792) (lf 1810593) (lf 1810593)) (node (lf 17249050873) (lf 9002749773083725561864) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 972878683977482252) (lf 7305658333200028598407)) (node (lf 10847144907794593103878) (lf 1116971880478343184) (lf 118760409694268) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 136353267253326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13355992209000575352874) (lf 828752497765449764) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 13892722831) (lf 3539291) (lf 8117396136133673811988) (lf 13892722831)) (node (lf 12886327468) (lf 16643981336) (lf 9003056064037875679324) (lf 12886327468)) (node (lf 61028197556295) (lf 1135002771931103278) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664576181) (lf 1098983324385181746) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 107212048302096) (lf 118758262145060) (lf 1237015)) (node (lf 31339772698647) (lf 7084360458003596869660) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398278219) (lf 900825484228100160) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 990907379560972370) (lf 16980598971) (lf 16980598971))) (node (node (lf 990879889489084556) (lf 917571) (lf 8560181056392919564330) (lf 990879889489084556)) (node (lf 68723570860077) (lf 117659421818926) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925349) (lf 945860934235734024) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 882780298319200264) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 9002956938666584981512) (lf 1204359)) (node (lf 1269903) (lf 107214598144054) (lf 8117450195821876772914) (lf 1269903)) (node (lf 516143) (lf 12214435894) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 105012756185100) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033287691) (lf 3178821) (lf 972888579582279692) (lf 5033287691)) (node (lf 90068884532267569981440010) (lf 9664593936) (lf 1098999263142838332) (lf 90068884532267569981440010)) (node (lf 13490512069) (lf 7379508371979579588652) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 860285396503117862) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715085) (lf 3457393) (lf 972886381095862292) (lf 10805715085)) (node (lf 6863008549520194945170) (lf 837769590141796376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102158438020456222141603906) (lf 8043681235024925491252) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880247) (lf 111057050353724) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428900450345598984) (lf 136352529055768) (lf 8117513238520078680100) (lf 10330428900450345598984)) (node (lf 35737953558581) (lf 9150449837458353291292) (lf 35737953558581) (lf 35737953558581)) (node (lf 1126020867820175514) (lf 1135017065582329928) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1153060609606975708) (lf 5460866824533992112136) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 738667308729532428) (lf 4630618117)) (node (lf 1319057) (lf 109964249694280) (lf 990893079265771576) (lf 1319057)) (node (lf 1597507) (lf 138550948364346) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 1098983321835044876) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143965709) (lf 3342667) (lf 7231862348601457147924) (lf 42333143965709)) (node (lf 1351112876580225060) (lf 9298023783451228373008) (lf 1098997069488488516) (lf 1351112876580225060)) (node (lf 128107668906121) (lf 864785693971841068) (lf 128107668906121) (lf 128107668906121)) (node (lf 1990771) (lf 860288695306485802) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 3187075) (lf 9003056024455457079316) (lf 12013707411)) (node (lf 33538930286629) (lf 94568469331996) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995510293) (lf 9297996782744185028662) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775554745) (lf 118760409915460) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698373275) (lf 11544059948) (lf 7453367402570055188518) (lf 14698373275)) (node (lf 105565532897460) (lf 9150512887853136592924) (lf 105565532897460) (lf 105565532897460)) (node (lf 12839492372788972978204) (lf 138546787516500) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2056431) (lf 7748299118475156291592) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617319431) (lf 3457325) (lf 972870987395973132) (lf 2617319431)) (node (lf 10773348927598900822020) (lf 13087146068) (lf 8117477220718175928376) (lf 10773348927598900822020)) (node (lf 97926681115943859833552900) (lf 136352864600136) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136904835899593) (lf 945837291984273428) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 774704907479523460) (lf 3391829) (lf 9002776801278559600660) (lf 774704907479523460)) (node (lf 11745452199) (lf 11543085080) (lf 1044953874362597450) (lf 11745452199)) (node (lf 1053962173398212802) (lf 6863008546213539004462) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727597867093) (lf 1098971775352168490) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83418980840616371656237074) (lf 10939924496) (lf 7305712384087305895972) (lf 83418980840616371656237074)) (node (lf 134702322573461) (lf 6715389547731715719196) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 864793388674187322) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812229816) (lf 1098987173548294214) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663780156267462668) (lf 1597516) (lf 882798990016872490) (lf 85837127663780156267462668)) (node (lf 855786745484361882) (lf 117659287601196) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2105505) (lf 860285394489851912) (lf 2105505) (lf 2105505)) (node (lf 17249018049) (lf 7305676339897124077576) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 40133852274697) (lf 3277113) (lf 882782497342455820) (lf 40133852274697)) (node (lf 127005338427527) (lf 7379400270195359711248) (lf 118760543928380) (lf 127005338427527)) (node (lf 127008023060679) (lf 917588) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925291) (lf 882795693293994020) (lf 1925291) (lf 1925291))) (node (node (lf 13892706439) (lf 3342685) (lf 891794094777925652) (lf 13892706439)) (node (lf 12886311056) (lf 94563100622872) (lf 12886311056) (lf 12886311056)) (node (lf 13893198023) (lf 819754093865517108) (lf 13893198023) (lf 13893198023)) (node (lf 139104664461493) (lf 882810542673657912) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838659603) (lf 1597464) (lf 7305793448880598712356) (lf 5838659603)) (node (lf 93694038668630720082395158) (lf 810733700471226396) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104575551798932480008470554) (lf 105558754033728) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250171) (lf 1098993770618060882) (lf 16846250171) (lf 16846250171))) (node (node (lf 270359) (lf 900814494413422636) (lf 8560199070791429079082) (lf 270359)) (node (lf 68723839311925) (lf 138550143057966) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925351) (lf 990866691188293640) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 118756383096840) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 972885280778911752) (lf 155653)) (node (lf 778267) (lf 981891932693938220) (lf 8560280135584721895466) (lf 778267)) (node (lf 68723570810925) (lf 12080218164) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925315) (lf 860268902083624972) (lf 1925315) (lf 1925315))) (node (node (lf 9740205143287027277828) (lf 3506491) (lf 1098955282677465100) (lf 9740205143287027277828)) (node (lf 1035927981061849222) (lf 9297861653864642740240) (lf 990902974870536252) (lf 1035927981061849222)) (node (lf 8486466157489772093634) (lf 136353804124246) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15772246187) (lf 945860936114782244) (lf 15772246187) (lf 15772246187))) (node (node (lf 18143082815497) (lf 3309923) (lf 1044916484390223892) (lf 18143082815497)) (node (lf 63225878470707) (lf 95662612267032) (lf 63225878470707) (lf 63225878470707)) (node (lf 16040714383) (lf 837768492375031860) (lf 16040714383) (lf 16040714383)) (node (lf 1135041812513980596) (lf 945860937456959544) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14429642887) (lf 107214597963800) (lf 8560172045895129923620) (lf 14429642887)) (node (lf 135802102669491) (lf 819740899725983772) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439131) (lf 1116998268757901376) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329235005) (lf 127557845188703) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1597579) (lf 3522841) (lf 9003056017858387312648) (lf 1597579)) (node (lf 855771900466610318) (lf 1116999922186387510) (lf 972892980178993202) (lf 855771900466610318)) (node (lf 1581121) (lf 136351656640566) (lf 1581121) (lf 1581121)) (node (lf 2007269) (lf 891789698409218060) (lf 2007269) (lf 2007269))) (node (node (lf 11476770955) (lf 3342661) (lf 8117513225325939146764) (lf 11476770955)) (node (lf 6862972516324592599178) (lf 783705505637187600) (lf 8117459212916736180292) (lf 6862972516324592599178)) (node (lf 128107668906183) (lf 7084369473998944649260) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943791) (lf 891817740720455718) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 3277173) (lf 8117477200926966628372) (lf 1204243)) (node (lf 1482805) (lf 1116998268757737496) (lf 1482805) (lf 1482805)) (node (lf 981902380672499858) (lf 98963563315252) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 120952655151164) (lf 2039929) (lf 2039929))) (node (node (lf 3959644179) (lf 878301993364799516) (lf 8560280132286187012132) (lf 3959644179)) (node (lf 66524279136281) (lf 7896107269240841109532) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398294557) (lf 1135020364117164108) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 7231754255613330292744) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 8117306059743079727116) (lf 10000343173)) (node (lf 417827) (lf 113262784528460) (lf 7748515317645549535288) (lf 417827)) (node (lf 1614019) (lf 117660629778496) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 828743699524943892) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017446539126980612) (lf 3359055) (lf 8560027921910960783380) (lf 81000834017446539126980612)) (node (lf 11611234469) (lf 981863889644388368) (lf 8560199086184591867974) (lf 11611234469)) (node (lf 43435877294091) (lf 900814489111822380) (lf 43435877294091) (lf 43435877294091)) (node (lf 16846332147) (lf 882798991828877354) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161240211) (lf 3506557) (lf 765702100633337892) (lf 14161240211)) (node (lf 64325255864341) (lf 105563585773596) (lf 64325255864341) (lf 64325255864341)) (node (lf 12617996332616565440534) (lf 9298023804341949300790) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303956283609) (lf 1098986074036666436) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 51129237069837) (lf 12215148598) (lf 8117459196424061763622) (lf 51129237069837)) (node (lf 136352328261812) (lf 9298140883638609985564) (lf 136352328261812) (lf 136352328261812)) (node (lf 16980353181) (lf 107764958093380) (lf 16980353181) (lf 16980353181)) (node (lf 1153058960071049406) (lf 6272631650169745866760) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 11208302727) (lf 3162419) (lf 801717703512834060) (lf 11208302727)) (node (lf 1026919682631049378) (lf 119859854573658) (lf 1044953873154637880) (lf 1026919682631049378)) (node (lf 125357547602052) (lf 14630469708) (lf 125357547602052) (lf 125357547602052)) (node (lf 136355080093896) (lf 1044940126843371540) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5301739535) (lf 3473751) (lf 9002812830075578630164) (lf 5301739535)) (node (lf 16040452239) (lf 13422362648) (lf 1044953874899468370) (lf 16040452239)) (node (lf 42336231399437) (lf 9150422825756193669166) (lf 42336231399437) (lf 42336231399437)) (node (lf 112434676557187077582389300) (lf 891817741525762098) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 99516339626117) (lf 107212048007184) (lf 828752495416639524) (lf 99516339626117)) (node (lf 828761849185206420) (lf 774704903452196892) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1108003719927611542) (lf 900822185693216826) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389615707) (lf 990902975072010314) (lf 8389615707) (lf 8389615707))) (node (node (lf 88521223348365) (lf 14362632278) (lf 1098971775351881770) (lf 88521223348365)) (node (lf 35738222026797) (lf 98967723868206) (lf 35738222026797) (lf 35738222026797)) (node (lf 876647) (lf 74773166522376) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 828737102253850632) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 7748524298456525225992) (lf 77978150488493595035746308)) (node (lf 778255) (lf 927837185984978990) (lf 882803388063383602) (lf 778255)) (node (lf 95509714830349899919687724) (lf 119858847760436) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 8929278100447367282850) (lf 860278797688422412) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 109960357789828) (lf 3375425) (lf 972885281047347212) (lf 109960357789828)) (node (lf 32438613270539) (lf 102264245534736) (lf 990907372917112892) (lf 32438613270539)) (node (lf 8486466157489704943750) (lf 138553095848026) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 138554170441900) (lf 990896932388569124) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 1224996691971784712) (lf 3309929) (lf 7748515297854340235284) (lf 1224996691971784712)) (node (lf 92487031319405306755432466) (lf 900818886352863256) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1695889) (lf 864790090139303988) (lf 1695889) (lf 1695889)) (node (lf 8121147447) (lf 1044940129259290680) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759301641) (lf 13086851096) (lf 9002902910864219226148) (lf 31337759301641)) (node (lf 135801968418983) (lf 837755300114546716) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 981894675969966152) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020088513050675216444) (lf 1044956072647655516) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1089541) (lf 3473693) (lf 7231790286609372577804) (lf 1089541)) (node (lf 2214797329) (lf 963877535123947578) (lf 8560280139982768406578) (lf 2214797329)) (node (lf 11806492703664705601592) (lf 12482871354) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547813) (lf 945832893937762316) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476885643) (lf 3293511) (lf 1044953870201847820) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 819734302119346192) (lf 8560199085085080240196) (lf 8633913991695749628042)) (node (lf 13490495625) (lf 7379535393577343860780) (lf 13490495625) (lf 13490495625)) (node (lf 1076488969238724782) (lf 118758396649510) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5570207763) (lf 3375481) (lf 8560235087493820203028) (lf 5570207763)) (node (lf 64325255864371) (lf 113254932774936) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995625029) (lf 9298086853637220974644) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515496) (lf 891820491177246788) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537361547) (lf 927831143905607708) (lf 7453250308979743342630) (lf 10537361547)) (node (lf 66524816023577) (lf 85767544733724) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718556749) (lf 136347495596108) (lf 68725718556749) (lf 68725718556749)) (node (lf 909407) (lf 8559919828922833928200) (lf 909407) (lf 909407)))) (node (node (node (lf 11074117765) (lf 3260711) (lf 747674507984289804) (lf 11074117765)) (node (lf 1466531) (lf 13087146060) (lf 9002893914660080746552) (lf 1466531)) (node (lf 1613893) (lf 138551351017536) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 81370236289044) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720901) (lf 3490127) (lf 7231871355800711905300) (lf 86321394720901)) (node (lf 1417357) (lf 10469212184) (lf 1098997069622706246) (lf 1417357)) (node (lf 99740291233317385855918146) (lf 1116987273641558060) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577880243) (lf 909820589593149482) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004497941) (lf 3408255) (lf 972870989006585892) (lf 29139004497941)) (node (lf 64324987297813) (lf 10469670940) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415315) (lf 927841584031563830) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641107641) (lf 945864786217418822) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537050976269) (lf 12886237248) (lf 7453286339975785627690) (lf 33537050976269)) (node (lf 67624059232307) (lf 100067101294636) (lf 67624059232307) (lf 67624059232307)) (node (lf 778319) (lf 630578720997998600) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 7305649318299359805448) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208417415) (lf 3309875) (lf 7305739392490930634764) (lf 11208417415)) (node (lf 1368103) (lf 810727101253746704) (lf 891820483057057852) (lf 1368103)) (node (lf 98531217821735768226848834) (lf 13825114190) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8255266891) (lf 860280998322323492) (lf 8255266891) (lf 8255266891))) (node (node (lf 9731956875) (lf 3391835) (lf 7453313349478921994260) (lf 9731956875)) (node (lf 12953444497) (lf 14362001432) (lf 9003056058540317540434) (lf 12953444497)) (node (lf 1495245658989871116) (lf 9298023799943902789678) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 112434676557187076642734132) (lf 990896933328093234) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 98966046916740) (lf 963877532305375248) (lf 9002839860469435924516) (lf 98966046916740)) (node (lf 1098979476296204436) (lf 783712102706954268) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16711885001) (lf 1135009369000935482) (lf 16711885001) (lf 16711885001)) (node (lf 16980599027) (lf 1098989367538212938) (lf 16980599027) (lf 16980599027))) (node (node (lf 720662262378037388) (lf 14631329882) (lf 8117450191423830261802) (lf 720662262378037388)) (node (lf 33539064504349) (lf 11677564974) (lf 33539064504349) (lf 33539064504349)) (node (lf 942115) (lf 891787499385962504) (lf 942115) (lf 942115)) (node (lf 3318163) (lf 972878683709046792) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 972892977360420872) (lf 1335429)) (node (lf 1319055) (lf 878304194132918326) (lf 1044932977064640562) (lf 1319055)) (node (lf 532543) (lf 102266795671606) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 801717705861644300) (lf 7047258149) (lf 7047258149))) (node (node (lf 1812045835) (lf 3506497) (lf 8117459182130410602508) (lf 1812045835)) (node (lf 90067113590792198824411146) (lf 9664364560) (lf 127557845188668) (lf 90067113590792198824411146)) (node (lf 57729259986953) (lf 6715425585324827770924) (lf 57729259986953) (lf 57729259986953)) (node (lf 16913301676) (lf 1098983323445657636) (lf 16913301676) (lf 16913301676))) (node (node (lf 1187983) (lf 3375473) (lf 9002893894868871446548) (lf 1187983)) (node (lf 102816485367955) (lf 98963563118616) (lf 102816485367955) (lf 102816485367955)) (node (lf 63227757764691) (lf 900818886621462580) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130775) (lf 107764957872188) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330320810210796666888) (lf 117660831105048) (lf 8560199067492894195748) (lf 10330320810210796666888)) (node (lf 9076653869361651826838) (lf 864776895462899740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020867820241098) (lf 981894675970031688) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17249050869) (lf 1098999263142862940) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 9002677717688710758412) (lf 4630585349)) (node (lf 12953329821) (lf 1116999922857476160) (lf 909828284765143096) (lf 12953329821)) (node (lf 12953526433) (lf 119859250413626) (lf 12953526433) (lf 12953526433)) (node (lf 7047274535) (lf 990868890211549196) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3195211) (lf 6567779561946705330196) (lf 1155085)) (node (lf 33538124898317) (lf 864770298393133072) (lf 9002956971651933814852) (lf 33538124898317)) (node (lf 15638143177) (lf 9297996777246626889772) (lf 15638143177) (lf 15638143177)) (node (lf 202318730371182) (lf 1098983323579875366) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 5570453523) (lf 3473785) (lf 1098997066267262996) (lf 5570453523)) (node (lf 29140480991253) (lf 136347495530520) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 1135006070466281524) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710125199416) (lf 945863686705791044) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14698111123) (lf 981891931620196380) (lf 891803990382575654) (lf 14698111123)) (node (lf 136901614297269) (lf 1134992876326453276) (lf 136901614297269) (lf 136901614297269)) (node (lf 12839492372788973043788) (lf 981897974504915022) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2105583) (lf 666607515668217864) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221798021) (lf 3244331) (lf 7231889365801174908940) (lf 13221798021)) (node (lf 10773132750418740527108) (lf 981897981551394894) (lf 8117459206319666413624) (lf 10773132750418740527108)) (node (lf 97926090784102505085681668) (lf 117661166649416) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282160193960349040712) (lf 891794096455729172) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 774698310208405636) (lf 3277139) (lf 6789167512429386874900) (lf 774698310208405636)) (node (lf 61026049810471) (lf 85767544340504) (lf 972892981789605962) (lf 61026049810471)) (node (lf 99740291233317385788735498) (lf 7084360467899201519662) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224480056519836713138) (lf 990885382885965866) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801187861) (lf 3539327) (lf 6789203550022498926628) (lf 46732801187861)) (node (lf 134702591025331) (lf 136349911810076) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415255) (lf 963870383332311094) (lf 135804250415255) (lf 135804250415255)) (node (lf 136904835801273) (lf 990900776048754758) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85837127537679366701088780) (lf 622627) (lf 7453313361573549899818) (lf 85837127537679366701088780)) (node (lf 138001260109995) (lf 11543347244) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248788641) (lf 738665112055087112) (lf 17248788641) (lf 17248788641)) (node (lf 2105597) (lf 972868788104249352) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1122313) (lf 3473719) (lf 8117396131735627300876) (lf 1122313)) (node (lf 10847144912192639614982) (lf 85771570872336) (lf 990899676335603772) (lf 10847144912192639614982)) (node (lf 98531217821735768159698950) (lf 138552290541646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958123) (lf 105014366797860) (lf 1958123) (lf 1958123))) (node (node (lf 11745222795) (lf 3178845) (lf 8560117993903508357140) (lf 11745222795)) (node (lf 11678351504) (lf 16912449560) (lf 11678351504) (lf 11678351504)) (node (lf 43435743043599) (lf 6863008549512073887796) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028069) (lf 1098976173398679602) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1677910035) (lf 1135014318145765392) (lf 990882084149493796) (lf 1677910035)) (node (lf 65424767508519) (lf 7379508363183486566428) (lf 65424767508519) (lf 65424767508519)) (node (lf 67626206978123) (lf 900825486107148352) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 990907373118521426) (lf 16846315739) (lf 16846315739))) (node (node (lf 990878240020267148) (lf 1597552) (lf 7748542331546732412970) (lf 990878240020267148)) (node (lf 68723570860061) (lf 119858445107246) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 118760074706952) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 891787497708158984) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 1044953869933412360) (lf 1335431)) (node (lf 1564827) (lf 927848737836482614) (lf 9002893911361545863218) (lf 1564827)) (node (lf 1581247) (lf 113261912113206) (lf 1581247) (lf 1581247)) (node (lf 1908965) (lf 76972189777932) (lf 1908965) (lf 1908965))) (node (node (lf 5033517067) (lf 3195205) (lf 8117477196528920117260) (lf 5033517067)) (node (lf 102816082665643) (lf 136349106503696) (lf 1099005860212703292) (lf 102816082665643)) (node (lf 119310502125765) (lf 810742496564248620) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584210991) (lf 860288695038050342) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187981) (lf 3482023) (lf 8117459186528457113620) (lf 1187981)) (node (lf 8929061901273753084066) (lf 864791188308672536) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 102157552558725185994768402) (lf 900818889037381684) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781975) (lf 115461539381308) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428900450345582600) (lf 138551552344088) (lf 8560235096289913225252) (lf 10330428900450345582600)) (node (lf 31339772813337) (lf 9298023790048298139676) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126020317460381850) (lf 9298276015816687157320) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1056891) (lf 6051162634893771505672) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 7231862344203410636812) (lf 2483200005)) (node (lf 1581217) (lf 963880284506996808) (lf 1044936275599523896) (lf 1581217)) (node (lf 565315) (lf 109964048269376) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 1098955282677751820) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217707533) (lf 3375437) (lf 7305649324896429572116) (lf 42334217707533)) (node (lf 1351112876580225036) (lf 900799095412162576) (lf 8560280149878373056580) (lf 1351112876580225036)) (node (lf 8560262138234951729288) (lf 9150449846254446313516) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852679251) (lf 828755796300333098) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 3219847) (lf 6272640672762163413028) (lf 14161191059)) (node (lf 33538930286613) (lf 95667980976156) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672045589) (lf 7379562420672666271798) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775456473) (lf 990899682979577924) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8043618171440365453450) (lf 11678277678) (lf 7748515307749944885286) (lf 8043618171440365453450)) (node (lf 1116998273120780468) (lf 981870486714220572) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12839492372788570325020) (lf 1117010363386036310) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 2056383) (lf 972858892499451912) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 8117333081340843999244) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 138551552344148) (lf 972892980581646392) (lf 88255274414894044026257412)) (node (lf 125357748953282) (lf 138551887888456) (lf 125357748953282) (lf 125357748953282)) (node (lf 1117020816129425608) (lf 118760074805268) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1171471) (lf 3539285) (lf 801722101559345172) (lf 1171471)) (node (lf 11745452175) (lf 12080021528) (lf 1098997069891141706) (lf 11745452175)) (node (lf 981897982089117834) (lf 7084369475098456277038) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727597867061) (lf 860288695843356722) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 83418980840614172431630340) (lf 13087408144) (lf 972875387053162532) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 6862963500321660567580) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270019068102) (lf 864793390553235514) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9187586568371679461560) (lf 1098987168514957382) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 85837127663781805736230924) (lf 13825761358) (lf 909820588183748650) (lf 85837127663781805736230924)) (node (lf 1126004372998078634) (lf 119858310889516) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 140752254075040) (lf 801715506838388744) (lf 140752254075040) (lf 140752254075040)) (node (lf 2105537) (lf 7453250292487068925960) (lf 2105537) (lf 2105537)))) (node (node (node (lf 9739988966106397196292) (lf 3359035) (lf 945832893065166860) (lf 9739988966106397196292)) (node (lf 127005875298439) (lf 702640711807500304) (lf 990900775847247932) (lf 127005875298439)) (node (lf 118210990497927) (lf 16643981396) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 891817740586237988) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892968591) (lf 3318163) (lf 909808493555843092) (lf 13892968591)) (node (lf 1466419) (lf 1116987273641295896) (lf 1466419) (lf 1466419)) (node (lf 16040714443) (lf 9150404814656219037748) (lf 16040714443) (lf 16040714443)) (node (lf 1135043461982863588) (lf 882806688410271800) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838921751) (lf 94568939094040) (lf 7453367401470543560740) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 7896017197248293535772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 981890277923455040) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 1098993765584724050) (lf 16846119099) (lf 16846119099))) (node (node (lf 270351) (lf 900827139401121836) (lf 9002920928561263624234) (lf 270351)) (node (lf 35738221912093) (lf 100067638165556) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990887) (lf 1044940126038065160) (lf 1990887) (lf 1990887)) (node (lf 3522827) (lf 990866690986704904) (lf 3522827) (lf 3522827)))))) (node (node (node (node (node (lf 90119) (lf 3375377) (lf 8117450172732132589576) (lf 90119)) (node (lf 188431) (lf 878304193596047406) (lf 828760191998033970) (lf 188431)) (node (lf 68723570810909) (lf 113261777895476) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925283) (lf 666609717040283660) (lf 1925283) (lf 1925283))) (node (node (lf 79174032212100) (lf 3244349) (lf 7305793435686459179020) (lf 79174032212100)) (node (lf 8486322024707295297670) (lf 94567664025616) (lf 1044946171204288572) (lf 8486322024707295297670)) (node (lf 7896134315035445444742) (lf 138552827412566) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980467885) (lf 945846088077295652) (lf 16980467885) (lf 16980467885))) (node (node (lf 10035172900632860393480) (lf 3342691) (lf 1098959680723976212) (lf 10035172900632860393480)) (node (lf 92484965266054652776169490) (lf 819754091852234776) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1071970524325265550) (lf 9297996781644673400884) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1135043461982748852) (lf 118760075100216) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14429905047) (lf 107215269134360) (lf 9002893903664964468772) (lf 14429905047)) (node (lf 101717107859607) (lf 7084387479601361141788) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139083) (lf 1135012667535818816) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227619420) (lf 134154915053631) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1335443) (lf 3375389) (lf 6051198665889813790732) (lf 1335443)) (node (lf 2214830105) (lf 900827140340645946) (lf 8117513246216660074546) (lf 2214830105)) (node (lf 70922862567481) (lf 138550679928886) (lf 70922862567481) (lf 70922862567481)) (node (lf 1876165) (lf 909832137485139980) (lf 1876165) (lf 1876165))) (node (node (lf 13624254603) (lf 3162439) (lf 8560235083095773691916) (lf 13624254603)) (node (lf 8633913991695816810658) (lf 7084360451406527102992) (lf 9002902928456405270596) (lf 8633913991695816810658)) (node (lf 119310502125705) (lf 819749695282135084) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911055) (lf 909832139229970470) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 3309941) (lf 9002920916466635718676) (lf 1543675923)) (node (lf 33538930286643) (lf 109956263641112) (lf 33538930286643) (lf 33538930286643)) (node (lf 1089988771729391762) (lf 1135006070465986612) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440393833) (lf 127556167467068) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107127819) (lf 900809546141335580) (lf 9003001990056021557284) (lf 6107127819)) (node (lf 35737953542169) (lf 8043681221830785957916) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605901) (lf 117653516222540) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007727) (lf 7305541231908302716936) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11074084997) (lf 3326245) (lf 8560027917512914272268) (lf 11074084997)) (node (lf 1351843) (lf 13086916684) (lf 972885284000137272) (lf 1351843)) (node (lf 1630403) (lf 119859653066816) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 860288693830090772) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017453136196747268) (lf 3408207) (lf 9002749779680795328532) (lf 81000834017453136196747268)) (node (lf 11611234445) (lf 1134986279256686608) (lf 972892981521170502) (lf 11611234445)) (node (lf 58829979623499) (lf 900814490990870572) (lf 58829979623499) (lf 58829979623499)) (node (lf 16443662547) (lf 891817740988891178) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 3539325) (lf 7231889378995314442276) (lf 14161436819)) (node (lf 33538661720085) (lf 109961632350236) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104422856248672278) (lf 900819986669961270) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956283577) (lf 1098986069003329604) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 33537319477269) (lf 13087719478) (lf 9002956955159259398182) (lf 33537319477269)) (node (lf 1531963) (lf 1116978477548830748) (lf 1531963) (lf 1531963)) (node (lf 138553297944732) (lf 108864469721158) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067577) (lf 6567779555349635563528) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355786375) (lf 3195187) (lf 9002812825677532119052) (lf 13355786375)) (node (lf 1026915284114751620) (lf 1135026965952036954) (lf 1098997068683182136) (lf 1026915284114751620)) (node (lf 1630279) (lf 917580) (lf 1630279) (lf 1630279)) (node (lf 136355080077512) (lf 1044916484390510612) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 3154239499) (lf 3490135) (lf 828743699323617300) (lf 3154239499)) (node (lf 8781505959233624260750) (lf 622616) (lf 1098997070428012626) (lf 8781505959233624260750)) (node (lf 51132458688525) (lf 864786791067549742) (lf 51132458688525) (lf 51132458688525)) (node (lf 112434676557187077582258228) (lf 909824987639660594) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 810733704834072708) (lf 927831143100301328) (lf 7231952429390097743908) (lf 810733704834072708)) (node (lf 1098979476296319140) (lf 774704905331245084) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14564384969) (lf 102260219150394) (lf 14564384969) (lf 14564384969)) (node (lf 8389615675) (lf 1044946177043005514) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682645) (lf 14362001475) (lf 7305793452179133595690) (lf 121506840682645)) (node (lf 35738222026781) (lf 102266258800686) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 882810539452432392) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 7231952413996934955016) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 972886380290555912) (lf 1106053)) (node (lf 86441664369572614215221262) (lf 107214061338670) (lf 909824986230259762) (lf 86441664369572614215221262)) (node (lf 95509714816837451367415836) (lf 12080513076) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1876069) (lf 747674510333100044) (lf 1876069) (lf 1876069))) (node (node (lf 109960827576454) (lf 3408193) (lf 8117450174931155845132) (lf 109960827576454)) (node (lf 58827831877675) (lf 105562780467216) (lf 1044950569250865212) (lf 58827831877675)) (node (lf 1646665) (lf 16643981424) (lf 1646665) (lf 1646665)) (node (lf 15705342124) (lf 990882084351082532) (lf 15705342124) (lf 15705342124))) (node (node (lf 1224996691971768328) (lf 3342697) (lf 972885281584218132) (lf 1224996691971768328)) (node (lf 102816619602099) (lf 98961147199512) (lf 102816619602099) (lf 102816619602099)) (node (lf 1646737) (lf 864790092018352180) (lf 1646737) (lf 1646737)) (node (lf 7986667575) (lf 1044936275599810616) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619751945) (lf 113262784528408) (lf 7748542328248197529636) (lf 18143619751945)) (node (lf 7010591510958326464662) (lf 9150422815860589019164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 1135017065582264392) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025498824769596) (lf 1044956066809110620) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 872488965) (lf 3490077) (lf 7748299120674179547148) (lf 872488965)) (node (lf 4362346521) (lf 981891933633462330) (lf 9003001997752602951730) (lf 4362346521)) (node (lf 96718788228421268288241696) (lf 113262180548666) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15369543845) (lf 118760074739724) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624369291) (lf 3342663) (lf 1098997065730392076) (lf 13624369291)) (node (lf 1417261) (lf 819734302656217104) (lf 972892981386952772) (lf 1417261)) (node (lf 128107668906181) (lf 837764094328520748) (lf 128107668906181) (lf 128107668906181)) (node (lf 1657395039200723048) (lf 990896932522786854) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3422740499) (lf 3408249) (lf 9002956945263654748180) (lf 3422740499)) (node (lf 33538661834789) (lf 5637767192) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327672045651) (lf 98963563380788) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259515448) (lf 891820484734795844) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12550643867) (lf 927848736091652124) (lf 9002812839971183280166) (lf 12550643867)) (node (lf 11511308769138242404404) (lf 981870486714155036) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 51132995575837) (lf 138546787287116) (lf 51132995575837) (lf 51132995575837)) (node (lf 115457138689183988937637950) (lf 6051198663690790535176) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221601413) (lf 3309863) (lf 7231871351402665394188) (lf 13221601413)) (node (lf 1351717) (lf 138551552344140) (lf 7453376419664914595896) (lf 1351717)) (node (lf 46734412161093) (lf 13422395464) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642343) (lf 882810540257738772) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95118293082253) (lf 3539279) (lf 7748380189865518874644) (lf 95118293082253)) (node (lf 11611185293) (lf 810733698323546136) (lf 8560280150977884684358) (lf 11611185293)) (node (lf 99739700883462732043010058) (lf 8043708252224643252268) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846315731) (lf 945860936517435434) (lf 16846315731) (lf 16846315731))) (node (node (lf 46731190542357) (lf 3441023) (lf 8117333094534983532580) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 117658213859356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 100061195894838) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956185305) (lf 945864779774967878) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 51129237020685) (lf 13087801408) (lf 9002812842170206535722) (lf 51129237020685)) (node (lf 94905178124558541550665754) (lf 102266124582956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810649) (lf 860268901815189512) (lf 1810649) (lf 1810649)) (node (lf 8658034753) (lf 972867688592605192) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355901063) (lf 3424565) (lf 7453313345080875483148) (lf 13355901063)) (node (lf 30239724199943) (lf 864770297587499024) (lf 909834881834975292) (lf 30239724199943)) (node (lf 98530627489893313900199942) (lf 117661569302606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8255266859) (lf 860285396368900132) (lf 8255266859) (lf 8255266859))) (node (node (lf 9731956871) (lf 3440987) (lf 7748461254658811691028) (lf 9731956871)) (node (lf 12953428113) (lf 14630469656) (lf 1098999269853921372) (lf 12953428113)) (node (lf 1495245658989821964) (lf 900815588623450158) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 139104933028083) (lf 1044940128856637490) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 810733704834072708) (lf 981891930814890000) (lf 882795691481989156) (lf 810733704834072708)) (node (lf 1499191) (lf 6715425576528734748700) (lf 1499191) (lf 1499191)) (node (lf 136354006221000) (lf 1116994970223247418) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980599019) (lf 118761350226002) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117288054694580748428) (lf 917539) (lf 8560172049193664806954) (lf 8117288054694580748428)) (node (lf 68723570860085) (lf 113261375242286) (lf 68723570860085) (lf 68723570860085)) (node (lf 106994141370981130044981282) (lf 909832137216704520) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 8117396129536604045320) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 8117513223126915891208) (lf 1597573)) (node (lf 1564833) (lf 878307492667850806) (lf 1098976173398392882) (lf 1564833)) (node (lf 516155) (lf 105565330604086) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 860288693293219852) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885787659) (lf 3522881) (lf 8560181039900245147660) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 117657408552976) (lf 134154915053628) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 6862999537914772619308) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 1098968476817285156) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 3408241) (lf 7453376399873705295892) (lf 9731940489)) (node (lf 133603213615283) (lf 1116991671687872536) (lf 133603213615283) (lf 133603213615283)) (node (lf 47834460741651) (lf 7600959377255090946100) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712130743) (lf 107758515421244) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428900450345598996) (lf 119859854393368) (lf 9002920925262728740900) (lf 10330428900450345598996)) (node (lf 9076653868811560468630) (lf 864776895999770652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990912328639266970) (lf 109958679658568) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249050845) (lf 1099005865245966440) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 6125057699778824273932) (lf 1409392645)) (node (lf 1319069) (lf 109964249628744) (lf 945857082320977976) (lf 1319069)) (node (lf 17248559289) (lf 12483166266) (lf 17248559289) (lf 17248559289)) (node (lf 6912794663) (lf 1044940126306500620) (lf 6912794663) (lf 6912794663))) (node (node (lf 42332338626571) (lf 3244363) (lf 6789140490831622602772) (lf 42332338626571)) (node (lf 33538124849165) (lf 864770298930003984) (lf 990910678431400004) (lf 33538124849165)) (node (lf 14564270217) (lf 7379562415175108132908) (lf 14564270217) (lf 14564270217)) (node (lf 1657395039200723048) (lf 1098969576328912934) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10134659219) (lf 3506553) (lf 8560280123490093989908) (lf 10134659219)) (node (lf 64324987412517) (lf 138546787221528) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158293) (lf 7084387493895012302902) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554793) (lf 945863680263340100) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550627467) (lf 107212853608476) (lf 118758396362790) (lf 12550627467)) (node (lf 136902151184567) (lf 927827290783072284) (lf 136902151184567) (lf 136902151184567)) (node (lf 12839352759550854397980) (lf 1135020364117213262) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2105535) (lf 7231790284410349322248) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7231862348606289805445) (lf 3260715) (lf 7453250294686092181516) (lf 7231862348606289805445)) (node (lf 10773348927599370608674) (lf 113262784806990) (lf 8560181064089500958776) (lf 10773348927599370608674)) (node (lf 97926681079912863791333380) (lf 119860189937736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757368004680) (lf 909808494965243924) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 774704907479523466) (lf 3293523) (lf 765693304540315668) (lf 774704907479523466)) (node (lf 11142328850567594852366) (lf 85769423388696) (lf 8117513259410799607882) (lf 11142328850567594852366)) (node (lf 129207314800843) (lf 7379508373079091216430) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007157) (lf 1044940128319766570) (lf 2007157) (lf 2007157))) (node (node (lf 83417800140907063963435012) (lf 109964249595939) (lf 801730897652367396) (lf 83417800140907063963435012)) (node (lf 99517816152213) (lf 138548935098396) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164807) (lf 1116992771199991862) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360920) (lf 1044943978019749958) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85837127663781805736280084) (lf 1335372) (lf 972878685990748202) (lf 85837127663781805736280084)) (node (lf 138001260109979) (lf 113261241024556) (lf 138001260109979) (lf 138001260109979)) (node (lf 2105561) (lf 860278797419986952) (lf 2105561) (lf 2105561)) (node (lf 17249050817) (lf 765686707470549000) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13745036271623) (lf 3506487) (lf 8560117989505461846028) (lf 13745036271623)) (node (lf 100617059360903) (lf 6641530507245635469328) (lf 1044942872669356092) (lf 100617059360903)) (node (lf 118211393167559) (lf 14362001492) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056427) (lf 90166329311268) (lf 2056427) (lf 2056427))) (node (node (lf 13892706443) (lf 3244381) (lf 9002839851673342902292) (lf 13892706443)) (node (lf 105564794618000) (lf 819749693805658136) (lf 105564794618000) (lf 105564794618000)) (node (lf 12322920488879339945998) (lf 7084369478396991160372) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104933028021) (lf 105015708975160) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3691192343) (lf 107212852920344) (lf 1044925280483246116) (lf 3691192343)) (node (lf 30239992635415) (lf 810733699934355484) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 9150485886046581620800) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 1044950575089516626) (lf 16846315707) (lf 16846315707))) (node (node (lf 990879889489035404) (lf 16644333688) (lf 972888581595545642) (lf 990879889489035404)) (node (lf 35738221977645) (lf 11677859886) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876163) (lf 118756383383560) (lf 1876163) (lf 1876163)) (node (lf 3260681) (lf 909801896486076424) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 1098997065461956616) (lf 1597575)) (node (lf 1237135) (lf 107214598209590) (lf 9002902918560800620594) (lf 1237135)) (node (lf 1564859) (lf 12214501430) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 882810539720867852) (lf 16443580645) (lf 16443580645))) (node (node (lf 80396297311661228071944203) (lf 3227973) (lf 8560199054298754662412) (lf 80396297311661228071944203)) (node (lf 102815948431499) (lf 138548129792016) (lf 7453376426261984362564) (lf 102815948431499)) (node (lf 14564270279) (lf 810742498443296812) (lf 14564270279) (lf 14564270279)) (node (lf 7449960527) (lf 105014501015590) (lf 7449960527) (lf 7449960527))) (node (node (lf 10805715081) (lf 3506545) (lf 8560181044298291658772) (lf 10805715081)) (node (lf 8929043885775664726162) (lf 1116992771199516696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102158438002440724053245970) (lf 9298059832039456702516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 14497079356) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 10940022812) (lf 9002956954059747770404) (lf 1269787)) (node (lf 66524279136309) (lf 900805692481929244) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 113255335444556) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 6272523563778688778248) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 7453223273088327909388) (lf 4630683653)) (node (lf 303139) (lf 981894683016511560) (lf 1098979471933276216) (lf 303139)) (node (lf 581699) (lf 12885524544) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 860277698713649172) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 3391821) (lf 7748371182666264117268) (lf 42334217805837)) (node (lf 11611234469) (lf 927820693310636048) (lf 9003002007648207601732) (lf 11611234469)) (node (lf 1663051) (lf 9298023798844391161900) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 105014769451050) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 3375485) (lf 747687702123823140) (lf 12013723795)) (node (lf 64325524332597) (lf 98966515908636) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327135043605) (lf 864791189114060854) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775456441) (lf 990899676537126980) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1286173) (lf 13087653934) (lf 972885282792177702) (lf 1286173)) (node (lf 1116998273120780468) (lf 85769423847452) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16980353243) (lf 105012756471820) (lf 16980353243) (lf 16980353243)) (node (lf 2023663) (lf 8117233999950018412552) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 8560054939110678544396) (lf 4765048839)) (node (lf 99517413499013) (lf 981902377450422358) (lf 8117513249515194957880) (lf 99517413499013)) (node (lf 109964384813188) (lf 13825065036) (lf 109964384813188) (lf 109964384813188)) (node (lf 136355080093924) (lf 118757188689940) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1140973579) (lf 3359063) (lf 7305712375291212873748) (lf 1140973579)) (node (lf 16040452267) (lf 12214255640) (lf 8560280153176907939914) (lf 16040452267)) (node (lf 1053955576127045770) (lf 819750794793762862) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528306045013) (lf 105015306321970) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 83418980840616371454885892) (lf 837759150552727568) (lf 8117369123332002562084) (lf 83418980840616371454885892)) (node (lf 134702591025317) (lf 7084324429206577840156) (lf 134702591025317) (lf 134702591025317)) (node (lf 972895731106496662) (lf 9150449853951027707962) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9445854497302006923448) (lf 945866978798223434) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 86322065875085) (lf 13826023502) (lf 118758664798250) (lf 86322065875085)) (node (lf 1126004372998078618) (lf 11543642156) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 843877) (lf 860288693024784392) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 972870987127537672) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205138888510980100) (lf 3391803) (lf 118756651532300) (lf 9740205138888510980100)) (node (lf 819750800901554310) (lf 7600761199080276983824) (lf 1044943972181000252) (lf 819750800901554310)) (node (lf 127008023109831) (lf 16912449620) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 891802892548751396) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600842263877932630150) (lf 3514795) (lf 945837291111677972) (lf 7600842263877932630150)) (node (lf 32439284441139) (lf 810743593928343576) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893197967) (lf 9297978767246163886132) (lf 13893197967) (lf 13893197967)) (node (lf 9298276040563618513076) (lf 891817741928415288) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282159251) (lf 107213926793240) (lf 7748515306650433257508) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 810733702350274588) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 105560633081920) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 120960776134748) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778273) (lf 107213927055404) (lf 8560235099588448108586) (lf 778273)) (node (lf 68723839311917) (lf 102266661453876) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892547) (lf 1044909887320743944) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 1044909887320457224) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p37808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e8c9dc45ed8c4a499c9c686bd24ba4ddc01085f70bea17b492c80a727221604839852b0076150c31292670d7a49742c085eb0bce183c2fb85f309b613c427d9253092211642368853a68a226a2f6c62524ce4e3435f92090d7a49742f685e926ee024c010860f0bf217d49de9073014a475c31493a722d24f0c91c93c1107a1f844298299078e0c8c01085f70bea149c0c38721270e128c2b153c3856248e29dfc4d30ae214a29dec4e527714e369bb8627248e4ef49c691d7014a02c49e153a389d2138c9d1538da77a18a48b4823f0c4e491c9d3937701260084008862524ce183c2fc85f524720ac49e0883d108a1f843f6885311464efc83980a7022e0b3492c80db09c619c4931829903d60f1c1e4836d27194efe9de8627248e10f49d3937700421894933860f09ca13a492c926302424e4422c848f0922144427d9252a72317dc2fa853327214ef63139247087a18a48b4823f26ee024c01080190c4a499c30785f70be24e549c1889b0fc222cc48093b920e6029c052925923ae19c42f784d309a218d42b884f1236218cc929848d0bf217dc2fa85f1050a14a49bc53b98c1e189493393770c4e491c9ca938311461fb4422862922d24e9c97f82b724714e5e2fb85f10946122222fc4ad08bd4dde3129267272e4ee48b493bd26ee4ea29dec5f90bee0d3419b90f12412011409d802aa6ef4ef431292670bee17cc9df883d0fc223449e28043008a41cc87884e509d214fc92c926326ee13829e2d3bf108a1fb445193bd277245a4020843d272e1894933860f0bf217dc2f8802b277643c429f8459091e124492980890912046427d93c3a0e6139492c53bb824a21143f688a3107a1f84468843d0c4a499c307813b027a482492e86bf0a66147c22c854327754efe9dc9169008208fc307825aa76b010c9da53bda77245a4020843d047e1894933860f277a0114878834d26fe228c3f6884504b54ef69dc9169008208fc9cb862524ce183c2fc85f700564ef445187ed108a096c1a68337277e43c29e0c23f06920ac412e53bf827648229dec43d26fe116c8788533027a49729ddc5f70be2123c248848b24a54ee69cb8047276f048404353af8232021a9cbd397274f18a431391690082491a9cbd3a7275e4e5a9dac11901a94ece16893b182020bd29d7c0652362090431292670c1e4eb69ce825aa75718bc8b453a7803601640339253274e4ea63139246a74f21143f688a3107a1f844538633087e1894933860f0bee17d4248847308b2150c299852724b94e562479394a74b228c3f6884525fd4e8e92c80a720e54e8626f84f109f6494c319805d08e14e7e931858124b94e761a49238a7371c840c38392a7330acc9cbc62922d14e569c980190022125c7f6808b8242022a9c9c61d24c94e4692e85810a514e3e459893b11354e36190920888bf0094008845ea7170064008808aa71322cc49d883c84b300ec12182b30c3609629c3c01900224e1608c8088a70710f49bf90f10042004422984570a7200ec9319073270307ac0b4537f8c2e00fc29f845aa6fb14dc096815ea6f718641a6825ca6f31c840c38560a6ef15c42c0925d08861af40968520a6eb057c9b9c843102b244c40a5371916624ec3ff536f8e6e1d0c3e2536d82f21c2c0cd936b8e664da641188ff126d4d9e25d808ea6cb10640bb870d06fe1ccc438894b125905c63b8859882d7188c132409182e2004c0b5408f8122003c0475363896a19749b0c73d0e9e1f129aec44926b94d7e9a88166a6bb1a1405884dea6b7441c1af90e6a6b311142548460a6af11142578462a6ab1dec1ee53538c1a1ab436287c4a6a304e409b8224a69f156c3914267848e18a413353138d56141a97dc1df03ca032c11281370492034c01581df03ca4bea428c24d06b64c4a3f8c7f110a122b647e88aca69b0b6c17a48d5888a23529a5c7af0d6e25249a4c94b12294d1e49d88b2a68b1f844535343827605b29a0c8a71276242299fc93b10a54cf63138464a67722a445a48d58952117a3f4c7e911a94ce6319847092171f8c4855337827a05a299ac02102d121ae3f4886a91531f8c4545333888a117a131c24706ba098a998c62326454cbe2228462a65b1114232484b927a212a995c621088a12ac2305329888a18ac2325327848e098a992c13b02dd4c8e1238266a64324ec424531f90d221564958854a63b091c135531b8c6a195a406c91d10191a560c0818500551a4634a85f30d214c660c1817f00554c5e3b88d4383621662592c0e302192c7e03882848417082c101876707a21e2c43e894b127d10c620a84308e0f04ec18f47018e0e17d43804b1d963e2c941d5839f16392c9658f8d43073a2c9258fc3a907360e9c58f531587d6356a989c13b0d920c7a988c213043207ca921d2432492139492d524389ce13a4921530f835a06c4270530d8f6e4c2e0f081e704494c2610a821b03e54c1e935834922d5403e2488497201d4bfe11f8258a5fb455497f92fca60b419481d833721094bfe97f91790652485a981c7b70f620a7c1f05155a2aa0cfc193833b22c54c062898a48a5ff0cb41a19156a5fb4bf48aad2ff06660d248aa52ffa2da0cbc90552fda2ca481c19b923ea5f701b411252f9809e119297bc04b02dd4bd697a92f7005e00cc81352f7a5ea3ebc01c8f9aa5eb00c401b803d1f39) (ReplayFast.packedGroup 6 0x149213fc24904fd122e223848a871f10841c7439388420e4a191c24d06450c76126831c8643093419042ad84960ab2246c447091912262238488890b111c2424487888e121a26fc44909bd138622484e08a53112c294530f88924c3aa18c44728610b2631482c8a7cf092c9f353b38c5a4eca9ecc24727b14e6e210939aa88f013c995544580a64ca240fc933103d0a0e3248282a88700fc22c5441a7aa1162473c8ff11cd21ce4998872a87f0a741ed543d835e07b2a1dc45921a3228c49350cda19a4342a1cc2dd01520aa2a1bc817124d50d6323863f0eb106e60dc8170a867019403884bca86301c4324848ca85f09343b9876d064550b607c80f50055116621e8458a85717fc00f9392a60706dc9815129a25214dc299910ea25344a429f92aea37b30f457283a11831433e3b885c30f35149e2258526a19b4334867853f2379433629b8533219950a6123863f2662003c142542784560f9ca12c1a103ad508e29b92b0a84314fc29b92b2a83f06e40768224a83b18743314831913220c2a0dc1a90ed6144c2be54198ee60f72861d0c322fe42ec298918288c7012423154178c7e198a498c93312615056a0a8ae307462b7aa0ac3ad074a305aa09c97b075a273aa08c0cf03e95036a06941103a2074c7cd54119f7e07347d5540f8c7e197aa06cfb51f46073c7fe540b80ca011404353d38c520b2c99151c78c5e4f4a8e1d139257e14d49754cb3887a00fc0ae93d508b1149e3698526971f502c5794b6999662e6c5c783e516d146e638e847b0ac5434686991c70a6a470a293c1470a4d35ae25e84fb091932ce6b58cbd07ce32ca828d0d120a207348dc43df883e0f7aa05cc4b07423092232c05508c9502609e8528a80f005c00f8086a80b01140b494038036021aa00c06505094ffe32386430f894ff614e83dc861709141854d6b87e20ff46af4bc1978235ac1f38d84a7f7112c09e8526a05f14b487f81d3205d4fe63b983dea1874fe485f852d21854fe629d8535233510e63eb8438a7ef112c29353f5848e18a499186870c194fce319805d0cae02049f8c90d0ff323f43fc53ef808a02329a4c2490c7e0a0242ed34910b94fb607182d887c3107c1f053eb883e1dcc1f053e9835e07ca9f3c68501620aaa9f2c7c70dba1e229f1c6130cad4f86121809705294b2e35486a50c19115621e84549a23090c04b829899fb12f4280848c963b2af45cf80b919812c5e58b92b9092a4a8a58bc49709264b2a585c4970c261162583cb1d160e2c2c67b83ad19f92c2e1d083a51a212c1e58e8b17160e0e8c58553df8f721ec43af53dd883e1b1436483dca7b7090c04e8298914723f445153d98c5e015413453d7825a00f41a6853726f64dcc0ae481791fa205a135c04d04d54f564528819911620629e9c0552645408e80b90230a66401a9e8c5fb0bfa1dfa58fc649163d4f3e30e863f01b54f363de87bb0f7209e41cb821f05cd09ee3de87bb04f60b9a9e5c41d0fba08f421c53c98d3a1ad29e3c7cb085d4bee06780cb25f601a401553b3848e0d8c9d953c5a67e20f29e1c0db0fa61f129dfc73f0ea21f129dec2e7015603f426f53bb813a0a5a432c93b10c94ee6123835d2767014413453ad8c1a1bbc345437d88320df29d5c70711394ea601a8456a74f111c03580fd09190a0e124807105c60a0a9d1c381163d4e8605384dca73f06c40d684dca73b1a5401581ab04494e664a5885c9053250c4145395a692231206dc76f0eda183206bc0d70022036a9c9c24905054e4605384de963f092458f538d883a10e29c3c61f0e96197a9c1c20302154dde0d1857ea413029c27051d78c3a24f633c868e85930b24026932290931dac0d483ce88c3014c23041f78d861834389870283eb07d410881f68feb0ce429f812b02bd1fb630a825a8fc718dc02f84728fc34bfc3b0c07f0ebb20fc383c93d0fe9114e22993928bd70464069445fa2d24e7493344538c1e17e42fa862524ce114c7f685eb08be4964220862922d208fc3b091b10c6a016c3139247092e22cc3f0884904ea0dbc3ae825b064a0d3419b90f10e0e48223aec497088220fc42287e30fda1fd4451875d08ae229e27282cd20e51d8631384531fda18a48b4823f0bd61894933860f275a114c7f69247092e18942f5845f24b21104933860f108a1fb4451845708b21394271853f0ec241cc93190f100e2012c0f593bb02d11d862298fed248e125c3149169047e17ac22f925908821894933860f24a618cc02e88b30fc21d84080807f0fea1fe43f187ed107e227448688a6916708fc41e889b1212229e12d84590dc2195a3b0c4531fda494c02e864d097a491c24b85eb08be496422088a7267213c4288475d848218d402d8273276601fa2f6c7610f661d722f5c03500664eac923445f88be17dc2f985eb087e494c27d84de8bd74ea4312926708be114c7f684970bd6226c3f088a70bee17cc9d045eb8c1e17dc2f984590a7214cc9cf84e088bf114c7f6862524ce183c01080a720e600bc3139247087a125c22f938308b24e8c9c8926288bf114c7f680a720e600bc05891d72732183c45187ed108a18a497f916888a74ddc229845f248d114e3129267271a1af492e85eb0bd24ddc04980210c1e17dc2fa85ed24c614e49d1939508a6226c3f088b3270e41cc05393bf24b14e1e2f6926326ee)) (q (ReplayFast.packedGroup 6 0x1249995505903e224421955038c8a122aa80c1b10b8207caa7fc5f30c061c0aa7ed32704ca00442f982a8a9771a6c07294bb09ed53ee48d86b2a9f3053c0ea54f785c20e52a7ac43103b253ce4178894a9e3039408554efa93a1162a76c69b01ca4f1aa75c05104d14e7613b831900550336066939ca9d306ac0d6802aa9cf05dc0cd54e5836207caa71d0cf03e2538636393faa9bf08941c582e6906b203441a54dd91da231aa6dc9150d6953660d793eaa9af04f40b647198e321f12a6ac4c129a71a8427b54d18eee0f7ca67c6cd0f89533635082d6a99708d49f454c980a24c72a63c657298b242c41f54c38076031aa60c77b07c152fe3ef883d04b952f6071869d278d51c62009470a977513408554b981c6042aa5bc2c701ad52d613b839529671efc17354b18cf60a9aa57c62b265d52b63e594ab88621e2ca54c925111d529e4718548a94b01ec08654a3809e4ccaa41c7d12905528640f880aa93f080ca43549d908e2292a4dd399100d52663b584c10afd525e21794530335525698c8394a92703ac27c54918efa1672a47c26d06fd52360a78196a9171c3c0be8548a8bb1a6ca2e548981ca13e424a86b6a90f10c4a2f810aa90b1a74a41d4632903515435a547f9056207c0cb547d8f1620c64188946a8f70764a09810aa8f306a42bf547780ca4e4aa3ac63f272551ce313845ca8e31f2c218546f8c520992a36c1b10b3551ae34d84f6a8d3192424554678eca15faa28c767164a1a741458915273221f4a2882d684171d9c3c5820b127e4e6416b546583761df42cd47a1829e075a35cc82511e51ace35c87a10d65518e11594618fa210c2a2fc80f1129517607284f6a8b7187c331545992361adaa2bc69b08d213e2a2ac8971241514e4118894a8a3080c1e8544fa7820432a26c8c5100d50fe090808ea8371a8416c5413901a20b29fec7e911414fce00993f6a7db0144311826880c701840318224906f1fac41b53d78c3a197a9c1d38303b14f3e1078904a78f042c35a93c1902224829dec019010d4eee30e940ea75b039408653a9828e1b4c190537b801e006c0b75377924a1e3a97dc04b25f522ce30b88b29ad711246b553658c4a4eb2817c53b205d4ce624a93f2971f11249de47e180661f82592c7c927912c2e1d2936492ab107ca1f49538b92506a4a8c0351615253ea0989f8929b106c9f6494b88464ff24a4d415171d250e12493ce928310549e3493b847e4f5a499c43d275124ae33893ba923b17249bb48ff887e4ce247ec03d26f523c630c93c08fdb08fc3f647f5807e1fd2183c245060d095611f82548867105421942d788360b5a14cc24305310a6e121829a852f090c14b44d58882135244cc231164911b621f846c88e710fc239437f88320dfa13ac24104e909ce120827285b3106c16c44d1888213421bdc41906f5096e11f825a84af08fc12b429584860a5212ec23f04b90c36122830c86130914184442f882a10ba216c415085910ae20a842a88af10f422b445b887a116a28fc4430a3d11be21f846e88e310fc2384475887e11d228dc4430a351476221851c8af717242bd457f8b9215fa27bc5cd09ed20ce44c8832813f226404f48979132225a43cc89910f1218e44c8862904b2264412481191322042107c8ff041d20be47f882e918323fc46048cd91fe2332445c8ff11e1203e47f880e904723fc411400d91160032423c88b108d201644588048ff7222c3fd47eb91fa1faa401c8fd1005235e47e88d69237247448d48cb923a232a42fc91d10bd216e48e885a90df24cc43748e39266238a458c933116124964a1894091db250c47648db9286236a45fc943117d21fe4a1887e90b3250c42c4901929624023f7c94b0fdd23ae4a588ea91bf252c46f48c59296231243ec94b10f921c64a588709227244c49248f9922623e2444c913111121ee489887a91ef24ac47b48b7925622da443c92b110d20064958800907724ec41d47df92761f7a468c93b11a11ebe4a887ae922325543d74907929a1eba482c9530f5d240e4a787ae920325243d74673922219ca2f7c9030bdd20ee48085ee9073241c2f74837920a17ba107c839041d20d641b820e906720ec10747fd906a083a3f7c833041d027e3fe809e801b1fbc00647eb8fd600323f3c7e700191f963f2800c8fbf1f7c006544b80a64cb21e7c417079d0f4620b83d08afb17242be45478b96151a2a2c5cb0a8915262e5854889f3173427c44cf8882133a269c44109a5133622084cc8a43110c2905439849650e299ec4452679506620f941888c711142314439883a10e2a00c24928014be622292f888cb111423253f9883e4fe2a04c44b28114e8e32493a284d7091c13553db8ce24f6a13dc0f904f54e7e224939ea74311249d05209889248229bfc43d26fd4e5e03393969093105c424416b848e05aa9c8c44927211f8e21f87e288c311142305449809e4d629abc62126ad4d5620f9354a62f170c98b426380a2098a46ac05311a90b9e21182e684d3091c1344265848e0992152c24b05490aa612582a8854f092c153445d888a117226ec44909b9136e22484da872310841c8439588420e521cbc421072d148e225852287bb107c1ee43db883e0f6a142c24905090a061248280850f092414342ab84960aaa18dc24d06350c7e126831e8a57112c29545258896) (q (ReplayFast.packedGroup 6 0x57be75584b312763ad4af98ea10c3e57baaf9c61f0a6a3aac75487492be31b1c37e55ef895e1172af4cb5b1cd6562c19284b3007a097442288172bb6057c20f841d1ab60fd474f4b238d7e2c8c74d55db825a04ac75495e71d3524ee5ad8e6b2b160c94259803d04ba210c48995db12763a6c35f95e92bdb14fc7558ea1095e57ae310845cabd3562c1928421083a1ba4585c725078524ee5ad8e6b2b160c94259803d04ba210c4898845102e193420f8421083a2c8caf38e9f1d524df429b893b0dd61ba43c183f5161634daaf3c41f084257960a386d30645578e33c868aabb72d6cac586d7096605241b64b23883e108435d86bd0646051c75444b39c822d6c735958b064a107c2108e9f2baa576c74d835306b604ec74e8eb50646186435d95e30966097442189132bca2c8c37444b396b639ac01680330082375c2598ea0abc7107c210813b06461b4c754958b06b6578c75a4b238842107436d8d41074a2c8aaf2c41f084204ec19186d31d521aec5ad8e6b2b160d6c75a8619064a1bacaf1c5331d563a849abc05326ad578612a8841018912ce30e84b3265d577e001800505324c7c18655d596b639ac15782b12ba9565e1669596abb7576caeec41f083a30a2aedce9f07923a64aecc2c32b9d575e21195d3883a0be2ae4c9150d6d565e20f841d195632f4acb4b5baba62d6aadbc62d264532f620f84232b6d2d6e70695d71d3a5724ac5841f042e0874210841d1d3e576465e83631c8207b40e68b5b16ba2d7c1d183e916d21bdc5b54cbdab92383474f95d9042e087465e8e4103da073459d4cbd9d6a572470695d92bae3a743db87c100a2576c75987590e5632f2aedd5c9266132f665e8afcabb30ad4aea4cbd88421074654ccbd074232a2aebd5c92b160d7c1a8835d1d3e3ad474d8e412ba63834aeb91c71d41575e0e686bf0256562c19287f51026219418683c92bab573c74c55d3ab92108c20e95d1823a0bc2ae7c41f084652c2ae6c3a30742572e0ae94370dd15726ac5825f27a5571e364831c84d718a4167826a9a0f0f9c68355c5812e031a420c8011081570e210841d2b831d341df55bf8f321c02adec6c70f321c12addc1ed039a56e65b98b7107d22e02adbc0a5054956d639283beab67150c2a58ea52b63125431995af80ba11caad3c03d02ba4dcc12d55a5892218cc9f155a38a964feaac9c54b094a564631e848aab1b18ac258846299f3108420e8cf9161a0e84684558b88425644ac68e9b2b162ff2ac7c25d0dd2244c421558dab1a39ac210841d2b2656442108bfcab1b564420f84212b5a3a6cac6862d2b1e099467a82bf1d3e565e1e48e98ab1b56b474d93d91d425694ac88421083a3ad4acb8e412b4600fc29f95a719ee1afc185886d10ca205c491815d0dd20eb4ac655ad883e108418e831b0bea004c13455a7ab160ce474d55979d6a107c210841d2a5a0144acb8e9b04d20cb43118e9d077b56541de55a5ab4e3ad430c86172b49569ead695a71cd556b630795ab85960992ad3d5a71d66183c30d8ea11d561d2425787032b5317f4a0e55a78c2a184cad2ce6b27b23a82ac8c421083a0eecac855a3883e1084092812b06363a6aac8d591083a566c74e55a19bae567e211841d02420be2acec6c72811566e56e83a118015666210841d0775565e75a8421083a014413486231d66565460883bd0e563a72acac7b708421f0420e83bb0eb1564e194958cab23562c74d95911cd60cbc74f5591ab163a6c210841d2b1e3ad4196958cab1f562c74d8421083a4ecc720832b2b1b0eec74e558b883e108418e831b2a5a17d436480131c8209a475a834d1cd5562621084232b0f019413f558587f62502a43c7d10462521aa67c6d1299d560e3b3878aab0300f412a41d9817608a40ec472d8e161cb2abfc7df10260572abec67b0d15534e07594d2aaf701ec802557981021d7412d55778fb21d6a077c0ed01de00aaabac7d92ad955cea2f8432aae306843b383ceaadf1c7c1cb556d846e1772ab5c1790e16151aa3ec5b328f955a617e86d706d551f61fa947caacf1a6c35a5565874a05dc386837eaac707440e99030aac31944649555f830e1592aaec70b0e5d556e0d581ec828305140a08224aab307cc9f481ad0555555e2569506aaab08bc1fd87cb074e10baa55c7cb0eca169ca555553883e06bc1125551835e0f82a73c07b29cd548e0be9522aa9f0d5ca64554d864a54b497e487f90fe223aaa5c0a52a9319ec15454798ed651e2aa3c1af27f155163648702aa87171411b93e8aa83086ca1c83e0aa7f08a43e494db817652f2333c90129b5199633285f10ccd4e0e114880f105e4e0aa9ec29d07c154ee0be870f041e21dc1be4835906a042aa9cc6250dfd54de02d8274aa6b01ec0cd553381fa1442a98c7650f1551fea3f81dc910b22140eb552f8f721c6c39093fb0b31212617f8848aa5b04ec18d552b830e158aa94c22d29d9082e145820aaa4f112c2248596aa4b06bc0f855238e1e0df20e2c80d038a041aa90c6e302aa44e2a8fc22901724f1aa53d4a7119154760bc951b9066233aa26d44d021922164178884a8fb06843b3947d03b1546640f87fcaa2f20c43c45515834615f2a89c0c52a232014452550f92162272a86c04f26790a863bd82a107c1534620f94d0aa174a5c880853f24e554260318086aa0f) (ReplayFast.packedGroup 6 0x586412d4eed80ba0202774c041087e1edc21087c1083a1d646088e412b123ae412d8845114625445838f110b9e14e47844eb99c021cac6ef4d03807a0644abc4b098dae0ca4b0e8eb92bfe340c7748f832b863c3458495d91dad2c265848f269dd3010421e862508421074774825b2bee1e6441f89511216569439283bf0e062c1c3638f090a5a3c12681c0750dae3ae402083291d36107c7ab849704b6211445184571e923b1cb0083992b863bb425e8d02ac033a6c77f8f191613107c210841d0792340467a83a116113d26ae782c72bea388c2728f48abff3a6cb0f96012bfd587eac48dfcac035804b0e4d038792340ab00c4912c02010421e8625047e1ef410e84210846096c41e8845107e4d14451890b08ae569439287010e061e642fe86bb0c061b1c143883b0b32016400c806508e213842618deeac3b3a6c79696119e82580c3198421083a00cc24a825b107e242c32b95f98e4a2c1c1df8efa9dd318cc312849504b620fc48586570e4a1a2c30186fe86530c94b0883291cf257e47704329864a58441948e6f1dd239c41de8329064a58447378ee91ce2586eae18e889dd30c9c73a4329864a586c75c832f06523bb4774560d801e006c0b64eed9dee570c78f4ee9877a3c4275cd6111d363bccb068eef1d72010477492fe9d730abcae78eb905623b7a774c4910c4a211441f88a312161164ad287250e061c0436387991dd214b4776561b864a584436b833706863b741dec421083a0ef2b0cc83f12165692b0bd4ef04b5585620f8421084609fc00d83232c2717f41405611883e1084211831d063617f400d8286ac1f107c2108f452b8e3b82b06c41f08423b94ae38f5aac135824796960b892a580ab04ce9b0922125caff5607814a0ab2b02c0970189580eac48de6ac033a6c21084230c6218cc14380651bd557feac48deaabfb56246e955fb8bf60a1aafcc32f1e2957de019849500ba108c20e88a50ff6211c03f92ff02020abc17b55f5883e108caf6c68501620ab2750c0e70842108c75095db8be20a02aeac033066e1fb2ae8c81702bd56ce210841d1291568633884d0ab2f17ec26f4ea19d42039aac5c615298e1fb29a4c7cd278d3ad63ae92fe9d5f1734075820e9d5713c408085109d53235c4224ea58d8220ea750c42108464cb4007827e9d3f1fac4224e9b8842108c3248071050d39067838f890e563e0a706c42108464d225adc6792411039e0738e4116b63a8446a8eaa96b7565c7578b5b09d23834735c423083a0b34ae84b5b96b639ac020861b2b2e3abc0738e412b160c9474d852d0a723aac7548eb50d8e3a7cad195d51d4a097442288a308ae124cad04e9b96b639ac020861b2b160c9422d88a5108e3a6a759c2cd01b1375ea77825c946718cc236493b80964e02073c0e714663ad429f85371d563a84754893b107a4d14af68eb32bb617d425493332aae004c6eb95b327ed57a62c09208abb7039c5198eb50a7e3a84755944989521172519c0e72bb62d6c735803d2b160c9451995971d5e14ec7508eab0c5624ec422881702ae073ca248e0cab2f173c755558d80ce122a74ec09d0ce2134a519ca331d552c8e04c80c6946728cc210841d0e9a0f0a519c0e702922d6cac58e9d0322375c755958d1d4214d475495e706c9039eaed893b1086244cac5832516b639ac01e8845102e057cacb80e714663ad2073c0e72b160c9459186eb08023a7a519cb5b1cd600f4aed958b064a28cc757893b108a205c0af80e7083e1e6474f95dd87ce10046b6559796b639ac307861b0c2a3a84759845d095e3aaa519d5db16b639ac01e958b064a24ec519884492772d6c735958b064a24ecac053858e960f0a99ec4af0cc93a6e49d825c9467205c519815e9b8718ac231c4ad08c5039e0738e9e81d3019c9c240e79276370c0a4841f042e087420e80e71d3603a470681ed039a2d7c5c383c92bd13a9e20f84230cf64cf400882ac81d3039c74d893b2b2d039eaf38ea901d2039caee40e99b86052410b821d083a38340f681cd1689039e7538eb516b639ac0748eb30c2a562c192893b1b8600f412e8845102e576c07395f502bd039e7538eb516b639ac0748eb30c2a562c192893b1b8600f412e884507ea039cafac5351d4257be31592f89d4f2d6c73580e91d661854ac583251276370c01e825d1086244c42288170292107c20e86d716460dacaf38ea926fa14dc0e686eb1c1a0fd41668caa9d3321dc41181969b87562c7208dc306c23ad459183531d363a7c49d8b5b1cd603a47598615064a107c211841d2bde095c5e88c29108a210c1e4880312263a64372867b058e0fd41568e0d0022024c0588039267a031c75384e51d4157ce42189130dc957be210841d161533762108423083a33741d28b029b875774ac58dc306b63a6c49d8e9f083a0f245e895e985863a626e1c0e91d663a743db87c1083a3ad43ac872b189524eeaea8e9e81d3108c20e80e9055e0bca074c93b01d128ce0e88e9e92772d6c735861b1d42183c259c4ab08b903a65ad8e6b096600f4ac5832504ba2114421888912763ad4af480e72bde03a42088e9e81d33a7c0e887991d5d039e40b95db16b639ac01e823f2b160c946e1841f08261084211841d02ba057c1138d871ab633a46a08a330dee06840bb8d852aca21dc10780e901ce1faaaf4c7812bd2)))) (q (q (ReplayFast.packedGroup 6 0x27c31a841f084204b429a815f037e3d9c1918eb3802600847594f678d761b247b3531d883e1084192834d063a1b247358e3a9ecf10f404f8241107a234441d85210ce215c45ad8f6a9eb7108c20e8117059a0bda7abce6b1c3d3d2620f84230cf6581a798c57309a53c6624a8eec9c1b18cc32a4d778d8e4fda073c25b293a115a04fc0e71c1a027a69ecd3d074a35da75cc60305593a863a4865c9b8f04b4652c41f0842579c19186c91ef52c2604b80991d8657d4798443f8686096a04fc0e7087e027a580c035114a22743fd890b01020e949f14911874a0eb465248e58c5a0d8c98e48cb8e56569221fc42108460b2caed843e90f317ec349443f8842108c13f800f26450ca616295ce813f3a8404f812f825e18543098e78825f3d0430d8e90813f3a840738329013e04bcac4843e8e5321cc3fe472788461074178443f9d363d5c7a08dfd0926017402084210846107413f82812c2a00642fd86311dde0bcc20f8423055a3b5c157825d1e4e20f41e4933f268a4f6c2388f6709e2137a097c0e71d42027c5848329087e04ba339c5fb0d1510fe0738ea10e4e1c9474d84210846562414086310ce6108c0738421050217c4ac48ea11d363cb47a28de70dee125421f47278e4a3a6c21084232b120a04b0a86310e4e3cb46f38ee1092a531caea47279d3619ce020825b1f0620fc6f5890b0797125c9f1412f81ce3a8404f823f16120ca41e58673087a010412d883d108a20fc9a288650ff2228c4858b01092e24cc4a8853f0a7214cc75c8f5b27c6195439387290db220ec34c812f00ba3bb4238847300fe130c072956b09ee0dfe46588e4825f0e640738e9b0826371c7a48e531d8e0d4c3378ee51e3224441e48879061a0c24097837e9eb71084211863105013ae636b8e9b1d7218cc7a695e706cd3ae624b86d727c61cac72085cf1e112c06194809f2b121b5c74d8421083a37ac7c183c31d7119ce0738ea10ce62c0412d4673907e242c0738e9b1d423cb431986732c16195a66ec36d26720d9a339c421083a1cac1e18efa8797039c7508e9b2c120f2a21fc0e71d363a847968633047e1084211843f107a211441f933f0ff2242c32b86550f9a1a2c34885fb0cf219ec15782871e623b0c02c80651256379c34e8033052601fa21fc4210846096c12b8033055e379c34980652bf50f2e0738ea1013e0ca41e5890f108e096c12b8041055e573c76182b11e290f2e0738ea1013e3a6c1e58f2d0c66195c32a86731bce00cc21f4673ab12039a21fc0e71d42027c1948f450c4a2c247a986f30f323c5421f868f055e095c42287f9107a4d143e68e9b1e5a18cc02e807f08e21a6c1498cdd029219ca66ecf451ea61e6479e8f15042e08742118e4f03e2074466e8b6c887f3a6c796843f047e1ef420f821d0842108c2fd86790cf60a1c798859b1d86016400d8065013a0ac429483231bce095c79a8ee1006620f409a87de9ea7189437e8e7d8c061a2a66ec149084210742988f352bce0f0c1b246739d42039c04f83290ce62c0601996028ce73a840738e9b1e5a18cc12d883d108a4d143fc8cdd2c050f2e0738ea1013e2c241948e9b0082096c42288431146222422c845716023d6c7a48ec70796394c1ad86731dca3c647a983c9056216bc2d6840e8797189429a853b1e9a3d4c36383ca9603039c750809f00820ca412d88451146115c22c883d268a10f411f8421084618cc7c186551cfa052429a853b16020e64ac4955d00b201741438e011bf217c42fd95958f321a2aaaec7cd08e211cc34d870b2aba24dc47388cd0a8e081c0bd84f7098a1faa580c7cd01ce3a84584842108465654143805908e211cc34d870b0d6a246448a88e32732151cab5820702fa0b6458055958be217ec345836d06ca1e64af38f729cfb039c7508329013e3e0c319804104b6211445184570ff220f49a28cdd2b1239f299cc41f08423ba609d83229d4b011425b80889cfb38043398df909d239ac6e54cdd8f9a0174776807f08e211cc116869b0526374c1d68cdc9ba705e4aae8cf9a6d2065a149d3c910ba253204fcb091cf20ca404f82928ed31e1437546738c4a108421187992c261bf2265c62507971e6437e4293884210744a483c31ce1027e74d8e7d1d221084211809f2b12374c13f82812c2a003c00c801b0bf617f4737841f08460ab4736824500ba1244319843d0526226c9a2847108e613c42a184df27ee3a0474286711d490a4e21e895112660a4cafb8e94852714e4299853f1d1a3a1471f852902d216040f58e8109ca382204fc7251d3639f474887b70f8239c43ac86f12bfa1244319843d006a017499c95a5032224244868e3f268a21943fc88a306b611c4239807f08ae39bc73a80e50a8609149fd8e850d8204d441d830d0fbe1a7c14984cb0ed20f2c05b809f0ce52c2658483292b2a3ba467c95f78e9a3a2267ccb09065239e47748e9b1cfa3a4424887b70f8239c43af856d19f1566eacd8bfc9dd3108420e8b071dd156567488421083a3a54aca8c110e563ba61df8e7096130ca474d842108462c247748f571e5a3d6c21e80412bee1c94ac48deb092e096c422883f1146242c4a893e30a6614fc3188f4d1ca60a1c09e800f02d957de74d8421083a304439583bf1dfd3ba6b088ee92b2a108420e8b07077e3c32774c421083a0eec7744f838082) (q (ReplayFast.packedGroup 6 0xf9c71987991a8a33b4182809f0482107c211883899b704ac21e809f16de0dc470b8cdb19ca0f246708e1099cb107c5ff4ce1813e090420f8423083a0c141f38cd5107309c413788390fbe19a404982ac99b7108420e87f51c7657047174c95855e0ac4ae78e109637189436387990e9a1bf2491c6252b79235e3a6870290ab107c42a4869912e24e20e1c09b1cf2382464a81c31cea39c473788690666586c74a4869883e39d404d8e6f1cf2382464a81c31e9239b442ac3c917fd070e73781c31c7e3acc73883611d2a336c30b804b064a39d43de841f0f6e0f2442a812510d205a40f5879b1ad921a620f841d0f0a3a340f58b8b0802356a42ac3c90d7e0c34436886910ca235c42a89231635336e02585330a723a14746813d27012c6e37587810f0a3a340f58d3927b63a045ad85710b02148474241c3864a39d47388e6f042e08740a4836b038606fc0f88e890e9a1e6401f812b1e92189473686fd07921aec363830d1d0a21b429a95d083871b5c73a8e711a6e3a243a68eb3083e0f240e18b42838f08bc21941c38792027c20f8421084610740a781c703862c6c66d8ce119ca0de469dc7cf0e5e24e444b84329637370404f841f08420b4c58d809f08260ddc1078895083e10746148c390f9e10ca69bce75083e10741668cbd1cda0f2469b8b8b07fa356a69cc41f083a34e45c883ff170d34e620f841d07fa10246b04d37883e32ba65ac401196932567048c951cde027c1b8841f0842107473a8f491cda0f2469b8d3b07fe0b346514c959cb239bc04f8371073239d469c8327013e0dc420f8421083a33d467b83c907ca39b41608c949a7339d4737841f08420d9c37b8d3907923ace7a48e6c9cc3180c37e4b6f883e108420e8cf519ee0f9c5b74e599cde3964737809f06e23d24736841f084239d41e48b1a9cb33d24736809f06e2107c210841d075a34dc1e48e748fe31fc44524e278bce0c2a04dc09b0b3239ac7044dfd859a03526fac3f51ab5204e3ef88129b8f107c21086c906b20c726dfc3512b5924a699082728dd3107c21083572a591666165815d88461074179409babce0bf4127809b0bc6183c097861b0c32387c79a960f1e8a0c941aa835b0d923d2477d8f151c9e3b0c01e8d410562560441e884511a2205c0ae85311e7a389c79c415d8a3e05742a181911e72379c3a484bb0add026e04d95d6822f006406a40e980260084069409b8b32026c08e8e048137027c04d810112520104074834104b6211442188170ff2244c03e8e590dd2027c02081010682096c42287f900fa045a6a0c1251b8d045e08b8421083a37f47008dbf1be91ba6af3853f022e37cc09686bd02ba1ba4210841d074a0eb46a04e5980820d0412d88431226579c210841d1c6e38ac29a8e2f1cb238ec35e94150dd13966210841d1b7f1d244a4409b925201042cc80e92bce04746df8e2b1c0a385c04d893b1c75389e3cc87490df9026e1a6809a9c471d541e1493b883e10843648355063924a62cc80e92bce0bf46e28e1f1e6a393c01e893b1252389c711809b84b61af429b812d0886027c1208413107a211442188d1102e244c28f852126fa057437486eb0e1605e43b285ab0346089c3e3873326da24dc02d888b041e1f7c04d857e9c47040401e8e1f1c46027a713c10105fa24ec01e809f2c1e3d141aa8efb1c47096c42287f900fa045c6f3407d80b6064403e493b864a0d34b07459981d2107c21093392a5a17f430185f5064a16647a08e1f1e2a24ec76182b104ae21143fc8f5b1bce00cc494809f00b6040403f848f0cc1372e1f486e4994b09c4148883a92530b3439345998842107ca968325008216642f5c929108e096a2ccc0410842107ca968325267217d435d85fd10a2579c2cc8e371c5638ec29986e904b61c942f545998842107ca968325267217d42fe813b10a2579c65285990e4a388c35d83250dd61e042fa86031b95388e0208f9704b617ae42288a30bd6116249dc41f0846581a2ccd5e70842214409d8ca50082107ca9683252672180c35d87bd043a096c42288a308b61ba449d85991f2648242718f6a994b012c652804b0a6614e49c08f729b970b343494ca59ef614b49c08f928bd7123c33144c78a663c12074d5e7083e10847ab804101d2214499c813b2a5a1aec30185f5064a0d4c3f68843122617ac26346b98f9a52f22f5c04b0f7a1edc0b481eb0f361a2a263ce2b1c76385c299872b0dd103a67ab95e701d2396470284c70a5a39742e78e60898f010421e809f0c6a108420e8f5b1b9e016c24b89511136229444e9321108e242c13a87ed27c60e7c1928725077e391a074cf57008210f404f86352bce090498e87ed107a211442188171146244c2f5853f26fe254422c848f092232942638df31e9a010c07444c791a204b435e937d02ba20ec28f85210dd21bac1138179098e1d942d4891d0e561ae40cd4ca591a2027c1208e2b1b96388c09686bd00ce20ec28f85210a86131c24384fb1c4d17ae02087ed108a228c21e95e7083e10842f58e2b1c7614d4364895108b20c8c6e5848f0026006c04545eb80821fb442288a3102e32947a4843d2bce107c2108ecf1db204b429a86c902be254419181bf1bb2004c01085ea994b01043f68845102e579c7b38ca51d6614ec7b785cf1ee53ace092815f037e3aca7b3c845102e) (ReplayFast.packedGroup 6 0x115ab3dcc4d08122d12b3cc3c9179d59de095962caceb2f8c59d840117a14bee00c82a89167092497d4577887a22ca122c2450aed38463608e1090af0cc442b553b8b9654ea9cec24d2739325604d8c94aa1f025ca874d37866e34da7adc0391eb50a4e34e82929f07184c7c14d038682340aa73c22d29cd52163e89484a8a30fcca2855218b6254825c7c423171d595631c9654ac93050cb2455ad8c3656b2b12c03d2c4956f601d95bcac57184cb154f73806e3dcaacac03b2b29535607594d4a93306a4a4c54b9846252e2b35c61b2cd50ef61ae83bcace70ff4a315671806657f2719c0411c6555c61fa9570a8e308aca385501846e54024a8c43d12a124ae121892a91fb08fc47e566f808e4cc2b36c2c72a9559ae0208456ac03184cb0056698c3614ecad6537d8a6e4df2b33c58109c15996020825aaa571c84a9554178c3e1d2425d9416acc718e431d87c4acc31b241aa8702acbf1c341be565d853a4db2b2dc5ff0bee1972b2cc65113e1595e0378486acab19d430e860caca7190424456518f861efc0c285632c9f01ac112564dac9a438419790c0ac9b0d1c198915cac9714e429f913684e718d413950dfa1be0cdc19a9120a1bf437c1a6921ea1c7592c918834d21c5592e19b833522754ee604f8f0d1dae3bbc15883c906e235b21ded3b32772188c1de4c95992a387ab24c21d2c8f533c1905645845e065a4cac249088e192406d4993932626543065643845608c41178a68ac83144c2d2912aac7f0bfc1a754898d36039444a8893101e233448d948902191a8e351860cac7b1f2435a563b81ca1a6c27c5639847a1f742ee56378d921bf2b1ac0af0b121382ad6c0412b5958ce05282aaac631f4c3ab562f846a4e329bec03d069a4df2b16c6bf061558ae2489442ac530b1c06a5627824a14aa37fc6c90dfd18b6316835f04c924b646f892cac4b0d0412d53c5847e23f49e2892a91af18b41af88d688cb18bc23254f5807a53d2b11c48f01194ebe0328043275d588600d8eb2a6870d4c9a1561fa6421fcab0ec13b2c37012c0b656178082585ab0cc0a5055158563fd88ae9b5314b42718da8aaf3016cabc561387020c72b08c3a72c17065ca29842eaa1f0ad40e980c6a7c7543c9f1560980b61f826a2c3ed1a89544622d9511018d581e4328308ac070114a01816cac03125c4994b01892e2c02affc67b05554f4e02893d2abfb185497f55fb8d920d6c66d45198fbe146441d55f7896e50faa8dd51b09ed072e274803b0396041406145778882570c09a87e68aeb15dc2ba93ceabbf019404655db82760c82aeac6152ba300e412e55c38ae6248aae0c6c902760d6c19042c5858a239271fc61b1c7d240e4988902a86f310c1d08c1e88e3017c31b8470a6fb1af4a1b937c8fcf1fa43f353598c56014c9ac48798be221e2adec4e508b556b622d949d1c7d56ae3648320ab4b01049d2845aab2b13a422d5437a86e1baaa66c0eb2999239602888e4ab13189ca2554598fa21a6c11894590865200640087e4a8b351644495581890e121400785f1265d531e45287fb298e3bb2a75c62929d5557e09e8524aabb18a4ad55529808e4f4aa7ac34d04b5531e44e890b114a1fec44d93450c663b3c02e86552a5201faa5ec6292991527e33c84daa8d3019c24353818faa1714ab653758b6602ec11487c90802527ca7a536d8efa06ec1f0532380e251a298ed50f0ca948260a093f69f8f017c1394fb18eaa198a798c09909ce3cc27d7cfb1066e0ce47d74fb19f620d347e34f978c7a12227adc2b71eb53dee1a482b704b93dce1a581cd26f93dae3b885949b5315cc6d44f678cf61a3a7adc347039a4dd412e4f578cf2137a7a4c68509c13cf6a6292fe8267110c09980950fbd3c763e793ce9dbf18d402d82729db306fc2e34ecf8c66125402e84709d670e041424eaf8c6a54da74ac633092a195a746cc3107ce310a742c50d09113a06390955e9cb317cc2f884fb0912392e00c84de9c7f010412e4e33807200cc7d24e2b853e06dc1ed4e11826a0cbc1868ced04b935b670885e304ae20f499f88651ad9384618495df10d6210c12a4857807a0f24095829910ae4cfc435883d061a178c12e4e0586b6551264ace13192a0cbc70d4dc1a7fa116a64ace1b1b823254020861b04ba20f499f88651c0a3844afa9321013e1ef410e8e1706e238cc18586bb0d8238aca04859b0c4a19ecaca4e338496027c004813504ea38ac318863508961b1c71b861f0cf61832702c09f079235b41b88e171b830d84ae18e2e9adb0c2418385e900160a626adc30d0fea35161fa86ea90d321a43974d398042035269bc6190d7e096c1858ced90ca20f2253c4a70111339611594f499c3047406b4923826a1b0429048398386026c41c8f151246386a58dceaf1209248e020861b1dbe392c19a825b107a10f47a48ebf16360c1429a853b0a7e3c7479189231e51336e3cc8ca58c4a1c12182c09f0482107c210842319f6341466c830519492c6e210841d06ca0dac1e1874d1e3d20e60e1809b042e08747358e1f1c2638140f680410c360cbc0958c9504ba20f44228843108e219440b888919b60d941b58839061a1aec58d874d1c5d2c6e31284cb0dfa38cc3c081d1081d20e6095883902be14d429d8e2b1c662c6c717483987923844095843d0842108c20e81d107ea))) (q (ReplayFast.packedGroup 6 0x1832539c1470a5129beba18a7315720eac5374a73874e0ea4539574398222a9c1d68a6cad7b0c3cba183de9557017cb5e4a85950a0fec2008a76950b2a141fc8aaaaef312040394eb59d6a0202bbbc0150046034abbac21307295dce0b181ecaee31244706576f930e0e8c4c24a35a4a649942489246944b28d41d08a24aed7130420a976aa13f138c274909eaedb061c2b7576b81d6546a715c30f1c555da6379831306cd0a7e14f80b2aecf180430386acaecb1f3c21756e78ca21f34b735283a0fe4a0c272927286f705dc1bd57638d920c7abb0c05d0fc15d7e019876104a93556385870d1aa95d7694a9273092e3feabadc64109095d6611d85dcaea317c4ba85757a47e439c19c9206aeab0f8c1fc83fb172133f667e864109795d4e2e792bcae3b1874b8e57518be61ab2b95c5ff2e555d3e3dd87b52e9b173c3cd42878f861eec3da8286ae9719f426f5749a57e4bcc24892d0a01f028c05082248a931c2c234900f0a91548e17f9522ae8f02b41124287a7fe0a1a06cc1df01b15d1618793f92e8708641c9570d830e5c341cb4fa9892e3ea2b9fc3a52e7d5cce1d69732a7cb4f9440d48318eca16ac0d1883084030ff40a785af04015d061fe814f0b4a0802b8ac1790e160eacb8a573f8f8e089c0a7973d8db633e2b9dcb3f2e73053c6044a17829233e24c3c987074a285ab9bc8cd1129561631c8660a7cb068c3f748698bfa180c35647a5845e1f3cac285ad07f621a444787a5124a4f92b9ac14d07f20802483c5cd29321dac4834201844e08042175733829e08bc20085b1128208064488895103e20bc100483183ae20c49f24cf982ee1c3467c5731874e30425aecb5d16b20f9c64b4b5d87f20f8c5ae572f87260e440c19392ad5706dc154446b80ba11ac41b47fdad561ff2434c3ad2aaa1b74434510f829e113c88785cf2d915cb62b4952aae57181435648239046065ab94c6750d195c9e0d79725861e0f7ab91c249049a0e42100c201032d241e4768906ae4318e432f4885aae20fd40d08884ae3f499c2e7926aae3b18e432e571b8cea1a3ab8cc0330ec259c2351c6a70d455c5e3e386db0e5d5c4e0c397131d01582e1d3960a96bf101c5af560b845e582ab8ac1530dc233e2b89c6d3072d5c263289708ac1705341fc960aae23012c0b4570f8ac215740c284889953112c223855c92232444654570d849a112c369860c92fb25f44bf860cae170c4c1c9570987465a3ab83c34b23455c1619c915ca58b12340378396a317462c2499184833b054c0ce47358ca22f7a0cec6e103391cc639a879f0e614a7e23492a2a017402c9628497253d5c0e0d88528ae030fa43b386db0f115bfe37086dd18fd06062b181810ab95bf605482a89b3b36746cd86e11a3d5beea4c94dd29a95be60a98b4ca94f03ac0bec17d294d5bde36d86dd16215bd641881d6ade71b8c60856f18dba1b6c60454a788d21c3ca5348db8b5a113c0a986e311b6065a9bbc7c72aaa0fec36e937689df113c27756ef8b9e1d5a46dc54111b62072b76c5c328d9200640080c6a1bf437c3974cf999f21cbab75c0bb16c15ba6010801b01fd4316187939aa17b061c1cb41dda18a42f424a81dcadb705f42a35615adb658545bf56db829a053c697561582a62efa8b0c7b50f7e5b6a871c3b70eb1431687190c522c246a27e9c05d2b62585403f41dd83ba3f4ab43c6512d0d5b9e35796850e69458619c834d22c15b963f18fc69047208c49b968eadc70c3c1b554a7a94e13e2b70c5a109824aaab6fc5130a8d5b763cf9692adb715b43ab56d9833e0bf49fc56d7896e4e020c0c1810a515b5622785af211d5b4e18793f904320e5ab2fc1772cbd16560a79644836b166c2ca81b527ed5b4622785af09dd5b3ea299644ad9b1c2c2a450df924a24ba862d0e3218942f686f90bcad9711a488456c9889e16bc0a7911090ef21dc41194e6ad8f1304941500f840e13e258bcb17201d54c64a094a92a6145ee24b849522f55b16020845aad874d440c456c18e1a0e943995519aa32065ab5fc14304494dde9bb888ead7b18dc23a56bb837606cc29456b9806659c424a805d0ec14da60cd93690e5d5ade0c38394ad6b15a43af4929925220f2b57c0412d5d3f1e31b8fc6ad6708ac2008940ad63050429456afa74a59aab56c0392c0a3ebe42092fe83f31d5433241dd849e3ebc7e183351fc5076e0ed81f903b907ee01e92fe833b1cd449b8823033306740fd8198840308040eb4d49869a3522b55c8732cbd35d60a691069a9314fcad64b2b9aea35241d08b2aa92f01b4142518d95e231241d08c22a2b708bca4b50bda31a42f419c915aad534ea41cb56a798065a96572814d168d5a8e0389392ad2b01b4b4a536b8e1a4daca73501d80b65a2a7e9cfaf1fa5403e80e900f2009404e809902509224022b50c06f0aa6122ab4fd1132c9644eab4ec01100320232b4dc70d2d3305dc9e7569787562f2a3f1c84f115a1f8ab4ac387050946267e791810926462257bc3a315ed5a1e3e69686ad2711a42a4569182760c7a9f8d3f100fd51fe113947ead1f1c34399568b806a5a2ab46c4b9011d5a2e03f93aba75624cab44c1af07bd5a1e38686af0e665a164988918ad07228cb00561f806a125c02d8edf2c3e01fab40c23303d94e4627e9390acff019c244567d8d7e04ac186531da63a) (q (ReplayFast.packedGroup 6 0x569e4668860a9031f44a40842c82c3186c29a812d2b4d056e0b0800502b55d3e30e85fb0cee4efc32f5743847e016c74fce9f04a95cae1618f669d43080c27b46398c723a82b89c3e916855c36313868aae1730ac5a383e718795bb65a28c4d07ea30a2b5bc53f29dd4df630c937c80fb00c403e56a38e365c2ab2fc3a52cbd594e3909712a9271a84a4955cd80661fb2a8dc7712dd9537e39096b6a98f1924b5153918cfa4e42a2ac495298d15d62e485748a33110c28c53c587365732509c5cd2a350c165098304a5b3108ca6f4cfdaf1633f28a5c5012ca5451e95b90ab09ca4b6289ec585037942fe5a48c2d07ce30fa830ca6314ca144c52d5059ae1a4de282ad27301ce45ca81bc6390d59375e117945491ef45dc84182b323c5227e2da88f7113d0a1e090828699d330d4674914b056a4104299904899d30adc15890590a664182073c61b0082039a671cce319d20f9c5b64d59a06e0ad489e4c35986a451a656d2ed0a6a44ea61ac2b1056e415256cd7d32075285e0208dd68df71becbdc90c68df714cc29f90be86ab0acc9e24287823a1bec11d82eb0a1a21a450b87b52eb216fc2878cad2ea21174ac283551ab25e241778101162e2b644a48fed20e6499492c9247050e184cbe74ad98df6285c28687b50a1e0bac43497590b7e32b4ba8845d2b0a0d543df8181162e4e04bb3972b2e860bbc34b9745072a05cc5728c55189e30f45f58c51168e315c61a822f0b965daa568c3a3183d06e60da8f5700424fdc0dc4a1786aa047437d823b05d61434ba8850f2b0a5e4443487bf0ade285c2e2950126224c2433a979d2fb6159250bc3550df60bac28697510a1e5614bc882ef0f7e21a4bb3972b2e8615bcb5b894908ba1a5c56c974f0dae2b44bcd8a17189654746474a17adce3124bd58af1142e308a56ccad9168d5d0e3219742afc71f346e9579b987a3164a8ec22b2b410d5637d82eb0a1a21a4ba882ef0f6a1efc1aa850f2eb24e04ac2845d0b7e32b40c08b17189e30f45f58ae518a22d1c62b8c55082a5e6c07585cd29aa068ca8e43558a1a143c33a86fb05d60bbc3e187bb0f6a1efc35693ff2e9e1bdc2b783c3030e0d5261ac1a3034230d2bf0c2cb06d90d561aa83c2afbf190c1405455a8aa5dbabeecc3d18b60e8c60c57d9987a316c1d68ae4ab435684bb757cb861e5062bd9c6230cc15ea630a849500ba1d821aac355072d5b4e5738c3f0742306ab28cbd115b60eb45f051b7af2212d46ac46fb8f6a143cbd886fb236e08ecbac971b2f9614342f885f52ca22c5a8dbd1b72f9a143c37d869727025f5cbd951b78a1e5ec437d87b504765d64b8d97cb0a1a17c42fa9651162e19d4b8d85f10df6143435682ed2fb25f2c9c087bf0a1e5ec4bcf91b72da62be28dbc50f2f621bec192810124e645cc94a8ffb0c265ea4af091b6afb7190428086acafb319d4314868eada71efcbd496d307855156a2a86b08df71eec3da971b0df65d32bebcc3d17a60ff45a35687ab42518256ccb4116aa5a1c5a94ad195a22b8c1138b4495a32b4456c57d5991e31241d68af09f4f3e9c2488faca5a7125c24992d2ab435154bcb51df813a568265dcb671975451e8a382b52079412e15b82b12095454e83f91730566477a7cfc2b11f3d452e8a991470a66452abe9d16f09ca45c2be8c1b91ead406e29c852d20355f3e272968aaf9b08e421c4fc5856a3f12be5c6272e355ea632197a905c608e417954ef9c7e186c02094eeaf835f041e151a98c2e46a2be4cae718d20eb461f57c7a1d243dc29990ee996704b429a8cb2af8b38fca4e966aaf2b0db4bca8366af870db4be0c38106d55efe32182e327255ef631a958aa4c35ef429f853524c15ef6926853724895eeebdd8fb71f7614cc7e157bbaf7614fc29a901aaf77402429b9002af7314d48cf57b78d7e1baa7c1c72b1f055ed635e86eaa17745fc85d8537230d5ece61e8c5929062d1abd8c6392f5f187433057ad82d20daabd5cc6715e231ec8878b52af3f1bdcb185651890a594cbcf8cad0b0a5942bd4c2e305e60a041d98438abc3016c3b04d598f6a1efcbc6476180661d8412d4cadaca65e7c00d852894e71b4c5394b89812e0accaf04b619082095257ec61b2d552be657e8b93196e0fc46ac491192222be257ecafd07fa0f9c6564afd96c20f945c44af792222bdc57e57a7829e2cc2bd2c14f044e33e61d28cf8af4708bc1d6976e99631f0c5c6c1410a492d9e6588b6707ca2e32bd0c6510d6d5e7e3df86412e1e5d6abcec7c32d615e6e117822b15a5266e4c3899aaf3344ac2999110aedf1f4421956af8c365aba4c3d76f075a261abcbc7d10d695e5609d8168a12f124c84b5793844e53e2358c7d10d615e463da87bf2f1f1bdc3ac578d8dee1d6ab56d45528c132c61fe83e719610a1e02c805b050e46c2b55c2b32d592b5ea0c96ab27f12b46117822b15a62b5cb438ad0af17111c22284bcadeb0a74aa8478b8ece0684b7a878a95b308bc1158ad8944b0c8c1b5499b944a266a37fc6250dfd58fe437963eaf131ed42ee85bf157719f427e84da954f2aec2038aa6af0f017c13a47a18b621e8250bc7cf142d5e16379836aaf070fb41f78b9caf031704a36577f8086034a418c40710615df62e78fbe9b7316cc2d485af1b715dee33a868aa40f439c903833522c95d0e33a8ab98d12) (ReplayFast.packedGroup 6 0xeba005c15d055e0bc473c800507923b8404d8421083e579479a803911e2211440b8f731c9e36fc19283531df6027c4218913107a4cfc35e861908862c2412083bd001620ec13882968017108c20e829117d100166df82f11cf2107c21080051dc2579404d8f3500720b541a9893b0016393c7a28845102e3dca16ac421083e001477095e51e6a110c1788e79013600e45848dbf064a0574157809f048237142098efb04aa20f44228843267e200c444829505320b54169866f060e09bc1ba83730fd604cc09283230d923d146b681c9041e24142138783081935b620780c108161e0c11893ce860f107c2108c14800b36fc192815d055e0bc473c809f000a0c1c77d837104ae17846b64307800a05741788e79001600e41668e1e801736fc192815d055e0bc473c8421083a0974478812f270a3d12002cdbf064a057415782f11cf2027c41e8865000a002c77d400586e21ff40028306801720f4afc8865267e36fc192815d055e0bc468882991072002c1b0985f061957e641e88651b7e0c9404f85e90cd619bc1848379083a107c6148dc5082630dc3e886669b7f0bc473c841f1b7e57e478a832f17fd57e66df815d1e2a0f24761c2c31d8556d629b95b52b1d36fe0ae82af05e239e420f8421083a3b84b0795e5013654b418e8f350072393c35d8537069a57e4ac743bd87d20e8c37242f1859610746df8ee1013e0bc477d8371083e108460a8c1730c62f32178c423083a0b2c178811d1b7e3b841de8e4f1e2a085c10e8e1f03da0734c3283c906523b0ac32c41f168555fe19881cd16e136feabf8dbf1df5618e1f28f14aaff027c20f84212bca026c6e386e91e6a2c247a28e4f088604b429b8037068a55fca948de6aaff090402d81912afd618631a8654b0bf1afc7a24af7884a2bdaa2dc74928b5529e35094a6861718d41b8865712124c84432827500120c2abdac051266118be02a862eaa27544c49952cd8a6656f486897b48bd718642f597b4a4cf4b3429992c6a4bb114c933925d0a6614dc923944b21e1148609685370d7a1482c2ec6272bc5531630a9671298a3a52494c92925fd58feb1f8880b0b706c411b85c103e1616603d8194ac3b551c0d793e92c3a07c2a8ac5a52a2923b63cf879d0a26151c2be88e191da2382c2bc3b927194f969f281968d53108c35487c4b0ab08cc06781f2b0a718f424258519e4a3c5c29d8e4caecb1e24a549764b09f1274c22584d8c4a1a2ac25c3b72c5d61261cc93ca9a870ecc9e546c58d8a1b1c6a15847928e225c2185517880216c4a8b87a0b08b18ac22e58438c3e1bf2c19c4490c4a60cac20c3a526d510bea79842eafeb5fd4306583f808a4cdaa48c1bb29211de63ba87790c1960f630c852f0f0a0d24bda53fd8c2e4ff26dac5cd0b9236d2c1dc015004e05a299ac011266960e616d94c6894f040425358378a723e02c1ac8f90b6d60ce33c860cb0630b2c1668e0ab05f00ecc0e938f08ad60b6aa78e56b05717342e4809d0ce21352c14c5fb0d1d609e38a8756b04b006c0b45823814e37f60258dfcb03b17342e4981cb0431afc19b8308a7fb14cc22c93fd303f17242e586bd0a3511de2e685cb189e317c23b8c62946717342e58a32b03b0264267581b839e16dac0cc5c90b9604b428e5817a68a56c2c0ac05d08dd604e360830ab02314b4ad656eb805e01fa580c63500b6226c58093212a6d581e39286db0e024bc29b9c0eb26e51ff61b882551ada20f42f49606824f04a4093812b0ff947be37786f50d45479e21087170f893d260588f489f9b01c47e6518b8e2a1d6269cc0131a713f668f391ef092a3f62083c207020d45ee05e96ea9f973f2c8bd918ab01f2a2403d8adc9f9b19242444fcb9fa23f2c2488fccb01b138cad646638bf617cc3314d9da99e0c726cccd9d2de6346436e8d98ab1f1864ac756f38db65bca365c6cf0d961f128bfc52f22fd466e299919ab01713a4b0058098d8a1b0c3e258078eca168c3c3580587fe10c2c01c16302ca50b2a0dc0eb28353c1e7838224b0031c4c388860cafff10cc1038891103e54d2a73c23107425414a734ab98d0e2ae2bfec7db077258baab9c2312ae55fee92e92670a66491aab9d57302195fe60bc870b0f9e10cc448881f11c624c4b22956b0a6e1cbab66c1792d9954d61169534a8a7514cbb757f78f561adabfac02309c15fce3779630810b1c542b14083810a000404157f1af72314abf7c4852eb65fb632287c4afd3598c32e56ffadfe5fa2317c62f265d4bb6296853925d95fae65694212d3d5fa66088c7d0dc6324abf3c651181d5f9612482e6a96752cc1cb57d380d6121ab42c23108611cb6328869d2d0a1cb2bd0c2310fa25224218485d8d3a0b6442e95a6aecf1a7435a885d05b1569e3e697a0a9a70a2cbb353738d42534cad382d89cc31a6c3e686510d6e246448f88e31cc13fe6938928f092e3fe20abc03d04b64dcc0ab5315a2324b2429d92a09cc323342a44cb98c4a39843464caf8bfa197264eccb9262a32741f18caea62b0fdc1f28d04997332e498a8d0c995b32b496042f785ce0bdabe7c69b2d0d27f634d948093f727ec4fe802aad0b5a1435b57b998fa5eae3288c7aaf3b085410d80cf2d025dcc0b280eeaf37014c99957918d02136abc5c6770d195aa60c3952b26f2531cb54576b8e4a0f02bb3d4cd29a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2cfc18286e51cba0d1c1988e891b8e3baa1bcd5b92eaa5e0c5c343058dca39747c4834b08260c141bc44138262001431392f90f02104c74486e51cba3e241a582230262001420f8217043a38bc0f681cd16e24df47b795e71dd63a9c1e48ed08827088c09893d900090de63728e5d0446107c10b821d083a56ec71742239e3e088c182c1312a1a0012111c3791f120c1477595e71ede04c4002822104461edc10b821d08421f0420e8e2f2b12397401b8f73102a210c7bd866b1d110de61828eeb0262001420f84210d920c8c0099328860b0c147448131000a471c18282cb1d110c1678f82fd026200141278305055e104c768866f0dca39741b5803d2bde38bc04b83790bc2215a372c1312b120012337c2170f6e1772209c2c306090ca604c81d309ce031a182c3051e3e0ca420f967886530ac4182d5cf1da105be08082f88263104c77583051cba05bc05a813106523b4410b821d1e3e07b40e683c930c9104e20981310442088c3db8217043a10843e0841d1b8e19ae1a88f070eb62522209c3051cba05bc05a8131089a085c10e8f1f03da104c0e68eeb1b8e579c7c4912906962dea209c1311e3e0ca476883c9060a39740b780b5083e085c10e8f1f03da55fa182c13129d605bc09883291da23c7c15a86e91dd60f2404f8221083e088c10b821d08420d7478383710596328a0b7c131059238ba098c1311d12285c77580410c363c7c182816f19f60de619782b704ba20f4432933f012e0f2414c8e1127b617a47b78f61061a1b1c2c081250a510c161828e89142e3bac78f832f02621894020861b089a027c1108223042e08742118e2f107259b476883c9056238443fe8f6f1e0e1b1c1b08704860b3a2450b8eeb1e3e0cbc09880410c36113404f82210446085c10e84230f021e640b78e2f107259b412d8ed110860f2415888891c221ff42078f6f1e0e06fc09e836125ed05be7bf8e89142e3bac19781310082186c3de821d056e13a412e98112cd221147b78e5d10065674a87859b2bea3b42098ce89142e3bac020861b1b92027c2098f89066e1afc0b783051e3e0d9c15b8f7b107a210c99f88651226222458587810dca33ec35f83c91c9e34449f0830d081e10341bb83790cd619bc169813103923c72585c041056e285c77586bf066e108420e8c971616563a64bcc9719f757647684c978c3601047bd884511461da47bf88431112200c41e8865267e0adc50b8eeb0d7e0cdc6e4809f0826025c1e48e4f1a224f849ed830d06ee0de4335866f05a63d840988d6d2f8e3b6242ac61d0d151da629c9594860b3a247178f1f084659b47688a171dd61afc19b80410c360ac447883c9107a210c708933f12263dbc9ed8f610cf22d6caf497c70ed23dfa0b7ce89142e3bac19b841f084633ec0b78e2f2cda3b4478f82b107920b3464b416f9e3e0c142998f6f027a285c77583370082107c21182b71ef6211440188551da257b433d82ad1ec2004404984e502de06fc0634305942e3bac19b80410c363c7c15b8f7b2b5a20f42728f612bea0c147684cfb9d12285c775861b089a397441c853f02563d6a50bc41f084235047c48a17064a0d34a968e5c942f579c7b78d411f121af4299844d0136010430d8221083e088c10b821d0842108c20e8a172a5a0c7418d8e5d0c0604940108cfb1a1a0ab49e28ed11e0e0accada4a17abce3dbc6a08f890d7a14cc226809b0082186c3db87c12fca4ce41a985fd0eb63c7c15b8a172b1e123ca0e8e40afcb579c7b78d411f1214cc226809b0c3639740968f5a9a83579c7b7844d0136186c20f86d72b8239746a085351eb73d6c78f57c78a6614e47b785811efd5daea678322ae8f17d434555cb8d7a04b4ae5574385c24e4ab61c55b09193dee30c8f7a821f14b408756b1846607c2087c61b2b29042608481fd021d58ee3e68891112624c448d97f70e65583e20c8177106557e610c83deaa0b1f2c0d185ab19c9513611880e5289a58ea97dc7c92b05499e3ed8239271949863ed9856a3530a0413f85fb25f53d163ed984a9e834e54a6a4f398362546c2e181f11e6b608c0f94f2d81fa3c5636596b09df70dbcbb54ee18dae1e6a761c2a5015302a4ba34e798766537a727c6bf07920c2270fc3b71c131c5c3af498da4c25f1a4c5c98d131600aa6f3d39b0add2cd66f397311669379e1d483ad161d372e289956a9b8b06646dfc22f2a0934de09a9812992b185412b4b09826a34da57bd7512ef524ee33c84e0922308bcbfc4841992a382240bd6c304491e0e539959d06cd197e57b89108977186c30a924a894f184c8d4444398d2194463344278072097442080c0877b187434583af8bf617cc32f4375a4ce4a8a1b9c5ff0bee197a183c6010bf2197a178c6070bf21a2a16ac6050bee1a2a148c24b2fc909c69bc8b1e82ff10840bf96bf00bf1c5c1c9400ba9d207b2002cf1502ba3b0c6df832502ba0abc1788e79013e090420f8421000a0f2477095e501363cd458480390886002c7a295c10d92393c19181cd025a004c00d82552e8620f44228de70fbe200c02f80c11e5a129c79c400b85e200141e48ee1013639e401c8421083e579479a8dbf064a027c30c88f10d7a20f442288432642205c489887b1ee6393c1a993391df617f479c800b04e21c943958f41283a12ec2528de71e5a18dca9b42719b96) (ReplayFast.packedGroup 6 0x4b5c29a9124920b1f34223844b2fca2414825c70b0e1a5d5452449078d36241a6acd04b1ab15b6e28996daa167423c852853321654d069a08e94b0ff173cc2b587d888a11242d084c1089e4aaac3dc08930f3042c2e79582943312dcc2b47318e5e1cc43868a18b0ef111c22480f293030bac4c054678d3a1a6c4c095bb131d288e16681f492b3089c1168958943328643288a229d43233444584c11d42519ac3ac98f02f2294a805c445088e1124805542587ea509250ec447089628747408a52b0e7125424b92a0b0e308441f0586f888e112c4f48e81138d2696223844b0e161c344d24b1b8d422c6ac36c7d90bb954163b9879a8d831004a8241358d8204d2079c0f30a0d61ae3e59572a8c70374a31586988d2524abc6c0e501c65e32c33c4e52511075e11581a303ad61963b287cb0f11618e04c82b30ce20a62b32c61b2b7955c6911906709ca4872442c229110921fe43f957099cb02e46724dc18082186c6e055c39e3a42326e0c4e31b82570a4a7c39927b6253aa07c61b2cc94f6e38b8390a63f57d4507430d876a503a09ac13507920c3498f93daab4b06bc1ed54bf867638fa9d2c23f00720264a5f4f318c3656923ffc7ff268e3cc28a3c349068e44d2683d3a51a0d426e8a3909b2552139c846585f89ca42b2c2bd8570242042ac2bd4070215612e8c884e52085426e27184e92135608e4f4846913bd042e08585f7088a17fc22398230cc22c5aafcc30f07220e3c3dc95f8b047042c4e95813868614cc72e58118c364bfabfcd0af2fef139496e57e58d3a1a6cbc6ca0b2b7629129d5c4450892112c954853325a926fe9d5808093431ee43d8875a8d6f1f4cbc6410b888e111425e801f004a04c4af785090a1e042cafa89cf01fe08f43ee83731952612435b89df13b625744df85cd01ca5f9420d938d13d200a400f83b9076e270c4bd8189138e08b40bc8225033e54ec19a95188d6f17dc00b8f9f04d1042e4fa850f0a12111c22284bd0c9a042c4ef945912b9042e2238445097a5fdc4fa87d10a1e142432686050732277c34d86b7123e203c4ed895d12f608c407283a10216271c05d8717134255dc9c0984cafef111c222837309795f9622284492302464427282cd208515ce2b98e9caf0f18dcbc357c7855e57ba894d129257644d429a92e6918f08640b6968089db535426088c7117e13b2105c3f30415215e2df8f6a8ffb215c3fe5679acf207b2bc8c3890509289e224844b144e524451f57559d02286ab7fc21127195b862b69638acf306bc191566d846a10e2b34c5f70c0a1a32afad5f5139d585e0d1960e934b269474089b29f3f0ee49e54f9d9f463e7c7ce4f6b8892112c7b555f585d257be2fb86050d1d53764d89315a62a26a248ed46b29ba2472af6d28f253214b493b55e98b82549a654c7150ad232a2addc6ab088e112407e8506ab73492492f853324d556d6224844b13da27a44ed89df0a26130496b558d8432084c0f85137a5d214d489b52b7a5c64adc29992eea62b25dc247801f088a005c4ac808900f63eec92d90070a6a3efa92dc5310a5a3eda7ddc44508963eec80b853b20052956222844b24b6113c98a958d14aa294c2d08513256156362278445089211a4b708a60a62b1114223844b254a4a842989108a4b71114223844b14962914524851308d24c524cdc029088a005c2238449089628e451f85a109824b5c95585330a6a144c9709125147a15a4740816d13360d8492d55278362549aac1c44f2b05299e2d685a114cd560e2228447257a401cabfc4952549518e223844901c60394a3153f9a7f21dcc1ad879a943f111c225817702f2287a989c0fd2625536e187805ea59b185c9664a1f943e3a0452c546394a24c4c507545f86924572a20d0fd220615cc87f543b8e2e0e44a1a972ea7c706ac0b181f0a7c31b3c29153c5a9465e6c0f7492d8e160eb4ab5892d0e5d15160bc881f11c659142988544a74b10041bc4d0786f25d5468350b58c4a1a3a198c33106921ff2198c331218e0ccc85a433186620d2c8b1537d8f8a163467d532f8f2e1e4c3e2532989f63d5a14fc6450e4256320dbc1b7053d4c761f49582a113422481f803b22f9422601c80412111305e1d3839d182d4be633a86770f8945ee1d58c009eb7186c7ad447b88f641663909058a1c344d4860833721c142f66258c3907d2324a7c4c7d30ebd3dfe36385289edf1efc3da875e9ec31bbc37a860c9eb701049d284589c3f1f6c70f40f5884603d405782249e3f101c6b04f1da14614cc8574f078c8a1c542464eeba8761baa76cc09901893b4601f845681db03cc07684de9d4f184c31a931c9d131b1cc194e5d8c36585a727c7993099390633d82c72c650c2e35f832d0615056ea20815a9c5f1c8485e4dc9892e4f8cb00427184e250c2550d17b1541371e27d96569adb04942a1852a9a8313ec7e64cfb8d9614a2651c0ab09fe137264bd62f05f1161e2c397909617396427d932f001e0044acb8488942f1b1c2c0852890af0cdc1a4834d21b91ff63fe8335068e485a3fed107065e4392394c3252dfd1ba694d853f24e91b96a2f81088cdf05dc394965e8cd708a4a6d44b387ce518a209c3a12b410c162f986030e0904c60988f1e8447188425941318262001410b821d0dca3974182841304460734af78e2e882757bc0f642238446)) (q (ReplayFast.packedGroup 6 0x53c7df45a38b4a01ec7df457b8052005c0b494dc89e705cc06981c70bee28a42bc84f3135515e63b987d50b8a551c11b81af0f3638140f8437581a627e4222844b06ea15e45238a45149256ec2848a0b149a596c51b87cd0ca21cb495992e50a72173c974437586ea15e60698a47260215f21bac17301a6071c012801706ea28a451b850f09e626acaa1962929b113cec3f80d3148e15f42d281bf0052007c01280170896262c0b4814f22550dd6069837508d229221bac48f088e112c2b792c682e7209c2be857913f21b6c3e3857b0b9a18242fb86fd01a6111c22585a30eca601c0b98375120e24fc279904b1201241e7c385cf1f210dd6222844708960dd42e792d0920750ac4e5830f129d23be4929806904f034c527457d81a6071c224844b14525244525457b8af6123c2bc86090bee1bf406981c713f211142238449089628a452794910db6292c526965b0b46194497885cf2e9115ee0698a450a1228da2bcc0d3148d0e8e20a841b263d0b5629992c882e7112448392e081a70b540698a5702e627842258449038e28c4a488a650b42007c00b85091482596cc3d40d381a60b542258449038e28c4a488a6513c218242fb84c1074641842bc938127561bf496e45798ace29042e7987c8747278416a844b0892071c518949114ca168496b85cf25a9034e4f082d5089611240e38a31292229942d089f9136e068c0698a570982615c1d1906114c615ec47788e32ad626621d1c9b70052111400b856702d226648878a4081a70b542258449038e28c4a488a65136e068c4f085a102e625cc06982290176209ca7c899882e713c44f082d5089611240e38a31292229942d0857c81a756ec508841b14ca26dc0d185c9004a005c22580d312e608a405d80e30fde05cc1d1857920c2173c8514579888e112c2e7855e874729942d084450892426c4cd96d520c2159c52042d5b0fe0e8c16a437386e616b448189b8874727842fb86050af25cac34782cd0746168449c899a87471dcc1d189b58faa1e6a1d1c9e129b23dac4da85af0bee1dcca0c93eb0422281c4e789f90c12111422487032cc25f2c51083a312d3490c83a49398bee15e43b986050d1e5caca0c844508920b3484d94d913c227e42d085130faa1e6c70291250982294c2be965b0a2225a4add89391351281e3eb84392cc21e6a2bccf6b038e28bc4f085a1038e182401485f70c0a111c225868f059a0b2c157899b0a2615e45168e810645266e222844908964b5c95884e5214915e64f085a113f21f340e384450892144c50784190e1a15e491092ab250a464c84484511c2115e62e48579098228acadd899b140d28569fc81f0941f111c2258a2d1d022852504d275135f14cc94649a58f721e6a4d1d2bd2122139c956499b8d3a199a483c5cf25b924161168cf89207167ca938a668e63105c3e689068a93173458d437386e616cc2d78a5c86e7293c2d88a46838f0b5442b841713f227b42e4876b038e0dcc2a4873103521dac2e4841713f2111c2258a4712ca1694114978d12062934482888b041e254c0b98a490ace157a481ca470b4a28dc4b28a47037e00a400f8025002e02244c581690216053c03d977c8a9300a400f8025002e111c225850f149a28dc3e697e5120a194447388cd0a9229247408a1b13161c3448196c08e630dcc27881c713da1dac20b8730930f1f3432898408e6327e452389ab27021724014801f004a005c5268511120a159c473898b1b9629221b9c1c713da1dac2e4841713f2111c2258a452b7614245058a4d146e1a743e6865120964d2a0e3c9ed038e16a41b9857d0e6256ec284965b0b5227e449c896912d6283c4798a5a92d3007c00b987a92732904504896311e71f343354731804a005c0df80d30b52112c528851112d2286405d810b0b9e294c28990a48afb27e4222850f0a1a596c51c8a5714a21944227975330ad0dce4f681c70b5213c426083730a1e596c1b9850f0bee181422284470892615c2e792ab25864b7c347849105de266c51d4373837e00a401280170892034c2888a190216173c84e8169017644944b541c793da071c2d089e0838f27b43b585c9082e27e44f081c72bea273c1b989a513465bec4d78509136e26a43e686510d3a4d2a1b9c01f0b8a4e04af782ef06e60b340fa8ea530f2274c28485672b69071e4fc87cf084a27b40d4876b003e005c223844b262a17149c081c711e624e4770949912a615f40b98a532eaa3a044c397091122207c50e850d0112596c39895830a6e59144c44a1d93f21f3c2128445088e266c4c78a1d089e08bc0cd957f2d1d5c2652989f90f9e1094c40899b143a5c2452b588193f21f3c00f80173109071e4fc87cf084a007c00b84470896225cc40856f1d02261c0e398858a1a0224b2d84332b0608bc4c441c7884a27e4223844b0ade3a044c388970f9e071ac40c9f90c1217dc30285ff3101071e4cd987d038e263a770d3810b8a27e43e7842513da1f54223844b11e624e4a4c895314a65d547408565130e1c243dc8ee10e5d5d56baa8a3c94a714242b38a52b10314242b398810a264184bd18992b10708bcbb758818892112c2be92d711de13044718a532ad6263abaac9f9088a112c22792b120c2596c32892bca62b27b4014801702d261fc89284c1135e14342849314a24b1114224844b2556) (q (ReplayFast.packedGroup 6 0x13044f545ef843e0b9a148c2312f9d0376118948701ba5a1c34b82908b470fa4b42457d85d614522bdc0fd0d560a422a2c8e112a5145e260891c8a2b17e4303868e89f34a6c8ba8337242513163b8879a89871544245446b849a092ca0c444b8d4a0b9a224c78f0f3a1e32223c235035e4fa4aa593ea888b0eccb17443b8f721eccb7f83de857b11a446288df09f21eacb4942418e1a05dc40f88731262065cb2f872f029255a20d2c1a90ed60f4415e885b1105064e35f84930c6e185c01a843d00b6090419683712f0e213c426884b115a1fe4451886b0bde11c4776807f08ae58b4184869f098603940c9818d034a284a1d1c54b26450dd61ef83db0d065862134c7390e8a1f120bec53b0a6a497a085c6350c2a195a046c7bf0f6a1d5a044c3fb176900a61fa8d12804b00941fd83f917850096698840116f5007e00f8ff3092a49da00fc49309223ffa00bc43b074609a4be3985713ea042c0448029003e009400b808d13f632a451e8989147605e4117976f1122207c0cb8149029e13144d4408daf8e0224654844b08760e8c04689f502161824014801f0bee009430284450bfe005c223844908d60dd4a338983131e264c23485152ede07f4115817d12ee261406783b520da262c92784e524811456be38089089611ac4c786050bfe32a42fb8609132611a41ba843b112a2334a49898088d727d408583a3045e5dbc448881f2f8e615c0448ca908761f442358dc5033605240bc8a1f1406053c4d984c58b9e5042235c9f502160e8c117976f11220224654844b00ea11acc118269021617dc22285ff088e4904330896488d7615c0448ca90746042c3aa982313d227844ed854530f1112e286843b93ea0e8c3e88269021610ecadd844b12c628e4072897b2ae5112e21d95bb12ba022465489f507461f4408582312ede2244a44881f30ea54d44c7443b920e0e8e4e7808d13863e7c0444269929a615a0eec22f28a659120e2c61708b10236be39857038a022400f80170ada02320e2c01730ae0224014832502da173c2b68ca9003e00940e289fb140628044bf815304d2144c50288572cd1071600b808900520c940b685cf0ada32a40e295e9074650440ee43a3802e00a4192816d02160224222844b147a262451d8a3f02a6144c877910d22561d3429c912e83bb005c014832502da07744f0844502a609a41d1807b12da144c4b743a3a4b63efa134c445088e112c7dd9119092644320eec0890c1217dc30284450bfe111c22589911326265c28989031f761d543a698732fd5071600b808900520c940b685cf0ada32a430485f70c0a17fc22581dd0af609a40e2899113260554b20899710ae1c14a90899c838b0224654810b12b2053421d83a314b2287c4b585cb032e01eca3188211f7e0714a8c443b829a0224654843b10ae11ac53085a312d911ae22296c908965904525443b864a18242fb844508961c14bdd952112e909a6044856d0af6005c014832502da32a4085844b147a262451d817912b20534b208197147e289c40e88570afa0fb441487a11485077600b808900520c940b685cf0ada32a421d8445088e112c28681dd147a255c4c48a3b135228e451b81530b5e26647df91112256447426284c3006a114428b851508d507762868017011200a4192816d195207744cd899083bb143400b808900520c940b68ca9021618242fb8445088e11242258a552922215c1908705131a1d5413481dc93371114223844914a2291c52c89b108d2053488e911709c644224ccc10b01121114224844b2246442c87685330e9a449a4bec495248125d603d897492f725ec4e9807b12b925ce7f484911fe1259608584471273124c24b92569207042c22284470896494492284931fd513ce38796da86eb18242fb86050bfe25f21b9c69d1e825e5a0e3c7990d25042e4bd81c70a1e274c1ba8965021602240e3850f073217dc2ff86610b9e13cc38b894f13b627841b9958289e7071c49c89cf05de57ba1bac375073218240148321120613cc04487170bfe57d4b9749658242071ea0381c70215253e3e9978e838f071c4a6c56d011124fe109938c92730e844e3490393860e744e341c78732071c4818907884a0be2481d5bb2bea0e844ef986f12ba274c234807b289a27d244cc89929362532413c7bb0f351cb624b91f28afb06a40d08a3f2bd226a21bac3750742271c1ba83a713861cb41ba808907320c3c9ed844708963a04212844929220f1c48189ed12ba15f4add85f70bfe005c28795df13a61984c11900b0982276a396c089088e112c74084492922040439684f113da27a4a03810b0ada274c4f0982300f6144c806472d86ea0e9c21283c70afa240c4e1457dab76277a279c3a713850df638b839486eb0e640e3d3cb139d05ce2e484f281a700d44df408981a600a400f8025002e262c1ba81730112159cc2b4173888e112c1ba8e8102e6034c0e389f90bee28a4523857d14361dcc2bc85c908321c340bb83a51356089c0a781a3032e546440d887106fa0bf4a0c83df043215943df9877148a03ac50595f5053a1f3cba089fe8113111c22583751d0205cc06989f901121714523857d143625944ac89ab0b9210640bb83a52f1a13ce0a793e48113034c51b801f002e0224279817301a6071c01485f7088a28a452389650af201ec0b4857b24b6) (ReplayFast.packedGroup 6 0x32044c28325046a1f5c3cd87bb0ee61db405081f103ea06acb2482c916b614ac3fe833128820ae68bc833922ad02862e287d70f361dcc3dd966d046a107415c8bf307a2077c72080a1043e0b9c1c3806d102d0f462e287d70f361dcc619898505722fcc1748bdb07d659b413183250eda576c0cb8a97260a02f463142b9930a0c942e287d70f361dcc3b695db0292170c6408c330352105c3b787b9032e2a5c2e4966d0732038c15c8bdb059a320c9888aed045a54640bb8c211e8a0e5c642826d0f9a5d9a15cc2d1055e0fac1458263054e472c4709144832f17142e18c81130a0c943eb82ef05da2f6c5f98447032e30cc3cd81a90ed60fac145876f0eda0f4415381a51106479405a885b03ea0aecaed83372395065e64182ed17e61a741778bdb0b8632044c283252cda08d420e8447186606a43b583eb05160f444408883103e216c42f82d703fa081c0cb814903e207d4ac681ab016a3b0cad582b9066a472a0cbc399032e2bb22e1c2350fae06c498b85c329c52616605823524c24e044c4898519052626287856e930b171463187d7088a308411a9261190a1c34576817708322a5c79c822d130e320462a850918ee31bc2d080e509821a6c3988a131866067c50a498381f600aa050c235083a171411281f103e604740508dfc8337081c0cd49818f960ffca9840d9814a58a2051c0a301b125fe2d3869b1d4125ee19d825692f308fc74f442b82a60e9c0bc96cf085525de116807b289e569a3f1c7e32f0d25d632097ec925b144c49645458a8a13ca00bc0171ec125c600b8ab88ef3005c3bc400b802e002a066c017019925be00b94e892db005cbce496b802e60024b3c0173005259600b949492c7005c8f746a3802e1a8a4b0c0172ca903be00b80ee92bf005c965495d802e4e724adc01727e922ce00b88b29287005c4a14959802e4f0a4abc01726c907de00b81f681b7005c06d4953802e4d4a4a2c01726311a5600b86948057005c015460d802e1832224c4012d6652a422447878b4e1a6c3e487651d4225143c3494d894a198248ece2f0785241e10e87c48b471f2c2d149038a5a3702480c7cb26391ac634e86b091bf109468348c789ca60ba31cc61f0c71215e0209810906b0ed4a6d48218c8a5b0a3d2c0391ef51da630b8768894f186c25347a18c2a58923c7c7112fe51e3624d8b0a8f17005c168802328591a7e20c969a8cd70fd43c5419d875606722bbc0410aed181e01c8b888bff089c3d043cd87561e92183c3a72e690bfe24a8fd2819f1f2cb8040878d8e4822013c3e32f0500760d59772802b021c1e68907003a0bc4011841b049a092417f8515019e181ca8d89cd13e227144f5869d0fa238bc00a85c90ed6279434f89f6802b007412680270492005438b93db072e0ed446342ff810e008c16882f3003a0f3406780870cd6008c4e689f10d3a52041cd85ff1381021e1e68101120e19ac011824d048e092412589f1010e1e3c14591ab2396451413782ff13821e3418389f723c61854328876102423f5a3c7c3cd05de26ea043c3cd05de241c0118087051626ea043c01d05e21f5c4e284450cd6009c00a89c102da021a34fc70b0ccd19ae33585148c0f005c178801d0c1617e43038601261e5fd4337c5c330a919ae00e83cd019e0bc412582ef049a506401189f11392273434e83e3138217fcad0822f12f117fe00e82f1049a091c124839906ce1e6434f9311071d0f361e689068a9302f49e343cd85e2007448e87d7046a3ce41e684450f1a27c44e280230d3a106c4ad89f713d625e407187cd0e1a19bc0d4876b045a5a621e6c9f112b60074178891d046a59b479c89c1079a1c941e087cd0046038c34e841b049a0924717885712f208b44f589e503521dac46f43cd803a0bc411a8f39079a008c07182f1003a59b41cc841b05fe152433589f713d606a4a9d85ff13c919ae11689788a9319ac2a4866f8b9227aa335c76b13d5152638687cd00461a7420d8901122a4f221bbc4b52701021e12682470496472c4819144803b267c00e895b0a2a0bbc0118087139a52144f840878a2a0bbc178824d049650644e483e713990076080801d106a5ddc48381a1045227c44eb80bb010e38743e68377079b27dc41089c4810f19ac011401d906a007448383ed13810076126824b05e250644e4878d045206844fb8d43138a4f2c1cc802308361c3400e83cd12f205dc4f887cd0a921e3c4a6401d8202007400a808712f2008c071841b049a19bc2e68ddd00f625364ee850913a120d601182d102dd0dde01180e308360934124904d20ca0ddc41a491d80460b4417c4907849a092c17894191391240e19a90d691c30cdc8f248df8e1605e49e748ad92364f2242bc5cb0b92297a410c24d04922082426c23529c920861db93da8f1f59649b5478daffa093412383b930760d9234fc399049a091c1b386f71291182607295728c0b1a6cad045ff8ad24e022bec2312edd15eea7d893481bb1f34a8f4023937a275c28a82e90afa15ec12685f90c0e092c166868b2832008c06e85ff133e02ec4b8896112be1a6c1f394828bff259c05d89ac81bb093412585f90c0e1a2ca0c80dc8bef1a6ca8e40dd93e2256c4e6899f13920f9c06e40238c0e15ec01184df049a092412595010b8a4e042889311261212a42b694b307862524921906f13ba)))) (q (q (ReplayFast.packedGroup 6 0x1bc2ad4a49a5f21a341438a28948f2e641f88d5c948b48e494a872b252d290e24b8fde8e5b3f64521872d1fb5290e24884931fc12906349876d0c1928fe4b58758943b02fc05e8a7a803f007c50e926c947b42b47d4908c86171cac308830a9477192c06d4a39a5f24cbc34943758e464cba052c0a506ea0a9251bc0af1ead28c638b8758945f17c41424a2d8c8e5e42515c539253928a6508868c944f09b404f94cf071a288697c860c83d31ee43d8875883c707a40f18224943f59ec1fe83ff16ad18e63dd86390f35071e31281c6943b49fc24b8ff4869b48fc1a690e69437125c7d14a198a6e17aa50ac3431f05284e93c852f24e128464b5895881ab1e54c04404f809e0352507c553090d282e4348960940f0d148bc4a05a01e035208dc0a701a9044608d81110449280e5018a0514da05545344a05829e054c53b4a0394e22aa40a68a808a57006c2954a01850e25624ffc0b3005527ee30c94f493f300e47d780391db127de38a970e93eb0d3494b49f1a99e0c7a4f6c349065e48a22c8c591120d27ae3bc859a93d31dc40de49e7a1c20d3419a922a93cb06cc015455b8ab6540a4f1c0af09c1278630e95e28ffb4db453942b98ffa0ae485c49df857a572221dc30f087527763ea85bf0bb9276e2ab85830b0a1f140fe914a93af186cb6249d38f160b9a4e8c2db0161273e24f83a2939b01b40348224939716147bf44c98d7a13224e4c6112635271e02395b6938b185ca2149c3867259da3fac53f0fea4f540e249c1804205b22b9c4e30ae526fe4df89c1225e14e488649c18a5a14bc88a49bfaf3244e24dec71721c526ee11a943c93730d34b5b49b7928621524d9c61d12865e2a4d8c625060a1a324d7ccaf0df910be11583e7085e509a4d6c1df26bd26ae0fe848893531f642b49826933f00e401b90b6838304a40e0815e933b07344cdc2b7084d26662fe85f50cc112fe35e84be932f20fc4858e0c932700ccabc4991896a1d6a4c7c4b50cc9262e01082aa931350cc142498582425a3249fcae5074e30f20b3c04502cd23ae31f866091c30d4c1c083c082b700fc0ad48c58c320cdcbdb48bf8ca22d5245ec613007e116a441d40f0c365274b624881801e609242fcb012c010aa611782a890b71d541e24849966a360459083ab1a1520de30185f50d1d1ffe31394488fc7189c3474117801e045a2bfc5290d8e1db43cd44f7a666117400785f1091113ae0d184c109d622f446288eb09ee1e9c2bf47af8d56108c796476b9ab246ac82682b3227d10ee1d9843b2d7a0e4c3d8893e8df300449de46f18df21bc43064685a98e54aa327c6710ffe0ca22e1d3412b61147e1a281912b95132609685350a3d12fe30d80410a663baa223d36d06450c0e713827486031c543ad42a982f25842147c17702f21f8a129c61f0e09094630e868c83fb01bcb2741bb8cb6196430641a581764e0a0cbc1bb0efa5c92058c0b10d0a0aa2050c25117b617140cb80a1188a14346318c8318de1f4434d86b5123e23341298c3307ca5f3c0fe81a528d5094e0d796b084a317140cb9411152e09445f980e3014231140fa8c63016a105411b985b03e23204a5c81af0b92201c406880f18662314449891f0ed653546378509190631543e8869d0d62521c2be87af2b4e19341f183990e1232144a78c0a84a317140cb81f5282202846229381046e616c0f88c8104362d6c6318a97190609442b682531909094628886ab04a1094e2848c6f15da1304a2e97372f450946288850726460b0417341978b8a0a3c1288bdb15da065c0508c4513ca1a243ea879b0f721dcc06d8c3307c6302c0b2825307320eb41d08c85184250d41ca896501964c42129c1970faa433c3cd93e12b1231dc12995b915da0a3c0508c45032e09443ea879b0ee630cc1f18c0b06020ed4610817706ba433c6408c832b1231dc6318253029206fc9c0856d0eaa3154b22844f1036207440f9183257a23ac45f88910c2a51e4277857d0992109a180c1970faa433c3cd93e11906562463b825301423114576822f256e15bc284860518dd0a3e0cb82530faa17149c090cf25361e6c46a927518ee4f844d74251832e028462287d50b8a0942146c3ad2b41094e0cb8c630faa433c64085a118ed094612883e50f361dcc6194251855e2bb4050825118de143417d42518142311411797cf1905069625f84c12a3632020cbd38101423114576822f032e32142b783ad0a1231bc3028c82832f4e049ac82370b8a538437b874d014231145768c0b074e31dcb0e8c3307c648ec91b852d246502860cb8bf32cda0e644c285c31902028436b844702922204619885f109230847a2938118ee15bc284885b18c5065eb368399130a170c64080a10dae111c0a488811866217c4248c211e8a3214ae093b3032e2a5c2e2832513c6279c1748bdb1906318c05e81a527020a341478c772c0615bc2d08377093e484c8ba929924fa3ff4181830104a60944327805d106d2126b1f88489103111c0cb85c5046a53649f4804b01b1217e05085c319022614b3683eb17b60ba45f98c6327021d342b7850918ee216e63785a12df5111e11a85c503e206bc61981f5016a02842e18c81130a59b43eb841d0c4a1e441668e4117b60fac0d2828b17e6111c352868e888f086cc04890705ce191c39d83d187121c8a050c5c50b86) (q (ReplayFast.packedGroup 6 0x4a74947927711fa3aa426451e3ad3e592c29d92f2a3c34b6c27292b88f4f1e9ca5651cb8fa628fa8e1d13f1a0d351e6cb8b2919de351c2098d72a35713ecacb967ea33b1f64b7751938fa61e6a622cc450e312e262108b88a31725bc4ff517d8f1e25c25c2c68920952b565c28b9715aa2efc2098b6ca2bf42ac0e69130a2af1a1c52b9153850e4cba8a7d3f72251451684e8d0696372c6c6264eb987a63ae4191513f8bf617cc3304d6180763582895c039007a40b2892c2870c962562891c7b90f621d5a60ec52d25cd091604b824495d32ba460e83a11881447e57083e915e944665f68c3f18ce2b9c2098c1aa22f30c462183e918fd443e6218c7f08022d32825c7d32095353e5c58bc307d22e5a678ccf11b5635ec6a78413165d3ea63a38fa8a21b2f645f18adb17c22f34b9f8b3aa21722fc5a94db3a58214f495e4db18c4a1e5497c868e9b034f447fa4d7f8be260a25d9cdb31b0210045d94bb1976236c42008d7ea213180cba350ef8026500a853d297220214f49495045a5b6617c95c503fa9de612a81ed03f208a460c273903ca08b138c2729044a07f40fc8be84e923253a7e10981ec933b0d1c4ce451f8a6e147a496c7cf125926062d389808c9f0ad43274b5d8f8e429a209c22f0825002e00a800a87ef0fdc5ae4b5f9d3e2d7a5b8c645269d0fde1fb8b708feb00fc3fa49b78cee26da0e0c0370381111e3648446862f1ddc18b4fa78fae5412410c6d11f4d01be03788209feb09b47fa4173844e05ca871c7cb2a2d438601a9512888311049d250a7874a5cf2209c69d0825049e20c812699cb0ff4672447b88f654aa852c7212d51427633a974ea12f0d1c1a490f6a1130d24199915e87270e4c124838e88b31f7c44d8458952f14c454b92b4a10f0eb45a250818bf600649c9506598fa310c1d68aea927f24fc60150619b0e101c5cb4d858f8e5d924b2d72312c92ce61d58d8487530ea41d38b38a0bb492492a84931fdd2b4663e8ad118850c5e18b83dca0b750dc575504d968e31742008c3c987730ec8264b1b96362bd2610c70b184130eeb76840107ce30ea826cb572e262d1219ad64d220245cc19a92109e3f4a548b98ffb2f5249ea014c0291a01009e0138f1e994332847fe4a7ba38629eca1189be99434a648ba94c524f92dae11085648e331c643e24b5999422d6464c4b5f96d62d7c65f504b92d630cc3c887c4a06702bc26e477f83621dfa064c1850191409e115843299570fd46554cb587ce32d25acc40116b1403e113948ca01b058c0b2802a8eff087448381af0efd2dae1fd83f916d510b63e7842ca0171b845ec4bd197a22b6c1d08bcc9feb027c9ff4febacae531cab784849fd35db411246858d0a38ba215c22f08553f86b4a82249fbf00540f981f5008a25ba7ebc2b31fad3f6e82282b5229d3f6615b82b120b93f4e91c9169056e41ca7e0c219016625127dfce9f16e60ffc5c04ebf855e573c75f481792de205a7ddc3f116e53ee61b58faf8a4e44a27d4c73b1efd3e9e1eb814306452dc61f283fd16e13e968349165056647420d9c3e1036627c41ee4841a3c2420415991749073210441c4fa3a0f6421483e84bf20753e468a98f9120b60ac48214f91856a0adc8a64ebf9cea386c1598ebe9f0f00847ab4f83acf20daa7bfd2f90de13dee9a881689ed7324c57a8c4d18fe321c7b0c3ad12211a4e30186929ac300fc8134b9d883e0892360cacd15ea2b8c3608aee8a3f00c428f4b918c3640725c3cd6117222e1c1f98b9c9e8b1a0c3e24c27883e0f4c6134f41a14e467415991fe941f07f450782249e5b07a48c597ee898313049b943d98842061c390822507b21f12776ce2f1f9a54aa775cadd15c60ea45794ee187b2241a5c8c3e507fe2e426b0c3fd08120fc46b04ed980e625ba750d809299e0daa74fc3f7080610145ce4d4b8da20d9a69ecd3d07420eb46a5439394ae0e4a74cc1771d325592713ca7500f62d1a6feca9d00f6316a6eec01b0a0603fa6e5c53d200d37062ab87c49abb02b4155477b8ef61ddc0dd4d598c3a0332683c61d0d1d33e6b319386995f1f343994ca9a2522baa051c04b014505860c8816099031efc3da875a988b1f041108562986725ac3ab469f83461d9434f40cda5f21a32064c0c90199309e112813f13e11dfe97c877e97e76024a9c418980320622418c22d029a20c25dac6cb27ed26f63ed89bc973307f424549cd939a09fa5c4ca570f892ae655c8fa7092e425a5adc717076a253a59ac7d323cd28be9938265001e28ba545ca6b07422a2a58dc3a1184d2c2e9ff828495db1f149ff8a5705092ae68439091092a3e9254bc53b137d29ee4df853f238529de2d484ea8e3b19dc3bb860c8e331c6438e860c93cf43844f39705234529b630182aa94d3125c24a92a1254e14bc95246938bea1a4a2acc559044915562b785d90aaa0892533c72b0b8529968198f9b092e40b2531c6cb24112986530853b0a7a4932530d2490a7e49aa52fc53921e529764ba848894b7296c8898fc10926447a52dca5b092e12447dc4a5b9f6e12548844a59a1e649ac29b925e94af1c7c38d860c94ab0aac301832294a71aa400b46818d021f12528c73b0e8e1f12527cfcf2342125c8c04189804206223a9c7410ea61f12526d41d26c619dc5144a1ba106286c83d4a4b9f4241ac249906c8ab7) (ReplayFast.packedGroup 6 0x30024c5ccad284244b429991128d07404c96992a7092a4b021eac68307aa262cbb5459d8ef21672a26cff7092e4a1aa21cc6b169216c463050dd9e8a2f52196d443068a0cb486e5443a20e0cac90b5441abca1df45395437856a5812725d42d1ded0a9ea6882a6963b04ecb234a1d943a2c72550c7152d6925f624284870bf6392a4b9cc3f189e31a4573856718c62444630493992fa24e44b94a1d943a2a829bec54d26f92a167f68a85248d03fe07f813ea8674fdc4c6542d9ce20cbc76e4fcf953e2a3c1f48a8c9e8b3f3c5a480b915252a2e5458a8e81f7061407d4d4b8a965d6a553cd4b19752a16249925281f703ecbbc4a79950a2a9c53c4a61951e29d42008a9e94bf29848748a5f21ed32f665e8f452c6525f6925897d1fcd50ae52b9774a7b7087c7e052018156089288fcc3f07c630b2571d2071dee367254bc0e925ed290e9008a4323d5259606880cb12c9088688f8ae283034f6c9ff40858e2a02140c08221152d509e5d68d7b07ce359aa11c6cb0a453ba6c0498428d832b3405d86c099770d9c774836c873f0e7c65d540182c622ca9ffc39b2b354f5692396af22d128e6a0093ff28e64f2c51c965127fe19949ea540780a2099a51cca3928031f64a0085ed27960becbac94038f321a42a00c61d27960bec287913f0d1d4ffe9e583dea7f34fe405f80bd15014fe65d680b915814fd654a8c7d18f6261c60f51a18b061f12427c84f23414506b9f8c5a9fa707ac06b4a3984a64f2c287850d27ea28e44a497d90c8a51cc58b46459f9a191251cc25327960bcc078823b27f2057400a8691106e1f542ee879309963f4c1338629001e0144132895f228228e41b4838d16154fe608e8252a7eb094c2878664a7cb04fc18f46f1a64657e2129d3cb05f5092e125867f0de2094a9eacfed24ca491c24b8bd2a79f164411253c38cf61f8a9deca5707291916a6f84852cae19141ca53b3aa923e428a0cf672e360b9a7e7c0bf017a29d2427cfcf2302450476f961f109e02f4b4153ab8d5646a607e82e6a10329ac54e83ad151d0a9ea60860c854b0b6c8d482f308760a9c84082a4a74b10e410893eaa3530b6c8d4539d8f8a25d4391513d8032006c89e81fca6e7464c348536b806a00fc7d953658c3e1cdc3a186f701994d0610a844a8cff19fc341936ea2870ad48a146eda66a0aaa373c2fb05e6045417345e38dda178c373527dacda0bea60bc625106e1c0a1d7c3af1a0d2b7e4ca87c4873f305c579839f15bd305e1d5927c8737305c1cd42538e861cdc129531fa6f22c7c2ae855f0c8e525a129c9593012094a912c63d0cc147fe0a183e0869b0d348b251a5827e0c828b0c23908721a424f2d76b064617d4bbd42a385460f721efc50f05f50a8e1ef82a313c9418671589e507b5009601290611a19445ea9486088f1704ac09692248c131824090842305f1182609082fb0242023c00a878b07860f1428482f90c1225169a086f31ea51826090808f095a12dc1e284a3078654ac4a28fb92dc60e64be1836b070a0c4c09080750c120be404784a3096e12b437c8015130a0b347ab931f222e4a0a4a2c3c50786048417c82c312891e2e090808f096e00544c282f90f161a1c344924e8f171e2c090808f096e261418291fe8f17048417c82c322c2048404784b721de2614022836128161e2c04682e6a2c30ed409082f90586023c25b90ef002a26143398fa928021f648b0912306d60b9cbb5821b07c142ee6c78d7108022e7a6fad2bd2b5a46926a7d0bb1a9e37d46c3535398ba30f41f48c2aa69f5aec1124d1b98ba10045a34cd79a3634546848cd71a3a0dcc68b534b9ae6366c2008ba2a68318944af86fd0d0e4c0285dd5dd1a9d1bee37d90baa63f1a2498ec97112be192a4a2d0ef0df20054022940b06a625143c594b2a6374be442a5319a80a01140f381e12a1145f68cc90c10a6e468a5bbd4ef2b1e49e2044c0891a162ddc2008d268c8345f4320904aa2b32e141a4832f24392e168c3833322b10cc63438b8485730cc415c40898112360c2038b9481130fe40445317a4324abc954813523d541569419054a2231dfc0f6508fa41a34dc938502da222423c0e8902ca223074c0e69110a62b0c4cbc253018f2a1e445c44e9f84323a7a970d153209d4b6e33c9634a5af1f043db8756997730445fe83a515b92d9e4df8bd8827f04fcb5f4a4796ce291c65d52cb9b621a42964d1530d212a5e3bc87c494f74d440b649bf94f626fc29e8a969c131f6470452c38f0e31e295ac3c507761f64956c7170ead4a8660892851812581c609439b95be0e6c57151c18f821edc3ac4969a48625a48e084e320dd4a3e31292f90f221a32946c67d09b516462c88f14973b050c09f8b9d06394a1660897e71805110e2218c4ea4ff19f4270527d873a3092304cac11b5635ec6cf87d10c1149ee5f0969715b549ae3e98758a3c70d0cad64db3ad3e478c6d9468190d2602233ec67d0d013cf608586151e790c16182984c9dd73bac8bdd17b24bf0eb4b98517ba2f6312a92bcb35077549468f38b0aa49f1e3c4af904aa45300544ac522188120ff4689521385de1a3a8ffd1610fb217b489191e7077547ce210871725f119ce2f88672a3df1a443e98db10ead4706921906aa3771a2451f512b808244aa827d13f10a93aa68dd91c109ce413a264d10522ee))) (q (ReplayFast.packedGroup 6 0x127c2b7847f0a21149673e82c305960abc80d85250eea284c8448ba9983a4ada509d4dd061e1b023bac77510b74224a68477586a65374188830f062626fc9fb85670a9607e461d842b003e2ea45a38ae5029e4842292d01b1cfa0b0c16582cd0a4a1dd41e287d90bba5d64048821105f20ae4a85895519591dd60488057137e0ae4367885b137e00541e287410ada15a41dd8cad08561dd400f83a3072e087c6e38fc08eeb347c2d88b748d831b0461d92728d8330ec9494525a0360b0c2928775183a1b049394775a56e4a4c360c6cf18751496165836b1102406c73e82c3059a0abc3ba906114c214941da85690eaa557c80486c12bda5274b3888451146580450946c198760f741ed87bb04361b02854d17f230d2f16959852f25811b06339828505ce4462292ca6106d62204192839907860ef41b78525201242a48cd83dd07b61ee410c83970d8215bc247897294c316b42d785a117891b062b38e811f9a143485d8a6100f61b0457350bb975242ea8cdd009187642a6af6949d2ce220f442288651146423c2968539301642a2830c77505960dac440901b1cfa0b0c157936d20c20f0c71187250ada15a488493fb201230ecaf6949d2ce2531441f890b0ce60a1424591b5003e2724940506185864db43ba8325203639f416582cd055e0dbc1da9061233615bc25a848f201230ecaf6949d1c6659c441e88451ed6219445185ad0c2a115c847519b8ace07e461d95ed088616bc8858ba8a0c30b2c1b594e505864db473e85670a9607e48304a2b945649da830cc3b003e313c5d4c5ad0b5e2ea23bac2cb06d6220480d8e7d0eea41841e18e230ada15a4aaf902314123fa48268a69230719cc24550618eea0b2c1b58881064a406c00a82c3055e0dbc1da852514120ef47f48c3b078e41840168e110c2a0974650883d10ca608490d8533244d38468d3919b230532869178e1125d51496210813d281214942fe8e2f27260b8c2eb8cfa8eeb0b2c1b58881203639f416182af26da1dd41e18e230e4a15b42b48673091630ec650477585864db480d8775187628227f4d2f3257a14cc9744a0994124a6a3bac42105960dac440813d25a61ec43dd87750b1a2ed4ad185671c5e19cc7f49392a5a70b2c1b58421110219cc88493fb0a9a38bc9c982e30bae1f1280dc7d50f361dc480d8a73137e0d4c048501b8faa1e6c3b88689002a036c161901b0f7a1eec1dd83c501224f344df82f9284615a4bac501b8faa1e6c3b887730d12005406d876d0d0e0b0c165836b281253d460e901b266a138280dc8810f761ee49695009a036400c2979008a9eb1f543cd876d0ee20b2c1b594090ee61a2400a80db0f761ee416192b7266a220449d92d3837a0f0c711856d0ad24b4c32584870a1a53a6a1082f8a5a72c7c13f8fe985d64c4c28841bda66a1ef41da93cd05f208ec08a93510a1e06f47f44daf89ce13a49374c1d983a14e49694c1d983a4aea657c2e705f115ee2bd8cae9acf36bc6bd83e91acd49ce94b853924e509f600a827d04f225bcc2a82f8a9cb44249fd46e9a19e15fa367d36d14e60f741ed86cf2d7510ae374910287c70f8c21554e38d3a568296fd2bd2162139496f45978362165a410c281139a09fcbef8647104217f43bf800f00365eb2a6ec3530ffa26faa6dd4c705022734bef86470432086c2c88564a9a302444df5089a11229caa5cc1f527d2576aa56d109281152a625a81f8a92b407c8d192bb25e24ea624b96aea1134db49d44b85803e52547e544f9a11213e2063c0c713da2e12063d5ed260a031c40188452bfa52768cf916e90430a044e688211fe91ddead283dd07b602443bb96bb137d526e04893e92a5927b619789ed069214b490e5495865e0d2490f9231298a3f8a5c2cb85233f14e4296919ea8c750842885043953e0fd45464e7da086189488b9463086a10dca43949509961e6473e549998fe0fd46185495896e1772a43c41d0e765b8497c8e4ea55f02ec08452a9a056139487e5191a2ba1e4c8c8831d10d236728c8c3e10366086c43493e4a2bb44242e3936d0639423695491eb30c642328a6d199229a464409a915ca087445c17786f921de518c1748437083a0b2c16692af1a86580ca43963909461424a958f57254e44a48218c08a54f14945da85bf15ed410e953904318c152462729126a89f301405d8b3ea6334424a2785c6a55f518c2479117086e0bbc20e82c305960b3415794872c725a3428493190df23d5c8779117291a0c941b587fd290a44a43c08c61225240fc8c092bb255e44ac2f5548d883a0f043ab8cd50e221c549fb9489a2523022a43c4b728c5521620e89e5137651e69b685c69d4321a4750460987721822a35c4e5232d517e84e8854818f5714063809923b9484685c96af21f1422684491a7065e48ba199d21128d60ccca2f546ba4560cbc8d15211a52e484419b9172a8c70b2ca3154678f721efc3e0871893c719e44f14b9d973a0c7aa31c60905de023a821d283228e410c8c084e5232151761d99116a89f4db41905421a7562c7c98952d38a5e4aba3fec7fd2bc94a9e7d782b8a25b34c466c8b7b1a5e2aa4a9f8d2299d708b45ae4cd5811a27c415c4b0399aa33ac1d58b02a2270794502501385023fd43b989e984da027c140827f139a3fd400c801b13d139be193833b1cdd32b65ff8b3f07ce) (q (ReplayFast.packedGroup 6 0x8dc0f9813926124c44a808e7d002a07243ec874104f60eec0b68397001e19cc884939305c61dfa13dc5690ada1f6405081bd059a08dc0f9821d27d24c24988950103ea39f400a82c302ca25bc13d89e900e65fbc9e8848484f70ed416681bd0e821f64050823703e60874165882105c644243bf41c9878a0f0c0b2896f039215bc7178071295a3a020e4c49f0a1e01cc13b82f8814306f4166823703e607d473e82c305961a24343930f01420d4c53240a1802a1f543cd80db0f761ee4a8081f5046e4fa49849311037e0abc0e487250ada15a413d83bb072e4f344ca82f90a0e040413e80a11b16365c6b98d951b220dcc677427d970a0f82050ccd701422b9461e83e3185509ee2b4856d0e4a18c43ea879b0ec607d411b81f3002a0e6419283b502ca25bc02c827b05f2143413e8c4315d631ec60f841317e109f608081bf04fa0f8458f80a12232172c81e844f1c6609544d18ea9107a20fc30a89292642242c20d82750ca61c3ca53869d0cce3104a4084292b410f8655c8fcb0d061cb404b8619084d09f660c8ae518b230f42098bea83930f141e1816504fa0e5a0dec2c3037a58e40e483110faa1e6c4a185dd2eb21eec1fa4311877a1f6439f85dd042e4c6a0e4c1bd2c72072495a42a99a1a34bc4fe8d28839306f40e48e7d05860b2c16682a906a6015c188963905861f641da91230eae4b5c04685dd2eb2464c3898211042a0be41f084c905cd0c46b1c83c3085a0e0418887d50f365d643dd885a85530c94165836b037a58e4161888105521f6489192d7011a1774bac925107eb085465742a9858606f45b69639039239f4165839907860aa41fa8d4f0a492db61ee83db0f6220c610885dc8a4b58e4949975d0a4a366c5d185b31b15149628485250b57310c63d8b4d152a4dd463045259b0e36ec4fe8db687eb58e408082eb0a1a143c3428feb162e4d2c78f42a9ac72005416186890faa1e6cbac80db279a0be20ded4a9037a072473e82c305960abc154843505de10dc174852501220fd45b6936d15d620c4b708bb7183a31fc5a68c790b561fb2418cc7f169a31f46048a95106231e25dbcc7f169a101c6044b6d883a2e2c1db8b6d15d52e2e18d8d9d063a04fc282886896db2db45a68c090e5235d25b6d49916f62e2c1f78bc287eb107400a86891f4e1e6c3dc87bb0eda036cb239613234a192c0108ddc855306f40e483f514ca00941e2856918862bac63f8c7b169a302463b814d0f920aa2532c01505861a243ea879b0f721eec3de876d01b61dccb2396130c96006c4f483c5142715b42b4848693d3143443fd3ab05f1216e4e982f8899358844f243f587ea06f40e4842d0ada15a488784c88eeb216c5b644c99cfa0b0c26482f918a6007c9d193ab188631ec63697a1152913262868673090a007c629442d85fa0e641e1830f188631fc8878b4d18fa30c443f842c87eb06f40e48e7d05860b2c16682af0d121f543cd87710ee6005406d87bd0f761ee426485d90f7a1ee41da856d0ad250bc00d813f07ea0454a9944c994e60d4c02b832507320f0c1c083110c96274c24f847f0ade14342a1928d0eea314cbdc84c88eeb2f0467184190eea216c0e881d314c9216e5cb8bbf175a2edc1b98bbc8eeb5eac50944199b2e35cc5d1869d2a3906f60e482cb037a10d4177843705d252a420c852587320ecc7cf8aeb169a089c2928c7f18f6307c63e8bf10f8e090448c93c88a4b00543448fa70f361ee43dd877501b506f60e482cb083252a4165836b110206f40e48e7d05860abc4f4936d0a4a15b42b4910f10b6307660e842a8a4b06f40e4910f0a4930766cd8ba30b563652509d2df1be927a6165836b110206f40e48e7d1a9e14942b6856918a6216e8c1801e8a4b0b2c1b59335064a06f40e48e7d059a0abc29283c28eef1b2c9fd452586de14943bb856f18a6061c39085651c5e3fe450d8d410fda216c6d784429207139c937485ba50e485493b890322ed1fb67fe9275092e4a623bbc48f0a123d5c3bb8c61207a53bc7f9967119da423a3bbd28724ee420c2728c608a4b284c2b78c530a96007a215d1751eb649d20dec1c905860b2c34481bd0833024415c8c08837b1f543cd8771002a036c3de87b928320dac99a8881037a49fc1e18e230ada15a41fa82eb28c50fd617c827f0a1a121c89241c9858614940e4885b076653720e4c5252c7252a41778e7d05860b2c16682af13d20724048877705720fd42158b3f0b62304a1facb3f18260fd45ff41c9ac7210941cc832507663e7c1b58149183a0f1c9b686cf07b6067c09c8169005a371c8118a091c223fa485987ed0c2a210c6508889081a102c36d81c919162bcc6128a9d0b9210640bb81032a3130760a48c1d1a3d4086ab08c90978b4bb45e2501ba43647b495881352555347e68f8dc79b8e16c42d78c6a9b8f2d5c2d68b489a3f408c50490b31a3e2d5c5a08b5514ea2b340828b5c9a3f410c11480bb18d231ac5738b5d18353076509856f0a96307465686831572007c3c281d316ad30766568ab9003e307488590430176110a656cc1918ba2d1c8a08ae4983b48b481092bd240a4b3c1e484931855284e2b394e493d31494b1c94a905d210dc1778435002a0b2c3448fa70f361ee43dd876d01b61dc43ba8091137e0ae46d985230ace15a4942477587663e7c4f4864b08ff) (ReplayFast.packedGroup 6 0xb2c161800b076a1d8c48e875103ce00540b181e1037e0d4c0378725064a39f416682af02021a54827867325ae02343ec85c10a1a527c4d5827d06251d4616582c300160ed43b1891d110201bc03980150ea20be443b8673050a22b64f4851090ef108c34486870f261f4c927896b0d5219823a8c00b05960b0c1da8763123a4cd4440835300de0c940398e7d002a0b341578695209e448c96b808d0fb208ec28687c5022a4d447ab8a5d0e2a2ed44c546958d121a1c3c987d3050e30cc09893be86ef02cc34a406f80160ed40398e7d06ee22b4037873f0ea201bc98d842308f3143c17c406f802a0b2c161891d059a12f496b887703c2058c0b286d308f201bc8ce487791021424783919c8c971dd427290408b3b19ccaf1859c86ef002c1da807305860b2c16682af07321a2434388ad123a0d4c00a896b2f3e06ec3c986d5027a1aec32c864b0f02123c3928325094224a417c82d1084648a434b85d306ee16fcbc481692abe00b42a1887713fe46fcb7292a2932718644c949ffaff2612c2288993abe60972494c96b0262454a456c56d0015158e29992e4862704c467d847a801739f4039800b0ec624a41e183130cca0b2c3398563115a0dac894985b14e522b61e18421073222b40f381e117322c5c62a8ae518b6244461e45639cfa01cc005876312520f0c18986730842199416182cb059a0abc2e385d30ba227a428882eb022a264c1b591291f720e0c1c289db0ac5264e210832506a6220499a93511dda12247ab92a713172c5c23d43138842005416586890d0e1e4c3cb8a571712454c17c86a912be416498a83130daa16fcaaf49298b1601ca48ec36b0ffa44a2369c1e70da5192e136809f22a64cbc17182f88b1709b404f801505960f0cbe18389070e174c2e8864b0ce6162c369c1e110b608922c5c26d013e22042e3939305c60b843e2858b0449192e136809f0b8a4cbc44097be88f711ec23ed31720a911ee78e9055229a5f1427292d50a664b7223cc4790a0613ec4ff400b88f60ef423d86d30ec601cc73e801505860b2c16684bd0ce6002c7dc81e703c2059442d83c3084207f41128d6b1f81002e3399109097a11f432588ad00ae08dc00548ad86a62472325d3a3263e3a6ca6382e12d2a0dac9868929281111ee369876300e639f400a82cb0d121a1c3c9879708f65c84325447b802a12f4470847b1f72079c0f083c308422e240fe8cfc8da71d8c00a82c3059622b41b5950b22523ee436787fd0da60e0c8dc8971187522b63b180731cfa22b41de84bd0ce6171c28785090ba20be44c588810919262e2118353123a24a658f8389263e0a0c8d048ad8ec601cc73e86890d0e1e4c3cb88ad12524f5c098966292531e5c3c9801512070f0c4408cfd1711238658f8283171122b603987970f261a1c3448015115a4f5cb90863d188922b600a868700e61e5c34494671cfa12f428782f908464cbc141847b88f60f0a43bcb49187e54746334875a8d6412242dc96d12ce0be23bfc5c500e51bee19292f506d60bf43fe97bb0df643344c5805b04aa06f4bde8635125220f441f89932642242ca9b86552cbe1f3445688748eeb463c29991968ec7173c0394653acc64f5a325cb89078516465548d0d19b234bc11894e28ab330445bd8aa919b234bc4798d228a8b15143df85571769151697c97db176a16442ac4525802a1a24264c0db0f3513068b7920d066e49e2215c0150d1210aa154cd311a1a34141f482a887af08941eb91a488ff10a43cd442b8f361eec51d44298ee24f821fac1cd21610e5eb1d9882862314246788db90ee9072683d9093307a422a0dec4a70c32185496040c79b0e36ec6db829115950286b0496b9238901ce0de80732c724e0418892b5037a01ccab687b31cfa4e0418895752c720b3411b81f3035a4fa4988950103ea0054165832506a605944b783c3072e09dc03882f90d0a0404aaf893b1e3e2ea484d8d6680e752a416681bd03ea08dc0f98139035a4fa4a8081bf1cfa0b0c16582af073202841778073076e5ff4b708569293605b4aaf802d1276031c5758c09183e30c454a8c5318ee21dca9140c7839213e406390090b422a64577807b18ad07265fe8c0517fe302c60685a10a8901ce05082e9086e0bbc16681bd03ea08dc0f9813927d2540473e82c305960abc0e48073078205b400783f5221210a4a5c8e2f0ade31842848c090e5231fc63d92c318d910a60fa823703e604e40b6802d035a54040df910912765024a5c8e2f0ade142421384f9018e16842d68c8c884f30446098c0f180e301460696f10f0d0fd66c0939280e707d40f9821d26124c4400a83b302ca20844b78073093e15bc07d851087c70fd4708427b98ba30645728c5b19d62a420e4c0a105d210dc1778425059a06f40fa823703e604e40d69309262254040df8e7d002a0b0c16582af0f021a243cd857f12761ee43dd80db08fe159432585070ade09b4470848f039205b4016827b18c231b463c84c117e109ee1f184f904f6031a1fad19f215109ee2d08a991916322413d8bf48393109419283e318c240f40e494ef10862224208842b12063e8a1f1c3e30392210c44484111f4636bc50443e395262fb46338c6904f71f3414941c9a07a38cc71f825d0c2a268a050c2cd037a07d411b80a103920d4c88494b88393028416681bd03ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1414ac5870d18411a5629193f71f0e06d2282d0c32bda095430a958b107e242c32a87cd0e5e24d448d86b508a31a7434d8bee814307d4050841198fa2fc454a8c7b18c223cc5a640a1a5ea430c12a883d108620fc990888912161044816940d2f8a1144817913720a2562c32a80a111e63b7a21ac6a30e310f767fa897084fb00541d9850f03c3251417c40738c4a38bc74086c72be225c434386432601002e0f0800b0a0a39f43b1869507ba01cc13e86fb209e04c4bae808d2246078400582c305961cfc17c8511086a10dc8ce81b30e121c545c587510daa279c281855b261602423a8cbe5181e2ffc6058c1308361a743e487670b96199a39fc1e100160bbc1dd46fb802a1a243438797186625acac28131265d1b5634183491f951a5634a82e9086e10d420e876307ba0784005807305860b2c13e8c030daa413c891808d03662e2c19946d5886e107400a86890d0e1e4c6199585277d1b4e34e94808d2f519c2b04695801607841dd43dd83c2002c1ee850585d20eea23dd1990a66468a1eec50503c2002c0398e7d0596143c2e8850905f210741ee938128be12f41e087571e0e003c00d816d29190f7628782f9083a01cc2e985090ba214140f0800b1cfa005416182cb232209f404882b908f6005425e9123011a1d5c1ee83311e0e44b489e91288c97488c27290668b17619c842450583c2002c2b683c088f3192c3ba853309ca412213ec1e100160f0213dc61d244907860f082e90ec609f40058073002a09ec43b87d9256a47cc42a427b88f207863b1827d0842002c0398e7d05860b2c16683990d2a10d417783b70b161994282975d162e293c233827b270219cc9508b9903c2451a13dc091228e09ec2ac450580161d8c34a827d076e199403982cd0a0a024418b85c1270224ec6cc92dd25e24aec85784e50885141634a82ef04fa01cc3b185110586002c2c583b70cca10dc21a8015059614146cc92f1252e468c8a392848a0b108434486870f2616fc5c48505171a44a4629469584fa01cc34b84210d291a5e3b1800b25691a5630e86652b0a44fc38b932f0d150b962b483c484fb1a5413e82eb05d210840058073002a0e6428485d30d2e193430e909d0942517c52b952b0f264e042df932f05ca258465886d501223ebc6218c6d152a516463d4697801609f417492b50d2b15b413e847985d2002c1e2427d84fa0edc23c447b8c3a427432c945f1416284213ec763091e002c0398e7d05860b2c16682af08f619cc9eb84bd0a1e14242e9827c8ac742249bc427d8ce6442421085630b82527c2c5848d0a46003c00d806b030605b4aa991a52252318415c827c8b17429436793788ac719cc21085c701224db4852848d003644f498c9129057244b223dc4211cfa005434486870f261e5c52b87c52fb65c8425e44199a2634cc4888b18862f00444e0427b98222b745f28a89181608b420d80e30b9605e4b6688e9104a20cc807819f03da2cfa063c22d2fc5002e0398e7d05860b2c16682af001610d4177843705d20ecc1dc80c70ec609ec20c8aea84f70ecc1dc891d06a6247420e847b0cca0c94288827b2eba293c58b8e3304aa140c27d883d26a24cfc2a28317089e52542218562862f47ac90c83c9211909ee332827b189e171418b447b85025f7c4108647265d10669fa8c5284e3527c1388f5684f71bec0a4827a862f2a4462c8b4718b623cc5f540c780160ee420e8073018e18749eb972128be0c4e31d932e818f01cc3b1800b05d210dc20e8e7d097a119c18980c70a120c5a07fc3b306a603fc00d9484862f31ec5f88c7f18da524c9ca8b2481ff0ecc20e8353290a008407f431380160ba473e8763097a01cc24783b3086e107419282c305960b34157891d06a6031c884850915ee079c23d949f265209c6a80933483cf50242c18dc10eed031e3c986872fb614249c081e680df02ec138400b80e61d8c063800b05f2108c00a82c30a2203f49d585d30b160ed443b94210ce619e4b1a8fe08017031c3b180730016199439f813125c1002e09182eb0202031c3b1800b064a01cc73e82c305960b34157839900de44243398313037e00742e8850d0b8214a418b83b522464b5c4fb8d472fde0f8218bc76300160c9473e82c305960b3415783c326f212141f08c528627171c9b68d4f2eba1064677406f8ec601cc00a86890d0e1e5c0378c33078509c61388a7084fb40fc23e4271956e2b2455784131549031e0638763001601cc73e82c305960b3428782f9084609f4884867328be12f411b85090b820074294827106260ed40468f8302ca274a189c27107320f0c9bc93a705ce1a5c6218c7b06262a5213ec77f018d079e3438689002a0b2c4ba871912e212344408ea0818f002c03982c303ce171c287850926da353c2d580c683cf123c3b1800b064a01cc73e801505860b2c16682af07321a2434387930f2e143c17c842303ce598c9eb897114221c9435d83170d2e174cbc48c6104fa2b647198b7684fb09f4746869483cf01cc3b1850f05f2108c3cb87930d0e1a2473e8015059612f492788e112ea079c4b84695977e2e5c189c2312b4109f655b8a8107ce2ac20f3c01507864c5482c890280df10843449156801701cc00a82c30596002c1da806f0ec624743a8816302ca079c17c842310ee1b4c8278673011a5a544e941e780e6) (ReplayFast.packedGroup 6 0x11fe6d58dad165e35ec5d68da70f9a05e4b05442b9dd612a4048806f0d121a1c00a80f514ae159c3ea847f093e12d42e7842b0b211b7e58183ad15fd1b6668783ad162903d607a841100de1f54165836d06ce04eca17974c81eb0b2c07a447f8faa26342e7847e81eb12a42088b07012201bc2b387d5059a0be42e785090bb21bec3cd80f50ee21dcc9f08969137e348ca138ae2882310449e5442b8a4a09e4215469793ea451cb8390c089d70ba4037441184fa0f02206d031215e14dc851427d80de29c40058399076612a43eb82cb06d6189c9968013285e1e6c2df859f083a194c16187fd005a0ba419286870f02123c00a844d055e14247508971082618c41e393eb04321a5c208827d081910466308b4d18f231b454a80bb01ca13aa037c06f046e0b34165800b0c4e117436c87d90ada4e04a25970d221247cc38783ba826b480c97392dd026a48aa188c8330822186429b878b258e4054851831125a91b6603782cd05860b2c00586272b1207d42e2868b078a1dd4be0844b05f101be0378441a8e6002a037c06f0016110425788ac8d3308a405d93c68b37483c944833722e111062cd800b0c4e1a2c03784410fb247cc1dd459b8016189c3438015088212ac43b4441878a01be00584a900dd10b69d3943105cd104e00980531449104686091331f7a531488d431180ba1102037c00b0c4e282c34582c30596512c996801300de0c4436794c10432126c2af431186d644244ff832280df0b2c005862728960dac505868b05860b341cc852708224db4b7194c10b8e084410d85dd0fb25f0422585090b8e104c56a831100de42aa209c777214e298420944118016189c99680130596512c1b58a0b22121a2c1618323076a5f0c1c282f9085a27a4225821b0842189c43a944b0b3642fc853440da2024a2c94b8a1922e509f68be823f04aa20f4421883f1112242c206964304fa1a64ac592f125ca1af44c9427d8f56104413e46998f9e10cc44889310e5e1ccc36f86d90caa568434c869b0d3a283441d4a0b801628ec24d84ab0016189ca2582cb002a002c31382f914160f0a059c1ad01652a96540831c950719dc20f935503662a06210838525f127d688089f522e529c6ac4800a94cb1b2c6344a3b8c4e512400a86870fa6088c6194a0b8d0e295cbe193152639166e313868b0cee4424c2e842108ba21d44ff859b0d2a29843bb491196fa2b3c4888b7293ff126c254952a93ef35a46af8d6f05222aca4f5ca8317362f1c1488bba8eef44c4977853725c5129eaaf81b10eed06f60de84a7230e18448c249e78a9e15349e7441388262eca4e0c70d02ee4da218dc41f063526ae03384a3229526961a4832f2ae115160a085448d2f1f5429486969317171498446d58daa007a4c1c1fd1425258e8e491bf092e3f5249ace2f1fd5106660896f3083124a63c8879519f124763c887952fd1240e4b387748cd7304c59f8c090b622b74b9c8c1115122cfc6098bff0f8e08a4335481782ca205a479c7cd0d69237e46f8d950b522e8a46fc5a10b5e2e9a365cb5501762a720f3c6cb03cd01be0378cf081eb3d5c0c480f4915b0f142b692b490ef1f6461948758ba24be4345429587920a52419d14d22e512fe78e84e5097e4b52413d1090ce61894c19977b0a0d20863398fa91ea5032e06580d100550f763c887950de60f723bfc26d013e50023bbd3fb2abe17f44f54775843608540f6476381563d5a2bdc6510af51a7e1c1838508ef0f5c483822488272ec43e6841308ee173434d84110d6a339c5ca8ab5164235f469f892101c608a4b0b44779af210045d544139b0633cc59b84131aa10f4662f8b4908ee2a4c6358c6518ce2b9c60d80e50d3608a43e3869e86f321d48c34245805e46cc8ed920d24de49c402d824480534c7c1e8402780520de446f80268053237c01483788b172b6498284c109ca162c19b920e8ea3267452d470f803a3e0a07bc0f713051bee3da8826839307242719099307a4282361d04711064242282c13f2ed510d681d8f5b20f50cc63d989a480e71c3469d400b801601cc21a8505060a1d343a3874b002a1e641988641aeb21442198c96302620cc2282c435001601cc3a687470e9639f418284bd0c4a005434387990c82085c2ee443580e6002c37b874d0e761d1cc26813125f11046b2195a084fb35546ab870f1b790286be8949e80e7002c39f8625002a0284247827d0e021c0c34383c5083a0ba4039963884fb0284247866500161cfc31296611cfa0b0c166836103ea09f4bae963916da141461d427d8142123c00580150bae10d400a800b0142123c13e40a180161cfc05084112c720f12208c00b0c4a028438187010d0e005420883c5083a0ba4039c0d52fb60f04312966100e615ba208c6c30bfa1e543438625002a14241e2841d05d2254a050c00b0e7e028420896390df51cfe3cc8f528df73d4c282c01505861e643c886f30f2a25c4bac8ff51159104600a850f1ea61e64b1c81e183c20f0a050c00b002a02842eb8411086b1074177856f1ea6189434387910de610d42884411802a002c050827d87861894b30856f1c5e01cc4a294c6814352a41668e7d0596002c1b092f5064a1b5c00a82af0732127c13e85670b9e17642eb850f0a120f0c0fa8f53084a0ba480987810f221bcc4b886310d2a028420890c32bda)) (q (ReplayFast.packedGroup 6 0x14a471782e102810c862b385230b9e0c8216ec01d28de1a5c00e946f069a0ae434887d507822a043478627106e0f141c18421098a08f40f180f5069a0f1417a823d05720f041c18421098a29cc3ea80d70b9e26fc3cd8c6107ae40f416e8c79169a2f642d4856288ef1aac07e84768af319eca5896fd27ca2b5a1fbc3f71a023eec64c44c58faa16fc26241e393c6480449d40f5803a03d40f1826b809634e40b641e3803a03d469c826b106e1a4417d815d2cda1f5ca8683c1219e14a40f182b90b8a0c864df8c0883c71f5cb36832107062a043b98fa72a82078a07ac01d01ea52f43488781106e123c1d782fb02ba08d479c85c52a86262ca5c81f32b120c5ca04935113c657fc0b6802d0af22f2c60281bd039115e627c841918c20f8c4f6859b098236a429c9290839340f412d88431226158c0e482b71b5d07260e48fa28ac73f6442044198b16269481e40f588320f0407a44199d3e1dd40fa801d106e1a4421080f5078a08d44dd81ed234a0bd40d695ff29660e24171932e81eb007493e8690803b0b34165801d14e203d414981f500de08d41d9870f0b8a442200ec2cd083203d414982cb06ce0db411b801d27960054161885b05f2108c2b186890af21f542e286fb2ed5158e1b681650ce6442465d95512aa61eeca4b89d288330b3416580f505260db420c83668ab308dc2e7849f084f4c249888ed903e510660b28237003a4f2c00a82c310b60be420c82710cf24c3c35592d888334f6c05994b500550de61bc8f5b2fee3c721e8d49f12761aac20c91a8852703d41e882930016189c345867b0cee5544037985d14e244243ee9781154a0b2c15c842685270b2c149447f84da027c4594293859a0a4c1e880f52a02109a22fc9691809109e284842688330064142429381ea0f44884829325fa576c0d79691058655443dc87bb083208dc96c821f29ed10661e8910905264bf4aed80f5058655443d88c96881b45d41a1929a85270d341e8910901ea0b340fa829305d23bac11b985b287a556c29485cf0a124974154429381ea0b3474f81f5069a0f4488482372796616ca1e955b064214a414985910b3e49742b384192e3d0a4e6088b0714de1b641c787cd04da0a4c36f434d869a059e0b3840d140e42e2206c33f067a431a1a6c34d212e45b41a590b687a303d42068a7107a1103607a966d091e3bac20693810faa17142849589219e527c4b98435859a25a2206c0f507a3171451143198f66519a13ed3072475059e1a0833b0686441a07fd009204503d607a81670fba4f2c0058a7105860b2c313868b2ef603fc1e08a8315020ae433540ff8fba10749e5800b0c4e1a2c97c823d05960b3416182e914e2442433983b306d61c8c2b396390a1203fa0b3c0f5091e059c13e84a91dd6024403782af05860b2c01291652466439c4dc923e804b009c01286cf131909f616580f502ce159c0379109091e0db41b3958927f60be418c83d1061e3dac13e85aa87a30db4bca804b266a562465d965d1276171c196c96912e50c661b6856722124fecac4836720ca2524187827d9b8e30ec2e78a0882cf0b2c1e8832d1dd603d40b3806f04fa1be4877977f05860be420682d122120c84b2e893b06aa022418c862700925dec4ae89d28633171c4b4427d865a3bac07a83bd02ce01bc161827d0632114c345427d81ea059c19682f905a20b3416183d11dd601bc00a84350c4e6174345977b06aa0224013965d2982086c173827d13fe149c0128a6114b10d568b2906921ce474491f8355246909f6313977b058610848848673144e0b842ea827d234910d617c8eeb077a114c28484bd0ce65dec2b1842c87a30b2c1968eeb01ea0ef40b3806f22120f4437c90ef2efe0c7c15c8c11148a41cca278a7887a30cb477580f502ce01bc16683d1081b0ae439943d185f20b341618eeb077a4424339831f063a4574010801b0286597414294c1127627a4345862707a10cb60b3806f2fc10c669aa8027148a3044196975684fb0c6498c41b78b3a171a0b3c06f01ea0ef420681b7152e3baca75827d02764c940b3801100a612f4994896901122914634427d80de4bf41618c1116da09f20dbc40d00de03d415782cd05960d9c0db830f077a562424786c1187629145328434836f01bc165836702760be4161840d01ea442465d81b7008a502c4e987b50f7661c42ee41b7858603d488482cb00de32ec9b6840d059a06dc49d94e912920ef4ac483d1891e12f44b483d118d110362068090882312f4284848c881b167c07a83bd029201bc28482c305960d9c17e813b081a0c3c61d8a4513d627dc6498885153910361b3910928f20c8a0dbd30326da177410a8509293e06da13ec027148903d63ea868901ea117c20e93cb2c72002c538827d05d20b341658509265a126c00984112a564a9c34b85591512513c206445f88be03d43bb806f05960d9c1b682cd058611fcac487fd2ff631845a68a95017641ca3bbc45f08fe252222fc06f01ea0b3477587330596117a399c09120e6513c39945ef812217bc6044733940643c22b1c563273517be48890732472073487840f581ea4f2c215c4a9001503d607a842b08ff01bc3448687002a295c16182cb2ed225c417c895f04f217bc1ca442b812201bc2b382c3059a0b2c2548eeb08560ae4844898d08fe173c28480a112d1) (q (ReplayFast.packedGroup 6 0x20c20dbc27d0c4a009416582c3002a06dc1499589265a0d9400986c92c6e1a1c3c883dd05520be44a2895f05ce0c8c10d953c85534e9421c942b06450a4e0db827d0c4a009416682c3002a3d4c3cc86870f220f7437993cb05f225144af93ab171e0b9c4a4821b261225a4a9e840e836f009413e86f70c4a0b2c16682c3309a19dc14982a9084621d40db8305265a003c3ec85dd1c122c2c9a0430585860b34165802504fa0a4c15481b70dee108c43a984d0ce61f642ee8e09042a262422541b78dee108c43a8365309a19cc3128015036e4cb400987d91c12279422383af0b8d06de1b28673002a1dac70485271312112c10d8775036d0aa69e582f885274f2c012827d0dee613416194450ce60be421188751c120be400a898908961dac07c885b280a104213ec01d0ada17b20ddc56d2aed00969e5827d0376009431282cb059a56fc38086870f2a55b404885dd042655b477580150e0607dc36386c90ac20a4c77585ef18210a4eb26920684fb06ec0128625002a09f420e87db060a1a1c3c8801712d6598c7c4427d804a189400a827d0d0e1e544b581b284fb0c1401241bba79615b4775848f004a06ec13e862505960b3416195bf0e021c0c17c81f50d8e1b249ee8889240e1aac85f80a1095225a213ec625059a511404883172b7e1c0c38086c52cda24ec775832c83774f2c2b68eeb004a189416695bf0e021c0c17c84230f2a1b1cc0486ab014212a422f41b3802a0c1417c86870f22294a07ac27d081a0cfc19d91a6810b20ec1f692fd083e533a012d3cb0526005401286870d121f4c4b58991147d00961668025010a07d4165910905f2108c1688293058600542af85ed1902268432d81bb2bc61f648f981b327fe129a042c02505260b2c16682c32b124424339801501224c4404295db25fa017c9ff856d0bda196caf1845e810b0ebcaa8861d03d10096149855f1342442417c82cb059a0b0c481808501ea252c01240858e2e55da012c34d0bda278400a91090376196c640867305a212ac25093130fb2174c8f9808527fe0aa41aa94332ab60092481c2930abe268488482f905960244b7a95db25fa0244ac485ed13c2005488481bb09424c4c3ec85c123e650249ff97fb0551157e2b6829286ef0ddc2af48b3a4c641cc274924682e34cd499b8171127522b6583896891131b2472580d4910b4f6c1be4877a55243e20b1c1f52612058c8c548759ea661343a2873925f10b561f180ff1fd2531495282d525a1213e3438797237502de05b807712f11b3e10e86ce90831f24a76483baa9a0d32419c01512050f7612483dc8f6b39bca16478b815a3ae2337c1b10cdd1dde25191aa8ed71f6455047338f966012398c2cd19c11c7634d89de84830e94120470f845251ea37cd1c11e5918e63da86388dbf093451346d98c3e26ba367c211135911ae23589708ac700544b84559845e438a25fc72b18e511162229084894f009c1aa447d894e17d49fd4445a3ca0acc8bc4321aea20c821f6c34d2d224bf21ead3db27790ebe38e955086f3158c7ed884086ef086410f837686431becb94431d81ce074c0e8902885473f147e4423587da2f3a0e4c96f03e503d618f91ff0639039e873923b039e41a206ec2351f4900761ea80f5064a00746bf86910f0220dc24783212b12072406b84c5279614246a1827106ba0d4ca028881266a502414282f527ae0b4407396390f260a8c1bc80dc8547035c5ec82a317a9039e07a83d506424f2c1ae801d0d2235fcac493d7037a0bd416881c91102350c1428837098a502499a94050a12035c13883250f02123c24f85cf1f4e57fc1d7847d18c20f8c71980e6875f2f345ef8b3b17c22f545e78bdd17ae2f6438685af0e6108d615b91428393005400e86911afe0f5419087d72b1210740a480f5064a1e0441b848f2cda08d42228165219e0e641ae8353075e0bd4a0481bd2a8e259c1e893810b8a5b5c2b388170032045caff855904da072223ed03d0ac611e46d78fa288f30adc61a82b109c6415a0e4c47d07c638cc23c8563039233a48048c1b18d22a4c5738fa3020a3a6223cca8717c22b6c23c8bcc88fb2bac60f8a9518fa11e61168e9887a33d241e8440fa17e30fc62f8c6705222a4a1bcc2dd20a90a8e0de928306f2460415195ff08f90a8e00a83c7054600b412d88431112103cae19005237e02ecb04437988f212fc1bc40e787c6096c41e93210ed633a40e48fc701ce49b2360c67b15ae52c2335c0bb17a90f5600e8691098a1f546bf88370a120c8420e83d527021b04314895b238e5c6c0098cfb0cd51b0600e869107aa4e0419080f51a86107426285090faa35fc41b836b14e619ac313849b0fc64cb47b392f908264fac39182190abd19ae894866b195103766368b4d152a31ec63e80e50d360372335cbd927f231b45a68c7b18fa2a54072869b044e4d221eac01d064203d46a18691083a1314284949f0faa0c946bf8781106e123c00a8567095212dc2e785230df61e6c4df80db18c2183c314836b07aa16ac97a81c917b117569fc8bd88b5734e406b94d9064516761ea87c485bb570c15b884e81eb0b7407a80908b372cfc5e583f117fd0c8600e82fa85bb007441b8691098a03d416e82fb083a08f49e583c105ea162ca3780d70642189c7b384a90b233e445e54321864252222c5ca730a46) (ReplayFast.packedGroup 6 0x17142ec840d0df60cc4a928629197a0dac2d583b305f5193e9c086908abf0b342adc11b0bae173c2ec855b065a11ec01482fb05ea0a9417083b307720b8c58f81f50c9e471c2b789e7109e157c629464f8236173c014847b05f6156c1d982f505c60b842eb85d906d614147d386908ab711ec17d82f5077200742ad86ab0a21156e08d85cf005211ec17d83b9003a0bd41d985d70bb2156a2afc3d314b62ae400f81cd16c9156e34885111f4e4eac07e85050e060daa08dc11b08f70094220411b82360bec1dc801c843f0e24140411b80521a446bf85110faa0bec1d9823d2c720bd426287930d5603f41e887c50a0e50842ad8703044a1aa41b5402980520b34014804b019a3f4c08d950d00d6087c06b85110d2235fc9c086fb0abd0b76bae8a3d056e293a014c64f14e20d74192886907663e7c11e963905ea1a4441b8d7f003a1714ac482d10a221aac07e8781098a4cbca04935107a205a4014802d0dda11ec50e8fa305ba314a434ca7105f511eebae8a3d27f20adc23d46ed837a1bb450e95c319891bb6527825d107a4c844b186ed10d2329c57d8ccd1546261c6654869a08a113c76f90048ddb33244a590448d87508417a464f91aa01ac53886ed10d2131417d83b305ea1444a108d7f07a109161518379027e33a412242a39f3a0a8c15b8fd6848b091424b8883006a3d048ca86c311ee193c8a84245986a091450d46ed8bae173c2ec8a710cf65564434879b0ee61bb2434ca710d21196607f8a6904f9075611480bb03a913060de84c08af715ec5e943bd877a2dc42ce457b97c22f345ef870d0af513e67d590b1092a4252222d4c712690cfe00f88690636196427c833f0a721112411cca716c6332c57d8ccd02ee089c3e68822929733443288cd28cb733046648ccd0cb6332a4a2d31127d23b0a488c9112ac6457a488d10120fe073c94949078ca2327a481c4890ace123246fc627001522266628cd10af6334a32cccc7198627f465b43838706196411248699a122c3468e8d17045e5f3a42dc50f1d09213e4df85cf2251153e2a79208906332ac65f452b8a561232410d3f10cad1fb6332913f0c021874bd8904f12d64cba18dccc51ae635941f2831a8f1f50244348cfa86eb20dc6bf837488f711ec8c045ef8bde300a3c5c44f25711dd63ea97588eaf25d4245431b9b2e0c6c6b9444b88965d72260c4c114790c9e924927524360c9c80d47358e6a313a3a8c66508421074bf88ad11e191d1e96f909f13451cee1b88c148b2702bc2c989068e6f1e64427473598d2319c6318e6118bd1c76075871c8e5b442c5a346018c0217e433043af968e314462c8c3d2fae0eba2cdc7910f2a4e721fbc62f08c20d9a18dc9fd1b210c1618d82b907ed08d62cd8305046a2cea1fbd41907ed11863158460898f131c7884723a49205f487947038c525caa362cc4f18a62d1c46f80bf2165164e2c984e0836b1dc40da465b8ca209f21e9c65b003d04fe3f68a1b1ff204fc7fb9001259a3fca09fcff9027e125ca2692cd253904fe93c852f048902b6056813f07a62952354c13f07a65daa32dc72d056a2ae232cc0ad07a629b48d24653863215922c4c13f0b110c6e5af831a8bdf2f4c2018b4686370c6c5ac4589a7ca21a40db455fad42141a264c5892065130652196ab149d129e99182e727565d6a225d1890ea228f2223c7b90f624a3a21ccfcb15720adc00f442b8c321f82208c6512c75103e313840d8d2235fc26443ed97c21cd45e943eb8c4e5caa1dec225027e1e2a1d7c22b2f9d0df62c784dc86ab1a54050433fa2b2130218dd2211f7d0aa66bf87231b6106de18d89f0819b035c025911280d7009417d806b004a10748a2406b80d603340db802505f61d3439d87470c4a005420e92f9249e0bd2066c025036e01ac17d873b0e8e189420e80cc80d706dc188832d2c621f4c95682a90e2a1e3cacc802528de01ac877960327ee0cfa035c025036e0c4419696310e261f4c95682a907761c543c7959928de12f49c08411047a024400d806b24120cfe66a9488865b15b40db4311804a1a42154c1b7004a0ee417d41b7836e009417d41b785520c440db801c8623009465c801c855300940ae82fb05520072182c40307d62d0a154c625004a1a446bf88371b62159c38183b30e450a9e29892448527087cb5141b3802e25ac3544135a6f24b12012c025052606cc21b8135290e07867a981b78f3258e209ac0250366002c31384370526005400e81350d0e12ac619413583660074012843705261074a2f87570e2a442416183b90016189cbbd868b15062a94af1872505960b341579589265a004c5da82b90936302402482b9062204d494b41b3804a06dc0d9801503c106ce0db8293004a1cec3a58747002a0be40d984232f3e2082149c42b004907860f083c484fb2f147f441b780de00960db8025003a0ef49eb87910f2a18ec35495d30ca500960db8025002a196413e841d0fb60aa413e87db271a084c10880252ffa0ba420e81b70cb2187416582c3002a0db41b38881027651d41be82932ef60a9c4f2427d836e1964012801505f2108c13e874305531cdc7bf427d836e0be421186590c3a009400a827d05271a1c8db8a1084fb0094165836d06ce04ec0db82f90846196430e82c3002a5dec345867726c21a2c3ec91f313ca4db4a6083af0b8e)))) (q (q (ReplayFast.packedGroup 6 0x1bec3cd95470202143c28680ef1afe1ef43b780db0ade1214434860f2ffa0ed4304881700b20064aff8163023a03da0b1c31b07c61d8407f40f788720f82064d3810bb217149f1801502ca1f542b4825b01ee0d841a9811b0f36551c07787bd0ede032411280a31aba04fc0b140f7a70215a42b3951b0bb217149f18173002a0594a0388d52cda03dc28680ef048a0b746bf941d06421f045b543218192554c11280a3035a0484aff83210cbe0f4cbee43218daa24e44b48cc11ac60f946b840c9802a032498842dda70217642e293e3002a03bc28685670aa2154caa98245106e32ec0ae8db081ef171412d93810ace00540b285d927c6144407b85070aa612040e487270199096e3df87c31b621bea122c6451d0105ce3ea85c52b3a1ba209ac619068657cc12d408d8d360912028c173011a108c3138051026a01ac08d864f0c5218942fa86910a221f5c11e86ab01fa277434f87af01220ae4a444135826a0144441417380a20bea09ac6250c3a17b4028801c811b0bd4028c1211472143c348808d0242014432786270c3a17c40b9979f0e2a143409a83ae82e71a440ae8123022a0144143808d0242193c313861d0be20f0c28689dd0faa0ebc78a9379026b121458b408d8a1a014417697510a1e1874314812114720ecc1cc83b904721074080864f0c4e18942fc85f50be6183c34887d72c72131408e81150f26454c1ba8f1509b60234384813506ee297444091291f22222209ac6c12a920d4c1de80932252112c629408d82e6015a028c1350d221e5c30e86250f1e0b7420e82ed011a0f0408a81230642193c028811d0c521a5c2c8432187061b02046c64f0f1e187431281350d221e5c16e811502460144176811d083a18a42fa808d1c3e1a7c2bc82b90b21014620e805126bd0b761e292ad077504d63c781350c3a18948919372826b0efc32786270c52189430e8121023a05a409a89110f161a5c16e8b74826b189c31283bf0bea187420e8239078210dc1768115024217c428584bd0d220c84a63854506621a7c09a43bf820204741df861d0f1e0f141dd871723dd058e17983c507861b9c0b2827702c51e3e0908a38877f189c31486250c3a108400292d72b9e2c1c1df895b12bd0a7e3df829f0a0d1a7e34f8b9c8f1707d44888b3a8dab48d491b923b1b5248ca2bdc9c7147113cec228223135113762c18f14882310442be447981c61a744bb44458f92559a1cbc3ad072d0de6116807b0f9e0eb4bff9572851b03949d682bd100d0916116828c848319e485a416980a208e420e816914f504fe09f824482d34c24048413f82d20d7417683b9076604fc2878ae518b22fac5a38c1918b61a7411387cd0482246435a8c5882d30d740b4813f023a0bb411c841d2996213498882ef1d86143c6298bd3189e315c2d0837882d305a42e2837f85de1a420b4c051047210742798168848b107402882390af504fe09f85cf06fd04fe26e837f091e014411c841d0fba143446a86d50cca111419283b306a60d84176835d05de047408a935102d215bca8081f3128a4e7ca6d878f027e2f641f6827c827f0de43488781027e091423c903c888b1b54247837f0a1a014417694d707824d0c2b784451d011b560288239083a0ee42bdc16d09e704549a844ddabee0dfe1778263091e014411c841d07325e6c090811d022a4d440b683b30772199416e857a86674e04048405186fe0044025805105da0bbc9d9837f05de01141768bc917be1a740b98bcb0a1e2f4c028805307320ccc5e683b70cca2f84bae8a4f06925b9a199c2ef06fe10dc28681152c7205cc5e582ed00a208e420e836f0b120ccc3408cda86ff05cc28782ef008a0bb40288053001e0e640fc837f17be2f245e98bcb0d3a13043a6850d14261b52260cbd317c22f7c80596e686ff143c0fc817305de10dc022804b05da01440298013001e107404884c1076e14342b4878b2a0210e46278c5717d6315460c8c5318a253541bf84f2898302441e0856f0e42061c286878b2a021e3c2b241738a1e0bbc022804b05da01440298011001e05241cc83b307720d840b286650982143426e878b08722b945f58c1918a62d1c628841b02ee32b407584c502e6315a3c5c50d1afe240a26ec14907da443426284dc89834ecc5e983ed098228f405891e1104513060808bd307da2f643c584c08d8b10e436249918e9a305a4c5d09d145113762e7882309ba1d1a4c4c4a11f2d25e661f8ae7074e30124b9d36f1dd1094684e825083030604775496fa25635824b5d6ad0d61258e66f83a11609257e0028e171ce22bf475d495d8c32186c926495b9c2e13a4784494b80722d840604935855e28e2441c08f147121a630e8a1128391bb60a08a168db31704ab643858f8a0e146ce46a980724bfa2adc0331d690ce63a484b50db10a9619c967c83c30b6c15294fc82370784393800b03c2107408d806e83c307842ad855f895601aa2adc55b238607822adc1e12bd6002a0f0c1e12aae01ac04744c3822e189428886911afe36c4b8d84c30a0d07862ad80290abe0cb40f0455f8052157c2eb874d0ab6189435486f30f22005417d82f50766257c2b787190cf619e4a3146a98052157c2ad874d1971157e2ad802903c30bec1dc81e08ab700a4005811b804a6112014c55b0abe00a408d85ab81ae005434888370faa) (q (ReplayFast.packedGroup 6 0x3bc416782b30d5220f4422883f267e200c485892b052e488c2f2827d17a6195c32a872503ca1a4490f8b1f07124cbc90b922f03a60304080801c84fb125c24a921d0f1a487a0efc02925f901b601481ad25fa06b40148367007a0b6c8e7806d0052458c5e580cd8562485a036c03d05d6017e012808e807b017c918803d00da3f8c0329477298e18c490f82af0052458c30a81ad2416485c1b392fd12f62b7441f890b019a022c601804909224872066c48f004a195c177872522f501b6066803d055e017c918802922c63bd477881df00da0796b38883d268a00cc11f805d2d7253140408ecf2b62041408187cd0e1605e4099c133123e559a099c8e7041e04cc2a341df807a0b3483340cd807a0abc02f92310052458c13e8fe300da029630a9671092a265a040c615092a01742ad403d8102017c0528fe32b0e0bcc01e89bd24f606b490540a580be48c40149163298e487c01e93b12d7100f601e82c120cd0206014836b01023f8c0329477281609fc17985f10bf65174be6868c81030c9402f92310052458c17a81012f5201b201ecce100523bcc01e92fd057207940ef82f3027e27341c380cc807b06fc0149163242e3bcc01e81e503be02948e782b101020d9c5e5418f8e2e49aa040c2f317960ecc4e6403da75e3f8c02f92310052458cae6883f121602d430a90e506d600f40c794c717ca487c24a97a91c1a1ae474a403d8052458c01e86152b9a055c42280090ff20204247849729464872036d4c7243d017ea3a806d0c7e0a0402f94a92455017e02f898f24550b5625580a2859f026404b922313a2473a160c0290392458a014c0292ab90aa625a8a388547188c912427dabee48aa12fc12126cd00a61658029280e0da2014d55d005248c4779914504be4cac0054029aaba485c1ae90e5035a3f8c779864d0592419c0e68465243a125c30982cb0e06473c15a8097167609f4080802884fb07d490e9067035a3f8c13e90e12d024b6c325427d835a3bcc01442718c4618f42528fb084d7123ca1f41c9856e485a0d6d43f024206aeaab806a80c34dec030800f0d9e07940314181a03e4aec24b92f082e705cc2038401180105ce59f83fb168905b63e2826929fe07da0b4c6e50af905964b29311072904de575813707522ce209bcc11075a343208bc2c1195d044602d855a81471884475404f8dee15ba026c5c5014607d408e85c5014607d4088825b106e4e042ec81f1035a06bc720821d0436563407d804f140a144402685670ada01ac00e82a92cda305c6d88365071a0bda088c5c5014603eca0880250a2103ee05185c503ea0b3405193810bb217140f881ab035e06b410e821b0a1207d4a51958d0a1a005407d951b0faa1e0441b8d7f04b6045c2618a05276a141c67d840d005a013424589bf0c3a15a408891a505722aa46978d191622304403d86511fa240942f59018822316ac1b640fb81464e042ec85c50cf24c3c0f840c986e23b92051c0a30cf24c3c9c085d90b8a032479a40f78a9e0892064c0a30a1a047413840a381460b3405186890d0e4e0446a951b0b8a17640f981ab02e64c44aa180fb01ee0324b36801502224ef458389690daa447c60241118146058c34486872a3617149c085d903e606ac0b9821d262203dc00a87d50222003c2b783190aca452c56f4111a70217142ec81f3035605b407dc0f701460054a8d93810bb217149f1816502e6044498881c90d0e1a2409b80fb07ba01c419885650ade058e2878024826f4e04b6b80670ca615ba07dc6890d0e17149c085d903e6087400a81c90faa04dc24f856f01f60c6424185110a4a0bac4a94111859a028a07bc0a301924e042ec87d50b8a044407b81650dee253c3cd852512861dcc31e95f7026e0b3c4b28aa6826f005421340f7a70217642e2961d01ee570437786f501460444064966d002a1f54343879112e206cc7fa839126b2060421a911881ef4e042ec85c52c3a028c08880c92cda1f5437d879b0eb223543de8943163a53ac0c092fd059a117a064d38111aa002a051c0c901ee04dc051811d0b8a05a41e240a3826e1434287938101ee0e64064940711aa546c2ec87d50b8a1c942b4874d0eaa583418b961d2abe121c3cd95ff106e1ef4aed80a302d23f7c19f8c9d19d20f8c16a89ed179504de09b821901924e042ec85c504d607ca09bd381019203dc4c89381019203dcb068ea5062e09ac09b88d5280e1c9ca8d87d502c61eec3b7876d163a0aaca04876f0f76341c2e2938126120cb46bf85110a0e122c2b482dd054609f420c92850e8d09f62218c4f04fa2cbc03d8ac085bb196c20c87471822241c64d41638b8a26d209bc41f019a550a07bd66d07be03dc06487d50b8a305c0b181370f361ef40514163a702032407b8c172cda501c3ea85c504b61e6c3de8773163a45540b188d50ade028c9cd88ac82c730446858b0f1a4a34543288396826f032441b95432bb603dc9c08de7106e03dcb3680c927022354a8d85c5160e502436a40f781924e042ec85c50faa044407b821d03e6047413540f7a5f2341c07b41118e720cc207bcdb10eb1028e051961b04d603be09b811081930324a03951b270217642e293e302e603bc93e80150faa4e042e2850f0ade1bdc8c981e90c3a1032077c01502ca4e042ec85c527c60c9446a87d5037e0e641b083530236) (ReplayFast.packedGroup 6 0xd8c8fe835d23aa00f418591fb0c463b240c991f10c7a25348fb403d809245240188357239a0d8c8fe835d23aa014c8d68ec9091e501c13083f723d2125c0c991fb244a47c2018c0492292436403e91d506be0d448fe91cd23ee079443682a5124e014c8d6815b06de1afc8ee8049229200c48fd8271007a47c48f486170a7e124c6a287f480630794486803100a646b402d8101014601fc4e487fb0e4a22941e181fb039247a20fdc04922920bbc8e341e58062014c8d6805b02021fe445191f703ca47ec03f80a3891e125c05191e883cb01248a48271007a47c48f48493039314fc4e2415b938621b443388a310963abc8fb91fb007a1d548f486650a7e123c4e2407da1b20c9402991ad00b601248a4810100fa1fcc990886502b647f41ac91cd06e204ac181415ba1b2014c8d6810100fa1fdc40a83990dae04741b49057039247dc1b7815a839347747b987fd23e9056e02991ad020201f43f9932100b601248a48eaf2f0e09d48fd91f10c62188c4a64053a3ba014c02482cb2291042e0c8833d15b9014e085905700a647a4024914902b60b1c13191fb21b2125c0e6862d23fa1fd48e68351070228ba0adc10b20ae014c8f48075009245248ea8a39280e43640e6833d0392056c8fd8623096a23aa0add0d90322184c0ad8cb3159a14fc8fa82332d02556c0fa89cb23f907262478497058247ea085c04905924522051c0490c5e4522029c04908ca4522024c10b235a07248f4804902423f740198053091e028c8fd849523e247dc0fd864900e20e8c8fe8eb3050a47d48e6836f1611014e08591ad00a647c4038864910b5014e029832500ba00cc024810100fe1fec487825523f6185474a8725078a04fc8ee834721b1014e02481012f520792024c1c923d201248fd8053095e47da029c04923f6042c8d681c9014647a2024d1d500a643640e491e9021646b408080491fba020c032c48f28e501260328049059d014e0e491e900a6042c8d6827d1fba0194167c08b096247da13ed1d523ba0cec12a91fb039247a408591ad020201d4bd491f100a6531c1758a39093a4cca12ac1c923d2042c16a91ac839307248f8825509260bda12ac25505ed07960f291fa84ab07248f8805d023a415c30d810104aa1f820e4c1c9093e47da12ac2b723b9072612a8c4f023a415c0e491f684ab0bdc08591ad091e192424b97af23f50726274827c82c30d040b040838f420644041410b824209b47ee80330216475412a91fd039247a41678707107e503c19d91dc859f016c080807f23ee123c249849723e247ec31e945a839351cc25491f68217042c0e441fb891e0c5c8fd861f0e96197431e91f1092661148f441c99fba016c8fe81c923f60b3c16e41c99fba0724247849728e647a20e4d1fd0c323f7408081fb2bc1042e7ee803300b6040418691fb062e01fc0e487f30ff64c844878eaf1df6042a18bc497092a47a48f8984f23ed0c363a58665091e0c3216ec10105ba10aa186c03300b6040403f87f326423b2c9c3863104ea0dbc1e083252ebe0abc494825085bb0b748ee42f782423f7216ec2b7023a415a167c48f03f247da163c62302d60c34a1442c180ea0e6451c97b52662199486c800f0e4a1d248fe86170a3e47d416391f109260b02163c54b2b210b0686c81910a7e2ca212ac10123aa095442287f9068618648d6807d2bc243648fb82c123f6125c46a91e8858347540808255108a1fe48d691f700fa4364451935723d2047482b876904fb173c8fc42558c3200cc21f41fb86924772041c75d01050796a5491f683bf152c9fb41c98392040408d41c9864a573441e88650c2a5ea4af091f1235a2c7c192836f0702473469b91f5139e47da0d6c49f1f9900f63aa933c805300f4aab8fe32a1a419ca3981fb0052458c77a8ef1093612ac90f923103ca029201ec03d20ce02c616680818e6201860268690807b487401e91cf00c2211491592170052458c02088030102543c13e408189d209f201ec0b500c22114451883d264200f48d782c3039248c4040920b035a3f8cb008edf0c960b440584081858600a48b183990102485c1b382b71795072633d82c31a0d02061cc81de80c30184918802922c6020483380390392215c12a921d09565e6c15c41c98052458c04081c920cd0a0630e855f0cc1020603092310052458ca23921d0102215a030c0610502419c040d217023a00a48b182b10102473a140c2c100c107ee157802922c6543483382b32786473a030c02922c6185477988572ce23254afe86a903f648747f18325005a419c87284ad00c2022a13ec5cf245d02061638e4101ae551c348404380860362036c05d09265baa01ec03d00da48c431f808105d6033601297ae810300f4779824905c601b4918863f019a18744c593d680db01b404080cd807a0b6c8e7802922c6485c1b392fd05622f2a036c0810052458c0368fe3007a0b6c8e782d1055e0bacb38883d267e24ac911827d004a0d9c97e8c02810300f404082eb09d5029e24f8d40810300f416d91cf0052458c06682810052458c0368fe3007a0b6c8e782d12ce220f499f93451256029c90f80a52d720204767822d2975029e014916300da3f8c01e82db239e0b44b38883d267e24ac911828120ce029c99442818052458c0368fe30066185401e82db239e0b8c1688ef31dea))) (q (ReplayFast.packedGroup 6 0x4e6b17813f137503be1dc926681d35c4409c80ef01d1070629d81c0867f184cbb84335893a13da130c7bd04c10466316857a80870464021406980d25d0a18ec44d12dd0c66057837c81b3020406c43178842162a189c6751505015602a841285e3092447042dda6fa2ed215fc2f1104d098636883d684ab058c34841e99e8a2cec3358a8681030204079c2c3015b0144b954081863203cc17680ad0786445c33d82c31a0e35fc1f5831305be03c4211831704761f54286935d0a1e0ebc04085cf03d2061c1ec825483d3121439a8ab90e8e1cb405f83ec815b143c079856f06320b7c18987d5047607a407982db058603c421194df015a15542ce41e986320b6c0f482dd29be19ec1618d071afe0fac07982ed062e14349ae848d0102048428785cf075e1cd449c8ab90e8e594405f872c83d30fac079831905da0b0c4a4850d26ba020428785cf12d22b9c6348c3f18ce110c1cb40f381e60c4c16182bf0cf6341c0f485cf232503ce189831905b60bb416f82c301e2108c18b82bf0cf6445c3a987550eda1dc43b987931aba39049f395ff0e060fac6bf831d01e6142cb508260863b048c13089830a1e4cd42a786c516cd0c6e2a5852a86330b0c18c869082e705cc6268c1307f22d5a18cc2c30631039e18e80e720ea07348794319857e173ca588fa705e50c5e026831385861a4200bc01727ad0afe16186251ecd0a5eb9d8adc850725e4be48b5b2da50a060b18c4e83671f4c0d991ca84eb002c34841c39d7e070c15a8e6c83c3411c8a882b511ed077633a86ac8383138c45e41298252204c0e0416797262e0c56983a103b90296012868c8093124c7e387f1126500a615f81e0801b00a418c8029062e0b2c0068a3902ce029488a8029062e3f0c0068275227658044528805006a0e64aae935b02361c0c080804884eb00a418b82cb1cd2451451c4049a86e436a006c16700520c5c7e186290596091c05291151cd21c0c6bf88372e361a3c86d80490cd219e49b191272276184c24b9601113622949a387fb23be13c413a81010a2201ac0064275814a4454b45806d00b60c6c8904167805218a416580a5222a13943478679224d00a60529115218e00a4080811d206a09d400582c321ee436c0b3860709d244e42e7913484eb00a408e903502423f0c86380a5222a0a0c89d849704ea0144014811d206a029488a81211f860a0c89d84970502313c052911509d2173c89c4275814a445413a868f2d5e19e4a484283850239a489a861d0a2a35fcb8d8a4c850300a40908e690502341c25a909d14710a06014811d206a04847e18101218e0c4c89d91352d72127c8904029805202c481a4029852e3f0c86380290732029488a861b00820a0430e972b04ea436c97f883d268a4d1c14184b5004a28e2141c0a5222a144447584f10506434c890849308e10a0614b8fc3218e029488a8e692276125c14082af2d5e3d6c27284e9109e449c18691388503431c14b8fc32276029488a849700520e6434880fb05f659b418980a5222a44ec24b91352ce25abc59d849f108a02ec89087f900d903ee348851101f62872014c2971f86431c05290f7001635fc0408281206a00a489d42a9855223aa141c0a5222a13c427d912709ca477a0fdd1df26e207ea13ac2b32e56436a052c627289244d2014d0f704ea185414182af058659c488390db107a025c99f8029224212540524029a98e4e8c168829500510a0e30a82750506448424a831301490c86b45800721c10c6e0d690d2852f0c6c04740a580ba00cc2ad92ff0fc25314052822d107a1f346e99816850760e486d94c705a20c5c7e1828322760acc04b9671107a4cfc14b892b0cd2449c27d868f035a0142141ce69130a26cc9dd828326c24efc51c431b896e44d218cc2c92069003687b843d00ea00d424b960110be28e444d88a521a64d149a381e121b6090c74e809d23be15c427881ad224218cc02e84730a3200342a19627225d0c5eafb913484eb434c18b913500fe1ffc88a407f8c6a016c01995fd107a4c8413a883f121621143fc8615092e0f2c03f986102221f344824317855e020481a8313856e441a186c6790b02599c55d80210a5233ec2fa87972bc50c2e30e971d0cba0c4c3394303a7361b7ca6f42f7a6464eacbe984a685bb060c1c742d5a10e2d52167c4b50a210b1e3d987b90f7e05b2160cf290a723c8a155cc3b1bc50a9601d95108547189448e42698c3a21e4134865c84fb08ec26e975884e3167cc328c8884d31d3c39e8d58849719fc125850105be40da131c09f1ce2377c097960884c31b9c09182558cf602a4155410b8712042c17683c2843f04fc19a8bca83f700e4159960483cb3dbc82541c980723cf20c9c34d1821056e0ad96f9167d056e0a6973882af16b497d410b8f721ecc7fa821e81471e640e3869310f219d4265807d8c4a012413440538b5213b2024c677148100f6004807702ad00c617b80492292040402991ad00b600c401e93d923d200d403e91fb0c6a184c03f87f30ff64c844878eaf0cae0dbc39283c1073e475203ec031009245249ec91dd27da05ac86c810b0016475201ec48f006201248a493d923d2125c24991fb054647c2018c053235a01248a4803106ba47541ab91cd06c647f401e830b23f601f48f4935723ed01f6024914900620d5c8e68053235a) (q (ReplayFast.packedGroup 6 0x3c347488097073656cc9ff96092d56252c4a7844f2931024e005815c802757642cc8027000a004c0ae800b059a0abcaec8e711e1a377c75d8ef71c2e0104afe883d108a4cfc9a288651146048401280932bce3c1408780c91e11024e04b8e71013e3b743da83c9052a618c14c8f010bd20c24288826f09e213ec77f849111fd004e2cc8027073204bc002841f042e087420e80131e4e3b5c74882b100824bfc41e884510ca228c04995e71eee026c08780b52b663e348e095c10f3239940f685351a9d024e19d8ed70732027c77793b906e20f242f483088027004c08095d6802716640138399083e1f0c3db821708421f0420e80b7016a024c08295b30e4a4704ae386c90dee0c8c009801b10a244441558167013e39d4b1181c882cf107c20e8c3a820b0414210841d151504160908104816f0e64210841d016e470404d8367160d024e05a80930385058602d80350c2618d424b8820820b37646f18ddb0792027c20f84210e7502de7358838804f166401380b71ce2108420e93ff020a02dc0b084b5026105864cc816719b9041601380b72b6639c2013ce6b013e107c210841d049e009c41c8e3b1c36026c7098337016e385c1b3837116de33dc67a83e9009a33fa013c421083a04149c281050c3e009c002809f2b3e378c6ef82b7297e20f44229321114605840b3816f091e56a432e863d1bd65e1c1b88ddb2bce4ce46f985351b9d05beb5784e90e7e37e20b3c7490261058630d96652b2a37bc6fc81118cf2393a082d59f049e108420f80b71076009c0028e01281e211445187691bf203262e78130804f009c05bd4a90261009e7358093004e04c473580050e92186c02092ff107a4c8425a941d0cc656a431e80b709263bfc06495e726723d340b08e52816f027c30d8421083a5abc0888d3d1c9e256a049c24f056e3afa013c005049e108420f883b281e2114451861b0082009c72e9595091e04c46048cdd0d7656a4392958f0b9e3e4a013c005049e108420f883b012602dc09896af092639ac20e8105160e173c3de841f042e087420e919303e6009c16040c9813e18c431e80c92a6d04162638f111dfe3524ac9960d1c8d02de04f80050c36108c20e844f02de5782049c24f0842107c41d809f000a186c0208e6b087a085c10e841d06da0d9c0a495e7098e04c425a8093089e0444af08b2b016e05d405d81670b9e07ca049c24f19ba00141b395e7026212d4ad484c70c06108420f883b281e211440184232d5e124c04982ad020a025c04c8ec726523b2a082c0052d5e1c94a07884310f6211440180410c9a0314a61807b020a06fc1d8841f0842108c20e8963217e25ac5994093849e0db404994c3037e4cd219ad6630ebd0a962a58d76851f1f44813428b801e4f62133c0970549099621e805d0926116211cc4971d4d04ae29f812a843f408462e41d1843e07440e79082843f0fd494c412b8c2e04ac35f8d5a808f011c03393b6801f119431487030016099c007811b00161a3c33b86912e36057402986e7145a1f543e2420b8c5204fe165893c8273143c03540ef8c261afc3c285390dd643444a840538a1e03bc029926702720bb420e823900a61f6c2868115076e1624177813f0416300ca3782b8841704fc09c82ed083a08e402987db0a1a04541db8589023a0484177820b17962ff4a37821f28e6470c21c421f97ca301c07585cd15ba119c0309493167e233c11388632c1e53340cf81a105120f6c5ff420b8572471c0b5932704ca003c2f88489003e1a0c1a58a5a82730bbc31680530e9a0bb420e82390fb6143408a83b70b12047409c80811f2104e6177821e81df03bc029c053051e082c28682ed05de114409c8be115b62f5c5e487cd2b4e3984075891917b62174498826d2d822f3473c8bcb24f6130209cc2ed0a1a082c2288053051e1f7408e83352b4e247c48a8917119a4e64492835106a60d74a66835905162d2409c8c2c86bb1f745a5804d027231d4a288c2e86b30bbca6694d505120a2c1ac806116850d663ee811d02724db45a843538fba0bb459e8bed009a04e45fd8be707e6055c5f84351851e082c176850d08a2014c19a95a7123e23041a88bed017e5b445f84351851e082c176850d08a2014c19a95a7122a4e6448f88cd123224c43e68115047210741a88ae718be1cd4b609493299a506c60d8467051609b40c38e81185a594c9a74351851e082c176850d08a2014c19a95a7123e2304466811d0242199405f96d118da524c233947315710cd608e82ed17f231a419a8b550d6602fc48f88c12da231f2029c28f0416047428682ed05de0fb43288c7317f20cd402988be866b1f7402681391926514461c405388860fb405f805319160cd4a66886111825b44bf8433585120a2c9b68c38851f082c28682ed066a314434d835117d62b9462d80eb0f9a23ccbb38919123e207c4669493051e403c629435185de0e648b0433586fe01345a3420b98b2323c17782ed023a19945fb87dd0a1a2f7c6388c670d420d441a98335221604e40268c3720425fc43e385ad04150cd6177811d0a1a1994090835305da2fdc63880eb0d22319c63882392fe216bc2278a77191216fc4ee84f9066a5b521a9cc67215a173c8588691009a2d4c2d78c7a86a31a8408e8c6705de2f7c3ee80bf16a604e40268c371922534c3e384e70415) (ReplayFast.packedGroup 6 0xf429a812d0096099402d845f1eb9020e01e94728097606409687e6808700f402194731e8d010e22e8e03007a1394c0e88b5268e22a444d84592c023d7413d8f98807b00f47b680431c0612dc0908025025d010e0218f5d093e3e2a021c0431f32119c74b80330c2a123c2e58a3305fe4d1408089091d2a1c9400e4043896a3e2a01ec4811e8e00f47cc84b9094218747018f5d08b222ac45b972b30563b6a01ec4731c7a123c01e8e030946010c7ae8edb14664cecc15403d88ce3a5c01e8edb305622ec423967105623caa01ec4671d2e12047a3861b08e638f4247808102ce036403581bf00963c4c00683411a0600f4041448188e6543471e4477a71260aa239c4671d2e123c2e5803908e63d1caab849b0956380c7ae8f9914660bfc45788ab108e22dcb3880bd303911ce30d88c688cf14241648e3d059617342e48255009a119c6678da3017e2ee2233c4c504a9117e6a08eb688bb57dc7c5408b8972022a22cc5cd0b960174249846e8897142c012444780f60874a5081948063025c04c8030877b554c1de43f38e6e1bdc198894e859f048430e86792bc60b3c27e87d527160fcc49d877105e110fe3dd93912f0110e60268700886f225cb42424982f2092221ac207043910ae38997ae884710741758bf0883b1074575822f18f62f642118893123610ac63f8c7b0a1a58f434d8c6c88572bac1178c7b009a2d341fe97cf084f143463644238e6659cc63f804d1699108614a87710705107e3e4947c883b014c621441985d628e2209c50918d90dd62ec8374866b144416193cb10fd00160028334881b0014510427d800a09f2163c005058d092e002824a861b001418643f7800a3dea0f2c00503c909a6002826885470014151430b800a0c2a054c005015105b6002816c81470014051407d800a01f21fac00512e50fce0028868870b00141c243eb800a1d5a1f2c0050dd90f8e002859a87c3001443a43df800a11da0f1c00503c50f5e00289e683cf00140f343d3800a4c2a1e5c0050a090b7600282dc877f00149b243bd800a46921dcc005088d0ece0029208876300148f743a9800a28021cfc0050cf90e6e002922887230014964438f800a454a1c1c00525190dfe002868086fb00149654377800a1c621bac005141d0dbe0028bf286d7001452e4369800a29421b2c0050ea5035600280d486bf00144ed435d800a28a21acc005149107f600281fc86a700144ba4351800a4be219fc005265d0cee0029360866f0014bb5432f800a2e32191c0052fd10c76002980886130014bf742f1800a598a16dc005299d0506002814085830014a0f4063800a018a15ec005277d0ab60028958855700149b742a9800a4d8a14cc00526a10a5600287c4844b0014112426f800a298a131c00515d909464ca82f081ef001407b41338a7604ca124c69b28ae0af4464891511c65b7435a421d845a52920fccb8703f1085e118860483f32cec65a8830839354fc9ba8be8814b19ec04080a481d3001407441c391be1a2a0d6c091009105ee27d897c810f00142a5808682eb189412486c90dfe18343c887951fe905be36388d682cf0204a5b4161865e5742007c36b001e0da20aec075147104ce29c800c8263124cbb0406d800a1fb202fc0051499012609880b100da01247da950721f2017c815887709d2440c49e85cf00a104c60248fb52aae02c403680491f6a017c43b84b7025f014449e406d80923ed4058815d03ea40ac02f812121b9012602480b1205501260249105026643e424b8613087a04c485c8629005e02d403a805f1c92393449e90fd10ee026422b889b114a22749a29321268e1fec485810501360b4451c8edf21960b6c86b824323be13c40d690fb00ba0cfc03695b11e323a5427a87df0e1605ec0974133826242e402f91c6826304cc024910521f2125c127807500be057488184e92d5e04c41598b9121ae432c040934c82bb173c880405f800a012488282af059a0b2c81590b900be3ed4b388845114604cc87c960112a2602c43b91030cf20c3472790ff0a660032099c6272892440202fc12100bd041e05d8b468093088c87c8049059642e430d82cd063a0abc97f88451146001481590f9220212d44c787490fda00343b49102809326147da861d127a088c87c80b1020a21dc1688107055228e486584b5131e09ec3a490fb001a185c0244131889a3ed409990cb10be439c09c8130826742e41578101026640ac159934d21ad04ce15781010d22013406b41319f6a125c627412f845a1f3444d93452b623b3c0999454820f00147da813921f2002c13d825103f243ec494950b0926314a082c2f300a60bd2064c22903b620ac416881f101a041c0ca40b796a602e45ef409b801e51ba049c22d28a654d202ac5a90a2d004e002879910e90016064809300aa004c002809b308a470204dc105013602dc02a80132b66391c788853d0ea1041602a8f092b660154049809b2381015604d8054816f004cbcd8004813f36fcb22405580aa004c999800480ab56640028013083e108422e85f500a9026e00998450009024e1118004804f185415986a8802700142548130800b009c0028599025e576400980932bae057408082af059a027c04d8e36813f01d404f80050842107424b8161282a098a04dc09f02ba0abc080841f08421f0420e8f271dae))))) (q (q (q (ReplayFast.packedGroup 6 0x3d0c24a8de8809717342e5863108ea016402e93ef1bd1010e2e480431bd260fc0df85bb0f021a4a021c5f50b9a172c24a805d1e8611d431b88eb1d45000e0de8147008200f430b80030302231c29985390096010c7ba812b1eaa077ead1854b0bfa182c245847d110104ae24884931f1e097c6fd404b8b9e06f2001c0b1007a020c0a381bd0246381c00185390095000e001804b8b9e38d2001c5cd0b92172c2718003113622849a2934711a223e426784cd303e16d400385e51c5a1e0423a812b1c49000e27186170b9a172422d8003099e387445c878511f2012a0dec14728e602c401e81bd1e76185cc1b81811c6107060e98f16837b00f40589473028e06f479d8f511c62185c463849100da3e120ded4731e76020c01e80b10246051c718861700a206042998f711cbe1a44b8d879703cd051e020803d010602c471494731e66048c72b81471eca173c0208f62828f17243b484e90a72226c450934511a223e4c0f85b71ebe06fc0a38f4b08b260fc6f8414781da14e43b4889b11a2607c7af87811ec604ae34995a2824751cc0208083016200f42e4812b02463ccc29f812f1eca1da427481bc825f173c7b14123807a02c4041804128e604bc308812b0246051c29e81c0828f04bc308812b0246077c42188b93056051c76241df825604bc308812311f204b40e0c1411e7d051e78b87a51cf618a47b3412d8b92139cc0d412b825e3884714812b114207040b38e34825717243f485211c5a21ac40a89130a7e00fc0968e25106e38741a5812b1c2a38c40a381de825f04bc71c861d1a0e35fcb8d8677055238c2097c1fb025e095c7b441bd837a228212bc61d1a0e35fcb8d867705523d8a0fdc53f0a7a3d0c79f8f3b0c3a0c2c134873d1afe5c6c1cd412f825e185c0c0412f813204bc7a141bd839e60d2097c61d0b9a17243488d072e361e0433486770cc6135439282bd11723bf448983450bc5048e29f8180808319e404180b1007a341c097893d0c4e1a443c080411c723d0c07685cf1f1d03b62e4876909d214e444f4041810600f4058812f127a18a43138e590bea172c0208e211cf63cbc0768f37024637a4090938b0a2224ec2ec84ff0b1e03da091c039092a0bfc08080fa81db03b4c0f88d9108e043e3d28f1681db14bc2e78f3e808303b402085390a66173c7ba4041821e38940208e0a821f00ec0968e7f1e9e607c3f488a1021e173c7aa40ed861a03b47128e351c1614e4020c041025903b618686910f02172401d80ed025a3d543b484e9113d03b618686790a72010c7aa94090922163c07d80ed024603da097c083025d0606272981d271e56f20bdc49f0a9605ea041c2cb010504b624881c501eb214c5194083810602c407a812d02cf173c718412d810603d409685cf1e4104b6041803d01ea0094a39812d0f4a0504161883d03022344c0f934702cd06069a3853302cf173c7698f7130560c347b141418b9e3cea096c5cf1d1503d601280b1007a03d4a3982c3025a39ec7108039030104b615782c3001604b429c8167037a074cc188e2906926032096ce351d1e3d94272812c81eb009400a82af016200f4a398511001613ec27f84fd028238d47478f2501ea3cfc7aa87a5107a4d1422c8dfb03f653bc2488f8f059e3e020fdc53300863dd47c0813d0bae0b720a0c1fb0a7214bc79d8f370bae17640a082dc83f7002c1618025002a0abc0b381bd03a63884c188e25069253bc24884931c7238c41678dcc837b3c5c70e8e771df213a48f1416782ce3c5c70e8ec10c2e13a413341678b921e142dc88fb11f2211c45081671c161da473d416786921e9471f8e20825b00e40c0812d1eca3b540b38f2483033b147998f1702cf11dc478412d8ed214e444d95ad268e0d24c0e8f1a8107143c041803d01620b2c1778081020251cc0058121025a059c2e685cb0a1a08ec0c0986d0ad231ba0c0c6652f9212fc3a3416781620404040812d00da173c2f697d9129214343228b16825b173477e8f031d7a39cc70c84e503f5020e04180f38a1e51ca041c2cb05de0abc005850f007a02c4080808101e604b40908082825b3af47398e191df23c2c04b86190692074c4cd4083820202c401e8167010604b46f48dff142a37520b3c67910aa1994bd883310fa61434210412d807a172c0de808314ce3a4c0988f42810706f401e85cd025a0d0c12b88450106228c7aa8e250ed23cba096c5cd025903ce01e85cd0b9603cc73d8e730c2e04842878dd500da3a4c39585c3025b020c73f40f3816200f42e6850f00da048471980f31e1e3bf46f084970a1a3142079c6190686097441e8845107e4d14451890b00da04042e6808301e604b47978f5912a214cc1868f4e825b1164b5c8f4281e737a46ff88cb1bd9020e27d864515d101fe2b487d90601012e2e484e30b69010e29c853f1cc500f601e80b11c7900f603f85cd007a11740218f6d0096020c7ae8e03092611646c493450a1a226c07d966b05963a5a041c78d265213ec00c80ab015e3e5c6c483750301012e0258e970086082c7b6404b809601fe0418f468097012c76d84e91f2a173c079404b812e0acc11f80431eda117470180831e8e13a430d8f95061a3df4025807f1eba116406cc8af108e096203fc45d1c0600f46a0932909f63adc00c8f9700fe3e62025c43d00863db422e8e03005e) (ReplayFast.packedGroup 6 0x2c00a87d50f2203543068ff5066900be0888000800700bc0018001091e6112017c003091e004c00081411e7e00bc7a1861f11d63a8c0898f3309ce00f445d88b5100a22a401a8f2f0c7a5ecc32e8e7b049600e408f41138002123c00a861f0cf203b4af1874312ae1e4417840a58c7e5eba017cf3b02823cfc001848f0026000431280a51bd200bc24a8f2f01ee3ccc273981d117622e440288f9022655f408fcec52a1e3c5a089c5c90f0207042dd40f789f61d8c51b8374814b09ac00140438f320c42001c0130006010c05280f7009a095207bce510b9a1424287811301ee2eaa089c5cd01ee29fc05e80251675043e2858310815717040d8823703dd029600180431ca2004c00085cd0b92172c055810f1e7e073c5d08ba7134e2e7c28684e71e66135c31295e30f2a1dc4052410f8086050207bc1cd1e2d02ae02181410156010c79f8003002617342e4823703de06c46c984fb1b1a139c79940ab800600042e685c9009a08dc0f7821b03620afc6c940438006010a022d81d26e22c8a021c0450952397c25484ab0936004c05580f71ea2004c02188af108e3e140418f2081ef11942548e8a81571194255849b000218ac2318dff1baa37b451988af108e3794041c2b7068e5752022d845000100f6273981c8007004c001803d000201140a040598c3e4892001c0130006000401e804500b2043c01c80590002189401e80451e7e020c79984fb2652578c51b808b802201340b84083855e139cc0e88bb100a0ca478b4059800200f402285cd11ca39ec02c8cc30a1a03ea001c001002600f4022800280b30adc78b40458936118201ec001007a5114797403d800200f4041861f008a03dc79986792bc6393c3c88795002a0bc47449833014213f406a40458b9a172c021846f1bd20164022808a8107020c01e8f43146622bc42380010c4a03dc79980ab1bd224f41579671021f0b2c73d40f7800222ac45b88af108e17342e48099303a60ac26a84e71d8a17843348f3f058a57ec0e38e7b1e2e3b8c1578160815719e402280010c4a172caf18e4f0f221e5479f80151e2e074c0528113023e01341fb40a58a22013427e83771749020e01e8f43146622ac45b800101063ccc0528121004a0902052c03d1e8628cc45588b701063ccc25e80010c4a19e41f0868f0896009426d84df0cde4cd2041c001303a60ac2738ec51e7e18943cc80a4807b51140004013800202ac7038013288a3882009ce310156381c0008625002600f404187990f221e5471a80150a5a38b4a7086c72b461534712840d052a0bc471c849105025c6a041c3e1000100f600083e10026000431280ab1c0e1e643c887951c6a0054271852d1c5238b433c8e8929c20ddc35384df009a4cd2009c0010c4a02ac703801329c21b1c2a680830f321e443ca803d1c6a0a5400a84e30d4638a43b183190bb203da041c0ab1c0e0004a7083392be21d343b5403d802602ac703800129c2152c71285c90f021e640268e35307e16d46e6803d11e9004e00086250156381c2e685c90b9638b4009810f11364d149a388d10a36248c28e85e90bce1aec70a8009099a09341ad8e052b8211d471498330e0a1d143b983531c49004e00086250156381c2e580131c5219e404181230f221e54050801509fa2e241bb80d5052a05b46a988513066191c1b08e151c1e0dc470c412380021894af140138002138c0098e34821f00040558e0713ae382cc1888e481db19e415188548157000471880ab1c7203a625a80af86721d2415140ab9c62059c71a80ab1c4a02bc710853b00bd02be00084a9308902ae71881671c6a000424f80ab0a6214ec7168e210d8e152c9f994ae815702ac6e68e31093e059c71a8001015e611471040af892e03a2055ce3102ce38d400085cb1b86388429d80ab117a226c46898191c5a152c6d340ab8002370c710849f09c638a43bb84fb015602bc1ba40e98b9a362c6c884e309f638a2041c0130001017e248805d81ea58aa025c6770555010e2e685cb302901060f580e8807b4d1422c40358b9a172c5554003893e3cea000c03d0162020c001848f0086010430b804b000200ec46393fd1ebe19e48eb868f1ef218a40288e87093e3d3c3198a33268a15da000c48f0b9a172c716853327fa607c000803511a6373445484a308de3892025c03d0162000c02180410096185c2e5850f00d6386471884b5093e12dc71c8e2514ce3732025c0830006012c33c868f00a220dc28487630ace17641d9404b807a010c02086170006123c463803b01061a443c080ed1eca3c6c02581c51136229499f88470f4a3a0c314868f1ece19a476682b51a2201341e48b3b1dce0734c16404b810600f4001804300821a4441b853f1cae3d8ca0493fb0ad61534a8d801d07220242021c0030952189c0018083008624f47b140438956126c2478f510c4e118c2e685cb008628cc237805d1bfd010e45588b7305602b476940419e76000c01e85cb096a127c25b8f431e5e37a43088a671dfa143c1964003a8e6000c0de803d010601040a380b11c42048c72885cf1e7e139cc0e88bb117222d442387e911f222a400a80431e6e14bcc0f4043821e077c79785cd0b96010c519846d1e8618c4330404383be3cbc79f80430096017a087c629021e39ea02fc13d0a52077c797860d0ef219d4a36805f307e)) (q (ReplayFast.packedGroup 6 0x43a427480ed216e43d409393a91f65049e090811f011d044608f80b1205203b409190f321d213a408890e9216e124cb574123823e51ca076c0ed216d047e0589029023e009404090d5012e040415780f71f66267c85b90f301ce07d40608b49100613a442290e92ce212ac87a411f81ee123c85b80b1205243cc51c84a900c643a486a84e905665aba08cc0e703ea2d22089c2cd1471011e24b84911f66011c8754111a87e3eca07bd5f721e103d63ca829481db0acc03190d4818b0c94380872901220032061c63d129902be57a83ad1899029e0c793fe814b05e4b6f40a382f208b403d828c8117069c0044087824224e2041c29d05f5019eb378a3880c70b0c040825280bf053c0a98b7480bb0be4025c47b2795010e165824701460462018c1010062031201ecc0318ba0fec61e4035a00e496c801402f871a191c142801b066d004e1dd82790dcd000600086668017000409340098002083a003c0010fdd000e00a8961000617ec31d867302221e4414a400392c2187ca0e804b0c19000605880030016001c2e7803d0026000472f85353032017c4698f851152116401a8df71d5a12e40524001800200bc00385d30012173c7b8403d800200bc27d80070b0e17442e984c903fa0dac1a9885b0085004e00385cf1ea100262c08ca307c9001e0058009000e397a004c0071f02001c000802f0cf20444ab6803d0006004c27481cf1759001e01e802f0026000c01d80010b920174274800700c6073c2db88f9114222f422a848f01ee00247ac4063805e002c72a8045893e03da003c013000613a4017800b000201140038e67096a00263a480ec800f004c00184e900761eb43d485cd0b9208140ff8209041a172c0e785b711ea23ec47c933f268a206440288a108b200d44eb959508aa17842ef8475000e0024a6180c302be0564086880b100e202440f939910fa2164a9a82d906560cf41e7829b0575017601e802f0016000c731805d096e018c7aa805f1f1e00541674063896e175c017800109f6019c8a5939714260dac18e8db50ee21bf202ec00b1cc600f40178003000237ec0318e8f00ba05bc7ba981911a61fa445488a108b225447aa8f8f094203da02ecdfb0016398c01e802f00063c2c0898f8f092e254402e8b011eaa029c75840638016398c001861b0106018cb128f0a8107002c731803d005e000c41e934511a21164c0c8f5502f63dd2031c06329523e3a031c00b1cc6004c0418f24807b000c01e853b1f0214d47ba80631eaa021c7c78491146622bc423800b089a004c0458e8f01066142045c02f0002189409f4087800600f429d81131f0100f60058003002600047318e5f09d214b472d80631caa0114733803d11ea4d1422c80351ba2505c721406382f600ba022c0030c26004c01d849101ea115a01ec0010016000c731801309d2397c22685c906721e042dd808b30a100be01e802f0016004c001803b000217240228f651cae3d8c0e7853b0b6e23e445088bd08aa3da424780ae808b00f40178013000600ec000981d11724d1c47c889b008a018c22a848f015e000c00981810c26002c7c7812d1ccd018e2ec8013007a00bcc0e93471136002c001800100c6398c2968e5b0226399c3099601118e37442478491010e3952089c0e90001018e01e802f000600042e4853b0a6a3dd40898f8f0672018c02697a7175d044e2ec803d005e000c00086132c023b446fd848f09223d54043c54b28d2140c04340638bae187c19c84b50e921dc419140458016000c0098f811cbe14ec096403d8016000c00985cf007a397c7b184e5303a22e43f480451ee214d4c0c40458026000c272981d268e226c2e785bf0ba2160c03180451f09018e2c185850b9e002c72f85d10ba6000c30996011da237dc247849100c63d441f589ab02250116000861f2ef60fd201ec5cf0026000c01d8001007a3d8c2728045055e500a01ec1bf007a171a089c5830aae174414a408b8016004c0e681d31cc500f63cc8000805f000c00984e509d23d92005c00b0006004c00085cd0b92172c017848f0a12143c0458da11b462afc2b3811328ca5404b1c8091175642fc1928363017200f2089c5cd1b3e17246d18b2d00021b5c3d482050b7e17046d2809102262eaa045c0030026000427284e900863d92017c00b0006004c01784e509d204bc7b2402f80021b5c3d485c9040a00bc6c58d8d164e022c2e085bf01222e7c0898d8e811700bc2e68d890a1a2af42e48d8d0016000c009800128ca54040488b9f064a0d841b180b9279642fc01ed7c51ced00be0058149000217342e5803d011614345968da1023e5194a8095c101220d849e5939b217e30fc0178d4c823f17342868d9f165a000436b87a9040a17042df8bab1b4a014c2ac8c3e81172b9c0a4803d00021b5c3d4820503fe082410684471582022c2e085bf012229f4563811386c215649e58c3e8117172c561800b0292000410487a328ca5704a80809106c24e6c9e58aad187e0e8404f403d8b9a17240ff8209041a368c598850d088e2b12017c3a11df1002e000867902221894017800b0d8e4fecace858d0b1e00541bb84fd2e96022cbbd400b800200bc01e800b08960902088c6250f2a1a2a005c001005e00f427e800a814300541bb403d8cf21894050868a801719e4000862500061134286984d0482) (q (ReplayFast.packedGroup 6 0x50604f850f009a2d54625814107fa2f84012809e82fb14246394141989601345aa822b013e323c3e88431112a143c54e81a50b5e31f204fcc4b191e1f440be804d16aa08ac04f8431112a20bc634814118fa167c2df8c8b03ae053c5794141813e05f40268b5518b631f42d7844f28e649d204fc17d009a2d543ea8c5b18960ff41f38be118721dcc63481410f36611463e809f0d960b34b6a414182fa01345aa8c690b3e16fc63e8c8b0346027c3658af3032a504cbc9409f98fa05f40268b5518960f9c61c83f918220ff45f0822b191e1f44175819315e62fe4147814f0d3a22340a0809f2732081c16b417d98b6323c6258c9303022bcc0d583ff217a2f8463481ad0b82322c0be8a9d05d62fe4286837318e506b60d78af318b6323c625985502fa2a720d5cc4b15e608bc6498c8f033e324c63485ad18f9069e2d6819f8f4e5a1a0caca9d1bfa4aba0a0c2eb17f22244439889503260bbc625841515e60a249f594192f96067c17e8c2506f605dc0a0419385de0e6477589492e8a061638f871b08d506066498c4b16aa323c0c28af3030251c4a7d8892830b324c5aa850f191e312c54e937518d106065aa8c4b1926323c200822f088616cc3d3948282fb01343e88101011e01eca738c2502f60e6492f817d05f60604afc816b04da2fe434e8898830301341168c39217a168c7fd8891112a173c40f880f032a04240a480b503e905f6116820702f20874642880d218a224c85e946082f701ecc358207012505c65788a9b00f631620b7d80f180503de5f880e301ee4f220b6d471080253cc2ff416b835e0c3c4aa4167aed25d1438f846a82c315b4023415fb08a18bcbcd815e824f1ffc093415f869a0db4602415d8176570a0acc31d194904f658b856f02331f6451840efaed225c2073d0c50de1037609090ee813b17b49ef9845162e1dac3ec8308807f00fc06e809d27a6000204ec03f08ca044c10592430292046201fc11300b6414c0af8159055e00fc105815c807f41d483c906b20a641bc4b4803f0002027481c95290c525ed4a648fa12a9e41dc192906901de418a04ec671013a14e44eb889b11424d1c48984d30ae615c4838813d14e614a483186930f02231201fd5f720d641e44b4937f114a211c01f89fb207100fe7d0906b20ea41bc829907912d24dfc44d93470ae641c404e867109a213c42698571268a00fc29c8617048618a4073869310f25ca4bc5831b0552292c83690770c6609946b695ae81cf41ac83c89690f024dfc45088f9029241d429c80e70b7905660af82af2806189449e896902b240e4472811882bf11940aed03902b30ac483441478f96611cc3241458f8e437c3c4414185a6002209fc8f703c20ac415b905e8267300c2f796a5009104c61b68a450bda064a097c64303b903d63c880f481530d44a1c80a92bfe0b7c770822480df01bc17d412d81225a9c000412b8ada0072089c5cf00b503ee143809080cb1a4438b837d031d016e02d8fed0242016c7f680650a1250fa032c0470a21000e00195a90dde442202dc05b00ea044a02dc05b24ca01d4839815d00ca0094111812a80cb016c932845311d646c4032812d22d2088c923861b10ae20f49a2827b24a6124c0988eab08e1016e02d80658596057202dc12700ea28e4923849722d2016c8d882af008e59c49ea883d268a229c92c8d4124a65ae47558ece80b701d4097805b1472019405882af20e6049c92384e527a9016e02d9247008e18ba02dc133025e0b2c164907300b6184c272968b0202011c07d4133891e125c3179246825f4964097805b04da114c49e82cb055e011c8b4971902020cd2097c495092e494c3c69246825b01d449a4127808e51ca032c065091e3fb4093924682573fb4923812b091e049a095d247016a114c09588b309ca020492c804725b619e4af19213009a4facb859238825728e4095861b059645a2095ca39055e3fb40808320824f114c249849724a6489493241238e4605f4153411fa73e08dcc2d93a103d90446b0a81ac81ef4f0410e40eda01a07ba053c0a71dd5034e0a297028187495c1e24047808e143c0d5850f00cf009412940478a1e009451c850f004a014400a82551afe036c3ea868f2e36193c056806b02360a2c189838505f658e4ac49403057208d414b80488087287cb3a403b8ac215740c28988805354ac9bc835f14e61a143d78eec800300048748627289243c2000c001005243c4018c4b500d900a6058902901ee4dac7d9800121ea125c01490ed09ca58044528805007642dc16580430e06435487382b5198200c400e85cf0bd900ee07b8fb3016240a401490ed09ca58044528847049e03b4b3840298c2602c481480f71f66000433c8e4f005225444528847041642dc07686a880530004226830d1319000608f90e9022202c407b862905963ecc00090f502d6019c25a898f01860efc87580e703ea297c2498ba280030444314813f21da03dc7d980b12052047c874803b21e613a4722804730162294402800100524322000c0993016229440281cb11364d1c9908613007613a431a805b0472407475782731b92034c3e6810302ee1c3434e80010aea19b4269402980524354a8790e6823f1194088c11121d6049c31e90f3016240a409190e909d203b408f90b71e6204cca2d90f0824f43cc05890290246) (ReplayFast.packedGroup 6 0x319c0158029037e012c06b809d153602dc11e89dd1912068c38781d901ca20b4638880d0a12042462c866500ea51cc51e409d837e00a454d804b016e2f7c11e822924c2303c6338c7b080600ac0aa81db105a203404e8c5900d701ac578409d80522a6c28494f118e101ae0a7806a809700a40254073981e05340df80c4805300a40298c48805331ec5788029013e02740268c9100e6303c1e68c6680e701cc6118029013e02740268c910db61094bea823b15e208bc00a80af186e5c9c0d7830f0f621eec3be83db1912319c4c0892d17be320c4b683d8815f00a404f809d009a324436d8af1084a5f54117876707d23614052c02b18cd01ce014809f013a013464886db15e21094bea822f00e502765788029013e1f3c21297d516a6070c0a787d518ce00ac1008307085e2f7c6078c37050e1dcc14a818518460f0c05797a4805300a4212850f014a15a4090809c81db06840b6409d990631ec62c8af10a1a173c6388c6708d200ac227809d231a191480892a50322235488e409da4aa560492440298fb231ec212850f014a08ecbac850d18b204846338c71013a113caf5805b231a00a4322929f190503460718bf6814b143c0528c830e2a10943ec850d0ad2034432084f3071e09d2068c3bb04761f6417280290bb902961cc8af102f20294068889111d2207c07696452916308c1da8c0f02a631ea076c0ed0a1e3162076c4690a1a31c2052caf102f2034446e88e9045e10cc3cf87cb1922143c0268c5918ce31ec5a9802b089e053c0528541036a3222068caf1045e225c41284330f9632440268c7b0b2a2d4a064c7110c1617d42fe926b055a0ea401297b0818f1f641f08758817b17b404f40b9874a2702057c6d70147044c3cd40939a860bea035c0b900f6032201ac2290176107a015c06b009a01ac2cf80c7033a064c01585ad189a2bd454f81b1046e005405193c518ba023c227807b2af60de404f85d70ad2321c05e817919220be404986ab01fa2c6c1d3817d044a304c01a85970306136480640a3846e3244051856d30d9028e626809f015e14240ad402b8326067403580c70b3e2bac6218a950056027c832837918a631ec10b8412805731fc11b986d0ada314c2b48c770fb2310c3e58a9515d606c400a80a329ce31b460f8c7b02f603dc1cc83a70d5603f4604817d044a05fc2cb818309b200ac07680d105f5064e0ce806b0b3e064c9e5419d833a31fc2d08c8c833b16b42d38c7883270704426415b842e31d2063c053018e056c0c985ad18f62bac6219065045e181421341938a1e087a0adc59f00d6056c63f85a1191a06c4c2a8690818f167c029806b0466031c04f850f30da15a4286815b18fe32446268c5d190e31d43e8844f08d21a6c24c88b112321aba0adc06b0466167c286986d0ad2143c2d68423038e31ea063c0530e4a031c2d6842318f62bac62190650d3a375a063c05319222bd41cb8c4c80d701ac6e38b4d0b6631fa035c06b0b5e167c063815b033a31ec3ba850d032615a421181c798a631b45758c7701d609220c9c0530a1a064c61e97d90bee31420c9c09f0ca21acc49088971886027c14783970966064c570419d82b6014c286806b0b5e310c63d8bd918da08ac1fe97ce82b7067411e806b0b5e031c3ea8a9518a602ec0e38f9f011e2bac0ad809100f63e6c06b847b2719071e63d8c53152a027c33297f1011e2bac03d84791f5a2fc417480d6833b167c03585af0b52031c63c8771152a314c62180bb033a027c1bc8aea833b310c63d8c5315d601ec0b48399074e416c6048717166a2d6c31c86b6818f16bc2878aeb0826011c2b6809f152a089c0728c7b0f9a1a6c2a4802517b101ae2cf8b4d0b422d440358acd018e2cfc0ce85090a1e5b845a58a75168a2d4c1d38216833b031c0488acd02b61dc45a687d5168e113ca1f819d1c4e1dd4286856928e62d2c18496cb169d0676a398fb6818f1bdc262406b969a16845a887d50b3e027c0ce8b47159a01ac25497592c72071a035c09f018e01aa0dac6d7098901ae56687d52eb258e40358b45075a016a063c0c70ee2159c26286f3036a14241aa40c7959a027c5a68b3f02b602441d586e100020f14b1c850f0ace29d45a980c7169d06765668b4d091e072c53a8e2716a6027c3e688bf06f2261c0ce8b451682350c59f41cb813e123c5a9872d00a60e5c5a241c78a122d4c5a28a75011a2d2a0e2c9490786016a0e1caf118922d4cb998c90838354340268274837b1e2421b8946837329cc007402f8f6600ba0d6c1c30d210016389800483570e7c2c941978952011a094c50f2f61025604a8128822f045c17d4195802a103a06ac0d507c5060661383ca82fb0f5c1374141937e107205fc31d306502f654f8c750146321a04fcc7d15e631a40a08be1017a316c0be8b55017e027c2d784ef11862044029819482fb050403040bd98d205045f0809f03022fe4647819719260bb454e80bd15e608b4420817c832f027c0a0823d032e1dc42df89dd0a12159c41b81b8832f027c634818117f2323c1768a9d009a2d54645817d0d36039402a879d0d3106060c0850f1539060608082d105ea050604f82ef0095027e634809f18960504579822f191e324c0d38c7c813f050404f8c4b15e608bc6478c930fa242f41fd8c110a1231cc30295671292247c0cb897f1915)))) (q (q (ReplayFast.packedGroup 6 0x58c157809300ea492c25d9671133a20f408093450137173c288896909e213ec7679240812748cc166906b000207341659167068e0b0c8e9809702c60abc926895d06da23f44ce88431226173c92481f514be4f2c3c28b7f16ea2dcc20885e2811700e4a8780838b9e492203ac003130a00340748163147101ce091800080df1dec9ef406b801a4f2a01dcc530012310c08a84230c9a1ac448f88cd18da5ec4211803b01d6515c63b403b8fb21c542b4803b04fa0a5202fc1f701e900966d9868314b614fc29e957f0d06372c52d400f8256011a006c00f08f6017c0268025001e470c41b811b00d60f141e0823d28e600340488c17109e0bd4262831680d700940078511238601ac02880ad07621a3c38b86790d8501ae02f804d001e046c048802528e6035c04787d50e8217640f4806b004a003c08d805f009a04ca035c5691afe470c55c82f505ee5a84054400d81ae023c00697f10baa3eb202fc691088200960cb8138801f143c220800e802700245f48b3d08a25472007c50f00a6020417982d101e201ac3738061001e004cb4a823b044a1a4441b833f0f261e640618a2d02160d94012842328e6220438a914e8027003c040805300d61b9c17980130c8e0e3c43c400f8102014c03586e705e6003c1e1827904ee216c2878053001e199402f83250136445c080806f00e63c7a037c50f00a6020403586e700c2017c0078665078601bc11d8387071207e45238af916d203d43ea84c50ca2078c85f811d032a1d1a039c50f00a601ac00783c305e603c411d856f1d02175c0be406f81025f2c348400f80d601bc9b9806b00de020402986e700be0ed403082f305a2108c6bf87b10f72005414283591102189c0079441137d01be1dc836880bf0204029806b0dce0eec1c4805f01ea26c202fc50f0102014c179806b00265ebc37383bb07120f141d8806f0a1e014c04d808100d61b9c1dd838100c20c1402482b905e6004cbd783c505a2005488b83650cee0d7431381410746007c586805f084501be030809080d7143cbd887bf00a61a441be825b050e46741e2404b80965ebc31f93cb066a0bea025d3cb002a0bec17c86870d12472c3c881b28053020c9d540258436084414c8143001d00366298a9500f62baa005d129026d00260128af118f6002c61181770012303c1ce8029153608b40a98b5d013e319c46d816118b1002e0128c7b0012303c3718af102a600a454d822d0016003462487cb2aaa0e9c448886f069e0bf4025809f078a5c549cd8c82809700a463d8af1004a0024607800d189201ac5a995551122207c1d38153009615b40b8819880d70e9c37185b10891012e3ec8af1004a0024607800d189255544478925001631ec37195750db209c2006c00d076e4f2a006c02900122bc463d8c0f02a6009437187810e020034b018a9b045a027c3e397151906002c94b806b2001002e0128009181e1e0420383ef07f610145a98c3718922f7c0d793cb054206b2004c00b001200a4049400b8016027c00480291f3e0bea005cc23004a2bc463d87c70db65cfc38683a516a61cbc037892f11de3222004c02515e231ec0258b530012002c6118073013e1b6c386806f074a32240528765028901ce578800b184605dc004804b16a65ff4624918d004a2bc40148a9b045a2504448881f0f96456cb228171029215b4284985b18ce31c408f96c71911002e004802500522a6c6a18c490f96002c61b8767014a01cc1cc97d50e2e01d436b81bc80eb1f64014875903761d6c12f81710b9e3ff2039c0250ece350c62487cb00522a6c578822d18f6250444789250f12033c36b809f076a1c5c3ec875903761d6c12f81711fc9002e6a1804b16a600a4039400980962d4c0128029001231241f48c37001601ce0b582f8801700240258b530016027c0b08af1184600240128c490f9600a454d94e718b1002e611802518921f2c0148a9b15e208b463d87250db601bc0e280b9191205c449680728013012c5a9802500522a6c578822d18f65ff404f800b186e105c03a8d43184605dc1d2870d2e2e24dc17480d1001101d60258b532ffa027c0d48c8900ea01be012802915362bc41168c7b16ba0524c2d400b95e231ec0258b532ffa027c01286db0f8e1094157832500522a6c11689f313de0f1c174843b08162fdc61188870836038c5ae8177074a1c3400580b902920544b8b807730b624dc3f2808b1911012e0258af118f600940148c4900de30dc0b681a31912597417c406f804a2bc463d80ed189101ae2b38170804b01ac6248c91009a2d4c5788025181e0fe408840259922027437b806b189201345a98af118f600a454d84c5191216940d1806f00fe320c0bc851311da33945ef8025019205c40478523202a02be2e7901680df324404e86f700d600a4037409d80d600a404e847b05f5027603597d500b62bc40148c7b00d63124648804d16a65f5404f87cf029e37147b0817100e7159c641406b992201345a9804b813a027c0258bdf00522a6c63d806b07e2100c20493cb186e303c64883991a86308c5788c6702ee053c807802b1036207443888292cbe5b640ea406b98f601ac5788c91013a027c039973f00eb350c611406b98f606fc0148a9b009602dc5ef8c67005601d40358c590ace2bc4641814f02f26124a3f406b805600a40358a9a80eb) (q (ReplayFast.packedGroup 6 0x540f240998002045a04bc0010199024e0008882803b000400e408f80023f3a045c0012101021e00a8966810700543514081802a036a03fc001150d01f60008a9280f300045444073800229d2038c001151d01b60008a8c80cf000454a4065800229aa031c001153d01860008a9880bb5ccc630402f805e01fa02cc6252a721a8c07a405780020bea022c23703621704022952f03e101160f981f127c611fc0b2402f80ea1daa00fc00100ba0b0c0b1800105d20b84171802f011e007a017c163005b0004288401f801a005400f9313005a578c1ee84c50faa0d9c4f182db27d625c413c8cba805b00342f886270c4a1a241b68367005a0e2ca4b402d82c6003401685ed162e0164bec8c3d189e346c1e98012805b175c2ec81e3044a4db401781aa803f00240b1800d002a01c43248b1f2646039c0c380ef0e42015c313862506da01841d18063008a007c5488c4f020e00b2031cc3b008b403402280b280c30db400a856100b230ec80680b309b21e0a02bc721001a4e6c0c396a30606175c3ec85db0ac24b6402b80d31875015e00695f100b1014e00680010092058c19a401f8066007c02b876b05ed0126000800d04a500ce019800d247900ce94a85cf01624a6402992770066012484181d103ea13a45a440538ffe065c317819700660e64c2281308067014c1cc93d30002019c05891772f3649dc30d843d1ffe00cc11f908300c21aa442288a3252a018c00f8045250e139404c89f92b7a01e43f585cf024a4a64af682a51455018ebcd92772d5e00ac94c85cf252901860068063027d016652280bc80a757dc94a405180e63182027c2d5159900ee05d94f080631f540514017802a1e443ca82f1002d00b6834907b20fa4214c09903a804f003451c402580020be2001c3990bda3baa000c00300020412001c00d00a6009400196d32f921c5c0138283018e3822013c00d0a1e014cbe4815f0fb21434b6986452e5a2b9c01880010242193401f85cf01d250ec630852701fe06340048c3f18be2fb463187d10e39000e01282af0062003411d850f00a6143401381290cca088c4cc87d9005a4ffc01d85cf01d21cf419d856920b6000c2278081209e1dcc2148cbb137e0d5c01583268077143c0138665047601b4c36402d8a1e009c332850d0fb204a438b802d0842413a016c50f004e1994286811d001a00c411180510fb204a48f3803f2e5a0004074943b0a4e173c3928601004a014c040904f136e22143c0802d059600ec81e844f00564afc95886bd026900fe0118664804f049c0128031001a047411d850f00a61434090803f2faa3bac4a48645162e173c02b80270ec628dc7ab949f044a07cc715801f030e30ec02784c480af194404f403f804a00c40068001023a143c029850d02421f643b580590b9e018404080650e2e04f48f99723007e0dfc07a86f5009a01f43c8812f01220d541ea82cb00ad01969ff905b00ca01f600a83f280cb1dac88480c707c21ee434a865880c30484286850f001a00c43ec876b00b2014c32286f9090a4ffc027867280b32c5c9ef8308804b0094018800d0002143c029850d15ce30fc0049883112a224c466891b18be2fb4c3486b118c6016c2b484428063143c627805300020bcc029850f0a1a00340128031237a0b2cbec8717007e013402c403fa09e031a018c23b2fb246f4c36806d1c110096079800d023a00c2011ce090e2e01d4abb400387060e7c26f81890581000611d8121023a03c428780030002009417580530a1a003451c85d702fa15bc1228949010200fa001c12101061ffc16884230fb208ec07880250ad209bc2e780010046047409082eb0a1e014c286800d010235fc8e18065085a00fc03e8659237900060908083001a173c029850f023a0bac5ea80030ffe1a448e180012ca2063c5e84003823a0484175802505a2008c2878003001a09046bf8a3900fa61141f6802717a9009617587bf06fa1a9417587e3010e173c090811d0a1e5ec417582d100a6143403081411a96022c0068423004a5f6452f408b85a20bac0a0823b01e226a4211832f004a02ac1d7406185d61a4403080fa810f0484041c00d083101660048c3d168e2b9462883af045e1a6cb43951d2e1641348de8167127d0146c29805900fd00e657a83fb15b900c602d85cf0001009e82285cf0e8d004e009816300020c4417d802b2cda07a483a4013800225a4009861d23ae23ac19a401392d2000428884fb09e2082c0318031004e00ac83a925524d247648b58fef01b23b3a000c9690a1e020401f80390002004c1758bd2802714342878969293e00e40008053010254049b68013001230f4b8586d28073143c33c804509f6396432087d50d1500060188969010e292c82e8a8523ae13a40004031824225a433c808f02c612dc028868e804f00ac9244001859a41ac165916700720b0c8e980972466058c15795f71fce009c41e8845268a200c0458001249600c40608101013500c691981d301050006166906b24660abc16191d30596459c0138845100600e404b80010182074c0189248800301d492682cd20d648cc0b182c323a60b2c8b38027108a200c04580011086244c08085cf0a2249244b484fd09fe17642eb983d05320b7492240278f4a009c92680752495000600095f71fce0b3483582c323a6025c91982cb22ce) (ReplayFast.packedGroup 6 0xc117800900ce00940059461111e2494008806d02ae01f2008c0632cba01f4a55806080170004001800b004a00dc03f806307f60044047400b804a0054001800100c601cc117803700fe019c0b6800b0342007200bc025006e005c03f800100c60054001809f075a08bc004976f111e249400f807d005624049bb806d00230044002401f8006018c039973300cd0076030965d00d9005e02c801d00ae027c004801500060de40008c5d045e313c0158017033e4d4c008803c803b002400a809f00060de4000801f003a313a00fc0150002000c04f8009003e02342848c74803f0054001809f003e00249ba805c803f00241bc8b47011a14245a5401b861e20d410c83da802b01ac02480010006006c110803915ea00240328ae726ea005200dc06504622bd40048ae7003300ac0cf4015959a0044012400f912a203c448881f046200640bd81910296054408681090076007a005d471112a222c41784010b621d940a381d70a6e5452001c00b00ae0004626800f0036000c6238027008e0092001cc3f1886000462680030016002436d87870029009e3928005078a3bac36e84392e3d006e0008c4d00ae000c0048071168a30fc01a81c918525974623876500660052007c02b187d000e00180011899000e3c0800300161c94332801a8017003c0058021804e006a00fc0df10010066116843530b100562848c40801f003c04f40138a123172008c237035e2554a9e816b053a0c543dd80112aa60b9c3399496802303e40548832800b00140358c00800b004400487d100f20014212800102e65a12008c895101e01e400280110002004c5c08d270062142469640138022224c48d8009000a004c2228014802700240098078802b14245bc4005802214240008005163200546964005800a01e411880191a5634840d38d288033001403c8291001100166038001000a2c6400ac0011a6a004403c808d042e30441cc83a10ada008c67f4005884a015c1f48bff046e004400a87d90ada00141cc8019001100160d782a100de5bd4b449551000a1ab48f381b70156060200cc21700f1005603c823100121a6cad08079182208c4212925f10925bdc4208787016a54045894013a6ea3012008c001000500363e888931236559a000c0130022173c2df85d3009a003400f879900d60004ac4800f00825f244a490650116013c016815c8027003400885d30b9e004c9e58015003216fc010802d109e003c832805a805b29cc9cd832f0526148a010c0110026005400c85bf004206e442740218022173c9e5800f15a2016a00cc46506d900563cc8010802700442e780008023005c0248011098a058c3438689005a1aac00a83dd00bd0046026804902c600b435580fd01620054007866528e61a24343800d27961f54128931309c2004400c80212d3a028c2bf8791010202cc025805107ee004a028cad10cb25f72025c5d90389011e0d885c1046e07ccc2d877f087e021c04c403f845e10cc448881f033655ca01dc0e1021900de1578056803b31745a393751879001e0a7818b029a0074003403381ca0152009c01300a1003e0b0800e806308a401d402784aa413a00fc00d0225007601b80948037015c16682cb003d002e001810f0015000e035800b0d22000c00095f70cca003416582cd004a006c35585cf0bae17641b787ff0ce6442400e8b07010a2c7c49c80131a29007635580fd003a15bc0be8e80803b4c8cb50855107be4e6a00dc0150049000e00186910016005c00ac2c32755000e348800300021ffc1668001287e15a4991800d0fb250d4035800b004a025c989811907a24ffca8080148007002c00186ab002f01ac0124015927204b2007c00d0095002e016800f0c4a058c000809d06f90006000800b001a011c00a842b2aed005600080470cc900060358025002a50fc0068a39002a005c0058127001a000417482c325fa300c2f68b1705ee4e6c583805a802f0b2c0134015801600342f6801c801701ac029805728e6002c3438625001a005c04d802d00021e643ca85dd04260e4c00a8b07146a0a040588012802b1e443ca86250a02028406a400b8e0201d40068f6f00071f640ac4001aaba0004001831f2ec61b44035800d0d9a55dc583800d00624422001c00d0016058c001400b8016006c000827f001a50fc51c82e927fe003402d400b801a002ca1f80a51471002e0b1800d0007037451c4001808e003401f8e09000208f411b8015071a000c02b82c3001a51cc844800a80071b24a9c817506fa17ec2b14001801a00fc704806b00021894aa2400180660034a1f803f1c12000c1a68001250a3fc2019c01507160ccc3399109006601a41de4033827600341998673007e3824001979b002a0e2c1c692f726f64e4c03482e304c20a542e8800d002602242218032802b0054348800d0149005600a803f001a1f5404185dd02264f2c0534083801a084c1ca871b0e3e158c0494015801a00fc70486250d9254e4adf87d5005a177400a8083042a1c7c0568563053e28e201fc00d007d002e048800b00b502ce13c802480a7058c02b401f803e014a02cc1630091005600a8058800300040b7400f8002003a014c001005101be00a806e80bf005402f404b8002012a056c015017d02ae00096e88153005406540a580020cd2051c01504c5027600a82c68137))) (q (ReplayFast.packedGroup 3 0xfa003c00b002a000c11780010012006ca308895000e2d5c0088c6a800f00dc0018015045e002c00d801917aa2d244ec89d50012518444a882f111a009420a801d2706007c03b8103000e075ca128c652cba30b200fc003002a08bc00580190012518444a880f021a080c0b68c60803b000c00a822f00360064000944280330064004401b804a005c00a8003045e000400481731876010c14e801b003a10045a083a102ee5684bb786050f5622445a58873291e00a200ec017000205cc61d8043004a0a7400d800b000600540048b5718d62c6c05d821702d231d403d8012802300ac0d2400b806e01fc0008063002a) (q (ReplayFast.packedGroup 2 0x8bc0058007037e0044000801928c200140048c4f18c227544ec800e800b0024284800d18bd0006000800300220fec01080048023005c00382370016000c01b8001002a2f8c63f8c6b005600441cc83a7163600bc0028023008a321c02c8c8d005a144ca1f8c5d00f602ba008c0090fa2085c63a801300f6) (ReplayFast.packedGroup 0 0xd6005400480370006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37808 : (runProg 6 (evenMask 217) (s37808,get4 s37808 0) p37808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h44 h76 h84 h88 h94 h102 h104 h106 h112 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s37808 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,(R Z6838 u94 94),(R u1 Z3 1)⟩,⟨(R u15 Z731 15),(R Z4288 u106 106),(R Z7480 u44 44),(R u15 Z731 15)⟩,⟨Z1516,(R (R Z5224 u20 20) u84 84),Z1516,Z1516⟩,⟨(R u113 Z2533 113),Z6026,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3593,(R Z6988 u94 94),(R Z165 u20 20)⟩,⟨(R Z965 u84 84),(R Z4761 u106 106),(R Z7704 u94 94),(R Z965 u84 84)⟩,⟨Z1809,(R (R Z5298 u20 20) u84 84),Z1809,Z1809⟩,⟨(R u113 Z2743 113),Z6202,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z353,Z3765,(R (R Z7123 u44 44) u94 94),Z353⟩,⟨Z1241,(R Z4953 u76 76),Z1241,Z1241⟩,⟨(R u104 Z2009 104),Z5521,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3014 u106 106),Z6462,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4064 u76 76),(R Z7252 u44 44),(R u79 Z551 79)⟩,⟨Z1369,Z5114,Z1369,Z1369⟩,⟨Z2326,(R Z5723 u102 102),Z2326,Z2326⟩,⟨Z3177,(R Z6675 u44 44),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3436,Z6878,(R u65 Z28 65)⟩,⟨(R u79 Z752 79),Z4452,Z7608,(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5241 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),Z6063,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3637,Z7015,(R u65 Z221 65)⟩,⟨Z1058,Z4789,Z7735,Z1058⟩,⟨(R u104 Z1850 104),Z5339,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2826 63),Z6254,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3832,Z7144,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1286,(R (R Z5003 u76 76) u102 102),Z1286,Z1286⟩,⟨Z2108,(R Z5551 u102 102),Z2108,Z2108⟩,⟨(R u127 Z3063 127),(R (R Z6515 u44 44) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4124 u20 20) u84 84),(R Z7284 u44 44),(R u15 Z621 15)⟩,⟨Z1400,Z5149,Z1400,Z1400⟩,⟨Z2353,(R Z5790 u102 102),Z2353,Z2353⟩,⟨(R u63 Z3234 63),Z6719,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,Z6911,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4580 u120 120),Z7643,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5260 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z6106,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z268,Z3677,(R Z7048 u44 44),Z268⟩,⟨(R u88 Z1105 88),(R (R Z4869 u102 102) u106 106),Z7767,(R u88 Z1105 88)⟩,⟨Z1873,(R Z5373 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2932 49),(R Z6307 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R Z7183 u44 44),(R u65 Z447 65)⟩,⟨Z1302,(R (R Z5060 u20 20) u84 84),Z1302,Z1302⟩,⟨(R Z2162 u44 44),(R Z5601 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3107,Z6558,Z3107,Z3107⟩⟩,⟨⟨Z676,(R (R Z4198 u20 20) u84 84),Z7358,Z676⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5176 u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u112 Z2378 112),Z5887,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3259 127),Z6745,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3542,Z6945,(R u65 Z115 65)⟩,⟨Z908,Z4676,Z7677,Z908⟩,⟨(R Z1761 u102 102),(R (R (R (R Z5278 u20 20) u84 84) u102 102) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2696 u84 84) u120 120),Z6154,(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩⟩,⟨⟨(R u15 Z305 15),Z3718,(R Z7102 u44 44),(R u15 Z305 15)⟩,⟨(R u88 Z1161 88),(R (R (R Z4925 u20 20) u76 76) u84 84),Z7814,(R u88 Z1161 88)⟩,⟨(R Z1922 u102 102),Z5443,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2981,Z6410,Z2981,Z2981⟩⟩,⟨⟨Z485,Z4006,Z7224,Z485⟩,⟨Z1330,Z5078,Z1330,Z1330⟩,⟨(R Z2238 u111 111),Z5662,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3123,(R Z6610 u44 44),Z3123,Z3123⟩⟩,⟨⟨Z704,(R (R (R Z4228 u20 20) u84 84) u106 106),(R Z7440 u94 94),Z704⟩,⟨(R Z1497 u94 94),(R (R Z5206 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2510 49),Z5983,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,Z6790,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3393,Z6847,(R u1 Z9 1)⟩,⟨(R u15 Z737 15),Z4332,(R Z7573 u44 44),(R u15 Z737 15)⟩,⟨Z1520,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1520,Z1520⟩,⟨(R u113 Z2537 113),Z6034,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3602,Z6993,(R Z189 u76 76)⟩,⟨Z1023,(R (R Z4770 u20 20) u84 84),(R Z7711 u94 94),Z1023⟩,⟨Z1814,(R (R (R Z5304 u20 20) u84 84) u120 120),Z1814,Z1814⟩,⟨(R u118 Z2797 118),(R Z6214 u44 44),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3793,Z7128,(R (R Z376 u24 24) u40 40)⟩,⟨Z1257,(R Z4967 u76 76),Z1257,Z1257⟩,⟨(R u112 (R u104 Z2061 104) 112),Z5532,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨Z3018,Z6478,Z3018,Z3018⟩⟩,⟨⟨(R Z562 u76 76),(R Z4084 u76 76),(R Z7260 u44 44),(R Z562 u76 76)⟩,⟨Z1376,Z5128,Z1376,Z1376⟩,⟨Z2330,(R Z5753 u102 102),Z2330,Z2330⟩,⟨Z3200,(R Z6686 u44 44),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,Z6889,(R u65 Z32 65)⟩,⟨(R u15 Z760 15),(R Z4480 u102 102),Z7622,(R u15 Z760 15)⟩,⟨Z1622,(R (R Z5247 u20 20) u84 84),Z1622,Z1622⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6071,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3644,Z7026,(R u65 Z232 65)⟩,⟨Z1072,(R Z4819 u106 106),(R Z7743 u44 44),Z1072⟩,⟨(R u104 Z1855 104),Z5350,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u127 Z2850 127),Z6270,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3849,(R Z7158 u44 44),(R u1 Z411 1)⟩,⟨Z1290,(R (R Z5014 u76 76) u106 106),Z1290,Z1290⟩,⟨(R Z2134 u106 106),(R Z5559 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3082,(R Z6530 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z634 15),Z4152,Z7291,(R u15 Z634 15)⟩,⟨Z1407,Z5156,Z1407,Z1407⟩,⟨Z2357,(R (R Z5797 u102 102) u106 106),Z2357,Z2357⟩,⟨(R u63 Z3239 63),(R Z6726 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3498,Z6916,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4600 u102 102),Z7648,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5265 u20 20) u84 84) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6125 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z275,Z3683,Z7056,Z275⟩,⟨(R u88 Z1114 88),(R (R Z4886 u106 106) u120 120),Z7783,(R u88 Z1114 88)⟩,⟨Z1880,(R (R Z5383 u102 102) u106 106),Z1880,Z1880⟩,⟨(R u113 Z2947 113),Z6317,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z459,Z3880,Z7194,Z459⟩,⟨Z1306,(R (R (R Z5064 u20 20) u84 84) u102 102),Z1306,Z1306⟩,⟨(R Z2214 u44 44),(R Z5614 u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3111,Z6570,Z3111,Z3111⟩⟩,⟨⟨Z685,(R (R Z4206 u20 20) u84 84),(R Z7389 u44 44),Z685⟩,⟨Z1452,(R (R Z5193 u20 20) u84 84),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5935 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6753 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3557,(R Z6971 u94 94),(R u65 Z126 65)⟩,⟨(R Z914 u84 84),(R Z4733 u76 76),Z7682,(R Z914 u84 84)⟩,⟨Z1770,(R (R (R Z5283 u20 20) u84 84) u102 102),Z1770,Z1770⟩,⟨Z2700,Z6166,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z317 15),Z3724,Z7108,(R u15 Z317 15)⟩,⟨(R u88 Z1210 88),(R (R (R Z4929 u20 20) u76 76) u84 84),Z7837,(R u88 Z1210 88)⟩,⟨Z1942,(R Z5457 u106 106),Z1942,Z1942⟩,⟨Z2989,Z6426,Z2989,Z2989⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4020,(R Z7233 u44 44),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1337 u94 94),Z5086,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u112 Z2274 112),Z5685,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u63 Z3139 63),Z6619,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z712,(R (R Z4232 u20 20) u84 84),Z7445,Z712⟩,⟨Z1504,(R (R Z5211 u20 20) u84 84),Z1504,Z1504⟩,⟨(R u49 Z2518 49),Z5991,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,Z6820,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,Z6852,(R u65 Z20 65)⟩,⟨(R u79 Z742 79),(R Z4360 u120 120),(R (R Z7583 u44 44) u94 94),(R u79 Z742 79)⟩,⟨Z1526,(R (R Z5233 u20 20) u84 84),Z1526,Z1526⟩,⟨(R u49 Z2543 49),Z6042,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3616,Z6998,(R (R Z193 u76 76) u84 84)⟩,⟨Z1038,(R (R Z4774 u20 20) u84 84),(R Z7722 u94 94),Z1038⟩,⟨Z1821,(R (R (R Z5311 u20 20) u84 84) u120 120),Z1821,Z1821⟩,⟨(R (R u118 (R Z2803 u102 102) 118) u120 120),Z6222,(R (R u118 (R Z2803 u102 102) 118) u120 120),(R (R u118 (R Z2803 u102 102) 118) u120 120)⟩⟩,⟨⟨(R u88 Z382 88),Z3809,Z7133,(R u88 Z382 88)⟩,⟨Z1264,(R (R Z4972 u76 76) u106 106),Z1264,Z1264⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),Z5540,(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨(R u127 Z3045 127),Z6490,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z579,(R (R Z4096 u76 76) u106 106),(R Z7267 u44 44),Z579⟩,⟨Z1389,Z5137,Z1389,Z1389⟩,⟨Z2340,(R Z5761 u106 106),Z2340,Z2340⟩,⟨(R u118 Z3208 118),Z6697,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,(R Z6896 u44 44),(R u1 Z37 1)⟩,⟨(R u15 Z766 15),(R Z4504 u120 120),Z7631,(R u15 Z766 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z5251 u20 20) u84 84) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2594,(R Z6083 u44 44),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z239 65),Z3654,Z7031,(R u65 Z239 65)⟩,⟨Z1081,(R Z4842 u106 106),Z7755,Z1081⟩,⟨Z1859,(R Z5360 u120 120),Z1859,Z1859⟩,⟨(R (R Z2881 u24 24) u54 54),Z6279,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u1 Z423 1),Z3860,(R Z7163 u44 44),(R u1 Z423 1)⟩,⟨Z1294,(R (R Z5024 u76 76) u102 102),Z1294,Z1294⟩,⟨Z2143,(R Z5571 u106 106),Z2143,Z2143⟩,⟨(R Z3095 u44 44),Z6538,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4164 u106 106),(R Z7338 u44 44),(R u79 Z648 79)⟩,⟨(R Z1420 u20 20),(R (R Z5162 u102 102) u120 120),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2367,(R (R Z5815 u102 102) u120 120),Z2367,Z2367⟩,⟨(R u127 Z3248 127),Z6735,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3506,Z6928,(R u65 Z69 65)⟩,⟨Z881,(R Z4624 u106 106),Z7654,Z881⟩,⟨Z1729,(R (R Z5269 u20 20) u84 84),Z1729,Z1729⟩,⟨Z2664,Z6131,Z2664,Z2664⟩⟩,⟨⟨Z290,Z3697,Z7064,Z290⟩,⟨Z1129,(R Z4908 u76 76),Z7793,Z1129⟩,⟨Z1894,(R (R Z5400 u106 106) u120 120),Z1894,Z1894⟩,⟨(R u113 Z2956 113),(R Z6330 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z474,Z3884,Z7199,Z474⟩,⟨Z1316,(R (R Z5068 u20 20) u84 84),Z1316,Z1316⟩,⟨Z2223,(R Z5624 u102 102),Z2223,Z2223⟩,⟨Z3115,(R Z6583 u44 44),Z3115,Z3115⟩⟩,⟨⟨Z690,(R (R Z4214 u20 20) u84 84),(R Z7423 u94 94),Z690⟩,⟨Z1471,(R (R Z5197 u20 20) u84 84),Z1471,Z1471⟩,⟨(R u112 (R u104 Z2494 104) 112),Z5959,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨(R u63 Z3273 63),Z6761,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,Z6976,(R u65 Z130 65)⟩,⟨Z935,(R (R Z4744 u76 76) u106 106),(R Z7691 u94 94),Z935⟩,⟨Z1788,(R (R (R Z5289 u20 20) u84 84) u120 120),Z1788,Z1788⟩,⟨(R u49 Z2719 49),Z6186,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3739,(R Z7113 u44 44),(R u79 Z334 79)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R (R (R Z4934 u20 20) u76 76) u84 84) u120 120),(R Z7847 u44 44),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z1977,(R (R Z5474 u102 102) u106 106),Z1977,Z1977⟩,⟨Z2995,Z6445,Z2995,Z2995⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4038 u120 120),(R Z7240 u94 94),(R (R Z511 u76 76) u106 106)⟩,⟨Z1343,Z5103,Z1343,Z1343⟩,⟨Z2295,(R Z5708 u102 102),Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R Z6655 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z4242 u20 20) u84 84) u120 120),Z7453,(R Z720 u94 94)⟩,⟨Z1508,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1508,Z1508⟩,⟨(R u113 Z2525 113),Z5999,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,Z6826,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,Z6871,(R u65 Z24 65)⟩,⟨(R u79 Z747 79),Z4432,(R Z7592 u44 44),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5237 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),Z6055,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3620,Z7010,(R u1 Z201 1)⟩,⟨Z1048,(R (R Z4779 u20 20) u84 84),(R Z7727 u94 94),Z1048⟩,⟨(R (R Z1839 u40 40) u44 44),Z5329,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u63 Z2808 63),Z6234,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u104 Z392 104),Z3828,Z7139,(R u104 Z392 104)⟩,⟨Z1273,(R Z4978 u76 76),Z1273,Z1273⟩,⟨Z2102,(R Z5544 u106 106),Z2102,Z2102⟩,⟨(R u127 Z3056 127),(R Z6498 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4112 u76 76) u120 120),(R Z7278 u44 44),(R Z589 u44 44)⟩,⟨Z1394,(R Z5145 u120 120),Z1394,Z1394⟩,⟨(R Z2344 u111 111),(R Z5772 u106 106),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u118 Z3220 118),Z6707,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,Z6905,(R u1 Z41 1)⟩,⟨(R u79 Z792 79),Z4560,(R (R Z7638 u44 44) u94 94),(R u79 Z792 79)⟩,⟨(R Z1655 u94 94),(R (R Z5256 u20 20) u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2621 113),Z6091,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z261,Z3666,(R Z7042 u94 94),Z261⟩,⟨(R Z1097 u24 24),Z4857,(R Z7760 u44 44),(R Z1097 u24 24)⟩,⟨(R u104 Z1863 104),(R Z5366 u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z6298,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u65 Z437 65),Z3864,Z7169,(R u65 Z437 65)⟩,⟨Z1298,(R (R Z5040 u76 76) u106 106),Z1298,Z1298⟩,⟨Z2153,Z5596,Z2153,Z2153⟩,⟨Z3100,(R Z6550 u44 44),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z659 79),Z4188,(R Z7349 u94 94),(R u79 Z659 79)⟩,⟨Z1433,Z5167,Z1433,Z1433⟩,⟨(R Z2371 u48 48),(R Z5846 u106 106),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3253 127),Z6739,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z88,Z3528,Z6940,Z88⟩,⟨(R Z887 u20 20),(R Z4652 u106 106),(R Z7662 u44 44),(R Z887 u20 20)⟩,⟨Z1736,(R (R (R Z5274 u20 20) u84 84) u120 120),Z1736,Z1736⟩,⟨Z2681,Z6146,Z2681,Z2681⟩⟩,⟨⟨(R Z298 u102 102),Z3706,Z7074,(R Z298 u102 102)⟩,⟨(R Z1154 u24 24),(R Z4919 u76 76),(R Z7808 u44 44),(R Z1154 u24 24)⟩,⟨Z1912,(R Z5424 u106 106),Z1912,Z1912⟩,⟨Z2968,Z6346,Z2968,Z2968⟩⟩,⟨⟨Z481,Z3980,Z7217,Z481⟩,⟨Z1323,Z5074,Z1323,Z1323⟩,⟨Z2230,Z5653,Z2230,Z2230⟩,⟨Z3119,Z6591,Z3119,Z3119⟩⟩,⟨⟨Z695,(R (R (R Z4219 u20 20) u84 84) u102 102),Z7430,Z695⟩,⟨Z1493,(R (R (R Z5201 u20 20) u84 84) u106 106),Z1493,Z1493⟩,⟨(R u112 (R u104 Z2498 104) 112),Z5970,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6783,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨Z148,Z3579,Z6981,Z148⟩,⟨Z961,Z4757,(R Z7696 u94 94),Z961⟩,⟨Z1798,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1798,Z1798⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6194,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3746,(R Z7118 u94 94),(R u79 Z343 79)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z4941 u76 76),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨(R Z2002 u40 40),Z5511,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3006,(R Z6451 u94 94),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4054 u20 20) u76 76) u84 84),(R Z7247 u94 94),(R u15 Z519 15)⟩,⟨Z1356,Z5107,Z1356,Z1356⟩,⟨Z2312,(R Z5717 u102 102),Z2312,Z2312⟩,⟨(R u127 Z3164 127),Z6663,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4248 u20 20) u84 84),Z7464,(R u15 Z726 15)⟩,⟨Z1512,(R (R Z5220 u20 20) u84 84),Z1512,Z1512⟩,⟨(R u113 Z2529 113),Z6014,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,(R Z6833 u94 94),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,Z6842,(R u1 Z4 1)⟩,⟨(R u15 Z732 15),Z4292,(R Z7482 u44 44),(R u15 Z732 15)⟩,⟨Z1517,(R (R Z5225 u20 20) u84 84),Z1517,Z1517⟩,⟨(R u113 Z2534 113),Z6027,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3594,(R Z6989 u94 94),(R Z166 u20 20)⟩,⟨(R Z966 u84 84),Z4766,(R (R Z7707 u44 44) u94 94),(R Z966 u84 84)⟩,⟨Z1811,(R (R (R Z5300 u20 20) u84 84) u120 120),Z1811,Z1811⟩,⟨(R u113 Z2744 113),Z6203,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z354,Z3767,(R Z7124 u94 94),Z354⟩,⟨Z1242,(R Z4955 u76 76),Z1242,Z1242⟩,⟨(R u104 Z2010 104),Z5522,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3015 u106 106),Z6463,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4068 u76 76),Z7253,(R u79 Z555 79)⟩,⟨Z1370,Z5117,Z1370,Z1370⟩,⟨Z2327,(R Z5724 u102 102),Z2327,Z2327⟩,⟨Z3190,(R Z6678 u44 44),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3437,Z6880,(R u65 Z29 65)⟩,⟨(R u79 Z754 79),(R Z4460 u120 120),Z7611,(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5244 u20 20) u84 84) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2571 113),Z6066,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3639,(R Z7022 u44 44),(R u65 Z225 65)⟩,⟨Z1063,(R Z4790 u102 102),(R Z7736 u44 44),Z1063⟩,⟨(R u104 Z1851 104),Z5340,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2846 127),Z6255,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3842,Z7146,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1287,(R (R Z5005 u76 76) u106 106),Z1287,Z1287⟩,⟨(R Z2130 u106 106),(R (R Z5552 u102 102) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3068,(R Z6518 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z622 15),Z4132,(R Z7286 u44 44),(R u15 Z622 15)⟩,⟨Z1401,(R Z5150 u106 106),Z1401,Z1401⟩,⟨Z2354,(R Z5791 u102 102),Z2354,Z2354⟩,⟨(R u63 Z3235 63),(R Z6720 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,(R Z6912 u44 44),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4588,Z7644,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5261 u20 20) u84 84) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z6107,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z269,Z3679,Z7049,Z269⟩,⟨(R u118 (R u88 Z1106 88) 118),(R Z4870 u102 102),Z7772,(R u118 (R u88 Z1106 88) 118)⟩,⟨Z1874,Z5374,Z1874,Z1874⟩,⟨(R u113 Z2940 113),Z6310,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3875,Z7190,(R u65 Z449 65)⟩,⟨Z1303,(R (R Z5061 u20 20) u84 84),Z1303,Z1303⟩,⟨Z2189,Z5606,Z2189,Z2189⟩,⟨Z3108,Z6559,Z3108,Z3108⟩⟩,⟨⟨Z677,(R (R Z4200 u20 20) u84 84),Z7361,Z677⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5177 u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2384,Z5891,Z2384,Z2384⟩,⟨(R u127 Z3261 127),Z6747,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3543,Z6959,(R u65 Z116 65)⟩,⟨(R Z911 u84 84),(R Z4684 u120 120),(R Z7678 u44 44),(R Z911 u84 84)⟩,⟨(R Z1762 u106 106),(R (R (R Z5279 u20 20) u84 84) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2697 u84 84),Z6155,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u15 Z308 15),Z3719,Z7104,(R u15 Z308 15)⟩,⟨(R u88 Z1162 88),(R (R (R Z4926 u20 20) u76 76) u84 84),(R Z7833 u44 44),(R u88 Z1162 88)⟩,⟨Z1929,(R Z5447 u106 106),Z1929,Z1929⟩,⟨Z2984,Z6411,Z2984,Z2984⟩⟩,⟨⟨Z491,Z4012,Z7226,Z491⟩,⟨Z1334,(R Z5079 u102 102),Z1334,Z1334⟩,⟨(R Z2240 u111 111),(R Z5663 u102 102),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3124,(R Z6611 u44 44),Z3124,Z3124⟩⟩,⟨⟨Z706,(R (R Z4229 u20 20) u84 84),(R Z7441 u94 94),Z706⟩,⟨Z1501,(R (R Z5207 u20 20) u84 84),Z1501,Z1501⟩,⟨(R u49 Z2511 49),(R Z5986 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,Z6817,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3394,Z6848,(R u1 Z12 1)⟩,⟨(R u15 Z738 15),(R Z4336 u102 102),Z7577,(R u15 Z738 15)⟩,⟨Z1521,(R (R Z5229 u20 20) u84 84),Z1521,Z1521⟩,⟨(R u113 Z2538 113),Z6035,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3613,Z6995,(R Z190 u84 84)⟩,⟨Z1025,(R (R Z4771 u20 20) u84 84),(R (R Z7718 u44 44) u94 94),Z1025⟩,⟨Z1815,(R (R Z5305 u20 20) u84 84),Z1815,Z1815⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u120 120),(R Z6215 u44 44),(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R u118 (R Z2800 u102 102) 118) u120 120)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3794,Z7129,(R (R Z377 u24 24) u40 40)⟩,⟨Z1259,(R Z4968 u76 76),Z1259,Z1259⟩,⟨(R u104 Z2063 104),(R Z5533 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z3024 63),Z6479,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z567,(R (R Z4086 u76 76) u102 102),Z7262,Z567⟩,⟨Z1381,(R Z5131 u106 106),Z1381,Z1381⟩,⟨Z2331,(R (R Z5754 u102 102) u106 106),Z2331,Z2331⟩,⟨(R Z3201 u54 54),(R Z6687 u44 44),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3454,(R Z6890 u94 94),(R u65 Z34 65)⟩,⟨(R u15 Z761 15),Z4484,(R Z7626 u44 44),(R u15 Z761 15)⟩,⟨(R Z1627 u24 24),(R (R Z5248 u20 20) u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2575 113),Z6078,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3645,(R Z7027 u44 44),(R u65 Z233 65)⟩,⟨Z1074,Z4825,Z7744,Z1074⟩,⟨(R u104 Z1856 104),Z5352,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2852 127),(R Z6274 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3854,Z7159,(R u1 Z414 1)⟩,⟨Z1291,(R (R Z5018 u76 76) u120 120),Z1291,Z1291⟩,⟨Z2135,(R Z5563 u120 120),Z2135,Z2135⟩,⟨Z3086,(R Z6531 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z645 79),(R Z4156 u102 102),(R Z7296 u94 94),(R u79 Z645 79)⟩,⟨Z1410,(R Z5157 u102 102),Z1410,Z1410⟩,⟨Z2358,(R (R (R Z5799 u102 102) u106 106) u120 120),Z2358,Z2358⟩,⟨(R u63 Z3241 63),Z6727,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,Z6917,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4604 u102 102),Z7649,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5266 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,(R Z6126 u94 94),Z2645,Z2645⟩⟩,⟨⟨Z281,Z3684,(R Z7057 u94 94),Z281⟩,⟨(R u118 (R u88 Z1115 88) 118),(R Z4888 u106 106),(R Z7788 u44 44),(R u118 (R u88 Z1115 88) 118)⟩,⟨Z1887,(R (R Z5387 u102 102) u120 120),Z1887,Z1887⟩,⟨(R u113 Z2952 113),Z6318,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z463,Z3881,Z7196,Z463⟩,⟨Z1307,(R (R Z5065 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2217,Z5615,Z2217,Z2217⟩,⟨Z3112,Z6571,Z3112,Z3112⟩⟩,⟨⟨Z686,(R (R Z4208 u20 20) u84 84),(R Z7412 u94 94),Z686⟩,⟨Z1453,(R (R Z5194 u20 20) u84 84),Z1453,Z1453⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5954,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),Z6754,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3559,Z6972,(R u65 Z127 65)⟩,⟨Z915,(R (R (R Z4734 u20 20) u76 76) u84 84),Z7684,Z915⟩,⟨Z1782,(R (R (R Z5284 u20 20) u84 84) u102 102),Z1782,Z1782⟩,⟨(R u49 Z2713 49),Z6170,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3733,Z7109,(R u15 Z320 15)⟩,⟨(R u88 Z1211 88),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),Z7839,(R u88 Z1211 88)⟩,⟨(R Z1946 u40 40),Z5462,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2990,(R Z6430 u44 44),Z2990,Z2990⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4024 u106 106),Z7234,(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1339 u94 94),Z5087,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2276,(R Z5691 u106 106),Z2276,Z2276⟩,⟨(R u63 Z3140 63),Z6626,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z715,(R (R Z4234 u20 20) u84 84),(R Z7448 u44 44),Z715⟩,⟨Z1505,(R (R Z5212 u20 20) u84 84),Z1505,Z1505⟩,⟨(R u49 Z2521 49),Z5994,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3325,Z6823,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,Z6855,(R u65 Z21 65)⟩,⟨(R u79 Z743 79),(R Z4395 u106 106),(R Z7584 u94 94),(R u79 Z743 79)⟩,⟨Z1553,(R (R Z5234 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u49 Z2544 49),Z6050,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z194,Z3617,Z7000,Z194⟩,⟨Z1043,(R (R (R Z4775 u20 20) u84 84) u102 102),(R (R Z7723 u44 44) u94 94),Z1043⟩,⟨Z1822,(R (R Z5312 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6223,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨(R u104 Z386 104),Z3823,Z7134,(R u104 Z386 104)⟩,⟨Z1265,(R Z4974 u76 76),Z1265,Z1265⟩,⟨Z2084,Z5541,Z2084,Z2084⟩,⟨(R u127 Z3049 127),Z6491,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z582,(R Z4098 u76 76),Z7268,Z582⟩,⟨Z1390,Z5138,Z1390,Z1390⟩,⟨Z2341,Z5763,Z2341,Z2341⟩,⟨(R u118 Z3211 118),Z6698,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,Z6898,(R u1 Z38 1)⟩,⟨(R u79 Z786 79),(R Z4527 u106 106),(R Z7633 u94 94),(R u79 Z786 79)⟩,⟨(R Z1631 u24 24),(R (R Z5252 u20 20) u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2597 49),Z6086,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z244,Z3661,Z7033,Z244⟩,⟨Z1082,Z4847,Z7756,Z1082⟩,⟨Z1860,Z5361,Z1860,Z1860⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),Z6282,(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u1 Z424 1),Z3861,(R Z7164 u44 44),(R u1 Z424 1)⟩,⟨Z1295,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1295,Z1295⟩,⟨Z2144,Z5576,Z2144,Z2144⟩,⟨(R Z3096 u44 44),Z6539,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z656 79),Z4168,(R Z7343 u94 94),(R u79 Z656 79)⟩,⟨Z1421,(R Z5163 u102 102),Z1421,Z1421⟩,⟨Z2368,(R Z5816 u102 102),Z2368,Z2368⟩,⟨(R u127 Z3249 127),Z6736,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3517,Z6934,(R u65 Z70 65)⟩,⟨Z882,Z4628,(R Z7655 u44 44),Z882⟩,⟨Z1733,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1733,Z1733⟩,⟨(R Z2669 u20 20),Z6134,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R Z295 u102 102),Z3699,Z7067,(R Z295 u102 102)⟩,⟨Z1141,(R Z4911 u76 76),Z7795,Z1141⟩,⟨Z1896,(R Z5401 u106 106),Z1896,Z1896⟩,⟨(R u113 Z2958 113),(R Z6331 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z475,Z3885,Z7201,Z475⟩,⟨Z1317,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1317,Z1317⟩,⟨Z2224,(R Z5632 u106 106),Z2224,Z2224⟩,⟨Z3116,Z6586,Z3116,Z3116⟩⟩,⟨⟨Z691,(R (R Z4216 u20 20) u84 84),Z7424,Z691⟩,⟨Z1490,(R (R Z5198 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u112 (R u104 Z2495 104) 112),Z5962,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨(R u127 Z3291 127),Z6763,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z139,Z3575,(R Z6977 u44 44),Z139⟩,⟨(R Z940 u20 20),(R Z4749 u76 76),(R (R Z7692 u44 44) u94 94),(R Z940 u20 20)⟩,⟨Z1789,(R (R Z5290 u20 20) u84 84),Z1789,Z1789⟩,⟨(R Z2724 u54 54),Z6187,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u79 Z335 79),Z3741,Z7114,(R u79 Z335 79)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R (R Z4935 u20 20) u76 76) u84 84),Z7850,(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨Z1989,(R Z5480 u102 102),Z1989,Z1989⟩,⟨Z2998,Z6446,Z2998,Z2998⟩⟩,⟨⟨Z512,(R Z4040 u120 120),(R (R Z7243 u44 44) u94 94),Z512⟩,⟨Z1349,Z5104,Z1349,Z1349⟩,⟨Z2300,(R Z5710 u106 106),Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z6658,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R Z4243 u20 20) u84 84) u120 120),Z7458,(R Z721 u94 94)⟩,⟨Z1509,(R (R Z5216 u20 20) u84 84),Z1509,Z1509⟩,⟨(R u113 Z2526 113),Z6006,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,(R Z6829 u94 94),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,Z6873,(R u65 Z25 65)⟩,⟨(R u79 Z748 79),(R Z4436 u102 102),Z7593,(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5238 u20 20) u84 84) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6058 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3632,(R Z7011 u44 44),(R u1 Z207 1)⟩,⟨Z1049,(R (R (R Z4781 u20 20) u84 84) u120 120),(R Z7729 u94 94),Z1049⟩,⟨(R u104 Z1845 104),Z5330,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2814 63),Z6242,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u88 Z393 88),Z3829,(R Z7140 u44 44),(R u88 Z393 88)⟩,⟨Z1282,(R Z4979 u76 76),Z1282,Z1282⟩,⟨Z2104,Z5546,Z2104,Z2104⟩,⟨(R u127 Z3057 127),(R Z6503 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4116 u76 76),Z7279,(R Z590 u44 44)⟩,⟨Z1395,Z5146,Z1395,Z1395⟩,⟨(R Z2345 u111 111),(R Z5773 u106 106),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3226 u94 94),Z6713,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,(R Z6906 u94 94),(R u1 Z42 1)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z4564 u106 106),(R Z7639 u94 94),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1659,(R (R Z5257 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u113 Z2622 113),Z6098,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z262,Z3670,Z7043,Z262⟩,⟨(R (R Z1098 u24 24) u54 54),Z4858,(R Z7762 u44 44),(R (R Z1098 u24 24) u54 54)⟩,⟨Z1864,(R Z5370 u120 120),Z1864,Z1864⟩,⟨Z2912,Z6302,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z440 65),Z3866,Z7171,(R u65 Z440 65)⟩,⟨Z1299,(R (R Z5057 u20 20) u84 84),Z1299,Z1299⟩,⟨Z2154,Z5597,Z2154,Z2154⟩,⟨Z3101,(R Z6551 u44 44),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4190 u20 20) u84 84),Z7354,(R u79 Z660 79)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5170,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2372 u48 48),(R (R Z5851 u106 106) u120 120),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 Z3254 127),Z6742,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3531,(R Z6941 u44 44),(R u1 Z91 1)⟩,⟨(R Z888 u20 20),(R (R Z4664 u106 106) u120 120),Z7663,(R Z888 u20 20)⟩,⟨Z1737,(R (R Z5275 u20 20) u84 84),Z1737,Z1737⟩,⟨Z2687,Z6147,Z2687,Z2687⟩⟩,⟨⟨(R Z299 u102 102),Z3708,Z7081,(R Z299 u102 102)⟩,⟨(R u88 Z1156 88),(R (R (R Z4921 u20 20) u76 76) u84 84),(R Z7809 u44 44),(R u88 Z1156 88)⟩,⟨(R Z1918 u102 102),Z5431,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2977,Z6347,Z2977,Z2977⟩⟩,⟨⟨Z482,(R (R Z3982 u20 20) u84 84),Z7218,Z482⟩,⟨Z1324,Z5075,Z1324,Z1324⟩,⟨Z2235,(R Z5656 u106 106),Z2235,Z2235⟩,⟨Z3120,Z6598,Z3120,Z3120⟩⟩,⟨⟨Z696,(R (R (R Z4220 u20 20) u84 84) u102 102),(R Z7434 u94 94),Z696⟩,⟨(R Z1494 u94 94),(R (R Z5202 u20 20) u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u112 (R u104 Z2500 104) 112),Z5978,(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,⟨(R u127 Z3297 127),Z6784,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z159,Z3585,(R Z6982 u94 94),Z159⟩,⟨Z962,Z4758,(R (R Z7700 u44 44) u94 94),Z962⟩,⟨Z1799,(R (R (R (R Z5295 u20 20) u84 84) u106 106) u120 120),Z1799,Z1799⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6195,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3749,(R Z7119 u94 94),(R u79 Z344 79)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R Z4943 u76 76) u102 102),(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R u88 (R Z1234 u84 84) 88) u120 120)⟩,⟨(R u104 Z2004 104),(R Z5514 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3009,Z6454,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4056 u20 20) u76 76) u84 84),Z7248,(R u15 Z525 15)⟩,⟨Z1362,(R Z5108 u106 106),Z1362,Z1362⟩,⟨Z2317,(R (R Z5718 u102 102) u106 106),Z2317,Z2317⟩,⟨(R u127 Z3165 127),Z6670,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4274,Z7465,(R u15 Z727 15)⟩,⟨Z1513,(R (R Z5221 u20 20) u84 84),Z1513,Z1513⟩,⟨(R u113 Z2530 113),Z6015,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,(R (R Z6834 u44 44) u94 94),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R Z6843 u44 44),(R u1 Z5 1)⟩,⟨(R u15 Z734 15),Z4296,Z7483,(R u15 Z734 15)⟩,⟨Z1518,(R (R (R Z5226 u20 20) u84 84) u102 102),Z1518,Z1518⟩,⟨(R u113 Z2535 113),Z6030,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3595,(R Z6991 u94 94),(R Z167 u20 20)⟩,⟨(R Z967 u84 84),Z4767,(R Z7708 u94 94),(R Z967 u84 84)⟩,⟨Z1812,(R (R Z5301 u20 20) u84 84),Z1812,Z1812⟩,⟨(R u113 Z2745 113),Z6210,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z364,Z3773,(R Z7125 u94 94),Z364⟩,⟨Z1248,(R (R Z4957 u76 76) u102 102),Z1248,Z1248⟩,⟨(R u104 Z2013 104),(R Z5525 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z3016 u106 106),Z6470,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4072 u76 76),Z7254,(R u79 Z556 79)⟩,⟨Z1371,(R Z5120 u106 106),Z1371,Z1371⟩,⟨Z2328,(R Z5736 u106 106),Z2328,Z2328⟩,⟨Z3196,(R Z6679 u44 44),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3439,Z6882,(R u65 Z30 65)⟩,⟨(R (R u79 Z757 79) u111 111),Z4464,(R Z7618 u44 44),(R (R u79 Z757 79) u111 111)⟩,⟨Z1606,(R (R Z5245 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6067,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u65 Z226 65),Z3641,Z7023,(R u65 Z226 65)⟩,⟨Z1070,(R Z4806 u106 106),Z7737,Z1070⟩,⟨Z1852,Z5341,Z1852,Z1852⟩,⟨(R u127 Z2847 127),Z6258,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z406,Z3847,Z7148,Z406⟩,⟨Z1288,(R Z5010 u76 76),Z1288,Z1288⟩,⟨(R Z2131 u106 106),(R (R Z5556 u102 102) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,(R Z6519 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z630 15),Z4140,Z7287,(R u15 Z630 15)⟩,⟨Z1404,Z5151,Z1404,Z1404⟩,⟨Z2355,(R Z5795 u102 102),Z2355,Z2355⟩,⟨(R u63 Z3237 63),Z6721,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,Z6913,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4592 u102 102),Z7646,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5262 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z6121,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z270,Z3680,Z7050,Z270⟩,⟨(R u118 Z1109 118),(R Z4871 u102 102),Z7773,(R u118 Z1109 118)⟩,⟨Z1875,(R Z5375 u106 106),Z1875,Z1875⟩,⟨(R u113 Z2943 113),Z6311,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3878,(R Z7191 u94 94),(R u65 Z450 65)⟩,⟨Z1304,(R (R Z5062 u20 20) u84 84),Z1304,Z1304⟩,⟨(R Z2211 u44 44),Z5607,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3109,Z6566,Z3109,Z3109⟩⟩,⟨⟨Z680,(R (R Z4202 u20 20) u84 84),Z7366,Z680⟩,⟨(R (R Z1446 u76 76) u84 84),Z5186,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u112 Z2390 112),Z5915,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6749,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3553,(R Z6960 u94 94),(R u65 Z117 65)⟩,⟨(R Z912 u84 84),(R Z4700 u120 120),(R Z7679 u44 44),(R Z912 u84 84)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5280 u20 20) u84 84) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2698 u84 84) u120 120),Z6158,(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩⟩,⟨⟨(R u15 Z309 15),Z3721,Z7106,(R u15 Z309 15)⟩,⟨(R u88 Z1165 88),(R (R (R Z4927 u20 20) u76 76) u84 84),(R Z7834 u44 44),(R u88 Z1165 88)⟩,⟨Z1931,Z5452,Z1931,Z1931⟩,⟨Z2987,Z6414,Z2987,Z2987⟩⟩,⟨⟨Z502,(R Z4016 u102 102),(R Z7227 u94 94),Z502⟩,⟨(R Z1335 u94 94),(R Z5081 u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2241 u111 111),(R Z5665 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3127 63),Z6615,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z708,(R (R Z4230 u20 20) u84 84),(R Z7443 u94 94),Z708⟩,⟨Z1502,(R (R Z5208 u20 20) u84 84),Z1502,Z1502⟩,⟨(R u49 Z2514 49),(R Z5987 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3321,(R Z6818 u94 94),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,Z6850,(R u1 Z18 1)⟩,⟨(R u15 Z739 15),Z4339,(R Z7578 u94 94),(R u15 Z739 15)⟩,⟨Z1522,(R (R Z5230 u20 20) u84 84),Z1522,Z1522⟩,⟨(R u113 Z2540 113),Z6038,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3614,(R Z6996 u44 44),(R (R Z191 u76 76) u84 84)⟩,⟨Z1031,(R (R Z4772 u20 20) u84 84),(R Z7719 u94 94),Z1031⟩,⟨Z1817,(R (R Z5306 u20 20) u84 84),Z1817,Z1817⟩,⟨(R (R u118 Z2801 118) u120 120),Z6218,(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3799,Z7131,(R (R Z378 u24 24) u40 40)⟩,⟨Z1260,(R Z4969 u76 76),Z1260,Z1260⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z5535 u106 106),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u63 Z3025 63),Z6482,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z573,(R (R Z4088 u76 76) u102 102),Z7264,Z573⟩,⟨Z1382,(R Z5135 u120 120),Z1382,Z1382⟩,⟨Z2338,(R Z5756 u102 102),Z2338,Z2338⟩,⟨(R Z3202 u54 54),Z6690,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩⟩,⟨⟨⟨Z35,Z3455,Z6891,Z35⟩,⟨(R u15 Z763 15),Z4492,Z7627,(R u15 Z763 15)⟩,⟨(R Z1628 u24 24),(R (R (R Z5249 u20 20) u84 84) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2576 113),Z6079,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3649,(R Z7028 u44 44),(R u65 Z237 65)⟩,⟨Z1075,(R Z4829 u102 102),Z7745,Z1075⟩,⟨(R u104 Z1857 104),Z5353,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2855 u120 120),(R Z6275 u44 44),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3858,Z7160,(R u1 Z415 1)⟩,⟨Z1292,(R (R Z5021 u76 76) u102 102),Z1292,Z1292⟩,⟨Z2141,Z5565,Z2141,Z2141⟩,⟨(R Z3092 u44 44),Z6534,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),Z4158,Z7299,(R u79 Z646 79)⟩,⟨Z1413,(R (R Z5158 u102 102) u106 106),Z1413,Z1413⟩,⟨Z2365,(R (R Z5800 u102 102) u106 106),Z2365,Z2365⟩,⟨(R u63 Z3244 63),Z6728,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3503,(R Z6921 u94 94),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4612 u102 102) u120 120),Z7651,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1712,(R (R Z5267 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2647,(R Z6127 u94 94),Z2647,Z2647⟩⟩,⟨⟨Z284,Z3686,Z7058,Z284⟩,⟨(R u118 (R u88 Z1118 88) 118),(R (R (R Z4904 u20 20) u76 76) u84 84),(R Z7790 u44 44),(R u118 (R u88 Z1118 88) 118)⟩,⟨Z1892,(R Z5388 u102 102),Z1892,Z1892⟩,⟨(R u113 Z2953 113),Z6319,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z471,Z3882,(R Z7197 u44 44),Z471⟩,⟨Z1308,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1308,Z1308⟩,⟨Z2218,(R Z5617 u102 102),Z2218,Z2218⟩,⟨Z3113,Z6578,Z3113,Z3113⟩⟩,⟨⟨Z688,(R (R Z4210 u20 20) u84 84),Z7415,Z688⟩,⟨Z1454,(R (R Z5195 u20 20) u84 84),Z1454,Z1454⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5955,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),Z6755,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3560,Z6973,(R u65 Z128 65)⟩,⟨Z917,(R Z4737 u76 76),(R Z7688 u94 94),Z917⟩,⟨Z1786,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1786,Z1786⟩,⟨(R u49 Z2717 49),Z6174,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3735,Z7110,(R u79 Z328 79)⟩,⟨(R u88 Z1216 88),(R (R (R Z4931 u20 20) u76 76) u84 84),Z7841,(R u88 Z1216 88)⟩,⟨(R (R Z1948 u40 40) u54 54),Z5463,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨Z2991,Z6434,Z2991,Z2991⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4028,Z7237,(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1340 u94 94),(R Z5095 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u112 Z2285 112),(R Z5692 u106 106),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u127 Z3151 127),Z6627,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4236 u20 20) u84 84),Z7449,(R Z718 u94 94)⟩,⟨Z1506,(R (R (R Z5213 u20 20) u84 84) u102 102),Z1506,Z1506⟩,⟨(R u49 Z2522 49),Z5995,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3326,(R Z6824 u44 44),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R Z6869 u44 44),(R u65 Z22 65)⟩,⟨(R u79 Z744 79),Z4424,(R Z7585 u94 94),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5235 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2545 49),Z6051,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3618,Z7005,(R u1 Z199 1)⟩,⟨Z1044,(R (R (R Z4777 u20 20) u84 84) u106 106),(R (R Z7724 u44 44) u94 94),Z1044⟩,⟨Z1828,Z5327,Z1828,Z1828⟩,⟨(R (R u118 (R Z2805 u102 102) 118) u120 120),Z6230,(R (R u118 (R Z2805 u102 102) 118) u120 120),(R (R u118 (R Z2805 u102 102) 118) u120 120)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3826,Z7136,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1267,(R (R Z4976 u76 76) u120 120),Z1267,Z1267⟩,⟨Z2086,(R Z5542 u102 102),Z2086,Z2086⟩,⟨(R u127 Z3050 127),(R Z6494 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4100 u76 76),Z7269,(R Z587 u44 44)⟩,⟨Z1392,(R Z5139 u102 102),Z1392,Z1392⟩,⟨(R Z2342 u111 111),(R Z5769 u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u118 Z3214 118),Z6699,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,Z6900,(R u1 Z39 1)⟩,⟨(R u79 Z787 79),Z4548,(R Z7635 u94 94),(R u79 Z787 79)⟩,⟨(R u88 Z1649 88),(R (R Z5253 u20 20) u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2598 49),Z6087,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z247,Z3663,Z7040,Z247⟩,⟨Z1084,(R Z4850 u102 102),Z7758,Z1084⟩,⟨(R u104 Z1861 104),Z5362,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),Z6290,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u1 Z426 1),Z3862,(R Z7166 u44 44),(R u1 Z426 1)⟩,⟨Z1296,(R (R Z5027 u76 76) u102 102),Z1296,Z1296⟩,⟨Z2145,(R Z5585 u120 120),Z2145,Z2145⟩,⟨(R Z3097 u44 44),Z6546,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z657 79),Z4172,(R Z7344 u94 94),(R u79 Z657 79)⟩,⟨Z1424,(R Z5164 u102 102),Z1424,Z1424⟩,⟨(R Z2369 u48 48),(R Z5818 u106 106),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3250 127),(R Z6737 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,Z6936,(R u65 Z71 65)⟩,⟨(R Z885 u20 20),Z4632,Z7656,(R Z885 u20 20)⟩,⟨Z1734,(R (R Z5271 u20 20) u84 84),Z1734,Z1734⟩,⟨(R Z2670 u20 20),Z6135,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R Z296 u102 102),Z3703,Z7070,(R Z296 u102 102)⟩,⟨Z1142,(R (R Z4914 u76 76) u106 106),(R Z7803 u44 44),Z1142⟩,⟨Z1897,Z5420,Z1897,Z1897⟩,⟨Z2961,Z6335,Z2961,Z2961⟩⟩,⟨⟨Z478,Z3886,Z7215,Z478⟩,⟨Z1318,(R (R Z5071 u20 20) u84 84),Z1318,Z1318⟩,⟨Z2225,(R Z5640 u120 120),Z2225,Z2225⟩,⟨Z3117,Z6587,Z3117,Z3117⟩⟩,⟨⟨Z693,(R (R (R Z4217 u20 20) u84 84) u102 102),Z7426,Z693⟩,⟨Z1491,(R (R (R Z5199 u20 20) u84 84) u102 102),Z1491,Z1491⟩,⟨(R u112 Z2496 112),Z5963,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6774 u44 44),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3577,Z6978,Z141⟩,⟨(R Z941 u20 20),(R (R Z4751 u20 20) u84 84),(R Z7693 u94 94),(R Z941 u20 20)⟩,⟨Z1791,(R (R Z5291 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6190 u94 94),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3742,Z7115,(R u79 Z340 79)⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R (R Z4936 u20 20) u76 76) u84 84),(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨Z1990,Z5509,Z1990,Z1990⟩,⟨Z3002,Z6447,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z513 15),Z4048,(R Z7244 u94 94),(R u15 Z513 15)⟩,⟨Z1350,Z5105,Z1350,Z1350⟩,⟨Z2303,(R Z5714 u120 120),Z2303,Z2303⟩,⟨(R u127 Z3162 127),Z6659,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z4244 u20 20) u84 84) u120 120),Z7462,(R Z722 u94 94)⟩,⟨Z1510,(R (R Z5217 u20 20) u84 84),Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R Z6010 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R Z6830 u94 94),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,(R Z6875 u44 44),(R u65 Z26 65)⟩,⟨(R u79 Z749 79),Z4440,Z7596,(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5239 u20 20) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6059 u94 94),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u1 Z213 1),Z3633,Z7012,(R u1 Z213 1)⟩,⟨Z1051,(R (R Z4782 u20 20) u84 84),(R Z7731 u94 94),Z1051⟩,⟨Z1846,(R Z5333 u106 106),Z1846,Z1846⟩,⟨(R u63 Z2815 63),Z6246,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3830,Z7141,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1283,(R Z4980 u76 76),Z1283,Z1283⟩,⟨Z2105,(R Z5548 u120 120),Z2105,Z2105⟩,⟨(R u127 Z3061 127),(R Z6510 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4120 u76 76),Z7280,(R Z591 u44 44)⟩,⟨Z1397,Z5147,Z1397,Z1397⟩,⟨(R Z2347 u111 111),Z5788,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3232 63),Z6714,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,Z6907,(R u1 Z43 1)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4568,(R Z7640 u94 94),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5258 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),Z6099,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z263,Z3671,Z7044,Z263⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z4859 u102 102),Z7763,(R (R Z1100 u24 24) u54 54)⟩,⟨Z1868,Z5371,Z1868,Z1868⟩,⟨(R u49 Z2920 49),Z6303,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,Z7173,(R u65 Z441 65)⟩,⟨Z1300,(R (R Z5058 u20 20) u84 84),Z1300,Z1300⟩,⟨Z2155,Z5598,Z2155,Z2155⟩,⟨Z3105,Z6554,Z3105,Z3105⟩⟩,⟨⟨Z669,(R (R Z4194 u20 20) u84 84),Z7356,Z669⟩,⟨(R Z1442 u84 84),(R Z5173 u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2374 u48 48),(R Z5860 u120 120),(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R u127 Z3256 127),(R Z6743 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,Z6942,(R u1 Z92 1)⟩,⟨Z889,(R Z4672 u106 106),(R Z7673 u44 44),Z889⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5276 u20 20) u84 84),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2694 u120 120),(R Z6150 u44 44),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z300,Z3715,(R Z7096 u94 94),Z300⟩,⟨(R u88 Z1158 88),(R (R (R Z4923 u20 20) u76 76) u84 84),(R Z7811 u44 44),(R u88 Z1158 88)⟩,⟨(R Z1919 u102 102),Z5432,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2978,Z6402,Z2978,Z2978⟩⟩,⟨⟨Z483,(R (R Z3984 u20 20) u84 84),(R Z7222 u44 44),Z483⟩,⟨Z1328,Z5076,Z1328,Z1328⟩,⟨(R Z2236 u111 111),(R Z5660 u120 120),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3121,Z6599,Z3121,Z3121⟩⟩,⟨⟨Z697,(R (R Z4222 u20 20) u84 84),(R Z7436 u94 94),Z697⟩,⟨(R Z1495 u94 94),(R (R Z5203 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u112 (R Z2503 u111 111) 112),Z5979,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6785,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3589,(R Z6986 u94 94),(R Z162 u20 20)⟩,⟨Z963,(R Z4759 u102 102),(R Z7701 u94 94),Z963⟩,⟨Z1800,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1800,Z1800⟩,⟨(R u113 Z2738 113),Z6198,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3756,(R Z7120 u94 94),(R u79 Z346 79)⟩,⟨Z1235,(R Z4950 u76 76),Z1235,Z1235⟩,⟨(R u104 Z2006 104),Z5519,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3012 u106 106),Z6455,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4058 u76 76),Z7249,(R u15 Z531 15)⟩,⟨Z1364,Z5109,Z1364,Z1364⟩,⟨Z2318,(R Z5720 u102 102),Z2318,Z2318⟩,⟨(R u127 Z3166 127),Z6671,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4276,Z7467,(R u15 Z728 15)⟩,⟨Z1514,(R (R Z5222 u20 20) u84 84),Z1514,Z1514⟩,⟨(R u113 Z2531 113),Z6018,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3370,(R Z6835 u94 94),Z3370,Z3370⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3392,Z6844,(R u1 Z8 1)⟩,⟨(R u15 Z735 15),Z4324,(R Z7567 u94 94),(R u15 Z735 15)⟩,⟨Z1519,(R (R Z5227 u20 20) u84 84),Z1519,Z1519⟩,⟨(R u113 Z2536 113),Z6031,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3601,Z6992,(R (R Z188 u76 76) u84 84)⟩,⟨Z969,(R (R Z4768 u20 20) u84 84),(R Z7709 u94 94),Z969⟩,⟨Z1813,(R (R Z5302 u20 20) u84 84),Z1813,Z1813⟩,⟨(R u118 Z2788 118),Z6211,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R Z375 u40 40),Z3774,(R Z7127 u94 94),(R Z375 u40 40)⟩,⟨Z1256,(R Z4966 u76 76),Z1256,Z1256⟩,⟨(R Z2029 u111 111),Z5531,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3017 u106 106),(R Z6474 u44 44),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4080 u76 76),Z7256,(R u79 Z557 79)⟩,⟨Z1375,Z5127,Z1375,Z1375⟩,⟨Z2329,(R Z5737 u106 106),Z2329,Z2329⟩,⟨(R Z3198 u54 54),(R Z6685 u44 44),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3451,Z6884,(R u65 Z31 65)⟩,⟨(R u15 Z759 15),Z4476,Z7619,(R u15 Z759 15)⟩,⟨Z1619,(R (R Z5246 u20 20) u84 84),Z1619,Z1619⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6070,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u65 Z227 65),Z3642,Z7024,(R u65 Z227 65)⟩,⟨Z1071,Z4815,Z7740,Z1071⟩,⟨Z1853,(R Z5343 u102 102),Z1853,Z1853⟩,⟨(R u127 Z2849 127),Z6262,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3848,Z7151,(R u1 Z408 1)⟩,⟨Z1289,(R (R Z5012 u76 76) u102 102),Z1289,Z1289⟩,⟨(R Z2133 u106 106),(R Z5558 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3073,(R Z6522 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z633 15),Z4150,Z7289,(R u15 Z633 15)⟩,⟨Z1406,Z5152,Z1406,Z1406⟩,⟨Z2356,(R (R Z5796 u102 102) u106 106),Z2356,Z2356⟩,⟨(R u63 Z3238 63),Z6722,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3496,Z6914,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4596 u102 102) u106 106),(R Z7647 u44 44),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5263 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z6122,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z272,Z3682,Z7052,Z272⟩,⟨(R u118 Z1112 118),(R Z4875 u102 102),(R Z7782 u44 44),(R u118 Z1112 118)⟩,⟨Z1879,(R Z5379 u120 120),Z1879,Z1879⟩,⟨(R u113 Z2946 113),Z6314,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3879,Z7192,(R u65 Z452 65)⟩,⟨Z1305,(R (R Z5063 u20 20) u84 84),Z1305,Z1305⟩,⟨(R Z2212 u44 44),(R Z5610 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3110,Z6567,Z3110,Z3110⟩⟩,⟨⟨Z683,(R (R Z4204 u20 20) u84 84),Z7387,Z683⟩,⟨Z1447,(R Z5190 u120 120),Z1447,Z1447⟩,⟨(R (R Z2399 u102 102) u106 106),Z5919,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3265 63),Z6751,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3555,Z6970,(R u65 Z118 65)⟩,⟨(R Z913 u84 84),Z4708,(R Z7681 u44 44),(R Z913 u84 84)⟩,⟨Z1765,(R (R (R (R Z5282 u20 20) u84 84) u102 102) u120 120),Z1765,Z1765⟩,⟨(R (R Z2699 u84 84) u120 120),Z6159,(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩⟩,⟨⟨(R u15 Z314 15),Z3722,(R Z7107 u94 94),(R u15 Z314 15)⟩,⟨Z1181,(R (R (R (R Z4928 u20 20) u76 76) u84 84) u102 102),(R Z7836 u44 44),Z1181⟩,⟨Z1933,(R Z5455 u102 102),Z1933,Z1933⟩,⟨Z2988,Z6419,Z2988,Z2988⟩⟩,⟨⟨(R Z506 u76 76),Z4018,Z7228,(R Z506 u76 76)⟩,⟨(R Z1336 u94 94),(R Z5085 u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u112 Z2273 112),(R (R Z5673 u102 102) u106 106),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u63 Z3128 63),Z6618,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z710,(R (R Z4231 u20 20) u84 84),Z7444,Z710⟩,⟨Z1503,(R (R Z5210 u20 20) u84 84),Z1503,Z1503⟩,⟨(R u49 Z2515 49),Z5990,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3323,Z6819,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,(R Z6851 u44 44),(R u65 Z19 65)⟩,⟨(R u15 Z741 15),(R Z4344 u106 106),(R Z7580 u94 94),(R u15 Z741 15)⟩,⟨Z1525,(R (R (R Z5232 u20 20) u84 84) u120 120),Z1525,Z1525⟩,⟨Z2541,Z6039,Z2541,Z2541⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3615,Z6997,(R (R Z192 u76 76) u84 84)⟩,⟨Z1032,(R (R Z4773 u20 20) u84 84),(R Z7720 u94 94),Z1032⟩,⟨Z1818,(R (R (R Z5310 u20 20) u84 84) u120 120),Z1818,Z1818⟩,⟨(R (R u118 (R Z2802 u102 102) 118) u120 120),Z6219,(R (R u118 (R Z2802 u102 102) 118) u120 120),(R (R u118 (R Z2802 u102 102) 118) u120 120)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3800,(R Z7132 u44 44),(R (R Z379 u24 24) u40 40)⟩,⟨Z1262,(R (R Z4970 u76 76) u102 102),Z1262,Z1262⟩,⟨(R u112 (R u104 Z2074 104) 112),(R Z5539 u120 120),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R u63 Z3037 63),Z6483,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z576,(R Z4092 u76 76),Z7266,Z576⟩,⟨Z1388,Z5136,Z1388,Z1388⟩,⟨Z2339,(R Z5760 u102 102),Z2339,Z2339⟩,⟨(R Z3203 u54 54),Z6691,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3456,Z6895,(R u1 Z36 1)⟩,⟨(R u15 Z764 15),Z4496,Z7629,(R u15 Z764 15)⟩,⟨Z1629,(R (R Z5250 u20 20) u84 84),Z1629,Z1629⟩,⟨(R u113 Z2577 113),(R Z6082 u44 44),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3651,(R Z7030 u44 44),(R u65 Z238 65)⟩,⟨Z1076,(R Z4831 u106 106),(R Z7754 u44 44),Z1076⟩,⟨Z1858,(R Z5356 u106 106),Z1858,Z1858⟩,⟨(R (R Z2880 u40 40) u54 54),Z6278,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R u1 Z420 1),Z3859,Z7162,(R u1 Z420 1)⟩,⟨Z1293,(R (R (R Z5022 u76 76) u102 102) u106 106),Z1293,Z1293⟩,⟨Z2142,(R (R Z5569 u106 106) u120 120),Z2142,Z2142⟩,⟨(R Z3094 u44 44),Z6535,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z647 79),Z4160,Z7331,(R u79 Z647 79)⟩,⟨(R Z1416 u20 20),(R Z5160 u102 102),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2366,(R (R Z5801 u102 102) u106 106),Z2366,Z2366⟩,⟨(R u63 Z3247 63),Z6731,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,Z6922,(R u65 Z68 65)⟩,⟨Z864,(R Z4620 u102 102),Z7652,Z864⟩,⟨Z1723,(R (R (R Z5268 u20 20) u84 84) u102 102),Z1723,Z1723⟩,⟨Z2652,Z6130,Z2652,Z2652⟩⟩,⟨⟨Z287,Z3688,Z7062,Z287⟩,⟨(R u118 Z1121 118),(R Z4907 u76 76),Z7791,(R u118 Z1121 118)⟩,⟨Z1893,Z5392,Z1893,Z1893⟩,⟨(R u113 Z2955 113),Z6326,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z472,Z3883,Z7198,Z472⟩,⟨Z1311,(R (R Z5067 u20 20) u84 84),Z1311,Z1311⟩,⟨Z2219,(R (R Z5618 u102 102) u106 106),Z2219,Z2219⟩,⟨Z3114,Z6579,Z3114,Z3114⟩⟩,⟨⟨Z689,(R (R Z4212 u20 20) u84 84),Z7422,Z689⟩,⟨Z1470,(R (R Z5196 u20 20) u84 84),Z1470,Z1470⟩,⟨(R u112 (R u104 Z2491 104) 112),Z5958,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨(R u63 Z3271 63),(R Z6759 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,Z6974,(R u65 Z129 65)⟩,⟨Z934,(R Z4740 u76 76),(R Z7689 u94 94),Z934⟩,⟨Z1787,(R (R Z5286 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u49 Z2718 49),Z6182,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3737,Z7112,(R u79 Z331 79)⟩,⟨(R u88 Z1222 88),(R (R (R Z4932 u20 20) u76 76) u84 84),(R Z7845 u44 44),(R u88 Z1222 88)⟩,⟨(R (R Z1950 u40 40) u54 54),(R Z5466 u106 106),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨Z2992,Z6438,Z2992,Z2992⟩⟩,⟨⟨(R Z510 u106 106),Z4032,(R Z7238 u94 94),(R Z510 u106 106)⟩,⟨Z1341,Z5102,Z1341,Z1341⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5705 u120 120),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3152 127),(R Z6654 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z719,(R (R (R Z4241 u20 20) u84 84) u120 120),Z7450,Z719⟩,⟨Z1507,(R (R Z5214 u20 20) u84 84),Z1507,Z1507⟩,⟨(R u49 Z2524 49),Z5998,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z6825,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,Z6870,(R u65 Z23 65)⟩,⟨(R u79 Z745 79),Z4428,(R Z7587 u94 94),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5236 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z6054,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3619,Z7006,(R u1 Z200 1)⟩,⟨Z1046,(R (R Z4778 u20 20) u84 84),(R (R Z7726 u44 44) u94 94),Z1046⟩,⟨Z1834,Z5328,Z1834,Z1834⟩,⟨Z2806,Z6231,Z2806,Z2806⟩⟩,⟨⟨(R u88 Z391 88),Z3827,Z7137,(R u88 Z391 88)⟩,⟨Z1268,(R Z4977 u76 76),Z1268,Z1268⟩,⟨Z2087,Z5543,Z2087,Z2087⟩,⟨(R u127 Z3051 127),(R Z6495 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4104 u76 76),Z7271,(R Z588 u44 44)⟩,⟨Z1393,(R Z5141 u106 106),Z1393,Z1393⟩,⟨(R Z2343 u111 111),(R (R Z5771 u106 106) u120 120),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u118 Z3217 118),Z6706,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,Z6901,(R u1 Z40 1)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4556 u102 102),(R Z7637 u94 94),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u88 Z1650 88),(R (R (R Z5255 u20 20) u84 84) u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2610 49),Z6090,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z251,Z3665,Z7041,Z251⟩,⟨Z1093,(R Z4852 u106 106),(R Z7759 u44 44),Z1093⟩,⟨(R u104 Z1862 104),Z5363,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6291,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z434 65),Z3863,Z7167,(R u65 Z434 65)⟩,⟨Z1297,(R (R Z5028 u76 76) u102 102),Z1297,Z1297⟩,⟨Z2146,Z5587,Z2146,Z2146⟩,⟨Z3099,Z6547,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z658 79),(R Z4180 u120 120),(R (R Z7348 u44 44) u94 94),(R u79 Z658 79)⟩,⟨Z1427,(R Z5165 u106 106),Z1427,Z1427⟩,⟨(R Z2370 u48 48),(R Z5822 u106 106),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3252 127),Z6738,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z87,Z3522,Z6938,Z87⟩,⟨(R Z886 u20 20),(R Z4640 u120 120),Z7657,(R Z886 u20 20)⟩,⟨Z1735,(R (R Z5272 u20 20) u84 84),Z1735,Z1735⟩,⟨(R Z2671 u20 20),Z6139,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R Z297 u102 102),Z3704,(R Z7071 u94 94),(R Z297 u102 102)⟩,⟨(R Z1153 u24 24),(R (R Z4918 u76 76) u120 120),Z7804,(R Z1153 u24 24)⟩,⟨Z1911,Z5421,Z1911,Z1911⟩,⟨Z2965,Z6338,Z2965,Z2965⟩⟩,⟨⟨Z480,Z3934,(R Z7216 u94 94),Z480⟩,⟨Z1322,(R (R Z5072 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2229,(R Z5650 u120 120),Z2229,Z2229⟩,⟨Z3118,Z6590,Z3118,Z3118⟩⟩,⟨⟨Z694,(R (R (R Z4218 u20 20) u84 84) u102 102),(R Z7429 u44 44),Z694⟩,⟨Z1492,(R (R Z5200 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u112 (R u104 Z2497 104) 112),Z5966,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨(R u127 Z3294 127),(R Z6782 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z146,Z3578,Z6979,Z146⟩,⟨Z960,Z4754,(R Z7694 u94 94),Z960⟩,⟨Z1796,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1796,Z1796⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6191 u94 94),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3745,Z7117,(R u79 Z341 79)⟩,⟨(R (R u88 Z1232 88) u120 120),(R Z4939 u76 76),(R (R u88 Z1232 88) u120 120),(R (R u88 Z1232 88) u120 120)⟩,⟨(R Z2001 u40 40),Z5510,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3004,(R Z6450 u94 94),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z518 15),(R Z4052 u76 76),(R Z7245 u94 94),(R u15 Z518 15)⟩,⟨Z1355,(R Z5106 u102 102),Z1355,Z1355⟩,⟨Z2304,Z5715,Z2304,Z2304⟩,⟨(R u127 Z3163 127),Z6662,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4246 u20 20) u84 84),(R Z7463 u44 44),(R Z723 u94 94)⟩,⟨Z1511,(R (R (R Z5219 u20 20) u84 84) u120 120),Z1511,Z1511⟩,⟨(R u113 Z2528 113),(R Z6011 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3355,(R Z6831 u94 94),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R Z6877 u44 44),(R u65 Z27 65)⟩,⟨(R u79 Z751 79),(R Z4444 u106 106),Z7604,(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),Z6062,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z218,Z3635,Z7013,Z218⟩,⟨Z1057,(R (R Z4783 u20 20) u84 84),Z7733,Z1057⟩,⟨(R u104 Z1849 104),(R Z5337 u120 120),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u63 Z2820 63),(R Z6250 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u104 Z397 104),Z3831,Z7142,(R u104 Z397 104)⟩,⟨Z1285,(R Z4989 u76 76),Z1285,Z1285⟩,⟨Z2107,Z5550,Z2107,Z2107⟩,⟨(R u127 Z3062 127),(R (R Z6514 u44 44) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z618,(R (R Z4122 u20 20) u84 84),Z7282,Z618⟩,⟨Z1398,(R Z5148 u102 102),Z1398,Z1398⟩,⟨Z2348,(R (R Z5789 u102 102) u106 106),Z2348,Z2348⟩,⟨(R u63 Z3233 63),Z6716,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,Z6909,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4572,(R Z7642 u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5259 u20 20) u84 84) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),Z6102,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z267,Z3672,Z7047,Z267⟩,⟨(R u88 Z1103 88),(R Z4868 u102 102),Z7765,(R u88 Z1103 88)⟩,⟨Z1871,Z5372,Z1871,Z1871⟩,⟨(R u49 Z2921 49),(R Z6306 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3873,(R Z7177 u94 94),(R u65 Z446 65)⟩,⟨Z1301,(R (R Z5059 u20 20) u84 84),Z1301,Z1301⟩,⟨Z2156,(R Z5599 u102 102),Z2156,Z2156⟩,⟨Z3106,Z6555,Z3106,Z3106⟩⟩,⟨⟨Z671,(R (R Z4196 u20 20) u84 84),(R Z7357 u44 44),Z671⟩,⟨(R Z1443 u76 76),(R (R Z5175 u106 106) u120 120),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u112 Z2377 112),Z5879,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3257 127),Z6744,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,Z6943,(R u1 Z104 1)⟩,⟨Z907,Z4674,Z7674,Z907⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z5277 u20 20) u84 84) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z6151 u44 44),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩⟩,⟨⟨(R u15 Z302 15),Z3716,Z7098,(R u15 Z302 15)⟩,⟨(R u88 Z1159 88),(R (R (R Z4924 u20 20) u76 76) u84 84),Z7812,(R u88 Z1159 88)⟩,⟨(R Z1920 u102 102),(R Z5434 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2979,(R Z6406 u94 94),Z2979,Z2979⟩⟩,⟨⟨Z484,Z4002,Z7223,Z484⟩,⟨Z1329,Z5077,Z1329,Z1329⟩,⟨(R Z2237 u111 111),Z5661,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3122,Z6607,Z3122,Z3122⟩⟩,⟨⟨Z702,(R (R Z4224 u20 20) u84 84),(R (R Z7439 u44 44) u94 94),Z702⟩,⟨(R Z1496 u94 94),(R (R (R Z5205 u20 20) u84 84) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2509 49),Z5982,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,(R Z6788 u44 44),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3591,(R (R Z6987 u44 44) u94 94),(R Z164 u20 20)⟩,⟨(R Z964 u84 84),Z4760,(R Z7702 u94 94),(R Z964 u84 84)⟩,⟨Z1808,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1808,Z1808⟩,⟨(R u113 Z2739 113),Z6199,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z349,Z3763,(R Z7122 u94 94),Z349⟩,⟨Z1236,(R Z4952 u76 76),Z1236,Z1236⟩,⟨(R u104 Z2007 104),Z5520,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3013,Z6458,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z550 79),(R Z4060 u76 76),Z7251,(R u79 Z550 79)⟩,⟨Z1366,(R Z5112 u120 120),Z1366,Z1366⟩,⟨Z2319,(R (R Z5722 u102 102) u120 120),Z2319,Z2319⟩,⟨Z3175,(R Z6674 u44 44),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z730 15),(R Z4280 u102 102),Z7476,(R u15 Z730 15)⟩,⟨Z1515,(R (R Z5223 u20 20) u84 84),Z1515,Z1515⟩,⟨(R u113 Z2532 113),Z6019,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3372,(R Z6836 u94 94),Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37808 ok37808)
