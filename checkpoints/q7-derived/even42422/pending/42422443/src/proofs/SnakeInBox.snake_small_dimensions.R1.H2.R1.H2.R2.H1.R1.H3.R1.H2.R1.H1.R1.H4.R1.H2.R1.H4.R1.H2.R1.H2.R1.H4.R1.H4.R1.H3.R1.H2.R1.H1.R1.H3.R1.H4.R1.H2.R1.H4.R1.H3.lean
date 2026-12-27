import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s28382 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008895937198424092) (lf 882808885621522480) (lf 57349)) (node (lf 62126769446959) (lf 85769960620060) (lf 62126769446959) (lf 62126769446959)) (node (lf 15034138836) (lf 105012755988492) (lf 15034138836) (lf 15034138836)) (node (lf 14020102025499227422780) (lf 120952453464072) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 13624500363) (lf 131954482479158) (lf 8117504248913009967172) (lf 13624500363)) (node (lf 532543) (lf 1008922871206674472) (lf 532543) (lf 532543)) (node (lf 1827031) (lf 122608834625572) (lf 1827031) (lf 1827031)) (node (lf 3244301) (lf 882782497342357516) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 981902379597906006) (lf 1269787) (lf 1269787)) (node (lf 99740291233317385788735498) (lf 9298167921729048674362) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1908841) (lf 127556167467056) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 936846584397053972) (lf 3162439) (lf 3162439))) (node (node (lf 1400995) (lf 8265069165716397735952) (lf 1400995) (lf 1400995)) (node (lf 132505178595473) (lf 8265123247394833252438) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194321) (lf 1044950575089516626) (lf 16175194321) (lf 16175194321)) (node (lf 3408249) (lf 945866977925742628) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1204363) (lf 113262784528424) (lf 936859778536783920) (lf 1204363)) (node (lf 16308986035) (lf 9298140883638609985564) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029675210) (lf 1004423672578670604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056879) (lf 1044942872669356040) (lf 1056879) (lf 1056879))) (node (node (lf 3154239499) (lf 107214866939962) (lf 9002947965552190685254) (lf 3154239499)) (node (lf 1630403) (lf 837765192497971246) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 134155384815652) (lf 876647) (lf 876647)) (node (lf 3522845) (lf 7674728317161321299980) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 1135030262339436640) (lf 1286173) (lf 1286173)) (node (lf 6241689613) (lf 981902372551442496) (lf 6241689613) (lf 6241689613)) (node (lf 16108036326) (lf 990896933999181884) (lf 16108036326) (lf 16108036326)) (node (lf 3342673) (lf 990900775847247892) (lf 3342673) (lf 3342673))) (node (node (lf 1035923583015338118) (lf 9298239956233342550032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102158438020456222074355730) (lf 12818571300) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315731) (lf 936825693675814920) (lf 16846315731) (lf 16846315731)) (node (lf 3408255) (lf 882796790993518630) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4630814725) (lf 878304193596047406) (lf 7674728338052042227762) (lf 4630814725)) (node (lf 67624059232299) (lf 113254932594728) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510321749) (lf 105015977410580) (lf 6510321749) (lf 6510321749)) (node (lf 2023615) (lf 1098992666072973320) (lf 2023615) (lf 2023615))) (node (node (lf 26940249612297) (lf 10939727936) (lf 9002956978249003581520) (lf 26940249612297)) (node (lf 56630687883271) (lf 1135002771931070510) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990851) (lf 1044940128051331110) (lf 1990851) (lf 1990851)) (node (lf 3260715) (lf 8560226075896518934540) (lf 3260715) (lf 3260715))) (node (node (lf 103364630364300) (lf 783705503087001616) (lf 103364630364300) (lf 103364630364300)) (node (lf 113813078204559) (lf 981901273039798344) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974501) (lf 1044942878508122180) (lf 1974501) (lf 1974501)) (node (lf 3490139) (lf 1098999263142838292) (lf 3490139) (lf 3490139))) (node (node (lf 10994736874783047434250) (lf 783712101364776988) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327135158341) (lf 14965571592) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513980628) (lf 134148203380744) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 89619861864464) (lf 8117450189224807006246) (lf 89619861864464) (lf 89619861864464)))) (node (node (node (lf 79791760605864921497911300) (lf 1080971124630487086) (lf 9002956967253887303740) (lf 79791760605864921497911300)) (node (lf 68723839311931) (lf 123151745286184) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218709) (lf 127556167467028) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050849) (lf 1044912086343385100) (lf 17249050849) (lf 17249050849))) (node (node (lf 3422724115) (lf 954876383787122766) (lf 3422724115) (lf 3422724115)) (node (lf 57729796874311) (lf 123151745351734) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 105015977410608) (lf 16443547845) (lf 16443547845)) (node (lf 3359035) (lf 91262686642196) (lf 3359035) (lf 3359035))) (node (node (lf 1826971) (lf 9297942718657935556624) (lf 1826971) (lf 1826971)) (node (lf 62128917192783) (lf 1135039055815114824) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943823) (lf 936859785985917002) (lf 16040943823) (lf 16040943823)) (node (lf 3211625) (lf 134148203610148) (lf 3211625) (lf 3211625))) (node (node (lf 61026184060967) (lf 7896044218846057807900) (lf 61026184060967) (lf 61026184060967)) (node (lf 16443416773) (lf 122609505796104) (lf 16443416773) (lf 16443416773)) (node (lf 8389615707) (lf 909818389160312840) (lf 8389615707) (lf 8389615707)) (node (lf 107212853018652) (lf 7674692304856976687146) (lf 107212853018652) (lf 107212853018652))))) (node (node (node (node (lf 155655) (lf 107212853674012) (lf 990895278289027120) (lf 155655)) (node (lf 62125695639569) (lf 8855364982673246896156) (lf 62125695639569) (lf 62125695639569)) (node (lf 104576584825608357357961290) (lf 105012756086796) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599005) (lf 990889780730806280) (lf 16980599005) (lf 16980599005))) (node (node (lf 1140957189) (lf 107214866481210) (lf 8560235113882099269700) (lf 1140957189)) (node (lf 1564859) (lf 1008923970718318632) (lf 1564859) (lf 1564859)) (node (lf 12986944728738600452128) (lf 114362027737124) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457297) (lf 990868890009862156) (lf 3457297) (lf 3457297))) (node (node (lf 6107127827) (lf 117660831383638) (lf 6107127827) (lf 6107127827)) (node (lf 1053955576127045770) (lf 123151745351744) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528037642313) (lf 882803389875388466) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244363) (lf 936852081955274772) (lf 3244363) (lf 3244363))) (node (node (lf 10773348921001831055364) (lf 8855391997673941401616) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131955422773392) (lf 8855446079352376918102) (lf 131955422773392) (lf 131955422773392)) (node (lf 1153054011731804368) (lf 1098993765584724050) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3539321) (lf 945870276460675108) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597587) (lf 123156241842216) (lf 945870276460675120) (lf 1597587)) (node (lf 2007219) (lf 837765192095219752) (lf 2007219) (lf 2007219)) (node (lf 9224371956382669815962) (lf 1098983321835044876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 945864778902454280) (lf 974959) (lf 974959))) (node (node (lf 9731956871) (lf 13086818368) (lf 9003056051943247773766) (lf 9731956871)) (node (lf 5704851525) (lf 837765196256067630) (lf 5704851525) (lf 5704851525)) (node (lf 1892581) (lf 1004400584578973734) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 9002893890470824935436) (lf 3178789) (lf 3178789))) (node (node (lf 33537319477269) (lf 1135039058432458864) (lf 33537319477269) (lf 33537319477269)) (node (lf 1695823) (lf 1080987063388209216) (lf 1695823) (lf 1695823)) (node (lf 7181262891) (lf 891820484734795844) (lf 7181262891) (lf 7181262891)) (node (lf 3293523) (lf 945866977925742612) (lf 3293523) (lf 3293523))) (node (node (lf 57727112241189) (lf 85766202261532) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361377491) (lf 105015977697340) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 1098955282677071880) (lf 2007157) (lf 2007157)) (node (lf 95668450910254) (lf 990883183661023270) (lf 95668450910254) (lf 95668450910254)))) (node (node (node (lf 2617319431) (lf 107214061240366) (lf 7453367414664683094076) (lf 2617319431)) (node (lf 94905178124558541550600218) (lf 138546787041320) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321693) (lf 108864469516308) (lf 6510321693) (lf 6510321693)) (node (lf 2105473) (lf 1044956066809085960) (lf 2105473) (lf 2105473))) (node (node (lf 82209907429028706310520840) (lf 113262784528456) (lf 8560280157574954451026) (lf 82209907429028706310520840)) (node (lf 127008023109831) (lf 9298167915131978907694) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 105014769352746) (lf 1876069) (lf 1876069)) (node (lf 3506479) (lf 9002956940865608237068) (lf 3506479) (lf 3506479))) (node (node (lf 120958896808076) (lf 927820693310341136) (lf 120958896808076) (lf 120958896808076)) (node (lf 8191291231262545068174) (lf 1135023662652096584) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 1098986069003329604) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 882796790993436708) (lf 3408225) (lf 3408225))) (node (node (lf 12550758539) (lf 7895990175650529263644) (lf 12550758539) (lf 12550758539)) (node (lf 51132995510293) (lf 12818186248) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 107756703219720) (lf 7986667575) (lf 7986667575)) (node (lf 927848735286345744) (lf 8560181054193896308774) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 2885787659) (lf 1135014320159031342) (lf 7453376426261984362564) (lf 2885787659)) (node (lf 1423205656265465884) (lf 113254932742184) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1135030266232520916) (lf 134155384815636) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3187075) (lf 882782497342259212) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 1008919579315667022) (lf 14161240211) (lf 14161240211)) (node (lf 44535120437257) (lf 1135030259721961526) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 122608700391472) (lf 7449927751) (lf 7449927751)) (node (lf 3350935) (lf 945847186716147732) (lf 3350935) (lf 3350935))) (node (node (lf 2214830097) (lf 79169669562384) (lf 2214830097) (lf 2214830097)) (node (lf 7583965257) (lf 8265105228598277226574) (lf 7583965257) (lf 7583965257)) (node (lf 16040714415) (lf 1004423676739420234) (lf 16040714415) (lf 16040714415)) (node (lf 3375473) (lf 1044938474622779428) (lf 3375473) (lf 3375473))) (node (node (lf 91277957943850287122137102) (lf 954848888547180572) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12618104422856248672326) (lf 120959097602056) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980598971) (lf 1098969576328445960) (lf 16980598971) (lf 16980598971)) (node (lf 837759151358033948) (lf 8560172049193664806954) (lf 837759151358033948) (lf 837759151358033948))))) (node (node (node (node (lf 1138821) (lf 107214061027368) (lf 936856480001851440) (lf 1138821)) (node (lf 11216124835161333628944) (lf 8855392004271011168284) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 138003542139091) (lf 882782499154460684) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050845) (lf 990895278289027080) (lf 17249050845) (lf 17249050845))) (node (node (lf 10537246859) (lf 927848738104918074) (lf 9003056050843736145988) (lf 10537246859)) (node (lf 96718788228421268288176160) (lf 1135026961187029032) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15101305041) (lf 122609640030244) (lf 15101305041) (lf 15101305041)) (node (lf 3195157) (lf 7231970430594467725324) (lf 3195157) (lf 3195157))) (node (node (lf 12550643867) (lf 1080983768276009050) (lf 12550643867) (lf 12550643867)) (node (lf 6241787979) (lf 954876376337989696) (lf 6241787979) (lf 6241787979)) (node (lf 108807751488355205487820872) (lf 990896933328093234) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440973) (lf 891820483057057812) (lf 3440973) (lf 3440973))) (node (node (lf 30239724216359) (lf 963849493148254224) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 9298239994716249522262) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 1099005865245966440) (lf 8255332435) (lf 8255332435)) (node (lf 3391869) (lf 990907372917112868) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1409359877) (lf 10939727912) (lf 990907372917112880) (lf 1409359877)) (node (lf 30239992635415) (lf 963865983540641832) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057755) (lf 105014500835348) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 936859778536783880) (lf 2105591) (lf 2105591))) (node (node (lf 13892706443) (lf 116561319460928) (lf 9002947967751213940810) (lf 13892706443)) (node (lf 125358554259650) (lf 1008901980485582894) (lf 125358554259650) (lf 125358554259650)) (node (lf 1876131) (lf 1004410480183771174) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 9002902897670079692812) (lf 3309861) (lf 3309861))) (node (node (lf 51131384569869) (lf 702640709391581200) (lf 51131384569869) (lf 51131384569869)) (node (lf 100949364644900102929465358) (lf 1135039055815114816) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925291) (lf 1004413780731969604) (lf 1925291) (lf 1925291)) (node (lf 3408215) (lf 945870276460675092) (lf 3408215) (lf 3408215))) (node (node (lf 26940786647049) (lf 963856087935942684) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043744303020015894674) (lf 127556167467103) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724918087124272316500) (lf 103358119706632) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 878287698908119056) (lf 7453331373773036159014) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 13355835527) (lf 954870335063883822) (lf 9002893916859104002108) (lf 13355835527)) (node (lf 138001260109979) (lf 1008908577555300392) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718556701) (lf 122609103093780) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067521) (lf 765688905285664780) (lf 8658067521) (lf 8658067521))) (node (node (lf 114908697059469) (lf 119859854393416) (lf 114908697059469) (lf 114908697059469)) (node (lf 1035945575865442498) (lf 954865381221548086) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852564549) (lf 882798991828877354) (lf 7852564549) (lf 7852564549)) (node (lf 3227955) (lf 103358119837716) (lf 3227955) (lf 3227955))) (node (node (lf 778273) (lf 79172890591248) (lf 778273) (lf 778273)) (node (lf 1712209) (lf 1135024762163740744) (lf 1712209) (lf 1712209)) (node (lf 7449960527) (lf 1004418178912763974) (lf 7449960527) (lf 7449960527)) (node (lf 3514795) (lf 1044926379994693668) (lf 3514795) (lf 3514795))) (node (node (lf 1548459) (lf 837755296490635292) (lf 1548459) (lf 1548459)) (node (lf 14832804051) (lf 107758515421192) (lf 14832804051) (lf 14832804051)) (node (lf 66528440393833) (lf 115454224138248) (lf 66528440393833) (lf 66528440393833)) (node (lf 1008895936393117712) (lf 8560226090190170095654) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 80396297311661228071944203) (lf 113262784528438) (lf 8560181070686570725444) (lf 80396297311661228071944203)) (node (lf 12685107357) (lf 123151745351720) (lf 12685107357) (lf 12685107357)) (node (lf 1135030266232471708) (lf 12818186276) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3326211) (lf 990868890009763852) (lf 3326211) (lf 3326211))) (node (node (lf 10182981046450943836164) (lf 1135020368882270286) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12101532530700077023240) (lf 1080966172667084858) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15638257863) (lf 111057050353712) (lf 15638257863) (lf 15638257863)) (node (lf 3473729) (lf 103358119936020) (lf 3473729) (lf 3473729))) (node (node (lf 6509830161) (lf 79172890787856) (lf 6509830161) (lf 6509830161)) (node (lf 7583965201) (lf 8265123242996786741326) (lf 7583965201) (lf 7583965201)) (node (lf 62129454063665) (lf 1098989367538212938) (lf 62129454063665) (lf 62129454063665)) (node (lf 3506545) (lf 936856480001851428) (lf 3506545) (lf 3506545))) (node (node (lf 1071961176664260774) (lf 85769960554524) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134471) (lf 127550328922120) (lf 14430134471) (lf 14430134471)) (node (lf 16846250171) (lf 990885382684229640) (lf 16846250171) (lf 16846250171)) (node (lf 107212853280796) (lf 9002920928561263624234) (lf 107212853280796) (lf 107212853280796))))) (node (node (node (node (lf 1138823) (lf 4295295011) (lf 1098986069003108400) (lf 1138823)) (node (lf 11289668611578869858322) (lf 8265105201110486532124) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003407855819) (lf 945860934504169484) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664395965) (lf 909834881834975240) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 702640716170477700) (lf 1008908582051905594) (lf 9002920943954426413126) (lf 702640716170477700)) (node (lf 581699) (lf 131949449314344) (lf 581699) (lf 581699)) (node (lf 843877) (lf 127556167467044) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 8117414146134136815628) (lf 3375389) (lf 3375389))) (node (node (lf 12550627467) (lf 1135026965952036954) (lf 12550627467) (lf 12550627467)) (node (lf 6241738765) (lf 981901273039798336) (lf 6241738765) (lf 6241738765)) (node (lf 131957033582820) (lf 891817742196850748) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408207) (lf 1044942872669356052) (lf 3408207) (lf 3408207))) (node (node (lf 88859811120685952419553314) (lf 8855446040869469945872) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 102158438020456222141603906) (lf 1080983765390327898) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662547) (lf 76969035268104) (lf 16443662547) (lf 16443662547)) (node (lf 3506557) (lf 1098999263142838308) (lf 3506557) (lf 3506557)))) (node (node (node (lf 2483134469) (lf 138551552344104) (lf 1098999263142838320) (lf 2483134469)) (node (lf 11437512784544503578646) (lf 1135002771930857512) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398294557) (lf 12818186260) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 1098989367538040840) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 123156241842240) (lf 8560280153176907939914) (lf 1187857)) (node (lf 1026937276495052932) (lf 954858784151896110) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892515) (lf 1004418176765280294) (lf 1892515) (lf 1892515)) (node (lf 3424553) (lf 8560199054298754662412) (lf 3424553) (lf 3424553))) (node (node (lf 85837127663781805736280076) (lf 702640711539064848) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 114912858300559) (lf 1080977167783411784) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772246187) (lf 1004418178778546244) (lf 15772246187) (lf 15772246187)) (node (lf 3539287) (lf 990907372917112852) (lf 3539287) (lf 3539287))) (node (node (lf 10920940892388331929636) (lf 85769960357916) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1744981) (lf 12817956872) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 114354578161672) (lf 16443662549) (lf 16443662549)) (node (lf 878297594512916496) (lf 9002857875967457067046) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 40133315338245) (lf 981891932828155950) (lf 7674755365147364638780) (lf 40133315338245)) (node (lf 9224227824150619963546) (lf 4832362536) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890977949) (lf 115455096930324) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969249) (lf 909804095509004300) (lf 8657969249) (lf 8657969249))) (node (node (lf 13959831692) (lf 131954482479176) (lf 13959831692) (lf 13959831692)) (node (lf 8486466157489704943750) (lf 123151745286198) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443580645) (lf 990896932791222314) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 115454224138260) (lf 3359031) (lf 3359031))) (node (node (lf 778263) (lf 7822203192758487072784) (lf 778263) (lf 778263)) (node (lf 5436465169) (lf 1080987063388209224) (lf 5436465169) (lf 5436465169)) (node (lf 16175194347) (lf 1044943978019749958) (lf 16175194347) (lf 16175194347)) (node (lf 3260771) (lf 111055640854564) (lf 3260771) (lf 3260771))) (node (node (lf 1433647) (lf 1008892084880850972) (lf 1433647) (lf 1433647)) (node (lf 134705007206611) (lf 111063492804616) (lf 134705007206611) (lf 134705007206611)) (node (lf 1693423836756623464) (lf 91262686642184) (lf 1693423836756623464) (lf 1693423836756623464)) (node (lf 107212048367632) (lf 846770192460939306) (lf 107212048367632) (lf 107212048367632)))) (node (node (node (lf 13624254603) (lf 119859854393398) (lf 8117477227315245695044) (lf 13624254603)) (node (lf 2072765) (lf 1008919572671741992) (lf 2072765) (lf 2072765)) (node (lf 778327) (lf 107764957872164) (lf 778327) (lf 778327)) (node (lf 3260681) (lf 7231871351402665394188) (lf 3260681) (lf 3260681))) (node (node (lf 1243039678521843716) (lf 1008922877850550356) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 5302214667) (lf 8043744288718243676218) (lf 5302214667) (lf 5302214667)) (node (lf 16577781959) (lf 115461539381296) (lf 16577781959) (lf 16577781959)) (node (lf 3178821) (lf 115454224236564) (lf 3178821) (lf 3178821))) (node (node (lf 319523) (lf 1008885487811231760) (lf 319523) (lf 319523)) (node (lf 62128917192721) (lf 8265105231896812109908) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577380161132323012656) (lf 1044957723055947856) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3309941) (lf 1098986069003108388) (lf 3309941) (lf 3309941))) (node (node (lf 35737416622121) (lf 963856087936204828) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101255893) (lf 134155384815624) (lf 15101255893) (lf 15101255893)) (node (lf 68727329235005) (lf 107756703318024) (lf 68727329235005) (lf 68727329235005)) (node (lf 963859940924637212) (lf 9003001993354556440618) (lf 963859940924637212) (lf 963859940924637212)))))) (node (node (node (node (node (lf 90117) (lf 1008913529384468508) (lf 891816085010481200) (lf 90117)) (node (lf 62125695688721) (lf 1134992876326420508) (lf 62125695688721) (lf 62125695688721)) (node (lf 1794139) (lf 76972189581324) (lf 1794139) (lf 1794139)) (node (lf 14020102025498824769596) (lf 127550328537096) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1155085) (lf 138549404860470) (lf 8560226106682844512324) (lf 1155085)) (node (lf 516155) (lf 1080980466318344232) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 111063492804644) (lf 1827023) (lf 1827023)) (node (lf 3260685) (lf 909804095509233676) (lf 3260685) (lf 3260685))) (node (node (lf 1946378251) (lf 1008923975214694486) (lf 1946378251) (lf 1946378251)) (node (lf 129207314800843) (lf 113254932742208) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500755017) (lf 134153237332016) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424585) (lf 882808885621522452) (lf 3424585) (lf 3424585))) (node (node (lf 1466531) (lf 7896161305839299887120) (lf 1466531) (lf 1466531)) (node (lf 132506252353681) (lf 8855419057754612645974) (lf 132506252353681) (lf 132506252353681)) (node (lf 17248952553) (lf 1044950569250971730) (lf 17248952553) (lf 17248952553)) (node (lf 3424633) (lf 990902974870536228) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1335435) (lf 117660831105064) (lf 945866977925742640) (lf 1335435)) (node (lf 16308920467) (lf 8855446047466539712540) (lf 16308920467) (lf 16308920467)) (node (lf 8191345281055680184474) (lf 1044940126306500620) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056863) (lf 1098986069003108360) (lf 1056863) (lf 1056863))) (node (node (lf 3154239495) (lf 1135009371618508858) (lf 8117513257211776352326) (lf 3154239495)) (node (lf 1663171) (lf 837765193034842158) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 860280998456541222) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 7748515293456293724172) (lf 3359007) (lf 3359007))) (node (node (lf 15944730714125) (lf 1135030264486920288) (lf 15944730714125) (lf 15944730714125)) (node (lf 1495245659191197764) (lf 1008923970718318656) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 16108036324) (lf 990895278490615868) (lf 16108036324) (lf 16108036324)) (node (lf 3162451) (lf 1044943972181000212) (lf 3162451) (lf 3162451))) (node (node (lf 126455045701766) (lf 783712100156768284) (lf 126455045701766) (lf 126455045701766)) (node (lf 120410953392339) (lf 105014501302310) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315699) (lf 945832893064773640) (lf 16846315699) (lf 16846315699)) (node (lf 3473791) (lf 891803990382477350) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221601413) (lf 95668450885678) (lf 8117450195821876772914) (lf 13221601413)) (node (lf 32439015923739) (lf 117653515976744) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057749) (lf 107764957872148) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958111) (lf 990907372917112840) (lf 1958111) (lf 1958111))) (node (node (lf 44533509398537) (lf 13087211584) (lf 8560280156475442823248) (lf 44533509398537)) (node (lf 98531217821735768226848834) (lf 8855392014166615818286) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990819) (lf 1044926379995160614) (lf 1990819) (lf 1990819)) (node (lf 3309867) (lf 9002947933666353479692) (lf 3309867) (lf 3309867))) (node (node (lf 120956816408716) (lf 837748699420753936) (lf 120956816408716) (lf 120956816408716)) (node (lf 131405532717199) (lf 1008922871206674504) (lf 131405532717199) (lf 131405532717199)) (node (lf 2072817) (lf 1044942872669577284) (lf 2072817) (lf 2072817)) (node (lf 3539291) (lf 1099005860212703252) (lf 3539291) (lf 3539291))) (node (node (lf 10994736881380117200906) (lf 783712101901647900) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 46734814781461) (lf 105014500835336) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 91262015537160) (lf 2023543) (lf 2023543)) (node (lf 107212047908880) (lf 8560172046994641551398) (lf 107212047908880) (lf 107212047908880)))) (node (node (node (lf 9740205152082650513412) (lf 95668451344430) (lf 8560280145480326545468) (lf 9740205152082650513412)) (node (lf 68723570860061) (lf 131948912050216) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890928797) (lf 127558314950676) (lf 123709890928797) (lf 123709890928797)) (node (lf 17248952545) (lf 1098955282677137420) (lf 17248952545) (lf 17248952545))) (node (node (lf 5570207763) (lf 963883583041880142) (lf 5570207763) (lf 5570207763)) (node (lf 44535120453641) (lf 1008919572671742006) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 103360468844592) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 846767993437601812) (lf 3506491) (lf 3506491))) (node (node (lf 1564815) (lf 1008885487811084304) (lf 1564815) (lf 1564815)) (node (lf 53331750412305) (lf 7896161339924160348238) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943791) (lf 1004417079669555274) (lf 16040943791) (lf 16040943791)) (node (lf 3309929) (lf 909830483788398628) (lf 3309929) (lf 3309929))) (node (node (lf 25841409253391) (lf 8264979100320919928860) (lf 25841409253391) (lf 25841409253391)) (node (lf 134705007206597) (lf 115461539381256) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615675) (lf 936839987327189000) (lf 8389615675) (lf 8389615675)) (node (lf 783715955829489692) (lf 7305793452179133595690) (lf 783715955829489692) (lf 783715955829489692))))) (node (node (node (node (lf 155659) (lf 1134996726765027356) (lf 1044938474622779440) (lf 155659)) (node (lf 62126769446929) (lf 9298086840443081441308) (lf 62126769446929) (lf 62126769446929)) (node (lf 104576584825608357357961242) (lf 860285394758287372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598973) (lf 882808885621522440) (lf 16980598973) (lf 16980598973))) (node (node (lf 1946296333) (lf 102265520717882) (lf 9002956971651933814852) (lf 1946296333)) (node (lf 1564847) (lf 1135024762163740712) (lf 1564847) (lf 1564847)) (node (lf 12987084341976450695200) (lf 122609505796132) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490065) (lf 1044912086343614476) (lf 3490065) (lf 3490065))) (node (node (lf 6107389979) (lf 1135024766928781398) (lf 6107389979) (lf 6107389979)) (node (lf 1053962173196812426) (lf 131948912115776) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66528037642281) (lf 1004411580500721714) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342667) (lf 990895278289027092) (lf 3342667) (lf 3342667))) (node (node (lf 10773348921001831055364) (lf 9298113855443775946768) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1080987069898670224) (lf 1008923972329013334) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1990771) (lf 1044956066809110620) (lf 1990771) (lf 1990771)) (node (lf 3187075) (lf 990906273405468708) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 123158389325864) (lf 990906273405468720) (lf 7158066364012550996100)) (node (lf 16443220147) (lf 95661806960680) (lf 16443220147) (lf 16443220147)) (node (lf 1810525) (lf 1098955282677751820) (lf 1810525) (lf 1810525)) (node (lf 974943) (lf 990900775847247880) (lf 974943) (lf 974943))) (node (node (lf 11745239183) (lf 113260637044800) (lf 7748569370736682729546) (lf 11745239183)) (node (lf 6778593349) (lf 9297996778346138517550) (lf 6778593349) (lf 6778593349)) (node (lf 1925349) (lf 860290894061338662) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 7453376395475658784780) (lf 3195173) (lf 3195173))) (node (node (lf 33537050976269) (lf 1135039060579942512) (lf 33537050976269) (lf 33537050976269)) (node (lf 44535523139655) (lf 123153356161088) (lf 44535523139655) (lf 44535523139655)) (node (lf 1958123) (lf 1004411581708681284) (lf 1958123) (lf 1958123)) (node (lf 3342675) (lf 990902974870536212) (lf 3342675) (lf 3342675))) (node (node (lf 26940786663433) (lf 85766739132444) (lf 26940786663433) (lf 26940786663433)) (node (lf 133605092909203) (lf 107764958093380) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329415253) (lf 2416082952) (lf 68727329415253) (lf 68727329415253)) (node (lf 102265520676922) (lf 1044926379994775590) (lf 102265520676922) (lf 102265520676922)))) (node (node (node (lf 4764803079) (lf 927837191689322542) (lf 7674728343549600366652) (lf 4764803079)) (node (lf 138001394393267) (lf 102258876825640) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057693) (lf 122608834625556) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067577) (lf 1098999263142838280) (lf 8658067577) (lf 8658067577))) (node (node (lf 82209907429036952849072140) (lf 116559171977288) (lf 9003002015344788996178) (lf 82209907429036952849072140)) (node (lf 118211393151111) (lf 1080959576134516782) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852597349) (lf 860285396771553322) (lf 7852597349) (lf 7852597349)) (node (lf 3244337) (lf 8560280119092047478796) (lf 3244337) (lf 3244337))) (node (node (lf 270363) (lf 954842291477217296) (lf 270363) (lf 270363)) (node (lf 8781650092566125297806) (lf 981902372551442504) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211047) (lf 1099000917779185732) (lf 7584211047) (lf 7584211047)) (node (lf 3440993) (lf 936839987327189028) (lf 3440993) (lf 3440993))) (node (node (lf 129205167055019) (lf 8264925057125391384604) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045589) (lf 105015306240008) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 108856349065224) (lf 16577880279) (lf 16577880279)) (node (lf 954870333050617872) (lf 7674755353052736733222) (lf 954870333050617872) (lf 954870333050617872)))) (node (node (node (lf 5033271307) (lf 102265520603190) (lf 7674737355146901635140) (lf 5033271307)) (node (lf 1548475) (lf 116553870278696) (lf 1548475) (lf 1548475)) (node (lf 1008927827197329564) (lf 105014500835364) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3219847) (lf 909804095509135372) (lf 3219847) (lf 3219847))) (node (node (lf 14161436819) (lf 1080977171206242382) (lf 14161436819) (lf 14161436819)) (node (lf 57729259970569) (lf 102259413745722) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 108864469516336) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 1098969576328445972) (lf 3375425) (lf 3375425))) (node (node (lf 4362346525) (lf 954842291477413904) (lf 4362346525) (lf 4362346525)) (node (lf 5436416017) (lf 8855401038958056620110) (lf 5436416017) (lf 5436416017)) (node (lf 8855513644349823500462) (lf 1044946177043005514) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3441009) (lf 1098981670956531748) (lf 3441009) (lf 3441009))) (node (node (lf 96218744414351) (lf 963856087936139292) (lf 96218744414351) (lf 96218744414351)) (node (lf 12617996332616565440534) (lf 120952655151112) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846315739) (lf 882798990016725000) (lf 16846315739) (lf 16846315739)) (node (lf 89620667170844) (lf 9002893906963499352106) (lf 89620667170844) (lf 89620667170844))))) (node (node (node (node (lf 1204357) (lf 10939187240) (lf 945863679390810160) (lf 1204357)) (node (lf 1466419) (lf 954848890963263516) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 1004410478438940684) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050813) (lf 1044938474622779400) (lf 17249050813) (lf 17249050813))) (node (node (lf 9731940485) (lf 954870335869190202) (lf 7674755370644922777670) (lf 9731940485)) (node (lf 11806492703664705503264) (lf 1080987063388209192) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 17248821469) (lf 120959097602084) (lf 17248821469) (lf 17248821469)) (node (lf 3277077) (lf 7453331359479384997900) (lf 3277077) (lf 3277077))) (node (node (lf 14698127515) (lf 1080983770423492698) (lf 14698127515) (lf 14698127515)) (node (lf 5436432397) (lf 963883575726948416) (lf 5436432397) (lf 5436432397)) (node (lf 108807751488355205487820840) (lf 1044957721042681906) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457357) (lf 936856480001851412) (lf 3457357) (lf 3457357))) (node (node (lf 56628540153895) (lf 9298122862643030704144) (lf 56628540153895) (lf 56628540153895)) (node (lf 50033618231379) (lf 8855446081551400173658) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 1099005867393450088) (lf 7718199347) (lf 7718199347)) (node (lf 3416479) (lf 1044950569250865188) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483101701) (lf 8053612584) (lf 1044950569250865200) (lf 2483101701)) (node (lf 65424633258023) (lf 1008901980485435432) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555816989) (lf 122606686879764) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 945866977925742600) (lf 2105583) (lf 2105583))) (node (node (lf 11745222791) (lf 117660831105088) (lf 8117513259410799607882) (lf 11745222791)) (node (lf 116561454579844) (lf 1080959575597252654) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925351) (lf 891817740720455718) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 7674755338759085572108) (lf 3326245) (lf 3326245))) (node (node (lf 85835946946058649289785356) (lf 6420169578360718196752) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 100949364644900102929432590) (lf 954876376337989704) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 1004417079266902084) (lf 16040943819) (lf 16040943819)) (node (lf 3424599) (lf 990906273405468692) (lf 3424599) (lf 3424599))) (node (node (lf 57727649128485) (lf 981870486713860124) (lf 57727649128485) (lf 57727649128485)) (node (lf 8929188018558074372242) (lf 105012755791880) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936101522781798484) (lf 107756703088648) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 89619861667856) (lf 7674692302657953431590) (lf 89619861667856) (lf 89619861667856)))) (node (node (node (lf 13356032135) (lf 963865988708352046) (lf 7674737350748855124028) (lf 13356032135)) (node (lf 7010609527555859234970) (lf 1080966172666970152) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369885) (lf 114362027737108) (lf 8389369885) (lf 8389369885)) (node (lf 8658034801) (lf 76969035333644) (lf 8658034801) (lf 8658034801))) (node (node (lf 9731948684) (lf 123156241842248) (lf 9731948684) (lf 9731948684)) (node (lf 963883583311200390) (lf 102262634922038) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852564517) (lf 1004410480452206634) (lf 7852564517) (lf 7852564517)) (node (lf 3277107) (lf 107756703219732) (lf 3277107) (lf 3277107))) (node (node (lf 221199) (lf 1134986279256391696) (lf 221199) (lf 221199)) (node (lf 5436465225) (lf 1008926169741606984) (lf 5436465225) (lf 5436465225)) (node (lf 7449960495) (lf 990900782491205702) (lf 7449960495) (lf 7449960495)) (node (lf 3539297) (lf 846770192460890148) (lf 3539297) (lf 3539297))) (node (node (lf 1400973) (lf 85766202376220) (lf 1400973) (lf 1400973)) (node (lf 14295916741) (lf 122608700391432) (lf 14295916741) (lf 14295916741)) (node (lf 13872528070710259515496) (lf 120952453365768) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 1008913528579162128) (lf 9002956955159259398182) (lf 1008913528579162128) (lf 1008913528579162128)))) (node (node (node (lf 9597722763) (lf 116561319460918) (lf 9002902928456405270596) (lf 9597722763)) (node (lf 16980091067) (lf 131948912115752) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 105015306240036) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 1044912086343516172) (lf 3482023) (lf 3482023))) (node (node (lf 1243039678521843730) (lf 963886881576763476) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 12101532530700077006856) (lf 1135009369000837178) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638257831) (lf 122609103093808) (lf 15638257831) (lf 15638257831)) (node (lf 3506497) (lf 107756703318036) (lf 3506497) (lf 3506497))) (node (node (lf 6510092321) (lf 1134986279256588304) (lf 6510092321) (lf 6510092321)) (node (lf 62128917192777) (lf 8855446074954330406990) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577380161132323209296) (lf 1004418179583852624) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3539313) (lf 945863679390810148) (lf 3539313) (lf 3539313))) (node (node (lf 1071961176664260750) (lf 1134992876326354972) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577650899) (lf 134148203733000) (lf 16577650899) (lf 16577650899)) (node (lf 16846119099) (lf 1044928579017981960) (lf 16846119099) (lf 16846119099)) (node (lf 927848736091652124) (lf 8117504234619358806058) (lf 927848736091652124) (lf 927848736091652124))))) (node (node (node (node (lf 1204359) (lf 10939269160) (lf 936857579513495600) (lf 1204359)) (node (lf 11289920813158002606098) (lf 8855401011470265925660) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 120410684874907) (lf 945832893937762316) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980353213) (lf 936856480001851400) (lf 16980353213) (lf 16980353213))) (node (node (lf 1171471) (lf 1008913531397734458) (lf 7748569368537659473990) (lf 1171471)) (node (lf 614467) (lf 138546787581992) (lf 614467) (lf 614467)) (node (lf 876645) (lf 127550328922148) (lf 876645) (lf 876645)) (node (lf 3391773) (lf 9002857861673805905932) (lf 3391773) (lf 3391773))) (node (node (lf 14698111115) (lf 1080987066810892384) (lf 14698111115) (lf 14698111115)) (node (lf 6241787973) (lf 1008922871206674496) (lf 6241787973) (lf 6241787973)) (node (lf 131957033582820) (lf 909832140706365500) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440975) (lf 1098986069003108372) (lf 3440975) (lf 3440975))) (node (node (lf 88859811084653856798556166) (lf 1008885489422041104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102157552558725185994768402) (lf 12818571272) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662515) (lf 846753699786227720) (lf 16443662515) (lf 16443662515)) (node (lf 3539325) (lf 765703199339659302) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4630618117) (lf 95668450803758) (lf 1099005860212703280) (lf 4630618117)) (node (lf 11437512784544503480342) (lf 102258474139688) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8389369947) (lf 14965669908) (lf 8389369947) (lf 8389369947)) (node (lf 2056431) (lf 945870276460675080) (lf 2056431) (lf 2056431))) (node (node (lf 26939175837705) (lf 123158389325888) (lf 9003002010946742485066) (lf 26939175837705)) (node (lf 1630279) (lf 1008901980485648430) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 990896932522786854) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 9002920912068589207564) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663780156267462668) (lf 7822122127965194256400) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 131405666967751) (lf 113257751363656) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980517099) (lf 990899682979577924) (lf 16980517099) (lf 16980517099)) (node (lf 3359067) (lf 1044950569250865172) (lf 3359067) (lf 3359067))) (node (node (lf 1400875) (lf 1134992876326158364) (lf 1400875) (lf 1400875)) (node (lf 51132995625029) (lf 14965440520) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664461525) (lf 115454224007176) (lf 139104664461525) (lf 139104664461525)) (node (lf 107212047826960) (lf 7453367402570055188518) (lf 107212047826960) (lf 107212047826960)))) (node (node (node (lf 40134926016521) (lf 1008901984982138926) (lf 7748569363040101335100) (lf 40134926016521)) (node (lf 9224227823600260169882) (lf 113254932676648) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766869) (lf 122609640030228) (lf 139103053766869) (lf 139103053766869)) (node (lf 8657969217) (lf 936825693675880460) (lf 8657969217) (lf 8657969217))) (node (node (lf 1204243) (lf 13087211592) (lf 1204243) (lf 1204243)) (node (lf 44535120453701) (lf 138546787123254) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 990885382885965866) (lf 15638241477) (lf 15638241477)) (node (lf 3424567) (lf 120952453365780) (lf 3424567) (lf 3424567))) (node (node (lf 86441664369572614215221262) (lf 8264925050528321617936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 53331750412361) (lf 123153356161096) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194343) (lf 1044943972181205062) (lf 16175194343) (lf 16175194343)) (node (lf 3309923) (lf 114354578391076) (lf 3309923) (lf 3309923))) (node (node (lf 26941189349415) (lf 837755296893321244) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704470319301) (lf 111057050353672) (lf 134704470319301) (lf 134704470319301)) (node (lf 1693423836756607080) (lf 846767993437601800) (lf 1693423836756607080) (lf 1693423836756607080)) (node (lf 1134996725959720976) (lf 936842186350526506) (lf 1134996725959720976) (lf 1134996725959720976)))) (node (node (node (lf 13624270987) (lf 123156241842230) (lf 8560199085085080240196) (lf 13624270987)) (node (lf 16980091037) (lf 113257751363624) (lf 16980091037) (lf 16980091037)) (node (lf 778319) (lf 107758515421220) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 7674593209172499939340) (lf 3293449) (lf 3293449))) (node (node (lf 5838659603) (lf 1080980471888609364) (lf 5838659603) (lf 5838659603)) (node (lf 7181393995) (lf 8265105217603160948794) (lf 7181393995) (lf 7181393995)) (node (lf 16577781927) (lf 120959097602096) (lf 16577781927) (lf 16577781927)) (node (lf 3260741) (lf 120952453464084) (lf 3260741) (lf 3260741))) (node (node (lf 352291) (lf 1080943082922901520) (lf 352291) (lf 352291)) (node (lf 101553901350691461298454544) (lf 8855401042256591503444) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 111225898279995991730552880) (lf 1099000918584492112) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342709) (lf 936857579513495588) (lf 3342709) (lf 3342709))) (node (node (lf 26941189333009) (lf 981870486714122268) (lf 26941189333009) (lf 26941189333009)) (node (lf 1761493) (lf 105012755857420) (lf 1761493) (lf 1761493)) (node (lf 14020102025499227619420) (lf 108856349163528) (lf 14020102025499227619420) (lf 14020102025499227619420)) (node (lf 963877533110681628) (lf 9003056036550084984874) (lf 963877533110681628) (lf 963877533110681628)))))) (node (node (node (node (node (lf 155653) (lf 1080953531236483100) (lf 909830483788398640) (lf 155653)) (node (lf 35737416572945) (lf 7896134290838605381660) (lf 35737416572945) (lf 35737416572945)) (node (lf 51133398278219) (lf 860278797688422412) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599029) (lf 134148203610120) (lf 16980599029) (lf 16980599029))) (node (node (lf 1140957195) (lf 138551552344118) (lf 9002947964452679057476) (lf 1140957195)) (node (lf 516151) (lf 116556286296104) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 111057050353700) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 936825693676109836) (lf 3293453) (lf 3293453))) (node (node (lf 3959660571) (lf 1008923977362178134) (lf 3959660571) (lf 3959660571)) (node (lf 1053962173398212802) (lf 116553870278720) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66527500754985) (lf 860290894866645042) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490121) (lf 891816085010481172) (lf 3490121) (lf 3490121))) (node (node (lf 1315073083908046852) (lf 8043735258429244735504) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 131956429430990) (lf 981902374564741206) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175145169) (lf 1044957723190165586) (lf 16175145169) (lf 16175145169)) (node (lf 3449251) (lf 1044946171204288548) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 119857706909736) (lf 990902974870536240) (lf 1597579)) (node (lf 1089973376418857106) (lf 9298167905236374257692) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675162) (lf 1044912086343999500) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 909835981346619400) (lf 1007727) (lf 1007727))) (node (node (lf 5301985295) (lf 1135014320964337722) (lf 8560235114981610897478) (lf 5301985295)) (node (lf 1728707) (lf 7822257252446690033710) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 105014500917286) (lf 942187) (lf 942187)) (node (lf 3473695) (lf 8117450174931155845132) (lf 3473695) (lf 3473695))) (node (node (lf 33537051025429) (lf 131952335061104) (lf 33537051025429) (lf 33537051025429)) (node (lf 1495245659191197708) (lf 1135024762163740736) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 1925227) (lf 1044940129527726140) (lf 1925227) (lf 1925227)) (node (lf 3227987) (lf 1098987168514752532) (lf 3227987) (lf 3227987))) (node (node (lf 26940786663461) (lf 85765531172892) (lf 26940786663461) (lf 26940786663461)) (node (lf 133605361361107) (lf 105014769737770) (lf 133605361361107) (lf 133605361361107)) (node (lf 16309182643) (lf 990868890009567240) (lf 16309182643) (lf 16309182643)) (node (lf 3506559) (lf 909818389160394790) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13154484357) (lf 107214061174830) (lf 8560172053591711318066) (lf 13154484357)) (node (lf 67623924949035) (lf 123151745204264) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555767837) (lf 107758515421204) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958079) (lf 1044950569250865160) (lf 1958079) (lf 1958079))) (node (node (lf 82208726765350394861289480) (lf 138549404860480) (lf 9003002014245277368400) (lf 82208726765350394861289480)) (node (lf 98531217785703672605851654) (lf 9298113871936450363438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1597603) (lf 1098983323579875366) (lf 1597603) (lf 1597603)) (node (lf 3326251) (lf 8117513225325939146764) (lf 3326251) (lf 3326251))) (node (node (lf 120958896808090) (lf 79169132494864) (lf 120958896808090) (lf 120958896808090)) (node (lf 131405532684431) (lf 1080980466318344264) (lf 131405532684431) (lf 131405532684431)) (node (lf 2072805) (lf 1044957722250641476) (lf 2072805) (lf 2072805)) (node (lf 3318163) (lf 91262686642212) (lf 3318163) (lf 3318163))) (node (node (lf 12550791339) (lf 7600842270470639566876) (lf 12550791339) (lf 12550791339)) (node (lf 64327135158293) (lf 122606686879752) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 3221520392) (lf 8121147479) (lf 8121147479)) (node (lf 107212047974416) (lf 9002893904764476096550) (lf 107212047974416) (lf 107212047974416)))) (node (node (node (lf 9740205152083120300036) (lf 107214061633582) (lf 9003002003250161090620) (lf 9740205152083120300036)) (node (lf 68723839311901) (lf 8053588008) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218653) (lf 134153237331988) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304157569248) (lf 76969035464716) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 5570453523) (lf 981897981551394894) (lf 5570453523) (lf 5570453523)) (node (lf 57729259986953) (lf 1080981565829988406) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 107764957872176) (lf 7047274567) (lf 7047274567)) (node (lf 3522875) (lf 882796790993436692) (lf 3522875) (lf 3522875))) (node (node (lf 1826959) (lf 837748699823554576) (lf 1826959) (lf 1826959)) (node (lf 62127843434513) (lf 8265096221399022469198) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 990902981514461258) (lf 16040911055) (lf 16040911055)) (node (lf 3342697) (lf 936852081955274788) (lf 3342697) (lf 3342697))) (node (node (lf 61026049810471) (lf 85766739329052) (lf 61026049810471) (lf 61026049810471)) (node (lf 1098999269653364932) (lf 115455096930312) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8255135803) (lf 990883183660941320) (lf 8255135803) (lf 8255135803)) (node (lf 89620667088924) (lf 7674728333653995716650) (lf 89620667088924) (lf 89620667088924))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135014318951071772) (lf 891820483057057840) (lf 77978150488493595035746308)) (node (lf 11215908654132681310224) (lf 8043735265026314502172) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 104576584825608357357895706) (lf 860290892316508172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050869) (lf 891816085010481160) (lf 17249050869) (lf 17249050869))) (node (node (lf 9887580933094851559428) (lf 107214866546746) (lf 8560280149878373056580) (lf 9887580933094851559428)) (node (lf 11806492703664705601584) (lf 1008926169741606952) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 106390194929471084095471648) (lf 115461539381284) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522833) (lf 1098955282677366796) (lf 3522833) (lf 3522833))) (node (node (lf 10537361555) (lf 1008926174237950042) (lf 10537361555) (lf 10537361555)) (node (lf 8634058124478159274122) (lf 8053653568) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129453998121) (lf 1004417078058942514) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375437) (lf 1044938474622779412) (lf 3375437) (lf 3375437))) (node (node (lf 1315106069256880132) (lf 8043744265628499492880) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1080987069898670224) (lf 9298167937122211463254) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7852679251) (lf 1044957723861254236) (lf 7852679251) (lf 7852679251)) (node (lf 3219847) (lf 1044949469739221028) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 131952334995496) (lf 1044949469739221040) (lf 1089541)) (node (lf 2007229) (lf 95662343831592) (lf 2007229) (lf 2007229)) (node (lf 53332555817045) (lf 12818087956) (lf 53332555817045) (lf 53332555817045)) (node (lf 115457138689183988937637950) (lf 1044943972181000200) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13892722831) (lf 113262784528448) (lf 8117504252211544850506) (lf 13892722831)) (node (lf 6778691653) (lf 95662343979054) (lf 6778691653) (lf 6778691653)) (node (lf 1990885) (lf 882810541465698342) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 7674737324360576057356) (lf 3227941) (lf 3227941))) (node (node (lf 51129237020685) (lf 138549404860536) (lf 51129237020685) (lf 51129237020685)) (node (lf 61028331806791) (lf 1135030259721961536) (lf 61028331806791) (lf 61028331806791)) (node (lf 2056427) (lf 909834889686761540) (lf 2056427) (lf 2056427)) (node (lf 3424597) (lf 1044946171204288532) (lf 3424597) (lf 3424597))) (node (node (lf 57727649128487) (lf 927827290380107804) (lf 57727649128487) (lf 57727649128487)) (node (lf 133605361344659) (lf 115461539487826) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727597867109) (lf 3221389320) (lf 68727597867109) (lf 68727597867109)) (node (lf 13086752803) (lf 1098969576328527910) (lf 13086752803) (lf 13086752803)))) (node (node (node (lf 4765048839) (lf 927848737299611694) (lf 8117450201319434911804) (lf 4765048839)) (node (lf 102816351084699) (lf 102259413696552) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369941) (lf 111063492804628) (lf 8389369941) (lf 8389369941)) (node (lf 8658067569) (lf 1099005860212703240) (lf 8658067569) (lf 8658067569))) (node (node (lf 82209907429036952849072136) (lf 116561319460936) (lf 9003056058540317540434) (lf 82209907429036952849072136)) (node (lf 127007486173319) (lf 9298239972726016966702) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047258181) (lf 860290894329774122) (lf 7047258181) (lf 7047258181)) (node (lf 3162419) (lf 9003001976861882023948) (lf 3162419) (lf 3162419))) (node (node (lf 270359) (lf 1008885487810969616) (lf 270359) (lf 270359)) (node (lf 8781650092566125265038) (lf 1008923970718318664) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211023) (lf 1004413780866187334) (lf 7584211023) (lf 7584211023)) (node (lf 3473761) (lf 945847186716147748) (lf 3473761) (lf 3473761))) (node (node (lf 8633913991695749628042) (lf 8855220867485170778140) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135043605) (lf 105015977410568) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 111055640756232) (lf 16577781975) (lf 16577781975)) (node (lf 963877532305375248) (lf 8117477210822571278374) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 2885902347) (lf 10939269174) (lf 7748524331441874059332) (lf 2885902347)) (node (lf 12685107357) (lf 117653516124200) (lf 12685107357) (lf 12685107357)) (node (lf 1135030266232520860) (lf 122606686879780) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3285391) (lf 936825693676011532) (lf 3285391) (lf 3285391))) (node (node (lf 115460667555987) (lf 1080977173353726030) (lf 115460667555987) (lf 115460667555987)) (node (lf 57729796874249) (lf 1008908577555349562) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 122608834625584) (lf 16040927463) (lf 16040927463)) (node (lf 3408193) (lf 846770192460890132) (lf 3408193) (lf 3408193))) (node (node (lf 6509830173) (lf 1008885487811166224) (lf 6509830173) (lf 6509830173)) (node (lf 7584096337) (lf 963883578008715342) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 1044946171204460618) (lf 1974385) (lf 1974385)) (node (lf 3457393) (lf 891820483057057828) (lf 3457393) (lf 3457393))) (node (node (lf 131403384971431) (lf 1008892084880932892) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248672278) (lf 122610311200776) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315707) (lf 891806189405683720) (lf 16846315707) (lf 16846315707)) (node (lf 107212853215260) (lf 7674737340853250474026) (lf 107212853215260) (lf 107212853215260))))) (node (node (node (node (lf 1335429) (lf 13086670888) (lf 990899676335603760) (lf 1335429)) (node (lf 32439284424723) (lf 9298113862040845713436) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733373595) (lf 1004413776973873164) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980549853) (lf 1098981670956531720) (lf 16980549853) (lf 16980549853))) (node (node (lf 10537279629) (lf 963877535123947578) (lf 7748542346939895201862) (lf 10537279629)) (node (lf 1597507) (lf 123153356161064) (lf 1597507) (lf 1597507)) (node (lf 17248821457) (lf 120952655151140) (lf 17248821457) (lf 17248821457)) (node (lf 3293461) (lf 7674692288364302270476) (lf 3293461) (lf 3293461))) (node (node (lf 12550627475) (lf 119859854639194) (lf 12550627475) (lf 12550627475)) (node (lf 6241738821) (lf 1008919572671742016) (lf 6241738821) (lf 6241738821)) (node (lf 108807456308923179341512744) (lf 882810542942093372) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3539277) (lf 945863679390810132) (lf 3539277) (lf 3539277))) (node (node (lf 30239724199943) (lf 8265123208911926280208) (lf 30239724199943) (lf 30239724199943)) (node (lf 63228026216531) (lf 1008926171352268890) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577896691) (lf 76967156219912) (lf 16577896691) (lf 16577896691)) (node (lf 3441021) (lf 1098993765584617508) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4630585349) (lf 13087211560) (lf 1098993765584617520) (lf 4630585349)) (node (lf 65424633258007) (lf 1080959575597105192) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241869909) (lf 105014769303572) (lf 6241869909) (lf 6241869909)) (node (lf 2105567) (lf 990902974870536200) (lf 2105567) (lf 2105567))) (node (node (lf 13892706439) (lf 119857706909760) (lf 8560235117180634153034) (lf 13892706439)) (node (lf 125357547602052) (lf 95665565204526) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990887) (lf 909832139229970470) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 7748542315054057996300) (lf 3162407) (lf 3162407))) (node (node (lf 85837127537679366701088780) (lf 6862891436130552741904) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 114912858300615) (lf 963883575726948424) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943787) (lf 945863686705791044) (lf 16040943787) (lf 16040943787)) (node (lf 3473751) (lf 1044949469739221012) (lf 3473751) (lf 3473751))) (node (node (lf 57727112224777) (lf 1008892084880736284) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206032956583854226) (lf 76972189384712) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664576213) (lf 108856348934152) (lf 139104664576213) (lf 139104664576213)) (node (lf 107212047712272) (lf 8117414160427787976742) (lf 107212047712272) (lf 107212047712272)))) (node (node (node (lf 108862792384647) (lf 963877534318641198) (lf 8117459208518689669180) (lf 108862792384647)) (node (lf 9224227824150620029098) (lf 102262634922024) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890978005) (lf 122609505796116) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658034785) (lf 846753699786293260) (lf 8658034785) (lf 8658034785))) (node (node (lf 114358941237388) (lf 123158389325896) (lf 114358941237388) (lf 114358941237388)) (node (lf 1035941177349128326) (lf 4832362550) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6778560549) (lf 936853737262678058) (lf 6778560549) (lf 6778560549)) (node (lf 3309875) (lf 111055640756244) (lf 3309875) (lf 3309875))) (node (node (lf 778267) (lf 783705504295010320) (lf 778267) (lf 778267)) (node (lf 6510223439) (lf 1080983764853276744) (lf 6510223439) (lf 6510223439)) (node (lf 7449927727) (lf 990900776048754758) (lf 7449927727) (lf 7449927727)) (node (lf 3162467) (lf 103358119936036) (lf 3162467) (lf 3162467))) (node (node (lf 1548429) (lf 85766739247132) (lf 1548429) (lf 1548429)) (node (lf 16443416787) (lf 108864469516296) (lf 16443416787) (lf 16443416787)) (node (lf 13872528070710259515496) (lf 127550328438792) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 1080953530431176720) (lf 8560280133385698639910) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 10403029131) (lf 117660831105078) (lf 7674755369545411149892) (lf 10403029131)) (node (lf 139100906021021) (lf 8053653544) (lf 139100906021021) (lf 139100906021021)) (node (lf 794719) (lf 122607492284452) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 1098955282677268492) (lf 3211529) (lf 3211529))) (node (node (lf 1243039678052057092) (lf 981901280086278228) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1663051) (lf 8265069188806141919290) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 114362027737136) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 111055640854548) (lf 3522881) (lf 3522881))) (node (node (lf 1335331) (lf 927820693310603280) (lf 1335331) (lf 1335331)) (node (lf 53331750363153) (lf 1008919574282502222) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577380161132323209264) (lf 990906280049344592) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3178869) (lf 990899676335603748) (lf 3178869) (lf 3178869))) (node (node (lf 1071961176664227982) (lf 927827290380369948) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16577650887) (lf 134153237331976) (lf 16577650887) (lf 16577650887)) (node (lf 9298289549712696230074) (lf 1098971775351734280) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 954852741669879836) (lf 8560226092389193351210) (lf 954852741669879836) (lf 954852741669879836))))) (node (node (node (node (lf 1335431) (lf 13086752808) (lf 990900775847247920) (lf 1335431)) (node (lf 11289920815357025861650) (lf 9298122869240100470812) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003407855771) (lf 990896930777956364) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445872513900345000124) (lf 945863679390810120) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3154255887) (lf 1080966176089964602) (lf 8117504250012521594950) (lf 3154255887)) (node (lf 680003) (lf 837765192095285294) (lf 680003) (lf 680003)) (node (lf 942181) (lf 134153237332004) (lf 942181) (lf 942181)) (node (lf 3473693) (lf 7305793435686459179020) (lf 3473693) (lf 3473693))) (node (node (lf 14698373275) (lf 1080987068958376032) (lf 14698373275) (lf 14698373275)) (node (lf 5436383245) (lf 1080980466318344256) (lf 5436383245) (lf 5436383245)) (node (lf 131957033582820) (lf 936853738470637628) (lf 131957033582820) (lf 131957033582820)) (node (lf 3457359) (lf 909835981346619412) (lf 3457359) (lf 3457359))) (node (node (lf 95668720124038) (lf 9298167898639304491024) (lf 95668720124038) (lf 95668720124038)) (node (lf 102158438002440724053245970) (lf 105012756471820) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 882782497342062600) (lf 16577880275) (lf 16577880275)) (node (lf 3359103) (lf 801731996492890150) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483200005) (lf 107214061092910) (lf 8117414167024857743410) (lf 2483200005)) (node (lf 1531963) (lf 4295409704) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 105015306240020) (lf 6241869853) (lf 6241869853)) (node (lf 2056383) (lf 990906273405468680) (lf 2056383) (lf 2056383))) (node (node (lf 44531361882121) (lf 131952334995520) (lf 9003056054142271029322) (lf 44531361882121)) (node (lf 47834058006599) (lf 1080959575597318190) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925315) (lf 990883183862710310) (lf 1925315) (lf 1925315)) (node (lf 3195179) (lf 7748569336651822268428) (lf 3195179) (lf 3195179))) (node (node (lf 85837127663781805736230924) (lf 8264843985735028801552) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 114912858267791) (lf 1135020364117164104) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974507) (lf 990899676537126980) (lf 1974507) (lf 1974507)) (node (lf 3391835) (lf 1098993765584617492) (lf 3391835) (lf 3391835))) (node (node (lf 10994520702000933650442) (lf 783712100693688348) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 64327672045651) (lf 12818087944) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549861) (lf 120952453234696) (lf 16980549861) (lf 16980549861)) (node (lf 837759150552727568) (lf 7674728331454972461094) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 9740061023700435124228) (lf 1008913530592428078) (lf 8560226102284798001212) (lf 9740061023700435124228)) (node (lf 1548349) (lf 116553870213160) (lf 1548349) (lf 1548349)) (node (lf 121510733455517) (lf 120952655151124) (lf 121510733455517) (lf 121510733455517)) (node (lf 8657838145) (lf 945832893064839180) (lf 8657838145) (lf 8657838145))) (node (node (lf 1543675923) (lf 138549404860488) (lf 1543675923) (lf 1543675923)) (node (lf 57729259987013) (lf 113254932742198) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007269) (lf 1044940128319766570) (lf 2007269) (lf 2007269)) (node (lf 3506487) (lf 127550328438804) (lf 3506487) (lf 3506487))) (node (node (lf 1269903) (lf 8855220860888101011472) (lf 1269903) (lf 1269903)) (node (lf 62127843434569) (lf 1135030259721961544) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194319) (lf 1098987173548294214) (lf 16175194319) (lf 16175194319)) (node (lf 3342691) (lf 120952453464100) (lf 3342691) (lf 3342691))) (node (node (lf 26941189349391) (lf 837755297430192156) (lf 26941189349391) (lf 26941189349391)) (node (lf 14832804037) (lf 122609103093768) (lf 14832804037) (lf 14832804037)) (node (lf 2056315) (lf 882796790993436680) (lf 2056315) (lf 2056315)) (node (lf 1135014318145765392) (lf 1098971775351783466) (lf 1135014318145765392) (lf 1135014318145765392)))) (node (node (node (lf 11476885643) (lf 123158389325878) (lf 9002920942854914785348) (lf 11476885643)) (node (lf 16980091037) (lf 1135020364117164072) (lf 16980091037) (lf 16980091037)) (node (lf 1843423) (lf 122608700391460) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 9002758782482003574796) (lf 3326217) (lf 3326217))) (node (node (lf 5838659591) (lf 116561319755860) (lf 5838659591) (lf 5838659591)) (node (lf 6107521035) (lf 9298122885732774887482) (lf 6107521035) (lf 6107521035)) (node (lf 15503777959) (lf 120952655151152) (lf 15503777959) (lf 15503777959)) (node (lf 3293509) (lf 127550328537108) (lf 3293509) (lf 3293509))) (node (node (lf 417827) (lf 1134986279256653840) (lf 417827) (lf 417827)) (node (lf 132506252353743) (lf 8265123246295321624660) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577380161131920359472) (lf 990907379560972370) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3252619) (lf 1044943972181000228) (lf 3252619) (lf 3252619))) (node (node (lf 62125695688745) (lf 1008892084880998428) (lf 62125695688745) (lf 62125695688745)) (node (lf 1843415) (lf 76972189450252) (lf 1843415) (lf 1843415)) (node (lf 14020102025499227619388) (lf 111055640854536) (lf 14020102025499227619388) (lf 14020102025499227619388)) (node (lf 981874339434151964) (lf 846774590507466800) (lf 981874339434151964) (lf 981874339434151964)))))) (node (node (node (node (node (lf 90119) (lf 1080971123422527516) (lf 936852081955274800) (lf 90119)) (node (lf 62126769446953) (lf 8265069172313467502620) (lf 62126769446953) (lf 62126769446953)) (node (lf 67626072694859) (lf 860280996711710732) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245789) (lf 882803388063301640) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1946263563) (lf 102265520652346) (lf 8117513256112264724548) (lf 1946263563)) (node (lf 516143) (lf 1135023662652096552) (lf 516143) (lf 516143)) (node (lf 12987084341976450695248) (lf 122609103093796) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3408145) (lf 945832893065068556) (lf 3408145) (lf 3408145))) (node (node (lf 6107144219) (lf 1080981571400237142) (lf 6107144219) (lf 6107144219)) (node (lf 981897982089117834) (lf 117653516124224) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 57731273269289) (lf 882810542271004722) (lf 57731273269289) (lf 57731273269289)) (node (lf 3162443) (lf 909830483788398612) (lf 3162443) (lf 3162443))) (node (node (lf 1315106069458231330) (lf 8265096187314162008080) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 123159329751184) (lf 9298140915524447191126) (lf 123159329751184) (lf 123159329751184)) (node (lf 17248952529) (lf 1098993770618060882) (lf 17248952529) (lf 17248952529)) (node (lf 3506553) (lf 1098989367538040868) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335443) (lf 119859854393384) (lf 1044946171204288560) (lf 1335443)) (node (lf 1548467) (lf 1080949680529866780) (lf 1548467) (lf 1548467)) (node (lf 9224371956933029609626) (lf 1044957718492545036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007711) (lf 936857579513495560) (lf 1007711) (lf 1007711))) (node (node (lf 9731956875) (lf 10939334720) (lf 9003002008747719229510) (lf 9731956875)) (node (lf 1613893) (lf 8855274920576303972398) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 860285396503117862) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 8560172032700990390284) (lf 3490079) (lf 3490079))) (node (node (lf 18143888187405) (lf 131954482544752) (lf 18143888187405) (lf 18143888187405)) (node (lf 1495245659191148556) (lf 1008926169741606976) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 7449960491) (lf 891820491177246788) (lf 7449960491) (lf 7449960491)) (node (lf 3277139) (lf 936859778536783892) (lf 3277139) (lf 3277139))) (node (node (lf 22542605918217) (lf 837755296490520604) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410819158163) (lf 105015306608690) (lf 120410819158163) (lf 120410819158163)) (node (lf 9224480056519836713138) (lf 1044912086343319560) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3539327) (lf 936839987327270950) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1105927) (lf 95668450951214) (lf 7305793462074738245692) (lf 1105927)) (node (lf 94905178124558541550665754) (lf 8053506088) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402717) (lf 122608700391444) (lf 8389402717) (lf 8389402717)) (node (lf 9445859000902036996286) (lf 1098993765584617480) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 82209907356971112272592904) (lf 138551552344128) (lf 9003056057440805912656) (lf 82209907356971112272592904)) (node (lf 98531217821732469624815622) (lf 8855446057362144362542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 1099000915765919782) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 8560235083095773691916) (lf 3359023) (lf 3359023))) (node (node (lf 990895282651873420) (lf 79169669365776) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8781650092566125297862) (lf 116556286296136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 138554573144292) (lf 1098986074036666436) (lf 138554573144292) (lf 138554573144292)) (node (lf 3375457) (lf 846767993437601828) (lf 3375457) (lf 3375457))) (node (node (lf 11745452171) (lf 7822203199355556839452) (lf 11745452171) (lf 11745452171)) (node (lf 64327672045637) (lf 105014769303560) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 103358119837704) (lf 8121147447) (lf 8121147447)) (node (lf 927831143100301328) (lf 8117459196424061763622) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 1138699) (lf 1135002774548742190) (lf 9003056046445689634876) (lf 1138699)) (node (lf 1423205656064114716) (lf 138546787123240) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 139103053717661) (lf 134148203995156) (lf 139103053717661) (lf 139103053717661)) (node (lf 3162371) (lf 846753699786424332) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 1008919577168183374) (lf 12013756563) (lf 12013756563)) (node (lf 57729796874309) (lf 1008926169741606966) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 107758515421232) (lf 7047274535) (lf 7047274535)) (node (lf 3277117) (lf 909818389160312852) (lf 3277117) (lf 3277117))) (node (node (lf 122058542629006) (lf 9297996761853464100880) (lf 122058542629006) (lf 122058542629006)) (node (lf 6510223433) (lf 8043744299713359953998) (lf 6510223433) (lf 6510223433)) (node (lf 16040911023) (lf 990902975072010314) (lf 16040911023) (lf 16040911023)) (node (lf 3285391) (lf 990895278289027108) (lf 3285391) (lf 3285391))) (node (node (lf 91277957943850287122169870) (lf 927827290380304412) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 122609640030216) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 1044926379994693640) (lf 16980599003) (lf 16980599003)) (node (lf 107212853133340) (lf 8117450191423830261802) (lf 107212853133340) (lf 107212853133340))))) (node (node (node (node (lf 1106053) (lf 95668450738216) (lf 909834881834975280) (lf 1106053)) (node (lf 11216124826914795094032) (lf 8265096193911231774748) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510733439179) (lf 882810539720867852) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719069) (lf 936852081955274760) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 9731940491) (lf 927843788759089210) (lf 9003002007648207601732) (lf 9731940491)) (node (lf 11806492703664705601568) (lf 119854821228584) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 12987084341976450596896) (lf 115455096930340) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3178773) (lf 7748434228663000907788) (lf 3178773) (lf 3178773))) (node (node (lf 10537361547) (lf 1008926176385433690) (lf 10537361547) (lf 10537361547)) (node (lf 5436432453) (lf 138546787188800) (lf 5436432453) (lf 5436432453)) (node (lf 66527500509225) (lf 945860937054306354) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391821) (lf 1098981670956531732) (lf 3391821) (lf 3391821))) (node (node (lf 1368103) (lf 8265105194513416765456) (lf 1368103) (lf 1368103)) (node (lf 131956429430928) (lf 1080981566367072342) (lf 131956429430928) (lf 131956429430928)) (node (lf 7852679219) (lf 1098999263142862940) (lf 7852679219) (lf 7852679219)) (node (lf 3375485) (lf 1098992666072973348) (lf 3375485) (lf 3375485)))) (node (node (node (lf 872488965) (lf 131954482479144) (lf 1098992666072973360) (lf 872488965)) (node (lf 16376103090) (lf 954858784151683112) (lf 16376103090) (lf 16376103090)) (node (lf 6510321755) (lf 14965571604) (lf 6510321755) (lf 6510321755)) (node (lf 2105595) (lf 1098987168514752520) (lf 2105595) (lf 2105595))) (node (node (lf 11745222795) (lf 116559171977280) (lf 8560226109981379395658) (lf 11745222795)) (node (lf 97926681115941660810297348) (lf 954858784151830574) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 882796792805621798) (lf 1876163) (lf 1876163)) (node (lf 3260709) (lf 8560181039900245147660) (lf 3260709) (lf 3260709))) (node (node (lf 51131384569877) (lf 138551552344184) (lf 51131384569877) (lf 51131384569877)) (node (lf 100948774286038799349235726) (lf 131949449314368) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1925323) (lf 909834883244310596) (lf 1925323) (lf 1925323)) (node (lf 3359063) (lf 1098989367538040852) (lf 3359063) (lf 3359063))) (node (node (lf 57727112241161) (lf 954848888546983964) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056162730178) (lf 120959097626716) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867093) (lf 97859890479112) (lf 68727597867093) (lf 68727597867093)) (node (lf 734172510832263184) (lf 6936777503711955402790) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 11208351879) (lf 954858789453594670) (lf 8560172059089269456956) (lf 11208351879)) (node (lf 138001260109995) (lf 954865381221548072) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820701) (lf 111057050353684) (lf 6241820701) (lf 6241820701)) (node (lf 8658067553) (lf 76968230027276) (lf 8658067553) (lf 8658067553))) (node (node (lf 82209907429036952849055752) (lf 117660831105096) (lf 9003056064037875679324) (lf 82209907429036952849055752)) (node (lf 127008023044231) (lf 102258876825654) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258149) (lf 882810541734133802) (lf 7047258149) (lf 7047258149)) (node (lf 3195187) (lf 9003056020057410568204) (lf 3195187) (lf 3195187))) (node (node (lf 270351) (lf 1080943082922639376) (lf 270351) (lf 270351)) (node (lf 8781650092016033906830) (lf 117655797940296) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 945864786217418822) (lf 7584210991) (lf 7584210991)) (node (lf 3490145) (lf 990883183660941348) (lf 3490145) (lf 3490145))) (node (node (lf 12684976269) (lf 9297942725255005323292) (lf 12684976269) (lf 12684976269)) (node (lf 12544308438262509879364) (lf 107764957872136) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 135805928259798) (lf 114354578292744) (lf 135805928259798) (lf 135805928259798)) (node (lf 981891930814890000) (lf 8117504232420335550502) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 5033517067) (lf 13086752822) (lf 8117459212916736180292) (lf 5033517067)) (node (lf 16980091067) (lf 119852807815208) (lf 16980091067) (lf 16980091067)) (node (lf 1135028616763703452) (lf 105014769303588) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3293443) (lf 945832893064970252) (lf 3293443) (lf 3293443))) (node (node (lf 1243008891726479364) (lf 113262784872526) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12101532530700077023300) (lf 927843783054786618) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16577798375) (lf 111063492804656) (lf 16577798375) (lf 16577798375)) (node (lf 3440961) (lf 909820588183601172) (lf 3440961) (lf 3440961))) (node (node (lf 4362346513) (lf 1080943082922835984) (lf 4362346513) (lf 4362346513)) (node (lf 6510223377) (lf 9298122896727891165262) (lf 6510223377) (lf 6510223377)) (node (lf 62129856913457) (lf 1044957722653294666) (lf 62129856913457) (lf 62129856913457)) (node (lf 3482023) (lf 909834881834975268) (lf 3482023) (lf 3482023))) (node (node (lf 855780147877691534) (lf 1080949679992602652) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248573974) (lf 127556167467016) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846250203) (lf 936842186350477320) (lf 16846250203) (lf 16846250203)) (node (lf 89620667236380) (lf 8560181056392919564330) (lf 89620667236380) (lf 89620667236380))))) (node (node (node (node (lf 1597573) (lf 102265520603176) (lf 1044942872669356080) (lf 1597573)) (node (lf 63225878470707) (lf 8043744272225569259548) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139035) (lf 1004417075508805644) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980549821) (lf 891820483057057800) (lf 16980549821) (lf 16980549821))) (node (node (lf 10537246853) (lf 981891933633462330) (lf 8117477228414757322822) (lf 10537246853)) (node (lf 565315) (lf 1135030259721961512) (lf 565315) (lf 565315)) (node (lf 1153045214564942032) (lf 122610311200804) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326229) (lf 7748479264659274694668) (lf 3326229) (lf 3326229))) (node (node (lf 14698111123) (lf 1135026963804553306) (lf 14698111123) (lf 14698111123)) (node (lf 5033730061) (lf 1135020364117164096) (lf 5033730061) (lf 5033730061)) (node (lf 108807751456828358694338600) (lf 882808887433527356) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359055) (lf 990899676335603732) (lf 3359055) (lf 3359055))) (node (node (lf 56628540203047) (lf 9298140877041540218896) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033618214931) (lf 9298167939321234718810) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846332147) (lf 76968229961736) (lf 16846332147) (lf 16846332147)) (node (lf 3473789) (lf 1044956066809085988) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1409392645) (lf 138549404860456) (lf 1044956066809086000) (lf 1409392645)) (node (lf 11437512784544503578662) (lf 95665565057064) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 68725718605909) (lf 122606955347988) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105535) (lf 1044946171204288520) (lf 2105535) (lf 2105535))) (node (node (lf 13892968591) (lf 119859854393408) (lf 9002956974950468698186) (lf 13892968591)) (node (lf 1026937276495052932) (lf 1135002771931004974) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892547) (lf 945860936248999974) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 8117477196528920117260) (lf 3211559) (lf 3211559))) (node (node (lf 85837127663781805736280084) (lf 702640711002193936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 131405666967755) (lf 1008919572671742024) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250187) (lf 945863680263340100) (lf 16846250187) (lf 16846250187)) (node (lf 3490135) (lf 1098992666072973332) (lf 3490135) (lf 3490135))) (node (node (lf 57727649128457) (lf 1080949679992406044) (lf 57727649128457) (lf 57727649128457)) (node (lf 8929206034056095482002) (lf 122604941836296) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549875) (lf 111055640625160) (lf 16980549875) (lf 16980549875)) (node (lf 783715955024183312) (lf 8560136018197622521894) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 40133315338247) (lf 981880387217866798) (lf 8560181066288524214332) (lf 40133315338247)) (node (lf 9224227824150620029082) (lf 1135009369000722472) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218715) (lf 115461539381268) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034753) (lf 882782497342128140) (lf 8658034753) (lf 8658034753))) (node (node (lf 13959831694) (lf 131952334995528) (lf 13959831694) (lf 13959831694)) (node (lf 1035945575395639430) (lf 116553870213174) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908965) (lf 945860936517435434) (lf 1908965) (lf 1908965)) (node (lf 3326259) (lf 114354578292756) (lf 3326259) (lf 3326259))) (node (node (lf 188431) (lf 783705504831881232) (lf 188431) (lf 188431)) (node (lf 7583965263) (lf 119854821228616) (lf 7583965263) (lf 7583965263)) (node (lf 7449731119) (lf 1004423676470984774) (lf 7449731119) (lf 7449731119)) (node (lf 3195235) (lf 107756703318052) (lf 3195235) (lf 3195235))) (node (node (lf 12617859212) (lf 954848888547098652) (lf 12617859212) (lf 12617859212)) (node (lf 121510330785989) (lf 122608834625544) (lf 121510330785989) (lf 121510330785989)) (node (lf 1693423836756623476) (lf 134148203511816) (lf 1693423836756623476) (lf 1693423836756623476)) (node (lf 1080971122617221136) (lf 9003056034351061729318) (lf 1080971122617221136) (lf 1080971122617221136)))) (node (node (node (lf 11476770955) (lf 119857706909750) (lf 7748542345840383574084) (lf 11476770955)) (node (lf 1548445) (lf 138546787188776) (lf 1548445) (lf 1548445)) (node (lf 778331) (lf 105015977410596) (lf 778331) (lf 778331)) (node (lf 3227913) (lf 747674507178983436) (lf 3227913) (lf 3227913))) (node (node (lf 10182981046450943836164) (lf 1008922875703066708) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 6107553867) (lf 8265096210403906191418) (lf 6107553867) (lf 6107553867)) (node (lf 16040911015) (lf 122609505796144) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 114354578391060) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 954842291477479440) (lf 303139) (lf 303139)) (node (lf 62127843385361) (lf 9298167932724164952142) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312605488242360368) (lf 1004423677142073424) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3277173) (lf 1044942872669356068) (lf 3277173) (lf 3277173))) (node (node (lf 8781505959233624260750) (lf 954848888547246108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951430) (lf 134148203995144) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072701) (lf 103358119936008) (lf 2072701) (lf 2072701)) (node (lf 954870333855924252) (lf 9002947950159027896362) (lf 954870333855924252) (lf 954870333855924252))))) (node (node (node (node (lf 1597575) (lf 13086818344) (lf 1044943972181000240) (lf 1597575)) (node (lf 12550824083) (lf 8265123215508996046876) (lf 12550824083) (lf 12550824083)) (node (lf 138003407790235) (lf 990868890211549196) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056891) (lf 990899676335603720) (lf 1056891) (lf 1056891))) (node (node (lf 5301739535) (lf 1080971125435793466) (lf 8560226107782356140102) (lf 5301739535)) (node (lf 1614019) (lf 95662343897134) (lf 1614019) (lf 1614019)) (node (lf 827459) (lf 134148203995172) (lf 827459) (lf 827459)) (node (lf 3490077) (lf 7453367388276404027404) (lf 3490077) (lf 3490077))) (node (node (lf 8043618171440365453450) (lf 123158389522528) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6241787917) (lf 1135023662652096576) (lf 6241787917) (lf 6241787917)) (node (lf 15638249700) (lf 945860937725395004) (lf 15638249700) (lf 15638249700)) (node (lf 3490127) (lf 936857579513495572) (lf 3490127) (lf 3490127))) (node (node (lf 126455515504802) (lf 1080943083460100112) (lf 126455515504802) (lf 126455515504802)) (node (lf 102158438020455122562727954) (lf 12818571284) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880243) (lf 891789696731021320) (lf 16577880243) (lf 16577880243)) (node (lf 3383707) (lf 846767993437683750) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 837765199141748782) (lf 7305793456577180106802) (lf 4630683653)) (node (lf 33539064487979) (lf 4832280616) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 122607492284436) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 1044949469739221000) (lf 2023663) (lf 2023663))) (node (node (lf 44533509398541) (lf 131954482479168) (lf 8560235120479169036368) (lf 44533509398541)) (node (lf 43435608825863) (lf 95665565270062) (lf 43435608825863) (lf 43435608825863)) (node (lf 1925283) (lf 1004423674323501094) (lf 1925283) (lf 1925283)) (node (lf 3244331) (lf 8117504218126684389388) (lf 3244331) (lf 3244331))) (node (node (lf 103914386186381) (lf 9297861653864642740240) (lf 103914386186381) (lf 103914386186381)) (node (lf 131405532717255) (lf 963886874261880904) (lf 131405532717255) (lf 131405532717255)) (node (lf 2072811) (lf 1004423676336767044) (lf 2072811) (lf 2072811)) (node (lf 3473755) (lf 1044956066809085972) (lf 3473755) (lf 3473755))) (node (node (lf 10994736881380318601250) (lf 6862972507520915324956) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 51132995624981) (lf 6375637000) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549845) (lf 127550328307720) (lf 16980549845) (lf 16980549845)) (node (lf 878304191582781456) (lf 7748515307749944885286) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 9740205138888510980100) (lf 1080959579020197934) (lf 9002947960054632546364) (lf 9740205138888510980100)) (node (lf 35738222026781) (lf 117653516058664) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766813) (lf 122610311200788) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050865) (lf 990868890009632780) (lf 17249050865) (lf 17249050865))) (node (node (lf 1812111379) (lf 138551552344136) (lf 1812111379) (lf 1812111379)) (node (lf 40136939708425) (lf 116553870278710) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876165) (lf 105015306240048) (lf 1876165) (lf 1876165)) (node (lf 3522871) (lf 134148203511828) (lf 3522871) (lf 3522871))) (node (node (lf 1564827) (lf 783705508053106704) (lf 1564827) (lf 1564827)) (node (lf 44535523123217) (lf 131949449314376) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194287) (lf 1099000917913403462) (lf 16175194287) (lf 16175194287)) (node (lf 3178857) (lf 127550328537124) (lf 3178857) (lf 3178857))) (node (node (lf 61026184060971) (lf 7600896313666168111132) (lf 61026184060971) (lf 61026184060971)) (node (lf 16443482325) (lf 114362027737096) (lf 16443482325) (lf 16443482325)) (node (lf 8389615723) (lf 891803990382395400) (lf 8389615723) (lf 8389615723)) (node (lf 89620666974236) (lf 6936777505910978658346) (lf 89620666974236) (lf 89620666974236)))) (node (node (node (lf 13624369291) (lf 131952334995510) (lf 7748569367438147846212) (lf 13624369291)) (node (lf 1564735) (lf 981901273039798312) (lf 1564735) (lf 1564735)) (node (lf 1827035) (lf 108864469516324) (lf 1827035) (lf 1827035)) (node (lf 3457291) (lf 9002776796880513089548) (lf 3457291) (lf 3457291))) (node (node (lf 5838921751) (lf 1135023667417153620) (lf 5838921751) (lf 5838921751)) (node (lf 7181262859) (lf 8265123232001670463546) (lf 7181262859) (lf 7181262859)) (node (lf 9076870068535266164902) (lf 122610311200816) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342661) (lf 134148203610132) (lf 3342661) (lf 3342661))) (node (node (lf 1368227) (lf 7896134284241535614992) (lf 1368227) (lf 1368227)) (node (lf 123709085573265) (lf 8855446078252865290324) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194345) (lf 990907373118521426) (lf 16175194345) (lf 16175194345)) (node (lf 3375481) (lf 936859778536783908) (lf 3375481) (lf 3375481))) (node (node (lf 35737416622097) (lf 1080949679992668188) (lf 35737416622097) (lf 35737416622097)) (node (lf 1843413) (lf 122604941901836) (lf 1843413) (lf 1843413)) (node (lf 114852675792889672658288700) (lf 114354578391048) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 981891931620196380) (lf 936846584397054000) (lf 981891931620196380) (lf 981891931620196380)))))))
set_option maxRecDepth 524288 in
private def p28382 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d5e3ce862c894f1d6425347558eae129a353c755094d1a963ae84a68d471d6c253415b8d4e056a33fc6a502b519c6351815a80e319fc038400d8ce20032337c66f0019199e333800c848f0a0c123424985060922205c47708150fa623c83e887db11e41f643eb88f20faa1f7c47907dd0cbe23d832e866711ec199439f853a0e7a8d0c4750915121e23a8486891311d42444ee982e63ba28c4c289231143e623f90f885730a7c15c5173830245ca8b3c28922cd44fe0b8913ea237197488d514f8a52453a89ac2a3226944de1519136a273169489c51238546448a896c2a322590e9623f83a4a1fb0a2c87e5199808643c22f8c2890be143ae22f90ea83e30a2c0f841f7851607da1a7c483069d108623f842085670a7c15942b1853e0ac2186c2a306190c1e1518306860b0a8c182434989060d221a3c483068d0d36241834c875f0a941d7425b8512096a12ac28904a9094e1448252834705fc0d1419f82fe067a1dbc2a5076d0ec615283b0833b05fc0ce42d785420b5a1fbc48107ed08960c18224839b06040e642d985420b6216ac2a105a90b4615082d085a70a84169430985460c22185c2a306150ed615283b4885311fc214442588fe1092211c47f0845109e23f8426a1c70a8c871449788fa125a8b8c2a1233145be152916e898b13148b8519f80860ad28cec55f0b111ae63c286b88e6f1d4439b46db8f0a1b6a3bcc5b1055e1bf43bc4fc581c24182772cee51f89466e34a8778a333014c27e82d89f7f02cc057802a855f0a5c1574ee988ea1974245444584be11121d9c2a507653b967728ee9079a3efa772c3c507823b92222c44522ed465e14580ab21f904de0b5825f020a04da8cac3c5210d464e1e683c5211146460538166a31f195423c918b07261cec39e879f0f261d1c398848b029a0fb28c6c4d70a3d1a8637b86a0a2ef05cc8bb518b821617941c9840aa31317a412a5165a2ca3dcc76983bf1ee9123e23a848ea30f120423e8400a30b13cc28f45598ab6156426351838e961e0e3c28782a30311d40b68445091545fe04a8148a2fb45f48bf812f026236528bfcdbd025636928becdb11b3604b4708517b9e82423c1e190caa0c30a5c01f80f522920aba1d9c5a5076541468ba88089fa7043c04881409f8b3bac7e983c31f893c3e78790610786414281ad0191dfe0f0c81a43b381d60eca8bcce971caa0f0c748517788ea1974245911f052145d6461825f114145ce1518539098d45c625b801f0345095e14482568d8b1ba4362516f88fe12041d7516d89f613dc323516b838a095210dc17d043545a61018ab4a2cf17a412b5165a2ca3b641dd8edaa2cb0f241e18f90a2c70a941d9467b8e8a19ea75dc2a109e20b52758ceb11d760cac7615161a0e641f419590848e0f05fc279819e8d8f1c1c363515f813a07a212cc28904b1457614485e904b1456e0888146a2b3025406a41f5851607d28abc4cd0a2d159e0f885638ace158c263515582f601a40e1515385d613341575151863e0c741899078a29f05ec03781c28dfb1d1437e514d81c600f41e29103229743fc07a46958e8a1a528a4c6ff0d2f1ba434b5147896612d42fa474f8cba097c141874f0ea21bcc86850e789fa439a1a5c47d06fe02b41a5514586f219642a78672a287153c1438203013a079a8a0c651051d44fe23a865906f2123289ec6bb0d5144ee03781c08d9b1e2c366495583fa081c4aa4f49836206ac7a44fa19eae069c7d0513981d60eda11cc2850471446e140911aa26f01e418351358226043c18351338f3e1b1a09ac475091a04d4898c7490d371e4c34d512f8156035a7d3cf5b1f4e069c6ff41a182fe0682896c0790611439e0bf90e6a257054c0655129820e1032893c54f03fa15ea892c54f032207a287ac483016e43d2891c07906150e962f583a50849448623a81732236123488fc6f3223b1d443a7511b82e60a4a88cc47f051217cc3235117879a038407b418b899e062a88ac189222701843c6c6ab0ceb1e3433a51118096018a887c1b5031144360d98188a21712bc25482d4831b05dc01c818ca21305dc0c651078b0615fc3235105878a038c07b510389a60632880c0f721ff1abc349c7670d2543f62af81f4a1f7176436c879f0efd43e62f38424a1ef01e4297830909060d34319863b0afe18742a34725854614e404083088be317c412a46b58e4a1ad287ac569069507ce14581f28ec3120c2b4834e8e4f120c1a547078f3e1da2380c78b0e0d19a633487008e4b1e2c3af47138ede1c4a35dc78b0d7519b633687268e131394162466b8cd61d82369c66d0da51b3e384877d0e491ade35b878d0d9d0ad614f84db056907be14581ee8d7b1adc3c686bc856f0a7c15b50f38f161ad2878c29f056943be36886bf8efa1afa876c74d0d131dbc34450eb8bce044c21250e9813a07fc06650e780a6068a148c281052143962a7836d0cb211dc0b8848d0ce71d34339876d0af1438e0878113061543860ae8146831305dc0c450df8c6e18bc0888256a1af435c45f87c30406211286bd0d710c207fc3eb50dda1b2260486dcb5906de25ea4c0c36706d60d4c4c050d986d20db41ab8b36a1af080410587b8a1ab013c0b3495f8402082c4af42b980860ae2869d0d321aa00bc0198e4ea1ab434c6d580391b29434e0188037007a365a868c173051d) (q (ReplayFast.packedGroup 6 0x151a39ac0a524851cbe04f87350e5e1c743a383330c424ac2960c063257f1e340c452bd823a17cc212527f8c9e49fa95dc0a7015200aa081d1c30525021e043810302714ae608285e3048d4ade139915ca56b193c218848ca56710bc17b8355215949660b8836324b14ac60b88375091d4abe2e480ff04754ab62258138a557114c8f2501fa03e0b7c80b52a98b5208ba953c44b23c94a9626a82aea3cb098c8f252a38e961d343c1876d0bb218a42b952a1a53600aa504c37306b628224ffc36113fd46f68de91a0a53f17848ee529d8b8a175a94dc0e902cd28862238449085e288294cc34f0709285622384490882285294bc11104da050294ac2890222059a949c459092d4a460888258a49b15a405b834ca42b03fc90a524b84ea492a4bac35506de0d9c4ba515b88ca456a8a1c16f2286196c89986eb0525148e3ab924c8a4314842548522a25705a4345869f22554a3e045816906de48b4946d0ed019549560889254a24b19640b891248dbb03fc2e4815b0dba08e2928d251019549e62b49278a51707448d38388a5130e2424b52878bc21802942c2030af14a0e38e874ca50309c48ad527fa342454c2ff475d8dbe1d728eec64f23b949f67df81f4a4f70a941518422a4f302dc0fa52778222051290ac5c904711c6e90a871aa4eb18bc3199273884e49c60ae8726a3c7478c09c526f8d3e1b8a8f2c1050bc6479409c513b8092139c89d526da3c617fa205c107081549ae0ae8426a34f02dc8d35269a2a64682933c15d01ad46e60b991b8a4cb047412b52639c7e373c0d48de2a4c31234876922ea4bf1cf43a4525d852204e492dc69f0de5496604f80caa413482415751258a9a027c89251d78cc2475a92bc63b23d949560e2915ca44f04149135253821a043c015522784c6489a928c6890cfd493e39e8718a49b1da42bc524b82224572924ce891d020c5474152478b96191a922c2f72487155c198459f8b3e191a0f3c55703cd490633586aaa47f438c1a75229822248a291ed23d06420c64807523da02a0c5c812523b8cce48e63549108a46f02742a79124a46b07148f6815d22b948ce082825f027148c61328651052148be04e81ff019548b6225864f091948ae0e2862f0c6609640ae91eca28b080c8a25229838a47b431d8258a44f178c12452258cc6125a911c2a920e948860b9865d091d487e2408166a43b1944148921b8c0248663bb86eca42f117420052158e660fba909c043056548460a991f2a41f0414906c1390d361d24244520b8312482635986fea40f179417b840ca40b029419952038be610a2900c1d501b147fe2a084c6a3fb024c047802aa3f710a421383a308e147e615e91f78b9203fc1f751f583fe02748f9c2912386032a8f8c0a901ad47ae2a7820123d547be05591ed838a07ca8f5d1c923d31dcc2bc51e78e761a628f2c60123c71a843cd51e1834e03128efc0ab22b147768af848ca25744ac09c51db89e606828ecc4df0561475e2328496a3ab044c21351d38a9a0cc28e8c3c520fd473e27e82d6a39b178420651cb8e0a1e628d6d1ad0af115f612481bb03e515de2be86210aed47260b591c4a37f46fc8e3c6f3223a123a8e2c65b0521470e34586f2a38302ac0f951bf8cba0a428ded131027146ee05591a8a373197414891b7a23e12328dac4d90a3d46ce3b6857aa363405418e8e88a35f04e4898848c8ee71bd43b951ad891e1dc688e8770a35702ac0e291a98abe07ca8d3c56903e54696278851ea347136c158518f8d121a728c5c66d0df545ae18b8f70a2bf18048a9c7770e913d7e0d78f5ea29b1bcc88e8ee8a2831d5c3a3513b8cde1a8a894c15b0eb1449606585790d1a1dca890c55d0699445e2f08784a21b15742c4510387823bca87bc55f03e143a63728752a1cb135c87b50d1885e43927d0c5c5231d159e1458566826b05b409a4f499e923e82245c655091525560fe91248f4f0a0489047a588ee462a3d1c03522a51e86143915e8f3f0a2c8b5479d841225523c9c28122811e460bb914c8f1714a489d478588ee44a2384c2990e111df601e91028edf134c884418b82ee062a3a8c03f222d1d16267910c843305f410c418582ee0612149c2810525079e14381e6837f05ec0df41c382f6070a0e0c17b03810c0614d83008e8305bc874448d88ea1232161c29905850b1e14c82c684770a1411d419982f206620cdc179033507a614381e8846f0a1411b418782ee061a0dec17b037908760be821c8def0a04868428f85020a3a146c28105190e7614e839c858b0a641624399853a0e621d0c29d07410e6e14e839a881b11dc206433188f60cc2204c47708111bd637b86f48dcb1bdc37246df8dee1b7a346c6f70d19056e3a8815a8d3f1d4434f471f8ea21c7a382c7510e811a2e3a8868a8dd31d44382400d8dd20032359c6e90d6519f6374867c8daf1ba436b466f8e8a19ba342c7450d091ca63a2872880e31dbc038476d8ede1db238ec76f0e391cb63c2872c8e671e1439947038f0a1c0a3bbc7930f211cf63c9873c8e1f1e4c38747578f3e1d5a338c79f0ce11cee3cf873a8e5f1e7c39747178f3e1c5a370c79f0dc11b663cf86d88ecf1d9c3bb46e78ece1b9a365c77d0d951a063be86808d4f1e2c35346678f16199a391c78b0e4518b63d1862c8ebb1e9c316475b8f4218b23acc7a50c59) (ReplayFast.packedGroup 6 0xcc88840fb83ba32cc65380fb058a349c5f4c2e5179d0cae07180f4858b329c16e82eb17a903ee0ee8cb3262203ec1dc82c50587010416142c59966351c26e85bf058a0be60da8bce858b07746538cb31a4e13940bb828b030e1aa435886ab0d7619a433d866b0a2e14542b686530a8e12cc2978531034234b466780470f160b145e7854f065600cc989806081f70774659931105f203ec3b286b3030d0be614581b5033e4c245fa84a9096a2f3c5e585c1177218540708be90792418207dc1dd19664c4407d8bcf006607746599311030e1ac433d8ca72222349a163c4dd0b8212ec2a340fb83ba32cc9888ca70082062435886fd055e03ec6ae8c4909ba0f0c1e48d4f1aa6166498a40fb83ba32cc988804103121ac437e82af0d5219a414b8177051613948ab85150ada4c7c1e183c901f6011c02581a117ea2fa425484b30c2a151a07dc653058a0b1c2a683570b8a4a743c387370e3e0fb40ab80fb06620be4337531f83ba32cc988804103121ac433d911117714c4e10192850d8e1e82988cc791932329c63f82dd185a4c4464983c926254c761058203155d4c4663c8c9926220a2c98e8c9d09ba18542e084b5033d4c766168c791932329c63f82dd079a4c4e145819f096a4c4a98dc52f22594c662cc931789ba4c5630a85c0a623329c63f82dd26214c4e144906101b603841128c72a6230ee49848c731f8a30b2987c3cd1f89455e02081890d5619ac8ab530ba4120622984c289051606740cf801b196d4c1603b81cca60712441c74cb5807a32d25ecc66b0a291c26653828b033a067c023801909662f545ec830905ba0ca43845301994e13945ea52df85ca00cc96f478d8f1a062a97ec28905164bce29c808103994bc637f92e78d66062a96fc04b25814b76019818a9967137c65952d7a4821452662c69501ed330600982b6997712cc1844cb7896a0892659c1dd196643c23c6c78d00c532d607092e699670a2c007819c995b1aa433487088e531ca435849818cde1ac24bac97513022cdc1ac897887b718f40af83db07c61092655c63d02be0f4c1ee8424994f0a2c652c4fd1947014c0d04c6b807a4b9a618c52f22452f0e00c809893b71acc88441dd83ba30c230cc58507090b0e904910884d3139416141dd93b60ee40ee8cc5079a0f146568cb704d21aa433493031982186425682b300262f0c6599162980b103c891461993b6077496f8cc483bb276c1dc930518d600f40ee82690d521ac4366869501de137411682291956329c12f821d0b1618642e04ba389c20ac24edd30518d600f48a58269978631ac96b92c88423452c88441dd83ba32ac0ea8211195a09a41ee821123b232b2134cc0503ba32ac63582691982133c618803d22121ac434a930502be32ec0a1812d01ee09e422689f2842330140ee8cab04ee276c1348cc118d632940d98279099e30c401e91090d5a1b2c35787670d621bf418b8cb50a5e022c108856d0a8e137466292f3079a16c428482ae93b709a46608c6b194a06cc4d441dd98d609a466084cf186200f488486b10d2a4c14144815f051609740ee8cc51746329c96e8c05028204ac4ed80f7047e0ee46518531039a004404084dd196a0adc97852dd9746329c96e823f03a6328a96ecc6b04d2330414492dd14952e8e97d8cb7174631ac1348cc1099e30c401e91090d621a549828c05025603ba5d1c1dd198a31ac1348cc1099e30c401e91090d621a549828ba301ee0f0c1df8cad0dba32ea5d1c1dd198a31ac1348cc1099e30c401e91090d6204bc65d9301078632b436ec4e12611077612e8c6b04d233042678c31007a442435787670d621a543548723260a2e8c144827f051616a4979822f04264bec65b9105078a0e740958125025216cc6028263159e2a840e986dd1946077465252dd836a2f0a134cc6b04d2132426a84d3195a331496e92fd26164c3c0af919f02854c3e1f089e8a617057c98483e313d24c1e13b8140a5fb31ac13484d3198a135465684c918624bf465d83e305614bf6096812f260d4b761dc8c6b04d2135465684c9056109a66358c31007a442435886af0dce4bf4662930b26024b7430c826904f232aa30cc619195604bc30a8cba8c3318642278cbaa6031a54980530b8bee4c2c96ecc3125fa4b74662530d8b32170296ec3b909b217042cc8cb707864b72985cc6b186200f488486b10d2a4c1407a530987c60ae2983ccab03aa3012979c58f25e6329a980d301260b038c0708cb725f6329a97ecc6b186200f488486b10d2a4bf465380e126024c0e1dc83cd234632b2980cc6b25ff00f407a52fd98d630c497d8791196d4bee14492f981d6169411252f78a5e151a97ac4db05714bce144858b0b1a08940758cb6a5e30c5c65652ef8702035a976c23f04394bae34086aca5d30ee415852dba5b60622973c0f521fe062a659c3e707e232cc17284e500960b1a972c03d01ea43fc0c4515785ba13948ab52e387e24b8627882d6a5bf0ee41e692dd856232b296dc5b125b31d9c35752d783623292942c54f25094b561c09120a5a70a0c2f18756a3e7196c0b7820b23e54b4625a82d507554b3e0c0817f03e10eae1d583f68b3f168c2cf52cd8bc61802965c491070d4b2601e8184a1a3080c86852c7811605a409c52c589c24662961c6630706125a958c54f06ee080c2bd52438a62))) (q (q (ReplayFast.packedGroup 6 0x49410e858b09ba4c5c2e08c1d0bee04bc133412581c2028407b83c30792306498c8c1c814308fc60380e1052e0a2c097826304be307430a8adb156e085c038c0fb02f20a241458197032a1a94333852500ce0732036c4a7030e01b46838d5d199e08fc67280fb05120a2c0d281db145101b602084d5045e4424358869500da30f403880a107860f2468793191a21028661e80fb05120a2c26e80a10c2a17042cc8d0f19be038c0ed80f7154a098c56240a1987a03ec0af828b1a22051409789c703b6337a038cd5d199501b602084d522121aa436686bb00e201b498f823f014206fc0de84a500160872050c6c301f501b602084d522121abc37386a90d9a1aec07d80e10792028411f8219043a12942c581bf0386076c0f1806d09ba17042fb826702522ee430a8bae814335741e483c319ae4c6466c407189aa01044e88a4f2212038414b80fb02f209fc14586a90d621a5407b8129024a28ec12f8ad7155e08c410b8197032a1a9c333852505fe028462b8071174a19fa51dc0fb05120a2c51d4a4f81f60a24145823f14772b445528191149d274607d82890516357461a823f154a1b0e0ed8c388bb71bd43c444a7830e31e460086c3185a31dc639815f01c200fc11784a702420514077868f0d9a18542ed83d91aba3234637859325d91b5610e86d70d49176e01f80e11aba137463785c1047e162c2cc821d191a1b541e18cc4894f16a463b84a701f60a24145823f0bb626fc4e88191134d176e11f80fb05120a2c09481250bb62a745508aa90466195c2eb8a29177a1e240d586f50525176e5d080fb0512076c0f18bb9159e2b4c32b829314762ef437781af0f06176a5dcc0fb04fe08c40c8815b0de60a245258a550cae0a4a361c1d5180113ae25584e389761702115c1990946086a0c3c187045608a464e422b830e300411584a79aba31ba115c18725f632342c6822b180231e41e086c3185a0a2411280db003600fc2538c3108060e7c395869701e9129e64683c10b1a13ac2d9829701f605e431e815f190610a42948bb9094e138c273830f1932145c6444bb9990617dc01f86930cda03dc1cf8121087e324c2368491061e3222275c3c10b1a0a5c07d81790eea1d9c35d8723073a0e7c1f3840309d6448c6418bb90f1513ae07d81790a4a12cc25382d709d631fa361d2fb191a0f042c684bb18ae31bc5f486c30b661dd4391839f0806448c641806f0a522f8a361d2fb191a0f0425d8c5718de088c26080fb05120a2c63881d503b631dc2fc8c930d8601bc6418c3118a609841328aa508ba26fa629c28905162a84557826308ba2702361c0fb03b60a5c0c1817905120a2c3618aa104c627040488097185a00ac01f80f7008e199c34746c381f6076c1308265037a1b0c6168695007e03da5f4cbe918592f8e35d8c5718de03ec0e08bb983b631c224fd0f3033508ae0c3822b09a231e2115c18725f60a2463c8c9d0b36089406d8c8d185a0f0c01f84cd0992127424f80fb02f20a242cd8225003608ac63b8c99180235746378bb90d1e1c8c1ce839f07ce100c6188c8300de199c02692e118fd2ee607b812f2626324a0c3c18709aa134c6324187a5e2061c97d80fb17722f8c6c08c531b0e06946804d8780824c02629c2291b212f8e97d8be307720f0c1e483cd1b0e35f426c859b26292fbe009802101312f8e0208be317de08425f1d2fb0512314c2c5858d044a036c02080fb01ea1a4c3578be3034e0622629c04125f603ec1138c53034a1e4467c4c538512062498086b10d5e347c34a876701f216cc131826514952ee6630804101f62ee402481a703121ac433d806305d214842c28c52a64312b425a851ea63f357461a4bef81b62fba107c1db041d4c4e30a83df0b814c0698081888a2f135c28b52f1a5e2310a988c1a519c94c061e280e322954bc697d8d350f2231961148d4698af0a241459304830f061c97d930118ae4bc41e0822918c94bc6020829701f606a45dc92f10f454c060c38041052e03ec0d492fb03161ac434a86fd26020f343d1832b17c54c0602080fb0352062c97d93010452361a980c6b10d2a038c1e180f4830f03ec0d48187179e1aa48798c0f01f6139c0d48049033635748abcccf03b633926aec289051614c49824d5985ca44425d9c5710a2900ee01d8035005e303a01dcbcf00762eca6a9c4e50a29353e2cc91629a831364693c3e1056d32ce07191050b6610fc1cf41dd85120a2c5e540fb83ba0a2c38380fa994f010401a8bbc989312ec0e64bf58cea1aac0c24bef81c60a2497d82250b36361a5f4c0e101c631cc97d8c8c97ab0624358867b00b92f2e0eb85310399145e2c2851881f732cc07d8517099e133463c45179a82135464c40fb99660774653931101f635046ac804117de012c16f92c117de06c468042f980960b7c03142c58966151a07dc1dd19664c4407d82c5052e010417c81890d6219ec37e851705d61e8c1e6911103ba329c6244517a6220be428b470984f2151a28bc04103121ac437e8ca717aa0b7415783cd17710be6020829702ee0a2414581b5033a067c9849301003212cc5e581cd0b1e2f1c88486a90cd21a9c2948708858b32cc17c818703ba329c6598d2709ca1aac33582c517d21452162c6ab0cd607746538cb31a4e13941628be90a2d0b16358867b03ba329c6938509179e) (ReplayFast.packedGroup 6 0x19748a6829298170f746054c35986a314c6284c5785d62eea629c08302c2314c0a08c5707ba1a5a629cc5318af0c5c6234c5388fa11fc1ee846a9867120424184e709ca30cc8b88c4a87630f4c1d84c4d8902120c27384e5196245c46954c418902120c66391711abd30f665f91711aad30d662f831918a10636267818c985b11fc2419136959f16345679104984f010c60cc3dd0565303623e8483158b2b141c34c01a30617625f1c12117c52fa62c785b287630ec48b784ad19812b5e6008ad717d20f846a24be995ae30043718d6f07be0c546c64ad797d2309c6c98c63181a363460c8d4518021b8c6b7847d08fe120c1878d7925962b5c2fb809508d930661ee8c00980f137c8cc4c0197d2309c240847f183236141529139076245bc4ff8d1318c6004c2c584ad1b26301c6c686e31ade0adc6004c0788fa11fc9098c0708d211ac6a285f7024213442d9919b0ea130665f48c2708fa11fc60c8d930b1a30346c6921308d211ac6a285f7024213441e08c63007e2b3c07c4c0d8dc635bc60684df180130666148c191b1930a623e847f1411306626e8c0d97d2309c3718d6f2332300618a8d4497d32fa46008d8c981711f40b0847f08d61a5c0a04c07890211fc1dc83cd078a35146c282b300260ec2600c6e31ade0c5c6a28bfb89be2fce1ee82b097d31b8c18c8d6e97c717dc2364bb98c4212325d0c7830bb12b5e1dc83dd07a235146c2803f09a2038c2c68ad0954b082c5524ad3890211fc4ed4ad181ea2b3e8cd85b283cf02940f347718ee21232562c16509be2aa68cc80d2954b196c2a6816f06ca2a8414947718ee215ea550d1b30de1019601780bb257e019254ec2d305a228ee00784a921e1282630a846893ff16648b749db854a44e2371c47f09061b4e29783048d2f11f423f861b08d1164632786028a4b114c1b8808b02d21934132820b24224972252c5f3023a0962123d23d2491049e02991ce824711d422185af0916460c2eb40fd84de459a051ca0913fe27d2026d1d9009a048c0938dab01c616341dc802d002203f46e6830b08060e7c3958697220a04b40514127809a1e44123804d09a6048c2c691d9077200b400891090d521c8c1cf8403061636dc20281268583276c3954247809a476407184d30b1a0ee401691090d5e1d9c2d982470bf2049a123c0e301ca36bc1138db082474764297812301c636dc18c812787ba36f2091d1d9009a14bc2c683b9005a003c0918dab1b6e05dc269806b247212cc292829d0e461a9c333839d07ce0b0451d4123a3b214bc09187910099048e6e680fd8632028e1ee8dd2809b164471c8dd702ee37040718bf317ee47641dc84df005a0054008829f053a14bc1858403153a1aec391839f0736129424e858b0da2131c70a81d11bea01a48aa81c10cce028c02680fd1c9a1b4c358869501ee049c091815b0dc6091a54ed1d91b82038c016868f07722a8407b4591a3b20c6454e42478b22164c12345178b0a151c2598516954304b454ec3dd1c95013627984f11bd20134717468381ee1a4c3414a4f81ee0e7c391868e94770b5c6da49d182564412373c5e708411b4e26791088da304ac88091088d9b14bc18445398a720c2a361d24103111b0624883848d7f11a408984708d6f11a423882ff822610a213fc1b525b9018e0048062838744f40e1422b82ee1cac359877c843712ac254833505aa084600c8308837f09d48ad4199807200cc6ce41258392046412940a1807a08fc07081c30d821aec36986a9043a12748844071834a0622033c4a7030e019c1dc8199008213540df822f00e2302c5fd8c0d01c2442435486b10d661b3434a80f7025e028460e821d07b2164c60c40718456135402083b900e2310409280e10d521ac4391869501ee0ee41ea83df1a3e084469040718082135488486b10d2a1aa435d86b3045601c46ae8c35047e453c626863d02be0f541ef8425186101c62df86cd052e0ee414580e101ee04bc1ef83d51afa164c10e821b047e098c12f8cd900e22ada115c4d5008230f468291090d621a54115812f07be3442115c3b901ee038c1ea8d0e842310f403641bf894e08440cc41bd851e176c2eb419980ce0ee42538187181e310c0cc81bf007a061c0de8d06837f134c37341999a0e03ec621819901c200f468a822b2212126c24e8d5d199e08fc964821d03221b4435f81be845734546838c4301c200f41dc86b10d2a03dc0978d3b07be08ba0ccc0fb2622038401e822b1a8e066468a818501c20ee435486b10d9a1a5410d80f70b2604bc69a83d91a75066601e80e101f61b0c0cc406780ce09fc17f422b89a6163c0c4821b0d9a1aa20ccc22b0d52062424e849904361adc0cc422ba1e61b3411546e7845a351a361c1cf22ad0bfe0ea8c0e84ff019c253821183aa08445fd426780420732108c1871816099c11682111851099e1e6822d185108660b5925c8423010407d81790efa03848a541bd81c20842036c0e500d9065e26a8041221101b62c9839e80cf129c0c3806d1a2a3034620804109aa341407081250d521ac437e8bcd1aba333414b80fb02f20124333806700de346c2978309032e0abc16f82e91a320cd468e419787860f2468f8c051a41049607d8189034a3382036c4a7030e01b46078c0b17f6010426a80e122121aa435886af0d661b3434a86e7045e)) (q (ReplayFast.packedGroup 6 0x4b9e13085e30b5e17fa970c447090d2cf61b3835516794b766a2924f1af14b6607f92d8a5b70294199c0ff06654b661a98332a5ab0d541b38b02a5a30d541b38a68a4d349a49664333857a17241994de7836606946f352c181c62f127a8c1b7035606c47a851e38c9616bc8f152bf889a4ae61548326a3ab117c8ea4ff58caa123a7f2cff505d63f92956c42907a211c294fc44901163afa1f6c0ff07d94a7689891a0a3d70dcc8f5475d850a17243ae92ae8e37193c22191a086671c6c199525d88960994852525588ce1872924c2f721550bce15482f2a48b0aa42278ea4a4730af48375233a46606dc0d98dcea46f109c210811722c548ce7c681b11c7d37d628481731be948c6154844f064d46de32e91b70ded48be15e85c507dd48b632c848ea45319642434e278ca6389a908c4910c39482e0ab8332a40f0bac1728f6ca3eb373c7b882eb1f1947ae2848df58cb237d424751e3889a180a8e7c0e702cd46ce08e81150769466e019827f05ca012c88951838082062224fc49f0d5143b687680c6a1f743ec957517187ca10027f6cfe51fda0b7c6f7423b8db208ea8b7c2650f25456e1c280d4a2af4a6c1da414b820e478c943413d8e76351209dc13b029604f28aac2132429453622587a3226204f28a5c2d5016607ba651cca300a615a465851439b8606b46ea46b589ce31b435a8514a23f373c88f8f708247171c09151419c5e393416e8e22a27f3c646328f428d7b39b405d8dce83371af40cd51398676014c16a512587fa0b4288fc2df1ef5443e3bf87890db21bd411d814d051d44061478ba197421bba87fc1731f9143ae15e83eea13f05cc84f50a59dd2447c37b509f8cba471c37b50718bca45027e4cc01091d3f162e385d89c73460c2474e298222095a713c5730bb21dae3c1876a9c2f02ac0f74df58e9a1db42b94de982ba034a6ebc337225936de25684a90346006c1124c5b8066316a6d7c203246d1de61df87788a070104281406583620192368c0390da1048e32581229b5710c494f472f86be1cba6c9c365224936360b692ac9b0f196c8f54d8582de47d2626c16d189930ee0b88c3a9b0300f40c449d1806e27426bec20b228535e605292449adf09c49144d458216481a69dc16f245d122e23a848a92ab0a1c4aa4199808206621d5c5cb0755349e13192b89a4309cc92a4d1f82d648c23d1c16d24590a5e14b87a28f1705ec3c5477d82ee1df237bc65d0ded347605692d49a3711fc8754d1982ba0352689c8ab06a6229a688cd111a26228c12f880a9a27098413287e89a23221c46282630fd5343e207830a9a1713b427786469a0b171c11c4cd984e2335e0e284a499a711649124ccd80ee01cc0f94ccb891a4a0c1994cc782261092662c4b7095e1462660ccc105da0b847144cc1a14a0b8c7224cbf8a1e14244164cb980364b42658c4f505a932a60288166993b0d9c1b58369133131a604f8363065d31961e383cd1e7d318e64e8c6318d20b946324c63993a318c70d82e11c4132766548c69193a3192654cc631c2d327663482ed20d5324e7c682e31ef93196632908298d30ba46344c6b89ce066a634c2eb05be427a632c2ed05c641c2631cc631c7e0b747134c6385ce0b6c7164c5f85d60b7c7e44c5b834e2f5262bc0fb034e06945e44c51890602b40b34c4d88664682620c47508f22e2a61fc561098d30ee101809d06f24a3489f47a78cba1e9a61bc59b0b8130d603f8415061530ce1c180d48afb04040ae857c981b05ac9194bd78caa4a725e2c03d22020622567c1d319a527fe07192e48ecb4b9c3b2475582ee1df489e878a89cb133c0da91110cea1aac88743b7876e12042418c62876f140434b83b70772461a1dbcbc5036a31ac07180e1076e2f5c2d284e48d8743fc97f450788fa120c1c340ef8d621a5407743b7890211fc06d80e3076e2f5a282c4cf03661b0c5d944e58902120c60643b189ca139c2808bc50d2e13942738507188214146268499090211fc0188755221e1ac434a89ff07622f5a4ffc0e3078a03d23bcc12f0bf22b3a283c505189a0f848c3450589ca139c282850707720f341e18c4113fe2f5a283c50509ca139c24c84810906141c6208779186645c47e28229195130ce282849909ca139c2838c410ef23f141148d0a8ef3139427382eb1789141e282803f0eaa140e24c84a30a05141628086968a07140c3bc82af0a0a482a281c4990946140c28392da98534b640c44c0d9a1645c46544bd78902120c65c91711aa12f16240848317ae45c45e24bff80824c2a3aac4810906319237cc04925811a5e61a8ad717fe30bc37c8697099e1be49628c4700821d5437f86b30e8a30ea3aac47f186231441578315077230a462f46f998ae301c6234697986a2ffc56b8755188e30bc0208c69187e11fc6188c51099e120437c82af062a0ee41e08c5f18b61a5c1529139045d1be623f8c3118a20a6c267817718661be461b86a68eab30346348c3f08fe30d45ff8c3118a20a6c56b8c2f099e05dc6198c5519261d543358c3b1767133c0d98bb2992711fc61a8bff1862314461bc52903a630da646c0431a4d30fe240847f0b1a163c62d89db187d320e0b280d698ff0f644ff4c358dc630d263bc0390e8931ce1c28d3298df0e146b14c6d89ce01240d7819a98cb139c2728c6398da45c46404c5382e6) (ReplayFast.packedGroup 6 0x19f47008df9062a37f233ecfa30cfa3d2498c8f568cfb00d4266805f0cfa19d437f86ab055e09fc8b24e07a04e405c18a903698bf407c62f8e211c56372470f8db31c0e38741df81b3196938ae16e8e25062a38aa710ce491c420c5471b4c5f98be0b941759069207e3c448238f6d1efa3f8a62fcc5f209e3ddc78c907b208a3fa47bec5292759317e15582df18be3df462dc04918b5407e80f8e031bf60b746fc501fa03e0b94175900ca4c728b452c820114e544e6539835714d12b966ff8f5b205a37847d1931880eb18ec319861d092201d24fac4f5227203ae70b856a80eb18ec319861d08ca115c215935b0a56191432185490c7e499c89780d718a2074c99480a90ad64e9c658916d265a03ac1fb8ae500ea27d41ab8de081d703ac11750d987ee10027f2c25f27553d2e86c8af0967729844da825f14a12b761b38369123527d658189f516762b74577816b0a16097c9bb4ae595ca2c2a03aca75145a29645348a4d147e29bc32b828700e937867a59262954337345848b5b16b227f42858aa09b9b37346f08f4b16730d5459c4fd188c2125a6f0cdcd06da3d2a6e6d2631fca37840d48dcd061e37226f0cde1061e37727a5cfd1035e06d47a54fd19f1a069c7e84fe59c420c3c71b4fc383223f0a6f7cfe51bd637cc1738dee9fcb3f941769398a75f4ebc7098e0b05ce383a9d7d3af05da0bac82553afa09e0ba482e5191830646427d1c04b00923e8a9cdc5a501d54cde975818496bf05fc9cd4b5585be406a572c28116be2b9459c8b55266e2bc29d6c06f01414e5e9cb836d06d22c22550d0d90cb62a848e453ab820a08629d4c16b26ed4e9e1378258a74b14242bd53a3a1b22d628abc6450c86455a9d0cf3907823c5a6fac3731be94e7e32d8292a73b196c2bc52558c7618cc908510384f618ec31992549df3440c77c52b98e1e4ae28e3d1c722353abe16f8eaea73713dc263539985d23fa28d6c659235919ce3398488a72f2c2c1b38b288ed71dac2ba51bf82e62c0632e91be93c72c04130826513c52c06580825f14494e560e2811104e209629c0c279038a08848c451df8106075a874c225045d38e61c291de844709e401593810b6e088c1174bd7864a1c3c3a447a38f4643a49134b318caa38e45eb4973926a25ca566cacd04162cc28d7c36f02e246ba221c5af088649fa8e5c65104c235148e592cca35f022c8d7539385ee3aca4b2c18103ad24d649a893704c625929c8c5b7045d4e3e3e9885d03fe22ea9b4c65726d14e3621a931e926b09841328934a7174214248908ea63b4c749c58b1ca6b718ec319846126b52b3659881ff15994e2e0ff8ac2a71325ac4c4820112b14e1e2958546a70b09ac12c4ff582e23fd29c1c173091d25864b08972a70314ac9bfc545098d4df63bb85faa323464401550eda1da1232600c655180103ae07583b4a6f7421485082df1c814de62bf9340a4b7303492d936096632cc41018ab6a6ef171c880537582e24dd287fc65721fd4dd632a83751f91268642481ff115125864b0820113414dc60ed8754a2d34dd49b8413b8d3e04ea565c969159625ea4ccc99922d2082c9bd4999a6f226628b4cb2903fe2b1a565c20112ad257e9bb895f165e07fc565495f92be45a29bbd377133d4dee1018ab0a6f3256c100896ca6ef257c4b853758416080c5565373802a008c04c4bc3801e2f0a9b8cabd03fe2c2a99fd33f06aa0d9c464536f8c7e0fda9b6c26502954dae16e8d52a6d3192c5965365862a0c8475c4aa384be2a8a934c44b24d1473e26e8546a323191432191ce8a6b1914321853526ca46429b3c0ad06fe03529b2c07d0a69249649288c10402218a9b1c4b9097e15aa9b0c657051d2bb64f68aed04c62cb29afc3d508494d7631d863308b64d6e2df861ca6b309844ee42d989ea0b629abc0ad0691440632b9100a6ab02a402a41cf8c76073c12b8534a6a700cc88a51138066444c0c24ae58b8a171c57245358a6a07329a8cc5107094d3e26c84eca69b13d4168534b91de0d4c46d534991520d4c4565347a4ba2cf299ccb0926722d629a2c5af211d45360b6914ca6871244846534189ae13b299fc8e906a62352950c6450c8618fc02a83f7054a4a82992c4b726494cf631d86330d82187299ac6450c76190c3199334a67714cc184460382d6180a853d08f219e0b74853533984022aea99bc657263d01d62e3931e80e701d4039816692930dbc1aa8948a417014416a43ef8b8a0af490583ee9b8706b46e15335a2da068296ad2d5162a0d4c584533396220d4c5825331a5aa22ea94ec15d04b541c623a9071189946be22491ae9c53112c94e8d8c84db09b41108e2898033fd42e28c00a65f378c0d88f4aa5070d6c15e848f2506481200ec01d05a90cce052835b06654cb606c921318c54cae12f90a48b4f0ea42d345db82d609943c985db26254c8e32585af2645488e1a99222a65312d425d856aa63f11ec6a285e5263d49562df9254a64f0d546bc526584424992992c4bd0ad54c8e96985e304c61e3c2ff531f8e7a1d6a276c4ed0a314c66019911304fd30fe2b28c3ea62b088412b53138c9616bc2eb4603889e194c2d782650c06486690c828ea62314241548f18a1d703fc875530b822203f2980c183054a169426352ff9efa0b7c7bb52f1830205fc70b52e18c9e4b82976c1130285)))) (q (q (ReplayFast.packedGroup 6 0x4c9623b847901c60e6a98ec3b91b9901c626a8070a5ff00bc03052a18d6609fa8ffc659091907a605281e8a36f05cc8db50d58a7a47fa29cc0810a713fa6029931c9fc743540d04deb9fc63fa41728deaa40f4a8490392fea63b13f416a52a19baa372416e8dcaa4df12cc255851ea3cf35148f392c6a4cb0414913926f258d16762d0859d0c8d498e26f90f0815f1b3439280af03e50f5e1eb91d8a4173aec278920b00a643f2906c5970b2a191a904c5e1086e17ea902cb8d04c22bea51ad1bb03a628d28e3c65b02e60dcc8e351f38a7e4dfa8f4c54d06ca15e2081c16f020603328eac20b273d449e1be855d12ab198c2c446c78a16194c04e91270d8e2552314c6290af54716011830aa323020c033516983f2099410c43ad875a10a251ac0ab1865253e26d82b69283250451a894f03fe298a8b2d31d271127fe2a689fea2af0b449a6914389f2191a89ccd0b0a312b2e8b48aca928344e41058201128144e651582031289444e09381f50ad24d32881ca6512a2082c54c50e582fe07da866c16f052142f613b81488e6b42f4867840521991b2632993a483d3155c39a86c903d1426e01e80ef03114116808902b07923bda76cced92121007625c801ca07f12d49054df59bea405481c83cd1df52a965998b4712ee2d145828a6b0a162a9281ac36523e540ce80a82eb1c013bf6819901707863bf25d0cba10525409e80a903107863bea80ec5370609404e0c88f9ea01b195c5fac173238d1b2638f86c893ff196c8f4828c81f313541e189fe81e702ec5fa805c800b03e400280f28ee319640b687709fcb268c4db82011351269e13089a695db29344d5825f14b1294e4d48a6704c6292a4f1c9e315d920be529882e9fab0f346e64fd1a06e407416e90149f732d74584826513f93e862868576839310b47d04119839204627dbc6611fa13eae32a93689f4717cc9324f958aae481265cc5cb197109b62f6826c9efb179c8ea46d5854643920bec17d0da9145e26b85169ef30c6c188900e9ee7241c489839311f53dae539836d14e13da69c085629ebf3d6c6e690109eaf0c3c8004abda4c63d5c55e81f916153d5e0fe820715593d2e1b48b7e96e70da41b3835316e53be618a8eb29de710f42248b7c9cd739b41878e6a9db343341e18f42823304649c24c5f9db2317c76f4ed987820f3476c4ed3a0ce3ee40d48f6a96ab2d5477c90349c8f14d48054dfb863e0c848084df59bea3bfc1e38ef29beb0f2c1e49018958707e41038ac28a6b3d540d48f9e80eb01d457885349983330485f909b05ca38ea578c58101b114d603a8dfb26ce09e46fa933d045209e403a853503ad2bbe577835715e137ee03a86451c8d379e05580d29bb337ec6f381b5034e3f5227bc4f7033d2b1e0e2938494a7294c0fc8207158d19ce32c867295eb281c12f8af495cb37645724e4781b237a49a8482f905e29823b9c773273d232e4658a628a6b01d46f480fd01a602ac29a4e458552142417b907a9c5729643d38a709c4313d419d856a9c3b1dcc8e24e0782e605b44d44d9f9b3e0b746d34d979b2e374a701c2eb05be42a23b9c773273937ee6f28dd3035239226cbcdc90642365a6fac07501b1379e7cb81af1e9d37667a88de72285375e5178a5d04022a0a6e6c19709aa01049044dc78f2239126e2c0e309a20f048304dc38362444a6ddc1fd040e210a65fc0e307864182651cca31b6636ec1e08dc09947328c1e683c31c8d328e71183c51c39317e1e18f9495cb2d7c7018ae51b892d7e5af8f5f1e892d7e0da81a71f552d5681a83c5079a404a572c1b503523762492c58d0b65235e46b8e131b8e06a46ed48d791ae3da40d78f4691af069c0da8fb68dff1bfc453cf731da60f147bc46ff861e3b541e68f8684471bfc80882231bf11bfe37f822305b637ea37fcb551bfd088e17182e9201901d62a1934104f201d2075c16d241901d6295863b0c66152403a80eb06a203441c28dd70ad20cec2a28093011e02548cc82230cfa1bfc30e85b7187e2494572926311ae081c4534ae582fe32fc5728f511c412b96414881b1bea20b237fc5690cfa159430a86fe94a72ca40fe8ab09197294c12f89b6905f2a4c1008a328dff08bc8c8819f26a919f633e86ff117e07f442246ff840e07e4430467d905e2044100881c844715142b285690c7618cc80f82230c3a16dc2df86450c7e100486c921f054a455c08e8c3f1116232c46988a7088a1fba111c615085608bc0c1819f26aa088c46a87a7115103ae03a852b010602e4322863b0c8618cc93386ff0b7e440c9ae861d186210ac2a281d3256e466455080eb18c644bc2b5916d0cfa2b949cb93a31e9619747f280a2954302b406b49f593ea37fc81682eb202127d64fa82e705da37e24face0305d2405a37fd26700ea484c0e9808f012a4adc37f40eb89ea328c07546ffa4ce14ac05c86450c76190c319854901ae314405480ab0d9a32c42b5932d22da19f4572939727463d2c89c80a304be2a8233ed3391b9a498a2ded26701ae314490540758a5618ec319935b00ea16f430a85b7092e074c049808f01a2375c1bf89f50cfa48dc21082a516be385c9b192a08cfb074c8ab867d25e2385c26285628cfb023c04981d3242614ac05c86450c76190c31993250ad645b402a919118be19f49318f511c4206cc6e1467d9c0e) (q (ReplayFast.packedGroup 6 0x2b415085eb1327234c1b587d0932313242fb8186931b0ea461f477588f211d41158351005a11ec5b48b4d0eea1c9c056836b131d1dd623c847508f62da42ae8c048bdf19842f747219a5e0c6c6b346d5861e0c4469e45039ada0c3c6a1422b87fa00b423d84790daa140c22b84550e422d8c5f2822b06951c863ba839b0b5e1c823bac47b08f22db45a7822b06d60d2c4c84721873611ec23c8b5116de0dac115834b1325140e23b8479169611e423b847b16ce0da41b58b830a06263236ac3fd08ee11e436a8b4b06d20dac5c192c313191b5601683510daa49d424b46d587fa25fa2f7c457092d17ae1a3872707e20b240ae82c3085114161fa8646874b4dbc1a342c38bd617bc263422b8992061e2ae938680f31574393402d874a0ff40c38269005a362c03c831b1a8501e6016826909922e440c38269005a0c7c6c5402d874a061c264839b08e611d41a8822b06360c7c0168079233e2eac61886cd05860fc41f98419249a441c0ea86d519ce02b44cc42c39a6e0ef461587230eea31ec28282c189a60ef42fc8924805b304487891d9005a0ee41e98c031836134c1608c2a8457061c264839b0586317415883b907a632541158d7e8587061c1cd8d3d063a307c5bd839b09a2061c1d287211aaa0b6c62e83cd05852dee1e08c2b0e561acc64a80410edd2cd666d8cbd03b633f21d2cb7b08022cd423b847508f22dec5c083031206061c151826909920d445a68bd106d6263c1d284c709e2362c18d831f1a862e468cc8c24874b499c1d24b7b88f22e445bd83ff167d2dee1a8818717220da424b84790cc60ffc5bd4b91830e0e6c23c8b9108f2313e1a88497169e198c1b48b8e97230d442d784970cc619845b5cb5106d22e4259ac18712ff11ec23c8b3508f211d423d8b6906d20dac5b592c312fd2efe6ad82db1a852e6e056834c830f061c23d847708f22e6c5e88bbf16ce2d2c1b4836b170634744c64bd188f611e423a8b69169a0da41b58b891a3a263a5dfcb9b030e132423d847908aa0ac45df8b63166a0aa469482e317a12efe0c38b9b081e115426482b1177e0e6c22b8c4f18b315742764c4f88f20d441a680ad17ca264c1b58b510b5e2d3a4c9c9930b5e26425f2cb3f06d6260a5dfc269073611e46c18d5b1a860f0416d8b3e9737061c23d847908ea2f945cd8b6906822efa602c36917112efe23a8479169a0dac4c7835101ad2e6e20a8413081e061c13484c9073611cc22a8493056230141a0816717562efc01a8b9a976311cc27884f91762191a602c47305a2455c2788bb097cb061c23b847916960da41b58b83131a14bc23c847708f62d9c1a084751702448c619418784d2132423983510a5e061c5f28c05060a0c2c008807b21e2350c5d58c4f17d60d32627c4730c6618ec2ae9138988b2d4c5c9c369172530160c38bfd8a5e2ff25f2c1870a5e2f945fec07f06152fc631f833f07ed2fae1a0816697cb061c2979123061601ec18e8473173a059a0c3c3fd030d2f6e1748bf0977f13445d68b9b05d2327a0c3c3fb07362efc2078187079a0f0462c4187873609a45df82a7081e0c740c38bdb1b0630ac39586b3032e326a0c3c47505122e746ae8187174a2e9c57b81d5047e2ea25edc2a30a5e104c264847511ee2f6c239910716ff2dfc1b48b4295bb2b744694bbf977e0ee420784c907360ac469b83c518892efe20a83fd07f62efa5edc4ef0b96131a5dfc4c908ea11ec5b282b116862eac1b58c51130d2ed61fd8b6486f70dac4ca426986f609a2394c52f098d0dee1bd83b923b10dee1cd837b23b20f741e98beb192a35fc13f872918550dee26490f10736010c1bd8c2b063e306c1e991d886f7010c2648be50e561acc13f831f180509a663382690736132c187837b063a0c6c5da8bbf05860f34187837b177e14bc6278c5c85872f6c1618c9497b714bc60282c3191d2efe2658c9f00822efa5dac30f06f6132c60f8bdb1836327c01a8bb497b7103c1e88d49079a2ff21bdcc8519e215c41bd8bda8cd311ec23b806f0a520c02281c55d069509a66338c7b17a209fc63d81b500660e6c26586a90d621aac334867b0cd609a469485031a6e0fc40938caf09ce012428a837100c1140e358867b0d521c8c23b84790b1a0e84004850300c1319e26482e705da2f945e84bf7801602325f2d0f123320ac45da804d17c9132626f84c897cb0f4c5f2472187e235fa1bdc47b08ea0dea282c1d51a2d140e0618ce68993132428184d71a85140e2648c7b19ce2fdc23d84750ae22f441bdc0c306f64a8439044c98736319c2648bf7063632540208c5d079a140c2828cfc89930c746b8839b17ee13246c48c9f177f00d45df4d899ae2300c2558c8f180a0c3c6424d7187362fdc18e830f0992010464f84ab05860f345fe8c4f989e301462c4c6787362fdc6334d4988ee2d02633c4c91a92010464f831b18cd327e1e08c9e9a93135c64d4c67863a0c3c6334c9f855e462c6154c678956135c6128d8b1ada30146c14c2b88ee11e42c6839897ef135c5fb82e905ce2fc25fbc4d71a8619b61768bd0845708ac992439b87364cb46a4439b87360ba45fb439b98ce11dc23c932d1a9200fc18e831b061e30ac6c78d710a5e30146c480e307860e6c33686fb193e0aba996c4df056246641ee8c2b063e363a134c47b08f209a264fc4d5193d) (ReplayFast.packedGroup 6 0x2d421a1c15504ae0d140ae83430a0a18e41f98424868b055412b802d08ea0d445da83450b2e179c1d1818102fe2b744c989212376216c8ac880108a62cd21d1c72900590d16239802d02aa0e8c1a88bb504ae061c23a8729068a23da1d1c599084a057c5f8920c868b05542398351074610940af8bf10c8e0fd41a6415584ae061c016847708e611e423a8351170224144818b7902aa0d145c685b50bce16ec61f92730606131c281834d09f22ec45a6864705ce0f6c5d5450388ea11e412b818716f200b41a28b8d08ee2e040aa85e702ba4d7a1a2c15504ae11d423c847717020d1450c811304ee05121a2c02d02aa095c23a8479068a0f8e11684531a4505560c3825708ea11e45bc84771702116c22e8b8d143205541a2c265164505560168257030e11d423c8b7908ee2e0422d845d068a16e450c8b8d07c610ac48185a90c4e05540a8862306a217fc3cc869f258e04e44c7831d062634748868d2f09e21ca21a2c25708f211d457d4257805a2d3c1ef83fd030e11e41a882571542260a12bc479030e0ff405c8be4830f0d4412b8497030e1854016433f97060da45a5418784ae0cfc1dc802d08ee11cc23c8351132217042cb8595030e2e1c9498a1d068a191c88c8afd164a097c5c7434588f2061c19f855d16d5061e01683b9068a26442e0859504ae0cfc23c83510a064a4c0c3844d0b16157450d836913f1162e949862b0c4611e488c89e113d60e8697387950f064c4a0c3c02d077226442e085950b32165c2c58c3708ee11cc23c81870c8e2eb45d380e507421cac36b821d04c62e3e1168ba88a0700b41dc8ba3005a0ee44c885c10b2a165c2398b8f0aba191c0b18bab0a0630c418e8b9c971f0b1c0164b4f86a2125a12bc33f077200b423b847908ea2e0412b8b4f171e28645c48b918b2e16646634b8f88f211d45c683b908e611445d782c70aba48345c4c4dd0b812d3e19f8257077200b498b847108ea11e4239826d058e157413b920d175248145914257867e00b41a88b910c2a095a57dcb4f1711095e23b847508f22e042f383b9171e2e7c50c844f1a46095c95e8afa84af348c23b847508f22e042f383b90766106c12b8afb95f6097c5914b9f822605125c8c61700592e3e91b859907512d6608e85f304ad0d161a2833f18812d3e1b48b4c91a711342ff46cfa4da4b1a1a2c33f077200b4239847906a20d145d186cf189e0aa41b48bab171e1574886920d09b2115c2e046cf88f22d3a1a2c33f08ee11e45c2433f88ea11dc1a283fd16a60d1419f83fd08ee11d41bd44ed89da2f6c6a1434587fa0cfc1a2850507e60d1419f85050c72058c239802d241a05741dc9317084919b64bc837116b11416056816308e60d44323850505420b2423a899313220b0a282c3f708320d1a1a2c63f067e0d141fb802d0b320a9405683fd0aba11d44c88b9089db0b9c336433f86a22ed40168505067e0d241a68bf10b321ca219fc02d09da1b3c1a883f107ea234c19f86150751234e2f3802d08e6191c30a815f0849141601683b9174613b436785e707fa11cc23a835115ba234c2ae82a9069a2eac2824b578962130c2e046cf805a0ee45d186cf0aba0b1a367c3b9005a11cc1a8834d07e213742e0920d175a2eac1e18b9e8a070d4439381879322061a276c35109da1c9c1fe85028cd31b3c5ab45038aba11dc23a8c4489db0a8c2768351077200b423b8475174619a41da83f1004e0d3461f84d91732140a334c3fd0cd12efe26c85c0976b1594164834c97332efc17382e11a5119a601684ed08ea11dc486835117e20d34164872889db19a427646cf86d22e62334c02d0cd216642398bf1173e4832334c02d0b3212b41dc847317e248345d683c305622eaa276c47708ea0d44393855d09da140e1fe8b5289db0ee425684ed0cd212b415885028cd300b42cc859b0b160b9c3678d2f1a1219a41898c108d9f12b4974466988ee11e40e98c071a5e34dc66880e507421b3c334472985461374394499189ba00b24c6c11700550e6e0ae8341085109a690d828e84574714263402d86a200b4115847b08ee11d41348b7116a60e6c264c72706f702b41bd439b88ea09a4115847708f62dc45a9855d172509a61cd802d045609a44c8855d054a132423a8bb517a22b744c64bb5805a0e6c1158269132215742b2864508f211d41a883f1169a2e241bb85bd131d264623c847506a21c9c1a380ad07e2263c1b58b4c84d326441cd822b005a132423a8351176a0e9415082690e4e17ac0ae89210eeb179c2144269873600b43ba83b904d213242ae82b109da140a5dac35108f211d45c68b4d0bce10a40ae83690e4e15745c4499193220e6a5c8cc3f11a61f441bb891a96a30d1c1a4863b24d50ea621084230c7649c21cdc47b08ea08ac1cd877507522ddc2d78b749333047490143a9845600b41a885e7075210a40ae80d712e90ea623d8475045613243ba85e708f22da41f983a908f611d447488e7077211cc59b82b116e60aa432f85591756191a3bac22b005a11ec23c847513322d443ba8b6916ca2ddc1d1845b0dcd1dd63ba8b51045600b4264847507f62dee1a888f7168623e42f5855d1e952d46115847708f211d45a88b80933308ac23b84750eea26645a8c3fb16f92666115877508f611d45da899186a21324016822b0eea11d44c88727068e))) (q (q (ReplayFast.packedGroup 6 0x17ae24092468ba7020c6c645bb8b3e08922dcc4ad0a8d16d610583651c3914662a28f68829f0bdc2f2810b1a8a146439f814f0e3a0cc224ec26b03ad0e9e08b83a70845033e07186d1093a293a064c0c9029e033a2cdc6530dde1bc43c1876d0c5217622cbc207238d165613c93868b1703ec5de81ab18e1146e21782f70a33123492f840c8a0b17b498a45038c9a4b32276c4f70e0e1622271c2052235132620883ae894312848b58f7e89430c4c18e8f6e893f14bc185449b863a0c5c6b0449980724424975808c88e712e4258851a88bf12fc2588546887312f42578546882b12cc25585188817060487243f38516198c2af8646841b136c8d2419586fa489201dc03b19ca0a24145820d07e614c40e981cd181e31e401c80fb034a061435486b10d2a1a142058d0705160a241f992f31a5a01ac14d825d01f605e46218fd302560384046866703fe06544e9440b85124be41148d351a8e2744621420d99ca31e401d82890516102c66792f30a62074c69681cd181e01ac01c80fb034a0974144828b18863f4c0958185138226fc130820d139e082c2a189cc841b1ab436586b10d0a083412f808c881709740dd919103ad00ee67280fb1a2a074466783f3179e01240d581d5181e00ec0cd8c7887e703ec0ed8cce87b7155c96d423b8caa143c0c88fc51f921dfc0a6823a82cb059464b417b82f601a433341518902120c0a8416582ca0f6c6038d3e87b7059420583db082a16146bb43db881615b45f683f309aa2b5c1ed83b125ae09fa205cbed07e6102c26a804102ca11f424184151aee0e2c05c8cff0362445220ac47f09060c3c89b8d6882cb30840b2847d0906034c3718d6906260e1c6bb440b8902120c024804b18790fce240848305d60b7c56b81511aad0f8e2698c2912490f6e56b81b319fd0ea61b691fe8747038c1e2839b8b1a0e7a1bdc4df25ed066e034819a868b045c076419b868a126c24c819b03810d160c483430d52128435d81c08687127c0c4433f889605b493f4303822611640a241bd8872102a0c3c73d0e6105662ac858882ab05b48de402d88f211dc23d815502b200b41fe8b6682a313c4168402d805a05641fe815512fd00b60ac845508b2115c1fe802d08f2188c0a8847b0c4e05545028b1316de2d8c2d4845104ca0d145b6411b823626320acc159037a46940aa8187067e0f84016415988ea055423d847916d200b41fd8ba308f611d40aa802d06060d0c0de847916d20fec2e08b1516ea2cdc23b8b710b5218ac0a881590c462e6428085d30efe1b64880825d15ea04748b3821304722b8a1a1c47508f611e45b485990b2a0fda181c34308f611d40aa847716e20c0c22e8b6508be06f40168975166e0aa4271809502aa0d4460883131a5e456403d83088687055423d847708ea2dc4181845d067f2e8c0164303860606f40168c8d08f611d40aa847725da2dc2181c15508f611dc23a8b710226050c016815508f611dc23a8b711722044c0de847b08ea055447488e708ee2dc401686d5060612cc896872086070b0c3948426837b00b426c84e102aa061e23d847509da2cda0aac02d02aa06f4317818707aa0f7c95e8cc70c1a0fec23a830313c600b423c8a1907c62e320c3c02d02aa061c19f865f17110cfe0168155030e0cfc30789910b810cfe0de8155005a0d4493a84dd0c1a4bda181c1bd02aa00b41a886630cc2124c93a8303239d06f623b8475067e2d4c0de837b067e055401685a90c4e11dc0ac862308ea2e4c32f8b9706862c9a1bdc02d0b5218ac31185d686871dfc3c086d90eee17f412e826504c2287c57f90df04263414573433f82aa11dc23c866307fa0cfa0dec1bd08ee11d45ca41bd82aa11dc3318668830f0d0c01685a902aa166c0c3866107fa18ac23b81510c4611e45c38b21170a06f423b847904ba09941308a1721be2be21a2c37b0bfd0d0e23a818708ee0d440aa86310c6600b42cc847917020fdc5a984bb0c6e11cc1b58995015a1c9c185807f17d5061e1a181550c5e00b42cc8187198e10941a2815d0c1a18ac23a835101ae0e6c1b58b4313fa2d745ad85db16110e6e3158475130e266c4ce893d0bb625b21a1c15506a218bc319802d0b320d0c25686630cc24bda1a2c5b90059061e01683df02aa00b4307862702a2188c23c8475030e0d142388b8d16f216a45c58b2304da4814469837b8f361bd49b04345892605521a1c34707361c9a12bc08b0431061e0aa802d0b3218cc317863108e60d441fb839b0e4e105431b8bea82ab00b423a818704ae05541a183a3095a0d141bd83df16f50d16016834304ae061c23b8475068a00b41a183df005a0e8c12b818708ea0ea42ae8b7e875316542cd847308ea483488c92fd174a2e9c57b823f171d0e8e1a1815504ae061c016847506a20e8c1d483df11ee264461f85eb0606131c2e6850517690ea615282a305420e921d1c34304ae061c1bdc02d08ee11d41a2c3df16f90d0e0aa8257030e00b423b847506862df4486837b068a0b242dc8728868b11dc0c3847504ae0d0c5be802d0b72095c1a1847708ea0e8c486890f06a230fc1a2834c874700b423b847509c213645cc8b5286f7095c1a18477030e11d45be802d0b72095c1a1899108ea11dc486890f187e11d41a1825708ee2d4c1a884c8868b0dec5a9434382aa0d441a183a907e2) (ReplayFast.packedGroup 6 0xbdc23088b106630a7c15188a926920cc23afc4570b551c3603a91ee8dcf021404a8de68d4f0a8c152888d13322342337c2f711c118ae32a84868c43188448f8659124d18863298655123917be15182a524f610840ae863b03e516ae15182a50dcd15f61b7835911d114467668e4b017640e2042c0850abe17ba044d1d3249e1e12042cb67115a1f0c15182a50bde0d6404288bb011222244cc88b705ee14442d5857d01161fb41388b708b572d9c45685ef010a22ec04488890a220a941518999116e0bdc012829f002e0a8404c8463272a22c431c83f711660e4c83b82a9115115f615184911d65144615282a3133222dc17b87c306b215f42d58eb30a2222a22d5c025002e02642a18409118d15f6041808b25021fb2044c5ef011215462a188c68a230a7c15082a31d563a7c2c282dd1d7113a61ff88b08113022404288bb0f862d9c4568025002e0a8c2f184090fda02640b4808b08a6098c1568eb70d320bdc370857d24f622da204c29f05420a8c5b688b711520bdc21d9079212e0afe15482bd11620fe44594089810a22ec3e18b67115a0d642f7829f05460afc463808902d21fb45b68463116e22c445482f706630aa42489074857f1f0c012829f002e0a8c232845708c21fb404c88b7116222a404582f705523a7a044c42b05062d9c456809f08f60a8415182a50bc602243f6810504c60ab434c86e10e7619c46a288b70afa10a431c83f7021322cc07f886e8113178c2158b67115a0d6404f87ad16da118c45b88b105ee351439f873b0e261c743c7832f0662188404440858f862d9c456835905460a940b88b790856021445b899911120424463864f0bc612343a4869b0eee230c15687ed08ba22c42d785fa855b022c31542958b8e21ba084c5430bdd022627485510ada0a5415182a5064617ec15482ad078216bc2d586a721561d7c2c28511216902165bc842b0f8605c42428b67115a0d642f7809f0f5a0a5420182f70e1a0c9419180850112150c46384690c9e4ad42f083b90e8e1d2428d87170e761ddc0848c69066210242fd84e90aa2163426886a30dfa19bc15f82ae8e1b1c3438987170e9a2ee41984b79890a2d9c45683870f860d64012801705464acc45b8b1d0fda026494f4b71838a075a2f7c8bf0f862d9c456854d06ca17bc45d838b0cb22dc421c8b67115a0a9468d8d21116e22245bac42f029d2dc632c87c302e215341b2809f004a0a7c00b87ed0132112404590ed19963a845b7c2df115117be3e188ad117e0d941c484390f86009400b82a323ae17bc3f68099116e022c9c94b6d88b22c725b5c26325992d9e2b48b6696d322242f08999116d1cbe15e872f23f12d9e15082a3016e0d3a408c811040a07e43dc48118f6a07fc4084b65853e0a945b29087078a3c5a5b2c2a1054a2d9416e90a307863c825b2d0c907863cfa5b1c2a1054615741a74b53898212bc2e0802916a3051408890e8969f15741a34b4d8c7243625a5c67f166a2d2c1fe87fa96971fc49618663004a0a7c00b82a10546125c1be80990fe60aa415e8e9d20de0c648344b378726421a59acb1d032a2c8c1548b3511ca2cdc2a188f2966f0a7c150906f057a0ff44804b3585520a7c15182a5086a421c83c839305ee0ff44714b2385460a9446488d1086a0bdc8598b2187260ff44674b1d822649ea479c44d086a246233fc7f70292051408988f50222224c0ae81010cfe23e445888f3012a1f2a479c65d02e6179447988e106c6146a479c2a105460d3c2b4855d10a2434447d467f812a05140418111112605743e588b1163a0d4433f83fd11e603fc4394b1d963a0a8415191d7244a0d2447f88fb11c2098481a467f820205bc08888930506057458e811311ea11dc33f86890106494469d820b10a223ec0e991a8963b0a84151809d013e2c723b0c0b70ec12c76470876110a12c4e086814495ff484c0a14afd86da19ca57dd0e724f1110e130844295f332747b541f5a4f232c40fa4af78c2218243234af589ba158a573c3350d992b8e52c81ff14592b765598588958728cc0ff8a60955f2abc0a04ab389e24632557c11117952a8692e89aa8477171c11d4a4fa10a3cdc1e190c092ab0e0c4aa4a1d86fe2a8250dc2612599283621784490882283250cc0ad0702035250bc44d05524202502c44b02da47724fcc321062e35924cfc44708822a1a4cdca2b1f2a296a125c24f0496075a4c9c82d101e080440d452b8a5614b43234991a4ba24c24c7c81b0f6607fc40742c589520b123cac55f0f2926365328a5504c22a6a24ec1c509392626103896a8ac7158c263853103e5260e2958531238125fe93c933b0e4a07c24b8c599076925be881896f0412081c4b8496f933e0814597495993122564541495da4f21c924acc20516392436104820b14b9240e5618aaf03fa2c7247bc8f703f607e44b548f7955e08144ac479d8f3a23dc0fd81f912dd23de4ae82051565234e1ac8a788f3702b405383088f2b197c2c4477f89aa2ffa16cc55d05b11cf605581f48e6302b42ae83810e4d1cae1b684490ce51c861b892848dbb0cd47f446d98826407236bc21b066a43c4007801119760b5236ac4db17e519a683283cd2099199e0b4808b1b5d193612f91c88c5704141318138829710fc0a54629836a466a313c1450dba0502311c4d70b0a151a2fec1db18d9)) (q (ReplayFast.packedGroup 6 0x242c2e288390a1e0d9c87f8028898b05341fd84af096e193c26288b10b2e208c41a88270bc210c428f881f0e321ed41ba88150e5e20840148b671022403238cc81f1046171423a829f05420a8c6318351102a121c142874b0e8e1ccc3ab90eb0a92207441045979162165c48a843111b6193c0148ee90e9a1db42bd8927214a314c130820503f222843ec91ab10c915ee2868373040e031c2bd4597895e12dc2cb850f0a3e0fec14f82a100521a741a88c628d3b05cc87f8c010b8e21d22cbc59702e600a22cbc8b10c9e234421891a10ea61bd401484e3051e1f141308095252e2232262c14d098a1fc43f0880907f61fec014850f02e6165c600880706a20d6c37387f28afb07e48bb44c5829a4974014414d829a0fec26289048ae7099401444c591aa247c25784b71056147c262891d0f46143c456829f0542318c1a88e26898b2354415850f1006009414f80170542318c1a884c50fa6016c71682bd11d21a7404c8da6898b0a8c39888e910fa13141ed919710b9053648f89231162243c2f08477115a192c3d6814d123a1e8c3ab88d50ed214241b48572829b00a4458890f115a248c32582a307f6241446a882b0a1e17643c387890e6e1bd42be814d02de48bc3e9873111d115f646a812105261e4c1308719012a1f4c9c7857d16ce23a415082a306520bdc15e8387212522c622e8b1c8afb0d44373857c915b171c43e48a98b8e22123f3c5c70fcd22269be87488b6b15342da486f82d6196c9b6459390ba080448e40e58b260392422c2a105460e141c7881d815a0d3a3f6c5e30bc2225a3e1c1a51bbd1eb61408287010a21723d1c54d0a9e23a45b3885c8eeb0afc2a3471990064a5c44d470b81161f7234ec2a11a3a022c3e9469986e2199a338c54f04022bf209ac36f0269187e0458c3a89d30bdc88b416182c2191a10ec4d523050396072823f043a43bc8a743318222094a006c00d0e160c0214ac177007201ac91d419b8072066a084c64f1c51031e2a7854d11de2d9c4324089850a0a1c41e40298542042401488ad0546031c46380ad00ea0d3a014c0c7118e00a404483290a860e12052c42f25b900a645480891176042406388c7053e0a841519357115a0d6c01487ed1efa22dc17b92b320ea119c15488b08053022445d88a9054204241519357115a0d6c0428845014a11d406388c7050e1304014801f053e12dc152816d089212243a387171af222dc4cc85ab08b6154411288b10202068443782a90ce23ef41189040811322a406388c70ebe22dc084866105420a8c19880c7118e1d7c45b8109010a211415082a306a20e0c1bf88bf115a153c05282f71af21c6438b870f0ed20a543f6843d0112187c191857305520b744588461212d0a5614a80c7118e1194204c27d02910a560848083012a031c463875f116e1fb421e80c7118e1d7c45b81090cc20a8415182950663125c9ab8fb7115a0cc44584295818e231c3af88b702120214422835106fe22b46bc82f70e321c3c192410991520a5445884e90212021420490d7053e0aa480a4295852a0ffc45d44e9818e231c14a88bb021216ac45b843509d1042634c8083081222fc3e18085108a10ac0848c3b11751a663e180c7118e0a5445d869d0eea119434c4775810a102486b829f0546091a34ec0c7118e0a5445d875f116e021420490d705460a9434e8e83080a3a1a34ec29511760424042840921ae3a22084c0c7118e1d7c45b8477010a102486b88bf108a1f0c04e828708ca1fb41b88169020e49441fe81088d33022c3f642958f860a540b88085108a102445f854f21ae46b22a8c2a3054a1dd2204c0c70aa10a561a8837906c622fc37388ac818f1a6445f8409018e0d443739330818f102445d84470d3222fc32780c70fda0a5404288450d3a2c7445b87a30e8e1d2438b87771af21804456825d16c61cfe0ae81448dcf0a841518b4e8d3b1a74373873f0f47102497088ba8e7f102445d84470d3222fc32780c70fda0a5404288450e8e1d2438b87771af21804456825d16c61c760ae81408dcf031c3f680830dce02543e146e7881222ec223864f010a211404e8171091a1d34344873f01951a7606387ed116e117445884091176111c32782951152121c3a4870f0eee4afc3008083018e1fb4089825d02811a662b684548813031c3f68b6d116e102423188b108aa0afc456833185ee0cc222ac5f70871102606387ed0bee10e420482bf11590a5615182a50bc62da2063c8c30e3a17dc21c82bf115a1b9c06387c32586115445882a5054626644448085108a155c23d8453052a4c8a063c2a505461c742fb8439057e22b437389991112021442280a508a605a40458359055a1a6434e87170d121c4c7ca80c716de0c9a38ec5f70872021442282a111761c7468e8b630f86026c947873f83f6207238ec8bb02da193c2298085108a0a8c15288ad266212343a387490e2e1ddc6bc88b713322dac44446e7916e114c042884506520bdc88b873f0e3a4d246bc42bf85420a8c2ae837d068d021615f84390dce021415f87ed146a22ec8dd81bb118e1eb43d191ab11111eb60428a3516ce4cc23c2c42b23c90afe15f8543117d0afe15f808501562d9c2b680752382074c8ad42bf8dce1fb45b388ad053e0a84151875f116e0bdc21e878520f2425c15f88a88f0b2d9c456875f116e) (ReplayFast.packedGroup 6 0x146e0b88672888b18840a6851b029e23d448789130f9e11041aa8173041619ca0f3c621029a0aac22881e70c4a021428d814f11ea243c48987ff088a081c41346258c420534120854d029e23d448788590ffe00a41008444848324744898861014b0d5405241e7855611442b781e70a9a155c43041e788f6188414180c7029a053c47a890f12262164220835524521d1c88e91330af21d64014820122ee09040f345798b8e21e22b7c2ab1c71053e2b7842f06aa053a2b7c283018e0534456938d11f1146e312854d123a244c0b983550216146a228c6210506031c0a688e111d223b4472847506da10b42f28871090e171c3a5911d0eb21e0c2a7884d010a3f142b787a68557053415082a50477207431f90d8818f08ec06388a084771c6c21c82a50546266448a82ab123e1c6c493836d029a23f422092290e8e1c5c2bc823b24960fbc4778d79038a21921f7c0751039031e155891f0e36249c1b6814d11fa11049148747018e18842bc845108ea0a8415182a50e7a24bc7be89150bca0fbc3ab473d88aa1c6e15582a10af20a9438d891505460bfc31c814d21b11c6e155891f054208ec68e88ef06aa053447e844100523ba43a387170e7635e46a28865235622822bcc23b0556053447e82a10e7a11ac48a85791a3a23bc1ad88da8af3202439e8915020e15e438d82ab123e05b411d814d11fa1104493862106da0ea40aa87470e2e01d440e905111de35e48f788648e7b15e438d88090556247c0a688fd08820a8c15289990aa2040439e862122ea055239ec8a10af20aac48f880902da08ec0a688fd08820a8468e88ef06aa45d490745798e360aac11d814d010615e4235855100ea346440e85430d8115e6155891f029a23f4220871b047612f425780291dd21d343b687470e76197414f82a30b56454448a8543124e031c38480750af2207410088ef10ca351491a88a08e370aac48f880902da08ec0a688fd08820a84152892f0e3610e43a38d1d0e7623bc27489150b2f2d34397423b80521f64155891f06de053447e844102e212243a6859710ca08ec497864f0d121d243bb829f05460a940ff8d3b143622844cc8469247908ee2cb88650fb20aac48f836f029a23f4220817109121d343b680290cba1c8411d45978fb20aac48f836f029a23f4220817109121d243bb870f0d360a8c1528b67010a23bc32e8597064a0bdc48a89991142303450d88091efa24ba2cbc0850fb2165c10589270a861f640458809010602142cb820b124e157c155891f0cba0dbc0a688fd088205c424487490eee0a8c152892f143622844cc827123da11a487045978556247c042865d16ce23bc3ec836f029a23f4220817109121d343b68689053e0a8c15291e924b245dc4938083048e150c497846904c2165a397c2a3054a10a435f84208d3b053415082a5169911461408287010a21921f7c5c321b10aae0a688fd07de0aaa1cac3cd1e510aae155839507060afc477829f0542236c9a5906b057a0ff4484439585560afc477814d11fa0e5446d845116da2454248835a88a3053447e839511b61f64012829f002e202404c808b092249121cac39505560afc47787d906b2009414f8017054641d417b891516da202404c808b1d410e560a683ef11f90aae0a688fd0982009414f8017054a249c155839508aa24bc8eb880908a21f642bdc09906e2022c75e8ea1262e138e1e08ec288a31154497875f122a0aac493814d11fa0a7c15082a326ae23bc1ab82f720ea0fbe15488da872b0aac21c8661092d0aae0a688fd098212bc46d8cc5072a170449782ab122a2db4404845109220e5e14f82a116ca429a1cac75f055624521adc29f054610d417b82a920f10aae46d814d11fa0a7c152843505520ff42488b371211055e03a873c829b00a40ab814d07fe247c46d872f0cba4e0c3a6876d106a15ec11dc543124d055e0ab83ff05560fec43a88cf04760a8c1ba835b06e61f344718731120d08ee14f82a1072e318c1ca8b6710aa08ec41143978a021a74014439587fe0e1c1fd815711c605341ff82ab0caa0e1440a8901085e121c3a387170e7635e46a2885523562252197c50f26e90aae0ab83fb1209055e0ab85430299055e15583ff02ae0e3a155c3ff05560a7c15088d5198a318a155c2ab02ae05341ff8543053e0a84662838f18c50aae0ab814d05561f147fa87530dea0cbc04284e3103d0cbe7fa874d0d1221240148d3b01161eb43f842ab86de1f120abc3ff05420a8c0ab83510f25055e1ff815711aa055c0a6881507fe243c2fb83b9053e0a8415182a50b7e01d440e88e9057a0bdc84a90991e3a41a41ca8397007e0aac5684157829a195440a829f054a16fc3d6807500520f949c1842b0e961d1c3998717103a1d3c1f787f30fe20bdc91782bd02ae0cba3a7c81d0b8a234447290eb10f10fbe083865527061d1c39d87170e961ccc0b980750e9e146c6a28d790c4a0fbc42491ef11191d3e03a881d119201d440e865527061d3c44891ef0a86213447682010a12153c3b8481d85420a8c40e48218caa313240ac45b0b551ed617b90b88f5b119c14f82a50b7e0f92262c4c506e624aa3c9d357267d1cbe15082a306a20dd41ad87d926ae23ba2cbc999114105361ff814c898b0d441ad86e711e1053626288df098a24bc2cb814c8e33155c941459787f6))))) (q (q (q (ReplayFast.packedGroup 6 0x4ee325829f05460a942d790bb2196423c2ff8317078604ec3cc413781aa04840a6824108de0cb414180c7115224642f282571246195441090710e8e152439d8d4511e220740a7813684af053447f891907fa138c46f424184ae178c12082a3054a095c2ee8421029a035447f843907fa242c14f82a1057e23c446f835305520af4248906a865b114c22788fe84af090406a80c7029a0a8415182a507e6095c31c863f085210840ae842b065a053c1a78491072634621f9c2a3054a18bc249842084af090415182a504ae49ec214863b065a10ac248814f103a0354063814d01b20e4e041839307e6192c1cb869f0f3217fc28185af11f50fce06a8283018e22a4478892b08f6194c2a6875b0d360e5e60680288727020c40e8283146a00a432b816b181a479434f88a911e221a423d85570eb10cb609084c1095e053406a85c1018e009414f801705420a8c04c8439057e0cb43e587dd0f9216bc2488eb122c20c5c18e90b0865b035421c82bf0922022c2158105098212bc0a680d50b82031c0a792c70d3e1e6419688ff0c962daa196c2a3053e0a8415291e311e20d647588ebd07823a8212bc24101aa053c12b832d092e0d4401280170242026426084af029a170406384bd053e0a8c12386230052195c1cb808b072617bc0e88e991d220c5474943978f961f142278396872700a414f808b1b0a26849228850865b095c0a7824108fe041406a842b082e10e41f98029018e195c0b5881104324874385425785420a941fb815f02ba090423f80d50506031c25784bd0a8e4b0c619842b082e020c32385490052195c0b58c0d25561a7c454890b08f21d62120c0d5029a0a841528596826f041406a80c7029a04dc47c89230fa6113c32585af0d9d04de082865502da46bc93487dc81ab031c09b82a50b5610ac12b832d048215440ae875f029a0a8406a90d90c7e150c422432d810600a40b5825f24b5095e09b85ab085615440ae82a51a361d7c0638803065a095c3f0432d85420a8c1a8835506921fca12bc6550fce121c3a587830fe2143c2ec4241826e0a9468d875f029a090440187f70f620dbc2a1880704ae031c14f82a9071e3314284908284af090415281371a361fc2120c02904be09040128137002e0a9468d80990b5610ac3af8257214a1f4a12bc29f054a022c13c9178848304dc2a881010ebe031c0a688f90f9619548d7814f84be00a209bc1370482053c196843d04ae0e4c28d838916ce10f41a880c7029a1244312862d0f9621442bd88fa8c5b0ff4271462591b221243e2857b8ca6199a28dc0c7029a0a7c1bf8cc5119223b4470850905524d0a1c9c25704820cb421e8137029e053419482f7198a0a7c15082a3092241e484b90b905ba2c8c4664257865a090409b814f004a005c090838301320afc0a6829f054a00a412f851b07fa095c3e488c911c6022c15483931d45095e21e82f70922095a28dc43d021623848f387ca865b09040a6832d085610d433f827d0fed0cb60a7851b065a00a228dc14d0fee119413d867e865b04dc120814f065a146c0a7846504821d0c3d283fd09c6233a28dc4650d1a0d4414f82a3054a0ff42718b23119e2d9c1bf839310921f148599087062e34ea271c0c7029a0a7c15282a906b6421c1c988e3057e3dcc662850921190cb609b8241029e0a7c15283fd0ff60e4c248908705521fc212bc29f05460a9483c90b307863caa09bc14f0cc2125c09b842b029e09042f284770506031c0a682a105460a9412b8b67010a195c2a188ed07fa0bdc6a289071ee61c142e2909521560cb43ac4257826e095c2a1886084af04dc215814f23ae090414180c704ae201c3f382bf0fe6155c98f84518cae00a212bc451026e10ac0a78241018e00a40b5825f04ae0afc1fe84e311c64b741a988ce89c7195c08585e508ee0a0c2e287a50e861c1437a86e50eb20a440ef824884af00a412f865702160a84151825726ae23b496e835311b1095e01487d721ae095a228c137029a150c47d413788560904063814d05420a8c3298137039211442a4854d068e23820e4c0c7029a0722228c5e508ee0a0c15082a30eae4c7c3b488e116ce4d5c42887210f9504de06386530856053c8eb82410bca11dc14182a105460a9409b87e708a21d6498f87050fe61e941d287fa88a30a8415185490a9a0d1c3f94137826e00a20decea109c63af209bc0c7085609040a684c102d6097c30d9317026e1bcc9b0413784be179414f82a50d3e1c1409b81bd078a3c3a222c54d263d09062a18913029e090415082a323ae19843ff814d11ea125c222935711ca0d5c260829f054a186c98b802904be416c82583c120bd11163ff814d11ea1304012829f002e0a942bd87ce8483150c489814d11ea053c063829f054a124466288d105521424844908d077e4c42101cb350131053e2a1814e83cf0e4c1f641c98b8e21ca0a7c1e7018e053415082a3054a053c228820311f6247448981c9120e0e3c1d24203829e11445b386210506031c12084770bca1114456885d0f461f4c316820306e21db436488d4888b179423b8b670c420a0c06382a1054610bc1b68487223a11143ac8549071e0d1a222c5c7107a43443dd4241829a23d448788590f9e11041b682030a9e146a0a7c621029a111404282410a9a0d5c0a788f5121e21643e784410406) (q (ReplayFast.packedGroup 6 0xf3c11cc2a911b103f606380d50216021444f82a5054626644898435020e04d407f814d053e03f48438a09211503f606380d50216021444f810701fe04440a684c1095e0a0c2e0822901f903fe2e282a50546266448985af12564c2c109888101fe079c39c86df04710a0e15182a5216e0c3c8604135820e04d48eb8438826b0a9415180850216227c4cc83fd01aa244c21a88d90922138a083c10b054a0a8c042889f1332244c0a682a1020e247409a88ed05ee0ff47b98907212a0af446c41358216041c48e82a50546021444f899901aa053409a832901aa042c15282a3010a227c4cc8913086a0a8428d9356826b201c012829f002e0a8c15280990fae022c09a82831ee63a8c75a830f09223af2141c2a105460a9424883a4826b0a7c92288d8820f042c15282a3010a227c4cc8913100e041c06a8435018e0534012829f002e121432a918108d61d1c38b873b0506218499388ed055602643eb823b01163a941e181348507121415282a31332244c5b388ed09d24acc495870d0715092618b9084837b0a7c15281bc82770cb4226813b101908ee14f82a3054a42cc84383171d89042e06a8085053e0a940858249087208ec2d58897086a409a11dc10b047509260858249087208ee30a823a84930a94151899901aa053426084af05061704479824885070a7c06a82a5204e09bc15282a3133210d422792770ffd092614f82a5207240c41e0901484770a7c06a82a516a907262279026821710e40e482a50b860534150810b21b10726063865301aa02140e4843904920db411d8441090e100c3a58783010a031c32985d90a121a9a11dc43904f2072434e80c70ca6072421c808504920db406a8257090e1d2c3c185d7039210e4014820104160534141846b0476348433e42838b52072421c814d05420a9430e82818c624362124c89b049200a212bc441086a243a124c20b0b261c343e9423b810a1efc2b788408393042c21c41bf86b6237a085c0850ebe042c44b802901aa0214063829f054608044208b67198a223472288908217042c92581d3037d042e13980290402082c08581c916e21ee20e4c75f143a036406a80c7053e0a8c2488b23198a0aa42848137a11a3a9c18c907a821709cc2f4866103a6462408582290c39042e0e992b7004a005c04c849124cd035604280c7029a072444980d511fe042c47d8653047623e41398029026e082c10087cb0e1a214209bc283054a0a8c4cc88f5026e1fdc21e82490a92153c91a8850849300a414082490922095a141c3691199095e23b82a3054a408481484070a45092623b829f05460a948129031202a101c187852284770534042889301aa23fc08588fb018e194c09b87f7054a0a8c4cc88f505421214410836d0e8e1c5c12488511af24514470823b0f9509260a680851126035447f810b11f6031c3298137054a0a8c4cc848508d609cc47a8b67246a23849598075071504de09b8d2110a104de13a81210cfe119447c842b06da121c3a38717054a0a8c4cc88f51af2451447083ef0f95042e0a680d50a8623fa06ac029029a0a9415180851126266447a810b0392031c32584c1095e17dc2e0813701aa115415f88e105ee09243e58359092242c485585ad1e4e3dfc81080e3040a2f12124c281057e238415282a3133223d42f08477146a21442ab87590e3e35e41a988cc826f042c0a68085112617dc15282a3133223d421d8025002e048423782570726026496188fb10de00a2085c14d010a224c063864b0bee0a94151899911ea10ec47c846901aa20843a487770ae64a1a06ac14d05050216042810b029a04dc12480d50fee2db447a843b095e12f42a382bf0052472c47042838fee09dc33f424981aa053409b810b0fee0a8415282770cfe165c23442419436454c774414f8bf61e6488e8ee9005104f6223830f11124b82085c0c7010a11340858029027a22b4124410b818e035409b808504822db408582830051042e22685af0c96178c2e385790216053a141c44d0493192c1d04241889a192c3f383a10051053e120814f2399090625784bd05ee1dd4438414f8e761e3c2fd413d8bc605cc221413b88562c744794085826e0354406814d11fe053c4918b6d11e6035409b880d029e248c5b68919018e0a0c0a688ff0276221409e88f105ee021412e88a9053e0a8c120892b1696237c248922284830a0c3298444827b11dc4548b67057e21a449582490ca604f20a7c08504ba035409b880d029a12140a7846916a5053e24280d5026e053c4064085810a035409b880d16da053e15182a50d3a0bfa042c0d5110a04dc406814d11fe031c48c814f124610d448c8451010a21a412082498aae153c47882bf1255090623b813b11520a0c09ec7590e6e079c1fe890a810b22a41418b67010a23c409e86eb051e05bc3ee8a35088a24aa0a7c0d51232042c23b8137101a04ec06388a9029a23fc14184850caa10b40a787470ea61b843ab824904821bd437b80848483007c25b88690342079423482771f69053e32a8487098a237a09dc2a3054a17742f282ff123104de09b82630bc60354090814d048211bc19684c1095e17040638025002e04ec47a814f04ae0e4c04c839725861a7c47d87990a050e4e15184391d6e0afc3374257811610e496187ca829f04dc13180c70c96053447c816d24d1) (ReplayFast.packedGroup 6 0x1f8c0b5819304f2219c328826b107e48645b540038a86000a0c9c01d0fc6000c2298192803b09dc00181c110b600742a1886708760c0c42b41c1803a000c22381938a86219a00ec277050a20fc001884304ea1edc0b7801d10b619741b7848d0e921ddc2a18a1b10cd05d62f1921c803b005c42184c3096212fc25c8015003a118c2328459109e0adc433885704560984423836b0552412c824837d05ee212a00ec4b1002a0654425884721e200741ff83fd109e214c15492388007000c141818304f208ba099c5e70c39000e1418183045e219c421829f0fc605ac8b786f10eda1bac37086f30d3e1bbc3c1826510be196c3d4817502fe09ac41f81051a4e489c40784731076218c6dd850b042a085c2e385d50b5e16b415080030a96064c66192d280071a8c35286950d8a0704001806901ea04ca150c5270ae90a7e141818304ee08ba141c28308bd0a160c1818104e20cc2141c279050a1f8c42f82831086060c0c09189107e203c6dd864d0de21854306876d051e216c24b83511f42211a147c36d089246e2142c85f050609f4142884310be1edc105865b219a1bc43b6817f101e14d41b88576850b09f413a42838b52210c32d8183030209748c4883f04be1f8c431883b101e171c6dd850b0baa1e2437a939f223605bc42d87b708ca08ea13ac09512c909be0bf8f9e829f04740a7425b83060604137918884af206c407882d102e1f7c12f8d868493005c06c80d7015247f211dc27d22fd08e600b8518846f19547e2420387e2049a0f3c0ad25dd07862c08587241903be3be803d01dd077e814902f1dee1e447ad41c383863de4812830f2029070e810902b062a40420dfc1af1e9906f640b87bd00b6222a0d6c16d02d605a44b6414f830606042f9825a829b05b4224836f011643b209ec44b0c0104ee9b98964826b1e744a0410b8852108c2f38470819f04ac0674107950226bc52e925d150d03fe4ac890d1312252a07ec0fd1c160b9482740fd85be0b7470940d589a20aba063c17106f236ba044c5570665021622087a6805319745fa40258b92079a00fc2eb1fdd005e04282a3054a03f400b83510dce007c201899911220d4c353401f81aa03f400b84c1095e053409a85c106a21b9c06382a3054a007c0128029011242da014c2a3054a0f041ca4025853e0a8c83e85af11e20d4c46f401f826a053406a80fd002e130425785c1003e009423783510dce0214063829f05420a8c152830f062604ec2d78ea922c2239404a81d30dfe2d540148f1b05fa0bec3e48feb040a070c964402586a2489200fc01701fa0d44373933e802f03540a6801f01fe007c00b80d5010a031c0a684c1095e0a8c15281350b82009423489990e5e226c45285dd0caa16bc0a7408987863cba012c29f05460a9483c90b3078242ea00fc01701aa0a8c08380250112007c08586152159042e083829f054604f4085849120f104f615182a5092242ca085c0d50552021459086a681130a7c15182a50112124483c83c12165022614f82a3054a0222012c107002e03f406a8085018e053426084af053e0a8c15285c1003e16bc452899912320094044d075078242aa012c2bf11e212440df401f854642c424890ba802f03f406a8085018e053426084af004a0a7c00b82a3054a007c083813d080626643af8b6d0b8222942d7810b01320e0c0449084827b007c08380fd057e0354063814d098212bc09a85c1027616bc0858025002e04f49618202827b0a7c1528491149d042e14f810b092209240de413b92320bdc478410781fa0354042814d085610d4227813b169616ac44b82750ffd007e06a814d003e03fe21582570b5604ea00fc135003d022615486a6803f0a9400f814d0542165a00fc0d5010a031c0a684c1095e0a7c00f86a7026a0aa42e08469268a246200fc0fd01aa007c46a82a90a860354063814d098212bc14f85c108d24d14491401f88ee03f407f8b6302ba026c1508d1d16ce035404280c7029a130400f84af004a12f425b8017054a195424387470e9a1a2409a85c108d243642e181a1011204f40418099020e22943f687bf039a21042d7875702e2032c0ef8ff8827b11dc5b3829f054608ec2038757048e042c2d783c110d207847e0410ba11e0c5c76640ff81fa053407f810b11ca04f42a18468827b031c32a80d5029a1304257829f026a170447885af0bc204f484741358a8603f2085c0c70caa121c3a587830db603f404282f70af2225c08581350bd2197c137861d0b52175a09ac0c70af21954243874b0f0603549898918821721e40428897018e15e432a814d08d611a4985802904263f1411b8c53035a209a083c271028903fe48782f711d103f606a8085018e053415182a50216227c4cc891308ee10d409a8621123a03f47b98881050a171c07f8351090e1d1c08384070eae1524422410781aa042c09a8621123a0a941518085113e26640a680fd1ee6244c07f8351086a121c11c87490e1e0c8a07fc29f05420a8c15283a511da0d5417b823920e903f60858135123a0a941518085113e266448982a101fa241c07f83a511da0d5492440ff82160a9409a80d50546021444f8999122610d40a6829f0472421c83b846905ee23b41f7838e81fb042c09a891d0c42041c06a82a50546021444f8999122610d406380ff01fa0d44243874b0e5a))) (q (q (ReplayFast.packedGroup 6 0x8c8c48887027705b40c18181004646240018543113a11243384103930209fa050c651219a347c3d7406f8006060c0bf81811fbe3ff40ed8fae8047000c03780230142206c44389650206344404a87c103f604ec0c8886c8277060c0bf81811f3608fc7ce4103903605fc081813b1e8e06c46ed413b800606040ed81a51ea5040e4b2881b097e05fc08140a1804601bc00184bf02fe04ec0fc80a112ca025468881039c8e188c803919f1ead028609d806f000607e409e845f0142228c3ed810306d62372081c00303f205fc157858515c9028600181f904c2040c050413d82fe00767cf801d1ea904ee0378003050e07640c1817f030220dc40b82830ca204ec4c787b31f3e338c7ec8ffd013a05bc0e081e504861bcc375815b25a608d4409413b92ca020c32880950fbe05ac95541038f7a0dac44540a18006194413087bd013a06f4081402380de028409d80230fd6206c00182750f8207ec0bf813c804705fc0a580231a220a0c09ec96508be2b942c28cd304560a847ac81a71bf9008e0a58023097e04f4802830903ce117a09ec14b12ca401498d8c3126e6117c22c819482770284037813d0466052c09d892104c2226209dc13b085634442178447173e245a09dc2331a22060413a81d70cba05cc0018083029e098409d92610f79053e00187db013a053a141c83704c2205a119cd110302206c46288b90c9e111c0eb8003012a08cc0fd87c0827b0284001813d103623143f588b9088e0a0c0fd8965012a1f02141c8c50c9e06040eb82338006020c04a87c1013a05c40a7c36f251a123209ec0a1027a202c49089650106197400180950fb60dbc6c2413d8142052c001817f0ca20a3437986ed0d161ddc09e814f12ca020c1198095088e1f4404e816f018a3e7c0d38f548467111c400414f888e20a20a5c00303b207e44c78965012a1f7a09ec651014201bc30080030302178c40b88990fd207e48dc81d7027702541b787bc814301bc00181211a22028409d813d020a221c40b8899089615f209ec06f02423444050813b02961bcc3cc813d000619440b58d1f03f2259440b882901064a9a09ec8871172178c327813c82971a7c03781211a22028409d8181029622e48ef8d8c82971a7c0c1814f1a3e1bb43bb814b1132112c954859082971a7c0a5814f800607e44b285d31051052e229814e82770284037845f024234440018233110e205c0fc813b03ce052a119c233103605fc25c83ff115e23045ab918d0b5e3b4a119c00303b219440b5823303f2263c4b292c301061e12119c121029e10ac961813a829f347c37687770ca2286a050c06f02423444050414b897e259489690048143220c4628837000607e40bf901280df000c0c18181029e095412985dd0202044405088c5106e245c40581f902d601bc0a5843d0819052e3a186f50526195c496406f814220dc4418003032223140fc818302fe06040378f9e8143060c0c082530222000c0bf814b04660a0c0c882850fd607e44b282a500df3d147cd8f9d0a5201bc0508ee0854b000c0fc814f032205fc150cc311f490a1600181830302094c088814b04660a0c0c882550c76053c13288b5087e075c0a788b5000605fc61882851f9a3ea40fd81fd0f8222f439882f711550a1661884b1097e05fc25c854708da4dcc1a583831a2646346f0422b802e130c25884bf097208aa141c86d04ca1f92119c81b04ca1f7a0a5c003050608cc0c8814a8507060c0c08253022209542ee814f000621b443b88130fca07e40b5843f243908ce119814b830606041298111029e206c41287df0ca205ac0a54233829e060c0c082550bba094c088800304661fac3fe81f90ca20a3437786ed0db61ddc95787f90c0210c421b880107f21fd2119c01702fe06040c182530222057412a863b0bba053c00184c3096212fc25c84531f6a08cc45a854708da08ac7d882f711560df43934245a29e44f40cb423383f205ac90e41938c9e123a00ec1a71bed000e001817f0302385c119800303260074152838a8467000c119824525e20a141418363054a1f52122c2a10006091497887b2848b0914150881a848b08cc0b88003048a0aac1058b01000608cc12282ab04160abe0c181811ffe08fc7ed42ab8cba064c14182a5213e0974130825f125220144b292cf263615247be8b75122109160018233048a060c0bf8181259e43dc0f7863b253a2272141c19302fe060487b88ea848b05c41058b0103260974141888f12ca020c6c94233803a0a844144231848a08c41199128854b05fc0c090f68543000c0bf818121ee0a82151c27b02890a86001819325e20a8415182850faa0d8c47542a3896212e40bf851d1bc10a8600192f1003a05fc48d87d104123e9c142c01d0006064c15082850fa10a8600e800303260de41b288e6853f200412f8898850b0d843e3428383060604129825502ba18ec205421782de16d20e0c2612199064e05b85690815061e0c387a4803b06040bf8003259e18cc87b927925e24a2400e846108bd007600192f102fe49e40c090f7259e18cc944801d08ae117a00ec00325e205fc93c818121ee4b3c319801d25124dcc23781810c36075a00ec38923ae117a001c843030200743f1816b0326000c433865104ca075c0a5808310ae053c955883e829706040eb80830295064e12e8843003a) (ReplayFast.packedGroup 6 0x59465f8d7318fe2b4c6bd83971a190eb60a8847d09020024025840118960ee483043a9875213549a981b119ed0ea623e84830c310d6e616806102ca309c1ad8bdd1a62321c17484d507522b5c1d88361036a09fc9a986ab06e22f621d4c35b185a2f74643806102ca309c69882e902a2353402583ad19e50d6e1a886430c6a11f424183a906b6162486e435b86a201840b28c2702a20c3c5e98c7d1a56012c1ad8ce9075b030c6e143a986a2320a1d2c6ab0cd6354a1d0cbe312490e7e01981a70df10e5e268930e872b01840b283dd230d0e4e5fc8d4b05be357a1c5c38b007e00d45dd438b988e00c45e9435b86b634cc16f8be086b70b6c1718bd286af134c5f4434b8a1214344dc41b98372280a182c36d24590186371806108fa120c1828311062a31cc371830500c211f4241838506320c446038c16860b018423e8483060a34c418d8c6e860b018423e8483070a358c603831f182901861ad86430c6a16241a5848308fe0d5c182847d00c22b1469840618696120c23f8357060a33cc1ad8ad7076215b423e84cd070e02e45ee82eb006a06dc28a87630cf601841b0c04900960eda1adc34b090611fc1ab830506b6467c698831b0b0a358a1adcc150b0a0c7c6b1434b86220c6418a834b0b0a190c31a835a86970c5418c831115ae11f42418361182634cc1c38c7d19d22f4c05c8acf00661d1431486a906960eda1b0c47d0906301c5628c1686b734cc60b919f0b110d5e25984bf09760a821a5d0f30bf90a0e144847d0cc217a40c3427585660ac4007910a842b111c3d341b9a6b227920bec5c907d905d61ab89fe8297111c8db40cd83fe081451940c587a6468a050c225044e1292001c34b000605d40fd835b0046060c0bf80a104d609dc45187ab110e1fa468f86eb226621ac0c882831f3a3d143d08fad1dc2134c2aa855302f902861a5800302ea07ec04e835b0046097413b839304ea202c3f585e301421bbc37986b90d16052c06280cd063e48720a5c00303f6060c0bf814b0a021f940c8828303723e747d68ee1042a03ba13ac02304ee4dcc13a838b02ea008c13b83930696000c0fd809d02fe022c156918f072909d60ba802304ee0e4c1a5800303f6097413a85e308a6487213ac34b06c2000c0ba81fb02fe022c73b819104e90d86011827726e505d61ad802304ba0d843ed81750f810e5673291e11ced0e4e0b781690fd50e2e0118279118905d613b826b0f5e1ef4229816b02e90d2e3d9802304ee09e413587df106e0d2c40d88171a3e1bcc34f82ac8697000c0ec834a86d30dbc22391b8855b05a422982ac86cb112430f435b84f2008a1a5c34b06b6263a1b0c7b300060d6e0fc87c08697000c0ec81fb131d0cce045912a866302d4015432f88ba2e7a196cca521ea3fa2000c001001203d2191c0e3073d0bfe4e089d313ce0f6c4f5402d8cae00b42e3910e85fb111c57e418789ea450a012c1870049005e00b85628587005c57a42bf802e49f2157c01723e50aae00b82c28237005c08d4159802e0562152c01724a50a8600b90d4853f005c61f4293802e4aea147c01723f90a3600b8558850f005c2b3402b802e00aa142c017098d0a0e116802284eb008c13c888284df324c6ea417d81c2163c0be42578c7616220b0c15f02c1090e25884b90a3d08fe3288240838305b40e0410982da042209ec16f027908d62e3832e80df01bc4c941cf84e648d2038c04100e101de03b81ce84671684264423198ae162a115c0390edd08661f08ba283cb05bc8ea4117822e0eb20f1c01703b2000c7df41c18c9e49a20decb732745056e0da931882ab11e43ae414f889e3bca0a5cf5116bd04ee0869306805b195c7e24023804609d401640238046150c09d413d83fe0a4a063c659018d04ee239813b027a206a09dc13b08e604f4418413b88e604f43d9813b105904f60bf8ae4827705bc32b800312ca020c1b88dae805b052c239802d0276052c40287df000612c40bf801507fe1fd415b87ef0fca14341548fc2827704f409d814b004600b433081830302462400181d912ca020c40b8993103620b412b81050cb60d4410c842b092d04f609d8023030606048c4881704be206a09dc14b02fe11cc572406f800607e40fe88bc805b052c01688b9029e206a016c1830302008c8c4802d053e01bc12f813a80df060c0c08023231200b414f81bd0296000c402836d0a9e08043b9402d804600b403787e50a8621b4001813d10fd01be01681830302008c8c4806f0fd2221c0c1818100464624001814b113a04f6100828e80df060c0bf806f1f5e04f4121802d02b606f4011854312ca020c3f58155117a04e489883a882b701bc1378003040207e40a5882c80df04f401681bd00de000c0f181e508ea008c14382430462150c0ad41bd82e605b43f5415b8cba196445e402d827a060c0c080232312000c143817f1132200443d810500de052c45c891b1b0e05ac32d854f040200b47cf81e30461055622487ea829f000c3f588bd02da153c0fe872a8297150c011413d8046000c0ec8543027a1fac40d88b9117a05b46dd854f0e5504f6011854312ca020c09e800302aa053c0b9825f100a052c2a7836d0ee5055609e800303b20604400882f04be3f620a7c65d000606047ec8201100a04142248154827b060c0c0802323121fa444c81830302)) (q (ReplayFast.packedGroup 6 0x4ec085824b228d042684f85d30212114234bd01f240e06cc0d88e488bff05cc3d385ff03f22b02346d2ad08d9190e223868d0892273c32189ba8d1b111c22489f28cff193c8af92e08cfb0eb40e8822e8ce700ec4fc80668bff193c444848c8a6b17fc8a885348ce338f484082eb218519be8db87a7037207e45514667a3e23aea0a9c15302c919760c780fb24ce0fca32cc4d518b5070613181c08c9b0fcc20381a08c8f447c0d281b11bc5190e0fc80288aab15546f281a51ba518d68038fe120b23ecc7b2905f26e23c22293c1130a4d18b620884688c4b099484f42e185c238ba293c15f02c2044429346218022127a30fc2e31ed900b60c8802c8c33063c0cf817781f605da012ca4d147e29bc536802514d517fe84091511d490c3e8009007061e40122fdc2e51b9d112e53b8a71089626aa2f7cf671c2206d483145eb885e11244d945ad888e16b22f2c25101ce0892213c5f3084d17867338f65063e3d9a2d3c0210d99128625085a71cd1176e1878eb88bab08bc94b82248ba72c3c58b8adb164a022455b45c9863e0c4418d8e9e8b870fec8ec45bd948a28cc5448a7906a60f6a220c449088226ba2ddca8d087a26d22dac3970b8116b622989b48b57173427f4427884e10a41e891628b4f1284735459f9e9237e22cec03317a9165e25484b50b81164e1768dca8b230b841718dd48b1729648df8a708afb29640148a7080c30bdc030457b89c243c20f4c2f703d115e60cf8a3b03390ed61fd83f7083a0ed22bbd00b1bee0bac800457589de173a2b9c03b17920bac680456f8a0a45ca2b3cb5b15c24ea44fe456388620c741878e828ac34e2c8e88f128ab3328c1748ca305c641cc78883c520d912e61fd85cf072e12e22aac1b103563d3a2a9c1ab1dc9154652885e3152d152e32985d88a6f089c0764535861e3ada295d2f907c9149e1db85f487430e848b1452382c6034a12bc62f04ad147602e82d689c7138c1c2451b87e606721c9c177072514662e385da8a0f0f74237450381a20542274c4cf2135131614581f103e6013c26244e387fa0b4a260c4c11b3e0bac75744d188e211b41e889988993296453b8aa114e1131e52c909f14e113160bb81a282db05b40b4894c89833a7475382e51b3912fe1e483ba897b0eec1e6917a82a717ac2e68284829b054c0a644b987420f92241c4b309050aae15585a6832f065c8b144b7830e0b52258c4b11e3236fc16f8f22896312c417582dd1b6912c66d982e51e21046e155811b084d12be29b8164890f0ffc1c744838976173a240c60b0c260592231c4630902383416d8e0a89030b8c174904688ff058c06b447d81ae058c2de447b80762f341758d24803f37ac23d801f1bd911ee16e82df1be511ce23d8e1308e6383a23dc47b20ae0b8c82e447b88f611ce17082ed1c1903f607e8473208d11ee172905288ef11dc74a447980fe1b3223bc0bf0176383a173d1f505ce37241768f7685cf0b9c1748dd488eb0e5c1b0822e88e7415c1758e0c88c7414c70782df2095117e306839688bb161406c40738512087c039802a88ab1b0c964445185fe2792222c95b03f225b2221c4d31b0110e64ab896903f2251a1aec35d140d0c3620f85370619047e2f3811e886f3e2c0968e6c88633a048088313201d10b660380d8881b064487d440b894a4e6a203c0ab02a10f3e1e781b1036639321f9c04f02a10fbe0ae913521c615841a643ed85d606d43bf4037806e04b488243c7879a1d448a480d487770fb41dd8f3d078e3c521ddc3bb077a3c6a1f6d3a11e810cfe2f18263067d0f3e7b0903b036a3812183c309060e14dc212405d80ba32a20c3c05d030d078602e81e0876f017429543b180ba2bda1d6c05d0b750ea602e913880e7017403943a180ba16721cbc05d24190e5602e9156872701747f1438b80ba342a1b0c05d0b3d0d6e02e9294832f017494d417780ba45b20b3c05d220d059602e864682a301740b340a594d228b45388a4d014a29ba081c05d19520b52030c19103d1017602e8061072a31f2030d18700ba2f040818ad702a2320416f8c2f00c205941ef83d1194237146484103985e0a9c1cb405d832e0174081931d230d040e153806102ca11f424082eb05be100456b83df07a205441c98d510f22312a02ec05d072a311a02ec197006605dc02e806102ca11fc24186d306b6304c698829b00d6461c1ef83d11a9634e426980e307162b5c1b081028717120c23f86d31a620a6c0a88d2b00960a521adc061181605920cbc05d00c205940cb8c0b17a5065e02e8bb7062e1b8c5ee405d80c2059423e847f184e01745e08bd309aa01045dd835b07160f7c1e88bf917ce038c0cb86b10d5e1a543b383a101ed065e02e806102ca309c5e9819717810e2e0308165184e2f4c5dd835b178211f423f846b02420e2c358819687171a54002435b80c205941e683c317f231fc5f3405d86b601840b28c2707522b5c1b0805d1a66322c02082eb036a1e3202ec35b075201840b28c2715ae0d8423e848307161a5c1cb81b504fe1ac433d805d01720e1a1cbc06102ca31f426682eb197e324463f8ad319420e5c63a43a988fa120c1d4861919150ea60308165184e11f424183a90c3234ca1d4c15100c2059423e848107520b7c2008c4b07a2354467681b101f10ea626a83ad075202e42838c5500c2) (ReplayFast.packedGroup 6 0x240c6eb44318a722d6497943bf877e27ba208c26114a10d7652e8a8704ca26ba051c0a313fa0d74511433f84ca2baa037c33f00dd1036103896c86970d2c513850f136d101e302822e87d7260c8e080750a8d0f1e286850914c90efe7f281f9139907f67f281fd13810ed684883cb21190e9e8e7853103ad0e0e25d85b8802f0cfc00b42c3867e0b0a079c1b101e503b61a880ec84b700fc1e3423984b608e215fd2cf057d0bfe22982fe850f0cfc14342218bda08821c0c28b080d0d5602092a486a7168c2f2433fa5e2000a0bbc18f02ed0a6e27d8164801b0a6c006429585360a52187c653254503ce01980f2819f00f406742ff84c64992128c1af0d69092e1ea930c84933ef47dd83131cf1090e2a0802d00060a8414684fe841f158c2189021062e3a120f4c4a513b5079e47b8a5d129607fc51741a7887207ec1028aac82cf40ac71e81b11f1505563218449088e0d545054117834e03b62e4853481d746dc07540e7877e12fc84540d78aa2094204dc0e702a102262258a71236e296203bc9ab14ee099452c407383d20222016c543005901862b38b08805b01840168663146a4b0c1c180ed0126025408b926701ae0ffc1fe826b0a0a02a4121846f0aea01cc88c8077094900b603083830cc628d427692c301da025408b8501233e11fc06b81e707fe0ff404d8667264249bc2378575225a0bfc98b8167082200b40aa822308c607a410786470ab24cca107c1f904ca097c555415582aa29ac53b8a7515da16bc787415584960554124830e805b00b411184630112083c19f89c10aae279a19fc1f9137e09844e7402d837200b217fc1d501d90b3e0b5937722020af62e28a4284972c3c56a8aad160e2c342e3864b081909260fc816b157e4ddc54f420f841e07e44f3835305fd083e4e289bd25b22722016c9ab1402270c4ea802d13c9045e03092c3070603b4047809512aa095c2ae933b0a820754011828d07fe092408b846e83d3294c132825f14ad02264dd89a71351018607681d323760754011853d012a0224030919f0b0a499c23f824901ae314400d879b1d7607a44f1821f04a507a623182bc80c303b40e991bb03aa008c2a08095010602242b680b9059e0d441c091990b02161c98d820f0a06040412583a709a2129412082a100c22cac5968a6113da2c54593850f08a61ed2030c1e900c203f40b581870bba0cfa1d3c0830202092c0ea802313c6090415080fd194a061c57285dd14c226d40b5833e84972d7455d8a71161227f4328845322d107a6030826515d22a5c5bb8ac9172e06440fc81e880c327644da8a071396092c0308a1e867f03f46528ae5152e29842d68250859f03b40e991bb03aa0254041808904ae499c23f82590a362b9454b8a61136a29442d6865102d64792110c22104a90af655d8a71161207e418740ed81da0e0c06c426988a605fe0b5825081db03642c28de90a46379c50c80890a3605fc572826907f6170c07642698b7a29c2128c65104d1092e4e581f91369083e118820e8483019c23a417f82fe2b94414420f81f600ec2538ca709aa062462d86ad17922f1c365820e842714ac11741a7a15a420418b8ebe82fb15bc979415584ca037612f8af2814b111c33f40898a8602942c280a5048605540f3926f225a467c04a817d0a0202e406b926708fe092433380ab0a3602242158a21074e2852044c48501120fec238810925a23e2c7e790810cb238f2044c485080203747038089099242941b38451180228dc52383db14f503768968485021213441ef9305034e3e9c31a864701b9069e2428b3d25aa193c120925d02e627844df89dd0e32277a075c0eb135105f60ea815588ba0292084c5551c023ea40d38f5c814b02940bf802315ca0974900883706a2052c40d40dd8cde06e42e9826315d50296052821303a646ea052c213180e079c109808f014a0fec0ea809501060ee42428067059e0ed4080926706a2042425e818f033a067c27b801b09f6055404484c90496488422884b101c603743a5873302fa0fac15e8a4082ab12cc184808302020d44084806706a2161c0b086430bba121419f825109a208bc2d486970bfe174c5838aad15aa2c0c327855702a90cfe1d69147045e105c2d486970cde06e4587833f15d512f604a935515ca0a3c06d824a876b140c28d8c6315ca1322167c2bb1fd20b4c02e8ae524ce02241a89221213e1d2c228873323ee12f2109c0a503ce036429180d31bd2379c1a880a70a360fec98382cf07ba08641e98ae5060e108c51083b51c0e02241178489213e084c3a586db08a2485425eca4904ca2692228c9b104ca2a2a1dac5231bce37a428d8ae503ce03641a8825d213e0222167c0d30152079c05283fb05a6148c6f38de90a360ee4242804515ca0a4c06d813b0497132490384550961022624284c914be296c51e8089145502968ec80a4821745ec25e919507750296242840101da020c0e9806723760294873819d0a36067c27b801b0cba12d427d83b50b0e0582052c1d323760754242809508e2020c03381e72636100457281070882042c0ae80d104ae47ec12c80a505520d9c840410b83aa150406b81510b0e16042da8475045e0a8407385cd09fe0b3c14740ed81a6148c6f38de90a3614f43cd80d90b0e2bc420081e7008a0a4c65c82a10b9a13fc0b283f101da)))) (q (q (q (ReplayFast.packedGroup 6 0x2af42be44678106019c65283f3069e096c61884a50425031e1498083018e0754011838f08ce15241e086c9058d0f06117840b0e320f0465181b702b5119e1c782930106031c0ea80230772119c1628383097a43743728329234e2b2c652870d0cda3de42fc831b0e52406225ec6691ebd0de61bc86e288cf0a4c04180c703aa008c36484bd2496119c10944bd8526020c06381d500461b24117838f17862fbc25e90dd234e32940d09335096a0d1c0508c30897b0a4c0ea80230106031c36484bd0cd348cc0ad4549968625dc1b78b05168a25dc1058f5e86f303747dc84a50e1611b40b386ee818f2b941bc8a5914e629c44a3816f018e082c3b98a2d0a9207c212ac471020e1b2c16380e70cd2095403940918122025c015471b81364d541474719845e102c5aa46c98c0a18342db86c8853f0e3c572829f02b7251c52c820b14e5045e1e08ca302b6045a21acca5157a1c320a7ca0d086a053a272cf551bee00cc272470d9eaa402c6fb900304fe012c65644e59eaa402c6fb84e5200508060fe825f0402232c0fc8aa68403081c100470b885e11244fd4705a0de18a470f429385261bfe06c86f99bd2148c9a846f7836606dc6cb46f187e20eca104c209040a2c2a329d1a71fd20a1c81f81ee85270a4c11681d68527075c12e838f0526469c56585d5897a1754336440988ce102231fc5d5236240aa2eacdfb1d020c6c742429f95ca0a7a19fc2c503410a4e10b838d21ba08f69198f5b205a06d46ff41e383c607ca0dcc29301a501ee03d86cc824b1294092830a81bb06e406e833f047a098c0dc45ab994a067427b804f069d0de64a38a7306f229c2198c3fb03d106460c8895a827704ec2ea40b181620cc214fcf6b0ca5088614f85aa8233008c14482210c7e0462377d0810efe3e2a376c34d0162127a2f5c09b075916ee2f585ba8b570b242d545a7875e458c2d392368d9305dc157464b986a192a0fbc1f70d9115ae30483b1030e15aa329cde10af9142e55c850b1689152e55c8b4514d6142e5a38adf0a9e142c2e3854a8897251c53989ab14ea112c516454b8ca61dac2a5456f93ee2c145a28ab90ade25da375c96b1316099449d466da72e314c336417594e629640ba8a6888531244360840106760cd42144313a0f60c4c753434389ce0d0a36fc3210dbd04c68be86e102620bac79f812b1d951b9e31784968dcb25f41b88b608dc73d946e6904a893313049038697003e01a426984988dbf1b7c5a489f7087e2d02370ce11209a0bac83146df8bde3d9c3bf904c81cb390c7048e111be2039471a46cfa0863f9c84380e520f11b2e227844d13751b2646b821681bb037458745a1889a113c501414f941a053a208ca970822298212ac4a52736095412985a123651b1e356822e8cd319a478546c58a9e1dca361d08d1d960c5c85c4435886a113c50f46b98226108a35ad3090d4d00a6540802914b91ab620580e68d4f067c28d835302ed1a9657682168d471c3c193469f9caa0c5c7834641a65211d231fc187055d07a611783e503d2084a0a9c6390c7e19040a9469da49a439c0fb440b88164be234cca131422275c4e3893b0d8e26ba08fc19f02ee17a40c780fb033e067428d81770032006c08f43c19db2464c79d83c11e311a5e8a08e0320e60b94848467f83fe268a235c2a903cd10a61fd83f507e211ac2f381610851109e2528fa30e4a04745ac821f084d162e4d4808b1289022603b8088807f2bb42c54035807e00d46d8447788ee02fc0618d9a8cdf47dc52f451994b229d451f8a7713561464535461f8cde187c6e4466f85b60ba46e540f99e123d9482580f920b5084616882d309660842333c9e9163210fc58f465d9276261421f898a8cb302ec70f464b86720542323c953128a09844a1463585b638ba2ffce8b05d636621f6cdff1eb640b41f690108bdb394c05e8ef68383253449889530382250a218c081086117964a2909f1299176e4a2894d1322254a2e9c945126209944a945cf86d60d9c4a645cd827a470c69d45c980f605422dec953152e299c1b780288233046412a821f04b200ac0ae8054834f069c57189468b7329940ff8a36857f157c15f45a3801e0b5a2bac94911a625322b7c65b0d31085e4a38a5914d2085c5394567869626aa2b1c02d070d15861a680b523b5155e1c5828483ef15a40fb4555928e0dbc5384551817a251a0fbc0b703ed05960b281870b9d14d61ef84708a672a541bc89508a5729dc52c84ff84c2293225fc4ff05ad117624f845d25ed05fe132817e86432c145a4826513ed045e62f88a681db03b408b8321097d053e0a78a0e8a1b39541898f068a0b0c742ed413182623a940978e56826304c40958f1689ff451c0c344c9a39e19941db432186423be222ec4ad01410eee35f908084b714bc61a410b9872340c12d8cde81cf042c1dd83cb01cd0f1e1e3845c895f12bc18543c99eaa1dfc80043b5a27e0f241da44af8a6612ba207cdf5081e2d5225fcea1063241d2228d08308a242ba25ed0111eb640bc7ea8ef6894f076c0cd42019496080451444638892280a1e3c50f078e2cba22ec3c714c50f2689f8c650792433a218c97f0861114618b8ec0877f2bec92641fd877e07f41038fe48493092473d83171f950ef62b0907f077a4212225c6530d3109361268c4904491036104840c8873) (ReplayFast.packedGroup 6 0x1c0c350874d05de0f1c0b58ee9027220bc10084950bd204620b2c3fb0b7e08bc19883530c2211d40b2418583a602ae2918de918a2017427140478a8a005c055865303a6034a00bc04709ae10543848016808f00fc00b81d1008e318c0c0818482d3389471b82dd1c31011e01f8047203e05a409a404782d2005c0ea80470436071a023c169008e005c0ea92f7038f4c0c09a824682d34a2c00b404784f2005e290803f002e06140b480470922071c58983ff07060b1c5a841c782d200fc0238017026a124419f857706a20ffc0e382c71be9071e09a86eb06ba1a6402d812f1b5905a600b803f008e04d480f853f1c420e2424a8491000605a485e82a30106025c12082a5059a0aba0b4c03f008e005c09a901f07120cd429f8e21092a12441ff83fd194a04d457281691bea16dc302867302c9066656689608303469c1494017808e005c01f8c6307fa055e88980b3016e0b4a00bc04702ae0b141c18389234e49e405b81c5002e0b0c0c0415780060e240ab91a70d92074c0f64047808e00fc1c78185826a27d2023c03f053e0e3c4fa8c9d2466071c0e982e7033207140ec8c6321ce1c740c2820703ea1aa402390f3049231ac22841c7807e0e3c4fa81c7053e04d219fd033206d0a7e8d3838d18c60a4e3298fe90952452a0e3c03f071e27d409a81c5038e00fc1c793af18c632740e990e713ea48cc4bf896f11961424228428187b24c3213ec289046201ca0b4c135145e2a0c4d7894b14ba153c1b881690ee5096e21e8b96847706ac0d28dce8473034494c42178c0a18341d4420987de051201fc521007d081e4ae92f281e738f475f902b1f9e3e2c02480f283df2d542a98ca283930a4c77d41bda1b60dc41b6897882eb194c65241678116268a08bd02b1d7e02ec71e40a78caa175a03bc365146d00fe053822d014e045c01f82c5074e473c04a898300ed00fe08b803f014e008c3308615092e0dfc1fe823b02ce00fc05386150c0a0ffc36485b7157a2b942d3854b039226aa0b3c4dd0425045e01f80a702ce045c01f80a70cc2185424b835100461b240de8ae50106251c52c8a73145a05bc32d8dae822f008c053803f022e059e1ff82c6822f0a2c33086150c0a125c1c483fd016e49e42b49113069e05dc22f8728814f045c0ea825d007e059c6f380d326ce029c3668abd03de0a04572817483df075430d824682cf045c01f816703aa09dc0f7820682cf00fc08b8167058a07440ea825d0516469c1c4815b042e2b940d1863f041e096c1f941f79372022c4a8416783a20ffc330861b04fa125c1c491a71596082208bc16703ee025411c82c5022e01de55e819f15ca296453989ab14ea29dc03b86030791039e24880e6822f00fc0b381f703a6385c11c82c507fa02ac8978383012a02e40d1804700360ffc1458197045e045c24880a10dbd08e60b381f7012a074c01f83ff0cc208e455e811f15ca1c645354239a25e49548e041f782ce00fc6f380d326ce37a40548141157a07dc162828105aa2b9403b84e483ef00fc0b380d3014e198406c8de7179617a4908416782ce07dc5728135128e29645398a2d02de0dc436241bd83ae2b940dd81bc83ef059c01f81f7031e03ec11c86610d4e08ba0fbc167007e07be0c780fb033e13dc16284fb0cc20ec485e811e82cf00fc14f927902ce074c57281ef03e2057431d825907121a948eb81f682cf059c14fc03f053e074c8d383ff07822a9214fd0e702b60a7c1c181d709ca071409d80dc853f00fc0f6c1cf0cc20a2c0eb81ed03d617ac11742939b7a02ec72f41f78a5607da0b3c1d7038e49e41c481668503034c054833e84730b141c181a10036013c5e1835b21d108266fa856e840f2b9422541cf8472073a0adc15b041225ec103896882af49e40ab838884270fac0e98de6818f469c29c8760807f00fc0e986ff018d05f6382908c818f00fc0e981bb018e06f40be8ae4837b296453989471afa28b20bec17d159614c41c791cf0ba905f6565853103a607442a2838f0c7e083c3048611186a05dc0be40c7818e00fc0e381c50a62074c0e8838f0a8e473c0b381819b6e08ba063c0c707720e3c25e83bf21b9059e572897f02b6083a063c03f038a0a2c0e88181053e07b40f586c9045e439c2f592f90501028e03984770bb502161d9822e807f0a4c06380950146021423f9267007e0b1423881bd02ce19342be4167811216840b341bd96862d141b68212807f031c0429267052602540ea854500ea45741f581bd157a3d6c8168dff036a00fa0dec57d194a2e6c056c1bd06da2ce2042c0a306a20e148d38085015a0b140cf421396922d0c5828321029502b614980c701460d441c291a7010a063c07d8ca50652034404a81d5004614fc03a86c9069e30c42528435157a2bb432586c70a1502165728abd14d629640428a7081470a4c0638095011e07541dc846708fe499c1098379272e15f41c980ad037a4d1c05140ad858a469c0568ca503420d2400d845c872708bc26e91cf07d6199429683928427031c233926707720a4c04a81d50a8a16fc03a915d07d615249cb82130afb2b947b54213994a2e6c10981bd15de028c215932a8a932af47af44678526031c04a8351070a469c23382c5033e2b9404444678526031c1c291a701a20d440ea8023010616fc03a8067045e026c147846715ca)) (q (ReplayFast.packedGroup 6 0x1bc2c38581003e000c11781d70346025404d401f858e01bc29e85810b0e150c042838724f20d445728093217a176c044801f158616e40b886550c86122c28881330e961d3415487330d12041c1fd83e5040e0e442e882dd05d60fa416187411461024e022838706a2000c215864b0126097411382770bca131c236847107a20d1405881510202007c56185b90caa46dc8d789a8803f007c2c581f7011640344da4093845e075c08c809303be01f2042c2c700de16042c3854307fe12441be83fd217a2b9428c808503a207c4127901f02fa079a127c39505a6177400d82690742039a042c08501ce26bc5438453026105f634b84b1079a0f2c0be41378dee04da0ffc19f03ce07fc0734153815e054a049c1d7045e11d4127809284d30d7452e89af04d22a1a163c06f0a82150c1a8926323b22fcc00783b907a642f41ff8387059a067405b82c6859b0a9c57292790bb6065c2dc8ac302e2190c24582cb0e9202ec35141978bb616f42d681968597390c0268da4832f065c0458e88834711d40d181d7045e11d41278224858f16042c392630af2004c8f6867d235105f6099817c858719bc51e42af94c6314c54942a5854a0bb417042a5a1520b8c72642a39c82431c17290a0853f0b94756427584ea0fe454e423b84764cba147c18705ad053e0a789b882fb05f47ba41378d864d9409b407f866e01fa0b0c34f00ff01fc14781608537086400b4241848200b40554293a012400418a90048273415483181391ecd0a3e20f830a84cf04541fb410b807615cc08542418482096e0168016803b3d54800801d0efd09561ad8227028a0434112424d8a12166a120c42d07fe301c01686f8847328cc5448a4507b629e211bce4d1b7e371c6ea407d82a2026c03e421b8bde3d9c81e8f0b196a418a109c6a30e91081e2478c010e96290c3c182368403043c8718483095d06464b181911299054e30c81530a3507fe30c841d0a3507f62cf8f491b9206946ee41f5860e108a0dfc1bf1ba107b616c858883d713742da416982d211420efc15d0d19073e35e8f5a829b05348d741c783f62ad20b3c1ff02cd06f649e8447127d06e67208ec3017640ba08bc5ad022e26ea07ec0fd1442289421d8a1e834705dc150419f833e13dc8a3829a830b06144ca843b1339065e81b8f5d207240c477d84cb2581045e2248a96817f02ec72d40a9822e02fc0544185888e10bc4cb41698a0a0c4a031c67b00c5059634f8f0282b7187c88f40ad96e602b207ec44901f901f603e824c812b013c04a415380fe0c320a7ca8f08662a5209cc6291c2104ce32c8ea4817f030c05f8da48253198422b813282372ff42e4849e82333f4c55741158c62054a07ec45304b503ae4b9893512ce097c49f40e99b42013471d40d385ca427205ec7270692159416b406f80de074400b84df04f21c242ca852d01560ffc1e9838f017219940ef84c5026901be29080bd01a6005c26f8ae50156301c87881d7001e004c298854707fe102457c806f1d0a40b477b90070256159a037cae515f204d44b7815b039e01bc2398b3b1196381c284830f0609034e1178017180e005c26f81d70af243c40e2800f002632dc0d140d1a1ce1d842d540bd802e137c24382b0817332740de40aba3b2005a054ce01017a3a2204ac1eb0339024e1338224811f10c40eb406f83ea49e481f8181038a074487440479862075a01fc4cf0da1005e2908016803f17fc7404017803e00fc4fa901f002e011c1bf849507fa0614055934d05a60b14141808303aa006c03383ad080e0e52023c01f007e005c4fa901f008e020c0e981d5012a023c03381810aee2b9c2818ca515ca01bc039811d09a216ec19f406f807e007c80f8017008e074c4fa83850676020c0338503011e2b9c0ea8023012602542a2806f067e02a4200814f05920b2c08d40a98a7e15140ea80230b7e0f94074828f059a0abc980939080df18440b28428808f27d4055901e803f148400f803f002e318c02382c508f9011e01f8017003e03640e98c63030207549d7809508fe499c29f915d008e11f4628882f03fa080427c84f516e611241e383b12185011e23f92670cc211f4628849709f215aa00fc521002e00fc023801f03aa074406892070982034c0548de90a4631441c080b9045a067424c84b1008a1a5c0378ae5025a06e406d84550d820ed41e6870481a3005c0ea8118803f011c00b803f004604a404181d3012a0b1404780d101d603f413e8151022a007c0cf4115812a4d54572828f022a01ca00fc01f240e03f41c181d91306469c1618309070a1a5c36083ff09621b1c3aa835d036205a2075c181194a2b9c572835100ce05440808185105e095432183fb01d60b5c09c8072830b0dfc89241398cca0e14268825506760b2c25c84c903d104a600b8047007e379c09c81199bd2148c6288118823f06046524119858a040a03ad07921720b7484b404784f2011c00b803f004603f425881190272020c0e9809501a2019c0fe812f025201d40c2849509220dfc1fe83ff023e190498d84390e36065c15486ce830b020c1a88239105e0bd45eb8488827312c407e8de90282130409581fc823315141098016808f09e400b8047030a00fc00b853f1c423294055808300ce03440a88101012a07f404982bb06a2059421c82a9089e48c438887150e26) (ReplayFast.packedGroup 6 0x31c461c823108861aa400084db09a600f4144828b07a64bd415b8c09001e0a549718cef19d64bcc14c817b1991000600b80010a02191431b803b805a085a000c03b05120a2c00080672322308c18b8d6b25e6075a000c00100cf019c01d831d01f6063c00b858501260402000c0fb0076340464c80710d621a540d28c6100ce08b46c883cd03a233740ed8001033503c60b793771492269492e82cf07fa2912046c3f11a9d017e024817a800f03c402f800700121a0c04640f18cf219dc349868117ee03c2127c0bb011908d66008a5e83f308d4127893303f224c211ac9ed135224dc4f8823513a5093e102867e81ff03fc15f81e6849b04bc0958ecc848f251c1ac8a68848b1434784424387ba3c2a0bbc1771dae00c46e741dd80220772031c03d08864b9403186b084774b94004859c83d3130c0f440e781ce0ef2092c5f1024907a625a81e8844304742f99384843709040d34217803e1622105c55d036f00b44ba41b3854a0a8a0d7c26f035e16442c941af8bf63dea0bbc033007a36e2099c1331f1a13347b84133899e135484140eb81d6278c1ba80dc81b304cc00b80d909b604cc158824102ee3cdc0d5c3ff017105de12080d909b60ac4099848681b3370477f80d9180e398a06cc4df01b2082c79740d99e8602ec04180d90dae3c943148ede81b304cc79b80d905da15c44bd41339dfe04cc6e081ab036e3bac7a1813789e64632099c1371cc63b7c6e08c071e3606bc79b8585026504de6e08eff017600b44a38edf026e3d0c2c1857f0b0a3cdc56e82e31e4904de6e0802d0a0205dc0998f368083010426781b3031649049b541339e8615b408a81371e4a04cc26f86d7180e3cbc731820b86322fcc7a041339e361b7479783170266398a0d7c1af005a3b7c77f8dc1018606c44a341af85d2370209bceeb026e398c0d78c071e3504de7758137035e3c6c26f926317e600447a08eff017618a47928ae706323cba0d7c4cf05d60e7a09bc0331e6e0bb477581af09ce04dc77f4207866a4c6a0ffcda1053e3b02054c585015107f60fe8453088e27f20fec46316b907d60ae90e3017907a62e582aa83cb11bc1ff846c83c3368470d83171c61077e22c9216820303ec144828b063a126c6448cf517be4bcc02484a719a903ce60390bc808f14e402340a9805a40ac26b91851f9e077c71e857f0b062b7484e80f321020b7c4a380a903a63fcc0f8810081e7301c07941df835638f204dc4dd0136085a0d1d34f09b2166414641978cc646720c3c42f08762a5a0bec157249905de176855082cf495c3cf41618cae08145d0415b92ee0dbc5a141538dda1b4a0a3c261048904e62c184d70716147a021c0431a8104de3b28bb282673294098c1d30301012e02582df25fd045626781b504fe0b941d2410b899e0e946c04107899e06d496f410183b628b2077c5e304c62812072c4d907be03945df40d181a24762072c60f0c0e0e5c2ab40d1980e1022060c4db230902c615882b30952168a050c46504f60524603807e8137197c26c86050a7615fc22f8556812b07f404982e905b6056c3e18222812708ec7d3408f8ac60e12040c20b049a079201cc039266e023203ac11b068d007e00f85850a41007e00f8075180e464203ac01f01f6063c144828b06a201d426f9263056200441dc80810a862b945e5825d045a09dc5f983d319560ffc2f280fd032e307405d82ca810301d410c806e80eb023c03f801f01f6063c145835115ca01d412e8277098e1794033858b02ce15ca03ac63d02be07740eb807501020504346408f80fe007c01d849107fe01d4113822d00ce023c61c8cfb025a042a047c28b011311ac0d3407581f6063c144815f03ae051c0dd827d15ca11ec03a401f803e161400b8517234616fc037407f8a86005a00fc01f06a201fc96280170b0e07842c08093070e4b1400b854309ba17041ea83df0772074c8d38003054214f4114822d07f6022404b8145021a02c4871852709f20d3a044cbc3033a2b9404485db011e01cc37085770c862b0a047cb59024a03f4072821b067e03043678ac30b720bac7d5820680ff007c26e800301260e3c2a1858703c214f4150809b0b820f7c85e822d03ae0e1c11485a906a20fec03f808f15ca49e404485db048e2b0c2dc8e070c862cc409889b080ff13ec068809500fe054204dc219003d024e00f84dd0432005c2a181e1010b0ffc2e04075949a26ac4a382ff14ed007e00f8c07002e161c0ea858108ea000c29e8541050a150c11781d3010a05d40bb85dd06a6024c1c3931b25960ffc0a286b508161ab466681f504d2026c03a82050dd6197409c40758cce2c645828b1105ee01d204dd01f06420a4a049c0d1234e30c40ce801b0141021600f8c07002e161c0ea858108ea000c29e8541050a020c0e98ae5010a0e1c11081f10a8608bc1a88093048618e420081e90c9610ac1a7815d04b21a34112812101b6026c0d38697096203bc903409ba03e38aa049c22f067a061c1a98150810b005c2c081f10a8608bc1a8849107fe1ab452e8a87145e252c32885cc803f000c03785870b0214f42a082c7003e439c042838701a20ce4325811b02a2058420d811522e1021600f90e7058e01bc2c085870a860ffc248837d217a054c04281d104d60114123813703fe14640f184b1240e05f406d8454810b))) (q (q (ReplayFast.packedGroup 6 0x46e0588189016247641dc8e5d1cde083476382191d92132c6d181b5035a09fc3578767023506b65e280e10311069e120801e807347641dc820d01620c7c18c81ad034e1b5c794812d0071069e7c48e3b1e62133c0da812d04fe2f14358800b0d0a00bc8144039a3b20ee405886d71c663e047949023034e133c05d8bc5001600e20d6d0bf0dae42d20d3c1b521ce06fa058c3f107a602c20d0c1771dae1de47b2419f9f1643143c88f3282f305e489d419b84ea023a0c4c2271d1d061672d86d71cb1059e2e7855482cb2a6c54a814b14c905860168a7d14ee0d7c4a9415b98b20d1a0aac3732459030e06182e90c69015602a84451299018e26581b500c504fe2238a8c826b3eac2ec411b88a60d5a061d08520e60b8c71140bf8bda030c05f403d807a110c35886950d521c8c1f183a3087e4412087c5110392043c3c88115a06202ec762410f9ce202ec7ae410d830a331c076c1bd0892114c4ce40d18b7208140e3407f81a201fa066c54300dd00662c08018817b056c1b3836b130d00662ae933b0022150487880190afe02f42bf855d13ea32c42ad855f005a15b406681a115ca091a066cf5b205a406c08a8dfe817b157400c8cb10abe02ae631821a813713c48da408d87aa023203cc61507be160c2bf81ac805f00bc1274055819a29840fd8ab080a306c40c4402b85ae0d040b2402587fe4764015802506fa005a015c241004a00ac24a83890abe0e242c282168057009424890bd0136043c08682410006025c0158025022201e40aa849500a202840cf80548137054403cc025092209dc39f405da3b2318a012c02507fe02aa012c24107fe0ff4669805d032e198c2c4855b00a247646318079244a10ac13684ed15ca009203cc00305410176669922500a20ff41ff80a10482140436a80f124de4c841d78079013601740f380890ab2039a04dd32124de334c05081a700bb150402e918503a60a1a03cc22316aa29ac5a38977167e2c142e2816f02c1017609c92970be901461fe80a100a21164248849300ba01e40cd856515ba0ffc1fe8079033612a4158801680f301441fe8459092606dc028849307fa028422c81110352003c60c849100ba057403c801680bb008c16881670222451a028c3fd00a201740ae833d004501760a88051092a0ff4050811102260174168914702cd0176028849507fa0284088811303520df41ff800f0566005a028c3fd07fe014413a8aff05660ac40ae810f0226003c255830b0179014602892ed01d9014624b863307fe028404d805d00a204fc09a872721c612ec275811a826b0ffc04d805107fa017409f80a105a212d42cb811b84aa08ba04dc3fd05a60b5c25981f507fe02841fe82d70b2e0b4c912824102a202dc1a0809a81db046c076409b826a070a011c05d05a5000630b8023000100de2d984cb09a63e5c7398edd006e3e4a000c0010135039600080e48273000409c4075800201d20ebc001051d06de0008200835b00040f5407d800201f208dc0010235067e000819e8353000425f41a5800212020cdc0010a39066600084b6831f000428d41038002040a02ec00100b905ee00083b682cf00041ca41658002487a0b1c00106c10546000815082bf2ccc1ac897682ab09dc1814135843606648b2895f055211349a2411f8002197c2f3838a81f7251452c835f14b503c69908bbe815b06dc056404b899e0d0a023c55d249a158201acdb1006a137c1588243006a301c0eb84df008e490c2b685311da2395418f83191e123c1c31186d71e1a04547824047806a137c158804b1e1616fc023404b8a8600d460381d70482137c158845b08c214e41c78244808f150c01a8c070482395418f83191e123c1c1c78129008d00d6778803503623b4201acf030096096c77880351e120ba40618946806b3b4410e86b10cf61aa435d803501e20be478240f183a63bb477882071e0e1e2c0ed811f1dc5012e7788f031da20874358867b1caa075c0b280bb063a012c3928f09066a3c12045c08b0892084c2444071838a094c0ae816680cf134c03140438b9e02a2000c0670002090402186450c6e0a2c10b813480030a2c1208043026a000411884db0a0219140b1815f07ba0ffc1fd821b041a150c038834d180e15d411c814302aa35d2038c241008600040af828b06a246640a1827d03f2176c0d685b901e208d45614067a3b20002021c23118e201c40218d01099e019c681800101f60a24322863702be2f24116824119c2189c1cf82170a12232a021c0671a06010c000407180ce340c0008071008708b46a0804303b901c607d8d0109ce31c42678c3900ce340c1148cdf007a062c355866b0a261aa487980e1000213840b192c517922aa4604804918da20cc532895102f635f2033cc71187200f400080fb09a6019c68081a903161abc3b3807119f24bec66f858f031e16c41e583d719f5063e07d8c7100ce34040d48c3909a6191431b818f079633ec1208bc9073e14241768217055e124467a418f987203ec63880671a0206a40388cf925f6337c070810189a64b92038c0fb18e2019c68081a9187200f40c586b10d2a1aa439180010b1a0f141f18323220a17dc201843f0242141c67d406798e230e4269823100ce337c97d8cf901c601c2033cc71187208c426980e100ce33e4038c3c525c9019e07d8bc90092) (ReplayFast.packedGroup 6 0x37fc8168f5b04fe1ac433d8033047a356480d40059dee37fc018802f008e1a4c7ad8049205e03d40708fff000a40b41f6804b07a61bc480d400580be00bc6ff8031008e1a4c07a80e11ffe036c0028051076601841fe802880c316940c1809309e6089c14282250e0e072c2054051805e0f44815812f00a1017e6ff8031008e1a4c02480f501c23ffc817802f00be0fc41d983d309ae0fb202fcf5b1bfe406c025902d09b640441118fd480a3089c803404b85ca018a024c0470d2637fc01880f501c208a47ff40478df61abc0178dff1eb6011c81783d50b320124270827f205a350429085c1002646d408f8970809337fc808829706aa017c81640479eb61bec3578dff006200bc221823d0126030480880d50406088a017c047005e40bc1f083b907da011c017902f07c2012a017c02f1eb6012477b8443047a03040494049805e011c1dc83ed1eb6404410e8137012500be35886fd0b523d6c01780490097012c77b404989a637fc01986af0ece1ac434a86a90e4640a42c6804707720f7477b8cb3205500be02383b91bfe40b411e829720220f740174047a05237fc023902f0b1a3d6c01984d31dee038c1e280490d521ac435787230d2a1d9c19180f7124a100c090843f0bee11bc81540499dee3d6c023902f088608f404980c10095011e02390291dee0f0c071901109c2468c15c902d00a23d6c11e84e8808f012404980470479012677b902901c637fc01880f50d221a4c33a86af009240b413f8f5a8093468c04d80491bfd017e04d8222805f00bc81540519d0a04ac11690068097135c02591a50445012e81490111eb60f0c3bf91850125012611191112035011e27991b4807f030c9bd403d83760bfa01bc03707ba0f4c1f080090aba0654926834d016a00fc01c815d21f24af46038143005a002428082b523b603ac01e82cb02ce011c024836705c606447e3404992fa25e44b4925d1271011e02d836f00c100fe01b8009169e15740a94035806a0f74079403587ba002401a8241006e0ffc0568167008e04242a1803d83fa0dac0764037848206aa01ac3dd07a6002401b8039006a00f47db837a807b1b9c210403984ae1084212815d224211e201bc00907fe00dc26f80ad21e218845a7403787fe00d621680b8805f40a48178f5b007a3bda00ace3d01a6430a008c187027e2a42007c99f152e1134540400b85ca0b8c79a4009980e2fec106821909be4764878800f001200d4005801503a2004401781810072161c3318037033d00e66528dd8806f00b40b340118432137c8ec90f1001e00d4005801501620b2c12e820d002200b401b91270aba16241a883fb024e075c6ec85dd021e254c052894c806f08340cd8cb10b11002e26f90f1001e00d400580158c26182c0eb819907ea06942ae85948017137c878800f006a083405882a7001600440168015024e0b4c0f68ae5224e0d4436b8037257a1ae40e085ad13762a5c0b6808a806f06a413880fc802b137c878800f0016004400a91d9041a08641fc8037096a0b240cd8158806f0b54150855d02c607a485e80fc80230b142a382d707ea05ea005c4df21e2003c01a81d10302002c8ec80b1002200be16282d707f21992008c62f005a161c331810d039e004418f8e6480230dac10d400b8432002c06c80350012137c87890d3041a00440e883cf01c60a7401b804d025a00e40c586a90d620c64342802f1fba017c7d6402f805e0c7c0348ff70dae3fc201ccfd720763fec02484a6806f0f3c6d48ecf1d1a39fc73e804903b6012a005c0350012137c8ec83b9041a002c01e8ae5002307440ba400b801200dc1068035002239642028d9509a6434c8ec83b91ca6014418886a91cb61c04391819b07360ca400583010a52074472840119cc2365426f90f100220bd42978309030a0bb40e88e53234e086a01bc0350012137c878801123b20ee401b80390dae14bc1858403007e0c7c77b403f98ee0c7c354872300da089c7804039801200d401b821909be43c4026858d23b20ee418c8ef518ee1aa435890f30e461a140e88eef00d217f40178ee7087a049c1f38398806f083401b83191e5900de36b831f1e6900d600484df21e2004486991d9077208340588219006e00e401a803f09a60b042fc87790ef60f8c359822b1b2a06d4730403f81b2093407180f70d261abc964803f019e0634201849f0e6900fe6d481b51d9d00d610c820d001202c401b803923b20ee401a80e3007e3a6c8338e15025a133c0da8bc4807f0ee4106803d21ce235a01cc03f0072399c18c85e10dae3d8a01fce75063e0c647c786d71f0d00e686980391dba393c265831f0632068436b8ed480731de42658e73063e0c647c686d71f0900de14e84df21e2004486991d907720b2c01b8e711ece3b6c7cc8f9713a2038c2c684cb0d1e1c8c1d1839d08060f9c24f81271f063d3c03582fb02f100de01b80350bde41940718100806f00dc06c90cf1d9a038c01f4037a1a6134c01b80e306561b443498ecb0d5e09fa01bc14921a63cfc0da83e30bee09040e485d2801302c40048f390432432c7c891d90772137c87882cb041a43240da84cb022a08ea004d1d907720834058821900723b2472e8e6f1d8e368c265827f036a1ac435786ab0d2a1d9c33581a71d7a0bb408d8e970bf204bc01b8bc50946002428a837126a5)) (q (ReplayFast.packedGroup 6 0x2b941fd800f01120eea008c54318c6476410c8bfb07a608f40d781b3007233043c880111e6500663318197092e162410d8bfb07fa4d3463140018482007c000801d0a86008400c802b000a1624056855b07fa0ffc168805d0a31000600e82410a02161409c85831566000400280ad092e0ff41ff8bfb044600a40af401d8a82157400e85010b0a011c09c85831566056c000800500ea104c20c8497004d0076120801f0039006600e802b233a00648ec85790026378200cc01d0056150c00c80210066125c0184033a33a079401d803311ae186420b818e80770884213811d0be61c941fe91fa806727d406e401d8aba00ec331801c8057198c01840278066436200ec241000a059c57283bf0039006612081d1003218cc3318587000a02b40b391a715ca32941a6815d031d006600c855d007500660ea803b0b02006400280ad092e2fec10740218a7a00840d38025048200140b380ad15662b94196805309fa438c01540218a7a009401381a7000a02b410580750042077c02440278a8214f42a180250482000c1fd85c304ce092c00f8005015a082c01380bd081e01d2024d2ed03aa0512010c15d247d00760ce804f0041005e2c2855f0a8600b409b81f124f243f405681d3038a0014049871d0145000626e8219002e0a6c0248585236a46140008ab30b2e08a411683b9044600740e184310412049406e4049853600b400b8219206e405c18d801f0009005e10c8017005a007c30a84dd0502086400b8079005a00141ef8efd017a449c4fa815e808f13bc8c64035806a01fc01ec035007a0094007403d808e00d401e8010808f009401ac047006a1b2c4d78453150d011e01a83ff022d00d601a80470096113c54082410b7e033201ac2410096113c2a18049129629ac52e8a83006a00da024c04b089e10f402885bf009101461ff8a7e8097011c4da842b0cc2069c24b404984f204a2023c44108921214120893102e200dc32a8543136e26ac0aa91eb0e9a15341fd876d135a26ac498834b136e0e3c958817d134500be03f8a67005e05c41b781930e961b6c3c1802f147a00dc2e38123014e29742d483fb045e455452f402f804a2984120802512da00bc1b58b08805f00bc12080250096001402a8047165625b4584850f00b638fc0248c07241604dc04a404b804a2cac120896d1612023c287805b00930094595807f1f560904023808312da09dc56c8fc50f0e1ba434582f105e6032415d8b1b00aa0cbc063402f804a09044b68b29081a0dc4017404784ee00940238b2b14c20524120896d07be0f44584813b00b6143c9908236808f00940a08113164e2c6c03f8b2d008e16a456c8b2b0b8e3eac98987810eee4822023c02500fe2cb458d8a6102762cac25a84ad0b5e0094595824112da2c2428f805b0a1e3932019c03307c900f613b832e806f00f402f804914ca00f454c865b00962a5402880a1137205ac03182910de6011c2158333006d011e031804b152a014405089b9008e29d40308a85089e0aa48ec904c80c7012c54a8051014226e43308047007a148453a8a651062097c52a85e900c6187429f85450b6e16fc5d18285150a0a0c2278fd080c701440258a95014226e4532825f14aa05ac53a804908561184542824112a207dc03192b90d0d018e0258a951a76032c51b809f038a29ec248869c808f00f40258a9504f2011a030c04b07fe2a52028c03d00962a54023c025008d012601e8a9914ea0ddc01b403d80962a5401e8025137100f601689510a862a6c028855f007a012c54a83ff009100f68f681f3007a2952028c543153600b409081f714ca09943288951146e36141b58a748097018c54c836d009626e40288a9b00c203bc52a4063809626e40308a55020a014454d82630c9e00b48d7895080c3018451b80511536012c4dc824112a20274068928e80c3014454d804b137207145328047005a25448d38a7b06c61892028c04b090a150c54c805104e60904299896f14ca018466b814f0f4d01862a182411532254402580771371014652a8a65009626e42a18a9904be0db422491b6809700dc532806100fe2a6c0258a3700a20da2025ca6502e601840258a9900fe2a6c2a782fc80c3012c02fc24112dd0146418825d131a01c46b7821f0166024438e404b805a254403f8a9b06de12145328165042a09744c680d100e207142af849d043e025c0f14049809226e453a802d12a202dc53d835f02ba2a142a186cb153607dc91887150e26299435087970ca20994156860114aa1774563404994ea00b44a880b714f60d7c542807f14ca2a6c8ec844d004a2a54047823f142e295466c8468808f2a6c4dc8241153229942928950806f09044a8403586ee0202019c351006e02b2005c00b1e3d00c60568004805f0e3c00240299bea08cc5aa402786a202e45a789748043329427b834c80270d4401a4005805e00a40628005202200bc1dc80290026008481783cd1ded00868da80f112e2047c2904013805e008400283b9005200cc009802707563bdc937894f202241141e6902f03460392010c02f000a0ee4014803100260084200852124de00940168663092e468c04c8d0f041d00c600283b9005e00c4014403387e24b8c00d8031a642458a014c0051dee00a4018902f079a00248084031877200bc2cc808d002615ec98b90448053) (ReplayFast.packedGroup 5 0x180010535000e000824100dd00060d38001000e1482000c02d0002000c893800523b2002c10d805506ce08f401a80090021002e92683fb02ad00160018001000a2b941df8ca501550016001855d0b12192489380010a7a150c12b802d02ce00d40058c63001a19c412e800f000a004c29a81e509a208bc252834100f9004e94b81d3252100466318bfb0029001612e816700e6104401e8647000a3f4c0b8821b023207342468083180e1d243a9870f0dea37bc01782e7064e0c9409e81471471003e120801f077e000a006c035065209040068a9714c2253402a816f016e47b406b400d806a09048db894514ce05c48ee85e314960034138802e801b193c01a894502e212343a4870f0d3647742ef8dab103226a42c591af029a021c8a6832501be016402b800c8017086c53b8a5914e202dc8f684ff0295001e001855d000209042c284d7027204dc2c18ab302b6002c93c80750436104c04a8497006a010a001c241000e161426b8139026e160c55993210bba150c0058003015a009424b83fd07fe02142158233001e02540f7815e801f058412380fb06d605fc49840038002001c005854326422acc2c2813702724de40238003177e024c01a80a9001e00941fe81e5046617cc20b802500e6090407c81d503a214dc02281f101fe0224073400f8c5a4362001c001000e002c2a193211566161409b926f02724de4280824100060fec1ff8093006a00dc0548fab01ca1b64007801700aa18ac3a58783026a3f1415e400f812609740ea81d1098e179425081e104923fb401f80bf01764dc4759400b8b0a04dc8d186d5002602a40498034800f00040d38019015a15b4005821b0abe1e548ce8007043602bc0ec823d0266004425081e100ca003c72d4011843604c411e821b03aa48ac295905d20963d940209052801f04cc0b484a104a2042c03282491fd23ab2003c00104361e5412b8241180e137c8ec90f1001208645fd83d3047a05dc1dc800f01d2001c86281b90219001e03386bd1cda10dc003400f9dae3c7c79a81071b71002e00081a7003202b400784010022301c26f90f1001208641e981ff035e06cc660804d0f22002a008c001034e00640568c631fd22b9400880350ce1004600781a70002318c169801b05a212d47f48ae50422008c0ab82bb00220064200865f015a090421583df00aa00dc31587470e2e266c852825d045e089408884d0801f004432f8001034e0064056825707f6170c6318fe907e2003c35b86bf00f60542007cae5001e19c2008c001034e006405682410b1246742ad854300223fa400482d10206))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28382 : (runProg 6 (evenMask 217) (s28382,get4 s28382 0) p28382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h38 h76 h82 h86 h88 h90 h92 h100 h102 h108 h118
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u92 (R u76 Z601 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z607 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z610 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z611 76) 92) 108)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u84 := (R u92 (R u90 (R u76 Z1434 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28382 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4174,(R Z7512 u88 88),(R u1 Z3 1)⟩,⟨Z1191,(R (R Z5155 u100 100) u124 124),Z1191,Z1191⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),(R Z6034 u82 82),(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨(R Z3201 u54 54),(R (R Z6802 u68 68) u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4460 u91 91),Z7750,(R u65 Z239 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5294 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6200 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3375,(R Z6949 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z618,Z4676,Z618,Z618⟩,⟨Z1897,Z5704,Z1897,Z1897⟩,⟨Z2647,(R Z6390 u88 88),Z2647,Z2647⟩,⟨Z3642,(R Z7100 u74 74),Z3642,Z3642⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4879,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2066,Z5853,Z2066,Z2066⟩,⟨(R u118 Z2888 118),Z6662,(R u118 Z2888 118),(R u118 Z2888 118)⟩,⟨Z3859,(R Z7266 u82 82),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4224 u84 84),(R Z7539 u88 88),(R u65 Z28 65)⟩,⟨(R u90 Z1268 90),Z5186,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2342,Z6088,Z2342,Z2342⟩,⟨(R u63 Z3234 63),(R Z6845 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4508 u124 124),Z7781,(R u15 Z314 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5443 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),(R Z6232 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3458,Z6994,Z3458,Z3458⟩⟩,⟨⟨Z671,Z4718,Z671,Z671⟩,⟨(R u38 Z1942 38),(R Z5738 u96 96),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),Z6518,(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩,⟨Z3696,(R Z7141 u74 74),Z3696,Z3696⟩⟩,⟨⟨(R Z966 u84 84),Z4902,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2109,(R Z5887 u82 82),Z2109,Z2109⟩,⟨(R u113 Z2955 113),(R Z6724 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3882,(R Z7310 u88 88),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4324,Z7590,(R u1 Z45 1)⟩,⟨Z1456,(R (R Z5239 u84 84) u91 91),Z1456,Z1456⟩,⟨(R u38 Z2359 38),(R Z6126 u74 74),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3259 127),(R Z6868 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z370,(R (R Z4546 u96 96) u124 124),Z7822,Z370⟩,⟨Z1785,(R Z5472 u100 100),Z1785,Z1785⟩,⟨(R u113 Z2537 113),Z6282,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3522,Z7019,Z3522,Z3522⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z4769 u84 84),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z2016,(R Z5769 u100 100),Z2016,Z2016⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6558,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,⟨Z3739,(R Z7169 u74 74),Z3739,Z3739⟩⟩,⟨⟨(R Z1046 u22 22),(R Z5091 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2144,(R (R Z5964 u68 68) u82 82),Z2144,Z2144⟩,⟨(R Z3012 u124 124),(R (R Z6747 u68 68) u74 74),(R Z3012 u124 124),(R Z3012 u124 124)⟩,⟨(R Z4006 u96 96),Z7358,(R Z4006 u96 96),(R Z4006 u96 96)⟩⟩⟩,⟨⟨⟨Z164,Z4360,Z7722,Z164⟩,⟨Z1504,(R (R Z5264 u84 84) u96 96),Z1504,Z1504⟩,⟨Z2386,(R Z6158 u74 74),Z2386,Z2386⟩,⟨(R u127 Z3293 127),(R Z6898 u74 74),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4624,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1824,(R (R Z5613 u91 91) u100 100),Z1824,Z1824⟩,⟨(R u113 Z2575 113),(R Z6358 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3589,(R (R Z7054 u74 74) u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z750 79),Z4812,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2038,(R Z5787 u100 100),Z2038,Z2038⟩,⟨(R u127 Z2846 127),Z6602,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3794,(R (R Z7214 u82 82) u88 88),Z3794,Z3794⟩⟩,⟨⟨Z1136,Z5132,Z1136,Z1136⟩,⟨(R u108 Z2176 108),(R Z6004 u68 68),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3127 63),(R Z6771 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4124 u84 84),Z7437,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4184 u124 124),(R Z7518 u88 88),(R u1 Z9 1)⟩,⟨Z1201,Z5169,Z1201,Z1201⟩,⟨Z2316,(R Z6046 u88 88),Z2316,Z2316⟩,⟨(R u118 Z3211 118),(R Z6814 u68 68),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u38 Z260 38),(R Z4472 u96 96),Z7756,(R u38 Z260 38)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5299 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2476 u44 44),(R Z6206 u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3395,(R Z6955 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z631 15),(R Z4688 u124 124),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1920 u102 102),(R (R Z5713 u96 96) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2664,Z6411,Z2664,Z2664⟩,⟨Z3665,(R Z7121 u74 74),Z3665,Z3665⟩⟩,⟨⟨(R Z887 u22 22),Z4886,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5857,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z2910 u88 88),Z6671,(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3864,(R Z7272 u82 82),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4238 u84 84),(R Z7546 u88 88),(R u65 Z32 65)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z5210 u84 84),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2347,Z6098,Z2347,Z2347⟩,⟨(R u63 Z3241 63),(R Z6850 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4516 u96 96) u100 100),Z7795,(R u79 Z331 79)⟩,⟨(R u38 Z1723 38),(R Z5452 u124 124),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2525 113),Z6244,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3488,Z7000,Z3488,Z3488⟩⟩,⟨⟨Z683,Z4726,Z683,Z683⟩,⟨Z1977,(R Z5747 u96 96),Z1977,Z1977⟩,⟨(R u49 Z2719 49),Z6535,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3704,(R Z7146 u74 74),Z3704,Z3704⟩⟩,⟨⟨Z974,(R (R Z5062 u84 84) u96 96),Z974,Z974⟩,⟨Z2121,Z5911,Z2121,Z2121⟩,⟨Z2965,(R Z6730 u68 68),Z2965,Z2965⟩,⟨Z3915,(R Z7316 u88 88),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4332 u100 100),Z7689,(R u1 Z91 1)⟩,⟨Z1471,(R (R Z5246 u84 84) u91 91),Z1471,Z1471⟩,⟨(R u38 Z2363 38),(R Z6134 u74 74),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3264,(R Z6878 u68 68),Z3264,Z3264⟩⟩,⟨⟨Z376,(R Z4560 u100 100),Z7837,Z376⟩,⟨Z1808,Z5505,Z1808,Z1808⟩,⟨Z2541,(R Z6294 u88 88),Z2541,Z2541⟩,⟨Z3542,Z7026,Z3542,Z3542⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z4776 u84 84),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z2025,(R Z5773 u100 100),Z2025,Z2025⟩,⟨Z2806,Z6567,Z2806,Z2806⟩,⟨Z3759,(R Z7178 u82 82),Z3759,Z3759⟩⟩,⟨⟨(R u86 Z1057 86),Z5096,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2154,(R (R Z5974 u68 68) u88 88),Z2154,Z2154⟩,⟨(R u63 Z3037 63),(R (R Z6754 u68 68) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4020,Z7367,Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4368,Z7733,(R u1 Z200 1)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5269 u84 84) u100 100),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2395 u102 102),(R Z6168 u74 74),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3318,(R Z6907 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z450 65),Z4636,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1831,(R Z5649 u91 91),Z1831,Z1831⟩,⟨(R u49 Z2606 49),(R Z6364 u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3613,(R Z7062 u74 74),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4849 u96 96) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z2042 38),Z5824,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z2852 127),Z6616,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3826,(R Z7245 u82 82),Z3826,Z3826⟩⟩,⟨⟨Z1154,(R Z5141 u96 96),Z1154,Z1154⟩,⟨(R Z2210 u44 44),(R Z6014 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3154 127),(R Z6778 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z4142,Z7450,Z4142,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4196 u84 84),(R Z7524 u88 88),(R u65 Z20 65)⟩,⟨(R Z1208 u22 22),Z5175,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2327,Z6063,Z2327,Z2327⟩,⟨(R u118 Z3217 118),(R Z6835 u68 68),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u86 Z281 86),Z4484,Z7767,(R u86 Z281 86)⟩,⟨Z1630,(R Z5306 u84 84),Z1630,Z1630⟩,⟨(R u108 Z2491 108),(R Z6212 u82 82),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3413,Z6982,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z647 79),Z4698,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u38 Z1926 38),(R Z5725 u96 96),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2668,Z6434,Z2668,Z2668⟩,⟨Z3674,(R Z7128 u74 74),Z3674,Z3674⟩⟩,⟨⟨Z922,(R Z4892 u124 124),Z922,Z922⟩,⟨Z2083,Z5861,Z2083,Z2083⟩,⟨(R u49 Z2929 49),Z6706,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3874,(R Z7279 u82 82),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4246 u84 84) u124 124),(R Z7553 u88 88),(R u1 Z37 1)⟩,⟨Z1355,(R Z5216 u84 84),Z1355,Z1355⟩,⟨Z2351,(R Z6106 u74 74),Z2351,Z2351⟩,⟨(R u127 Z3249 127),(R Z6856 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4528 u96 96),Z7802,(R u79 Z341 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5460 u96 96),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2529 113),Z6256,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3495,Z7008,Z3495,Z3495⟩⟩,⟨⟨Z691,(R Z4751 u84 84),Z691,Z691⟩,⟨Z2001,(R Z5751 u96 96),Z2001,Z2001⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6540,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3718,(R Z7152 u74 74),Z3718,Z3718⟩⟩,⟨⟨Z982,(R Z5067 u84 84),Z982,Z982⟩,⟨Z2131,Z5943,Z2131,Z2131⟩,⟨(R Z2989 u26 26),(R (R Z6737 u68 68) u74 74),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3980,Z7345,Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4344,Z7696,(R u65 Z127 65)⟩,⟨Z1492,(R Z5254 u84 84),Z1492,Z1492⟩,⟨Z2367,(R Z6140 u74 74),Z2367,Z2367⟩,⟨(R u63 Z3268 63),(R Z6886 u74 74),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z383,(R Z4572 u100 100),Z383,Z383⟩,⟨(R Z1812 u100 100),(R Z5591 u91 91),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2549 49),Z6311,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3557,(R (R Z7042 u74 74) u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4782 u84 84) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2030,(R Z5778 u100 100),Z2030,Z2030⟩,⟨(R u63 Z2820 63),Z6580,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3763,(R Z7185 u82 82),Z3763,Z3763⟩⟩,⟨⟨(R u118 (R u86 Z1111 86) 118),(R Z5115 u91 91),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R u108 Z2163 108),(R Z5991 u68 68),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3073,(R (R Z6758 u68 68) u82 82),Z3073,Z3073⟩,⟨Z4034,Z7380,Z4034,Z4034⟩⟩⟩,⟨⟨⟨Z218,(R Z4440 u91 91),Z7738,Z218⟩,⟨(R u86 Z1534 86),(R (R Z5273 u84 84) u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2400 u102 102),(R (R Z6178 u82 82) u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3327,(R Z6913 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R Z481 u12 12),Z4648,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1843 u44 44),(R Z5669 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2623 113),(R Z6371 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3617,(R (R Z7084 u74 74) u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4857 u96 96) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z2046 38),Z5828,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2878,Z6627,Z2878,Z2878⟩,⟨Z3831,(R Z7250 u82 82),Z3831,Z3831⟩⟩,⟨⟨(R Z1177 u88 88),(R (R Z5146 u96 96) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2217 108),(R Z6019 u68 68),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3165 127),(R Z6789 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨(R Z4152 u100 100),Z7467,(R Z4152 u100 100),(R Z4152 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4209 u84 84) u96 96),(R Z7530 u88 88),(R u65 Z24 65)⟩,⟨(R Z1256 u26 26),Z5179,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2338,Z6078,Z2338,Z2338⟩,⟨Z3222,(R Z6840 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R Z295 u102 102),Z4498,Z7775,(R Z295 u102 102)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5310 u84 84) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2509 49),(R Z6222 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3451,Z6988,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z658 79),Z4708,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u38 Z1933 38),(R Z5733 u96 96),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6498,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3682,(R Z7134 u74 74),Z3682,Z3682⟩⟩,⟨⟨Z939,Z4898,Z939,Z939⟩,⟨Z2104,(R Z5866 u124 124),Z2104,Z2104⟩,⟨(R u113 Z2946 113),(R (R Z6717 u68 68) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3878,(R Z7289 u82 82),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4252 u84 84),(R Z7563 u88 88),(R u1 Z41 1)⟩,⟨(R Z1364 u28 28),(R Z5221 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2355,(R (R Z6114 u74 74) u88 88),Z2355,Z2355⟩,⟨(R u127 Z3253 127),(R Z6862 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z353,(R Z4538 u96 96),Z7812,Z353⟩,⟨(R Z1763 u102 102),(R Z5466 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2533 113),Z6272,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3510,Z7013,Z3510,Z3510⟩⟩,⟨⟨Z695,(R Z4758 u100 100),Z695,Z695⟩,⟨Z2007,(R Z5765 u100 100),Z2007,Z2007⟩,⟨(R u113 Z2745 113),Z6548,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3724,(R Z7159 u74 74),Z3724,Z3724⟩⟩,⟨⟨(R Z992 u28 28),(R (R Z5071 u84 84) u124 124),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2136,(R (R Z5958 u68 68) u74 74),Z2136,Z2136⟩,⟨(R u90 Z3001 90),(R (R Z6741 u68 68) u74 74),(R u90 Z3001 90),(R u90 Z3001 90)⟩,⟨Z3992,Z7352,Z3992,Z3992⟩⟩⟩,⟨⟨⟨Z154,Z4352,Z7705,Z154⟩,⟨Z1497,(R (R (R Z5258 u84 84) u96 96) u100 100),Z1497,Z1497⟩,⟨Z2378,(R Z6147 u74 74),Z2378,Z2378⟩,⟨(R u63 Z3272 63),(R Z6893 u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),(R Z4580 u100 100),(R (R (R Z405 u68 68) u80 80) u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨Z1817,(R (R Z5604 u91 91) u96 96),Z1817,Z1817⟩,⟨(R u113 Z2569 113),Z6334,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3572,(R (R Z7047 u74 74) u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z737 15),Z4806,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z2034 38),(R Z5783 u100 100),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z2834 127),Z6590,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3771,(R (R Z7207 u82 82) u88 88),Z3771,Z3771⟩⟩,⟨⟨Z1129,(R Z5123 u91 91),Z1129,Z1129⟩,⟨Z2168,(R Z5998 u68 68),Z2168,Z2168⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z6765 u68 68) u88 88),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,⟨(R Z4044 u124 124),(R Z7400 u88 88),(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4452 u91 91),Z7744,(R u65 Z227 65)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5288 u84 84),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6194 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3355,Z6922,Z3355,Z3355⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4660,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u38 Z1875 38),Z5693,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2634 113),(R Z6378 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3632,(R (R Z7089 u74 74) u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4864 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2050,Z5839,Z2050,Z2050⟩,⟨(R Z2883 u54 54),Z6644,(R Z2883 u54 54),(R Z2883 u54 54)⟩,⟨Z3848,(R Z7256 u82 82),Z3848,Z3848⟩⟩,⟨⟨Z1187,(R Z5151 u100 100),Z1187,Z1187⟩,⟨(R u108 Z2269 108),(R Z6028 u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3196,(R (R Z6796 u68 68) u88 88),Z3196,Z3196⟩,⟨Z4166,Z7485,Z4166,Z4166⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4176,(R Z7513 u88 88),(R u1 Z4 1)⟩,⟨Z1192,(R Z5156 u100 100),Z1192,Z1192⟩,⟨Z2295,(R Z6035 u82 82),Z2295,Z2295⟩,⟨(R Z3203 u54 54),(R (R Z6803 u68 68) u88 88),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z247,(R Z4466 u91 91),Z7751,Z247⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5295 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6202 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3376,(R Z6951 u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z620 15),Z4678,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1911,(R (R Z5709 u96 96) u100 100),Z1911,Z1911⟩,⟨Z2655,(R Z6398 u88 88),Z2655,Z2655⟩,⟨Z3654,(R Z7118 u74 74),Z3654,Z3654⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4883,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2076,Z5854,Z2076,Z2076⟩,⟨(R u118 Z2896 118),Z6663,(R u118 Z2896 118),(R u118 Z2896 118)⟩,⟨Z3860,(R Z7268 u82 82),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4232 u84 84),(R Z7540 u88 88),(R u65 Z29 65)⟩,⟨(R u90 Z1271 90),Z5187,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2343,Z6090,Z2343,Z2343⟩,⟨(R u63 Z3235 63),(R Z6847 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4510,Z7783,(R u15 Z317 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5444 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),Z6234,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3460,Z6995,Z3460,Z3460⟩⟩,⟨⟨Z676,Z4720,Z676,Z676⟩,⟨(R (R u38 Z1945 38) u54 54),(R Z5739 u96 96),(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),Z6519,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩,⟨Z3697,(R Z7142 u74 74),Z3697,Z3697⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z5058 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2110,Z5891,Z2110,Z2110⟩,⟨(R u113 Z2956 113),(R Z6725 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3884,(R Z7311 u88 88),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4326 u96 96),Z7593,(R u65 Z68 65)⟩,⟨Z1464,(R (R Z5241 u84 84) u91 91),Z1464,Z1464⟩,⟨Z2360,(R Z6130 u74 74),Z2360,Z2360⟩,⟨(R u127 Z3260 127),(R Z6870 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z372,(R (R Z4548 u96 96) u124 124),Z7827,Z372⟩,⟨Z1786,Z5491,Z1786,Z1786⟩,⟨(R u113 Z2538 113),Z6283,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3524,Z7021,Z3524,Z3524⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z4772 u84 84),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z2019,(R Z5770 u100 100),Z2019,Z2019⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6559,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,⟨Z3741,(R Z7171 u74 74),Z3741,Z3741⟩⟩,⟨⟨(R Z1048 u22 22),(R Z5092 u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2145,(R Z5966 u68 68),Z2145,Z2145⟩,⟨Z3018,(R (R Z6748 u68 68) u82 82),Z3018,Z3018⟩,⟨(R Z4008 u96 96),Z7359,(R Z4008 u96 96),(R Z4008 u96 96)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4362 u124 124),Z7727,(R Z165 u12 12)⟩,⟨Z1510,(R (R Z5265 u84 84) u96 96),Z1510,Z1510⟩,⟨Z2387,(R Z6160 u74 74),Z2387,Z2387⟩,⟨(R u127 Z3298 127),(R Z6900 u74 74),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4628,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1825,(R Z5628 u91 91),Z1825,Z1825⟩,⟨Z2594,(R Z6359 u88 88),Z2594,Z2594⟩,⟨Z3595,(R Z7057 u74 74),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z754 79),(R Z4834 u91 91),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2039,Z5817,Z2039,Z2039⟩,⟨(R u127 Z2847 127),Z6604,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3799,(R Z7240 u82 82),Z3799,Z3799⟩⟩,⟨⟨Z1141,Z5134,Z1141,Z1141⟩,⟨Z2179,(R Z6006 u68 68),Z2179,Z2179⟩,⟨(R u63 Z3128 63),(R Z6772 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z4130,Z7444,Z4130,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4186,(R Z7519 u88 88),(R u1 Z12 1)⟩,⟨Z1202,Z5171,Z1202,Z1202⟩,⟨Z2318,Z6050,Z2318,Z2318⟩,⟨(R u118 Z3212 118),(R Z6829 u68 68),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4474 u100 100),Z7758,(R u38 Z262 38)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5302 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2477 u44 44),(R Z6208 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3397,(R Z6956 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z634 15),Z4692,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1922 u102 102),(R (R Z5714 u96 96) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2665,Z6416,Z2665,Z2665⟩,⟨Z3670,(R Z7124 u74 74),Z3670,Z3670⟩⟩,⟨⟨(R Z888 u26 26),Z4888,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2080 u102 102),(R Z5858 u124 124),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2912,Z6691,Z2912,Z2912⟩,⟨Z3866,(R Z7274 u82 82),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4240 u84 84),(R Z7548 u88 88),(R u65 Z34 65)⟩,⟨(R u90 Z1321 90),(R (R Z5211 u84 84) u96 96),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2348,Z6099,Z2348,Z2348⟩,⟨(R u63 Z3242 63),(R Z6852 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4522 u96 96),Z7797,(R u79 Z334 79)⟩,⟨(R u38 Z1724 38),Z5453,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u113 Z2526 113),Z6250,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3489,Z7001,Z3489,Z3489⟩⟩,⟨⟨Z688,Z4728,Z688,Z688⟩,⟨Z1978,(R (R Z5748 u96 96) u124 124),Z1978,Z1978⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6536,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3706,(R Z7148 u74 74),Z3706,Z3706⟩⟩,⟨⟨Z976,(R (R Z5063 u84 84) u100 100),Z976,Z976⟩,⟨Z2125,Z5915,Z2125,Z2125⟩,⟨Z2971,(R (R (R Z6731 u68 68) u74 74) u82 82),Z2971,Z2971⟩,⟨Z3927,(R Z7317 u88 88),Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4338,Z7690,(R u1 Z92 1)⟩,⟨Z1480,(R (R Z5247 u84 84) u96 96),Z1480,Z1480⟩,⟨Z2364,(R Z6136 u74 74),Z2364,Z2364⟩,⟨(R u63 Z3265 63),(R Z6880 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z377,(R Z4562 u100 100),Z7839,Z377⟩,⟨Z1809,(R Z5506 u124 124),Z1809,Z1809⟩,⟨(R u49 Z2543 49),Z6298,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3547,Z7031,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z726 15),(R Z4777 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2027,(R Z5774 u100 100),Z2027,Z2027⟩,⟨(R u63 Z2811 63),Z6568,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3760,(R Z7181 u82 82),Z3760,Z3760⟩⟩,⟨⟨Z1064,Z5098,Z1064,Z1064⟩,⟨Z2155,(R Z5978 u68 68),Z2155,Z2155⟩,⟨(R u127 Z3056 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4024,Z7370,Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4422 u91 91),Z7734,(R u1 Z201 1)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5270 u84 84) u100 100),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R Z2396 u102 102),(R Z6170 u82 82),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3320,(R Z6909 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z452 65),Z4638,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1834,(R (R Z5653 u96 96) u100 100),Z1834,Z1834⟩,⟨(R u49 Z2610 49),(R Z6366 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3614,(R Z7067 u74 74),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z761 15),(R Z4852 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z2043 38),Z5825,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2855,Z6618,Z2855,Z2855⟩,⟨Z3828,(R Z7247 u82 82),Z3828,Z3828⟩⟩,⟨⟨Z1167,(R Z5142 u96 96),Z1167,Z1167⟩,⟨(R Z2211 u44 44),(R Z6015 u68 68),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3162 127),(R Z6783 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨(R Z4146 u96 96),Z7452,(R Z4146 u96 96),(R Z4146 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4202 u84 84) u91 91),(R Z7525 u88 88),(R u65 Z21 65)⟩,⟨Z1235,(R Z5176 u124 124),Z1235,Z1235⟩,⟨Z2329,Z6064,Z2329,Z2329⟩,⟨(R u118 Z3218 118),(R Z6836 u68 68),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u86 Z285 86),Z4488,Z7769,(R u86 Z285 86)⟩,⟨(R Z1631 u28 28),(R Z5307 u84 84),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u108 Z2492 108),(R Z6218 u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3417,Z6984,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z648 79),Z4700,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u38 Z1928 38),(R Z5726 u96 96),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2669,Z6440,Z2669,Z2669⟩,⟨Z3675,(R Z7130 u74 74),Z3675,Z3675⟩⟩,⟨⟨Z926,Z4893,Z926,Z926⟩,⟨Z2084,Z5863,Z2084,Z2084⟩,⟨(R u49 Z2932 49),Z6708,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3875,(R Z7280 u82 82),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4247 u84 84) u124 124),(R Z7554 u88 88),(R u1 Z38 1)⟩,⟨Z1356,(R Z5218 u84 84),Z1356,Z1356⟩,⟨Z2352,(R Z6108 u74 74),Z2352,Z2352⟩,⟨(R u127 Z3250 127),(R Z6857 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4532 u96 96),Z7804,(R u79 Z343 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5461 u96 96),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2530 113),Z6258,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3496,Z7009,Z3496,Z3496⟩⟩,⟨⟨Z692,Z4753,Z692,Z692⟩,⟨Z2002,(R Z5761 u100 100),Z2002,Z2002⟩,⟨(R u113 Z2738 113),Z6544,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3719,(R Z7154 u74 74),Z3719,Z3719⟩⟩,⟨⟨Z983,(R Z5068 u84 84),Z983,Z983⟩,⟨Z2133,(R Z5954 u68 68),Z2133,Z2133⟩,⟨(R Z2990 u26 26),(R (R Z6738 u68 68) u74 74),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨(R Z3982 u84 84),Z7346,(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4346,Z7698,(R u65 Z130 65)⟩,⟨Z1494,(R Z5255 u84 84),Z1494,Z1494⟩,⟨(R u38 Z2368 38),(R Z6142 u74 74),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3269 63),(R (R Z6887 u74 74) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R Z4574 u100 100),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨(R Z1813 u100 100),(R (R Z5596 u91 91) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2550 49),Z6312,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3559,(R (R Z7043 u74 74) u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z732 15),(R Z4783 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z2031 38),(R Z5779 u100 100),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u63 Z2821 63),Z6586,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3764,(R Z7191 u82 82),Z3764,Z3764⟩⟩,⟨⟨(R u118 (R u86 Z1112 86) 118),(R (R Z5116 u91 91) u96 96),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u108 Z2164 108),(R Z5992 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3092 u44 44),(R (R Z6760 u68 68) u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨Z4036,Z7387,Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4444 u91 91),Z7740,(R u65 Z221 65)⟩,⟨(R u86 Z1535 86),(R (R Z5274 u84 84) u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2401,(R Z6182 u82 82),Z2401,Z2401⟩,⟨Z3335,(R Z6914 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4652,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R Z1844 u44 44),(R Z5671 u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2624 113),(R Z6372 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3618,(R (R Z7085 u74 74) u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z768 15),(R Z4858 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2047,Z5832,Z2047,Z2047⟩,⟨(R Z2880 u54 54),Z6632,(R Z2880 u54 54),(R Z2880 u54 54)⟩,⟨Z3832,(R Z7251 u82 82),Z3832,Z3832⟩⟩,⟨⟨(R Z1179 u88 88),(R Z5147 u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2218 108),(R Z6025 u68 68),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3166 127),(R Z6790 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨Z4160,Z7470,Z4160,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4210 u84 84) u96 96),(R Z7532 u88 88),(R u65 Z25 65)⟩,⟨(R Z1259 u26 26),Z5180,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2339,Z6079,Z2339,Z2339⟩,⟨(R u118 Z3223 118),(R Z6841 u68 68),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z300,Z4500,Z7776,Z300⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5312 u84 84) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2510 49),(R Z6223 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3452,Z6991,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z659 79),Z4710,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1935 38),(R Z5734 u96 96),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R Z2695 u84 84) u124 124),Z6502,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3683,(R Z7136 u74 74),Z3683,Z3683⟩⟩,⟨⟨Z940,(R Z4899 u124 124),Z940,Z940⟩,⟨Z2105,(R Z5875 u68 68),Z2105,Z2105⟩,⟨(R u113 Z2947 113),(R Z6720 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3879,(R Z7293 u88 88),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4318 u91 91),(R Z7565 u88 88),(R u1 Z42 1)⟩,⟨(R Z1366 u28 28),(R (R Z5235 u84 84) u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u38 Z2356 38),(R (R Z6116 u74 74) u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3254 127),(R Z6863 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z365,(R Z4540 u96 96),Z7814,Z365⟩,⟨Z1765,(R Z5469 u100 100),Z1765,Z1765⟩,⟨(R u113 Z2534 113),Z6278,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3517,Z7015,Z3517,Z3517⟩⟩,⟨⟨Z696,Z4761,Z696,Z696⟩,⟨Z2009,(R (R Z5766 u100 100) u124 124),Z2009,Z2009⟩,⟨(R u118 Z2781 118),Z6554,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3733,(R Z7160 u74 74),Z3733,Z3733⟩⟩,⟨⟨Z1023,(R Z5072 u84 84),Z1023,Z1023⟩,⟨Z2141,(R (R Z5960 u68 68) u74 74),Z2141,Z2141⟩,⟨Z3008,(R (R Z6742 u68 68) u74 74),Z3008,Z3008⟩,⟨(R Z4000 u91 91),Z7354,(R Z4000 u91 91),(R Z4000 u91 91)⟩⟩⟩,⟨⟨⟨Z160,Z4354,Z7712,Z160⟩,⟨Z1499,(R (R Z5260 u84 84) u96 96),Z1499,Z1499⟩,⟨Z2380,(R Z6148 u74 74),Z2380,Z2380⟩,⟨(R u63 Z3273 63),(R Z6894 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z406,(R (R Z4584 u100 100) u124 124),Z406,Z406⟩,⟨Z1819,(R (R Z5607 u91 91) u96 96),Z1819,Z1819⟩,⟨(R u113 Z2570 113),Z6335,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3575,(R (R Z7049 u74 74) u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z741 15),Z4809,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2035,(R (R Z5784 u100 100) u124 124),Z2035,Z2035⟩,⟨(R u127 Z2837 127),Z6591,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3773,(R (R Z7208 u82 82) u88 88),Z3773,Z3773⟩⟩,⟨⟨Z1130,(R Z5127 u96 96),Z1130,Z1130⟩,⟨Z2170,(R Z5999 u68 68),Z2170,Z2170⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6768 u68 68),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,⟨Z4046,(R Z7404 u88 88),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4454 u91 91),Z7745,(R u65 Z233 65)⟩,⟨(R u90 Z1545 90),(R (R Z5290 u84 84) u124 124),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6195 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3357,Z6925,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z525 15),Z4664,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u38 Z1879 38),Z5694,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2635 113),(R Z6386 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3637,(R (R Z7091 u74 74) u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4865 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2055,Z5840,Z2055,Z2055⟩,⟨Z2884,Z6652,Z2884,Z2884⟩,⟨Z3849,(R Z7258 u82 82),Z3849,Z3849⟩⟩,⟨⟨Z1188,(R Z5152 u100 100),Z1188,Z1188⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6030 u74 74),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R Z3198 u54 54),(R (R Z6797 u68 68) u88 88),(R Z3198 u54 54),(R Z3198 u54 54)⟩,⟨Z4168,Z7487,Z4168,Z4168⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4178,(R Z7514 u88 88),(R u1 Z5 1)⟩,⟨Z1199,Z5166,Z1199,Z1199⟩,⟨Z2300,Z6038,Z2300,Z2300⟩,⟨(R u118 Z3208 118),(R (R Z6805 u68 68) u88 88),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4468 u91 91),Z7753,(R u38 Z251 38)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5296 u84 84) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2454,(R Z6203 u82 82),Z2454,Z2454⟩,⟨Z3378,(R Z6952 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z621 15),Z4680,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1918 u102 102),(R (R Z5710 u96 96) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2656,Z6406,Z2656,Z2656⟩,⟨Z3658,(R Z7119 u74 74),Z3658,Z3658⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4884,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5855 u124 124),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u118 Z2897 118),Z6664,(R u118 Z2897 118),(R u118 Z2897 118)⟩,⟨Z3861,(R Z7269 u82 82),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4234 u84 84),(R Z7542 u88 88),(R u65 Z30 65)⟩,⟨(R Z1287 u91 91),Z5189,(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨Z2344,Z6091,Z2344,Z2344⟩,⟨(R u63 Z3238 63),(R Z6848 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4512,Z7784,(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5447,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),(R Z6238 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3464,Z6997,Z3464,Z3464⟩⟩,⟨⟨Z677,(R Z4722 u124 124),Z677,Z677⟩,⟨(R (R u38 Z1948 38) u54 54),(R Z5742 u96 96),(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨Z2700,Z6522,Z2700,Z2700⟩,⟨Z3701,(R Z7144 u74 74),Z3701,Z3701⟩⟩,⟨⟨Z971,(R (R Z5060 u84 84) u91 91),Z971,Z971⟩,⟨Z2115,Z5895,Z2115,Z2115⟩,⟨(R u113 Z2958 113),(R Z6727 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3885,(R Z7312 u88 88),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u82 82),(R Z4328 u96 96),Z7594,(R (R (R Z87 u68 68) u74 74) u82 82)⟩,⟨Z1465,(R (R Z5243 u84 84) u91 91),Z1465,Z1465⟩,⟨Z2361,(R Z6131 u74 74),Z2361,Z2361⟩,⟨(R u127 Z3261 127),(R Z6871 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z374,(R Z4550 u96 96),Z7829,Z374⟩,⟨Z1788,Z5493,Z1788,Z1788⟩,⟨(R u113 Z2539 113),Z6290,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3525,Z7023,Z3525,Z3525⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z4773 u84 84) u96 96),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z2022,(R Z5771 u100 100),Z2022,Z2022⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6560,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,⟨Z3756,(R (R Z7174 u82 82) u88 88),Z3756,Z3756⟩⟩,⟨⟨(R u86 Z1051 86),Z5094,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2146,(R Z5968 u68 68),Z2146,Z2146⟩,⟨(R u63 Z3024 63),(R (R (R Z6750 u68 68) u82 82) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z4012 u100 100),Z7361,(R Z4012 u100 100),(R Z4012 u100 100)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4364 u124 124),Z7729,(R Z167 u12 12)⟩,⟨Z1516,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1516,Z1516⟩,⟨Z2390,(R Z6166 u74 74),Z2390,Z2390⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z6903 u82 82) u88 88),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u1 Z426 1),Z4632,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1828,(R Z5640 u91 91),Z1828,Z1828⟩,⟨(R u49 Z2597 49),(R Z6362 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3596,(R Z7058 u74 74),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z755 79),(R Z4838 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2040,Z5819,Z2040,Z2040⟩,⟨(R u127 Z2849 127),Z6614,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3800,(R Z7241 u82 82),Z3800,Z3800⟩⟩,⟨⟨Z1142,(R (R Z5138 u96 96) u100 100),Z1142,Z1142⟩,⟨(R Z2187 u74 74),(R Z6007 u68 68),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u63 Z3140 63),(R Z6775 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R Z4138 u91 91),Z7446,(R Z4138 u91 91),(R Z4138 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4188,(R Z7522 u88 88),(R u1 Z18 1)⟩,⟨(R Z1203 u22 22),Z5173,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2319,Z6058,Z2319,Z2319⟩,⟨(R u118 Z3214 118),(R Z6830 u68 68),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4476 u100 100),Z7763,(R Z268 u22 22)⟩,⟨(R Z1628 u28 28),(R Z5303 u84 84),(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨Z2478,(R Z6210 u82 82),Z2478,Z2478⟩,⟨Z3399,(R Z6958 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z645 79),Z4694,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1923,(R (R (R Z5715 u96 96) u100 100) u124 124),Z1923,Z1923⟩,⟨Z2666,Z6424,Z2666,Z2666⟩,⟨Z3671,(R Z7125 u74 74),Z3671,Z3671⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z4889,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2081 u100 100),Z5859,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u49 Z2920 49),Z6692,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3868,(R Z7275 u82 82),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z35,(R Z4242 u84 84),(R Z7549 u88 88),Z35⟩,⟨(R u92 (R u90 Z1327 90) 92),(R (R Z5212 u84 84) u100 100),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2349,(R (R Z6102 u74 74) u82 82),Z2349,Z2349⟩,⟨(R u63 Z3247 63),(R Z6853 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4524 u96 96),Z7799,(R u79 Z335 79)⟩,⟨(R u38 Z1729 38),(R (R Z5454 u96 96) u100 100),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2527 113),Z6254,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3491,Z7002,Z3491,Z3491⟩⟩,⟨⟨Z689,(R Z4730 u124 124),Z689,Z689⟩,⟨Z1983,(R Z5749 u96 96),Z1983,Z1983⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6538,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3710,(R Z7149 u74 74),Z3710,Z3710⟩⟩,⟨⟨Z977,(R Z5065 u84 84),Z977,Z977⟩,⟨Z2128,Z5931,Z2128,Z2128⟩,⟨Z2976,(R (R (R Z6734 u68 68) u74 74) u88 88),Z2976,Z2976⟩,⟨(R Z3930 u96 96),(R Z7319 u88 88),(R Z3930 u96 96),(R Z3930 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4340,Z7693,(R u1 Z104 1)⟩,⟨Z1490,(R (R Z5248 u84 84) u100 100),Z1490,Z1490⟩,⟨(R u38 Z2365 38),(R Z6138 u74 74),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3266 63),(R Z6882 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z378,(R Z4564 u100 100),Z7841,Z378⟩,⟨Z1810,Z5507,Z1810,Z1810⟩,⟨(R u49 Z2544 49),Z6306,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3553,Z7033,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z727 15),(R Z4780 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2028,(R Z5775 u100 100),Z2028,Z2028⟩,⟨(R u63 Z2814 63),Z6572,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3761,(R Z7182 u82 82),Z3761,Z3761⟩⟩,⟨⟨Z1075,Z5099,Z1075,Z1075⟩,⟨Z2156,(R Z5986 u68 68),Z2156,Z2156⟩,⟨(R u127 Z3061 127),(R (R Z6756 u68 68) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z4028,Z7373,Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4426 u91 91) u96 96),Z7735,(R u1 Z211 1)⟩,⟨(R u90 Z1532 90),(R (R Z5271 u84 84) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2398 u102 102),(R Z6172 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3324,(R Z6910 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4640,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1837,(R Z5659 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2621 113),(R Z6368 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3615,(R Z7071 u74 74),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z762 15),(R Z4855 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z2044 38),(R Z5826 u124 124),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2859,Z6619,Z2859,Z2859⟩,⟨Z3829,(R Z7248 u82 82),Z3829,Z3829⟩⟩,⟨⟨Z1168,(R Z5144 u96 96),Z1168,Z1168⟩,⟨(R Z2212 u44 44),(R Z6016 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3163 127),(R Z6784 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨(R Z4148 u96 96),Z7454,(R Z4148 u96 96),(R Z4148 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4204 u84 84) u91 91),(R Z7527 u88 88),(R u65 Z22 65)⟩,⟨Z1247,Z5177,Z1247,Z1247⟩,⟨Z2330,Z6072,Z2330,Z2330⟩,⟨(R u118 Z3220 118),(R Z6838 u68 68),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u86 Z287 86),Z4492,Z7770,(R u86 Z287 86)⟩,⟨Z1659,(R (R Z5308 u84 84) u124 124),Z1659,Z1659⟩,⟨(R u108 Z2497 108),(R Z6219 u82 82),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3418,Z6985,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z656 79),(R Z4704 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u38 Z1929 38),(R Z5728 u96 96),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2670,Z6494,Z2670,Z2670⟩,⟨Z3679,(R Z7131 u74 74),Z3679,Z3679⟩⟩,⟨⟨Z934,Z4894,Z934,Z934⟩,⟨Z2095,(R Z5864 u124 124),Z2095,Z2095⟩,⟨(R u113 Z2940 113),(R (R Z6713 u68 68) u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3876,(R Z7282 u82 82),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4248 u84 84) u124 124),(R Z7556 u88 88),(R u1 Z39 1)⟩,⟨Z1357,(R Z5219 u84 84),Z1357,Z1357⟩,⟨(R u38 Z2353 38),(R Z6110 u74 74),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3251 127),(R Z6859 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4534 u96 96),Z7805,(R u79 Z344 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5462 u96 96) u124 124),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2531 113),Z6262,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3498,Z7010,Z3498,Z3498⟩⟩,⟨⟨Z693,Z4756,Z693,Z693⟩,⟨Z2004,(R Z5762 u100 100),Z2004,Z2004⟩,⟨(R u113 Z2739 113),Z6546,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3721,(R Z7155 u74 74),Z3721,Z3721⟩⟩,⟨⟨Z986,(R Z5069 u84 84),Z986,Z986⟩,⟨Z2134,(R Z5955 u68 68),Z2134,Z2134⟩,⟨Z2997,(R (R Z6739 u68 68) u74 74),Z2997,Z2997⟩,⟨(R Z3984 u84 84),Z7349,(R Z3984 u84 84),(R Z3984 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4348,Z7701,(R (R Z139 u68 68) u75 75)⟩,⟨Z1495,(R (R Z5256 u84 84) u124 124),Z1495,Z1495⟩,⟨Z2375,(R Z6144 u74 74),Z2375,Z2375⟩,⟨(R u63 Z3270 63),(R Z6890 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4576 u100 100),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1814 u100 100),(R (R (R Z5598 u91 91) u96 96) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2551 49),Z6322,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3560,(R (R Z7045 u74 74) u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z734 15),(R Z4802 u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z2032 38),(R Z5780 u100 100),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z2824 63),Z6587,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3765,(R (R Z7204 u82 82) u88 88),Z3765,Z3765⟩⟩,⟨⟨(R u118 (R u86 Z1122 86) 118),(R (R Z5117 u91 91) u100 100),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R u108 Z2165 108),(R Z5994 u68 68),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3093 u28 28),(R (R Z6761 u68 68) u82 82),(R Z3093 u28 28),(R Z3093 u28 28)⟩,⟨Z4038,Z7392,Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4448 u91 91),Z7741,(R u65 Z225 65)⟩,⟨Z1536,(R (R (R Z5275 u84 84) u100 100) u124 124),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6184 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3352,(R Z6916 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4656,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1871,Z5683,Z1871,Z1871⟩,⟨(R u113 Z2632 113),(R Z6374 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3619,(R (R Z7087 u74 74) u88 88),Z3619,Z3619⟩⟩,⟨⟨Z811,(R Z4860 u100 100),Z811,Z811⟩,⟨Z2048,(R Z5833 u124 124),Z2048,Z2048⟩,⟨(R Z2881 u54 54),Z6638,(R Z2881 u54 54),(R Z2881 u54 54)⟩,⟨Z3842,(R Z7253 u82 82),Z3842,Z3842⟩⟩,⟨⟨(R Z1180 u88 88),(R Z5149 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2223 108),(R Z6026 u68 68),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3175,(R Z6792 u68 68),Z3175,Z3175⟩,⟨Z4162,Z7471,Z4162,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4212 u84 84) u96 96),(R Z7535 u88 88),(R u65 Z26 65)⟩,⟨(R Z1260 u26 26),Z5182,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2340,Z6086,Z2340,Z2340⟩,⟨Z3226,(R Z6842 u68 68),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z308 15),Z4502,Z7778,(R u15 Z308 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5431 u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2511 49),(R Z6230 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3455,Z6992,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z660 79),Z4712,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1937 38),(R Z5735 u96 96),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6506,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3684,(R Z7137 u74 74),Z3684,Z3684⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z4900,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2107,Z5879,Z2107,Z2107⟩,⟨(R u113 Z2952 113),(R Z6721 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3880,(R Z7307 u88 88),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4320 u91 91),Z7584,(R u1 Z43 1)⟩,⟨Z1447,(R (R (R Z5236 u84 84) u91 91) u96 96),Z1447,Z1447⟩,⟨(R u38 Z2357 38),(R Z6118 u74 74),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3256 127),(R Z6865 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z366,(R Z4542 u96 96),Z7816,Z366⟩,⟨Z1770,(R Z5470 u100 100),Z1770,Z1770⟩,⟨(R u113 Z2535 113),Z6279,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3519,Z7016,Z3519,Z3519⟩⟩,⟨⟨Z697,Z4764,Z697,Z697⟩,⟨Z2010,(R Z5767 u100 100),Z2010,Z2010⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6555,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3735,(R Z7162 u74 74),Z3735,Z3735⟩⟩,⟨⟨(R Z1044 u22 22),(R Z5089 u91 91),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2142,(R (R Z5962 u68 68) u82 82),Z2142,Z2142⟩,⟨(R u90 Z3009 90),(R (R Z6744 u68 68) u74 74),(R u90 Z3009 90),(R u90 Z3009 90)⟩,⟨Z4002,Z7355,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4356,Z7715,(R Z162 u12 12)⟩,⟨Z1500,(R (R Z5261 u84 84) u96 96),Z1500,Z1500⟩,⟨Z2381,(R Z6155 u74 74),Z2381,Z2381⟩,⟨(R u63 Z3274 63),(R Z6895 u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4586 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1821,(R (R Z5609 u91 91) u100 100),Z1821,Z1821⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6338,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3578,(R (R Z7050 u74 74) u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z748 79),Z4810,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2036,(R Z5785 u100 100),Z2036,Z2036⟩,⟨(R u127 Z2840 127),Z6598,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3774,(R (R Z7211 u82 82) u88 88),Z3774,Z3774⟩⟩,⟨⟨Z1132,(R Z5128 u100 100),Z1132,Z1132⟩,⟨(R u108 Z2173 108),(R Z6000 u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3124,(R Z6769 u68 68),Z3124,Z3124⟩,⟨Z4048,(R Z7410 u88 88),Z4048,Z4048⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4456 u91 91),Z7747,(R u65 Z237 65)⟩,⟨(R u86 Z1546 86),(R Z5291 u84 84),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6196 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3359,Z6931,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z530 15),(R Z4668 u124 124),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u38 Z1880 38),Z5697,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2636 113),(R Z6387 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3639,(R (R Z7092 u74 74) u88 88),Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4867 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2064,Z5843,Z2064,Z2064⟩,⟨(R Z2885 u54 54),Z6658,(R Z2885 u54 54),(R Z2885 u54 54)⟩,⟨Z3854,(R Z7262 u82 82),Z3854,Z3854⟩⟩,⟨⟨Z1189,(R Z5153 u100 100),Z1189,Z1189⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6031 u74 74),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R Z3199 u54 54),(R (R Z6798 u68 68) u88 88),(R Z3199 u54 54),(R Z3199 u54 54)⟩,⟨Z4170,(R Z7490 u88 88),Z4170,Z4170⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4180,(R Z7515 u88 88),(R u1 Z8 1)⟩,⟨Z1200,Z5168,Z1200,Z1200⟩,⟨Z2312,Z6042,Z2312,Z2312⟩,⟨Z3209,(R Z6808 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u38 Z256 38),(R Z4470 u96 96),Z7755,(R u38 Z256 38)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5297 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2475 u44 44),(R Z6204 u82 82),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3393,(R Z6953 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z622 15),Z4684,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1919 u102 102),(R (R Z5711 u96 96) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2657,Z6410,Z2657,Z2657⟩,⟨Z3661,(R Z7120 u74 74),Z3661,Z3661⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z4885,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5856,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u118 Z2899 118),Z6670,(R u118 Z2899 118),(R u118 Z2899 118)⟩,⟨Z3863,(R Z7271 u82 82),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4236 u84 84),(R Z7543 u88 88),(R u65 Z31 65)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z5190 u124 124),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2345,Z6092,Z2345,Z2345⟩,⟨(R u63 Z3239 63),(R Z6849 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4514 u96 96) u100 100),Z7793,(R u79 Z328 79)⟩,⟨Z1712,Z5451,Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6242,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,Z6998,Z3465,Z3465⟩⟩,⟨⟨Z682,(R Z4724 u124 124),Z682,Z682⟩,⟨(R (R u38 Z1950 38) u54 54),(R Z5743 u96 96),(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u49 Z2713 49),Z6534,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3703,(R Z7145 u74 74),Z3703,Z3703⟩⟩,⟨⟨Z973,(R Z5061 u84 84),Z973,Z973⟩,⟨Z2116,Z5903,Z2116,Z2116⟩,⟨Z2961,(R Z6728 u68 68),Z2961,Z2961⟩,⟨Z3886,(R Z7313 u88 88),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z88,(R Z4330 u100 100),Z7688,Z88⟩,⟨Z1470,(R (R (R Z5245 u84 84) u91 91) u124 124),Z1470,Z1470⟩,⟨(R u38 Z2362 38),(R Z6132 u74 74),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3263 127),(R Z6873 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z375,(R Z4552 u96 96),Z7831,Z375⟩,⟨Z1789,Z5503,Z1789,Z1789⟩,⟨(R u113 Z2540 113),Z6292,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3536,Z7024,Z3536,Z3536⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4774 u84 84) u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z2024,(R (R Z5772 u100 100) u124 124),Z2024,Z2024⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6566,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,⟨Z3758,(R Z7177 u82 82),Z3758,Z3758⟩⟩,⟨⟨(R u86 Z1052 86),Z5095,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2153,(R Z5970 u68 68),Z2153,Z2153⟩,⟨(R u63 Z3025 63),(R (R Z6753 u68 68) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z4018,Z7366,Z4018,Z4018⟩⟩⟩,⟨⟨⟨Z194,Z4366,Z7731,Z194⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5267 u84 84) u96 96),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2393,(R Z6167 u74 74),Z2393,Z2393⟩,⟨Z3317,(R Z6906 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z449 65),Z4634,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1830,(R Z5643 u91 91),Z1830,Z1830⟩,⟨(R u49 Z2598 49),(R Z6363 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3602,(R Z7060 u74 74),Z3602,Z3602⟩⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u80 80),Z4848,(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R u79 (R Z757 u75 75) 79) u80 80)⟩,⟨(R u38 Z2041 38),Z5823,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z2850 127),Z6615,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3823,(R Z7244 u82 82),Z3823,Z3823⟩⟩,⟨⟨Z1153,(R Z5140 u96 96),Z1153,Z1153⟩,⟨Z2189,(R Z6008 u68 68),Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R Z6776 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨(R Z4140 u91 91),Z7449,(R Z4140 u91 91),(R Z4140 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4194 u84 84),(R Z7523 u88 88),(R u65 Z19 65)⟩,⟨(R Z1205 u22 22),Z5174,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2326,Z6062,Z2326,Z2326⟩,⟨Z3215,(R Z6832 u68 68),Z3215,Z3215⟩⟩,⟨⟨(R u86 Z276 86),Z4482,Z7765,(R u86 Z276 86)⟩,⟨(R Z1629 u28 28),(R (R Z5305 u84 84) u124 124),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2479 u44 44),(R Z6211 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3412,Z6965,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z646 79),Z4696,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u38 Z1925 38),(R (R Z5716 u96 96) u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2667,Z6426,Z2667,Z2667⟩,⟨Z3672,(R Z7127 u74 74),Z3672,Z3672⟩⟩,⟨⟨Z917,Z4890,Z917,Z917⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5860 u124 124),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u49 Z2921 49),Z6699,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3873,(R Z7277 u82 82),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4244 u84 84),(R Z7551 u88 88),(R u1 Z36 1)⟩,⟨(R u90 (R (R Z1339 u74 74) u82 82) 90),(R Z5215 u84 84),(R u90 (R (R Z1339 u74 74) u82 82) 90),(R u90 (R (R Z1339 u74 74) u82 82) 90)⟩,⟨(R u38 Z2350 38),(R (R Z6104 u74 74) u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3248 127),(R Z6855 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4526 u96 96),Z7800,(R u79 Z340 79)⟩,⟨Z1736,(R Z5457 u96 96),Z1736,Z1736⟩,⟨(R u113 Z2528 113),Z6255,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3493,Z7006,Z3493,Z3493⟩⟩,⟨⟨Z690,(R Z4732 u124 124),Z690,Z690⟩,⟨Z1999,(R (R Z5750 u96 96) u124 124),Z1999,Z1999⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6539,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3716,(R Z7151 u74 74),Z3716,Z3716⟩⟩,⟨⟨Z980,(R Z5066 u84 84),Z980,Z980⟩,⟨Z2130,Z5939,Z2130,Z2130⟩,⟨Z2977,(R (R Z6735 u68 68) u74 74),Z2977,Z2977⟩,⟨Z3978,Z7321,Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4342,Z7694,(R u65 Z126 65)⟩,⟨Z1491,(R Z5251 u84 84),Z1491,Z1491⟩,⟨(R u38 Z2366 38),(R Z6139 u74 74),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3267 63),(R (R Z6884 u74 74) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z379,(R Z4568 u100 100),Z7850,Z379⟩,⟨Z1811,(R (R Z5587 u91 91) u96 96),Z1811,Z1811⟩,⟨(R u49 Z2545 49),Z6310,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3555,Z7035,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z728 15),(R Z4781 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2029,(R (R Z5777 u100 100) u124 124),Z2029,Z2029⟩,⟨(R u63 Z2815 63),Z6578,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3762,(R Z7184 u82 82),Z3762,Z3762⟩⟩,⟨⟨(R u86 Z1110 86),Z5101,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2157 u44 44),(R Z5990 u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3068 u91 91) u124 124),(R (R Z6757 u68 68) u82 82),(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩,⟨Z4032,Z7379,Z4032,Z4032⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4428 u91 91) u96 96),Z7737,(R u1 Z213 1)⟩,⟨(R u90 Z1533 90),(R (R Z5272 u84 84) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2399 u102 102),(R Z6174 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3325,(R Z6911 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4644 u124 124),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R Z1839 u44 44),(R Z5664 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2622 113),(R Z6370 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3616,(R Z7074 u74 74),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z766 15),(R Z4856 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z2045 38),Z5827,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2866,Z6620,Z2866,Z2866⟩,⟨Z3830,(R Z7249 u82 82),Z3830,Z3830⟩⟩,⟨⟨(R Z1176 u88 88),(R Z5145 u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2214 u44 44),(R Z6018 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3164 127),(R Z6786 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨(R Z4150 u100 100),Z7458,(R Z4150 u100 100),(R Z4150 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4206 u84 84),(R Z7528 u88 88),(R u65 Z23 65)⟩,⟨Z1248,Z5178,Z1248,Z1248⟩,⟨Z2331,Z6076,Z2331,Z2331⟩,⟨(R u118 Z3221 118),(R Z6839 u68 68),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u86 Z290 86),Z4496,Z7772,(R u86 Z290 86)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5309 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2504 u80 80),(R Z6220 u82 82),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3420,Z6986,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z657 79),Z4706,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1931 38),(R Z5731 u96 96),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2671,Z6495,Z2671,Z2671⟩,⟨Z3680,(R Z7133 u74 74),Z3680,Z3680⟩⟩,⟨⟨Z935,Z4897,Z935,Z935⟩,⟨Z2096,Z5865,Z2096,Z2096⟩,⟨(R u113 Z2943 113),(R (R Z6714 u68 68) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3877,(R Z7287 u82 82),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4250 u84 84),(R Z7561 u88 88),(R u1 Z40 1)⟩,⟨(R Z1363 u28 28),(R (R Z5220 u84 84) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2354,(R Z6112 u74 74),Z2354,Z2354⟩,⟨(R u127 Z3252 127),(R Z6860 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4536 u96 96),Z7807,(R u79 Z346 79)⟩,⟨(R Z1762 u100 100),(R Z5463 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2532 113),Z6270,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3500,Z7012,Z3500,Z3500⟩⟩,⟨⟨Z694,(R Z4757 u96 96),Z694,Z694⟩,⟨Z2006,(R Z5764 u100 100),Z2006,Z2006⟩,⟨(R u113 Z2743 113),Z6547,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3722,(R Z7157 u74 74),Z3722,Z3722⟩⟩,⟨⟨Z989,(R Z5070 u84 84),Z989,Z989⟩,⟨Z2135,(R Z5956 u68 68),Z2135,Z2135⟩,⟨(R u90 Z2998 90),(R (R Z6740 u68 68) u74 74),(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3990,Z7350,Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z148,Z4350,Z7702,Z148⟩,⟨Z1496,(R Z5257 u84 84),Z1496,Z1496⟩,⟨Z2377,(R Z6146 u74 74),Z2377,Z2377⟩,⟨(R u63 Z3271 63),(R Z6891 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R Z4578 u100 100),(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨(R Z1815 u100 100),(R (R Z5601 u91 91) u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6326,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3561,(R (R Z7046 u74 74) u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z735 15),(R Z4803 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z2033 38),(R (R Z5781 u100 100) u124 124),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z2826 63),Z6588,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3767,(R (R Z7205 u82 82) u88 88),Z3767,Z3767⟩⟩,⟨⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5120 u91 91),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2167,(R Z5996 u68 68),Z2167,Z2167⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z6763 u68 68) u82 82),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,⟨Z4040,Z7396,Z4040,Z4040⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4450 u91 91),Z7742,(R u65 Z226 65)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z5276 u84 84) u100 100),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6190 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3353,(R Z6918 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z484 u26 26),Z4658,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u38 Z1873 38),Z5689,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2633 113),(R Z6376 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3620,(R (R Z7088 u74 74) u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4861 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2049,Z5834,Z2049,Z2049⟩,⟨(R Z2882 u54 54),Z6640,(R Z2882 u54 54),(R Z2882 u54 54)⟩,⟨Z3847,(R Z7254 u82 82),Z3847,Z3847⟩⟩,⟨⟨Z1181,(R Z5150 u100 100),Z1181,Z1181⟩,⟨(R Z2241 u75 75),(R Z6027 u68 68),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3177,(R (R Z6795 u68 68) u88 88),Z3177,Z3177⟩,⟨Z4164,Z7473,Z4164,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4216 u84 84) u100 100),(R Z7536 u88 88),(R u65 Z27 65)⟩,⟨(R u90 Z1267 90),Z5183,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2341,Z6087,Z2341,Z2341⟩,⟨(R u63 Z3232 63),(R Z6844 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4504,Z7779,(R u15 Z309 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5433 u91 91) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2512 49),(R Z6231 u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3456,Z6993,Z3456,Z3456⟩⟩,⟨⟨Z669,(R Z4716 u124 124),Z669,Z669⟩,⟨(R u38 Z1939 38),(R Z5737 u96 96),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),Z6510,(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩,⟨Z3686,(R Z7138 u74 74),Z3686,Z3686⟩⟩,⟨⟨(R (R Z965 u84 84) u91 91),(R Z4901 u124 124),(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,⟨Z2108,(R Z5883 u74 74),Z2108,Z2108⟩,⟨(R u113 Z2953 113),(R Z6722 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3881,(R Z7309 u88 88),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4322,Z7588,(R u1 Z44 1)⟩,⟨Z1452,(R (R (R Z5237 u84 84) u91 91) u100 100),Z1452,Z1452⟩,⟨Z2358,(R Z6120 u74 74),Z2358,Z2358⟩,⟨(R u127 Z3257 127),(R Z6866 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z369,(R Z4544 u96 96),Z7820,Z369⟩,⟨Z1772,(R (R Z5471 u100 100) u124 124),Z1772,Z1772⟩,⟨(R u113 Z2536 113),Z6280,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3521,Z7018,Z3521,Z3521⟩⟩,⟨⟨Z705,Z4767,Z705,Z705⟩,⟨Z2015,(R Z5768 u100 100),Z2015,Z2015⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6556,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3738,(R Z7167 u74 74),Z3738,Z3738⟩⟩,⟨⟨(R Z1045 u22 22),Z5090,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2143,(R (R Z5963 u68 68) u82 82),Z2143,Z2143⟩,⟨(R u90 Z3010 90),(R (R Z6745 u68 68) u74 74),(R u90 Z3010 90),(R u90 Z3010 90)⟩,⟨Z4004,Z7356,Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4358,Z7717,(R Z163 u12 12)⟩,⟨Z1503,(R (R Z5262 u84 84) u96 96),Z1503,Z1503⟩,⟨Z2384,(R Z6156 u74 74),Z2384,Z2384⟩,⟨(R u127 Z3292 127),(R Z6897 u74 74),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4588 u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1822,(R (R Z5610 u91 91) u100 100),Z1822,Z1822⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6350 u88 88),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3579,(R (R Z7052 u74 74) u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z749 79),(R Z4811 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2037,(R (R Z5786 u100 100) u124 124),Z2037,Z2037⟩,⟨(R u127 Z2841 127),Z6600,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3793,(R (R Z7212 u82 82) u88 88),Z3793,Z3793⟩⟩,⟨⟨Z1133,Z5130,Z1133,Z1133⟩,⟨(R u108 Z2174 108),(R Z6002 u68 68),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3126 63),(R Z6770 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨(R Z4122 u84 84),Z7412,(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4458 u91 91),Z7748,(R u65 Z238 65)⟩,⟨Z1553,(R Z5293 u84 84),Z1553,Z1553⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6198 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3366,Z6945,Z3366,Z3366⟩⟩,⟨⟨(R u15 Z531 15),Z4672,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u38 Z1881 38),Z5698,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨Z2645,(R Z6388 u88 88),Z2645,Z2645⟩,⟨Z3641,(R (R Z7094 u74 74) u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4877,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2065,Z5847,Z2065,Z2065⟩,⟨(R u118 Z2886 118),Z6659,(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z3858,(R Z7265 u82 82),Z3858,Z3858⟩⟩,⟨⟨Z1190,(R Z5154 u100 100),Z1190,Z1190⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6032 u74 74),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3200,(R (R Z6799 u68 68) u88 88),Z3200,Z3200⟩,⟨Z4172,(R Z7494 u88 88),Z4172,Z4172⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28382 ok28382)
