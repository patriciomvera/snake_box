import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s36685 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 945832895347048460) (lf 57349)) (node (lf 516111) (lf 1116994973108994106) (lf 1044943972986585158) (lf 516111)) (node (lf 99740291233317385788735498) (lf 9298275991627431346204) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 115455096930340) (lf 1957999) (lf 1957999))) (node (node (lf 13745036271621) (lf 3285391) (lf 118758396182564) (lf 13745036271621)) (node (lf 10994520702000933650442) (lf 119859854573658) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7718199315) (lf 9150422830154240180278) (lf 7718199315) (lf 7718199315)) (node (lf 13872528070710259515496) (lf 945863680263340100) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3422773267) (lf 112163272884240) (lf 972886382303821862) (lf 3422773267)) (node (lf 9076653868811560468630) (lf 136347495432208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980222109) (lf 1008926169741606976) (lf 16980222109) (lf 16980222109)) (node (lf 2023615) (lf 6124985639985762959368) (lf 2023615) (lf 2023615))) (node (node (lf 101715631349909) (lf 1135014318951071772) (lf 8560172056890246201400) (lf 101715631349909)) (node (lf 1564859) (lf 83570400493592) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 118756383383560) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 972892977360420872) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1138823) (lf 3490125) (lf 1062930883167944724) (lf 1138823)) (node (lf 4362346525) (lf 119859854393408) (lf 129756868542572) (lf 4362346525)) (node (lf 59928551710733) (lf 1116994970222805038) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723052) (lf 945860936248999974) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 2885902347) (lf 3539321) (lf 945857082320945188) (lf 2885902347)) (node (lf 129754989936780) (lf 819738698689216528) (lf 129754989936780) (lf 129754989936780)) (node (lf 186924761907220) (lf 918834387058524214) (lf 186924761907220) (lf 186924761907220)) (node (lf 8389615707) (lf 1062958376529264710) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946329107) (lf 138551552344080) (lf 972878685990748202) (lf 1946329107)) (node (lf 1515673) (lf 702645107840745496) (lf 1515673) (lf 1515673)) (node (lf 193520556818464) (lf 1135024762163740744) (lf 193520556818464) (lf 193520556818464)) (node (lf 17249050873) (lf 1044909887320260616) (lf 17249050873) (lf 17249050873))) (node (node (lf 3959644179) (lf 112161125400622) (lf 1062950674914705464) (lf 3959644179)) (node (lf 1728707) (lf 9298275989428408090648) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 846753702135431180) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 846753699786424332) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 7453313349478921994260) (lf 2483134469)) (node (lf 417827) (lf 123158389325896) (lf 417827) (lf 417827)) (node (lf 15906480325) (lf 7516782638) (lf 15906480325) (lf 15906480325)) (node (lf 1126035163082014898) (lf 105014769909802) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 9887580933094851559428) (lf 3539327) (lf 1044942872669356068) (lf 9887580933094851559428)) (node (lf 12282388627) (lf 918820090991050768) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 1116994970222854202) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 1044950569250971730) (lf 2072701) (lf 2072701))) (node (node (lf 3691192343) (lf 927848735823216664) (lf 1062942978333311018) (lf 3691192343)) (node (lf 103916399648923) (lf 981868287690653720) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 9298276018015710412876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3416479) (lf 7748434226463977652232) (lf 3416479) (lf 3416479))) (node (node (lf 33537051025429) (lf 13087146030) (lf 8707908141265799938108) (lf 33537051025429)) (node (lf 43435608825863) (lf 819740901605031964) (lf 43435608825863) (lf 43435608825863)) (node (lf 7315742795) (lf 1062926485121916940) (lf 7315742795) (lf 7315742795)) (node (lf 3277107) (lf 7231925394598193938444) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617434119) (lf 3514795) (lf 8560181044298291658772) (lf 2617434119)) (node (lf 12282290311) (lf 1117004870861127756) (lf 12282290311) (lf 12282290311)) (node (lf 16040714439) (lf 1117010363385823278) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 1044940129259290680) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301723147) (lf 89620398407696) (lf 127551134302244) (lf 5301723147)) (node (lf 65424767508531) (lf 138546786975760) (lf 65424767508531) (lf 65424767508531)) (node (lf 14698569931) (lf 112155286896704) (lf 14698569931) (lf 14698569931)) (node (lf 1056887) (lf 127556167565416) (lf 1056887) (lf 1056887))) (node (node (lf 1253401) (lf 85766403784732) (lf 1044953872751984690) (lf 1253401)) (node (lf 1423205656064114716) (lf 7527109335172172431384) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1876069) (lf 860264503768612872) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 8707709954294892953608) (lf 3490065) (lf 3490065))) (node (node (lf 103914654638229) (lf 981891933365026870) (lf 945863681672626244) (lf 103914654638229)) (node (lf 40136939708425) (lf 1008892084880998428) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930667) (lf 1062954525352886292) (lf 68727060930667) (lf 68727060930667)) (node (lf 3350935) (lf 846753703544717324) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548869) (lf 3424585) (lf 8707908114877520871436) (lf 548869)) (node (lf 1319063) (lf 1135014320964337722) (lf 945866980207509578) (lf 1319063)) (node (lf 120410282221707) (lf 918834384642424878) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584210991) (lf 127550328922148) (lf 7584210991) (lf 7584210991))) (node (node (lf 9739988966106397196292) (lf 3457393) (lf 118758664650788) (lf 9739988966106397196292)) (node (lf 15772115115) (lf 123158389456992) (lf 15772115115) (lf 15772115115)) (node (lf 133605361377491) (lf 981884780365217846) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710125199416) (lf 1062957271447273535) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10134659219) (lf 117660831105040) (lf 8707809049979369701414) (lf 10134659219)) (node (lf 66524279136281) (lf 7516782608) (lf 66524279136281) (lf 66524279136281)) (node (lf 138553096503452) (lf 1135030259721961536) (lf 138553096503452) (lf 138553096503452)) (node (lf 2105473) (lf 7231790284410349322248) (lf 2105473) (lf 2105473))) (node (node (lf 119309428007061) (lf 102258474074147) (lf 972886383511781432) (lf 119309428007061)) (node (lf 11806492703664705601592) (lf 8043699234030272217112) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986798631) (lf 105012488208392) (lf 7986798631) (lf 7986798631)) (node (lf 3490079) (lf 118756383555592) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1204363) (lf 3457359) (lf 7748380189865518874644) (lf 1204363)) (node (lf 6509830169) (lf 13087146048) (lf 6509830169) (lf 6509830169)) (node (lf 12249124496039062568972) (lf 113254932676654) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7852679251) (lf 105014501474342) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624254603) (lf 3391869) (lf 101162854842404) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 918817891967762448) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12618104422856248672278) (lf 8265123229802647207990) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255266875) (lf 945866978798223434) (lf 8255266875) (lf 8255266875))) (node (node (lf 10182728842672787832836) (lf 819744752580083736) (lf 8560172049193664806954) (lf 10182728842672787832836)) (node (lf 1531963) (lf 702645109585575960) (lf 1531963) (lf 1531963)) (node (lf 1843417) (lf 123152819290184) (lf 1843417) (lf 1843417)) (node (lf 3162371) (lf 7748380183268449107976) (lf 3162371) (lf 3162371))) (node (node (lf 10537361555) (lf 113254932701230) (lf 8560172059089269456956) (lf 10537361555)) (node (lf 4899512325) (lf 85766739181596) (lf 4899512325) (lf 4899512325)) (node (lf 62129454227529) (lf 891789698409218060) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244331) (lf 1044912086343516172) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3539287) (lf 8707691946493453205524) (lf 4630814725)) (node (lf 160531180961796) (lf 13087146056) (lf 160531180961796) (lf 160531180961796)) (node (lf 15906480269) (lf 963882476215304238) (lf 15906480269) (lf 15906480269)) (node (lf 8121131109) (lf 945860937054306354) (lf 8121131109) (lf 8121131109))) (node (node (lf 9887797112474236461060) (lf 107212584542232) (lf 1044943972181000228) (lf 9887797112474236461060)) (node (lf 8929061901273685835922) (lf 1134992876326060048) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709622509721) (lf 102262098165818) (lf 123709622509721) (lf 123709622509721)) (node (lf 70926889558077) (lf 115456506323026) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3691175943) (lf 1008895936929988632) (lf 972885283597484082) (lf 3691175943)) (node (lf 7010609527555859234970) (lf 1134990677302951960) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 1008923971792142422) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 7305739390291907379208) (lf 3211529) (lf 3211529))) (node (node (lf 33537050976269) (lf 138546786975779) (lf 972886384317087812) (lf 33537050976269)) (node (lf 98530627489893313900199942) (lf 837755297430192156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181262891) (lf 860278798225293332) (lf 7181262891) (lf 7181262891)) (node (lf 3506487) (lf 801717707270930444) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208302727) (lf 3228003) (lf 909808496374530068) (lf 11208302727)) (node (lf 1515687) (lf 981897981551394894) (lf 1515687) (lf 1515687)) (node (lf 15101190349) (lf 1117012562409111598) (lf 15101190349) (lf 15101190349)) (node (lf 16712130743) (lf 882808887433527356) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706439) (lf 107212852920336) (lf 7453250308979743342630) (lf 13892706439)) (node (lf 65424633258023) (lf 1008906378532012048) (lf 65424633258023) (lf 65424633258023)) (node (lf 14698504347) (lf 136347495497792) (lf 14698504347) (lf 14698504347)) (node (lf 1007727) (lf 5460866824533992112136) (lf 1007727) (lf 1007727))) (node (node (lf 31337759285257) (lf 918823944650850332) (lf 1062947376379822130) (lf 31337759285257)) (node (lf 12685107357) (lf 83567716073496) (lf 12685107357) (lf 12685107357)) (node (lf 7047258149) (lf 74773166325768) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 972885280778911752) (lf 3293461) (lf 3293461))) (node (node (lf 10537312397) (lf 1135007172595253302) (lf 8707908145663846449220) (lf 10537312397)) (node (lf 1477220814650114056) (lf 7896125283639350624284) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 68727060930637) (lf 105014769303588) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473729) (lf 8560172032700990390284) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155659) (lf 3195211) (lf 828743699055018004) (lf 155659)) (node (lf 1269903) (lf 112161125400640) (lf 1062960570519355466) (lf 1269903)) (node (lf 129206509461643) (lf 1116992771199516718) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943823) (lf 7785406500) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268778631) (lf 3178869) (lf 909824986230177828) (lf 10268778631)) (node (lf 1400973) (lf 136350381572208) (lf 1400973) (lf 1400973)) (node (lf 1089990970752647314) (lf 1135007169977516086) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153058410315186392) (lf 107759924928580) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12013723795) (lf 123158389325840) (lf 118758396821542) (lf 12013723795)) (node (lf 1405189058262908952) (lf 112157702848528) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 778327) (lf 1008918473160097864) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 8559955857719852957704) (lf 8658067521) (lf 8658067521))) (node (node (lf 7969822186296669536392) (lf 4295344163) (lf 8707773031077955321912) (lf 7969822186296669536392)) (node (lf 1597507) (lf 9298077831044803428376) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 105012755988492) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 666609713080860684) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3195219) (lf 972870987932844052) (lf 1597587)) (node (lf 10805813401) (lf 138551552344128) (lf 10805813401) (lf 10805813401)) (node (lf 15906480331) (lf 7516717102) (lf 15906480331) (lf 15906480331)) (node (lf 8255332435) (lf 882810541734133802) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624369291) (lf 3506557) (lf 118759872757796) (lf 13624369291)) (node (lf 32439284424723) (lf 1008889885857349648) (lf 32439284424723) (lf 32439284424723)) (node (lf 119311441748119) (lf 9298167919530025418806) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599003) (lf 1044946171204460618) (lf 16980599003) (lf 16980599003))) (node (node (lf 86321931657349) (lf 89620398735384) (lf 972886382572257322) (lf 86321931657349)) (node (lf 67624059232299) (lf 9297861658262689251352) (lf 67624059232299) (lf 67624059232299)) (node (lf 17248821465) (lf 138546787516488) (lf 17248821465) (lf 17248821465)) (node (lf 3227907) (lf 6936741458422261956616) (lf 3227907) (lf 3227907))) (node (node (lf 12550627475) (lf 119859854393390) (lf 8560181066288524214332) (lf 12550627475)) (node (lf 125358017388738) (lf 981870486713909276) (lf 125358017388738) (lf 125358017388738)) (node (lf 13282196222757368004680) (lf 945832893937762316) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359023) (lf 7453232280287582666764) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 8707709960891962720276) (lf 10000375941)) (node (lf 1315106069256880132) (lf 963882483530252364) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1695823) (lf 1117004865827602478) (lf 1695823) (lf 1695823)) (node (lf 8121147507) (lf 1062954527366152242) (lf 8121147507) (lf 8121147507))) (node (node (lf 13758603405) (lf 113260637044803) (lf 1044946171204288548) (lf 13758603405)) (node (lf 12685090965) (lf 4832215056) (lf 12685090965) (lf 12685090965)) (node (lf 123159866687640) (lf 918836586081779770) (lf 123159866687640) (lf 123159866687640)) (node (lf 14020102025499227619388) (lf 129756869156972) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12282175639) (lf 1116982327987077144) (lf 7748524321546269409330) (lf 12282175639)) (node (lf 9224227823600260169882) (lf 7527091320773662916632) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 1117015860944175200) (lf 1892547) (lf 1892547)) (node (lf 3195149) (lf 8560117987306438590472) (lf 3195149) (lf 3195149))) (node (node (lf 10478020867438799962124) (lf 837769597188259894) (lf 7748542345840383574084) (lf 10478020867438799962124)) (node (lf 127008023109831) (lf 9150422815860589019164) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726059) (lf 882786897200971796) (lf 15906726059) (lf 15906726059)) (node (lf 3359035) (lf 972878683977482252) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 1044953870738718740) (lf 11208417415)) (node (lf 15637733513) (lf 1135020368882270286) (lf 15637733513) (lf 15637733513)) (node (lf 1835214) (lf 1135030259721961518) (lf 1835214) (lf 1835214)) (node (lf 16577781943) (lf 118760075132988) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224988445433233416) (lf 107214597963792) (lf 7231970444888118886438) (lf 1224988445433233416)) (node (lf 93696104730989123407757334) (lf 102259413696528) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980386011) (lf 1008918473160097856) (lf 16980386011) (lf 16980386011)) (node (lf 2105595) (lf 7231754255613330292744) (lf 2105595) (lf 2105595))) (node (node (lf 10330428896601853558792) (lf 1008895937198424092) (lf 7748479288848530505784) (lf 10330428896601853558792)) (node (lf 2072765) (lf 1008889885857677336) (lf 2072765) (lf 2072765)) (node (lf 7852564549) (lf 860288693024784392) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 7453376393276635529224) (lf 3490073) (lf 3490073))) (node (node (lf 270359) (lf 107214866546746) (lf 972888583474593862) (lf 270359)) (node (lf 50033081294923) (lf 9150503880653881835548) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788191944845590604) (lf 107764957872164) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3178821) (lf 8560181039900245147660) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 909808493555646484) (lf 1138821)) (node (lf 1564815) (lf 113262784528448) (lf 1044950570056351826) (lf 1564815)) (node (lf 8634058123378647646346) (lf 918836583665713198) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 70926084186217) (lf 860290894061338662) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1006739467) (lf 3375481) (lf 846777889042399268) (lf 1006739467)) (node (lf 1548429) (lf 1135043456478969976) (lf 1548429) (lf 1548429)) (node (lf 7852302357) (lf 100063074910262) (lf 7852302357) (lf 7852302357)) (node (lf 9445854497302006923448) (lf 945864779774967878) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14161436819) (lf 136350381572112) (lf 7453286339975785627690) (lf 14161436819)) (node (lf 16711622839) (lf 1008926169741606928) (lf 16711622839) (lf 16711622839)) (node (lf 1827031) (lf 113257214492744) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 882780298319003656) (lf 8657969249) (lf 8657969249))) (node (node (lf 1946378259) (lf 10939334702) (lf 1044953873154637880) (lf 1946378259)) (node (lf 680003) (lf 9150593950447406153752) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 765688908842614796) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 7748299120674179547148) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 972875385979420692) (lf 1409359877)) (node (lf 1335331) (lf 113262784528456) (lf 1335331) (lf 1335331)) (node (lf 15906480331) (lf 113254932742190) (lf 15906480331) (lf 15906480331)) (node (lf 16577880243) (lf 118760074985514) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559947) (lf 3408255) (lf 891820483057057828) (lf 15944059559947)) (node (lf 11289920813158002606098) (lf 85764994203664) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 118211661586583) (lf 918836583665762362) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 111058459811914) (lf 16846250203) (lf 16846250203))) (node (node (lf 702645114753925252) (lf 918817891967852568) (lf 1044953872215113770) (lf 702645114753925252)) (node (lf 94905178124558541550665754) (lf 83567715926040) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 1008918474234003532) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 8560054936911655288840) (lf 3293443) (lf 3293443))) (node (node (lf 14698373275) (lf 123158389325870) (lf 972892980850081852) (lf 14698373275)) (node (lf 1026932878448541828) (lf 1134992876326207516) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136355080093924) (lf 1044940126306500620) (lf 136355080093924) (lf 136355080093924)) (node (lf 3522863) (lf 6789167508031340363788) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1105927) (lf 3408225) (lf 8560172037099036901396) (lf 1105927)) (node (lf 56628003266567) (lf 112157702848579) (lf 56628003266567) (lf 56628003266567)) (node (lf 12322920488879339913230) (lf 113257214492718) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896983) (lf 909832140437930040) (lf 7986896983) (lf 7986896983))) (node (node (lf 1140973575) (lf 10939662403) (lf 127557845188644) (lf 1140973575)) (node (lf 12617924756) (lf 119852807602192) (lf 12617924756) (lf 12617924756)) (node (lf 136354476007576) (lf 9150566947541339553850) (lf 136354476007576) (lf 136354476007576)) (node (lf 17249050861) (lf 14496464991) (lf 17249050861) (lf 17249050861))) (node (node (lf 12282159239) (lf 107212853067804) (lf 8560199075189475590194) (lf 12282159239)) (node (lf 68723570860061) (lf 819738702581776408) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 105014501302310) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 7305757404690416893960) (lf 3375377) (lf 3375377))) (node (node (lf 103914386186389) (lf 107214598111286) (lf 909834884653596740) (lf 103914386186389)) (node (lf 963883583311200390) (lf 85769423683612) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250155) (lf 945837291984273428) (lf 16846250155) (lf 16846250155)) (node (lf 3522875) (lf 7748479264659274694668) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3178861) (lf 1062930883705405460) (lf 1122313)) (node (lf 127555698213000) (lf 117660831318102) (lf 127555698213000) (lf 127555698213000)) (node (lf 7718232147) (lf 837769590544482358) (lf 7718232147) (lf 7718232147)) (node (lf 66528440393833) (lf 891820491177246788) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1204243) (lf 4496818192) (lf 8560172046994641551398) (lf 1204243)) (node (lf 7010591510958326464662) (lf 4832362512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980336797) (lf 1117005965339246656) (lf 16980336797) (lf 16980336797)) (node (lf 2056439) (lf 8559919828922833928200) (lf 2056439) (lf 2056439))) (node (node (lf 101715094462613) (lf 107212853608476) (lf 7305793459875714990136) (lf 101715094462613)) (node (lf 532543) (lf 918817891968155672) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 909832137216704520) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 891787500795248648) (lf 3440925) (lf 3440925))) (node (node (lf 221199) (lf 963877535123947578) (lf 1044953874094161990) (lf 221199)) (node (lf 99740291233317385855918146) (lf 9150593952646429409308) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16980484325) (lf 108858027065380) (lf 16980484325) (lf 16980484325)) (node (lf 3342661) (lf 909804098328018956) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 1044953870201847820) (lf 90117)) (node (lf 778255) (lf 1116999922454822970) (lf 1062958371496099910) (lf 778255)) (node (lf 120410416455883) (lf 837769590141796398) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211051) (lf 14497079332) (lf 7584211051) (lf 7584211051))) (node (node (lf 40133315338245) (lf 3375473) (lf 846770192460890148) (lf 40133315338245)) (node (lf 10994736874783047434250) (lf 1117012567442522202) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63227757748243) (lf 100060390490166) (lf 63227757748243) (lf 63227757748243)) (node (lf 13872528070710259515448) (lf 118760410701892) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570256915) (lf 113260637044752) (lf 8707755006783841157158) (lf 5570256915)) (node (lf 1515577) (lf 138546787123216) (lf 1515577) (lf 1515577)) (node (lf 138553499271372) (lf 1117012562409111616) (lf 138553499271372) (lf 138553499271372)) (node (lf 1958111) (lf 6272559592575707807752) (lf 1958111) (lf 1958111))) (node (node (lf 119307817394325) (lf 100059182383139) (lf 8707746009480191049784) (lf 119307817394325)) (node (lf 1564855) (lf 1116976278525247512) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 1044940126038065160) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 945830696323792904) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1204359) (lf 3359055) (lf 81371645378580) (lf 1204359)) (node (lf 6509830173) (lf 123156241842240) (lf 1062977063193772136) (lf 6509830173)) (node (lf 59928551661581) (lf 1135009369000722478) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200723048) (lf 118760074952742) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5033517067) (lf 3187075) (lf 118759604289572) (lf 5033517067)) (node (lf 25841409253391) (lf 837753097467133968) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 9150503894947532996662) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 1062958370959122502) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944596496389) (lf 878287699444989976) (lf 7305793452179133595690) (lf 15944596496389)) (node (lf 2039993) (lf 6715317487938654404632) (lf 2039993) (lf 2039993)) (node (lf 1585337444088922144) (lf 1008926169741606984) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050849) (lf 1062924286098178056) (lf 17249050849) (lf 17249050849))) (node (node (lf 6107127827) (lf 112155286855726) (lf 7305793462074738245692) (lf 6107127827)) (node (lf 1613893) (lf 819740897712652316) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 882810539720867852) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326247) (lf 882782497342259212) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 7748461254658811691028) (lf 4630618117)) (node (lf 1368227) (lf 7516782627) (lf 1368227) (lf 1368227)) (node (lf 13758931085) (lf 136347495497774) (lf 13758931085) (lf 13758931085)) (node (lf 8121131123) (lf 93466273767466) (lf 8121131123) (lf 8121131123))) (node (node (lf 9887797105876965343236) (lf 3244417) (lf 1062957271447273508) (lf 9887797105876965343236)) (node (lf 16308953267) (lf 1008892084880637968) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061472918) (lf 1135009369000771642) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084845) (lf 1062964973599031378) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5838675991) (lf 963859940656201752) (lf 972878686527619122) (lf 5838675991)) (node (lf 138001394393259) (lf 1008889885857529880) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 8265123242996786741326) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 972875385174114312) (lf 3482023) (lf 3482023))) (node (node (lf 33537051025421) (lf 136347495284771) (lf 1044938475428446268) (lf 33537051025421)) (node (lf 56630687899719) (lf 9150404801462079504412) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315742763) (lf 105012756643852) (lf 7315742763) (lf 7315742763)) (node (lf 3326259) (lf 7453286323483111211020) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 891794097865015316) (lf 4765048839)) (node (lf 15503646887) (lf 1135019267223158860) (lf 15503646887) (lf 15503646887)) (node (lf 13893165199) (lf 1135024762163740718) (lf 13893165199) (lf 13893165199)) (node (lf 16712130803) (lf 1062954527768805432) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154239495) (lf 83567380201488) (lf 129750157590564) (lf 3154239495)) (node (lf 31339772698647) (lf 100059853537296) (lf 31339772698647) (lf 31339772698647)) (node (lf 16846119123) (lf 119852807815232) (lf 16846119123) (lf 16846119123)) (node (lf 1056879) (lf 127551134302303) (lf 1056879) (lf 1056879))) (node (node (lf 13745439023113) (lf 107212853215260) (lf 1062968271261499442) (lf 13745439023113)) (node (lf 1548475) (lf 837753101091291160) (lf 1548475) (lf 1548475)) (node (lf 7315726437) (lf 630578720997998600) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 7305793433487435923464) (lf 3522833) (lf 3522833))) (node (node (lf 10805813397) (lf 1008913531129298998) (lf 1044953873959944260) (lf 10805813397)) (node (lf 57729259986953) (lf 85769423749148) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722712141) (lf 1062930883168428052) (lf 62129722712141) (lf 62129722712141)) (node (lf 3375425) (lf 7305793435686459179020) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 90119) (lf 3457353) (lf 1044912087149379596) (lf 90119)) (node (lf 1319055) (lf 4832362531) (lf 1044953874362597450) (lf 1319055)) (node (lf 129206375243915) (lf 981884780365135918) (lf 129206375243915) (lf 129206375243915)) (node (lf 7449960527) (lf 129755190755364) (lf 7449960527) (lf 7449960527))) (node (node (lf 9740205138888510980100) (lf 3482023) (lf 1044928579017981988) (lf 9740205138888510980100)) (node (lf 15771984011) (lf 1117015865977405536) (lf 15771984011) (lf 15771984011)) (node (lf 1089990970954113218) (lf 1008906378532094006) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775456473) (lf 1062957277017636932) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403094675) (lf 119857706909712) (lf 945847188998209574) (lf 10403094675)) (node (lf 66524816023577) (lf 136347495497744) (lf 66524816023577) (lf 66524816023577)) (node (lf 138553499156636) (lf 136347495825472) (lf 138553499156636) (lf 138553499156636)) (node (lf 8658067577) (lf 7305577260705321746440) (lf 8658067577) (lf 8658067577))) (node (node (lf 119307817394313) (lf 102265520603182) (lf 8560181064089500958776) (lf 119307817394313)) (node (lf 96718788228421268288241696) (lf 8265060162915189489688) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 74774576095240) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 8707908112678497615880) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335435) (lf 3490127) (lf 972868788909555732) (lf 1335435)) (node (lf 4362346513) (lf 136350381572160) (lf 4362346513) (lf 4362346513)) (node (lf 1495254455082844172) (lf 117653516058670) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 7852679219) (lf 91267250511910) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 3416479) (lf 882808885621522468) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 927825091356721168) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104422856248573974) (lf 9150566945342316298294) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255135803) (lf 118760813355082) (lf 8255135803) (lf 8255135803))) (node (node (lf 86321931657363) (lf 837759151089598488) (lf 8707746001783609655338) (lf 86321931657363)) (node (lf 33539064487979) (lf 7526974227183351070744) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272225) (lf 1117015860944044104) (lf 15101272225) (lf 15101272225)) (node (lf 3187075) (lf 972868788104249352) (lf 3187075) (lf 3187075))) (node (node (lf 10537361547) (lf 113262784528430) (lf 8707746011679214305340) (lf 10537361547)) (node (lf 5167947781) (lf 918820090991198236) (lf 5167947781) (lf 5167947781)) (node (lf 66528037642313) (lf 909832137485139980) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260715) (lf 1062926485121433612) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 828743703081713684) (lf 9463472261)) (node (lf 160535408844834) (lf 136352529055816) (lf 160535408844834) (lf 160535408844834)) (node (lf 15906480325) (lf 981896874993221678) (lf 15906480325) (lf 15906480325)) (node (lf 8389566565) (lf 118759201693746) (lf 8389566565) (lf 8389566565))) (node (node (lf 10537246859) (lf 13086752803) (lf 1062958370958917668) (lf 10537246859)) (node (lf 12685090995) (lf 100059182383120) (lf 12685090995) (lf 12685090995)) (node (lf 136903762043033) (lf 1116994970222919738) (lf 136903762043033) (lf 136903762043033)) (node (lf 70926889492541) (lf 127557845901416) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 5838921751) (lf 1008913529116033048) (lf 8707746006181656166450) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 6863008534118911098904) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 9298167937122211463254) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 7453313342881852227592) (lf 3293449) (lf 3293449))) (node (node (lf 85835946946058649289785356) (lf 138549404860462) (lf 8560181070686570725444) (lf 85835946946058649289785356)) (node (lf 98531217785703672605851654) (lf 7527109337371195686940) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 860280997248581652) (lf 16040960235) (lf 16040960235)) (node (lf 3211577) (lf 6936804511016068513804) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 972892978165727252) (lf 13355786375)) (node (lf 1368201) (lf 113260637323342) (lf 1368201) (lf 1368201)) (node (lf 15034073292) (lf 1135026961187029038) (lf 15034073292) (lf 15034073292)) (node (lf 16577880279) (lf 891817742196850748) (lf 16577880279) (lf 16577880279))) (node (node (lf 9346855575561) (lf 4496670736) (lf 7231925408891845099558) (lf 9346855575561)) (node (lf 65424633258007) (lf 1116992771199516688) (lf 65424633258007) (lf 65424633258007)) (node (lf 16846119067) (lf 138546787188800) (lf 16846119067) (lf 16846119067)) (node (lf 974959) (lf 630578717038575624) (lf 974959) (lf 974959))) (node (node (lf 31338296188937) (lf 918841536836894748) (lf 7231970454783723536440) (lf 31338296188937)) (node (lf 16980091067) (lf 918817891968090136) (lf 16980091067) (lf 16980091067)) (node (lf 7852630117) (lf 860278797419986952) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 8560172030501967134728) (lf 3375385) (lf 3375385))) (node (node (lf 12684861589) (lf 1135014320695902262) (lf 1044942873474957380) (lf 12684861589)) (node (lf 1477237857281687560) (lf 8043699236229295472668) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 13429788193594314408036) (lf 105015306240036) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506497) (lf 8707745985290935238668) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548883) (lf 3244363) (lf 846758097832935444) (lf 548883)) (node (lf 1564827) (lf 112155286855744) (lf 1044953874899468370) (lf 1564827)) (node (lf 8634058124478226456770) (lf 1135007169977434158) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040911055) (lf 860280998456541222) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268778629) (lf 3277173) (lf 945853783786012708) (lf 10268778629)) (node (lf 1941675) (lf 136352529055856) (lf 1941675) (lf 1941675)) (node (lf 7852417093) (lf 918834384642572342) (lf 7852417093) (lf 7852417093)) (node (lf 1153058410315186360) (lf 909835989198389318) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161207443) (lf 10939662352) (lf 1044926380800540710) (lf 14161207443)) (node (lf 1405189058732695576) (lf 1117004865827602448) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 778319) (lf 112157702848584) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 666607519426314248) (lf 8658034801) (lf 8658034801))) (node (node (lf 7969822190145161576584) (lf 10939269166) (lf 972892980581646392) (lf 7969822190145161576584)) (node (lf 565315) (lf 9150512885654113337368) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 76972189581324) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 6789068428839538032652) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3277139) (lf 765693308298412052) (lf 7158066364012550996100)) (node (lf 15100813469) (lf 112155286896675) (lf 15100813469) (lf 15100813469)) (node (lf 13758980237) (lf 136347495432238) (lf 13758980237) (lf 13758980237)) (node (lf 8255332403) (lf 882798991828877354) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624500363) (lf 3539325) (lf 1044938474622779428) (lf 13624500363)) (node (lf 63225878470707) (lf 83570400100368) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804250415303) (lf 1116992771199991862) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980598971) (lf 1062960575552520266) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537345173) (lf 83567380529176) (lf 8560181056392919564330) (lf 10537345173)) (node (lf 32439015923739) (lf 819738698689396760) (lf 32439015923739) (lf 32439015923739)) (node (lf 843877) (lf 1135043453861691464) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 7231889363602151653384) (lf 3252619) (lf 3252619))) (node (node (lf 14698111123) (lf 123151745138723) (lf 972888582803505212) (lf 14698111123)) (node (lf 112163408068740) (lf 1008892084880785436) (lf 112163408068740) (lf 112163408068740)) (node (lf 13282196226605860028488) (lf 118756651556876) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3408175) (lf 972868788372684812) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 7305793440084505690132) (lf 13221601413)) (node (lf 1368103) (lf 981896882039767116) (lf 1368103) (lf 1368103)) (node (lf 61028197556295) (lf 1135019264605519918) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147495) (lf 105015306780722) (lf 8121147495) (lf 8121147495))) (node (node (lf 918820095354028164) (lf 117660831105059) (lf 1062960569982205988) (lf 918820095354028164)) (node (lf 103366442500244) (lf 112155286683664) (lf 103366442500244) (lf 103366442500244)) (node (lf 1117015867454570648) (lf 9150503897146556252218) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 14020102025499227553852) (lf 129756868477023) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14429659287) (lf 1134996726496591896) (lf 8707755013380910923826) (lf 14429659287)) (node (lf 1548349) (lf 7600878297068635340824) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 1135043453861691504) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 8707691939896383438856) (lf 3244301) (lf 3244301))) (node (node (lf 10478020865789331144716) (lf 878304194132918326) (lf 972888583340376132) (lf 10478020865789331144716)) (node (lf 118211393151111) (lf 85766739329052) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943819) (lf 891817739512496148) (lf 16040943819) (lf 16040943819)) (node (lf 3391803) (lf 8707691942095406694412) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355901063) (lf 3228009) (lf 1062968269248233492) (lf 13355901063)) (node (lf 1515657) (lf 981902379597906006) (lf 1515657) (lf 1515657)) (node (lf 1835212) (lf 136347495825454) (lf 1835212) (lf 1835212)) (node (lf 16577650871) (lf 118759873044540) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691971784716) (lf 102265520603152) (lf 7305793449980110340134) (lf 1224996691971784716)) (node (lf 101717107957911) (lf 918836583665713168) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101288605) (lf 112157702848576) (lf 15101288605) (lf 15101288605)) (node (lf 2105591) (lf 7305541231908302716936) (lf 2105591) (lf 2105591))) (node (node (lf 10330428900450345598984) (lf 1008913529384468508) (lf 972880885953560632) (lf 10330428900450345598984)) (node (lf 16980091037) (lf 83570400428056) (lf 16980091037) (lf 16980091037)) (node (lf 7852564517) (lf 860290892048072712) (lf 7852564517) (lf 7852564517)) (node (lf 3522841) (lf 7748524298456525225992) (lf 3522841) (lf 3522841))) (node (node (lf 270351) (lf 918841538850160698) (lf 8560199086184591867974) (lf 270351)) (node (lf 58829174317131) (lf 9298077833243826683932) (lf 58829174317131) (lf 58829174317131)) (node (lf 13429788193594314358860) (lf 107758515421220) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3195205) (lf 8707754992490189996044) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 945837291111481364) (lf 1204357)) (node (lf 8191210140627507527822) (lf 117658683621440) (lf 1062964968565866578) (lf 8191210140627507527822)) (node (lf 1679437) (lf 927843783054671918) (lf 1679437) (lf 1679437)) (node (lf 13577380161132323242088) (lf 882810541465698342) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1812045835) (lf 3424633) (lf 882806686598234148) (lf 1812045835)) (node (lf 1941693) (lf 1135043458626453624) (lf 1941693) (lf 1941693)) (node (lf 186922480205844) (lf 1116992771199664182) (lf 186922480205844) (lf 186922480205844)) (node (lf 1153058409375531192) (lf 118760544919622) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1220629) (lf 136352529055760) (lf 6936804527508742930474) (lf 1220629)) (node (lf 12416639129) (lf 1117015860944044048) (lf 12416639129) (lf 12416639129)) (node (lf 1827023) (lf 1135020364117164104) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 891787497707962376) (lf 8657969217) (lf 8657969217))) (node (node (lf 1946378251) (lf 4832387118) (lf 1062968271664152632) (lf 1946378251)) (node (lf 1614019) (lf 9298167903037351002136) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 860285394758287372) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 972858892767887372) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 8560090972305744085012) (lf 2483101701)) (node (lf 303139) (lf 117660831105096) (lf 303139) (lf 303139)) (node (lf 13758980237) (lf 117653516124206) (lf 13758980237) (lf 13758980237)) (node (lf 16846315731) (lf 118758665084970) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944059559941) (lf 3441023) (lf 909834881834975268) (lf 15944059559941)) (node (lf 11289920815357025861650) (lf 837755296490422288) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804116066455) (lf 981886979388473402) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250171) (lf 118761350226002) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237015) (lf 918823944382414872) (lf 1062968270724628522) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 918817891967942680) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 9298167931624653324364) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 6936777487219280986120) (lf 3318163) (lf 3318163))) (node (node (lf 8043618171440365453450) (lf 7516569635) (lf 1044953873423073340) (lf 8043618171440365453450)) (node (lf 1630279) (lf 819740898383806492) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 1044912086343999500) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 7231889365801174908940) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1006706695) (lf 3440993) (lf 8707745989688981749780) (lf 1006706695)) (node (lf 10846928735012479320070) (lf 112163273179212) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893198023) (lf 1117005965339246638) (lf 13893198023) (lf 13893198023)) (node (lf 7986896951) (lf 945860937456959544) (lf 7986896951) (lf 7986896951))) (node (node (lf 3154255887) (lf 136352529055779) (lf 129756868476964) (lf 3154255887)) (node (lf 12617973908) (lf 123151745138704) (lf 12617973908) (lf 12617973908)) (node (lf 1794139) (lf 9298167921729048674362) (lf 1794139) (lf 1794139)) (node (lf 17249050813) (lf 1062977068226936936) (lf 17249050813) (lf 17249050813))) (node (node (lf 14429642887) (lf 878301993364799516) (lf 909824989048946738) (lf 14429642887)) (node (lf 68723839311901) (lf 9297978751853001097240) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 107764958093380) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 7453331357280361742344) (lf 3408145) (lf 3408145))) (node (node (lf 10537361557) (lf 918841538581725238) (lf 972892981386952772) (lf 10537361557)) (node (lf 1035941177349128326) (lf 1116978477548437532) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772246187) (lf 118760074805268) (lf 15772246187) (lf 15772246187)) (node (lf 3178813) (lf 972880883000770572) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13745036271623) (lf 3244397) (lf 828753594659684388) (lf 13745036271623)) (node (lf 1400875) (lf 1135024766928781398) (lf 1400875) (lf 1400875)) (node (lf 5839151123) (lf 837769591081353270) (lf 5839151123) (lf 5839151123)) (node (lf 66528440295481) (lf 909834889686761540) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3422724115) (lf 13086752784) (lf 8707745999584586399782) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 112155286831120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980385997) (lf 1135020364117164096) (lf 16980385997) (lf 16980385997)) (node (lf 2056431) (lf 8707493781512778776584) (lf 2056431) (lf 2056431))) (node (node (lf 119307280507029) (lf 1116999920441557020) (lf 7453367412465659838520) (lf 119307280507029)) (node (lf 516155) (lf 927825091357114392) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 909801897895477256) (lf 15906676933) (lf 15906676933)) (node (lf 3473693) (lf 972888579313844232) (lf 3473693) (lf 3473693))) (node (node (lf 778267) (lf 1008913531397734458) (lf 1062968272603676742) (lf 778267)) (node (lf 99739700883462732043010058) (lf 9298167905236374257692) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 111063492804644) (lf 15906676941) (lf 15906676941)) (node (lf 3162439) (lf 972892977628856332) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3375433) (lf 1062968268711362572) (lf 155653)) (node (lf 86441664369572614215221262) (lf 1135009371618508858) (lf 972892981789605962) (lf 86441664369572614215221262)) (node (lf 129206509478091) (lf 100059853537326) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211047) (lf 14496292900) (lf 7584211047) (lf 7584211047))) (node (node (lf 40133852209157) (lf 3408241) (lf 882798990016725028) (lf 40133852209157)) (node (lf 10994736881380117200906) (lf 1135026965952036954) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 63228026183699) (lf 918834384642506806) (lf 63228026183699) (lf 63228026183699)) (node (lf 13872496543863466164280) (lf 118760409915460) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5570453523) (lf 113262784528400) (lf 891803993469665318) (lf 5570453523)) (node (lf 35737953558553) (lf 112155286896656) (lf 35737953558553) (lf 35737953558553)) (node (lf 123159933714588) (lf 123152819290176) (lf 123159933714588) (lf 123159933714588)) (node (lf 1958079) (lf 6567707497755597504520) (lf 1958079) (lf 1958079))) (node (node (lf 101715094446217) (lf 100060054863918) (lf 882806689819557944) (lf 101715094446217)) (node (lf 70922862567481) (lf 1134990677303164952) (lf 70922862567481) (lf 70922862567481)) (node (lf 7047274535) (lf 1062954524547579912) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 1044953869933412360) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335431) (lf 3408207) (lf 6789149498030877360148) (lf 1335431)) (node (lf 2214797329) (lf 123158389325888) (lf 2214797329) (lf 2214797329)) (node (lf 1495254455082893380) (lf 4832362542) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1657395039200706664) (lf 1044940128051331110) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9597722763) (lf 3219847) (lf 1044936275599491108) (lf 9597722763)) (node (lf 61026049810471) (lf 83567178874896) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426780905495) (lf 9298077847537477845046) (lf 65426780905495) (lf 65426780905495)) (node (lf 8255332443) (lf 108864469893190) (lf 8255332443) (lf 8255332443))) (node (node (lf 1946361877) (lf 89620398587928) (lf 7453367404769078444074) (lf 1946361877)) (node (lf 16711622809) (lf 6862891440528599253016) (lf 16711622809) (lf 16711622809)) (node (lf 1585337444088922144) (lf 119854284357704) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249018081) (lf 74774575611912) (lf 17249018081) (lf 17249018081))) (node (node (lf 3959644171) (lf 112163272884270) (lf 7453367414664683094076) (lf 3959644171)) (node (lf 5167980613) (lf 837755296490569756) (lf 5167980613) (lf 5167980613)) (node (lf 62129454243913) (lf 882782499154460684) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162411) (lf 909804095509135372) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3473751) (lf 972878684514353172) (lf 2483200005)) (node (lf 1400995) (lf 10939662408) (lf 1400995) (lf 1400995)) (node (lf 1941709) (lf 138546787188782) (lf 1941709) (lf 1941709)) (node (lf 8389566579) (lf 882810542271004722) (lf 8389566579) (lf 8389566579))) (node (node (lf 9887797112474236461066) (lf 13086515216) (lf 107759924707364) (lf 9887797112474236461066)) (node (lf 12550824083) (lf 85769423388688) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 918836583665827898) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019261) (lf 1062964968028889170) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3691175955) (lf 963877532842246168) (lf 8560136024794692288562) (lf 3691175955)) (node (lf 102816351084699) (lf 83570400280600) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 9298167932724164952142) (lf 1925349) (lf 1925349)) (node (lf 3383707) (lf 8707664918298619166728) (lf 3383707) (lf 3383707))) (node (node (lf 18143888187405) (lf 136347495456814) (lf 7453376426261984362564) (lf 18143888187405)) (node (lf 47833655336967) (lf 9297978754052024352796) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449960491) (lf 76973599350796) (lf 7449960491) (lf 7449960491)) (node (lf 3424567) (lf 972875385442549772) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 7748542319452104507412) (lf 9597689991)) (node (lf 15503515783) (lf 1135019269370642508) (lf 15503515783) (lf 15503515783)) (node (lf 16040714383) (lf 1008926169741606958) (lf 16040714383) (lf 16040714383)) (node (lf 16712130791) (lf 105015709433912) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301985295) (lf 107212584452112) (lf 7231889380094826070054) (lf 5301985295)) (node (lf 65424767508519) (lf 100060390408208) (lf 65424767508519) (lf 65424767508519)) (node (lf 14698569883) (lf 123151745351744) (lf 14698569883) (lf 14698569883)) (node (lf 1056863) (lf 129755190820972) (lf 1056863) (lf 1056863))) (node (node (lf 31337759301641) (lf 89620667236380) (lf 118759202127922) (lf 31337759301641)) (node (lf 12685107357) (lf 9150422813661565763608) (lf 12685107357) (lf 12685107357)) (node (lf 7852597349) (lf 860268901815189512) (lf 7852597349) (lf 7852597349)) (node (lf 3391763) (lf 7453367386077380771848) (lf 3391763) (lf 3391763))) (node (node (lf 10805813389) (lf 100066497790006) (lf 1062968272469459012) (lf 10805813389)) (node (lf 57729259970569) (lf 1116978477548503068) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930661) (lf 105013293514772) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408193) (lf 7748515293456293724172) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155655) (lf 3490121) (lf 1062926485658894348) (lf 155655)) (node (lf 1564833) (lf 10939334720) (lf 1062968272872112202) (lf 1564833)) (node (lf 129207314800843) (lf 1008906378532012078) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449927727) (lf 129749620613156) (lf 7449927727) (lf 7449927727))) (node (node (lf 9740205143286557491204) (lf 3506545) (lf 846774590507466788) (lf 9740205143286557491204)) (node (lf 1053944578863022218) (lf 1135030262339436640) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 981902380672499858) (lf 100063074844726) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141303956185305) (lf 1062957271447494724) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12013707411) (lf 119859854393360) (lf 1044953871946678310) (lf 12013707411)) (node (lf 1405158271937331224) (lf 138546787188752) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 794719) (lf 138546787516480) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 7748299118475156291592) (lf 8658067569) (lf 8658067569))) (node (node (lf 6789122479188201341064) (lf 102259078152238) (lf 8707755016679445807160) (lf 6789122479188201341064)) (node (lf 11806492703664705601568) (lf 918817894384107544) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040927463) (lf 860268902083624972) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 1044909888126124040) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3539279) (lf 747678909788897300) (lf 1597579)) (node (lf 6509830161) (lf 136352529055808) (lf 6509830161) (lf 6509830161)) (node (lf 13758980293) (lf 119852807749678) (lf 13758980293) (lf 13758980293)) (node (lf 7986896979) (lf 860285396771553322) (lf 7986896979) (lf 7986896979))) (node (node (lf 13624270987) (lf 3441021) (lf 891816085010481188) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 963853888912556048) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441748167) (lf 1008906379606097974) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599027) (lf 118760812568650) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268876947) (lf 878304192119652376) (lf 882798993238163498) (lf 10268876947)) (node (lf 67624059232307) (lf 702645112269930520) (lf 67624059232307) (lf 67624059232307)) (node (lf 2105569) (lf 1135030259721961544) (lf 2105569) (lf 2105569)) (node (lf 3195139) (lf 747672312719130632) (lf 3195139) (lf 3195139))) (node (node (lf 12550643867) (lf 117660831105070) (lf 882808888842813500) (lf 12550643867)) (node (lf 97926681079912863791333380) (lf 927827290380156956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196226605860044900) (lf 909804096918732812) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309867) (lf 76973598867468) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 7453331363877431509012) (lf 10000343173)) (node (lf 1315106069256880132) (lf 138546787188803) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13758931085) (lf 1008918473160097838) (lf 13758931085) (lf 13758931085)) (node (lf 13724936103172250681444) (lf 118760075051058) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13758472331) (lf 13086818339) (lf 108859436351524) (lf 13758472331)) (node (lf 12416606357) (lf 102258474074128) (lf 12416606357) (lf 12416606357)) (node (lf 136904298930329) (lf 1135009369000837178) (lf 136904298930329) (lf 136904298930329)) (node (lf 68727329366077) (lf 127557845188703) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10268893331) (lf 89620399128600) (lf 882803391284674610) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 819738699360550936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 9150593986731289870426) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 7748461248061741924360) (lf 3326217) (lf 3326217))) (node (node (lf 10477894764999764770828) (lf 138546787147822) (lf 8707755023276515573828) (lf 10477894764999764770828)) (node (lf 98531217821732469624815622) (lf 8264979100320919928860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846266603) (lf 860288693830090772) (lf 16846266603) (lf 16846266603)) (node (lf 3277113) (lf 7231952416195958210572) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 8560235087493820203028) (lf 11208351879)) (node (lf 1908903) (lf 113262784806990) (lf 1908903) (lf 1908903)) (node (lf 15034073292) (lf 123152819290158) (lf 15034073292) (lf 15034073292)) (node (lf 16577880247) (lf 909832140706365500) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143082815497) (lf 13086605328) (lf 972875387187380262) (lf 18143082815497)) (node (lf 65424633159703) (lf 1135007169977434128) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956382669815962) (lf 963882476215304256) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 909407) (lf 6789032397843495747592) (lf 909407) (lf 909407))) (node (node (lf 10330320810210796666888) (lf 927831143905607708) (lf 7305757431078695960632) (lf 10330320810210796666888)) (node (lf 139100906021021) (lf 927825091357048856) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 860280996443275272) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 8707745983091911983112) (lf 3408153) (lf 3408153))) (node (node (lf 6936696433977169445004) (lf 102265520652346) (lf 1062957271984472132) (lf 6936696433977169445004)) (node (lf 1477237857281671176) (lf 8265060165114212745244) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 13429734148749317144652) (lf 105015708942372) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3522881) (lf 882782500563746828) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 882786895388770324) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 112163272884288) (lf 1062968273408983122) (lf 1237135)) (node (lf 8043708269824413548682) (lf 102258876825646) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407344877774) (lf 860285396503117862) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 83572078723204) (lf 3342709) (lf 118759201587236) (lf 83572078723204)) (node (lf 12684976269) (lf 138549404860528) (lf 12684976269) (lf 12684976269)) (node (lf 5570600981) (lf 963870381587365942) (lf 5570600981) (lf 5570600981)) (node (lf 1153058410315055288) (lf 909835982755938374) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12013756563) (lf 7516741648) (lf 1062940779310055462) (lf 12013756563)) (node (lf 1515703) (lf 1135019264605519888) (lf 1515703) (lf 1515703)) (node (lf 1843423) (lf 1117004865827602504) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 828737101985251336) (lf 8658034785) (lf 8658034785))) (node (node (lf 7969822190145161560200) (lf 4496818222) (lf 8707809059874974351416) (lf 7969822190145161560200)) (node (lf 581699) (lf 8265123213309972791320) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 860278797688422412) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 6936642381429482881036) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3293523) (lf 7305712375291212873748) (lf 1089541)) (node (lf 15100813465) (lf 112161125400648) (lf 15100813465) (lf 15100813465)) (node (lf 13758980293) (lf 138546787123246) (lf 13758980293) (lf 13758980293)) (node (lf 7718199347) (lf 891817740988891178) (lf 7718199347) (lf 7718199347))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 1062952873400696868) (lf 7453250302387237781643)) (node (lf 11289668611578869858322) (lf 1116976278524854288) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 119311441649815) (lf 9298276005921082507318) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315739) (lf 1062960569982378058) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268876933) (lf 107212584779800) (lf 891806192492920874) (lf 10268876933)) (node (lf 67623924949035) (lf 837753097467314200) (lf 67623924949035) (lf 67623924949035)) (node (lf 876645) (lf 8265105227498765598796) (lf 876645) (lf 876645)) (node (lf 3260675) (lf 7305676339897124077576) (lf 3260675) (lf 3260675))) (node (node (lf 12550627467) (lf 123156241842222) (lf 8560199080687033729084) (lf 12550627467)) (node (lf 1026932878448541828) (lf 85769423536156) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712016103) (lf 118760074739724) (lf 16712016103) (lf 16712016103)) (node (lf 3457327) (lf 8707610877302113878028) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 7453367392674450538516) (lf 13221666949)) (node (lf 30239724199943) (lf 1008918479804039244) (lf 30239724199943) (lf 30239724199943)) (node (lf 43435743043599) (lf 981897974504865838) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147479) (lf 882810542673657912) (lf 8121147479) (lf 8121147479))) (node (node (lf 1171471) (lf 119859854393379) (lf 118761349333028) (lf 1171471)) (node (lf 12617973938) (lf 113254932529168) (lf 12617973938) (lf 12617973938)) (node (lf 136354006220952) (lf 9298077849736501100602) (lf 136354006220952) (lf 136354006220952)) (node (lf 16980599021) (lf 14496464959) (lf 16980599021) (lf 16980599021))) (node (node (lf 12282159251) (lf 1135014318682636312) (lf 7748542335944778924082) (lf 12282159251)) (node (lf 35738222026781) (lf 8043600154838469885976) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 105012488036360) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 828737106011947016) (lf 3293453) (lf 3293453))) (node (node (lf 10478020867438799912972) (lf 100066497396790) (lf 8560199085085080240196) (lf 10478020867438799912972)) (node (lf 127008023044231) (lf 918820090991345692) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943787) (lf 909808494965243924) (lf 16040943787) (lf 16040943787)) (node (lf 3473723) (lf 7231970430594467725324) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 118757188861972) (lf 13356032135)) (node (lf 1908921) (lf 1008923977362178134) (lf 1908921) (lf 1908921)) (node (lf 1728595) (lf 138546787516462) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 1044940129527726140) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224996691971784712) (lf 107214866432016) (lf 7748515307749944885286) (lf 1224996691971784712)) (node (lf 100617327796375) (lf 102262098051088) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980336845) (lf 1117004865827602496) (lf 16980336845) (lf 16980336845)) (node (lf 2105583) (lf 7453115184498247565320) (lf 2105583) (lf 2105583))) (node (node (lf 10330428900450345582600) (lf 89620667564060) (lf 8707709980683172020280) (lf 10330428900450345582600)) (node (lf 16980091037) (lf 1116976278525181976) (lf 16980091037) (lf 16980091037)) (node (lf 6778560549) (lf 882810539452432392) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 972886380290555912) (lf 3375389) (lf 3375389))) (node (node (lf 778273) (lf 927843788759089210) (lf 972892981521170502) (lf 778273)) (node (lf 43435877294091) (lf 8265105201110486532124) (lf 43435877294091) (lf 43435877294091)) (node (lf 16980484331) (lf 122608700391460) (lf 16980484331) (lf 16980484331)) (node (lf 3227973) (lf 891789699818504204) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 118757188206612) (lf 1335429)) (node (lf 2214830105) (lf 117660831105088) (lf 1062977069904658536) (lf 2214830105)) (node (lf 59928551710789) (lf 1008908577555300398) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161132323242088) (lf 891817740720455718) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 2885787659) (lf 3449251) (lf 891813885987192868) (lf 2885787659)) (node (lf 1941645) (lf 702645106632753168) (lf 1941645) (lf 1941645)) (node (lf 186924762021908) (lf 1135007169977581622) (lf 186924762021908) (lf 186924762021908)) (node (lf 2056315) (lf 118760544133190) (lf 2056315) (lf 2056315))) (node (node (lf 15944596496403) (lf 138549404860432) (lf 7231952432688632627242) (lf 15944596496403)) (node (lf 16711622839) (lf 1135030259721961488) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 1008923970718318664) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 945830694041714696) (lf 8657838145) (lf 8657838145))) (node (node (lf 3959660571) (lf 13086818350) (lf 118759604781112) (lf 3959660571)) (node (lf 1630403) (lf 1116976278525575192) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 801717705861644300) (lf 15503777959) (lf 15503777959)) (node (lf 3227943) (lf 666609718449569804) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3490133) (lf 7231952420594004721684) (lf 4630585349)) (node (lf 319523) (lf 119859854393416) (lf 319523) (lf 319523)) (node (lf 130305886871693) (lf 119852807815214) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846315699) (lf 1044940128319766570) (lf 16846315699) (lf 16846315699))) (node (node (lf 42332338626565) (lf 3473791) (lf 945863679390810148) (lf 42332338626565)) (node (lf 92487031319406406267060242) (lf 85766202163216) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9076798002144061571270) (lf 1008908577555349562) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846119099) (lf 118761349439570) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910035) (lf 918817891968114712) (lf 118758665257002) (lf 1677910035)) (node (lf 94905178124557991190806554) (lf 927825091356901400) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 942187) (lf 1117004865827897420) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 7231925392399170682888) (lf 3326211) (lf 3326211))) (node (node (lf 1286173) (lf 10939662382) (lf 1062968271932588092) (lf 1286173)) (node (lf 47834058006599) (lf 819740898920677404) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449976939) (lf 1062926485121654796) (lf 7449976939) (lf 7449976939)) (node (lf 3195187) (lf 7453250294686092181516) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 882786898610257940) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 1117004868713644108) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714443) (lf 1135020364117164078) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 118760075100216) (lf 7986798679) (lf 7986798679))) (node (node (lf 5301739535) (lf 138549404860483) (lf 14496464932) (lf 5301739535)) (node (lf 1499191) (lf 7516569616) (lf 1499191) (lf 1499191)) (node (lf 12765696389844703002650) (lf 1135009369001164858) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980484285) (lf 1062977062656868447) (lf 16980484285) (lf 16980484285))) (node (node (lf 14429905047) (lf 878304192388087836) (lf 8560235103986494619698) (lf 14429905047)) (node (lf 1423172670715281436) (lf 837753097870065688) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1990819) (lf 14497079391) (lf 1990819) (lf 1990819)) (node (lf 3440913) (lf 972880882732335112) (lf 3440913) (lf 3440913))) (node (node (lf 10537361549) (lf 927841589735833654) (lf 8560235113882099269700) (lf 10537361549)) (node (lf 1035945575395639430) (lf 1134992876326354972) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 118757188689940) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244349) (lf 8560136003903971360780) (lf 3244349) (lf 3244349)))) (node (node (node (lf 40133315338247) (lf 3260781) (lf 846767993437601828) (lf 40133315338247)) (node (lf 32438747488267) (lf 1008926176385433690) (lf 32438747488267) (lf 32438747488267)) (node (lf 7718264915) (lf 7527109351664846848054) (lf 7718264915) (lf 7718264915)) (node (lf 70926621122665) (lf 909834883244310596) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570207763) (lf 13086818320) (lf 882796794214907942) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 123151745286160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101173917) (lf 1008923970718318656) (lf 15101173917) (lf 15101173917)) (node (lf 2056383) (lf 630578722407284744) (lf 2056383) (lf 2056383))) (node (node (lf 119307280507017) (lf 1134996726765027356) (lf 7748515317645549535288) (lf 119307280507017)) (node (lf 516151) (lf 963853888912949272) (lf 516151) (lf 516151)) (node (lf 129757943210180) (lf 945860934235734024) (lf 129757943210180) (lf 129757943210180)) (node (lf 3490077) (lf 8560199052099731406856) (lf 3490077) (lf 3490077))) (node (node (lf 188431) (lf 102265521045562) (lf 118760544305222) (lf 188431)) (node (lf 99740291179273090748661770) (lf 1116978477548830748) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980484301) (lf 111057050353700) (lf 16980484301) (lf 16980484301)) (node (lf 3211591) (lf 8560235083095773691916) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3408201) (lf 118756651991052) (lf 286725)) (node (lf 1319067) (lf 1135009369000796218) (lf 8707809069770579001418) (lf 1319067)) (node (lf 113813212455051) (lf 100060390408238) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584211023) (lf 127556167467044) (lf 7584211023) (lf 7584211023))) (node (node (lf 40133852274697) (lf 3441009) (lf 909820588183601188) (lf 40133852274697)) (node (lf 12550758539) (lf 123156241973344) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020456222074355730) (lf 927841584031465526) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259417144) (lf 1044942878508122180) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 82814444134824463330082835) (lf 117658683621392) (lf 972888581327110182) (lf 82814444134824463330082835)) (node (lf 66524816023607) (lf 119852807815184) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553499271324) (lf 1117015860944044096) (lf 138553499271324) (lf 138553499271324)) (node (lf 9445859000902036996286) (lf 6789068426640514777096) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 119307280490633) (lf 107214597963822) (lf 7748524324844804292664) (lf 119307280490633)) (node (lf 11806208975238779568160) (lf 7896125281440327368728) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449927719) (lf 1062924286098661384) (lf 7449927719) (lf 7449927719)) (node (lf 3473695) (lf 1062968268442927112) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597575) (lf 3440975) (lf 7231871355800711905300) (lf 1597575)) (node (lf 4362346521) (lf 10939662400) (lf 4362346521) (lf 4362346521)) (node (lf 1495237412451287052) (lf 112155286831150) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1990771) (lf 1062954526560845862) (lf 1990771) (lf 1990771))) (node (node (lf 10403029131) (lf 3375485) (lf 1062950674377408548) (lf 10403029131)) (node (lf 11142112669538808283150) (lf 83567715745808) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12617996332616565440534) (lf 9150512902146787754038) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8255332411) (lf 108859436556358) (lf 8255332411) (lf 8255332411))) (node (node (lf 1677893637) (lf 107212584632344) (lf 972885283060613162) (lf 1677893637)) (node (lf 16711622809) (lf 702645109048705048) (lf 16711622809) (lf 16711622809)) (node (lf 1585337444088922144) (lf 1135026961187029064) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 141304157634784) (lf 7231871349203642138632) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 6107389979) (lf 113254932529187) (lf 972885284268572732) (lf 6107389979)) (node (lf 6778593349) (lf 85766202310684) (lf 6778593349) (lf 6778593349)) (node (lf 66528037642341) (lf 891817738975625228) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195179) (lf 118756651335692) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 8560117993903508357140) (lf 4630683653)) (node (lf 1466531) (lf 7516782659) (lf 1466531) (lf 1466531)) (node (lf 1679501) (lf 927853678659469358) (lf 1679501) (lf 1679501)) (node (lf 8389599349) (lf 891817741525762098) (lf 8389599349) (lf 8389599349))) (node (node (lf 9887797112474035109892) (lf 10939293712) (lf 118760543928356) (lf 9887797112474035109892)) (node (lf 16308986035) (lf 1116978477548142608) (lf 16308986035) (lf 16308986035)) (node (lf 136904298930391) (lf 1008908577555415098) (lf 136904298930391) (lf 136904298930391)) (node (lf 70926889558125) (lf 115461539659858) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5838659603) (lf 981891931351760920) (lf 7453367409167124955186) (lf 5838659603)) (node (lf 138001260109995) (lf 1116976278525034520) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 8265123247394833252438) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 7231952413996934955016) (lf 3178761) (lf 3178761))) (node (node (lf 33537319477261) (lf 136352529055790) (lf 7748524331441874059332) (lf 33537319477261)) (node (lf 98531217821735768226848834) (lf 837755296893321244) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8255266859) (lf 105013292859412) (lf 8255266859) (lf 8255266859)) (node (lf 3473719) (lf 8707664920497642422284) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10134560903) (lf 3195235) (lf 972888580119150612) (lf 10134560903)) (node (lf 1035927981061849222) (lf 963883583041880142) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092016033906830) (lf 119854284357678) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130775) (lf 882810542942093372) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706443) (lf 89620666875920) (lf 7305676356389798494246) (lf 13892706443)) (node (lf 30239992635415) (lf 918834384642424848) (lf 30239992635415) (lf 30239992635415)) (node (lf 16846119115) (lf 7516782656) (lf 16846119115) (lf 16846119115)) (node (lf 1007735) (lf 129750157590623) (lf 1007735) (lf 1007735))) (node (node (lf 18143619751945) (lf 107212853280796) (lf 1044932977870307378) (lf 18143619751945)) (node (lf 16980091067) (lf 9297996766251510611992) (lf 16980091067) (lf 16980091067)) (node (lf 7047258181) (lf 105012487553032) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 7748515291257270468616) (lf 3277077) (lf 3277077))) (node (node (lf 12684894365) (lf 107214598438966) (lf 118760410087492) (lf 12684894365)) (node (lf 1477237857281687620) (lf 1134992876326420508) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 62129722662989) (lf 105014500835364) (lf 62129722662989) (lf 62129722662989)) (node (lf 3440961) (lf 972885281047347212) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548871) (lf 3162443) (lf 801722100888141844) (lf 548871)) (node (lf 1269911) (lf 4832387136) (lf 118760812740682) (lf 1269911)) (node (lf 120410416439435) (lf 100063074762798) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 12818743332) (lf 7449731119) (lf 7449731119))) (node (node (lf 9740205143287027277828) (lf 3539313) (lf 882803388063301668) (lf 9740205143287027277828)) (node (lf 1548459) (lf 1135030264486920288) (lf 1548459) (lf 1548459)) (node (lf 1089988771729391762) (lf 1116992771199598646) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136904835801273) (lf 107764958265412) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161191059) (lf 123156241842192) (lf 1062968270456193062) (lf 14161191059)) (node (lf 1405189058732695606) (lf 1008918473160097808) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 778331) (lf 1135043453861691456) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 972858892499451912) (lf 8658067553) (lf 8658067553))) (node (node (lf 7969822190145161576596) (lf 107214866432046) (lf 972888582535069752) (lf 7969822190145161576596)) (node (lf 11806492703664705568800) (lf 9150503878454858579992) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577798375) (lf 666609717040283660) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 1062924286635638792) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3162451) (lf 7231889370199221420052) (lf 1335443)) (node (lf 6510092321) (lf 138549404860480) (lf 6510092321) (lf 6510092321)) (node (lf 1679563) (lf 123151745286190) (lf 1679563) (lf 1679563)) (node (lf 7986896947) (lf 860288695306485802) (lf 7986896947) (lf 7986896947))) (node (node (lf 11476885643) (lf 3473789) (lf 909830483788398628) (lf 11476885643)) (node (lf 1466419) (lf 981868287690473488) (lf 1466419) (lf 1466419)) (node (lf 135804250415315) (lf 9150593966940080570422) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599019) (lf 1044946177043005514) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312403) (lf 83567178965016) (lf 7748524317148222898218) (lf 10537312403)) (node (lf 33539064422427) (lf 9150287705672744402968) (lf 33539064422427) (lf 33539064422427)) (node (lf 1843361) (lf 136347495825480) (lf 1843361) (lf 1843361)) (node (lf 3219847) (lf 6789167505832317108232) (lf 3219847) (lf 3219847))) (node (node (lf 14698127515) (lf 119857706909742) (lf 972886383780216892) (lf 14698127515)) (node (lf 125907840311429) (lf 963856087935991836) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282160193960349040712) (lf 945860934504169484) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326251) (lf 7231871351402665394188) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3473755) (lf 972880883537641492) (lf 13221568645)) (node (lf 1315106069256880132) (lf 138551552344136) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15906480269) (lf 112157702848558) (lf 15906480269) (lf 15906480269)) (node (lf 2023543) (lf 1044940128856637490) (lf 2023543) (lf 2023543))) (node (node (lf 10537246853) (lf 112163272884259) (lf 118760812396580) (lf 10537246853)) (node (lf 12685041813) (lf 4295344144) (lf 12685041813) (lf 12685041813)) (node (lf 136354476007638) (lf 8265060181606887161914) (lf 136354476007638) (lf 136354476007638)) (node (lf 14020102025499227619436) (lf 129756868476991) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10268893319) (lf 107212585173016) (lf 7453376416366379712562) (lf 10268893319)) (node (lf 9224227824150619963546) (lf 819738699897421848) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 9298276025712291807322) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 972878683709046792) (lf 3178765) (lf 3178765))) (node (node (lf 10478020867438799962132) (lf 138551552344110) (lf 891820486144081988) (lf 10478020867438799962132)) (node (lf 98531217821735768159698950) (lf 837755300114546716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726091) (lf 882810540257738772) (lf 15906726091) (lf 15906726091)) (node (lf 3326265) (lf 7453313345080875483148) (lf 3326265) (lf 3326265)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 8707809040083765051412) (lf 13355835527)) (node (lf 12416508041) (lf 1135020366734786638) (lf 12416508041) (lf 12416508041)) (node (lf 1687756) (lf 1117015860944044078) (lf 1687756) (lf 1687756)) (node (lf 16577781975) (lf 945860937725395004) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035172900632860393480) (lf 100066497314832) (lf 972878685722312742) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 102258876825616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101288653) (lf 981896874993221696) (lf 15101288653) (lf 15101288653)) (node (lf 115457138689183988937637950) (lf 6936606350433440595976) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330428900450345598996) (lf 963877533110681628) (lf 7453331383668640809016) (lf 10330428900450345598996)) (node (lf 1548445) (lf 981868287690801176) (lf 1548445) (lf 1548445)) (node (lf 7315693605) (lf 860285394489851912) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 882780301540491272) (lf 3424537) (lf 3424537))) (node (node (lf 270363) (lf 107214866481210) (lf 7748542346939895201862) (lf 270363)) (node (lf 1663051) (lf 918820093407363100) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408012) (lf 105015977410596) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3547567) (lf 972886380558991372) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 891794094777729044) (lf 1106053)) (node (lf 1564823) (lf 113260637044800) (lf 118761349611602) (lf 1564823)) (node (lf 8634004080183119200394) (lf 102259413696558) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856946281) (lf 860288695038050342) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1138699) (lf 3252619) (lf 97864319909924) (lf 1138699)) (node (lf 15906201741) (lf 138551552344176) (lf 15906201741) (lf 15906201741)) (node (lf 7852417045) (lf 1008906378532159542) (lf 7852417045) (lf 7852417045)) (node (lf 1121531562716496056) (lf 945864786217418822) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14161240211) (lf 13087146000) (lf 7231925411090868355114) (lf 14161240211)) (node (lf 12416639129) (lf 1008923970718318608) (lf 12416639129) (lf 12416639129)) (node (lf 1827035) (lf 1135019264605519944) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 846751500763168776) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269787) (lf 13086752814) (lf 945857084602859576) (lf 1269787)) (node (lf 614467) (lf 1008889886931681304) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 860280996711710732) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 7231790286609372577804) (lf 3326245) (lf 3326245)))) (node (node (node (lf 872488965) (lf 3342675) (lf 7453286327881157722132) (lf 872488965)) (node (lf 123156108116120) (lf 112163272884296) (lf 123156108116120) (lf 123156108116120)) (node (lf 112713566560397) (lf 112155286896686) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880275) (lf 909832139498405930) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 3383707) (lf 103361878130724) (lf 1155085)) (node (lf 11289920815357227327522) (lf 1134990677302771728) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 135804116164807) (lf 102259413745722) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 111063493148746) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312389) (lf 107212584845336) (lf 972888581595545642) (lf 10537312389)) (node (lf 67623924949019) (lf 83567179055128) (lf 67623924949019) (lf 67623924949019)) (node (lf 942181) (lf 8265123241897275113548) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 972870987127537672) (lf 3285391) (lf 3285391))) (node (node (lf 14698111115) (lf 123151745310766) (lf 8707773033276978577468) (lf 14698111115)) (node (lf 125357547602052) (lf 1116978477548290076) (lf 125357547602052) (lf 125357547602052)) (node (lf 16712016101) (lf 118756651819020) (lf 16712016101) (lf 16712016101)) (node (lf 3506479) (lf 747674511742386188) (lf 3506479) (lf 3506479)))) (node (node (node (lf 882786900221427845) (lf 3375457) (lf 972885281584218132) (lf 882786900221427845)) (node (lf 56628540203047) (lf 112161125695564) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920488879339945998) (lf 1008919572671741998) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121147447) (lf 891817741928415288) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973579) (lf 123158389325859) (lf 115456506216484) (lf 1140973579)) (node (lf 12349489300) (lf 117653515911184) (lf 12349489300) (lf 12349489300)) (node (lf 1117015867454570648) (lf 8265123232001670463546) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980598973) (lf 14497079412) (lf 16980598973) (lf 16980598973))) (node (node (lf 14429642899) (lf 89620667023388) (lf 972888582132416562) (lf 14429642899)) (node (lf 68723839311931) (lf 8264961083723387158552) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 12818571300) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 7231970428395444469768) (lf 3326221) (lf 3326221))) (node (node (lf 86322065875085) (lf 107214598045750) (lf 8707773037675025088580) (lf 86322065875085)) (node (lf 1035945575865442498) (lf 1008892084880932892) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846250187) (lf 945860935041040404) (lf 16846250187) (lf 16846250187)) (node (lf 3506491) (lf 7453331359479384997900) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7305658333200028598407) (lf 3342697) (lf 1044916485195890708) (lf 7305658333200028598407)) (node (lf 1908873) (lf 117658683834454) (lf 1908873) (lf 1908873)) (node (lf 6107619411) (lf 1135043453861691438) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 105015977869372) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971768328) (lf 10939269136) (lf 972885282792177702) (lf 1224996691971768328)) (node (lf 135801968418983) (lf 1135009369000722448) (lf 135801968418983) (lf 135801968418983)) (node (lf 14698520733) (lf 1135019264605519936) (lf 14698520733) (lf 14698520733)) (node (lf 2105535) (lf 972854494452875272) (lf 2105535) (lf 2105535))) (node (node (lf 84122774184073) (lf 85769423708188) (lf 846777892800528440) (lf 84122774184073)) (node (lf 1564735) (lf 1134990677303099416) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 891817738707189768) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 8707754990291166740488) (lf 3391773) (lf 3391773))) (node (node (lf 221207) (lf 927848738104918074) (lf 8560235114981610897478) (lf 221207)) (node (lf 50033081278475) (lf 9298122869240100470812) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726093) (lf 108864469516324) (lf 15906726093) (lf 15906726093)) (node (lf 3293509) (lf 972888579582279692) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3440973) (lf 1044916484390027284) (lf 1597573)) (node (lf 2214830097) (lf 119857706909760) (lf 127557845287016) (lf 2214830097)) (node (lf 42336231399437) (lf 102262098051118) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792662171752) (lf 909832139229970470) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5033271307) (lf 3506553) (lf 909828284765110308) (lf 5033271307)) (node (lf 15906349197) (lf 83565970915344) (lf 15906349197) (lf 15906349197)) (node (lf 1531287650483863572) (lf 8265060179407863906358) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 8389615731) (lf 1044943978019749958) (lf 8389615731) (lf 8389615731))) (node (node (lf 1677893651) (lf 138546787147792) (lf 7453313361573549899818) (lf 1677893651)) (node (lf 136901614297241) (lf 136347495825424) (lf 136901614297241) (lf 136901614297241)) (node (lf 193522637217886) (lf 117655261069384) (lf 193522637217886) (lf 193522637217886)) (node (lf 116061638501487749844697152) (lf 118756382900232) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 6107144219) (lf 112155286683683) (lf 1044936276405190712) (lf 6107144219)) (node (lf 1663171) (lf 1134990677303492632) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 860288693293219852) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260711) (lf 828739301008506892) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 7305739396888977145876) (lf 1409392645)) (node (lf 352291) (lf 123156241842248) (lf 352291) (lf 352291)) (node (lf 1679557) (lf 123151745351726) (lf 1679557) (lf 1679557)) (node (lf 16309182643) (lf 1062954526829281322) (lf 16309182643) (lf 16309182643))) (node (node (lf 42333143965709) (lf 3506559) (lf 118760409694244) (lf 42333143965709)) (node (lf 12550856883) (lf 85766739034128) (lf 12550856883) (lf 12550856883)) (node (lf 8191327264458147414166) (lf 102262098100282) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298289549712696230074) (lf 1044950575089516626) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1677910023) (lf 918841536568459288) (lf 1044928579823796266) (lf 1677910023)) (node (lf 103916399648939) (lf 963853888912736280) (lf 103916399648939) (lf 103916399648939)) (node (lf 876611) (lf 1135019264605814860) (lf 876611) (lf 876611)) (node (lf 3350935) (lf 7453286321284087955464) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 7516741678) (lf 118759873216572) (lf 15944730714125)) (node (lf 56630151028807) (lf 7527091322972686172188) (lf 56630151028807) (lf 56630151028807)) (node (lf 8255283307) (lf 1062954524816015372) (lf 8255283307) (lf 8255283307)) (node (lf 3227955) (lf 972870987395973132) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 972886381095862292) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 1117004865827602499) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893197967) (lf 1008923970718318638) (lf 13893197967) (lf 13893197967)) (node (lf 7986798647) (lf 122610043519032) (lf 7986798647) (lf 7986798647))) (node (node (lf 3154239499) (lf 83565232717840) (lf 1062977062656868388) (lf 3154239499)) (node (lf 31339772796967) (lf 136347495284752) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765696389844702937114) (lf 9298276008120105762874) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1153060609606910140) (lf 127551134302271) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 7896026202252887867526) (lf 89620667170844) (lf 8707809056576439468082) (lf 7896026202252887867526)) (node (lf 1423205656265465914) (lf 837753098406936600) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 8929278100447367282850) (lf 12818743391) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 8560136001704948105224) (lf 3457297) (lf 3457297))) (node (node (lf 88521223348365) (lf 963877534855512118) (lf 8707809066472044118084) (lf 88521223348365)) (node (lf 57729259987013) (lf 918820090991411228) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 1044940126843371540) (lf 1941613) (lf 1941613)) (node (lf 3277117) (lf 8707709956493916209164) (lf 3277117) (lf 3277117)))) (node (node (node (lf 40133852209159) (lf 3342701) (lf 882796790993436708) (lf 40133852209159)) (node (lf 58827831894059) (lf 119857707090010) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107586579) (lf 8043618185729653817398) (lf 6107586579) (lf 6107586579)) (node (lf 66528306077753) (lf 945863686705791044) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422740499) (lf 112161125400592) (lf 7748524314949199642662) (lf 3422740499)) (node (lf 9076653869361651826838) (lf 7516717072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980385949) (lf 1135024762163740736) (lf 16980385949) (lf 16980385949)) (node (lf 2023663) (lf 666607514057605128) (lf 2023663) (lf 2023663))) (node (node (lf 88520954912905) (lf 1134992876326379548) (lf 972885284000137272) (lf 88520954912905)) (node (lf 516143) (lf 1008889885857742872) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 945830694914506760) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 8707773004689676255240) (lf 3522845) (lf 3522845))) (node (node (lf 778263) (lf 107214866874426) (lf 8707908146763358076998) (lf 778263)) (node (lf 99740291233316286277107722) (lf 1134992876326748188) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1135037413930598604) (lf 115461539381284) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3227975) (lf 8707809035685718540300) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p36685 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf849218f4f21a23f4293ec02d0a8e00a424884db072615842a1809700420f6c22883fb101e1cac3c6922d2145490e1f092431e9d49ee2a3802d00524674936c493232649a62708490a4cf1264822525b901e228c3f8525988b60f6a92ac2771e9d492e0168019087e0eca921c1b709b6008400c8095012e397472f817f02ee086c05680ab231e44841cb823f0b92490c8bf924b0ac215ec8cd90a3084201041ff824d101e228c3c6524b805a00641db52438b920e5c20f83ff101e1cac3c690a32483010c11f8575049943460108019014a3eb404a508f8726126482280290032397472f83ad008600f47e88f4f03d2029409c8fad82fe05dc10d4eeb8ab6151c92c4df58ae609424ccc67302ba1302448c223040a148c3c088b710ad20c645488ab0eb51d9e3c988810ecd205e40788a30e9d1ff6343872f8ee2218444f45f38b7217be345868d0e0d08061cf8200866317cc29a85ee8403176c05984168213042c084821a80030004100872f040200f401d83308f7f0c1c2d8479b8b6222443cc4201807a00ec01b80351f463eac004c4410e81000610080db0106020406e80d5006a499c0008fad00111cbe221924a8013111c01e803b007240546f88df5006a20c492187a70e5e1e6c3fe926d21a241fc85c839d000e2ea2000c00108860022003c1d703be032c10d8109000d002601a839b076a15e49344001807a00ec00480031062170c92187ad0e76205c000841b08664902000c03b007a20c492187a70e5e1e6c86087bf000249f2003c24301a600cc0eb8eea800300f401d8039202a01e401a8007000249ec12e90b90afe0e742dc847304ea26645d48b3903be032c91c84cd03251efe01d803d1062490c3d487330f7e4954860925b2116423c93e4eeb83be3baa847c03d0076423c418527d84da41fa3d1c151062e063239fc73f0f4549ee00480070002162c12e83cb24f31e84400c855100149de3778623116a49d645b8882a4e7228c407527187360ee2937c72b0ff549b600380010b0a0972845c007000a422a935c7fb1123228c4374745853a436a100c20124ce110c3a247db8b8617048434745806a08043a0c39b0765127e45187a48403499c01e803b04020cc614e90c28403036c24f9267007600f401c808303f207cc01b92551062490c3d2872b0fb621bc43c8891039a1dd43bb87450e8222d43f290c50b86158c36685eb0c32185c10085b10a761932100c203040207cc33f8679071e1bbc198835ea4cf00ec01b803d1f4610fc01b803b007a3e8c925c39b006a0eca921c0070006170c141483386221f3e39f87ce8e6f1cdc41950d180120004438c58307951ef63978870893f036c06e803b006a492c24f90d124be1ef2868d24b037a00d492e924b007600d40048007000615e42bd90df0b86110c14180d30f5a02a439d90d1102e100426d85050a52436224fc49f007a00ec83f826d2181422e195862b05751f0639b87c096f71cbc3fe449f81b6020c04080dd007a00ec01a80070002127c845858504ba1e64395886f16f620c47d6c39b24cd2dee01e803b006e00e401a8f911f460e6c1db839b0ac216c47d686770cfe3e7c7d3818907662dec23484d8a11700f401d803524961ef492f8831852242123dec291211514ce3cd88a50f79127e06d80830406080401e8039000e000c00085330b0a09743cc879b0e561cbc43787a710620a0c29a853d0b8617142e385c90b5e16c43898621110622143a28741109622d441c86ef0caa19e424f453381b6020c01a92432496423c935925d007a00ec00380030002495414e90c30b860a0c3d287a70e561cbc448879b04ba14cc29d857f0b7219dc612835b0c9a4312935c03d007600d492e90c0a11f00f401d8039000e000c00085470a96158493485790aee496c847901524aa430c08685c30d9a0a0c3d287a70e561cbc3ed88910f36096c12e82dd0a760b24166832921361934183835ea4d3152401e803b006a4304933c443076549961fe9263a4a21eb2925c03d007600dc01a924b249a3e8a930c5f1101e228c43c52578e1a188a929c8a50f35490e06d80dd007a00ec01a80070006000492b825d0f361cbc3d3881105020cac929924324aa497e2bc925ca4af00ec00380050006000429c853b05061e9c3d487ad0e5e1ccc39d879b0f7e205c12d82df24a6495c19582baa4bb0e6c92c525b8af2431292bd2572485496622183b4a4af0a6413a9098a4ab0a648555243853242ca24fd243093d494e01e803b006e00d4004800324963e8c929839b0b860ed420d842d07fa3e92920c3fd2481494e9258fa31f560e6c22083b4a4a31cec40b524fa02a426c16890aaa49b0e6c1db524b9f4615e47d4524991461e62923c7bf248b225c3d45243840607e4004800509be121a920c443217548fe42e923d91161d7a0abc15702b600ca91dc15902aa00ca91cc14f029a00ca91bc0db01e90e361bc838c8e87182438c850f01b608b4292885710ba1d143a1884b0ebe222426f80f30842188291ac0ab051946460d581af083145ee91a9191084645ea91ac421083e460a919c423234948c612180270aa2099a917c3df07ca3dd2916c23b049948ae23b8a50a4531bdc37881ad0699489e0368eeb80e2086a774ceeb1dd200dc01d8f909dd33bac77f80411dd13bae01c803f008a3baa912c22f0715) (ReplayFast.packedGroup 6 0x1bbc0cb869d069d4ae6304837f01b60aaa95bc70d0d4217a43698621256b22a44558884a5671c441c545258a1a1c64292400781a2032c003806d00654ac601d922ca4cf15ac93352af8ade170c11f809d25320a0c956c49f0f194aae05182828f77228c3dd4195832a15cc2b791ec832b430c2b590c483230644104819485df0df417752a98e561fca847c379211d4a9e01e83aca54b1f8c951c8b70f614a862868525039a4a7e42c877791561dda94ec15303254a5e3119293a4ea208a944c6af0d5a157a943c0a9082d4a160fc80f2a507067c26f52598c12188a925c0a90831450e3f5885f90c2217a847c22f071d21ee35581a706710ed602a83b4901f15048a185f0849f15a412747fb8b16018c1e64799a45a1d2604587338f1e1cae4528748849b1e6412691990af245fc2bb919b0ff609348cc919d0e6645cc3c6872b101e15e48bf857723364a0c7e883930a92151c9498493211e464c8c784910b82136c1ff80a3052a4482399c7910e6621ec12691990af245fc8ce857723361584366924b0be2423c2e0918ea49709348cc919d0af245fc2bb919b083a423c8c747fb883a1fec8c752438096034a3fdc24d233215e492c917e8f3309348cc857922fe4a14851473b883e1e62126c24d1e9e428c9439243231e158439d857b2336170491687910e6621ec3fd85f108423f4414c924b03d20b6a925c24d1e9e4a1c921918f0e7615ec8cd8561214648b43c8873310f617043fd85f108423f44029841b2496034a940c16101191fee1268f4f21464a1c2b0873b0af6466c91687910e661d4c3c6872b101e490c8c7919d0d9a45cc3fd82991fa11fee36085c1072e027c21083ff018e136c0de92968e7709347a790a3250e15849169289049a3d3c8bf83e50b4215f49439243231e0e5c8ce85610f2a1cec3fb83ad0836107c24c84930ff63f44822919300a207a494084b90272064c11a85f90a154a268bf919d0a92151c24c8493208a464c940848e8ff709347a790a3250e158493e872b049a3d3c8c4805f22fe0f949439243231e0e5c3fd88710d37114423746978d361bcc34b52878076428a921d2430a9215149438393072a45fc8c4842d08b6105a943d243049a3d3c2b085490a8a49648bf90a3085a105c916878d0e561fec944845b07c64622936c33124d31f743c85259a33a423e24c8493208a464c087908ea48746740149243211e45fa921c24d1e9e02a47e880370166448411f8029004246742b085490a8615ec851919b0b8648b43c6872b10ca490c8c983990c5215042c192592311490e2a4854724d1464693787f0849b46448cd824d0f330a747e8424d8f3246448cd857b22fe0934014919d083e463c847c5490a8e49b23ccd191233615848ce824d0af645fc921908f0fee1cec3ca90a30f3248b2847c393075a010c7e880a7211d499e36685f0a323177c12685a1249615f28a1c87911462192126d19d0ac2152c2a48545049a428c11d926722fe15ec027919b00664a748228045228609ac877858523221e343958865250e0e5c2e08540a50f463c21a9286a28718a431591930232450a943d28708314a76126854b0a924674851926722fe013c01980f9047615842a2810d228618ac125878d0e561eec15d8329253a0a34890529da14608ec8ce824d0a961524933917f009e00cc08691430c5615842bd919b04961e34395810f232621941cc85c30a82161494dc26b21dd092e11d824aa53308ec0208250a52f10fc28452958b8217b2940d2812339499e8ce9295009a499a94ac24d233a152c2a480332527126482292818926043c8c9508b8b8617b23d2c6cd06610ece118818e849b093485180411fa21e648cd83b3053245ca3ccc57b214601248bf43b387664484126806b2312160c03490ef00b2008c85185c3000608f48ce85610a96151c125878d0e561e643d287bb04be0a1484582dd06520b248a143b3849a01a4877823d0ac2428c024917f0af6466c1d9824a8feb0eb42f887f50fbb225c43d424d8fba428c03490ef047a15841265191847a4a023eec02300b201ac8c4929322fe15ec8cd878d0e5621943d2879900d243bc11e8583072a005c8ce85610a9615242a385451cba097c16e87dd2242170c2a0862b22860b241948285013a028c7e8918f086e034c20c919106de1af41a752938f1a1cac3fd8583072a46742a4854707be0f342518493091e464a3eec06b2312160c3c6872b00b21e5439d87f70ff60e542b083b3233615ec14b85fb22fe3f441ef83cb075a114420f8201231d0ece2a2854b00d646242c1806921de1e34395823d051a1e4439987dd10ca0e5400b85a10ac215242ef857d252615042e0918f085a0eca949c32900ce01940118017233a397472f862b22860cfc1a2917305b6086c366836102fe06f409c528580924a12948c7f70e764a3e3ca922ca51b07a4945c05101a54a26228845b2312160c02f83caa50f125c2709192a50b15849165283a14601048ce823b0ac2094421183930a92151c3c6872b101e126424990452326043c24884db09c2463c04f85c107fd4a062b08251214549ee339815d05f9490e921927b231d490e9218e5d1cbe010c023803d1fa241147a790d1814e4342921d243233949fe407872b24fb1e3491652438a8e00b40148e5d1cbe12642499045232612440db927d2312)) (q (ReplayFast.packedGroup 6 0x4c8e3b887eaa6430ef41f5531f833e1a8423b84dca63b149c98dc85f11194c663b180f4a62f208c3ac53158c1e0ab297bd23d0ef54bc635084dca5c308540c952d591262162968d313259f48fc07a52b38f521e1a955c7af0f114a9e0a1816ea543219c42b528380ca019c10d52658e721e1a91bc20510d5489607986210ec71d8c4474df581ba03d23ecc7d910c5230e368856b0da5196e1c0865a800f014400348c18ae249f245fc23f25c1224628688908feb0e4c3fa48bd8caa4bda45dc23d259d22e61f192d4916f088c950479980761e62291c7150a4522ae28792f09153028c93243b9873e0ee2452c37f25a1228e1bc92b2913b0e4c95348978b924aaa445c50f250521c61ca887090c301146fa48558ae648b2127c23b049d0ad612082b4849308ec124438f86f20e3a155c37f05550a1611f8284850708fc1414401872e1002428c22b246d0f1e1ca83c6879b0e541e642f186fa0bc212fc23d04bd097611e825c84b708f412d42ad86fe0ab2153c37f054d0ff61cb83fc85530dfc1544281847e0a0215ec24105790aee12082ba856f090415b47ef86f248921c5c37907150e261bc8388870f0de41c343ad87260eb21e4c39507910f2e1ca83ca879f0e541e744878732121a26fc50f09bd115e28984568f031fbc3c047ed8fde1fb23ecc7ef0fb11ee63f787b88ee71fbc3b947638fde1d8a102c861040920f6430883c8efb21843be482190c22082415c8611055203643088508ec321843b047e190c220323b8c8610ee100563f080148f2f1f843cb47578fc21d5a3a6c7e10e991f0e3f087c28e73215439c475590aa1d5241ac8551069222644588889053222c414480b9116202a3dac88b0f6920ee44e883a908722744214809913a2022083c8ab020d224e45588a8909b22ac4264839915620e240ec8ab10391f4e45587d290cf22dc433473d916e1cf2425c8b7109520fe45b883e904722dc41147d1916e1f42440c88111251f7e44087de8f9b22043e6471f912e1c7a409c89710251d4e44b87528f9722943e5478b91461e2a394c8a30e5120be451882e8e3f230c38f46ef917a1bba45ac8c10ddd21b645c86ee90d722fc377486991761bba433c8b50ddd1506434854090cb219c2a0478b90ca15023c4c86d0a811e1e4358540840b1e2410247858f0e08123c0c78b04091d963c282048e7b1e0410241078eca041a00ac73d00291ce639c80148e6b1cd400a47318e620052396c72d00291ca6394801484a308ec2b58250867b0dec19e433986f60ce219dc37b0675137628784dc8953144425444a78a22129a255c51109551166289845887f70e5c1fd43ff872e0ffa1fcc39707f1147e286851e8a4314342905305845e4c12977c38125dd0ede1cd83b6a577146495d52db87024b6a2cdc3a10b354c4e1168524a11f1c7484747f78b921fda925c39f24954c462b7929890f70dec43d5287873e4a1a3fdc3950ff53bae0298eea876b0e6c1da525d80a64972987c579249948d602a874088cf146c23343b187360ec220ac39f0829104e1cf841285f70e0c17d42ff87060bfa180c3830601122e1d0848a86a30e041a8434b87020d2a1a4c3810691099e12182668a2f091491a448d874212321eec39d07b9131628c84c48987146426144c18a32130217cc38305f10bf61c182fc8593091c164428d848a0a321edc39d07b50f5e1ce83d687b30e741ec4417873e105a20cc39f083112461d08490897b146425e44bf8a3212fa276c51709d94c1e18f9306933314644cc527b870649ea92fc05324bd4c3642d876f913a1dba985d09b093242a2984c775039d1e0e3c18204a5ff4bfc888484790c2211a3e2c89d0f89442e814910aa60f0e0c334815105f94c16286871d0a454c0e38e812525d24a7c97e530186aa4bca835d06b092e124c82b506ba0d612648ed448f8742123a97fd0f7093240aa814d2ff2052126487a52ff892e124c81352fd84420d5497dc19d039d4be624c849723b94bde38a851125e211dc425884d116e22ac42b88410a4607c425452f5a5d2088c43181cf0eff1fbc3bf52f3845e4b92978c1a70d5611dc26e52ef8d660d2a293c50d0a4d0ede02783b6a5db0e0c0a882f8a5d7216c44dc89d11354ba628682230a453fe620e84231ff1123e31f848ea5cf06ac06581eca21740b4885849521f9123e08c848ea5cb143438e852322860e321a6c38106994b8e103820f03194b862e1809d0a820a0c43687af8fc21eba1dcc4350771166e08784908b2f166c2cb87068573090415c52df8462063296ec3a1021e123a96dc6b306994b6667a8bf106aa334a96bc3a1091d4b562c1805f0b62023443a874b90aa1d2a969c39d0b220f6a93ac6230f6349d43d852d181b60ab2967c5890c5e0ba42a0825f0e7e21b21a7c381069d4b361c086b3069d4b2e27f850108e54b262b385b0a58f08fc04e8280a58b08fc04e8284a5874b0c8f183e323914b0e1f283e123f14b067e881691f354afe37c86f10d314af638686d0a577054c2605265872e172493287f7847e028c14247a990aa1fda3b4c207041e064a3afc8550ed1196e11687190a1a18241bf80db0652215c42e88b711161e043d888b50ebe222495c82ad01e603d4310862304f6161402e809d006e170c2b182850f5a1ea442a88970e7221a43ce80150a82097c0a2865b040a) (q (ReplayFast.packedGroup 6 0xcb671483530012046ca3d82d88013379ca2f8e250ad2372470b830305a20b3470c8e150642092c3c987df00121744195832d1c2517461c0838318f22d741ae940f028208743e4877102dd0cb66e48e171c52517c71280090cfa19e46f3856904961e443ee82cd1c2a0b4470c8d590dfa1bdc1bb827b0526389c36f946d28b61b3461a832d28c217aa004cde728be38942b4824b0f2622043ca87551b92385c1918e2928ca0b3470a82d11c320e04660864d06560d643668e1317b6389c2e88297026e00241468d951c36025c0598041018e107c70f548d8f26522e440864ca9130e0ca43cc0506122cdaa42c06b0129385e6f3945f1c4a15a470b824b0f261f3437b87011c521a4c33f8c33062609e403c8d0b1602182406d88a5044a1edc3b080f4a8bf517c714548385323862a2fd45f093251fc70d54658c56519470a547f887e51faa40c0fd01f63884a3c8e14a8ff126470d947d8af20ec2a3dd479092e3882a3cc381070651de08c863f059151d62e785fea8e315e4a37c04f24e151961c083830c4e18a416481191c41517e6e4946528be0a646ca545f9b925194a378e2728b6379c7148573059e38541a9931128be1e443ee85ed28e20a3c70954738a521362a38d3110f2a1d543c6849f00824abc962809d28ba0ccc30480c3043e22940e7877d0f6d51be14d9465a8ca3854987c38107060434164863f1c4238a42498e1b00aa4c3aa2dc5c328b6384aa36ce271c321bf41c086f71c521b7c3668cc2a8d7111c069546984925156a2a80c2a8cf000c0028285248e0aeaa2fc4231c3615e4a2f5465855e518e13a82d4991b342c1848c8ca8c3182415487b91169517e20d8423076a386aa2ec09d018d516e1c085bb0b820a340598e1ea8b30caca2bc5c3258951563a98790a8a7176c14654518af6112c1d8544f894612b470e944d87c6160c02f83cca8971bdc3808692a8930f7c2c192c8a88f12b496e5445895a510e2c883dca883126470d943f887e0ec2a1ec579076d50ee3048620a8730dec3518866a86f1c6c9a8c22b26a150d63f688b4a73b18f49ce54338d461b4aa18c52908d950be0228248a85b1954340539f81ca4e7a9f3c22d01ba4f9c293542b807615cca14c08d284f1ccc91652d58e1e4b52a12c7250d294cc6998838ea8470674a10c6a30671507e1b592cca83b1c74a0dc22d0a4d50660a186550951505e3cb8788a82b0abc16c534d86b24d32a09d23b00660b0417e54118c0e18823bdc8890ef5503e18481410cae0bc2a06c15d0989502e32a8682822f045c089821aa8134834802841f23c9501e0d6836503d950161c081ad0435500e0d6834ea757021c9d5537382964dcaa00c5b904f10cee19d87d38fa61f929e1d3c307594e961b693a4a68f1aac9a353ff835a4b6a9fec22b25721c6c95187e3071d4fee10f870d017e1cd29d3c867274d4a1610f87610efa4a129fcc0dd043e4fde9c493f5a47e03ca9f9d3a901e54fc602e825ea7df021c0b953ed84464e229ead3d5039d4fae0268094a7d3055417c53e788ae4f96414885ca7c703440f653e1911a18829efc15d09854f760a984c2a5ab149c96a86d0a7b7037406d8c5aa6e719841774827a6e6209a416c78110594f6603c80f4a5ef03d497b81cea7af4d2c0e853d58efa1f5a3d9c7d30f654f4e12988a4a69b0674351934d03a11d963b78764a7a301742c29264a79f4d2c36853cd833e13729e5c7bd10c94e5622c84570b064e541ff53c981861d5c3fc53c7850a01749e2c7390f594f0e2d893c18f7a1fca9dfc6bb05120d3a9dec04d250600ca9ddc04f0e814ee63b787e7071d4ede2cc83dca76b05440c753b383720d3298bd31708ad4ec64268858a75f0e340e893ad8efa1faa39ac5e9271904fe09f813d05721f0439a5381833a4e020d5c1a9035600ca9c0c35927014eae0a08172a75348f43c24825909a20929d3c8830c414e960d692cc8e87069c3558742a7470a3415053a18cd61c1a1f8c3f1273f183c22b539d8c721c1a9cdc60f05554e662d893978f7a1e3a9cad2510f0d4e4e02180c6a7231764146538f8e5249f29c6c0db0c1248929a0c35b26814c5e98b80f28cbf0d6432f538b81b603ca9c4c70f0a4d4e1e1ad935aa70b09ec95c5383843e4b929c0c6a306754dfe388937d871a4dee369937991261f929bbc131025600ca9bac82b10d54dce42184aaa53b132494e5371810e03d29b7c22f06a64b9298ed31d0c414db6304934ea6d7014c3a0534f8e364d3a9b4c76f0eb94d9e0fc9350a6cb021c07b923f0a4d4d8e9518758a6c308540c6535fa4760bfa9aec0e508b14d6e11092e4a6b31af427648c38cc2052c255465f8d4606741bd870f0446143442b88590fa21ddc449833b0672073c0e886d30da2230c04e85c30c5603ec05f85ed10f2127c3dd878b05060ae432f860d10cd4d5e0a882fca65b181c996535581ba11641f18622a6a7036c9a8c38d266203ca9a7d335264a18829a6c6d326971dfc459534983a24bdc0795347834e137a9a2c15105fd4a1694281d0a68715ec1d853418e220e3299fc60708ad4cf62ce83dca677067c35084dea67315bc99bd3110dc749a42f84625824a073a30fc6250dc6187a99ac22126671c6c1c653318ec21faa997c85f0f6d4cb606e8456a65748f407a53299112188a993c607077a1162992c7ed111d) (ReplayFast.packedGroup 6 0x3a3aa59c05f02d20232a50c3810706099c2a782c9021a51e471094b329423a5c24a8dd2a9673b0c24a8de0a9430e041c182670a9e0b2408680290afe1534a3c94a11bfe12546e354a1872608ec024824f0f1a1e543c7931724de1ea43de94a5075a16bca5585e3082e52843c5845108f20f1aa58ce211c8a391c6f58e510092093c98b94af84d635baa51d31724594a467109287a50e39e41f194aca50f3884730c3df07ca528a6afce211abe3a1c6efce9f1c0e3b6c024826b1b060f846ef8db9084639826efce211d3e0f840248ddf1d5e1074730d2911139377e7108e9f07c2017c02483831bbe48b400b878d04ce49bc9434ddf8152388474f83e100be0124134922d1cc21e543a5808d02d2034c0f48ddea50f15342bf928708a20f2a74dc09d018539ae29484729abf357c7358e9b295b09ac6ba4e9b9d3609ac6c24e9ba94a52aca4b94ad0b863a6aa56d4a52956529c3138635294152ae1358d78a9430124710838304d635dc6be83df245a1e543d483ad084652846b054a780920e4ca538241295321fc3c454a79c420e0c2bf858304ce01a46bb54a5883a0124710922d0f2a1ea41d683df294709ac6bb4e9b84d635b2735cd5f04d6359a6afce211abd16ce94883ac80170f940248e21292e38d42e1922d0f1a1e543c987910f1e127c3dd874b0f521f7c3ee87bd113a108c6d385b30bd209a414c8e571cd60cac1af8285001600440468305056916ce71094971c6a170c10b83830e0216bc2d985eb0afe19dc360826700b202340b08e9b0a52134c28184e10989525601e858307c6017c1ca8241083a17041d687f10ff21fcc937878b0e9a5252a50c4e10152124420c80230a9a099a438d4971bd2170c01e858307c6017c1ca824110021d2c43883cd011a114425181611c36380c27085291bfe134c31a86770f1621bca245317807a0f8c3ca87a9113a108c20e9316a93f00ec94853178b060f8c02f878d0f2a1e3c937874b0f7a21c4046808b0b5e089406e8617262d527601d878d049d525e1c094538bb602cc1464d5f87020ddc7478ea51abe383c772839300920f94a4b8e4129362274211841d1b863adc0549452a9371fe4a4cc797049d525e2c1805f0482170c916878d0f2a1e3c937878b0e9652563de8871079a18d4319862f011a16bc2d8860728321c4c423886aa92700ec127549180120ec41c1854304ce005c3a0548f8f161e3412553cba79616c2a41d3970b5d51fe2e1878aa8cb09b4004545f8b920ff2a2dcb8f261f4c3c651540f86461a629ccc54d082d4c3e182830919e9492e2b49399049d38a628980e50409389e5bd872c9c4b2a841838aa49c471ce43ca4e218706387e2ce807504cd387672e8ed70cfe3b2a70dc383082610542a6802104cd38662e7924a9bcf110c91a4dc9812a365601080d290ff1e5c916446b90fe023e3cb824a8013023c0048de708d6106c21f8445088e10bc70d8e271b2a387c2ba804928b64c4404f878d0f2a1e4493987550fba0ffc06385f1033e35ae110835b26821a3e9d681ce88d73864712808f1b92520470d8de7009215d491687950f5211ac71185291c3a4c3c710810f281e38a41d683e11ad601340c384d902721a3c0f582d4a81f023c6e48e191c4a520470d846b1c46388438282190b361384a074e21a8ca3882714c08f1b92520470d8de7009215d49168e230f26220437e87010c4e38a4320810f28be387c27085030a0a1b04099864d0cee1362235ce23011e37242358e191c4a379ca408e1b009215d49168793110214a4a2384ad0c4e133c2688e290cee04cc32686c10a1511ae70c8e250dfa084c711846b25a6116c70f84ed28fd11ae71185290dfa084c010948309da116c2355483a8fe387c22d8414a90315e41da547f811e37246f38529246a141470d81bd03d215d40248d95245a107ca3dc09f28db1e543aa80c69c33023c6e48e191c4248d470d9465892638a2a27c45b040138667118de70ad2023c6e4944f076a386c024922d0f2a1ea43c6926f28f2043c2948e19075a517c70f84e10b3612342aa84a3095a104c70e845128c3160c1e34e19811e37241ef83e51c3a35aca23854f1c31517e0478dc9083a107c7138d9500a207a409c850b03121b7416a544f811e372438282190a8e166c2708e23288e503e2339430811f38a424c84971c46386c710808f0f1a49bca3f8e25281e151c21f87412776006c6b5944f25ad5106270924aa81f51047144e1987be387470bc4ad1c2b01ac1ee4e13814617241ff4d59813e031a418c52909a51f2625686798a521342196c01b0052034a071c41b0ba1023ea178de68013002419694828013002407194511c3500261968e19011e0dc40048e2701c6386c6ca843f1c521f2424b8e210cf2388a3e4c36f17a919e62108e1f0a521384281408f9c4e038c70d8de728be38942b48009008a48b43c98881037a38a4a32843f1c46023c32686c10ba314a4285408f81c6386c6ca80091c5210fca2d8de728be38942b48045245a1e443ee87950e96191c09285f10bd602fc2d5808f277635aa071cd95065a379ca2f8e250ad20024022922d0f221f743ca87a90eaa1e3424f948104760e4c2e88e13013a1ce433c8e2728b64abc21192c501c612642f8945d0bda0eb406186a3038a0f9407a8831257919e6196829b1c311746196828f1c31)))) (q (q (ReplayFast.packedGroup 6 0x26a5f8e61295a35dc6c1856900160024710814727c2525c21884551c8e39447228e2d262e490222ac00b028e4f842189497297e35dc730803b00f2360c2b4823b00123884a3c824f0f1a1e5493787a91d3e39e4a5d94911d2e3a2c73f8e31072a160c1e687390b8611529f0d4bf1aee398401d8d830ad2002c20d8e7b07ca526c44e4147a97e35dc730803b295a360c2b480091c42027c0a393e11c8e3944a518e44a7c30e5ca5f8d771cc200ec03c8d830ad208ec0048e2128f2093c3c6879524de1ea474f8e79297652447458e7f0b060f3439485c108ab120c3c54147813e0e5ca5f8d771cc200ec03c94ad1b0615a411d80091c420ddc2ef824f0f1a1e543c7926f0e961ea43de8e9f1c8a39e46ad94bb292251e42c183cd0796393c394808b0b5e16c473f81470c0e115411281030e2608149f04e6180120e0ca578e61299252dc2a7826700d25192a64cd7700820114024800b1b9e110c6c64e61801610fc73054afa95a52bc00454bda4d217b2a56d4bf298e52f46bb8d830ad208ec0048e2106ee52b403c922d0f1a1e543c7926f0e961ea43de8e9f1ab639e46d194bb29220e542c18e4f1d2e0f3404585b1044a050c39480eb020204143c08849283152b6a5e8e619aee360c2b4922d297a35dc6c185690016106c0048e210f2a1ea473094ad0011531e223800a9cc339841d654bd801209aca32cd7700760104024800b1aea110c6b04d83801209aca3294bd1db6360ca32800b0882023a6c1d465297a3b6c6bb8d83007648b4a32800b0f2a1ea474f84411d0d530e04f83fc9d3f35dc01d800b08363a7aa5ed4651aee360c01d800b083615bca5e87950f5210fc7438e9f9d3e0eb2a5ecd770ade4ac2a15c5c30b8238f4a4b8eae9aef0024135942b1aee359c01b8d90a85752f46bb800b2856530aa62d4c5007a00dc6d154c59aea010c6b054c3888637c26cbcd97292e36aaa60c5830b5d35de6bb8df1297f10fc00554bb9aea017c73c54919aea0f8c73c4ddf8f5a1d54a2e4d77a8ca381c2b3800b08360024710826b1aee0eb43f987bd0ff21d341c182691bee359c6f6805f0b0651247278ddf0616320a74fd465001238841f283e11d3d002e004826d001550ae024803d1acd502e641830919d14a1e2aa828c9d7f07a40694e97813a027c71894971cf5377e01e87f90fe61d343de808d06124b226bbc3df07ca35da005d4910016023e04785690ace37c2047ce870aea381a005d4910012002c0478e871bbe09a40044ddf9dc2124c75f94791ba70a6c16a408f8dee1c04047887586461a4a418c54d0bfd0fd61f292c8811f0024a4888750016023c1fa8049245a1e343ca878f24de1d2c3de8ddf0932124c13483e5009238841c188310afe160c1338dd31d2e005c02c8023285651e40b082d503d604e2418c3e5259219fc70e8e5700be393c1e68161094620c26efc00b10ea0e0c9438e211aee386c1348dde87eb0024a4883f5281648b21fac78f0f7a002471094911cf2160c1c183f50b620f8c6ba928780d209bc13385430a9a153c2ff837111830b6ca5b82d487eb2304004408f8012524471092870012524443a83f5011e21da1fac3f5297552f61358008a97752447475489820a1ca2a05c03b29590fd60048e211d4a0024a488875009248b43ca87a9075a1e3493783930476160c70d85af2912046c24a94bb060609bc1fa805f1b110fd638983cb079a181c32a940b113e211c41584a903fa051c22b83f50e7152ee38980092922002c2ef8217041a0e0ca5d826700b201a41e583cd031a181c32a8621110e220c42192a3095250640fe814b055a2ccaa5dc5430a9a17fca5cc37105b552260049491001621d470d8583009248b43ca874b0f1a49bc2ef948904d63622a5bc381070652d608682c8a96301340c38094a9131c4c02f8e4f01160f2c1e68161044a181ca4f94ab06165222a55c1432816529e397816ea93f50ec3d888a490eb37c470388751c1e3884a4f8df6a93b52746e3549fa93e09a46f6549f8cfe512243ace0710ea1ea4a4e8dc710de383c7108df707be160c9378393092637fc7019479021e37ac120862b0f16527c1d6889d006a010c6b38d91294b061ca50c1e90271527e7108df70706527c133854f25ba166c25184e1078e0fcc6fd549f8b76016401083cb08a20fcc20b8dfaa93b12647075495837a142a749c4991b8d386e0248e1b2459393e02f808c9bbf362433f8d709abf01140b494288017357c710800b1cf23a1c6f8858304d635d41f1803b245a1e3c3de85b1118319fc1348e5490e34e5c2d6400b9abe3884727862b1bbe21c46fb8ea111820f9400594931d261e5420e87a9113923067108ea1294a529ca5585c3292e38d2438cddf10e2382c02488c11b0a09bc731922d0cfe386e3c787bd2891230602483df0b0618ac120839300be5274a4f926f0f160eb41e5849308a20fcc7618eb309c2386a438cddf0c5623041358d671aae160c120839306ee52546fd94971bd2170c43887869bbf38846ef4e4f9abe5284727947909263afaa50ce212942391ca3c84931d2d5286a5894792942124c76154a1a8f22304948c4931bfd2306024823b07be160c1c9922d11821e543c787a90f7a0eb4a2485af0c86178e2f1878a9abf38846af8ee1252252840348e8f1d4a36247078ee5007a528aa50d4b12942) (ReplayFast.packedGroup 6 0x3d2a96d52d0759121639484850f154dd69ba8458aa6f19dca24482d905a115a28dc5150a3611c2a9ad31b0c4154ce19587f6aa631a04434c89b10d10f2e031858b079554be398881329e954b63fc8757018d54ae02a924c8897112c2bd83b4aa5307ac28255278d82141aa92c2fd05fe0b0ca91c2630abd4e6e072939aaa43088ca8fd5170a4d03f607e862924c9547638d86070456546e994838eaa331c649899517a636188aa8ac7530e614ca699487e8aa274de4368550d821e12329d7c06b07b14d9e05f821f0e1a0d6c9b393aeaa131af40dc834eaa0b0d6c1ac8b5ca6fb1c44350937ca67b01d499e45238a1a191c29192eb0d054a3e1b392daa5030c6c17f519fa78216ba89fc755251d444e21f85d0a033173c20b50178bb610622e8c3b1075f014c0278055006a006400b857b075e15e42e88497013239ac7c44099802e006401a85d1092e026473590069dbf0c8c26c4099802e006401a85d1092e026473590dc8133005c00c80350ba2026424b8e6b2441026600b8019006a174424b80990ac23b7c01a922d0f1a49cca838e6b241d3b7e01a8561245a1e3493784970a8a006420b845129fe53a473591fc8ebf1144a7a40998a8a15842a1922321c2402c04c8f8c8d97027c21080c281334c443c987df0f2a1d7c3c6823b01fa00d41cc90172226017404d8729013a026489f8ee31dbe00d400c828d06520a3c8e181c906ba04a41b0822702c605a436582050fd60e3a80bc01726221e4c3e687950ebe1e34417823b01fa00d41cc826705ba09a48cf8169061a04a418882210e2e07240df838d0fce1fac44d880d0d021b9c32a86510ca6121c3c585c109bd17462e88e6b20e1026e1cc810301361ca22e8c5d11cd63c3a2e8c5610a8654142e885450ac2542480c841708a24074940845110de49bca7f845b202d4a062b094e90a52405c1f1805f29fe53e440186770e9a4a0426c5509aa1254320d7c503035e142aa88c5030a16543e0d784ecaa1b39ac833550b88a250c2a84c417245a1e34937845129fe116c735905e9c4f136433384d08ba31744735907294671c5c91b45d1aa124074519881924e61d5c43c84210b82027c2f880c70d8206f42e84a338842170404f839929ea0ffc228847708fe0f6c80b858307c6017c1e68a331c4d5426916878d24e6541e34d94f4aa0b39ac7cd55038b0a017412e54f5813e1704a7a5501837a1422a7fc58307c6017c1e554fd87c647eaa7dc58527e11cfe39f8788a9f3160c1f185b0a9ef538491654f588420ff2a79c16129e3128c33b84d4a9df108c1d654ed8df21bcc36f54eb816202cc1a7540d8ce65032a74c5450a86116c1ed94e78042105a930c09f0b82108493083fca9bb010401d8ef0a99b0a1c0da8348a8cf041415d94dd245914dea33853704961e3424f87bb2999519e15b94670f821e4c12454e58a6e48b2a71d22d04be5386929878ea9b713842cd54cd856e0ad429e801105093636a668d8d29b5537e2b9862b245a0ae4a6ec7bb0f19536e14c8da29b1b533414c8d8ca9b310746df54d7a6821cf43f154d584424ebaa69c797299f15d4024922c9b1b533c6c654d1883a17042f854cf8932370aa66c00b05b1532e16f8310a993004415d54a384561c749b254a18fda2282a48d4a3001637c46c894911bda53246e38e0f00a2124c6ff8e03021e0624a5054c982360b62a63c04b2909510621d9440a97f0aec3e18788a9770c84a3954af8e2e1a0c45094ad8fda0e3aa52c717071d528e14c8d90a9233644181929185320b526ebc381070631f65df8c8506aa31f26c1c53b0571002e0058e0f001637c4a3c929090ff383c7498df08017002c2ba85731d1d002e005887f1b06375aa32c36f05b539be2a785470b7137260258dc89baf51e46eb4e478aee16e243fc00b1b9e51e473f84971d1d002e00594b70a9e189c2a382cf10fe3a1c6d1824b0f2622047338e8f053a3a2c366864d0cee16e244ac3570c9921fe0248e4710fe2252723d47928ca0434a3c8e6f1c8d51ae183830b166539be0288e6f294a3b5a737c0510926529475d4e47859e52dc2a386270a9e0434a3c8e4728d6124c3268e6f0d9a0a74761546b80a23b8476b81e9027216e42669401888e11ca912c5e924493a96004825304f1391e16694b70a8e153c33b800904a6500270ec05d011935de73284931cb5002ea3c82af001208f42c28d770726012472394b7021a189c166824f0f1a1e4c3c792490f1622043de94651c3a51ac02e83e504be002c12e4e1d80a200242c285a11d4a4b24a528e1ca8d735f42498d88a8cb36bc2498dc29d4b0f7c2d0829d1d4a519433f8e1d27c2395aa32c0090b0a16b432684930bc23b0a752cea51dae4f8603594b09c8f35dca3c8e471baf375c2498de49d3f094c730c07904f1391e6bb8d838932360a710c01b004602526c1d4791b0538662238e6a9b071254763443d887a38626bbc24b28f239fc1cc8da30012161411e838107061e343ca875f1aee35d4025829d1d160a4471885c30f16189ca5b82c91b9e03e40148023008a360c0b080949b0704a40de946a9aef01e42d094791cfe0024129827908ab0b347478147892e373a005c78f0f7a1e543a5808b011a16c406d822502820c2432b80f305de1f143ae40099aee360c2b48e61007652fc004824f0f2a1ea474f94c71b45)) (q (ReplayFast.packedGroup 6 0x1047cd56658e163422b31d18923320f7c8bf54cd86c60afca66566185860b52b2fc287016909be17e826f0601597638b838a997b2f5c65e83591a11596e1ab8bcaacb3043c09c51b39fb646cc20f91a6acaf0d5c5e44d058e2a1c5c6824cb380be1e625accb59060e2dca646ccb3191956ee38b95ba8e9300ec3a48248acab017c02e9100aca7339c697830b1701504eab69412ac471444b115651a376469c1f28f5cac9f1754146564d8b2a0f5ab25c5e9269959266868bd906b232fab23cb7f061634aa64ac14302823252b22c5852201590e38b871b1a5d585e2bb961699b3067c0ce8cd8ac7f15b4acc47038e0a1bec38186f52c7d590605380a5043501be03783daac7f165c133562ba47258ac019563d943228744b189ef0e16191c28986552c354a3e15f928f2c77083c17e563987ca3bdab1bc029027158c61849630ac6b09141238a1f2b7e27b2b19c30b2c4958a6b14876aac631c2c10e81252c5f191ca53559786ca0b1cacb562d877a149c9f2935cac5704b40c650c9862e4322244c4890c815286110835b11465284b095629833e1cf2b13c54f0aaa1852ae2c21d2b8a0e2ab12c125044e0d6c45195c58fce1fac3b7877d2b89529e0a08657294d4ece16393b2ac471954a1c554b8482552ab10c1ad06ca587e15f834cac3b090c12382faab8b57140b7561ba8721a8c1ac88a70da15866288931f0d4221b6426886ca7ab508c1ac819d27a9585e2c685b8aad3184cab45615858e0d32b09c70b0c8e1a0a986c1250a4246de986816c9fbf46dc7ef91aaac2317a48fd560f86465092b06d19b22fe108c7e856038b56580ab05c051027121d637a86ff10e958261d0839d0979581e12383a10c7e157a02dc05b0115581616182fcac070c1c06450c985864d5a413c6ab034e1372370d0c907c24302344c0dd104d1a1634486e10d0957deafb8c34ac030d5c35195ff8c8e1b42afec223157957ee96b84ec904f052c41355f98d42067c368934ba696073aafbc6471865209e1de8661104d57d62948690abe7050c0b655f1862a57b2a8ad515018d529ea538682abdf1c5429355ed857e49eaaf5c15d060157a60a584a8abcf0b2416b55e5857e0b62413c82708b1578e23b84a899670c2c1828cb2abc30e941f655df841e0c02abfc1412afd1cb6395872cabbb0e9421552c38e32147a917d2c3245d42e61f283e32171576e2c1924a8ecb1d940b7517ba2f63f4c7e6841d1f9d57662c583ceabaf06e40d88490abab00eca4983e300be1d22397c1730e5e1a0aae9c15d05fd57462638698ab9f106c23751ff87c244ca7c5cf8b23d20f848ff45b3809216ca077d23f01dd573611095cb86b6228aae4c84d0fc9571e322878aa27f010489f8e9a818b010489f80c4867f3e1c8f283e123f507be87d83e12205075619f82d683a7074c0f781d483e31bec37a86de82eb1a2444f877102e305d40f88170ab8b07dc0e755c399ce32641828b808b5f021c2d755c1809e0252869d0c31f56107c86955bf83720d42aded4a107151ff632b87fd275556ee113838b29421a1a917cf85245e3da27c6cf791f1a0f7c7b755b980e612d41ee55b78cae050491b55b58e2a56ce1148526ab53426cad48f14ab631d2c3d655af883a2272ad6c7a110021feaacac0192b2956ae26493dca19b3c941f090cca6433c7c85f83e1218d20161de9321095620fc40255a987c24272ad3c0391e3156961de84aaab470f8c1f291ccab434c148a187ee91230674448559f8cfe4882acec52908e1032632b8686818b032400180c4ab3300f4acc559b885e53a2accc08b25534aa444e5597835a0d32434c8690d0d42ee44d88869faf3f5c20e8fd49f4b3e9485d84211f453e96211841d1f493f7e20f8fdeab2b008404a5593a3da484420f900cab2301ac1ed558f8c5603ec15d519fa33e0eb2ac6c0fb2ab1001e1218006a84f00eca13554b8732552aa33c63528cd4d9611293648feb15b43fa45238e16148a98bc56d262d527e304949e9c37159c70d53ab844a4eaa9a9c22b26a555d62c69574aacf08b4ab3558b808a48b2a68c56d29a138a61bf8e2887e303941f8558984564e2aac3c22d25c956162ba9584aadb0564ab6528182a24a02a6ec04929b9508e1ac9422a68308849a0529d846a4a7244bc23f112d218611d88608fdf1c743f7558580920eb2aa1c5672a85560e04e85c3050556062708418a7bf19cc9ef557f8cae0bbaabec52727ca1162abdc4470052006c0f280d2aaf315442a485b8aaef01cc1ec55758b9615dc2af557389ee1242ab8c59507b555be037821aaadb098417f5427a84e02224a2c22702dd250e4a189450abd55ae110822b044e2a729aac60701ba1fac3f48761105622249aa80f4aad318442af556781b64fd4989556581ba181c22c5563885e02c42748418aac3181ca8c555b833e556aaafc8ab27621482aaec223039d556e11181d097330c1c1828b98aab318ac15c5557907e2262aaac43f0e81554e4008794a96700e4a595551a55a1fdaa41d4832459553e11d94bf0f16001493e554d80760174a14547f847e158ca3f554b820a18d4a5f53c18efe22d2964d3c12591552602e8798aa8f1eec15b52f7843e4bdaaa2d27329e9550e1f2889caa4f06f4a935541887e4eeaa9fc5850b5d54f620d846caa7708bc38e9539871e450c98253a9a752) (q (ReplayFast.packedGroup 6 0x1ad435c855eac6f0064b1b525b80865d1c92d83acaeb7144c28780a30b921002348c6670d215d660118138aeaf1e5c98857558a1e143427b84fd1a455d4e2e186e2ae8f144c2879746aea318ac15b574f815200caba6c02325ad5d2e289850f2e9317041fc54618a261444a305747813e0feaba2c10f00655d0e937944cae8309dc771573f893e028414281a10e515cf631a82b8ae7717041ff573990061e5ca49573789965c4aaa3c2df049214dc3c6853d2a8d4aae11f92aaae6b0e0c3348706ae67219c3628620a02f02cc80b4f2180ea3c82b98c6670d25489e9138266a3ff0f948ff4f1ba24644a41f18f328dc33c6c85c86e09e4316741ed4f1b9e423c641ef8f1aae5f18ec31b8706ae5b15e4a1f56b18d421b3a98ac0e52629397e1ad96b09cbb397c72e821aaa731c6ca9c572b8cca198c2af47638e3621443b19258ae530e3c0fe87e70ede4fba9d5c22b060a4ee49d557278c122292b41c5f52d054cc61159330ae4b464c8ce849322fd0c7e334831f28495c8e32a8686ae430c7c9a248178d96205ca7a5331a66203d2b8fc1430caa1c5c1c787e70ede210c44d89452832125c34153ef844a4fba991d3232d595c762078466ae3709dc34b57198e26506c42d885d1136222434097178dd6188ab8ac30b211d12e625c807307b95c4e33384c2a8070d94a0157118b321c1ab7fc2692dfd5c3e1158ef8ae1b18245cc570b84560e3285dc5ab0c1242eca16535584561c6c9aa838c8f63182415687b117315c2630486210f620ab25ccc71317315c1e99880f28ecf05440c64129808a48b43b38128ae0b09dc13a818ca43348648f557038c0e3be2b80c0dd286d42ee85d86228d13181c34454e3860a538a209c5d7082532be3898caeadff09ac0c656fd86364d5aa9cc22f2a715bee41587b6adf308ec02e8e239c460922a90c7192a4132f690f83e323f92ffe1ab8bfe979b2f3465e56f78e321c3c68656f59a5a33941ad8be0ade7186cb78d0bb0d01435e14390d6a32f15d48cb56d383d25b4ab5cc5df2d71599638a9664ad130894b444d058e263412b02c66d2c0955fe184957ea7671af49d9535d8c1e4d72864c66d2191565e35b9596aba719ccae953ff86da4ffa93fc56f24fd12161cc8484905b144c41654bf848252fa09fc141027d55c62309570a36f08a48db5469808251a2b77c4e503755bb66798cd106aa2fbab75ca7908ee2a02b74c0af068a04540dd4615a34e16cc858458d8b1a18522bdc57b076d5b9e0b99323070d54d624b8fe4a433486424a9076a15f42bc7d050d7836a0d3a80dd01b21ae408a80dc4930932406a961c7192a6a4b0a667c355199d187630e96aca55717249558896adbf5b7cb5654ad97f61c6c11394ad111d5b9615f92eeab8b0494ae256e38b2a118430a461da64a187277cd6df26653bce77983df1df15b861f283e124015b7e9928bfaa8bf028ca2f56d1803a5b42b6ec32b28cd42be855841f215d5b6e03192648e671ccc12456d98ae24382825d03d2096124c82156d785b65a9c16a56d58ad2488a8cbc56d0ace437a8c2c5690ade15d48f44f839f06126424a91969f07461424b917c9e1b3e0c7848f0d09263c4a7c1d6d5093212547c156d59ede125c7b350d7892a435ab69c0512cb142f685e9015092e4312b68c02f048e04e416c542780ba509ab67c4d9099e054c26254a786aa529aa8fc7192a3d2d4e1838b52ad9b15bc2b190d8ad9740740b490a2ad93415c0b4917ead8f48e40c956c5a3ca5b0e910849324295b062e09336a207017c02e9102acff18fcb3f5469813a51a2b5fc0451e115af62b7922cad7715d489f56b98ada0652b5bcf61238242d48d5949b807a526caa153298e364ca499a56b59a5e0c1c64c54a7833a5352643c309190d2f0e18494a696472c8c5e156b3844e0c2cb565517822e1232591c30b164532be29285ab2a2d2e662d5862296af2e64657830b16ad5ac60cf955cad5f15a489f56ad8e360e3a2d9c5750b655aae183830b16a131fe0cf819d18fd4c6e98d861ead53089c0b656a7821a04e27f8c3e11fe14c7638c931c8c3b1c6c30e56a58dea1bfc34956a38b0a492aa92d3252665548e18a961d2a49336e18a961d02ba574cb02952297f71c6c3104bcd97f60d5c1ad8bcc97f7336c1aa8bfa8da71a8c0ce86d2a6971a849e646d3a6961b4a5e1cbc3060a2cbab50c2c905b11f669f687d9270132be5cc8cae99bf2d941828c8097a3337c1ab835b17a1337e600835519bd579eaf382daad3f2e841828cb4ad3b2aec581569b87c23f9ab4cc20f042a02d491c56978ba6117420956958c8e4b52b49d0070842483ab48c06304bd2aee55d8abd06b22bbab47c5e9286545be8b59175083a45bab32c7172cc91f1e3da87c695770d5c1ad8abaad1b13240c7568b8a524882b44c227043a2af21a7c363069d5a1e3508cbaad0b08bc29356838bf2157ab40c8930d9d03be0778526acff0464248567d99de11dc676567b80de1312b3cc13325bd59de08d82d6abcf0d8caf3567586de04cc16d563b857e58ec1a6567386de0b52aecc11b05b5389603195d89603012c04a4aeb95d63894185830915c52bae5808ab5060a2baab38c3d300ed59be61385e9186959b62e0880e9b2b005c6ca566b9fde0f8c801566986de04bc0f64b23964e0c1c5914b4b96ba0c1c5a55667a03a) (ReplayFast.packedGroup 6 0x1247188e71001e38e4a2982951d5636d42e0841d013e4c4499b878d0f2a1b0c36392730f161d54a7a858b0b12161c06180dd26e9003e7188e711c06012424c8ddb09263aeca3c8e4d0c5615b41c98009047a35741bb85c3245a1e343ca87910f761e2c3aa87dd0b0a161c7658e452ab25d4408083351caa36d4211945d001e17c272ac217041a5b4c16882770325391600482170432083410982df05a23972718ce030092124c75d94791c9a18ac2b685df0726002411e86fd07021bdc1a986cd04a21b7c3c687910f761f74a688eab292e38e42e1832b127e1e2c12b8c229be301440548ebe9b9f124c2708eba8a3314649d04da3a73a0b226bac70d2449356e2a385fe99030d041644b9d991a2e7207bc04d2e8903c607881f301ed2f1638987e70fd2226c44497170d0d0d36107834c96bb149c250883910b12b8e388819f29a9137e29393b109bd0cee1aa9335033a0cea4bfc6b72c2925de386968e92c34c6c98943f1a5260fc249fc62b06560ada49dc6690d31247e3049518922b3e0c82548f9942a284401948a3927e24ec019417182e2225611393b88eeb0414b9e46c98ad2092a2f5c5cf083116be2da85b70abd14deb3f82d488ab159cb6c42c1aeea472212ec5570a9217fa12cc54d0a8a16e20e2c66905f9030616082f880c306ac0f64013808209243ca87550f1a127c11e958306660cd4151801300c20ac417482e704aa1ce4060897f08aa031a060c5c30ade010412487910fba03040e280bf043e422c102870d10d50716b0d871111f103062b7853680c3170c2b7804104921e543aa81c500c24cdc05f8aec80c3003c05f8ae30442228c3889512801f0104124878d093e560c15185c30ade1e443ee87bb24921e5c11e913f2116087c38680c104be003c03097890f11030629d8589057221ac07f820480270104124878d093e560c15183350666170c2b787950eaa08f431580130f16096412b85850b121ce407f80fb018207160638bc50bd22f02060c04104921e443ee80c10d8e50e44358775040a4bf410f8ae2818315bc64893290bd5004e02082490f221f743c6849f2b060a8c19a83330b8615bc3ca87550f76004caac82e905ce0714060825d0a6f4cdc05f891e84bb1b1ca1c886b0eea081497e821f11f103064bf80c112c21b1ca1c822b0fc6228a0e2c25d038a25fc22ac5e912ed07160e280bf040a245447c871b10d50976bbd945d0d8e071491b414787060ddc0048d5b047a37c412e8e67051e0a6414d836f06e238c46d18e8b1d2e010498892af0f1a1e543dd8e8f028e0c3472a82d11b9e03ecaac82550e720e541cb8e791cf63a0c1c2c45b085e50c2186c5c326221e3424f82850f221f743c987cd0f2a1d543dd92af05460a942b780410569051e747825d1cce0e041c18e4528ee0b3c0a342b58b860ccc19a862b05be0ae4009800d01fe22ec15a8385044208741864385818208ac5dd42b5840a1fac435828119224ccc2f542818e221c2c187425d9be20e0412e8e3128a60a4c1488e7b1d16368c2e084210ade4cdc3668e8e84bb3a3c1a9827b05020cac722800b016e0a846f8804107060e04a3b8e7f0ae62154314879311021f3424b8dcf059a52dc72a854f04ba0ad433b867f1c8e3a1a15ac895061d09766f88281065639140058383070251dc73f804110aa125c6e78e8300121e34924849f0c5215cc1cc8e97047a09743c5825705050976004853904fe097402c805d296235d2140c38107060ad472294771cfe11541c18381056a3914a3b8e7f1be2002c0208e97001208f46ad83771caa09243c687950f26127c3aa87df05020a1415282a30a72171c29b825505ca0b8c04d8e8f06ba071c102886b070a1b241af435d86c203041ae86c9045648da29bcdf1001601040048e5504921e3492483810dee0e0c38093f11aea09dc6408e86856b37c400482b50b5e395416f824b0a6a14da2d7c2b51be216bc01d978a8b5f09246f842b59be200243c687bb056a16bc72a42b585be551c00282b48b5f1e345ae85350b5d2d763dd849f050a0044bc082ba8b5f1e343dd849f001214e429e85c50b8e170c15d82b700220404174828105463a3c745829d1b461e3c3de87930fbe356c1c0837704ea0c8419182731d0e35d42d7979106ba0d7c6608b5d038e1b24adb45af95ea16bc5b157918e364e9abc7d4572f1b127c3c69310828f051c73f578b84e635d2640ce8f0d2619fc64057898c5e48dabc3c03f0392031abc2c56f297a4c42bc1c35919715e063158e8ea42b41cc8f2849524295dfe113822b15615df6b4186deaef7170c2f857798b0a0b7c2d8886f24921eec12f800d05715dde11f809d0e515b6e11e96daa7934f2444e527d8ae649f2bbad1fd092647d28c9c24d233a464c249849722fe0ed48224437886e014e02980d2a72f15a4a49939729f1450e98991432d595dce043816cae9f036c9f94841909a2102b14d62902dd59762c883d6836706dc0d953d780965d3a644d3d70da12dbeb3f899896ab2dbc185830716a92dbe5b7830919114de636893792cb95dc6456976f9136584abb6c30729415da60dc9359091e5da2bb5c1b92ed31af41a6576791661fb41c653cfa79e1892bb2c1db027106ce0d98032aec73a1424984e11d791ff618487fca6f74dec1c55761842213b2bafc6b109d94d660dc9358aebb))))) (q (q (q (ReplayFast.packedGroup 6 0x18248cf88fa909b1dfc4b184fd142a1b04514825d0bd214a41cd83a12d891dfe3bf821f11f51dfe4cb837f0efe28b4869870b206e498c4279029144a286445a8935033a21343c0927123de0ca40de963ca4e340a4512846924c528662898469143124d68148a2524e2087449a9275143a46460a99190a4eb1dfc516870b109e265c1bf90d307420e7c4f793592c322882938d03707420e7c4f793591442067c3bf8a2d0e16434c4cb837f109e143c45a9029144a21343c091ef2c3228728f7c13b073a0e84a06919113ae050449a5037873e0e843519036a053213c3bf8a2d0e16434c4cb837f073e0e8428682230a4e215c42f886b287240da427c9970c1228a2426c99701b623ea3bfc77f144a088c3878027073615441cf83a1109a4d644f7819d06b21a8c29392d510ae21643e8877728461894aae82af126a046c24b8499260e0c948be826713ae0b7c814484d8efe549a414c2230e1e4c7c9d885268eff498c514904b143a13bc51088fb0d42067c287821f132e036c304870d24c6106c1bf839d073e0e8498f84772c32213c426877f0f061ed44148359094a4ae4ab288a923dd498e50a8a29132e4fec47d522589a2389c262519f845a4c728c8c39d0742132425f5185873e0e844f89359147945764f1940d14e94566a0689da921323c4a068908a2af1c5428f5155a2aa2a2c38c8a92a2ab1c4c38a8a8890a7256ca06896e8cbf197c9f6477f87360e84429884b0efe229c31281cf257a24d408d864720d61334516515182a612fa8a7c0bf038d434e1ce83a10cae19544eb940d1439424e15f82d4a1231a74276504b8cce131cb04503b86b250ca81bc9ef0d424d6451050358fa621ea80cc65506165064aab8682a01f17a498e41d583aa0b6a7d2cfa521a53fee1ab96949f071b6436a87069e83116c80c4f3f85fe3bae2cc86731c293b5e0da965e9da33b6c2118db89d970d5ca194ebb8846107c7594eab8b32199c70a4417885a105a66ec45107f90fa61d283e88b97172c2e687068bf717ec2fb855e97ff1bc43204bcfac922ffc5e7835b19b92ffe1aa8bfe9d2f46148cb90c30ac64302747d0d90cfe4372745d59f24393a1e839849924413a0e7fd8493200d39fe2b38585233d39ee06596369cf30caca6482849ce3517c9318896887310e4a3a45d18ba21d02733c1530cce132c2604e5d8d4a4f3272ac0dd264e4f949894e4da3225612722c22d2bdd38e631597789c6319ccaf54e0387ca4b24aa14ddf89c259fa6edcddf28ad1e2608b84e12a2e113425885550f11373e02f839924de1ca4241944c9b6b1674134927b04cd357629784729467116cabb4a078a5224fe20d84728f13558c10d46fd88b63c8204cc41b0846026473591488b8b5cbc24844e7815a117c20a441389ce104a225c4e903b6141204cc41b246a106c04c844b28fa40ea225c4210836112c20d80990b8a1bf4807973929fe542c81c46fd883648d22e2c0990842106c2e28417246a40d22e2d235206d105ea74845b24e2005c00c939907b50ebe22d83da8133106c04c801b0e8102663c485c5084224fc2e2841b023610842ef80b728fa02641d88545083653a43a08019075e105c8ae84510df9026603c9155076202643a0493f88364b5c50384ad127e1134a3e9158940f11348ab493fa5ae128c2269091229e5ce4a2647898836151c1d846fda1264544b9c94fe8d8749bca7f45c588361084225444d89c21242225c3b127761d042a28f3f00320ebcac08f40877319a4b90435f843e02fc9c6435d8c1249d495c429f86aa4cd2109c3052dbd071e0ce835903a1004e21f9234801f004c72694791d763b5c0078e71059e0a7a007ced700263934a3c8ebb001e051c0e3829f296e151c10941c79dae004c72694791d76003c0a38db5038e3b44225829f892e376a0e3ced700263934a3c8ebb001e051c366856b092e376c02a94b71c06151c1da83b908365b0475540139c06004c15781c705b239c471c832b001e051c1cd80090dfa0e0437b844b1da20a8492e8eeb0ade170c2a1854b0af25df476b8ecb0c561b342c28a072a9d071e0e38041052236d2109c44d0769071e1c094531d560a4c76885c1072e004c73882af001e051c004823d0ade48b43c887970fba3b5c16c862b24ce1e2420d858529023b2a009ce030012083410982170432004c1688e5d05be3b5c2b9800f028e01541b7824b0f1a49243dd9559001a041412f8ebb0b0a5964765943d0325004e14d8ed1051e38e470182991b6a4c443c6849f06de0dc41a982af1aba00241bb8383013a4abca2b82a500260c0c16b400f9c061b0c72680490aea003c7688d5d00120ddc76b862b053e38c473888550f1a1e4c24f87bb11021f7c1ae86c10c9a373c315832b127e4b1496382bb06c20d7c17382e90b8a171c1518101038e28ca1aec00f1da20d746e7c2931c710d7602488550f2a1e4c3ef87550f1a1eec24f86c31c9a18ac0078ed11aba00241bb809d065624fc96292c70fee0aec17382e90b8a171c1518eab02020d7421c8dcf2a0138c6007829b1da110f62bb85fe853f380c0078ed11b6a10f414f8e70887b003c76882971c721b0c726804910aa0cac3c6849f0fee3aac6e7843c8d8751e475d84931dad003e0078ed6852b5e34a2c400f8ada0e4c004823d1aba0e041bb84931d7651e4726862b1c06) (ReplayFast.packedGroup 6 0xe6c85f888b089e3f9c0208ebf04760e848ed839f23a60e748e4874507220f0424091e70ae648b43c692730f160efc200444f805a007c0f4844f01a50f1675f839b217e08ec1d091db073e474c1ce91c90e8a0e441e183bd078a11ec23c8737080249443c388158ae6479a39bc39b073e474c1c885350b92376c51843c184761cdc1e083bd002a1ca441b878d1fed1cde11d84011eea206440a83c50f2e1cdc7fbd4e5090d3afe1cd839f1d7e474a7bac0151032100272ec39b073a47241fb858b0b06397275fc0a3013e28c272ed1e304e243da6edc23b0082027c9c74a3194623f9a6e7c23b0ade1704a544a31852e449a516c1e9111528861cd839f1442479a514c02d003e034a4f7c25d0bdb50242f691d308423f9a47dc45108e11fce016801f088e3afa3a2c7f30e8a0e8444ed0d5092643723f9c745073e0e84a6787950f5256144f7841b005a0e6c00f83a101a607a43f9841d053a48523f9c39f0742481424a90668bdb10742f647bf84d643da3a2c39b217e0e748e483f703a209dc139826b23c645fc87b85830ad2092c3c6878f24921ef43df88ca8bdb108c7fb44858b8210742f643f787360e741d082c1090a0b741cd839d07ee48bc990826d04ea156c018839f0e8a0cfc3f98f691ef63d3c7958a290aea0b7c7a182c906520a4c91695511e6d1fce16e855b00620e6c1cf803b07c2474c8bf90f705be452416483290fe64ab412447f385261fdc893474587360e741fb922f264208ec1368391073e0e842b7874500760f848e991db21ee17042c596bd0f1a1e2c3a4c62923cd1d161cd839d07ee48bc990856f047609b41c8839f07423da47c08f7b1e5628a42e0858b2d7a1e343c586291f1112163a2848507360e741fb922f264209b447d803b07c243dc46594e104911d161ce839b07ee48bc13695790e920cfc3a2839b07423da43a6cf8109263e223a4c48507360e741fb922f264209b43a48f691e5628a446592490f1a5af23a4c56f073600ec1f090f729ee232a242c39b073a0fdc917932104da55e41cf83a11eea47c48e491f5007a5954242874523f61d247f78447052211bc93f913108a2517a3a4c23b0722027c988927f2e761e3423f87288e8b11140188027005a007c4ed83b91146021c480448587360e748e4839f23e20fdc20e841f067e0a747f743f787360e741d08a2d07ee0b742428745058215d401e922d0f1a49242d9805f11961e640e88a49133a1c6c30488a5293e1edc21187612b111d1651683f705ba121418a839d0e8a431c85181d1146e1d2444e856d088a436a3a4c05f007a1fc43fc87f324921d343de808d0616512486c826d119642021a6c2bf05f60be437c834c87ef28b41fb84859e3e23ec2d943f7945a276451888cd0ab600c41ce839f074200f46e7826d2caa1d2451b85b3219e435486390812146162c16f909505920ca48c2844521b615b42e095af0fe249bc1fb84848e930e7413696550b4200f43a2874904920744524899d04561e5438d86090c461d2c447808d0fda0c14b564dcf93b228b451880270aa2292e133827894630c0c19183211496074449b8657044e1c5c0a0838f0fce1dbc44d894509321a0a516c39b1ed20e748e48a2d22fe0c8c1908275217e292c0e8893723c600ec113824f0f1a49bcb8f944c945b07441cd90bf06060e6c7b4839d2392017c01d8749049229244ce87950e96393c182830b13b2292c9cb8669123e509452043f787ee0f2a514c03d00923c7a512c56d2b5d2886803841f241d27be741841f13de483a50ec6091349285630489c693df0e6c1cf83a123a6124c90249d7a55202324cbc6f90de21a524b1c7210d291d161cd839f217e433c20f841d0e8a3e9a47dc39b073e3da47bd841d083e3e1c14e8ef69197162cb48488b87360e843bfd06b23ce41d424a92168e8727aca068a7a8d4b0df41bf898683a323ec3bf8a310d4a28940e884fb09fe373a0e8c6a5144a1dfc51884f11442143c514899711f6036c1bf84ff12c6087c0cf80f327e61d643ad91ef2546212c3bb8a1d25720744455814b04f60d4c4f796e513ad1a9651488fb132e559c47d877f14621a9451084f909ea373a352c8fb145208b44cb8609263a28b4989877f2a32158c9308857254622942c292b90b86212c51888cb07221d0c20d8501101e258c352888a8e87136c4cb8a2911f64c4c42b92a3257209ec28e877f146228542828743274a27ba6e7ca15017e258a516c8fb045a28a438c89970c12036c3bf8a31119600c4013802d0722007c98e93132a3255f442b885d0ac6160c9518823109648f495c933f01ea02742e48421006e203c47c85f10a0213d443c89631442373c72e487b873e0e84baf484f81b6213611680f28eff1dfc4b1884f109a13dc50a85e914512136510884d144a1c3c47d822d0a4e217491e88570fa24a8c4cb80db109e28b42b586cd0a1a1dfc81b837f072228a430485e90bc2559c95c80f510ce229401b805d117621ec6ed4a2d909a2894387903711f608b4293885911261b4442e8889247a215c951899701b6213c286877f12c60dfc4658031004e00b41cd801f074228a430485e90bca1784ab392b90c465ccc07a88a511f202742c290d3006e017427b8e0328ba28848f084850e9d213e4278a28943308b49fa8526909f21344278a24926b182498e484f932e)) (q (ReplayFast.packedGroup 6 0x7441ab88bd12460c2c11395bd2c2522f63f789590fde259c8c8896f0a3e1484323870b217625e2445c88b0fde148428f88bd12e5222e44585210a3e22f452a488b89ee148428f888b117b22cc0e8478792f61e1c4d548b38d4608bc7fd488b8a3e14843518a7d0a1e210654486470e1647bc52047438ca62104455451f8fde11f4290839d074226043a1940d14f6147c53284fd151e22f427b8a848a3f11f41ce83a10e86503453d87ef1302148420d851f150a22f4547881593de07a4294888a8e871d0c28fc47d0fde260429084f3151e1c54286881520520dec4e7851f10ae28a4433474388fa27ac3f789810a4222cc5478a8514ce143c40a902906f6273c51488670ed6143c40a902906f621ac423865314f646444aa8a4f0e860c249f78920916711f4542850f0fde260440a852120520dec38a915714e6215a40ac39f07421a74355950f15091fbe0e8852108fa22cc40a8a8f04461c54293885710c61fb4541869d073e0e843558a8509da083c10388590eee0e741aa93030fde4bf418389550606046c4f5818f281a133a541c7150a1a40a41bd8a7390ce28a44e74a6186aa0e32514c609152d2056290847d102a22cc5308a2914cf1c4c54b4a618d5613bc5424a2988fa20544598a2908d229c2514c47d11662a5c23e88b31242144c290847d116640a41bd860710d620ac0ce821f01ba48dc3a18955232229ec9938a4e91671484514870b06b21a8c32386d111661fb453083032b9a0742530c3590c8e1c2c35186d1114e1f44a1182af05ad28a635185210e160d6432386d111621df408d92fd03a1205623e88150d4628a45324815902a2982514ca2914c1205623e85211452299438583590c8e1b4445987ed102928a6514847d13dd28a60de8a2894c3525423ec47d142b13d427884728e5b1cb4046486d8caa21b44554a038e261ff62d587fc938f1c4c1af49b188a2573a486c2272d59236e23b8a6691ab1c5c18595c491a74564528447da55e11f2354c6ff098911f6290839d074211cc23e8a89150222f453c940d13ce074418395a106aa14044bc447d88e6106c8aa86c106f614841c8847d11aa29f446d850d13622434304822d2626247c42b931d0b46169c43386a70d52203a23ed15506f6148428786ab08fa271a329c4772bd111f68aa847d0d56143c1bd8521117a242432b84df10ce215c8ab44df8c1223b223ec1a70d560dec116955f0a424c4c42b884b045a143c20d86c109be137423e8a0311a6194c32b88670c1226b2329d31310ba222442b8391142a219c31095190ca617042d3880e94074c4c4318857045a0e741d08a03142a219c32784c502761e0406d8ff6942b18247fb4a03a626215c32b88670c124c4c42d889b133a580c0e849c7a2ba20d43778889173229024bdc6070c1e270248dc307211d236e1ce83a10caa195c5394521938e246c46d92af151608b4290885d1112074438e943b1525236e48d8a93255e2a2c50a88db14c2271ca8c85e70e3208b4290885d247a0e6c1ce839f2ace036c211842101ea4f9c8e294ff24d653e246dd31b255e2a2c286839d07422a4c8aa8a151536215c97d897b15061aac5018a9b255e2a2c54988db138e0744979835312360e4432d531b86fe271a54dd2af1516455428f497b953613dc4bd4a9ba55e2a2c27a8a9b07420e7c9ac8a030d460dec5498a1522aa14341ce92e910ae4bee433864f2d9e000a96ac027003e4b262949274a58f14a48fa52af8a52000a956c9d9010e23c2954c3e123a94a4e1f184aaa4ff1c549745275812a0fda938c37b06fe263a931c713217523a610e822511d140a61ce83a10caa40a2923c9d90b56279a518c39f0742219ca1c86a114614856307962ca40b195c4ef51efa2ba397441a85ab2a6147861909674a2bb0e741d086550cae45724f7c39b073e14a44f750d381b626e2835c5290bd940de1ac92fa92130e741d089088e870e741d0814302821d0a814c6570e85251e4a3892310a60c2c341494786b6572c39b830b128d3fde1ce83a1130e50344d64853873a0e8432a865710a529ce539940d13c12b8eb4088588c6b0d6c57141058c6a041275fc711266139761bf89b8946329f49ac89fa906f1c6c31148358c1226e2417c0db134920569a081d08d1f1a3cb8547d3817e559a3dfc031004e00b400f892309fa228a3c3c60914d91d264fc935914e51d16110819f039d1cde35087110da114d604f85c90509121e3e9942289033a0c7f344798cd20bea082c10506560aec92387f6889f06b41a443c5a35e0f7c8dd400380061d141fb827707360e741d082c107be0f069098493243d0efe9028493241d000e1fb839107360e741cf83a12392474c8ed90bf000611fc1df8fe70782376c03187be87830e6c40a43bf87420e6c8ed800308fa222c85f823b073e474c1c8844f23ca15bc2e08e5d291d000e1cd90bf04760e848ed839f23a60e748e4874507220f048f2856f0b820efc1e280031cba1d243c3883524a2121c1de8400878b0e6c85f83c123ca0e441cf91d30742476c72e87491b9d0efe2e0856f00220014240922d1b9e1e341df927308010f06445839b217e0e848ed839f23a60e748e48031003e3afc1e2844f1fce01041e085350a7214f4916878d0f2a49bc4178755090e00341e7845107e6031c22281bd14a204e48c8846c8783) (q (ReplayFast.packedGroup 6 0x23d448488c511fa23b4042807f04f207442d08917105e1a9413f884107c20f0c87a907f21fa09243148573282d21061cd839d074243fc8798493220920be2888391105e09f41518841020e1e0e9f8865d095621243f68781065e4cca083c51107221e8439c81a10f0611ec08348418c12232c3d088370e7222340d08204905f0e6c40a88cb07c24924842927d225920561cd839d074244bc891849322691a961cd839d0d4911f623e81d08d4b43941f090e688fb0e9c938830513a64ab4478898708fa2144113825d0eb248f442e941d13c6412c4ef851102861cf40d3819d13c213cc4ad43a783a20c1435288f1130e0e9c4f1871d255a506c91f8850874f074418286a504ba412c4ef92ad07420e7c9ac89e1004e154413381610736007c1ce89d9012a11dc7948f731ece018c2c583a9074e538c78e47f38bd25c223dfc36521251d2612982ac8d4b0c0c28f452186f2067ca6b451f86c6424a280c8ed01ca241223ec98701b623c2229c66905fd0db61b39092858300f44eb425d88a60b0412e847d0a420e4428f850113e6233c52a890106da39144d2865b14b5140628082c08a3f114c12e847d073e0e8428f89f326b2141228fc4530a3e133c001451f8a3e0b041ce83a102a6131437986f9088a1a941b586de8d4b114c23e852113f627c44ff88f51356263a28fc453004e007c26c927488a70b0412e8031004e00b400f84532322147c27d88a28a3f0e741d08453281a0b0412e852109f613fc4bd89db120223a44b5850f06fa0504184882f024a58a2229c25d0a420e84229851f14b655e451b85ab0a52484a229c453058213c4352846911b629a2229c2c108a613ec352c25d245625ea229c25d08a628dc28fc4fb0581114e160825d08a60ef427d8a5088a70e841ce92c6858311f4290839d073e0e8444582c114124d64542845314f611dc54b9579149e16ac1de91f688a70b041d0839f08fa28249ac8a8508a626040cf851f151e222c2898521073a50348c889eb12aa0df40a08309043a04943b280dd1241114e28f82c1151e097427e8a648583114c35282c10f7e1d22229c6a50fe61484323870b1116144c12e839d07421a84b588815058225bc453845310ce195432b88d30a42191c35287f3088a5a2a352c7f30a42191c385851f1116144c12e847d073a0e7c1d08a5513f639748ae935914fa5ac435288a71462114c22292108fe71fcc42092d50a42191c420896f102a222c16084530e16144c8c887490d421b444a388a710ce19549024749911611f43a483bd23091d261cf83a10e91251e42085210c8e25bc40a888b0582114c38585130da2229c4338317128d25be2948ed4928f464423e85210c9e19549ab82bf13f10b061cd839d074214a416048418a42191c385851f1116144c23e839f074227ec72e915d26b229f435086d1114e28c430789b88fe7148428f888b0a261b1495788408d4b1114901451f8a42273c8ab885b113625bc28e885911261a943f9830303a2218c3f688572546222c23e839f0742147c129894726b20afc283836505a9251e98a898e8a3f148438a822f05ba11f44a3851f131e48544f84947873e0e849ac82bf069a4bb41b289468fe754ec0e846a58a42273c8ab885b113611f435287f313a51a9629089cf22ae216c44d86a50fe7195c3f996128d4b0e841cf935913c2148438a89cf22ae1a84001885f0a3a222c289839d07421a944c3860f10d6193cb67496f8a42191c4e7488b8a42222c4b78647139e2a3a4b7c88b08fa14841cf83a112de27ec72e915d151e4d643858a89148229f441a85ab0a1e1a8493b496f92de273e29089cf12422a5c52789ab8b56247a4bdc25d08fa0e7c1d089f326b2294a4b7c52122ae216c44d87151116000c290839d07425b3c267864f281a1a04b0987f3248d257632a8477116712a40fb92f09117222c290895d08d229b4abc8a710b56191c459495d911609742908a650c8e296cabc85ab116714a490f488b84ba28dc2348a3890a716ac8ea4815873e222a341c657060e1a0a3f9c30703a1097649f83a1073e11f412e89ff26b21efcb75839b14920e9429491da8f7f009c00f91912591097620d847d07360e7c1d087bf0fe617b4294825d0a0a4d644ae89fb131e148438992e910ba48f4111847d11ea02fc9c5425da59609723f9c25d083611f42ef8293000614a43f98505274a27ec9618609131d1fce1ce839f07424d6443d89fb04224b0c300860708ce27da3dfc25d083611f405b802d003e0a4406984ff274a27ec47a9567131d097620d852107360e7c1d0825d0f7e191c2f487ef23da486c24a87f320f11efe20d847d073e0e8450493590a062054284451f873a0e844fc940d13a511f6290851f08fa1efc0e888b322ba1c2c459960113c622b4183976e8fdf564c7fc91d908423fb23dfc47d0f7e147c29086470fde214c294896e90a71c2c429895b03a20c1cbb8960088fb4abc1ce83a1281a1efc28f85210c8e106c23e850b099e25be5168a20917b14a48f3488b8a52483a3dfc5210a3e0e741d0888b117a13cc4b78a530c8e1efca068a5108ee14a490b47bf92de147c44588bd0fde14842798a5313b6195c3a18a512322143c38586a306f61efc18496131132219c50e8a5a92f308945e1496f911613f445e49238e164de245ec88b0a42147c38587ef10a6) (ReplayFast.packedGroup 6 0x556415b860b07e603740b58165034220b2241c4ad267911ee7759344878716142b485b0874319942cf439d8e22544c1c4439b8b165b6a1c8c03d0fe90d461118221043e2bf218fc247048a1af41a8427f8442087c47b425d89da1ac428541d18006085407380e9032603dc0c740838e36546a00fc01f1eae0f8c8d4401f87c20f7c7af4003863e074438d827f000609741c8839b073a0e849578835148226e448893fd21a608acb5693310fd61f8c3f480790106021c3b092a31112252c19180f3114a188c733801f013a42e453a847b2df10ea67a38f4d09263d5213fc27f03a10e7e1f19178863f07449578a8904ff000ca9d40319e920f7c7a8402d87c20f948c54027899a0c7a00fc00307360e741d0918722fa0f847a6400384ba19dc1cd839d005a09fc0e88003003e13340138a891382245ca0e885d247a214403c80830062279c1dc826d0dc20ea41244031873a009c13f81d10006097400f84cd15121c7411783a11cce29e44e0921514da0e7c018860108ce085410886eb122e507442e923d10a201e442d884325ca0c0c3298a812cf24d6443d8bce8063000c12e801f099a009c54481d1122e507442b92a310b6210c4e080db0e3a08bc1d08e6714f214441bc839f114a094c1dc89e702961984329873d10ce2a040cb9090804f074438d8027045e149442e888907861e1c01886228787009c0e8822f0a4a2174444923d25ca0d4c38d801f060609742ab839d073e00c4311861f0c02182426f85df08ce035407980b70786261c33493070542145c1a3963a87870744013822f0a4a2174444871b0062188c26f923d073a0e7c300846701aa03d403c80f3042a09741d0801f1cce18244d6885725ca14341bc830302961cf4b3c81c312b100c6018827f0b521684016825d0cee0e6c1ce826b24621b8416e83c28063168401381d1045e4b941a9801f00060c0c13c818705b5009e018800304ba007c26688350742399c53a81d10e3626e44889259110e220c0138843254629f445282530772278c1d3c6610ca500c6001825d003e133441a88d70742399c53a81d10e3609fc33b839107360e741cf85a10b4a26e4488822b21a600c4238847308a2106c1d38253055a02143db808300fa380c1f18761238e4714079847708f6027c7ba85c1293d0e9e18182788063000c12e801f099a244486981d1045626e41d08e6714ea144441a871b06f20c0c2ad803100f2061c13580f507721d6491e89e325461fa40a5866125725c2c3c2886704f60d4c16981970d3a0d3c1644027911e1fb444288930006097400f84cd151207441cf83a126b227ec14f897309f213dc5478a5506ae25da00fc027003e02540e8802d129e1c6c181892711ca1824241847112820e9c3db888d262a152631182530a03168413c44838006114429481d1005a2394115894f124e182438d88c904fe097433b839107360e741cf894b08e64b94b42891f263a106c1a9885d0b4a16a432d923d125a2144ac483571c060f8c93091c488fb4b3ca0e43a781ba0974825827f03a208ac016855b0a92155c2a88761105603d49938079074e250a1fbc46708e10fc630483f117f50f0e12583a981020c4213fc02d126e074447e825d00061334520822d0742399c51d92e506a609fc1d48a4f0e4213d42fe8a3d2abe27c435986de87530d4c1ab835b13e2259c09981ad04624f8a13fc25d0006133452088fd045a4b941d08e6714760e7c13f8a4f06ae27c49ac850284ff23f411692e506a61c7429383a9147a461427c827e875323f411688cd0722557c4f8899d0cb629221d3c4cd07ed09fe980896684fb18243a441078de21a4a03fc7210d2500b6013801f02c202541fb83a7073a0e84938847d281a01fc01689f111fa267451d83c3044a036c2888143275100b603f839d074211f416e802d074e155c1468027003e058404a839107360e7c083826d04fa3c9c7b38f631eca3ccc78c8f6f047a018c2c5825f0c5217242b9873e84fb0e7413e8f791e4a3cb446594e1299d09f62b8839d0742124c1d48f291ee63c74031858b29c60742083c39d02c2097423e8669074250341818027003e02541fb825d0d261c94268408590a24d8c45240818f961e3a03fc07f11da021c4ce407f810211f4013801f02c202540838087005a0e9c2ab828d122e182416e89090a22231447a807f010a05940b5927106060e441cd839d07421e0c13f827d04da1b840e8871b04921e34b9f87290a02188c5fd83e307ca1694a3f8483238d140612e839d073e223410280d50a025a94233478384da0e6c1ce91ff1e351a961f29132820f0204129816502d60e741d0847d281a0e9c93889f111fa28ec288810714910f0e0d3819d147a259c27984d0820f036c30482ad0f6e217c1029313034e06745208a3d09e6259a040c16502d605a412e847d073a0e84a0682dd005a0e9c2ab828d24e2009c00f8161012a0c0c23c82af0786021c03d808113e226744668a3b01b6144413c85a1105e2924304891f14821a9440a827d020e1e0c0e8482f81b6233412e8677072216845248609123e290435288cb0f421e7c3e6830f106e223410281a1034a1ce2352c0310736007c1d082ad22161edc09c820509e6069c51e43c3874e0974181847d08f20abc0b2816b02d20b740168557051a49c4013801f02c202541c8839b0742)))) (q (q (ReplayFast.packedGroup 6 0x587a4c0c23125c607b24bdc0e9006525ce0fe8172862f0c5c9da436786ce2544a76496f819e032c0ab4593845a4b422a9c5530b2616444b5c07700651ac635886de92cf1a8443388572711256e11d8e2292b308940438957a6322e624aad5ad119516562ca97108bf711dc80c4003800617ea4a8c0032d0503de00180f68b5f000c2d7494f80064f5a4a6c0032ef9252e001975c8367000c0d94061800601820d5c0030355251e001972a9287000c9af494180065b1a49bc0032d3124b60019522924f000c66d49258006504a490c0032c5524660019568922f000caba491180064dda484c0032779001e0018006920f000c9444905800648ea480c0032471055e00181568067000c019455f8006157a47ec5ab2859186e2d5861b0dd61a0240ac247048620544ea48f5848e090c18b92ec91e303ec31594be91db089cb7347358e1a1cd2474c22b071d1cfe388873e91cb0d6c39b48e18e223b2a41bc609106d236e03a8db491b3107c92d48d7845e450a469c11519012156020885488ab15d422a48cf8ad2562a21bc22f2efd055605484368183055406048c98e3a5bda451c37d2b6d1b4e1ac86d281df08b40774865843a4c3209fc241027d189610e862490830c2cadd48358e2e580a3e5c7112c0106a60d496688de3198cb074551a29602647e042bd9082091c12282bd25de0dd41bf802504860074451855113da23dc51380db0c12219446489311456089438984f9143e143c0d386ab2b6e275418a88ce8aa3228c1ba8025048600742a888651192254448c8a91044a18243e596ad0606233a2a8c8a3048e21942a886f111c2089c18596ad0fce137c477831505a91bc62a886f11069233e04a8278906b08ac41a83748aa3219438b83750486244c4a680db04560c2c1c787e709be15444f28079062a09e2466c30b2a75232612388c786460b52462d5b50612137c42d48a3848e518a420c24710825b4241ac60910692196123884186420b5241ac7cb2d59205697689308ffb27b40ce895e8e631f7439845338c123be2178c2230a490af61ba88a306060af45178a95123a182438d822b10290af645187fd057a08ac113832111c10af63fe871111460c0c1238245071e0af434e86e90d460d2c4fe87cb11e50af645183210ffa1c444518303071e1f8c1ba82bd05e214cc3048303102b1f2c1c74533862a2792178c375048e090c48988ef0c1238c440a882f120e23ccb118918857b1ff438888a306060e3c15e87e70fd60bc429988e10646137c48c4533871e1f2c1ba80db129a4cc40438a4485e30dd41bf86ed0c12244c4a680db0282081215ec7e70f8a1ff4451827306060dd4123824503ee065c1a482bd0dd618244fe88d906ae06840d2831513ca0bc41529083106a3cc215ec247048a065c1a481fb03f21f8c95187fd0e22228c13a827306ea0dfc15682ab10ce162442088650cc2195432c88c7057a14cc1998f3b27e25384462453393a220bc50042bd848e3c5c84693f10a660af2463c357062a274215ec33302020af2462c03b0491219648387cb14ed21063f192a303f20dd415580a1055a091c12281970692210446388f306ae0684199908d106a3cea420c247048638c43f192a303f20dd4156837f0e2207ec4338589048a065c1a487cb13ca27f44a6865705d20d5c8468f3b228a00ec043924a8f971fa444487eb0ec20dd41228bfb0f9656223fec8a306ea091c12288f7144e182446287fd032e0d244f6819d034e257c50f8841054213cc2ef88648ffb228c4628a270e1a0dd430488f701b6229c1bf824704861ff44ea8e31105e0c6c50d8a2b1262144432a8143246d1ff64518a270e1a23dc1908323126228ac3fe8a0c918b23dc11283211261229e34e86a10d4658d2451c24705a9222e3f192a30fd60dfc06d822b114a0bb4102487b8e225c2c9a088e690cb4c7451148418e1a0dd405b80d10e6a284241ac03b2df120be1238243063a11e2416c04328b920561238243048a0d2c1a486f92bbd20062ef82a08f97177c3e0c0b70541134e71884d28f3f054cb9b4787911248f412186071bea188c03c8500866b0cd417382e9246d1e0e11596ac8e871d0c4b6897d12be17a43a4c22b2e051d0e05f821f0e86181c06e97011aea28ba3a1ca6f26ce285a39fc3572e15182e33087428ab741a4249906486eb156c305895706ea13fc4da43759326182c4ab855b06ea54ec378c2470ca70c0c16a460b8ab6155c4c58993137a1c6c123822106aa0dc416c82d502360c0c1c5c38b0fd61df497e455b9396264c2ad895706b60884123860b2b961fac3be865305b2046c378898b063e1d144d746f1a5fa264a329c9cb0ab6255c30583631316194c378832112491bc64c982212b961fac3be835b033a1892329c9930442572c3f5877d048e0b5c08d92fc8c17156c4ab89cb048e0c0c16a82d706c6262c0ce811b1ad6264a2adc2470ab60c0cb39455b9396182c4c586a313260d5c4de871b048e0dbc2ad82d902662494113937a8c17091c1228369089d156e12285df0bd20a8406889a0863f06e418f4557848e09141b392ee8aa31c5c99843bd877a208c41f84590dd6569226fc1410ede1f140b7957f023650521f9c25f0a760ada0b5c62b07c2162c2b8803d0726017411e82df11961e843cf925310021d2c3d487c110ca0f2c727808b075a) (ReplayFast.packedGroup 6 0x45c96b4a27a0de124c83c4a239f2e3e742498f988db71b6c383499393260c24642452b8a5608da510c59507b5287e50f90591e220f848304a1f943e0f941ef8f0a943f3c241f190528cdb19c4336855e8baf175c3834a1da36e56ca50dce8723c9285e86c90bf07be431a508cf1f21b20f9485f415f8052057a506c30916e112ee03984ba941345cc8dd867f237d28166088305168d280633f91ac93ff051c6b983e51ce927f67c589fbab463db41ef8f768d4b3c6c4fd86a51e6927ee1ef83e11e7127e64a3869293d305ec0c1821a803f007c4f491a293ef400cb1c8fe693eb19fc2b28e3893e7079437c807e93e319a434949ef99220c245bb49df93be3f724f6c16920e527ae79b81692061097612e850483cb1c8436f41078df2041a0eec1e503ba086a4f4d1b107ca3d624f3c2c705a9279685983e51e2d278eb13891693c305f40c5821a93bf19fc7f049dd984a2ce41858c4293b706ac10d49d9821a00ca4eac381058a242401943b392020eca4e9cae516160c1c57c49d182ae13124e7c0b50065272e2a6828c938351b412449bd991a2d645ce49b999f20c1465349b588a60bfc2c785b8935f33941838c9686830d041a282a0861b027418644098366102405a49ad836a06c401944bb89764eda4d5cf5d07c246ba4b2c05102ee05fc484896501a6075c46e49a5816210624d0c5770871264e182830b1945263e105936092fb0e0c0a8821a92eb039c2384971aa1259fa4b6c40d0d725d842334965804a2424028891101a5257e25b84e309ca1c1c28d957092ab08d40a9968c92a701c4036821a9293574c24749318cce132c34a492b815e086a492c315124924a6b658f1e923b15bc125451b8a36263a2cac51b0b29172e28d85ca8b8b146c2e249138a363e0a2f7c51b0bdd243e28d8da28f13146c3c4490b8a36545a484c51b2c81240e28d972e91ff146c91348f98a365cd247bc51b1f5923ce28d939c91df146ca0241178a36045a473c51b1211237628d92828b2f146c2cb40078a36001a468c51b21a117ce28d85f28213146c08447078a361c1a10dc51b0435229e38595fe914706743518c88871708841aa838a9117251c34a4885a12a0b7c84046918a36263c1ed40058022001406146378e4a131c348426f8c6e09ba43dd3110082515240ac58b0f151ff63c787bd29811f5e01d924a8c5318a4a3f47d5872e59b23c3c43f0ba11bd621185b28d4f00ec70e460f8d9a1fd22acc49f28ad145616f88ca86eb0b7c3ba423984722f9a18fc3810a2a1c8c359859485d71bfc37a86948473595c5e9402faa0a2c941ab8b26804b0af4012802f06e22472017c02504720af41b78371005e25f454a86a714c60af41a9846925e62a32017c2bd06e228ba012c2eb063e0af41a98375004a295c1b78975144e02fc3889352804b0dd430482bd06a600bc012802b048600744c9855912d223e451a821f26524ccc2d085ab0fd629743b083231cc221422acc3750c120af41a993fb0bd25c3c4af431f857a0d4c1ba88ff1226182438685e9256e18844858885063e224c4bb88f285d708e415e835308d20bac48792f311ed0bae2ac822b0f0e0baa2acc60f150e0af41a985588c1f0dd406d870d0c1e217c3b080f50a4e01e41ba8609057a0d4c1218a3f06de021c4b88a2312924ca419085008c1f0af41a987eb2666288c15e83530fd64ccc1ba80db0c121edc15692b90fae1c34286837501b60dfc15e836f06c6257c45389ed0ffa183ca11833513a91e1e11684fd14451d0e38685e928751a9e38d82bd06a60dd405f93528a97199c34a42ed81325d4c98842eb845a087c4b842b38e32188a158c0db0b2509fe10f914e847309fc2a58239057a0d4c4c9896d12be4d544b2427f8472264c473423986ea152c304888b0472240c479899d123a1c340ce837501ca144c15e8353048e090c13f88f7071a1fac3f18e29254650e409d82ad0c9e0bb418088ee84730af41b8854b111606f411c89ed145e285c3fe85130e1a1a8c10f837501b618241bf82b112620c843c388150faa1e1437782eb28450ac6289837501b618241bf82b113aa228c0a08a2b0f0a0c8c3c342b18a260dd406d837f048e090c718831514361e1c0a1878484730af40de854b06a60dd43a180db0c1208e412193290e365c3ca1b970b0b42158c05c80bb0fd61f8c3b092a30fa2214495c82ad00f201742e1858504f20c8c18a83210d4e21ec46889f513ba508c15882b324c921ee1ba80db0c121c6c15e83532e161f8c95182ad0fd61d84428805d257220aca1b80bb01725c3c10f82390a264d549969565072e21ec0ce8199278a515a43dc37501b60af41a9970b0fc64a8c15687eb06fe081446e892b10f624a246ec14102862552353c21f06ea036c11c8a0514de23744078a9913d2254c0ce85130d4e228a445c363057921ee44594388c1f0dd41bf8247048638c44178a1b145619549508e448ab34bcc513454b932629ac4ce8a9512ea0dd430785130a9629fc18f89fd0d460674513891312ea087c1ba860f0a260af41a9837f048e090c388887b0fd61f8c71488670276193c445830113c9152e4898975043e0dd406d82bd06a60dfc2a58559033e1a84513871110f614843f1813b10ce193c445892d13c926761b882bc93270dbc15e498f80e655ba4c5c0bf2509261e0dc86bd06c6)) (q (ReplayFast.packedGroup 6 0x47aa899cb6917a633a4b188c82a20b33ac6228d31193a084c5c250b7a16e16cc8d64edf86423b7a5acc90325b918ee5ac8cea86974414b564349aa1259fc1a583490c76575a897c37f2e9d448e05f80f0a20b4c9430f4105a1aa42248678105212943fe2228472a1eb49e446550f38b9e558a843d45d018e027c84350e78df21bfc3808518934b173c4d250d39f4e42fc20f90ce92e325c4a3b4db5844a36d2667ccf1199e2fb2841d083130141b690c92f920da124c82c4f8d9f1a5b848e783e323d528ae4a584ec93af00f402e89d6935f26bc6954a23944628aca9a8feca1a32ef41838be4a12310bc2855085a122421285ec9070dbd1a4628d821b0d22039c01950bb8a36086c0558032a173324c67083071a2942161b7908480ef240403b50918266420a847c66d268932266708d1517be3224662508582662602841c0cf0196240496f492b815624aa83fc33124d22472837c6672ba10e7e1848c7883770f745288021037500c61eb83d90a9a539a016c39f005a00c20b8c08702e140867a7902122fd3e0e3328f82a0cb0f442685053810e08b496795b2994b33dc65283051721412e6758b85060a327264bcc971a111afe1a386bea037056c80d4d739ae636243668d8490fb522c43e463d8c7a3f62818d5d309a13fde2e18ff694d7029453550299e1e12647c44a3d947a3e6a810c3e12311406e0749670a033591c6724bbb96160c2c5534b2396462eec593830917b50e7e8c0839f1e8d2a2610a8a88a003087c5584ffb807a012478a4ff99212034a7fbc56f297a48b27fac2af27a93fc68df91a7092646e27f0c289069d3f6616a94b505b526ae4d591a69faf2ecc60e8355185d25ae05a893712d5335614c82da96cf45fc2d990a294ef45ac2d99098805f00bc53b8b7706aa2d9a5e8cbd119a90206189808124591afe2ec86be9f173c847c54fcb8976119a7d6c20d042e064a7d5c5c32f093e6610592e09f23164452842ff8cda0bfa7c5d5d307ae55dc2cc82fe9f07199c1ee4f7f85f612ec17c4f79a43a53f47c34f779e3e0f8c86346758e0e165433a4f758042008cb77851a9ee7005cbac4f67929251da7afc1e50df2258a71ccfab03924082682cd051aa1335671c8cc106b2343a5f9ccd519ee0d545f94f5986c657927a8d01b21793d262b485852905172e2e5843c9e8b435480e849721b93cee2b992229e73224c95e4f35a292476c8e98105224d3cce8d986149c732f445ed420f841e38e2653c1b309d904460888ca692771c9449d45d78c5651fa20cc4190ba7174c2eb48318a8620c2798cd9f0846398a796c5f913f13bee0248efa9e531ba49bf4f258e4227e25c1cd2f170652b46744f1d88b64e64ac84f1b8e4a57d278cd2d70efd0d161a28f11a50e0b22785c37113e53bf68f190710932487a540c04315013bee02080451f2d3bd680b976b28a53bce366926c9dab0d6c65b4ecb848a0464a3b8287006539866a08cf506b62fc272ecbef1a7e0d6c6794d5b8aaa356a722d667007e3e9a71cc20903d917ee38b85fa83a3082c0e84521844214826dac70b1b69084e113821280c30af40304e31844e5c7a137c63f04dd328e2b7977a8d071c5c34148fd8e2623f2493c673124d1ade35b8ca292db18444b64df1887637c2714c4e1086a151420c80291c47151c2484e1d804a00ca2cbc2530b2d0ad61bd82b48d1f087c3474e03843a4f3a6edc03d2791373e1cb8dda8a43143c2904db5861258ba109c6090425368e11f973e9aeb0e5c9554d6b99ea191c67b4cf9a8ee0a24b0348d385ae234c16d4a7394e6090c17c4cb1ad2648824a1d61d12852d6e6998b85061633aa5abc30b060e2d6a506cb571419325e5cd830519612dfe64b8b7f060a339266dc37103c9329e08a821a99470b1c1a54c91825a063a646c2c50691322638b838a99034eb40e94bc39f4e10848674b9d8d6214125acc35519992c961148b6a95c72b8c77a841d1df52b8e211841f1efd2a6e057828c9533045c2e24a978e1e2b8c29345198a321c1a20ac0b108292a562718502952708841c74a91825e04dc01943898e2e0e22547c135025a00ca2cbc0090b2d2a362ca8a5095170e5c6e74a89841e02d44824a87891e1dfa542c4931fb1057e0af821a90e321c412748ed828223b2084c10902712a0e15f96fc9503011c7c8459f8cde167a53fc901006604240c7439b872a0e6a53ecfd7084248ca53dd1751f96108c8b5430182ba19cc15f830094f3163c33a4a77805e2cc253aca7517062d3c1838b688c7b18f416a4a75a8160c141858c9a9327516c4c996ab16d5264e4c9930e94e719b417e44b7896e1c1a538c4050bb91a1e389868694df3d148a983e1229529b62b885752d72438a535c0a908cd29a61838c0694cf3bdcb4d8fee94cb1adc35d85ae94c7460c7a983e1231929764f0959494b71af4adf4a578cca099a0afc02102bd295693d933c94a7240c96b4a518a360f7236dc6572ed91b5e36b86da949f0c643494a4194823bcc1f28ff094933e1c8f283e524392916334831900fd29067f18fe907c63bc228cc5190cde157a51ec499200d28ee26c973109a127be4f78d0e947359ac77b4a0d991628346834a3799ca021c5b84a3584522a92518cff51fda0f8477e49ed93da3e1a517d2c11ded12264a58488945b134439097309457125424c90009453) (q (ReplayFast.packedGroup 6 0x497ca67914ca59f1b2484b44a9809a061cb2c409b908e081404d84a88ffb15a4a4983e30ff94b262b483e300be47e23d9c7b31149236e1f194c08b3b167403a88db07b9071618c81c48ea7027492287530fba515c06383592ef502c60588a5ca58f3e248f383e5243d4b0e3d587df06c14b0699792b8972f2ac45b88b4327fa2e5a8fed1fd092e47d285ec2bd0e4216d42db90bca55f1824a8f52ad879e017c0318f26a557427c20e90a6a5432bec6138cf519e625645b544b18962086a944c42d24694a1e4bd89e89f970104a3d92989dd708547e5494392f6250c37f8eeb08cd4a1609b80568c530e643145283899a11ca93ec4e3153149e65e2878293ab29944ea527590ba07f4995495981b618244ac5271844a021c38b830b2e524cc2936c0dd1bea0ef43ac526b9a524996a9d8ce6a4b715ec08252478b860a1291dc0432a592a0677d8a80890f121c9a05239aa4a20da678cc09060a2cea592cb2519e2089c5c54b25845e2c926d5cebb29b236aa919c1471b3e37b4b5d8e2e93a3199c4e8523185be537a915d44321bd0ebe2c883ae82274b5c96e8113031d399604887689ca7002473294cb1ca547e601d942891f723eca7a4949929225c25becb7d2c8a47e2261c3d10985489e1be837919054866a818f68a17746cc25a90baa42b087c05f81cca41f12d426b4bffa6ba5bec9cd46f38de62ffa902d20b1ef60f8c8f84c95857a1c8c85e48f38a521dfa258c4b114511afe47986bf0e0d2df62c1858b22192d3e64a8b7d02962d3a488c911031d47fe14582a0913b227485f4c91829a3242543ca8705ad47be3598ef18e461b7a2cac59507b9272e15e92db139642f2571cae31de11a1e9758686a3b7177c2d08f0aa38f150ca9551bf813e5cea7c7d1ed1f1e0f8490146858b561a128dcc48f05ad46de221936a94db34cc6758307193906565368194a367090c03a8032a363339c8d7d2f31a514646303934ea31b574c8c5c3b9099d439e35e90e697c32f849798bd2a1cf42442764fdfa1ce131220ac4e9082929f653e8fdea1c31b344fe4a4b8a9e151c2dc8a4aa1bf4cf413c4f3b9e76437c2b590e09e7715a42b2856321c52f162d58bc4946b48b4b5e8f3a8223086c0888344886f10dc51a4f65886e3d941128afca00308748004f65886e28d45b84b0f95f654ec5874ef19eda3d942108ef0a30f106c28551858f2e49028bec4df0fcd28d61168a34835f140c0d79511095a57ea8bcc393072a47125b6d56b164d2d4e5a98b6ca2ef1da47cc80b4a0df527c6134a9b842a5812367c59704cd060638586ce82f30604028817902663fe20afc28d153602ac0af4fe19cf64a32796c7130e1a3002564cac919b138c602a96d6990f17d436c8f2c9373321c4dc494f9b2a253a085c10b2ec90d1605783448c270c2c718459f8c26167a4e7c51d139d3d06392906e8d771aec7f049d988623d02123c24713b10c3614a830c866b0dec19a44df8612137a527c21f2691259e287896685db15bc17649d58cd2293a2abc24713a90d9e2ab8366929b0af44a648ed860a23b28bac6030c0a1e2a8b8c0d12c15321e1858c86940b281461949c180822702500ca012351001e1298009000d439e37990e6a2bb08b4afe492d82a219b6336892ca2b345ac8bb849322e132ee05f8ba698ff2bac05f8b2295ef09b4ae94ac998fe067c0ce830719751106082844122ad2aeeb4e8abb15ee0d545645157a68604128aad1131f0144d65cf8b2d06b62dca860c01b00aa5a8265eccbd1f110f161e291a699f730d49cf8cfa83b307840ec88dc88ab44d422a90c50aca4302397c65702821cba8a9c1b31455453e0359570a17702bc85d41ed846607b27bec62b291a092a4a7c025065a253a7b8cf711efa0f7c7b2514380a20c8409c435d8e260d72899c13702ae163a03bc07700654416374931c918b08a4462501fa22253ec7c44f358e2618821e0c90307813cce196960a9dff00f40238efe9dab163c7b94e838196033c0194d15a67a266470f4c89895a123a31dc211041607b211cc2390c763b54194835904712f266738d3106b62f8a5c1c38f09be1f9a4e7d6650e1e1c646a9497b81ce25ea4e3c1c9203d244e32b94ae8b3f0f442cf458f83c6076c10d45198a5243fa25bc58f12250f062cd84e3096e2d62082c32302090eae2b9948d24590416139829b05260a7418194bb04ea0c541908db5059a14641e0812f026e1114082439d86ae0e72082cd5b0782076c0f1811b057a11bc23984f30b360414007922f08c6116c28d89ce820b177c68a8105220a10e42b089c70c8e0eaa4e3cc431a5e18245c143ab917a46fc86e913d22ca485c1d596dc8783046c7b983c08bd72dd45d0835b165d0f062ef844508e620c4284852f0a5a54242f5965117a22f3c007922f0b560f744af83c123c517ae6449105226655ac388838f0fca224c4708cc917922bc41af8c168a3317e42fe85f5228636d47b986d90daa0af42f5800f245e1654ab8851907b917ae6da963708e613c42f592ef0db2046c2ef8c89020a043c741860117063ccc5e98ce715f2271c6124f33aad61c5c1c796df0fce326426f8b809d07003c2e281049b6b0b644b8877e9a2b2de468a8d17160a36d46494105820a3cd479941059d063ccc08285b3083e0efa8a2c0e70169450e27f85fd08e544d622a85730ad2) (ReplayFast.packedGroup 6 0x418c1e58cce9bcb37946f3ce191f3937962948de520d210bc2394de590da41e481183f520ba012413b907712f223ea436c86d053a3e72436cde71e26408c22283f520ba15d40248de5052640cc916878d24de49cc1fa905d08de09b4228886d205a418c1f083ca9bcb379c7899023088a0fd482e8de520ee0f942d98473083e23cc21c90689c930fd4a4d905c9bcf496c14d82da90db0fd482e845108b641a420f945e87eb10fca3e83f5236e3e721fac86d1e260fd4834842d27750fd64368f13204615ec83c93110f1a49cc1fa4979a9322062436c86d28a241e23ccc3e30f3121b683b91b71f3a01e481194930f1a49bc939907512f2418c436939729e651326ebc42f289d077605480250096253c335890103b91e6602f803b23f248b43cc93970ffa08943c6871329565d0a4bcc41720d20fd621f95068117161402e803b049e1e34924825f0f1e1ef43ca874b0ad20f941fa808b2a7e55343898978999f09b48164cc5898e5c4a21cc5cf09c25604b4b8029092217142a386d9087132568fa8f8107c6484a63ec42120cd12de2bb96170b7212dc418466b96023724032806703b91226335848897e710b4a3e4beb848252225e5c15905f12e765c18b9d0312003a5c1c1e917052e7614c80b71bce002c16a4b8380a2111c069ce7b01a504e6004965902720b446bb80f917063f241ba8ec697070124004849324623922579cee10d9a3b6a522cea11c363b6a3cdc79b29f528061b8836f17b9239e131908e90db3c4c96490628c3b158c45c412b846204cc0958327031e0da6118802506d2501c97380cf1201079601288e7128104ae94181ad070200940f2812b046206b41b493e28a8b477c8f6849720b507962668470825704ac0989286836728048b5417183661242082c9ad259901fe0f281050c3a0d545b583212dda04140f2861d06aa2dac03f92d922d22fcc1a98c2702e22bec06d8609043e33842a289568c730d4c15e916917e6079430e8355020a2dacb76844100fe4b64389863915f617d42fc85df211e094c837463986a645a45f981e50c3a0d5403f810516d611040b896ed19c24b642d58fd905aa18e431f84730a5213c495d967d242505c673781711fb11876082916917e60d4c15e8b610c3a4b643908325148a17e42fa886d0b4227e2522c3250e421ac47af84cd0a0921b6b76810516c22bcc1a9916917e6187496c832519721c6c15e85df0bf217d430f8947111a258c42f84cd2836333a30eccc5197204145b096ed22d22fcc1a9886d0c3a31f2436d6ed15e632e418392788c3b0c8433b8af302e230642d580db0ec6151674f87b082e3054415e82590cda15dca76826d250104160b88303020a079410e832325b2187418a8c7d06a62e0a082c171062a0414b76417182c215140b88637a542338230ec7132dd905c61a982db0236151496c81e506aa1c5c1858cc502e22bca2a2c1e500fe0d542a2861d183115168b48bf306a627ca0f2cac122d22fcc1a996ed148a18dc5f68b9d03ca15342a28c9483cb2f54b768a4525b218dc5f681e522d22fcc1a98b9d09e22fac2878bcb0d563c6c63e8dd70e461c6c1bc8f250a86151c0f8894d23b614a429782a10a2e49f44cc886d17d13c965ea96ed148a4b6431b8bed03ca45a45f984f117d6143c5e586ab1e3631f47928b2b0c26249c5f44f2597aa5bb452292d90c6e2fb40f2916917e60d4c2788beb0a1e2f2c3558f1b18fa0af44964f1b8e360de41838657286a1e0a5cecbd52dda291496c81e5045645a45f98353057a177c2fc85f52dbe0c1c1858c7d125a2caa522d16917e60d4c15e8b9d0bf217d4220894712c611cc2668a4516552e765ea8b9d22d22fcc1a990bc973b45a45f98353057a3c6ca768b9d1e153c6e39085f90bea11044fc4b9d9e360c0ca9d8cce948b2eac8b48bf317aa0d4c30e89f3a17a27ca30ec22722d22fcc1a982bd0bbe17e42fa96ed1e4a18242d0861d060a31f4b3085ae8c6f4b645608bdf0b56247c5d541e58c122eaa082cc7d00fe4b6457d8a0319c101fe8b48bf306a60af431b8ccf020a0794b7685df0bf217d44a3807f0b42258457d407f864601fa31bd16917e60d4c5ce90bd197245a45f984f119de291431b92de973b45a45f98353057a17e42fa8947173a455c03f4b9da2d22fcc3908b9d19da131c191854a973b0d4c8b48bf3197213c467782bd064616d485e82d512a20b0c96a4105a2d22fcc28e86ad0d5e1c841a982bd173a4d0c08285af020d4b7e67692d58c1631f2968c0b7259f09ec15051db888e2b048ed830317aa08ac1a9832106460c5459592d9177e137c3f3878317dd476e2238bab088e2b045ea916917e602dcac48761111a4b3c5f896ed106e1c6c8ed943aa59f111c5ea80b71582562491e87e910ba08ac38b852711d22fb4183830b0a5e14a46eb8c7d1656054418b8965032545a68b4965b17a945a61ad9782a2cf4c443ca87550f1a49cc02085c1013e0ffc99c80c709b6549a105c20b042a063a8b2c18302f63fe28adc4232c7d453602083ab0a7a4ce284bc57325610cde25692d685770cdc15d4fc9a12e1e34939914d22d2459c967915b22ca111c29488fb1f9117ce2c8810f288e12b424685470d6a597423085f2a59f10bc8b3ce6b22c9110e22193baa29b14648b25097a12e45347e48041049145369679167212e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10bc70584511bf615b493086cd1c1d0866a4882178112085c0059462842f09dc0448275042e08640a342b59cd6003a10ccd89092635f4a3c82d4842f09d40078a07011223040a382d528f239bc6bb85550702533c3ca8755042e16cc1f08219051a0ad404e809f1c7e38d44ec8e36856b051c2d98677001e533c3c987cd0f2a1d540248089200616840619393010e03b40de8313054211141c08383250633c403f923917190866460800f1cde0b6c04b8021272606f4b1b8219099a4a0c2038470842f051c02480890702108c98886f50f2a1e4c3c8800f0eaa1f343ee821728a60b6c46082b50aaa021c146830d00424e4c10c81bd2c6d086638282191182153c73784cb099a0f741fb430d8702514c04b809f051a39b42dd855504b2499ca5b86771ca50ad61c080c3012e0a342aa88c0842f177c0449003054108367b983ae8113051c04485750092083413a8277245a1e443ee87950eaa1e343dd849f042e0b3c08d835320061684147830d06ee108c15a84011ada20b474d853b843e1232200c1470aea012491687950dea108c3c887dd0eaa1e343dd9249093e177c2008e2f202e03b424642b5884615d4024922d0f2a1d5471682b5105a087c74d4401801201741c182df27e2096c29c853b0c1a5e1415c8011000a2704043932916990dde167814700120ddc6e18d611b36367c1ba816b001e36bc6d3944503d63dca186c1470aea012491687930f9a1e343dd82cf0236168400481611f5a0dbc1b8830d1ac2366c6cf83752a9a0f84a658daf1b4e19dc7379446861b15d4024922d0f221f743c987cd0f2a1d543c69249093e00242118401061a03b415a848d1c5e3904a6582df0c8e4fc429c85f0891b108c845958328ae20b4bbd870d206e1dec92c430d80120ddc1c18d6d1aaa35c46b7830d1b1110060049427227e35b215ac575009248b43ca84230eaa1e3424f8e2d05da515c9ea882c842f051c801820d0112085c2ba8049245a1e3493987bb24920b3c14d80091ca2361473183e105be003c75093f10eea14e429d8ec30572043c256848d0022597426d845108b6100475942178b660a6c13b82750aea0b3c00483831b7e39446c28f312a9207ac16f80bf1779022613b820d05a237b470782cf1bd6051c8018d91042e046c1a9800906ee359c044816b01da03ac6fb828f05360dbc7058e0f1bda15b4021800f1bd202746ab8009070614a41c284711bf61144a2f92611152206493986c10f5e1f3c3e1875710f2225c84382a5056a4f5210bc4230536382a044c28f0012359c02e80431bd2383c74d85710ea2566439583e10112003c6fb8161092614a426884ad1bfd083643f829b028e36348018277298a083410b970504ea0d4c2d090bd1f560a3c8114fab8aea4a643c887dd0f2a1d543c6849f072620b483c8fab2b06515c65186090e1a41843118499111a1df44d29036a0f341e400450bd8aea002479884231b0a378402e83a51abd41862ba92990f221f743ca87550f1a127c1c98009105a418483ccd851bc201740909776a0c33eacac1945719461824351870d0c464ad495e5023828e372e6e584991c813b9677284991bc1405e0a38f312465400e05b8b9d1b192a4e38d8a92a00319fca7c486986fa195c4344ffda89e1fba7b2c421252921f627090168663159430c867d10fa0cc200ac0b900f60052775c6cd0ad6170cbbd88791cf3127c3dd862b1cf120561ca88149c53182415643198632114a5f5c37105410036a6f800d04bd209e1918696904b11644128826925b106c3588beb1c5248d44964e298d62125c20b91f71c4f38a4a1f4beb882e4802496c41720c123d6358841b0ba20ec47148ffc8d631ac421088f5083639ac80148f58d62107447a8e1923c523d620d936a8d63106c735920a8813142c28284d91c4e1c8436b86b0805700ac204482f905e408a082c2bd02090e661cc8bea8b1b17542c644858ada12122aec8f5125912262ae848892cb2e744b248d1973a234218fc5fd063d323602794848cdf1bfc77544c38cde130a540c3a3150110de073971c836306c464643459eca147421b42238446400208ac115068941de1cb9178a0eb08bc8ae42b58ad60ad219ac33306691026010840892cf1c3c4b34f7d8ae63df2244c54f091141be87a83caa0d306e435e834ea0c73e7c2d98fcca0bb10849a35033862a3e2c9ef502d86460dc44f950238cd2249252bc7250d3224ec52b40ef816e03ba583c6a1160d08a611493889f3b0df438586570ddd3d7e389870d1a65269610e821f04422a9231ccf9908cd0c7e9658ce11a262c1438d85df063e5c2c3f48889287630da18fc29306e20af42fc86390d6e507ca84895104222694237891908ce0c7c2394f25898212fc2cc83da9e273c4c38a871719c93c4e695871d19d134fe789871b0e2234fa789ccf30e1a33da763c97929e9379e6798d3d060e32826f2c2db199f2a3c9f541d585ae0754a3b486da88213842aa84e7092255ec08b43f5a0ea0fd482e886d20f2333c2118de6999f408c66790691bce21b483c85c107ea41742b6809f25324ce47e5878d0d8206f429492730a0e136cb9d4ccf9bca3c4c1fa905d199e0f848318e4988b610bc2374ccf87ea417443690790ada56143fc8797199e10cc94c8f9c999f0fd482e95850fe249bc6f28f131c9241dc237845108b6) (ReplayFast.packedGroup 6 0x21c3d7936902d92446351968680e301c413081108e0b426c21190a68767433486240e78a52039a098c22b2e0d039e5ac827316b213f409880e708dd04c65ac83b3026208c45c984f31532225c3bf43b3804a005c010814f0b1e0eca098c025026205dc38240e78462009410a806501ce24425cec025012602443824b9396b213f49dd4b6d804a118c035870496b304cc190819096a7146c1ec4af38b5e198c34a4a9982662552546c1fd0f5d29fe3ad8777242929762d792be94a743241b38a8294a31c349a64a359c524a9454946e38ade1b8c91649c7849e28d219cc19d067110267d489c721650026004840890db00244364439801210e2084c0090211079600481e4948b002452e41dd80120772335c0090cd512de00484b68be700242f94a29801245920ecc00903b102c600480b092570024495459580121652510c009217505e600481788d7f002435f4111801204420afc00902bd27fe0048ff893eb002489949e980122d624f0c0091da90f0600483c08b1f00242c741bb801206ea348c0090d21172e00485ca8ceb002433a49db8012294a4dcc0091f2126b60048f748833002420c49a5801228a22e9c0090ba5257e0048a9892a70024546490f801229fa36bc0090dad242e0048a50921300244f449038012278247fc009144123de004895e91bb00244a9451b8012146a2e2c0090b8917be00485ee91830024487478980121e2244bc00912152256004890890ff00244814877801223fa439c00911ed045e00481168e0f002446e44b180121c1a10dc0090435077e00484b083af00240eb8a9103be146a3fcc05f05811f3e004962712051f0e10a967a8f5f08949b847a39f1a438400f479b8d66336a3a8c21f04422bea395c009125629fa382c0090462276a380c0090322024c53f42e184420de435193d507164bf417093c08def08d43d1469b9eb25334547451f8646147a307cc092be23122018c45b0061183620184668b5b1a6ca7f43838706404a29dd36301e50e0e827838320a214a470c847108e63e54228842f26224134246d5450f1910061f08cb2870714648274381812206321bbc22526464fba1b5c36b23dd0c4e8d391bd0dea42c2186ce8f21450bb62c2879a856b024404989ac801f027c2e093d08013003c00482198a52085e21f8472828f22544a24139872e027ca97408f93722d4c5c94089934a5a245b640158122024c019400d8aea010c916879508461e443ee87550f1a127c89f853b1059002e0de882c80130224004800b1b1a2e746dc400b8112085c004808f1c0e051c05b8043001a533c3c687950f22127c3aa87dd00163b4476d828f1c7a44fc29d945c801b051c004808909323b82004c00904e6003400a81471aca12646c4400d80120b4410b400980120ddc0048ded002a35c40a3800b1cc61bd498883df0f1a003c72b927300d652c46e684951cb612b41c293af0ebe3962005c29b042d002610b829b001600341868147001e061ca4e800d061a051c02180890012161410b8219001e061c147813902c2159c1c98701049e16cc3c687950f261e442d5849f24e61d543e687dd1dca0ad4a3c944b1b9623ccace977b28fe5b3c228845b0c8a517c75b42b58012532c71682ed013a491ca2e84870625086620d82b48273010c00485850ace0e0c73f800f07be061c09c85ad0cee19fc6f38e0f049e1e443ee82191c7e12142178e368433422c6f08ea1092a3b0c29484ad099d04e643b88730f2e1f74a678e0b211637a2006c2170536051c044800b0086002412982790b0a10040068e0f0cfe0e0410c8e92801b051c044800b008600241298279001e093c3c687bb028e022410b86f714760dbc00682d728f223ca006c2cf009a04e2005c0090b0a051c00594911b1a01241278b9d0f1a370c6cd924905be0032200c4231d76382c0078529070a136433b8a448703159c9e14015828e085c0448009002a002c6c68b9d1b72370c6cd83e513ea0b446cf4015828e02240478217070201e4186800907ca017401e8393047a0a3c14d84011c1637a4211915b013a550c160923b0ff2005408e82d11b8d10061f286f50b660b441b783711d763a1c1fbc52921210e0605b800900ba00f41c98e07070203b4147829b253238f47688edb0f1a1e543c8809d093e5ddc3aa87dd018e04842464381816e0a3c14d8e3d1da244fa10bc2170a32003a1bbcd8d173a367a186c0891d4908661ef800f27c237da10bc089028e002410b800b292236340248b9d1b72366c6df8dc305421614315827b1516365a10bc089028e0e0405b87c128a636ac10b82191db6382ca4d8d848433051c05b8dab008608640a380b71b56533c2d987950f2227fc3aa87dd061a3abc1f28d78861b002404f85c129a25e1c9338af3011635ca10cce071bf637bc7078d6707ca17043074217828e1f04044821704e6051c05b838128a636ac04482192856381c7708e750d9a4ce210cc2db028e010c1c09453001e00242c2804d030e0c3410c8def1cee39b43228a8a861b0e040448147016e514c6d5919704321b347078eb71f9606f4b6b4219828e02dc1c094531b56010c10c85b30fea17046fd4219828e02dc1c094531b560f7c1c080952b2a01ac1468df70b764ce210bc6f71dca003c13981870a5228ea044c00f0a52022410b82191bde051c23990ff08e2)) (q (ReplayFast.packedGroup 6 0x3ab4a7a88190f2e533c70241f589323774087842300860e8c2b5851303ea14b40fd92611d5a1384b4b85c483f7144c36086cd1ce607ac2848e052ec64c442468eac83eb15ac289850f0a1a34dcbb18ead29ea20643ab92611ab21b04a4a41af835e3a140f3c4931d7906be21f85d11d79002603184e30ad60f2428981af03f614a40ff81f503ce3a0424b8dd1066e080c29481ff0a1e1434217845f08ba112c69d8d37121213e4004433789c614a40ff83c908360cdc22f845d0896242433c800903d60af421c80b313e910e60f587c083cf14a4287850d0872106c19b84e11bbe21f422f85030a0a02649ff8e330f12335c0f3832b1cd110e628984430407498473e41f583f614a403184e30ad6144c21184930932080c21c8449088607d42b84449884614a474c84490a1a34441f083df1afe09dc76044498a2610bc2bd44398a260e14256857a8407143c288850d1a6a352c27a8d4683eb018c24c84e3084607ec0d7810f0a5207fc287850d089207d40c48025026a25ec48484e51a4654342cd84ad099643247378d4d1a0232a4183802c83eb14a40ff8679095a07d20ffc5130a1e14342368d4509ea350a0fac52909b2110c1e4843908ce1bec66d81f503fe080c28684ae887314a426c81f503fe080c286846508721c84257cd2d17362a6458e44498952061c02681e303b61c1c04a43f98cfe45321f7c0250952061caca81d901ed07ee294806309c606bc73583ef07f210bc20d850f03ea07fc101850d03f613dcbaa8b9516323b7ca32811b153107ee29486cd0892124c24c81fb1baa3aa425484ad1bfa35ec74a83e10b6507ee021851303f607d40ff850d013e53d440b88190eae4e4c0e787790eee1dbc3f2934116e228dc0b644499cfa459c6f943ef87f210bc29486470c8a1b34376850f03f61b9428684cb1a562c6c6a684f717f2354405d83ef1a0d0fe621785290c8a1b34376850f03f61b94288850d1a3a351c27b8b1717ea352405d8cfd07df1a3c99484990b4a39f45458df2866f10842118e7c835f138c03186c30d82191c21f943f0a525cb43a093bb0ba2151c00d83ef035e1e349888e01066e200a0d7d3bb0a261444937927329ea35ec7548eb1289a2a540d784ae87df0fbc20b8e2708923a64760939707f11b0e03184e30ffe11d42b580130a2610fca1f85292e5a389c3a093bb0a8e006c96b84ad10061b0c2b848038a1a11247048df91ad210841f18d108d8715ac289886124c21e347588e950d8635ea3ffc4e300c615ac00985130a221ffc24b8e01087e5cb4430874127763b04930878d07f23aa49378417289a3a623ffc7871bb115ee9308ea88ae349846ea44e38792138c7468ed307923834289843f287e5cb43a093bb0ba2151c76e801b1b0e3b1496b9493095a1e343618ea289c70f2476980630792138c751854b1d8a12b424c8de325ba54342a7867909ca060c485454b8926018a271c3c90a963b7427183e10af5138e1e480630ae223642498eb509c63b122bdc2771b0d138e287850d09c5152e03185710792143c28683df11b2124c75a8ec509c714a42708d22895f389c74a44499bfa389c70044438a1e14342708529085e34da0efc4e503bd10e643f89e90b3612bc27184b087f3444c6bf43cf895a00c21e4c29d079214646db43c980c611149a183c910aa1e3414983cf24e6124c28c8e3b1d7a5d6c21c8eac879f146474243c98a323812138c4c70e4a152a031c0631dce09c451f429788da104c29688fe84e338441388e4300c60a4c7734271879e3ae41388d8b07f23a4414b8ec9092a110c75383c9230a200a221c2711b16018c77386fd13b2116c715802125a6022c771429780c63b9c14b843887f30a5c03193431dcd0f3e14b80631dce0f3c9a18e90879f018c773841f2e8e20643cb82931c224904721429780c611147734271852e09c46e2429780c60a74773427180c63b9c13882971d7215ec7488e110aea01ac289850f013e107c1fd88191db21e5ca58958b07e90a5e1fc82719c223a9c0318ee70af63a442898511052e106c22484311b8a3ae4ba383cf10220f7c5bd8ee304e238947154297ae823a9c0318ee70af63a441ef94610ffe204c2218eb9079e5d6c6e282971c8528fe14e8dc48887018c773857b1d223b6428785110a1a43cca1885290872117422f8d1d1a4628fc7648903086e125426c83f5009a27421e7c57511b1018e0318e10815b010c2b694ee80c7018c0568e91079e371421184431d4e0f8472683c888870f3c6e2851307f2312475c43f9870a3b621e7c0ad07f23a421e4c5130a22017c1f083c881631074ba540ad815a46dc6e240ad815a3b8c6598bf31d7102b6031851329261e34937927329fe53d475384171d71018e6c584431b8a144c03180ad1dc650f4748842f1d722ef4a7a40ad888637140208513085e3b1c75c40639b165d046c584431b8a018c748842326221e343ca92730f525d1cac28eb907be3a9c76c8f1d015a02c2031c4431b8a01042b794711dc633c475c84171d4e018c1358e2a80c7160c289851100c648b4aa983ce99e3110c6e28cb38a263126a7a97571031110e1fc84431d210fe61fc8eb9015210cc946886d07ea125476443f98a26143c2e0841d07f22ef6a69881887e70b7c1f944dd9046212c22c86e909b92e4e26492bb27ba08d439288f69533) (q (ReplayFast.packedGroup 6 0x1e341f0927323121644223846f006211448c7841d28be0a4489041a3818a0a748cd917f16ce031420e918f1be2010c24c919c818b0ed48cc80c504da43bc851945122fe533c3c68795093e49bc3aa87a9034646241f083cb136256120d1d45122fe0a6c8b982bd052644847e8824d0b5a20b420081bd231e111429a832900fd03161da91992e5a466cb06917f0726428c11d8fd1006e0ed48cc824d26222d9c3c687950f220f8493987dd04da4624877805d018a03ac200918f0b82027c24294d129ea0ffc39c860724ae068c10644018b2216e422d847104e25972106c47f09ba220a062d0a31fa2466c98887950eaa15bc01b83b52332509c3658161231e2fcc8bf960d080203140929189037a083402145ad8b2245fc7e8841b083e00c48c743b58b5a466c43490ef049a0ed41f183e510ce46248bf918f1e4249742288fd129ea00dc4bc90a2876b16b48cd886921de428ca4987950f520ed4430917f262e289443548618b5a466c126925d1fa21084430918e876b01e4434824d16ce497421f8fd1076a2c140c880eb19c230dc6898b791c524a94486486ba3121bf48c745ada8a245fc1f290a310d243bca498b670f1a106c937873b231e1bf42d6918890d3168474f486787c60f948c4841722fd218621f8e27232521560248efe808f011c02295a684ff314463b8adf176e09fc61048178e2e1c446a94813817e4fec282819d198520466198acf186230d46138ba7182a1c4c05f964a83eb118c0fa47c38bde16e21cfc39f0f851bbe53285ee8adb49243dd8d8327e113061be837906f631e225ec4c1097a056c96942e18ade3f2a021c043207a0b84a28904885c340441708043207a20448238043207a10fc9dd8f0729261e3493995072082389c2e8904285c3010cb96903c8087010c82485192089010e0218f931c324112021c56d0086108c170904710263c1c1359011102e409411d85850dde0fd2409c2e1208e0f94409481785c2411c783904100c640fc1ef881285c309dc78383a310260f8481f82e12089204e21185b320211ffe01285430a9a239a170c591122a12b429482e10ffd20468db8f92900732049a047ffa88a12b401189db0d1a133a1cfcb4b06160e7a3e1ccdf19811f061ab92f28f2f2e241d38b868f13050caf1478584c22f2a3c0ca0528d6521a0dfc1bf04091d960a18225010e49b2337c19f033a33bc65c82bf14b502163b28bd50cde02123b2cbd5060602141838bbf17be2fbc5608085175616ac11580db0f6248e41298353069a01fa042c08503cb147423941738286089c1828661121a1f9c3b78843252605ca042cbed17e22fbc5608bdf03ca2cac0438bd5044e1c6c9d58bbf063a2eac3048851010a48f412987e908f24ccc15f807e83cb07945ea466f97de2b0493c8bde83cb11bc3928327099a0bac0f2879f1cce0f044aa41e597be2b045f78bab004e2efc38d896917d219840a581e50eca5c2a0f2c4cd046a0c9c648872506a601fc0f280790122024c15a8763006625ec10d85a10d324afca75866e83cb133411a8c9103221da409a81e50ef3265c86b47658fce1fac3f488430ec22224255885107c620da39ec90902111bbe2e08397245a1b8cae3878c8ddb061c033c06500ce2782372c42d08cd0b1e1b182c705b1165637c86670b291b0e0328466875f407424c90dc806300c41d7845b002e008c0ad846d082a14bc3484675a556426a335c03b2d7d131626284630f8501c686590c307c23c8a036c06d00e11716028826102ba49ec44a8246800f014408680072d4d15ee11a897c8ae3249c2ae84d48ad71184b2644b3896619d22a5cb9d2cf1144e91f931285c311841eb400980120b82288c0091f39143e00488688a1b002478d409b8012026a282c009225d0cd6004833489f3002491b44e780124e9a271c0090ec912e60049276895f0024a9844a9801250e2246c00927e511960048784840b0024102444b80121cf2224c0090f01110e00486ee8873002445a43c9801221aa1b9c00910cd0cde2738788852f0dcc16d41ff80ce4faa0facf2507b1029e01294c70096240492180e716da11b2052c0a5014e29120f3c44703cd07ae49582a0835f199c5c940b19d561a62031c42f08b601ac14b40098a26018c00480b1035e07ac6c7843f2e5a4eec6c98dbb1ac6524c3c6926f29fe36a43a083b1002e150c1ee84971b6212b46db41eb816210fc91a80b0835f46dc058c1af01623a120f3c05103d228a479940b19c3202c20d7c0b11c3202c40f581af03ea360403181ff07c20f9474e8ecd03ce1644b6984b9064211cc101c52f032507fe1e48ed300c6124c75e886d1d5a381420e85b283f7116c1d7841508da14bc28d41f580c612646ee41dd8cd6253c0ee80e708be11b20d7c0b103d6018c24984991d7a37744b296d2816307ac00480631b4a02c424c8d8e816300241e48dc11b26152c6d88db70a5207d46d685c1083a02c440c92730f2e21e40d741f589c254a40048da10a1e1434270887d1bbe536cb4b8d990692367443f832b0a5a335a0f5c0090792018c20d8447085e37046d28dad0b8202c440c92730f2e21e424c8d8f0012018c2498db11b6e364c0d7c0090792370403192671b4207ac25490971ac5002600484e300c606bc0fa85131d0a10fc91a8e271c0a3774756848d10c107d628981f5085e) (ReplayFast.packedGroup 6 0xdc41a9808904fe12bc1859239153e2c849b38b48895f0d4c1b8827f0e260224408837f0c121b4c5008bc70c8e1a8c257427f811209fc40886d317b509fe37987eb0efa48e413f448584da0c0c17d864f01121684042807f0ca60a3c1b88d3f0cde1bcc3f387e3113616542428d3c8b2b0c2c3408647172112166288d4119a6182425443fd859e006c01a81d300a2006425b839184b24e8a0e9c363006a09b42d0801b00a2074c09a830301120d345758781137a31fc06d80f30eb21d84951888d2572187c1b3c27b10010ab672382a083a700d4136801b0606007400c8017151e0d344c94035826a11cc0e986d5055a0c0c026827904a6006c02a811b003a006400b8a91011202141b3898700fe00d469f86cf2c9e4e4416a82f709620e4485b85ff1ad50e46298965086cf005c00e801903a62a4436a82ad06060d9c03f8509006b013413c826300aa014401a801d00321b0424293a32d6e16ec3718f17215627941c84367802e007400c8a910daa0c0c0268279055a098c284966106ce4a3a0e9c1350daa0c0c0268279055a098c02a801d03a612142be89071de211ca0e9c6d5055a0c0c026827904a6006c02a8051250a0c0c84980890236074c5e88abb005e2f3c389830b10221824a4f88a50bd21edc6618bdd0efa067490a41d38112046c0e988110dba0ff45ee8abd1e5a16521fec3fd1a1e2c0c05f89de8dbb34341fe8bd883a71bcc3f587e30efa4a8c36e86d903a64bf405f8af48dbb1b9436e8b3106163002372c1d3039e4bf405f81f91c522b3236ac2ad0606013413c82530036046c00e8019002e0d4c1478371151e2a441b182cf011249ec36786d50dca1bcc3f587e30efa4a8c0e981cf25fa02fc0fc8acd1c522bd2379c38d2666205a372c6d90dba2cc4600861317ed1b76388838d0fca1fa4449888912ee1d0c5d246d997fa0c2c59646d5811220443698bdd157a2f6c5ec80db0e161fca369c3fd16ee343467f8b030286204a1fec3fd15fe342c65f80bf0e16191c45143fd87fa4fec57746cf9a7e02142ff866f9ad62dac65c8cf70cde1a8c70145ff871a1fac3f1877d2546073c97e81f919a238a460c4543871a4ccc682453b95d61e044c989bd16461f4c50642ad88e60c0c0268279002e099c2a782530036014400e80190a763f641a9801d0032005c5478a9115d61e044c989bd1646182406d82ad13161eda29dc2670a860d8c29d45438e461acc367453b8a9a150c2ff82a104f62a3c5488aeb0f02264c4de80892572036c63f853a803711cc294801a8d8707d481645958bd2527a23fc5b70d2d006e181801d003640b44b185f50bf2251a00dc017003a0064548830300361a5c237847305d61c94a12827108fe16544ed896d0a111aa620284728b5b08dc10d456794aa11e229accb716be0c1463d44e3833a1a3a26ec72513e11216b30895085fb1be416782fc88ff1c9457943efa7460b3c1f786f288bb1204020889c83ff05dc0ff4045acce01147224245804a11c41228472883f3bec7d1803f2029107626b8030880f1f3c24842c186de0b6201ec05d007a159c1c9823d013e107c91d8ddb2a860b0410e80eb0fe2492439494fb028a04740cc84e2801f0e5c00744018e225d9c39b415782ae00cc4bd83d30d52119a1fec70d0bd21b4a1e5c187009a1bb404a43b5950a3f52170c091121d093e03586c2849b11c4239840708cd09164bd86e4801f00dc2b1800e841b19fcaed42038b2256e20fac1f5088a031436e82bd0db24b2c14e85f50bf2080c28c888b28a212dc591899315d60b6cb6b80bf009a27da101c5f90bea03140fa86dd057a1b6453a8519111507d622286dd0db21b5410184b703ea09e4b308597129907d60fa86dd057a56546f2806705b5080e36c86d511f2146417541f58bf2054436e82bd0bea423c13590ff0a32080a0eec4d90061068e83a835117ad031628c8030814f196c98940318062111c005403180160314053828f22e60a4c7e8841b2332428c8cd856f048a01040188f4f049e1e543aa81dd00d6083404a81610346010c0bf817712561cac07b81f4841b106c85180311e9e013402181c905c210bc8c741dd883610fc10641a383925e1c0088128814f00c47a780a704ee4662053d1210346029c7e880311e9e09348cd81dd083651bcb0641dd8b865e1485141a39fa2448400580a72336170c20d90a30ad20104018824f2d5e1e343ca8791093e1d54a2e821f087e1d4c37194572b0645fc5b386a301b60e4c2d280f528fe1d6c3228f38814f1114005c0311e9e09340d1946f22fe11bc00581dd23360314b31845b0e76463a005c1a300623d3c2378277049a00c47a7946f22fe100422891992cc6116c8c780a723360a74149829b1fa244848b9945f115220641948757001601fa053c0311e9e428c2e0897907fa53d404b80a71fa1068e0d1917f076a11bc1e5857521450f2e2288401075a1fc493792730796463ca2f912105260a448cd95071fa10f2e0188f4f08a2116c8c483cb2535100602490a2876b00c47a7824d076a51bc8bf43b588e609341d181dd23360a747e8841f231e11bc297852d28ea117422f84f112be5c920eec3a300623d3c2ef841d2c1a07748c7420dacc62d9a0d1c0311e9e0934a3740c5a4aa00c606283b52332497c1da9199018a428c8bf8575053a466c01292b10346)))) (q (q (ReplayFast.packedGroup 6 0x24c03040a18e420c9c49840838e36020c18280bd0fd25c2c0a1822b06f2036c232832f014102f606d871b247a1ed444487af10a238a4a1d88370bce0bb2050c0830ab202f441f875d014102f6041871b0ede210c050923d0ec21fa444681c12e1502861bc822b01b6050c2ac844b01424a8c7148823047e0c143d7958910a202f403d836127e21e843ce9245050a1fdc29f932d0e7241bc08184a686c319742c584aa83830de411580db0286020c2ac844b01424a8c71483050e3650ec3a18837248e1eac3d387df24a60d84a7d81c102d9156638d87590fc6220cac4970b28761d0c05f92c328ad020e06d871b0c1208ac3c196df27fa04c499880830fce1f8c2f380870f8a4a8c714858505da16c49b9886f066a15623fdc35b01091fbe05580b308cd1f2670a87691215160633d8581249510ce21984668ddb572439f46b9833a121235ac0db003a5622320c71b01b600744274575804a2d64099836f0462024410592e70e01113606d821f26820d6c1efc7eb03a61d849ec43ada5464b441554337912a07aa15dc36313cd07563318640831733a41ad8be482e34bf494f93048017039c005412981ea48f423241178d92533ca17905881f3040415d40a5895a5d34a2240958d6a1ae452e4069812a093c2384033a1c65504019404b8436045c0b84033a44206548f680330096061c0c583f52b1612543ca921b0f5201a413b922307be480c70b84ad0a9e4ebc23189a480d347b40248195075a106c3f784e1066d012e01991ed244201a4a5883f504ee488c467878f0f7a029490183df0095029691084950f92486a025d1ed0b661fbcb45838509b254dc901403380d22c04034804b032a48840b0818702fa062c01280a507ea00cc07c8129037a111c4ff406984ee488c1398069222a075437683f500d6480c91088cf0f1a49bc2ba91b723da0f7c2268e1a8aeb07543768069222a01ac90180652442240c8db91a107ea06548f6958b092a1e3490d924911960b7416f8fc90c7e234a0eac1d52a8247b2226d4f10ff5075637683f500d244540359203004615d413991a12b161e34924927311960b7416f8fc907460fd424a921b2cfe18fc22681d509b648443f78e1322811bb6376922087b315bcb6a43d787ae0f642a7974c8fff164472347f391ea40223f8c365057e588491489d4873b1a8c1ce47d390861e22397c27515ed0c26184872e8f9f031436f47978952220a13fc21f017e09fa2bdc7691f3215ea3b1d3412b924cea3abc8a5278e0aaa3a3c86503fa164a39dd1e7236e4eec9a1947d076232c4acd8cbc8e6f04cc84146ef804a4212372c36f0266083c31d838081df0354077863a86cf18243da888925720d9c5fd46e3851e0b6a36ec8771cca099a189c3131fb5152e74580308a37146c54143818642152a0a7c14f07011b662b290008dab08f440a402b803200aa20fca81083d1b4e38d88168cd7012433544898a8e122218dc31b0ffd1b3e21091668487090c51046718372439a337c025199d194e0288a288c4b1bbc31e85ee83b307647b945ff8e861cd444180b725464e1415045958bd215267948ef88a3719c452944e3892e23921bbc0871d7e07f41bb4485a6820d6c9d6862484ab09545c88b6b090a0d5c5b08b3b06a6002c5928b8b171a24e449e85250cb62aa2242c00b15522dacac38b8a80172de4005830316d62aa41158b8d04aa2e443868b3b0c12121491c86230ec60d4c1ab835b111a220c03c8b61010a1d8495181ad2b12229495c93bf016e094c13d8279087a0a82242caa91676036c005830316d608ac5c685a10b562e3c7a0851b01ea1d743ac923d10864a8c3f492b92666121413d835309c654243cb8b508a3716840058303171a16ac5c78f41170e2cec3048aa900f20f8c28d8b511186211413c87b527a5146e59d800b06062e345548b6b03a6138e12a8b9106ae147c5b0400b971a2aa45b587830fd2222459d970d171e0c8c294800a895f16ac34086eb1731095625786c3155212bc9658b8d09c6146c03f836d04aa2cea28dc51b06e2138c18f92cb010a13c45c4819f15522e345b5871b266a53543f180b725460a8413d92b91675138e5c792cb010a2dac5c6854916c2138c14f4549971a2aa45c784af16d60db44c992788a372e2c1b88aa925962dac5c68939127a4bcc03f80a71675138e3f48889171a5c3459d44af96d62e3418184af09fe021454987eb0ec22aa427180b72b122cea271c371155211041818b6b171a0a8413d93fd167512be5b583032a762e2a242cb6b16c201fc39f92cb172111b63238400882b57249a042558c12036c5b5822b06f22e3c38b8939127a264c5a8878327fa4cc4098850d0fd61f8c04e85c7006e4a8c4528255011a1cb43a381451b460812209c05502110ff60c8943d0d2d0bee22d846d082a104c297852d0a3623fa13fc5e914a109f606d8035923e4c4c2d0803510ad074e06d822b0e365c2c91c87e30b4200d6951827d04f1007630487590ec24a8c44685491c51006e026805500a24a1400d811b003a006400b81d3151e022401a899315d61e045918c7f073e036c079819d14fd00d61fe8303006a09b4ae98017003a006454781d30036046c17d864f090a0b5404485a106a60dc413f84e30db212bc6a98b1f017e200a271c6dd186112be36c830b102e2acc2718b6284ff) (ReplayFast.packedGroup 6 0x576673828502ba0c945c0415d82ba0af61b78be306e20d8c69886b919910a160ae83711a5e0c0c0ae835319ce0e243f288931a620d8c109c65b19910576673832117020c8c0ae8d31042613fc5f18441024a0c0cb21838b06d63322109cd29060649920aec30324d6339c1428d1306422e0418182270e220e3c3f387e30fca4a8c449821304660c8c697861309be1f2c68f8c9919920afc0ae8301089e23bc129827b01aa0a9c620421397c6084c05f8b08850b0c0c1908b8109fa2f8cb128ce6843b088431a876306b610849be41499a4a052410e8b8082932f8c350819f1a321b045218a47004e2c2464c821f01ba2f2452780b90176339c3b184010a424dfc3258149028a1cc47b2421d9a4a34646738be3043a067c388835b26821fac584876101ba1a3c6fa81630a41084e5f182270e221b045e4838d0fd62c244c58d1326a2084c06e8d1884271b045e48469235d07ce15e84410bbe1824a4f970915f22a9c0f9853304265b7c5728bbb21260a14578835716190af622082bd0e361c343898ceb190e33a2014c28d005258dcb5046cb9c620b6a358d637051918c651684d88c5b18b43188372801f08f400740bd817a2ca2235c46b24cd187e10c90b0878b09d416d4383903223ea031c063235201041c184992385073e115861e80c708648dd404180c6010428c91ba80c7079c8dd40419fba046c85991c100824a248d486f5039e018c1e583c4839f007c1c2965080834c443c887dd0f2a1d543c692730ade01048da86b1013e17043658d5929ea3d942f8973b043e067c30381cf0ef6495a170c093046a0b8218fc71d0e6e2f8c8d883551792332418f879a8e6f1cdc694471d9a521c745f1873782564b2c66487c11a611c7638e8b09017e1cdc50c4721ac862c2405f81bd0e420d545e48cc90a3600d4098873781b63102390d643161202fc9a98c408d572f2428d8cc88d370884530465b8d46229a1efc22b01b60f7a077c51d1e2600d418189dd184a4bcc568815106a6196c0999679173a01e4077465b984a19045d4835506da305a320c353047213e61a6829784c2029e012869a806b029c01a8a75060613e48688133052d13e60538a7513a600d411583030cb61aac78989af25e6149c1aa885d102e5ad412e84f90c820d9e05b83668d57196c0de80a7006a29d44e9830309f642e439096b52c86529c40b825d0cba13e232dc371014f29b44e9803509f2036c05390d126821fac3b0835b04560c0c07a807903a65ad227cca691885029e01a8a7510ca29d418182310266053c01280a709f20e02053ca7501ce26bc06a80a689f3053474144398e2208ac1c687eb10561d8430397010e9237d4ab293290176179445c4035984a00d467340a793a608b405b93f6806b29d48f0860919d21c4c64186571416283c53a89d3244e21845e98035196e0d8c0538a6d27f642e41af8ce309de26bc32d93ec86bf1a840cf82b4806b489c4e98c8319d2195c389860910c22f4c0ce82b50d4633ac4e980db0c1233a43898c830cae489c181886117a6067415a86ab19c613c44d782b100f200d215ac0db087213e43dc82e31149029e674802519ce1c4c4e9830304ba1cdc5e98c25014e177c1af831e814f30945058a0f06d6029a12ec025056a097496d40a7814e26ba432c30301ce01849b789ae90c3087c1158bd28d932c1c5864249a99e092436480411fd115a62b48870909f2bb45818305156d15e6220827887bf0f7cb8543d98ae60f621fec327109e1a5c42785792a560ff2427c4cd042d20b60ce8204902f32dc665830718f5205626780308793195c1e44813a3fa417a269d2ed08f2134a408d0291ed1200e9858042875f0ebc85f4801aba6123c9f492d68fbf32149798c9e8f9f441454b42fb85f648ba3d5cd392a7633ca30fd5250c3d1e861ad85488f3b12d433c475d92ea02d2248c5b50d2d077e0ef8490850b2674142473b8cd2509239ccf7721b10bb604382ec80db05ec0c1892b00da2482399c5c31cf11cae1c487e711361a0a1a1c34706860b522fec589097117d604e93c52b0516b603585f508e217f41ee847108c600c471080790b5a1cac4de45ad82ba2664b02849109ca55cc2d6472b941a2bac15887808bfb01ac71093eb0a9e0f4478c45f580d638849f585f48bf31c344f745f588d20f6c2a78f8b2bcd11762839091194d0cbe711924c85ff0cbcb31409b8136223212ec2c50d66435c00a4023804a005c010802301223e6403b40f786e20bfc13b809104ba48d42be80f684bb111c04882ff02ee05fc01282a112562a3a07bc17702fe01340c28133030e00944ff82a112561cac12380f704223bd412e872313950bfe14d85f90bfa17d414e8293009a0244082818504d600940bb82ff28de061c13b86970d8204cc16a8fd90c7a25c431384730e461f3c7f88481113a117403f8721074a1ccc1d588bc8e670e948f1867f0e751c864e980bf21a22f4a382c48f05a91ad633885068d4f1014233465d8e361ad22f3c7051f3d02f605e8b848ab317a44b0453f86de0a821d6c0db11d204c41d687e2895700ec39986a687af181c1eb44a78c0e4a5c99f4047808e40521ebc7130c450d86934922c839703ac0e5432f84ee4082176c22d2b6649d450e4285990e3c2a0e0c08710f5040e25683d6817b2da42438b5e80c304cc118814f1302)) (q (ReplayFast.packedGroup 6 0x29ac3f786d7054103267cc929d046a1c94064869705d65094331846f08ce10442d74025846a061c0c2804d004a21cc648877b08dd00960c28187042200940db80e701ee1422064c7c90b22166434c4023819233b42398afb004633d417f84ff010a1d44184814319e60d3c4228849107e202c3b9889919c2021c2d588fd07da12640b6434f819233b4184802319ea11cc17f86550f12230a184c255019233b423982ff19c213fc0428751004633d432a8afb184e0dfc06d8cf30d0e16ac30487b10972255c129869d00f20dc41908ef1096e09e217fccf3004633846b5802319ea03246769263184d008e67084730612133419387250046082e2da86650d31008e6138473061233cc304846f15f61c0469f80c919da009c642866106fa039c042875107fa0c9c266823519ee1f2436e802305fe0d7c677832705d610dc430820a86132bec3808cf7019233b412a8225028633cc69f8309190a0df43308c2701b618243d787592546112c1b984a92572065c34e8cb904f60d3a184cc270cd20c7457d870108e6095469f8cf30e4a036c30487af0ec2223431185a10d2503262398afb0192338418480270e020c7412a8d3f184e33cc7a080db04ee00743d7430999c203243398afb19ea18dc9408253184e036c3d88cf28193338423980c9035f0c8c13840c995f611cc064800b010e089427f8cf7190a33d43858d6b061103266798473035e0324461c4f119dd0326042819f035e1d4457d8c2701b632141be870119ea1c4c67085ab2e1a1ec4443888d1136081417180c8835f23d4284808515f6309c06d8c8508e633840d782550282049446148f5984e34fc6428cf50cae35ac67085ab2de25c32474c03700f65452368c0db033a06643ab468799e634fc389870119e917d608f9514838f546429286eb0d0d04fe989885911261ddc42b87d110c61c3c1bd903b284606740e386a30fb202e4368862b027e140c2fa844a91cf005c0108f73046a1aaa2fac0d90be91c061b885ce8c732bf457488ed1561173e19189f321fe13ec13881f508de08d4266869705d6124437885af04ee1f242e7863885c31c6c170415f8baa057a105c20b0e01239630f90ae91b3279443848a98d1a22a2436c36310d9196e1ac865a8aeb0c842ba48cf88820a82465c1e922850526115814886d304cc1b446538266194a461c225153112ce25984b0917b013c8aa40098e220022380c14f0e010cc636383309173106c7fe45c58b8a574a262c215098922de18e9092806700cc7c7424d92ea0932426c5e916e50f261be83c88cd7345425f45138a2621321a8c13500ad068e1a890750cd6068a45ac48f1ea107860c181e1046d07d622081f491531a2c2e5444f889e3ee22f8c263000507660ec93ea8b9b356c418843d055a17c42e685ee91472bf457483051561222e45b81f9143121fe3b1850690f308dcb74821a90e3187c855486d92fe1aec2824855ab9a2ae2353c5050c961a9a281c37f01b611220f6c50903da140a335c22b15850b8630483ac808f21543358046804b0094170445d804a1172036c02500d9005601280148fe300943f84095804a0252025c02500951896012862480ef009403b4157804a055a435c025111521a60128e828e0300943804867804a2a420ebc02503ad21960128de490c30094547482d804a250a40cc0251fbd205e01289d08cdb009433647cb804a329a3dcc02522a51dee012897a8d2300943484763804a28aa39bc02512d51cc60128a888e4300944fc471d804a278a38bc02512dd074601281d08007009400145af804a16ba379c025129506ae01281aa8d8700944a346ab804a2502354c025126d1a5601289248c97009448c45f1804a245a2afc025120d153601289048a4300944804505804a157a1b0c3611945135611086f2889f517c7e743dd80a25b5a1c5d66f18610e261bd882c864b15341ee86a908cd0c061808f5704323d72180cf171eba533c3c692730a320c047b0431f8a7a19142f843018a52386423884731dde114421794f51eb50af631f94da815b0e4c95980ac850b177c05b85a10746594418942138a525b3a0aec4d916dd0526116822510c233940738b68814302845c08ce7057a02845c0815d050a339c0a48d310e22084c39282711a3e050c18095c30cd214a434a4301abb2051a0a4c0a10426057436140a1850a084c0738be31612339c0508d3117924d043f5898b1a2611a4277814881430a140738be31612087c10984fb09e2344c69280bf033e028468f80271932052c2828c40850b49ac6948213050a0c045f18ce72b864c0428f8cc886034b2c6988213004a339cae192f306ae1fc4664428584260c7c6734213850a2f8c6738301042634a4a9d92f326021aac01a43019a5e339c38b828517c605745c09653024a184c0a38d1f02823264af6838b1991084e1428be319ce088469787211a260c0401a84fb1a622f24323934108021f946928893130e084a180c28517c6339c3908d13044234bc38b8301023613ec2778d311792349432395f886030a145f18ce70e42344c697815d12aa347c32a94a109f634c2142c28501ce49ac01a828501ce0574118813302a2063cb7f918c850b594c697815d17024b2c6988647006213546738227295e0a1432b8357193257b466442858c8e2e041c48227295e1f943738893114d) (q (ReplayFast.packedGroup 6 0xdae0fa836a865b006c1b896d685e7005c43041f5805213ec08981f4805313fc27d84f1297212341b8844123de1c8c36f86ad0d5e07c416c852f00520a841968315118100a601496e90a2e0bcc10d448d864252e2245d67f24f6225c54d848a88cb140c44740f7a94a5ab469e407f84aa0214092802300fe235469e8b1319b203da15ac9bd0c122bac06d837f056a1d643b092a3111a38a4311837305ca19ec64742b595d6036c3d7803483372c8c04489bd0c122bac06d837f060611345ba8b4d126624bc15a86570a22066c273923d0f6a178407980f501761b4215ac9bd0c122bac1bf8b75169a195c15a42e393de2d5cb4f408f937a1e043048aeb01b60dfc01a808f09fe13f4119899308ca0aac171827b044a08aca0189ef16ea2d34308869d0e16195c27344658c12036c3db92a30ec2220c3d78b990e862e82171c993035a0d8c4de87810c122bac06d8303055638a413d82530362119405b82e30e6a27ba232c2a1096e09e4aca870710c90b8e05b88690e0e1972047c035137a1e043048aeb01b60c0c0448b2308ca13ec24682ab04f641a404780b705c6067c5aa8d031a9e0d6ca1b448d8112182406d87b725461d8444187af01ea2e6403c85eb03a62dd2047caeb1646123405c80bb08ca13ec044803506c60ca44de87810c12036c1bf86b70542177c00184690afe023c25d888d11061d8441592a31bea4d749cf82ab1c5201f41ca85c90fee08fc36887a70eae112c929814504bd12ee4de86090c422fec2fc448d88ca13ec20d8b23011200d419489bd0f02182457580db01e61d6423492a31046023c155939f04f61fdc83487ad05c649440cf8e1288cb022401a8363137a1e043048aeb01b6264c63f80f30eb21d6c951881d055609ec23282a10bbe5772232caeb0f0226f44c98c7f16464fec1b183031b92197414e91ef13dd0b8e30480db06fe123407987590ec24a8c4468e2917320b8c6558c8f0c6a32d21b3c3a30bce37c433a42519de6094202dce29114a016a18ec30b04a9095ea119037055e59da0e5d22f087e11ba098c3270261069e0c881350d5504c611a83fd099a1c94041820b002e04c494e8f990ed212ec3e48447085e48bc0a380b50de20a2c2d7414790c20642098c4cd2e35020e0508b0d0d0e34b40418b8501ce08d4675871b028e04c42668c91039600543bc81a68397020c5c286871a5a08d40a38131099a33ac00b80a10e362c3407381911f3212ec4308447085e3b5c0d3cc4504720f7a00bc0170042024435541318d0e34b40418b8519d604c40a380a10e36039c5868035188a19041ef413199d62c3405086871a5a04c4a8e8d1b08d204c46758b0d01421e0c3f587610fce226c0a3871b0d0e34b40418b8501ce2f9c0898d1712aa448c690807903221334b918d32826316846758b0d01421e0c3f192a3026201e40a38b0d01421a6413c413199d62c3405087830fd61d844288c44800302fc891813101ae0364000872c828f020c1908b848107051c041816116b6147c825414781062c341128161014233340a38be719d62d6c8258239053e1f9c3f587e30ede4a8c18e81251a42050c0e596a8828f33343438d2d01060c0c0b08b5b04e234840a18ceb06f62c3411280a106de13cc6228d2701b6069c232923d06ce5622041cceb010634cc0508c450c122c343c187e32546229412987e711361f149fe871b01b6089452686131a421b5c64e8683028255fc12b850d0c92051c19a85c711e11b5e18a95d281072c3405087830fce1dbc62293fd044a1a1c6968677064600c42638d2101064a9c68b812509fa2f9a18ecb0d01420c74ae9869984a65c9c6224687961a028434383030d3201e413e8c448d330284586859301b63112343d53b19d5072e3be819d03960e22339c227071e1f9c3b78973266118769f6885d111248f4386860701ba4fe4ab0957d1bea504405d861c8ccb430c8a5946723bd178e11d85830ac6524c3fe85e30f19198e07693d48c7b1184ace463782f23f822afc55f0bba1412308c84d16ed0be62a682f88b33027c66e456b90e2431436690c2897700940c8443b81b203d221bc43b10fd1046223850a881f3e6c63e907287db08ac07880f32b12021c06e8b3c87532cdc8f08ba686fb4aa48f94103a0da040c1afca1f09323e321a7d22f01410c26234965c8087010c7a3830928a23d4a184cf1500863d1c18491b71dd90c260218f472aaa010c7a393110f1a49cc1a7911306123d321a7c043087e3d1a184ce272a0e3d2a062c421237d010e02180c51ea5010e02183091e960d3c018404386be010a184c3a3061202cc2ed842f2b020ea21a7ceed1e2a14a4367404387460d3c021435f83ce00c21a7cf4709323d52184cf551e2a0c247768f2f1e8e09e42d08f1509320032184ceed1e8e1bd4988878d24e609b401686fd1e421d7c7a542118a5a0f020c9c6110bb9044e190802481ef1c6c34740c98a5248ba012c529004a08d409a86ab019215ec3b48193246a4a74296846f01ee044c278950d042248bc01a9724842315ac4a984bb0dae1acc31e411388de03dc0128235026a1aac07388e7253a142486f857b086e1c0c13c40f7804a08d409a86ab0192039c473929d1cde12dca21811301ee142421b840f0df61f2a07bc0e711ce4a74a218235026a1aac2bd80f706e207c207bce6f14f2) (ReplayFast.packedGroup 6 0x11f408d8b5d093a16cc0568c152a960f2415f908c815b0e8c1bd84a90c5a19ec056906288fb0dbc28e90ff01a20a8413d8991132a06f41698f5909ee0abc60a891103420cf21c0c511026611f40bec3210a260e04377817d0ae9145e099823102a22e743b3447d98620c840998231045a145c60781510ece01e45ce80d508f9145e1168657060e148a289c0d5131e01e42c945118a222edc5da8ba706e70de4116870f0c8e4e24a9d92f30f9e5c6442b867b0d8a185c1b945118a224e1c61845118d824e1c61985110b5657dcb8c4511a70e30921e4d31310ae212c42d88431866217c116870f0d8257dc3e797190d8a185c1e48c052be2261c615895d1859143638780bf111608b49c48859103a17a43e784990855140e5a48b2126ce095227fc5cf06a64e0a27dcc430e02020a278c35726a912f65ba8b2f1742121c5b24401a6821fac406877d06b61a842008745092e4f3225dc2d7055e0b6ca32836301790f2e2f48082856b15cc91687950eaa1e3424f836128d2515c331945c83370ad40cd43258e4a09d4145886a848709d4175826d0e5e114c23c873b042a056416185af064a11c20f1c26d04ee1cbc2298073245504be0ed81e3026e04bc099818903ce0f2c13c88dd10ce51cc2948473085e19e43ae8875048609320c4c189096f0c8ca3944b5acca1b4c4e78d0688db4a04818406f88c601ba235c11308e50a3614693912c9e17bc12c43d1a8863e0c34942678dc2284413384c721bd099e50884d104f22844370847108c612d42c7870107a60f44256811b0a0e19c451d870908d62364167856704cd11ae0178bcd05da2aea233c4cb21bd04fe50881890dc209e499e929d21fe09e420a82db05aa15f4086813f030643fc20a84730836054c09a84672366090c44a82a088cf15f474b86e1003e27f47c688190b7611aa09fc10d08e259fc31f9447027e192c23381350ef50efe20a81cb05aa43fc23983f1091e5b1444e9401085e120436783be87e30b5423890ff04da04cc397901b026a0fc495d86f929da11721f8cecb1291072e1f88113088a11b4150832107e2044c27785290a5a11a411a8029253a1da400b857b16a6292c0e5858d14f21afc16a446d87e2111c0894459888a044a184c3090225105600983f186420b6a1e6c06d054101fe03f889886730494172432d99762b3a0fcc60724ad069606b9514834307e40d081a50a2623a42c942e5844a2a34bb9411d833a1c3408e429f98662cdc46283151809088e22092cf043b4b0498941f5957a4bcc56141d988d2316a0d8c645279506a60c381d882b717742be8504827f11c4201847281472a940d88ab7027e2a740fa822302b62acc558852510c61fb40d4953b053e028c181853b06da2a8a0d4cab303ea2ac409f8a9d044606a2051c1b1156e04fc54e81f50446056c12a8ab31562149442c877710ae212c87f80a3155e173c3cd835315464174aad41f580522adc0d8c15b04aa028c557813f153a0874552415b81462abc0ad81b10e4a07d423a8477155a11a433384c7097a503a0fac1b100522adc552813f01462abc54e819f082a4bc20d8cab102b62a9409f8a9d270e4bcc0fa8ab682b72ad455280a3155e04fc54e815b156e00a4558927f10b6210c98081b115462ab41d38aa1062a0db20d8c029156204fc54e927f10c61fb49808aa3123657c4550415b827e2a74552835b01462abc55a808908d9028e559815b156e1c3454f860909b604fc54e88df11c606c45588aa501120d6c9a0936d24721fac3f185e50bd2178441592a30fa209542348aab01ca4e6c9cf827b014641a49ca8aa30d3e12a431783388363056c55b813f153a4e1c552415b80522ac4552815b03ea4bca0adcaa5027e2a74a9d930115d6261c551413f827e4b2c55b413f827e2acc54f860902b613f412a84f3256e2aba0adc13f154a4bcc558413f82b604fc558834521fe2a941ab8aa306f22acc0d885e904aa13dc5578a9f0c122a9c2929539195e259c42b8ab525461fc429f8aa104f60b9415441b1827e2ac41a28ab3035324d454f415b827e2ac41a28ab301a209548078609153d04fe552835715460d4c559823309fa09542f48a9f027e056ca0384f3035204dc557877b07e22aaa0adc4fd04aa2acc067815b0ef62aac1f884f3155d056e14881b0827f2acc1ab8aa3153e182427e82550bd208cc1bc870d11de04fc06780cb0e2e153455684f31542198455786a109cd04fe1198357154623bc559860909fa09542f483790e1a1b042798aaf0d4204fc0ad8159155a0cb4550413f8466501c27e8867299a0a1c76b93eb0a7e20c44d082670af101ee06e86070e3608ac1bc87eb0fc61fa43b0882b111237d422c941100f6160c2f285e1279616c434f886f06e649bc32c83cc824718bc45f411d8246047497a4123a62621643bb822d027e048c81b448d896e192424644b78b461814a90448d8c8619fc4b095210c06203a03fc47700fd10663d9942286d7436c2d991e4865b198427341f586a6173a03fc83f109622ca014c1f50e4601fc014832d05a21b7c357836b09fe58dc27d863727450cb601484fb022501fe014801300fe0dc40fa802909e213ec39184ff29da044cb1b841880ff00a427d84ff00fe044cb1b407f86d607d4014852909e214bc27d84ff251a0bcc03f899719b501fe196917b00fd))))) (q (q (q (ReplayFast.packedGroup 6 0x48c63a802918da03be01490ff06e240b40b680ee824706845da836f024605f45a281b118e60c2c0e385290061071e0be8b45036231cc323830b15ba08ac18a8913181d06c6191812302fa2d1456e81b1181e147c0a583570142021c180827712763d0433c41b182fa2d143888add27560282091c1a1176a05f45a286c118da047409180ac83430d6c0d0935b18d906869a087eb0ec20d6c0be8b4515ba08ac05080870342262c62741a195ba11a46fa8c5882fb1b040d0810518da039c0be8bb48343068460786c1004e071a0d0c1b1034231ca0d8c2dd0e221b0456e832703622ed41ad81fd046a1334118814b033a324437882c92cee1a3a118c4cd046a069e1938c910ef200540d341fd8d82071e0d88bb5270e31b20d8c12b01ce047463641a18d8219dc36d8105176a039c636417d98e64d043f2889315ba08ac200865b0db6319c60f8987181d048ea9d83050fe2303a070c14b0e221a6c3f488890fd620ac24382410fc61a8c19d835708d2048c4758ad115aa181c0fc9191095216942d485e10c5e15046ba9245267e0384141412382961c4434d87e911121fac41587e306ae05f430393550e925c04ab281f90952266c2c1812282fb11a4110817c82d3052c39f87eb0ec21f9c3b7846902d22eb2091c5e50d46121c091833a82fb13bc2008c5482d311a44d389a9187208ac20d81bd01ce2cf41f687af06ee03d40b4411d8a3a052c08e8ae118ea27344e48c3503422ee40be8b49188a071c23941a195c20d549c1411d820a052c0d0811d15ba26ec4df865f1769047683a814b03fa06c44c88995174e0d6408e93ed166e215c42c83270fa21ddc12b41fd959e070e9c38ab88343052c0d087c1159d06860a581a10f8230c20d0c14b036206840f241b186ae561a0d0c0d108364c4c42b87d1037a052c351851d21fe04144c8899506de1b9429f8b3704f6068419e82af118d04161b98104834b11a459e4171915e2224456889b0c35052e0a58c21034a0dcc60e8171174a039c59a8acd182a49c460b4171959a307c0d28c23182a4d9c60c835b029630841b98171183906960a58c21005230740b6c0af019d052e0b6814b184505b60b68c19183e070c60e8719159a08b433b898d131217a4191900f0ab214343e786030c0a2e942b2817d28ca2cd408d82ed036105b60e18c1d0296308c0b68b35183e2b340be81a48297052c9658ba482db070c60e816d034b2e949c38c1482db070c60f8c1d159a26344c48c15038e305a0b4c1fd01d605b207ac169023e049c07a80f1087606920e3c1bd08361c6417694a320a600fc06b80d90be9070e0148c2303862e9427e80291846070c5d2832301ce2cd45668c150456307c60c85e90b2a0d4c0e38c03060a050448696df0fce1bac3e282ef055e0b520e3c52906461cea0e1cc15183e2b341ad9367183205c660b935508d2306a0a5cc15159a00a427f8c1c820b02b463b40ef8b9e01f200cc01900420a1c082407d986654ec0778c3302e22edc63982312b0e033c1aa8c210a36304435990d706a60974178885d247a218ca9d830306f21c644e2822d0052071c44580b90176070c13280f5089201f40a2814b12b6318416d829f882a218409f847104da406a132cc3302e22edc63982312b0e0d5461086b321ae033c1a9825d0e3254ec18181c7111602dc01490ff082a0d44290851b18220bc442d884327b60b6c4308a1518d214dc1d38c6120360f4c33594ed2d9d071e1a995d882e34784067c171019e00a41b8829f03b905c60678c3325960c0c06782310e2a30c45d38b370f0204941b68747111630540b280eb06f62242067c0cf168e4b2c5db953b06061e041b693031841033e96588cd164208c44668b4525e6235c1aa830328d60db459a40af86420dcc118822d0a3a43fc067837105aa0b6c09a80af0062079c0c38beb00da14040e340af86e6033c1b880ae819f30c48f08bb506420dc416d811b02e2307c28d80cf181d02be28e90ff04ca008419082db06e653b41e48beb050e0a2c05780ab10e60f5c5258fd887af0c8487f855d268a09b410b857c879314741c0c0cd08e5099619082db23c20e0419082db025a0054118931310ba222428e90ff06e60b5443094ed026a1a5429083c907ae1da433f885b10122fac788897f051211f4132826d0a0a10542be447d802a3e6413c8077077603bc1df83e687af19fc118837323c202b428e90ff0306079c5f583d7022203a4a9e8bad134e26a424643c984625c642d580ee8703111c9454373846202b461a8c75119a2d2446b92f306060c1c60982d3177204cc289851685a70d4c1aa84f9184508c656f80ad15c22b3c9658ab9019e2b2c18a836d26022b32067c3072a7502b60568adf159e033c46680a2819f02b411880cf15a60b4c55c836981a21b92169c0ad270e2b3a118c22f159d033e0568add0a4a218c3f680cf157202b49a08ace819f02b456f8add0a4a218c3f68859112617a4387836f159e238456683732e2a028c11881330dca0da40a782d3019e155a1b9cacf06060e3a056c0ad18e614441b9817d826605f21b9c0ad186631cc28888d725e60c0c3c083570f7e3082056c381015a2d144668c30815b0e041b98b372b6a215c3e8885b10762644288822d0e1e1b041b7829f09be3014afb97190f9e16ac2d385a30bd217841c5861701a2) (ReplayFast.packedGroup 6 0x301a03fc30701ae002c091807f0f0200d407385ab01b22e8a03fc0d70c8e01ec09180e101462ce42d580d9164213cc5a080f1167e195403f88fc81b31c6c9a0835b01b1038618180d701ce029a06cc6470fce1f9444d88930d021b9c45340a7814e2ae406c9340814f038439f80a681c3191c091871b0fce1fa444d888901b212bc5d440d98fca224c32d80a782960afc3c280a681af00a403d81230e362d2457089cd1392039c190822b1772020c2d59279060e304c16993332652073c3f387eb0dd6180c302889b0d021924321898b101d01ee005807b01b200a406b8ae081b3002c0b0803f01b101ee0058161007e01ec06ccadb00fa49c461f407b82460364113800b01c24d049b39633024a12143f387e918a2270c4e281f70ede2224234977300f6316a070c0d901c203d49388c3d09e62ea207ac00b176e13cc63440e182460364005871b01c22edc07a8c112756310a07ac00b062a03c463080f50f7e052a07ac6ed115503c618a95f124f6052c1578357206a1cfa070c123044e1c6c18596b30c8e184c1ce87e5295e052c44986572d6217a430784fd175e57c45d140d9844e002c091871b15be0c2cb19864715720dbc2798ad90d4217ec4918ad706ae2b3427e95f115a62b2c2f484df115a5ac206bcc7724e23112067c0290016048c56f8bb718ee4d9c628843903b101f6637807d020901d60828c70807f033c082400b81c2002c965811d06ca1fc409380f5045e048c292885b108604ac28e90ff01e2106c06882a100ea134406b803f02f9035e59983a7167d01d61439597035a1aec2d7832301ae04dc2cd8867102e01ac03a827881af0d9404ac32305b500fe04a800b01c206f4091871b05da4d9482993ab007e047c06b80d913062614a8a412781ea038400592cb023a04ac04a81230e362b645a082ed2756046c7ac8c0a81eb038427b80f183ca002a070c00b0a3a43fc070879b02da03c4005822f0246025429288630fda147487f80e10f36561c3c183530606147c0938ba317620c1435e81b92ed64ecc59090d7277e0b1400a85af04f2387c3cf8baf2ed2395407a850a824f038428f83030246002c28e90ff0f3602549c38c1318d60c1435e81b92ed64ecc5a490d7277e0b1400a85af04f2387c49f879f18a6318cbb48e5501eb100c0d040f1801608bc091852510b2224c3bb88571096038428e90ff0f36147c1b180f515c22ae407884e3269503d604a832309b6216c42181230e36049c5d183a727562ebc07a8b20824f0254005832309b6217491e885b10861dbc9c3833918262d241d38c6301eb14dc73340f195c2397c55c40e1801603bc08e4095801619dc04a8ba9270e13ea04ac00b259604740958b392a760c143f88c06801702540b9800b187e13f461b400b812a048c0e1817302621c6c00589b7136603845a180f102964eac28f8c0c81e306f4091873f0fd61d843f3876f04560b9407a837681c302540b983691899002e04a817301c213f400540e1812a048c0e1817302621c6c9d5812702960d5c39f93550fd61d8409181c3010e1c6c04a93ab045605cc09887af01e210ec06b80e105ca1dbc3f3873f0296049e3f884fd1811038605b8233037a048c08d8127023e501c06381690e9e267c4d18728812b02545d9832301c211fc0e1812302624d043f187d10fd61d843be87e70ede30fc1ad935518ae05cc626822b08020ce412b8c651686052c20181a706c606e41049769098621b2070c1c3024604c49a087e30fa21fac406877d187e0d6c9aa8c5702e63134191822b01c22d0c2658c5f263e3194201825702960d8cbb440e1838604c49a087eb0ec21f9c3b78339187d02560e181730e02048c0708085012a13340d28502812b070c091813102e6038404293410fc61f441ad872506461c04378847f0416141404a938102961aec1b1851f0512081c604911b034e0c1428140958646082c23f850502e630dc0e1812302620d6c9aa8c4726821fac406822b04f639c499d8c4b012a10340c985df0a91038609880e103f207f40e381b083fb07e409181c302622ea40e3814b09e205a20fcc0e10246070c098871b098e06945d48baf27561d945d1851f02d106960e1822b02624d0409284852c4a1f9c0fb819d060a1dbc0a597730a3e301a070c123038604c407084cd16422ce41ad93550349038607081c786461c9410586f108fe141400183630512111c15040e18246070c098814b06ae11a40708bad26aa2ea20e1c1730262048c56d8ad309fa2ae40e180a3099a08d40d380e083872ae4b1283051596147c0d8c6b9029505ce09881b115b6048c56885e903862ae407380a3044e15241ab8acd064606b428f95970d762b2c2d783051e820d2c0b98ad6838717a411087a08363106c239812302624d9c11585e903622ea40738b390b2a0d5c0a58323035a147c27995970d76301c61e85af060a3d043c196df18761f9c37587d2836304c40d8812326ce08ac38d859506ae052c28f8ba3275608c459041b1824608ac073859506ae052c19181ad2b2e1aec2d78f410cf2209a098c70102461c6c0e18ae118e2020c0988b49010e23b40d8867283870d4c2e78c7106a6173c0418ae102622d2404381230e3619cc9d581b18606304c294873a83432eb49c38c5c82fb0c8c28f8031060a2b2a0b6c1c315c101ee03d81f88247)) (q (ReplayFast.packedGroup 6 0x14b420397252d8a120443d89c101b62b2497b402b92ea00ac28340bf830e209a05dc8d103d502e601180b91a7e2c4c69e8e6107bd019e01f806727d501960ee827b137a2bac10e8a0c809b11c487f806b00ca09ac1398277009a21d4122824f074210cc2be84050d4e1c8415d83ef0d2d00fe139803e81730c7401140afa3c60f0c87b403f807e02bc9dd402f800200a401a808f005e01f2057c43f007d02b62668a56814f34fc01180851bce1d441ef92390b562c4a04ac0a11ebe14cca4f8af8811b08e4017cbd115762f3c4ac802e807f00fc16d407f846a14a421786a9031d00fe135803e80fb26f4171839f15d61c3435183df033500fe1b1803f05ae01a67b388f280c35a9439284dd118100fe2399541007d013e027847100f23884aca8069105a21d45758a0d056226f2025cf9711f6415201fc27704d60b5c16d946506c60dc401f80930122018402590ff0afa11c47b384cf0b3e10bc03dc7b90a0d01860488093020e0ee4a3b845c807f0b6c1b182d704d600fc025cf670efd00fe13582d719aa1b8c26c946505b60dc41b190ff04ee15f4238882710ea041c53886c30e421c2401f90ff04ee15f436184710742581c26884c50c1a141a01fc277104e19dc0d1841f05b60d4c87f857d022e1e4c3e68e9708e2000420d807908b63d9c283846d20ca288c836910b122a1d8c2c281970ad200fc040830f0282012c427863903ea2bbc89f87d880970dfc06d8128807f4bcc1ef88a2806f1df41028163206d006613d92b90001002e30480db233e0ac4ab393130bc200dc42b92a31c520aac02e92c52b620232000c00b005200045678c31007e0064011804b186657dc0308c250b56021c1d295e1094220e4403406180020064011800b0052012cafb8acf071600fc1d480bf184a0e94aee84a11076207a025c001184a0c8c025806100020064011800b005230d46188acf07522cdc13f8235099a069c0a54061900e1db40008acf0032008c01f800b044a021cbb983e900c204ec1dd8cc51855012e0008c250032008c0058029071600fc40e8839074a577419684f3185a126c23b8271185500660008c25007e00040058029186a30c45678019186657dc0258c2b11fa227c3b8880d00c20ea498f807a80c3089404395f28097002c27e8001003230cc00580292bee018419081530016132411a8001186216ac01f8029186a1c3400b929d00f2024c03e889f0d02193c32b95ab257630147c5826f03a2012a03ec7e1107a0fac24e83bb08ea12fa030c001159e2e9c10f8c31186616ac00580292bee00fc61a870d166e021c5018175180a0c0caf8927b1fea052a00cc001001600640d78c2a803300045678061166e0894005803f003101860058725000230c45678235099a009c1938469002e30141058c2907b61a243cf8c2a8033050cbb9876b003203741de403f8002002c08d803f186601f40308b37099a009c1938955038e13bc6028c2b0296182c616407d80023094000800b005230d41c5803f1866046c618870d00fa0c8c16d835306c650cc0a5407d8002008c1d2800b00522b3c1c5803f1866046c45688b110122034410842b016e0cb405f84f304660ea46169407010e052c1f488ab06de0eec615820f198900fe0008c31001600a461a870d0c8e30942d5803f071605c40c086e70dd25bca01fc001184a002c0148c350c8e30c40308b37007e132461588fd113e211c406895d00f713bc61640618002002c09284fd174d00fe0008c31184a16ac08d800b166e08d418b8321180a06444aa818f0cae01e4615813b100a00662348c288017002c00c80ef0209006600080190e0230d200cc00b00321b041b1811c8033018405b800b007e1b0408e80ad0002006409580d1166e0e2c011822910b22074aee8c2480330004005803f00c22b3c05b870f174e01ec00c8b3680f700fc0058001174e4fb442d8843015a0184360811d0522000428f8c0520d20d246168e6700f50186005803f00c21c3c000807d02362b3c59b82ed184901f6005803f012a02b203dc3a718550186005803f015a19dc36090ff00020584193811d159e30c4030822d174e0a84143861d18520b6c00080ad174e1b0408e8135025a00543bd80750996060c39e8c2b037220a46164075864e1da423f849110d900fe0008c3501de002a00cc1251115002e6178001801601fc067807500fa00fc05780a7176626cc4db8adb00f6048c38d80d71fae146c60683070f061f9c3f5889b0efa1d8441a8019189a00040cc81212429006603f800b00fa00fc0578123019e01d405380d71fae146c6068adb060e1e0c3f3889b106a1fac3be87e306420dc412e804300322ecc11589b3136e01ec1bc82db0236218402c80b909ea319205cc19f039a02e405d80eb0e5a051422540d780fe002c03e803f015e033c03a8371014e2ecc56d822b0642150c3f5877d01ae3194aec874481af002c03f807d007e02bc56d80a7176608ac2a187eb1316313406784f500e9033e03f800b00fa00fc0578adb014e2ecc9a087eb0efa08ac3f187d10642095c0a586c10a0e261c36d8c0c814f478401fc07f00f6002c01f8b4280ff01fc014807b00162d1c63b80e7176e0d6c067407f81ae191c03d812300fe029c93c86850146228407387ed10a9029e06b864700f62ce4568814901ce0c84a5780a70cae) (q (ReplayFast.packedGroup 6 0x35206bd0ff01ba000c00f802700ca025409a804b007e3e64136810d0542035414381470a4201dc2a984710b72406c40a848f006a0efcb6284812b361b3c8e940d5809602a67378fd8812b04d4025803f0ed2043423f85cf0b6a0bac03a88c11fb251dc392855500f610dc239407ba1fe4e8c1508021016601ea032c0dd00960f740328095004e007c06e80030152033e04780308153012c7ec854f0aaa1ac4156406581ba012c1ee90ff012a000c000804b00ca0a8204ac02701ba000c086804b08fe173c1758095284a1c9436188c1051254240e38508812b037402583dd000643fc00f85b50096173c013847f00020a8408a8cf910da02a2013c51901ba009c00181e702f604d40258183021a0a84088877b2b39009e29484d9003e000c02585cf0c4a009c87f88a908d21c72013c04b01ba0f7400f85b70b6a0374001810d00960a8408a886d004d007e01f82790006387c00f869700db48bc030c0350061007e28c80dd03ce00fc13c80dd00960a8400f813500d9007e001804b0542045406e803f04f215f400f806110da0d0c298859680c30434013d6371e21007e001804b0542045406e803f04f2387c00f8001046e21dc2bf84d90112173c8c385cf0cee00fca6e80610b66492c8f5918123d20944366802680c300fca6e8f8d13fa290401687a304a20fe4013d2af192d007e01f82790096007c07885b30836009c3298006804f106c025803f054229ec00d806d2d4d000e03080dd00960b0c001909304da1684000803f012a00a42bd873b004e391c3ff808d106226ac20d8614804f00fc2bd8029004e2f441ee8029179e2aec00082a104f60d7204ac003212609b400090ff012a4a04a7688010153035c7f84095800609b41ee90ff2126000401380d70e0258dc1c8402790023fc2001d09304da00fc04a8029000605840a88027004a072c4da841b047216cc2b083012a9a43c2001c0950052424c054829d0aee0a4c2e680030bee16d42b840a987ba0a84b1b828c812b1cbc136918b0e5e1342030c06101ba0004054803f0af609e417b82f50096001c849803f0af60224014869704f2094c06785df011a594404a40cf8afa0a8433685d90baa14b425840a980c2000487f81a301aa05842be8697007e09e417a826104c60b740259093058619b40a3828b054202dc05480e1019e07c42af40e188aa092c3c987cd007e5944504831122de29da06ac23721fe15f40d180610d2e115401f827905ee0bd4130825301ba000402590930cda092c2dd87910fba0384077824700a20a8413d94532c9e176425887090e4e039c08180d5054e1edc42f852720320772081c237043621e427284f51332006c20e40f59a2a11cc27a853681cf4b1c52485ed24cd018606e82c3007e09e417a82610002012c073806110c2060c0128895125617c415040618096424c086806100520f74b6b80f5011a00fc22a827904961e3c3de87950f52094c1808063003e03c4aa1841b003645b453d81f311b503c6031803f01e20c0207ac04b007e09e41309093021a0184b6b802904c632241ed8469003602348ac40f183664e5c8d140e7807e09e4130826321fe15f428280e710c2060c077c89523fd039e849800101c218c406b40e1807e0c0403190ff08aa092c3ca87a907ba0a84a298a7d2d6e550c7ea86cf2349037602582da81b300d40ee40d7807e0312067c03f003b2f3c5e8801d157503165e78abb04fa2f32025c2cf0095029691786fd228a3c82025c299009501a617b8694803b036c07987130039012e165829b0096065403480a5018a0e9403c40c5807e011c91687950f52550c543877f1dfa1cbc08c863f2bcd01a601f804b0322031405296c904aa0d8c067847301ae09b403440d7807e09e406486fd0bd9031602580a5007e011c0ca922d0f1a49cc062826d0efe0d8c7b340c5ad9200fc0c88279018a033e1b884ba818b48bc52489f7085e3c8422894f523a5029601f881080970a6c0258e6a813f00fc02380ce809700fc0238195245a1e3493980c500ae012c294842f014a288c04f88fb0ab6125424c9208813f289c24a84992435012e20d803f008e0654916878d24e6031402b842f014a14a42388451013e035c02540a58a5211c4217803f023218fcb3f95730ef6029427281df0a560a3c136873681af288c36780d723b1027e8f6905b1fd6475c04f83fb092e136cb3f91de819f0fd47cb82b5205d031614d80c5019e281c2d940cf818a00fc12487950e96115406791eb1ed6460482c8d5f2966017424b91cb21f2120c8ee40cf818a0924735878d24e6106c2be8529085e11c422880cf007e11c4228805701c2288ca7a80d8819f00fc8f691831fd63db48eb867f0fae14e4a6140c58afa00fc02b80c5019e39ac01f810301c241b2067c3e5007e3c348dc84ad06bd031601f82490f1a49cc06791eb23d23fa47b59059092e4774b3f91b909b6138425680c506f9033e735803f019e15f402b852908e20374070c1190c7e59fc8dc877b0c9612b430640dd885e288c36780d9a3b2415406bc49723a1033e01f89fb0a8a12b48dc4079947a1bd450d40679f2e416cbc7902e807f00fc009803f00ce11ac13b8445007e019c05f803f04d6106c033817f030e04b40bb81850266046c03c82f3012e234449580bb00022fac1a982cf06c64bb4015846909de) (ReplayFast.packedGroup 6 0x3542c2843515163dea073c003007e3d0a070c03f1e1d037e01f8ef681ab008c476825481535cb422082d1007e3ba44e3878d0f7649241ec83a301aa0864054921d05a209a4190844100064884839910f200a458c767805d29f6540c07d958f05ce0a3c1b78dcf2276022407084248153086406a972d08820b4401f8ee9138e0f64134800301521fcc4968099243e1e34886862b0daa170c14791388153086406a972d08820b4401f8ee9138e1e343dd92490f2209a41d183210646000c06e80990152444402e8cb11c4e0a3c90b913d013a0e62054c0030132108431580df0152440420b91068153108420d87bb24921614a7d9503051e0dbc1b8808901ce563c054841708e644dc28e82a505460cd436986c70c3219f438f40a9a3e244c471380a881cf103c20b905e81bb401c16880dd007e3ba413483210c563e6cac6958f1b663ecc17385852a060a3c1b78a8b1f7e022421380e185460ccc225881a81bf0e542f140d5ae5a110410c80d5243a035410c972d08820b4401f8ee9138e1e543aa878d0f7649241ec82690642488401f8ee9000641cc887900522c60174a7d950301f6563c6e780c3241a0a3c21a836f06e244ec0448d3f0179035610c972d01aa487c06a82192e5a1104168803f1dd2271c3c687bb07b20d4c134832106460c0c11d80df0c560384ac6910d087e0ba40118255044e0e1c42087e914be34f47be888922ea495a070d72d20e1037eb96800322c1035610c972d08820b4401f8ee9138e1e34924835304d20c84191830301aa10fc01182552222407c39596a3010e2c4a06ac2d12e5a110401f8ee9138e1e343dd87950432037c073875506a60c8418180d52b1e10fc0118255044e0e1c0b187eb0002030c1c480e081ab5cb422089c70f1a1eec168835304d20c8418180ef0046095411383870fce1dbc06a40ef8c5640ac2c2842d1516419a073d0070c560cc47cd958f087e008ca5380e186de021206fc2192e5a1104168803f1dd2271c3ca87550f1a49241a9826906420c0c00180dd207243b47259503087e030c0118255044e0e1c0b1836f0fd606fc04240dd80063f1206ac3f5128a18ac0a0813d0571032e04480bd854a0cd2025c02304aa089c91c80871621000e02591b7000502a631491f48097035402580bd062a02a446781150882000cb9683d904961e34939926f04d200041668441060602a406b81ed019613cc23940d7805211ca065c0a900061d041d88547218209ecb96803f03da142c06b848f1c4e128c2378d5d0a5a114447b8b7d01ba028404180cb078e584206eca391ef253d490240d7800607b41a387410ba213b41008451082e204cb9688bd29fe484a06ac43f0005033e369838e8187036c06f80c28197028401193fd160902f600180a900260b6a055c055048902a614d80032e5a0b2c01f82cf06a60d8c1b8836f0002012c34b8191006201f4165803f059e012c0c8800105323ba41b7837106c60a3c001972d04f20f6412587950eaa094c15780a9017a028404189eb13da28bc30485e92f1e44fc20c945c8153012c05480032e5a0b2c01f827905ea02acb3f848f20664f7c234846309ca357410d40ab80065cb401f82791a2a1e1c64a40a9842e000a02dc60900b50296050803f00db2c2c0e98ce880cb028401f8cc704fa2bc2025c2190005008687b921923c50066b2892c70d9a2922003d059204e53ec78440038006110401f82cd008e09d44e3878d24920c54134819500960abc00380211dfa4bfc4088db51e925a8ca7d84ab2a9255fc3e380188043001c001844104ea15f418a803f059a012c9178021058e0b1478c877f1b6a0a4467c828700ae0f5470e4021800e000c18a82cd28ee1dfa003c5291dbe000e00180dd00ca001c010809500da04cc0258e6f019e3f6204ac10d08fe1244175872503b621b4460406d807e09e434b8e1f00d9008600180dd03d203740328007000604cc0008021007e0774013caeb141a09f44de4021a1fe012c1508003021a06f423f8491003e33e404b847308362704240400780ca000c06e80010096424c04a873b09e608cc2458999000e07a4965802104b213f421e4021837a0082003c23309e6122c4cc81370266012c01f8279004e094c003826100d20a4c0d5922b014a07cc1a74095809603748498065000604dc0de90ff012a009c39781e900430a84a2985ed007e09649d1809700422704a218fe714ce16ca013c137009600fc0138278812b209c175882f03c60932032c52901ba0194001813309b1019600180dd2596012c03280950d1a1a2c2da85b70c4a02a413881e9046604dc099810b09fa21b42e5815f054102a60258003012a0374032813309a202a41488e7b0e2e25c40eb9224815343fc02586250b6e16d40018677021a0a8467c801f0baa025c05585af0c4e11cc09981bd007e106c4e0858f0f3a02a47f68a310b6502a601f94dd07560ed43668feb09263ffa04ac003025e0372032c137058620bc33480cb00ca09b434685af0632174c145873080cb04dc025803f04f2137487f80278afa0bdc17a86950cda032c8ff401f822a21b47884003804e007c06e8003009600fc0328f99012a035411a82f30152033401240a9846a0bcc05482871dae0a84218802481ab0374001801f004e0194025803f0ed2035c14880d52a12507c28340d5812a)))) (q (q (ReplayFast.packedGroup 6 0x5af43c887dd0f1a1eec2b7800700063f9c1c98031200e3f147df8fb3063e170c7fb8361054a017416f82b71176495c386879680c7001c001803f04f21674917402d86e20dbc1a98299051e00b4735404988be0422016c021006e018c016826d000200ecb5e87950eaa1e3493987bb2492046c0038003083601e40618529085e134c47d8081001a43a488f91190092017416f83f320fe2f043ec8cac8103020489240498002182415587b7254620ac44188370092495c2348cfa810300ecb5e87950eaa030c1bf87910fba1e34937849f0ade00fca2b945d21160d84a3486a3033a182438684a724ae03b425c8887111a220c404820525460f9c2528e290b164ab203cc41b04da00ecb5e878d24e6001c0018529085e134c23885070346114426d844f00f25d247de407980063fdca2f86092a3e48e47e18fb105be322a033cfaf1f9a3f047f183750be63f92016c001006e00ecb5e87910fba1e543aa856f000e000c01f827904a6167401686a51482281c04e80c328ba422c1b0946903821ec4226808080c700ecb5e878d24e6001c001803f0b420f8c1f282790b3a3f8c7358529085e23ec8e240498c1220dc92b82b31a11011e01d96bd0f221f743ca874b0ade008c04284d50fc64a8c3e8805b211641fc9c08cd0806f004c010c00700060b5a00cd08b054d001e00c800701521104010803705a25b1408788cb083611042f6887d119d00de22080070152286c010ca0700330064a6787950f52561400380a906420c8c2208275007e51cc5244019888202a401f80071eda00ec001914b04ea09a474b91e921f648b43c6878f093e49bc92487bb0f7a53eca8182e905ce006420d8021016e0a6414891ab225654cc19582a50546475c21486651036208c22b91e529fe0f3c8e64021883647a474b803f1eda00ec744800322963fac0238f490786552430487131e6a03b407584e7111a18cc07c820480331104054803f000e3db413a803b1d2e000c8a5832100320a6414896b722560cac33296d301bd006622080a9000e00640c491e4803302a4220803f000e3db413a91e900763a5c916826921f601747f5878d2492540c001914b06420c0c82d80fb1b9e475c8a5905b01f60b64160828f011244acbbb82a5085e2964b6f8a12800f001c00c81e900a200dc01f802106420624b2c874c803309d401b8021000e00fc00c842303123bda00cc0370092001c168803f00420c0448e87910fba1e543d4856f01521104ac2818913ee0064917875329a23cdc6eb8f7a806f001c01f8021015206247b44021800e00dc13a8269004200ecb5e878d000e0b4408d80a90882018c211818909023f6c033900b01163eda033c4230836000c2f68fc510fa1ccc7df4063804200ecb5e87910fba1e4c44087950f521e34924800705a20c0caa180630312039a010c2750042001c01bc3211705008603380a923c6110400180a9006e154400382d1023615bc1818021235a3fb43cc91cf11720a54896402180ce00fc22080a9004200dc02380030aa200ecb5e878d000e0b4418987330bda3bd489340678312001a023c47308de032422d906a806f00840038303062a046c190825500460c8c11380f70fce1dbc01b822702de05046494037810e2c445e28b12804310bc00382d10312008420d80a900765af43c887dd0f1a49cc924811b08820c0c1348313006e47ac8ea85c124cd00de2b78003006e3f2487e8fed0f32476414a80e12a0500de93385c123a5008620d803b2d7a1e443ee87931102001c168856f0152110401f8189085e4b1cb2880190f4a499c29e85c110a61932003c0df0532000c16c80a904ea001c0108efc800f02a401f80071022008619084b6800f001c1348275007e02a402396bd0f2a1ea43aa878d0f7649241908441006e019c003803704d209d401f80a9008e5af43c787bd0f1a1eec924856f0882000c20d85ed05f601e405790f70aa203748f380210cfa53ecaa695492b1e059c075832928a602f48934067800600fcaa190f722923f9c8f3802129f6030c315958f06620a3c29f80cb224d00de003803f0152011c18a8441051e14fc5f58363000213040718321011209a4b5e87950f521d543c69249093e02a419183030006550c29484b5006e3f247f690fd225a030ca7d80bd28ad00de29484b501121eec2b7800300ce43ac7d790e52b1e030c1b08ff728ba0ccc7148a350f6e217c01b852716e1019e29484b501121eec924856f00060174a7d80670186027c07d958f1b9e02f41fb9124813f14a424f856f0006445c1b0945728ba121c011842f0d9e451a033cfc11f76563c15282a30669001e0548441007e001c82b8f0f07ca01e2003c3f504d200fc05480472d7a1e34001828f000e3c247808f051e060e4c2c285d6800f11045f5853f064614a425a91870642110429f8089000209a413a803f0152011cb5e87950f521d543c692492a86027c81380071f2e40bc03380c30179039e886921f0ade00ec93382510d9a14e429e85bd0b7e4fc432687130a1d02a600980a881c32ffca7a40df80060b62054c00305b20a6422082d10152086407380e1007e039c06f84211f123c3c7bd8e27092e3e02073c03f1f0d038610c80a92e5a00fc7c28219015200fc7c482d12e5a110401f8ee9138e02a410c878d0f760d4c134832101c2039c315958d1e56) (q (ReplayFast.packedGroup 6 0x88ca9d8b72801b004413482cb0006001c006908121b2436c80e909521ba03ec24c862b217e003c21690ce8023000418a82690606006414c82910006009423980290022420486c90db1e3e4074b66823d0b0a0174016803914220b6401790dc8033000418180370006009415084730052004486c90db1f4e0064016944f1eed00de13482cb051e000c0038f3b1dd211bc228908121b63c7c80e9089212a437411e805d013a170c07d862b02720e6c867845b218d00ce001837f014600cc2f59135081238e430c860927fa4ae45bb8b4d0f6a1b1432b84428067028c59393fd165900be00190890b86055402990cf012e0e5c07e897121a9009600190b08043028c12a80db01e648f43f480cf16ee17fc5b940198006436c858901d1786072404240118046397404282e106b62c52006c0031e3d001e0018fa6800b05e4069400380220084003800300320b5c16a826d2e5a168401f8005001a00bc239846f0052009422d8ae306a60dbc0198000805f001c001801904da00347bf82d5007e0014021836f006e11a4b2e8271253a00ba01bc003000e006416a837106de00342c8806f04da3dfc16b84711c92118401d801b8406078410d850709d617bc73787270965003600c972d04da00fc001800705aa0d4c16b85a1000a010c1b783710002003400d847308de00940198ae31aba0122019c089000e00fc002804300060bfc12a80b924720c1423c8ca0801b000c003801905aa0a3cb96826d007e53740ca922d0f1a492401b82d702361684002841b0b66016c0198a67001a3cda02dc529003209b401f8003000e0b54147837106de0b5c23885070056011c26c84d10b6a16dc244864b0de61f0a023c135025a1dec03b4037800e00fc002804300063c9c79e85151ec500660038019006d00ee002803f1f0e3bdc3678f7a806f001c01f82790006167401f803b006e092491780470f2a1ea402d802d2b09016e01f80051ed1011e01f80051f0d00ee735841b000e00fc10c94dd000a010c01d85b31ec63dac1068f6e807714a410c803f13fa2904124878d24e6001447d842f1ee100160028021800e00660018dd2800b001c00182d5053200ec0108019008e001420d808a8077001c001805b003300ec00c80470042001c001803123ca09b48b18ecf244247ec0b5910e807700ec00c804700c6008474b922d243a1e3c3de80070a96017ca2491fa80bf47a48f686d92399011e50380048043001420d9235004100160028011800e000c9484005803200dc002805f04da401400c8003000e00ec0ca922d23ca5b0c23a878d249200cc1dd92730f7600c48b1910f00ba0fcc16f80470ada4fc400885390b0e392490694c307fe03944124033800e000c01f833f0b6600ca02fc019007e29241b54005806e0064010803b000e000c002805f04da0654916878d0f76019401d8195245a1e3493987bb2492006401080030be6019c03c80810136442416f93f10a520e1429c84710b32481a04dc4930eea0b7c88a40819f92124c8af4079a29643ec1ba91de80cf001c8c191a109264652032cfb51f8e3f4c1ba85f31ffd017e0028003000e016e01f859d04f1001601b80190076001c001805b04da0654916878d0f2a49243d4805f00660014ac24033a306452c8e6851521f5001601d8195245a1e543aa878d0f764924001800705aa0d4c00c91030042046c01f8a6f14c600cc0f7862b07e60b7c02382b906f6030c0088005020203fc06380ed08964c2202fd00d1f6a3fac7e38dbd1fa605ac7f9405b803200ec003803f04763a5c4fe922d0b661e343ca878f23063a247f591cd23d249bc3a587bd00be575402d88da80c7001c018405b9c9e53fcaed944d01da03ac2c081650c0e026c79a404780ba0b7c12d4019800e000c00c82d4805b106c06b809880330a6400c802d06e20d8c1b78353051e02640008037000e16cc031806504a609b434b8079008e001c136869704a600dc000837f00765af43ca874b0f1a15bc003800304760284041859d014a3d7c30485e100b6168c3da842f20ee1e2c328869f08850196003803f04f2449c2d0808080c716cc7f34019805a0dc41b1836f06a600dc14c828f00020194031809904a6000401d96bd0f221f743ca87550e9615bc0118d3f010a1d44033838d01861f8c951805b0031018e01b802100c602661e580a080cb00040108037083601940314079810244a2032c02104a6000401d96bd0f2a1d2c08d80070142020c02d87b70efa14a45f081a3206e0192033c26d0b6600ecb5e878f0f7a001c00190631fd23fb436c859d1fc5018e2d9837f00765af43c987cd0f1a1eec9248007000600fc13c85a100c602048969117223a4394315805d05be028404182b704be0a0430486a30bf9018e003803f04f25af43c687bb0ade000c7f68fc11f763ebc31585c30daa019a016c29900f200b40108353006e00ecb5e878d24e615bc0038003051e000403185a104da11cc012804b013e108ca838099224e170c8f390f723a618ac36a81fb2391027e7f383e11fde022e0fd85ec80f300b401b841b06a60a3c00080630b4209b403c8081224e0f845ff8c49085e44da040c03b2d7a1e543aa80c306fe1e443ee878d2492127c2b7945728ba422c1b094690d46067430492570e1a03b444184b925461f447149421066a16249f840798076) (ReplayFast.packedGroup 6 0x1c1401b82392dea0ca40058abf06b62be201bc6b5002900ce099870104f2004c87f80750472104401d402d80021c0400bc00506a60d8c00a4013846a133400b80ac80130034002800900265cb413b826d1cde00b40e58033231a200406b4033826a04b413b81cb08e21dec7378fd90066133c48481b501d900ce13b81cb2e5a0fc438280d6805b004c13682772e5a00240068005005a43fc01994ed250200d40754033800a0034004801304ee09b401690ff2e5a0004099808301ca014401a834d231a03ca016c2592e5a04cc0b0802902264a74041841b0e0a00b401a831b069a157472382390ac2039418089d700c500b6045808109260172009c009001a004c048866f03fe05fc05d845921fd004e004800d026a04b40b0800504f200dc0098183008e43fc2678033005a49ec2e283cc805b43fc13c8e1f006a021c03c802d0ac6015c0f882448067002400680370026011c26790ff000204cc0b080050066010caf68014808f00340048037002605ec0c1800504f205840148113008e432413085f1066e2182023c0050a3200ca01bc41501dd004e00282790012003409a812d002643fc0128043006e05441308861008e15f4336828b07022faa023d0ff01ea07c40554037a1fe09e40b08e1f006a021c03c8815005a158c2359151006e13d4197404384f204cc0b08033052e08e2009c57b00c100260068135025a04cc08d8161000a0d4c14d828f05320dc416780092e5a09dc1368e6f032a4bb40098043030605ec03284cf0056511c2c886910a0e13a40db81572b3900ae099846b08e200ac02340659cde132453c92dd04261324184404384b25cb43b4809f2dc6010c39383c101ad010e11a929d1371004e01a804300ca026c07089d680130034167837106c60d4c0008133000a00240c382790b3a029c00a80130149029e004800d02260b3c002818704f205ec1b8828f05360584019826321924d5c13082fd0dfe2184009857d02b6102c5394033802600ca004c00d059e0dc414c828f06a60004099800501ba002425a8099015e09ac048866f00624bb449f802b014d02be13c859d01cd0266050809399d20f7c5854009801a001406e82cf06e20d8c14d80010266046c049826b25da002400980d7017a453c1084009814233a40418be51996326c3048008812708d40b0876904f215ec43b91c700650036002800d05b500ce74b82791c3e029401a8057013201e2006c0050066003203fc053000e019c0578833070500ce1fe8033032209dc4134033899600e2006c03304d6003403f8005231a001416b836328ee032403f821680670014006807f006609b48c680332e5a0014034c2d706c651dc0644057806a00da019c00505ae263c971837100fe1c9c14c828f053609e410b80570afa00cc17b80690aba174c05a40339c3e029401a8032802b028407b8ce504fa2be2006c07f06c600140c8826b05ae064400680c1250211ec00a86ff04990036a3b800c80ff0d8c14c828f000a03ec13582d71ece0324049807f277503ee0028235029e1bdc0c68a4b029a579a07cca33017903de0d180a101062f8499992f30fd61f8c663877d0fa2095a002c44104ea0012079c0c5004903ae04580519ff6014200fc92b003d0146042807900ba0b5416d86cd01d61fd42e0805109260af404040f185a21a5a063c0c700a5000e001826681df000c09f40ed80060a7a075c00306cd039e001873881cb000c2b540e38006187a070c0030bcd01c6001807081bf000c1d940dd80060c3206bc0031139034e0018f3a81a3000c47240cf8006434a065c003142103260018f50818f000c5e140c3800656a205ec003142d02de00188d88167000c49440af80062212054c0031f49029600186e0813f000c990409b8006493a04bc0030fb5022e001909a810f000c852408580064262040c003214101e600190a680ef000c84440678006433a032c00320f5018e001907c80bf000c86e405d800642a202dc003218d014e00190da80a3000c84f404980064352020c003215900fe0018870807b000c186909317a100ee001804110e242d41428fa08073000c45a82d6806f000c021909d0ff2426a019c003100500be001892905ae0abc25e40218006407200cc003099a0ff4508401180064202007c003075d00360018f44800b0c8ca5d82730006003416882cd21b6425485890dd001e0a440f4805121123bac20d8004801f000c86d90b121ba1b3484a862b0482436479d82a104d242042c2800f085e3bd2007c00317861f54867400d80060c0c006826906460c540008011001e0a44068908108e6000c84482a5000600a478f901d02ce436c068836f003200b49b58a108033008c69f83ad019e2c4c8be8ae6801f000c000837f062a09a4181800f2102436478f8fa7087e10bc50890bf007a433a007c53f001e000400190db0a7e09ec00c8bc30166176cac08f448033008c58793fd0f550046001800d16b2000418a832306de0c0c0518011016e034412a90db08e600a4010822b0c2100465ac80a3000214fc13d801109fa2e5ca9d821d16e5004629f8473001f0dbc107863b0466044416c400d8022111c190800106460c0c006800f0006009486c8f1f203a3e9c0e48019010e2b1c2d58ac48033028455f82e117a5003e150827b00020c541918303014600940198029172e))) (q (ReplayFast.packedGroup 6 0x1b40504013814200a4041870d0e7603c4a1285350b42193c35184b88023002c002803106a6002c00380a100020024002801301660042009c013000e00d4002826b2ba6001401c401589fa48d2003c017000e038c00280010006002c00a972d001200c416d923509fa00a401e808f0119001e00280010006005c00580152e5a00a4004835305320a3c14d836306de001c02a82cf015e09acaca803105f201f2003c0152e5a00a400380af01660abc06e84bc800f0d4c00a972d005209ac64695c10062016403e95d301a6001c9dd91b900a6008403b804500b62df402f8049085a025c11f809d072a03f200ad72d0e7611fc1db8014802f000c0008009000a002c00d801d0196027c01882db003e00643ff94432cba03a4039845b0b1e11a400b8d950151007e00d8005001600240008003003a032c16a82db0b4200c404f80290e4a1cec13886f107a23f6404a965d038e116c6ca801f019e32943fd8022803f0c04068804a803b09dc05e806b27d60b6a00dc00b000600a40008009000a0d4c14c828f05360d8c1b7801b0196027c018801d00fa3e2c22d80a9002d007613889970de259742d7845b0325006e1a9802904ee09ac01880bd003601f4ae98f3f1f1603e4063801680371c9405840199cde1cbc0478fd8802f00a423480b88027001400182710071002e29480038026000c0008009000a006c00585a1014218241a280312a3e4062005d4010016001413c82530012000400b801300360284304800321fe0a8413d82a90f6e217c78983450062149c80c401780120014009800100063c4c1a98099068a006c00b80dc8027000c0058009000a0064009972d05aa09e426c80e7002a4cf436582db02ba13dc91a40138032000c00580010012001400984d9013e00c4238845b08c611440138005001200040058003078a136487f819505aa0d1415f872f2456014c012805f00ce0564ab686cd24c2163ca76801c8033000c0058009000a0d8c1b7837100325cb400d80af059e0374017401b8012000c26c401980120dbc1b8836306a6000c0058001000a006c1368019013e00c403e8f7f059e003a00cce6f046e135c397802701861644907801900de234c10d401b80160024001801389b2032a006d72d0d2d000e006800500120b6c16a8473021a45c4001800d104e5cb400282d5048616d423f90ff054233e406b400d86a6000c0058009068a0004002800d002602cc07880178b4200b2006c00906de08dc1b190ff205a003414780050006265c00580152e5a027c175847308e229c42d78017059e07544d6801b2885005eb968003001d005613c8e1f01cd003600180050019004e0508011954e074c5b4400d84861a5a001c00b21fe00040048005205a000c050808300220054009972d01ca01445bf827d0019004e00280090002002c87f902d0006004400a8017025e004a00bc0830142005c13e8abf270e2be200bcb7f2dea021200ac009000a000c00884d121fe40b40058001116e1cbc009812f04720052009c00505b6004687f902d0006002c000800506a60d8c1b78014800743fc816800b00120d14000800500061684b968011002618943008017018601c406f801f0d9a325c42788c92a3e036c8298b9e803f0c0401f83e10081005e31e862480271a2c136846c8023000c87f85a1205a0004004800506a60a3c1b7893f0022004c00b82cf08e2134400dc5b70b6a43fc283842f0de612240c985ae8033080c03789e100361184969401780065cb4002801100d1004e3ef804b01a9004613685b70b6a114c23c81e3042a0b0c23886a708e5000e005800504f2000c0088e1f014a0b5416d8875021a02aa008c00b000602dc00290ff205a000445b80c5025e0b6a001c00b000a09e40018e1f04320292001c00906de08dc005800500220b3c00181c5042a104a008c005001609e4b52810704c60a3c87f82d70586086405286fd02b5002e009800b04d6002413b8001000a006406c82dd0dae1074008847308e2005c2d6845120de016a00cc01300160062009c00909b2002e13b800500161a5a006c0a315f20c14572400b80160024aca8e21000a0b6ca58804d08e5002e13b8001000a0d4c1b88013096a0034005800d00260066135800904ee0004002803108e6005c2d680bc802f11cc216804e801b0034009c277000a1a5c0d4801306c60024710800505ae579ca3b8547076e0322009c26b000a19a4236400d80121362005c0dd013100260058009001a09dc05f400b801200340968005002643fc005826d0b6a16dc1dc8017118e00640c1817b003d006646383b90b6e16d4380813502661da403a846b1fb23d9c21b855500f5005e00580090b6e16d4136800d00261c040968133051e0a641b1802b002e060c26581bb0de618f42f74017801a004c87f828f00121c04005826d053200ac167867702c20014018847108b601fa005c00b00120ff400280cb08ce0292009c00b00120034009801880170024380800d025a04cc005826d0b6a16dc1dc801321fe00cc0c1817b002e231c00fc1e7003e0a8200bc017000100ce00680090016004c0998701034616dc2da80010b4200143b4886d047200b605086092472547c67240138b6e001411a8113099a0bcc066842f064a45da005c0090e02020c050800d02660584002800104f2004c01680330996) (q (ReplayFast.packedGroup 3 0x407182db01ba00540c54001800a0004001800900160034b968007014200a4041870d06a603740494009800a002c01880090016001c0018005006a003c11984f30916035a007c0070012004400580030052001401a909304720092004c00f0022002c00180050e76002404a88c6801300240448009000e001400580030e7609c45a78725041611fc378800f0022028401480830e1a0004304837f05aa3f64a128779038e21b4327928d032e0d040dc85df09ce188423286c8801f002c00740118016001c0018001001200141b1801100620b3c1a980a10c120dfc00980350f0a49ec9f5801701ba39bc96e80d6802f) (ReplayFast.packedGroup 0 0x600a40038083000a0024b96800b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36685 : (runProg 6 (evenMask 217) (s36685,get4 s36685 0) p36685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6429 := (m.poolC false [24, 43] [30] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h46 h84 h86 h88 h90 h100 h104 h106 h110 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u90 (R u86 (R u84 Z901 84) 86) 90)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36685 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R Z7026 u122 122),(R u1 Z3 1)⟩,⟨(R u15 Z738 15),Z4506,(R Z7795 u122 122),(R u15 Z738 15)⟩,⟨Z1897,Z5192,Z1897,Z1897⟩,⟨Z2806,(R Z6211 u82 82),Z2806,Z2806⟩⟩,⟨⟨Z152,Z3823,(R (R Z7183 u44 44) u82 82),Z152⟩,⟨(R Z1044 u22 22),(R Z4700 u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u42 Z2093 42),Z5596,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R Z3092 u44 44),Z6547,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4016 u72 72),(R Z7365 u44 44),(R u1 Z423 1)⟩,⟨Z1393,(R (R Z4857 u72 72) u96 96),Z1393,Z1393⟩,⟨(R u110 Z2394 110),(R Z5743 u96 96),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u127 Z3259 127),Z6732,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z603,Z4188,Z7649,Z603⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5018 u100 100) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),(R Z6011 u44 44),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,(R Z6869 u44 44),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3677,(R Z7051 u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R Z4536 u96 96),(R (R Z7848 u44 44) u122 122),(R u15 Z761 15)⟩,⟨Z1934,(R Z5452 u87 87),Z1934,Z1934⟩,⟨(R (R Z2883 u24 24) u40 40),Z6270,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z211 1),Z3864,(R Z7232 u82 82),(R u1 Z211 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4738 u72 72),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R (R (R u42 Z2162 42) u44 44) u46 46),(R Z5622 u120 120),(R (R (R u42 Z2162 42) u44 44) u46 46),(R (R (R u42 Z2162 42) u44 44) u46 46)⟩,⟨(R u63 Z3127 63),Z6594,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4048 u72 72),(R Z7429 u44 44),(R u42 Z466 42)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z4906 u87 87),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z5778 u100 100),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3291 127),(R Z6761 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4334 u87 87),(R Z7687 u122 122),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5056,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6059,Z2647,Z2647⟩,⟨Z3505,(R Z6906 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,Z7110,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4576 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1962 104),(R (R (R Z5470 u87 87) u100 100) u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2961 u122 122),(R Z6346 u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R Z268 u22 22),Z3886,(R Z7254 u82 82),(R Z268 u22 22)⟩,⟨(R u90 Z1264 90),(R Z4759 u72 72),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2238,(R Z5661 u96 96),Z2238,Z2238⟩,⟨Z3177,Z6663,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z518 15),Z4092,(R Z7488 u122 122),(R u15 Z518 15)⟩,⟨Z1479,(R Z4961 u87 87),Z1479,Z1479⟩,⟨(R u49 Z2524 49),Z5816,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3331,Z6812,Z3331,Z3331⟩⟩,⟨⟨Z677,(R (R Z4360 u87 87) u120 120),Z7730,Z677⟩,⟨Z1772,(R Z5124 u120 120),Z1772,Z1772⟩,⟨(R u49 Z2706 49),Z6095,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3559,Z6961,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3763,Z7142,(R u1 Z102 1)⟩,⟨(R u84 Z951 84),Z4616,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2009 104),(R Z5497 u87 87),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3037 63),Z6482,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3974 u72 72),(R (R Z7291 u82 82) u122 122),(R u15 Z315 15)⟩,⟨Z1345,(R (R Z4812 u72 72) u87 87),Z1345,Z1345⟩,⟨(R u110 Z2326 110),(R (R Z5708 u96 96) u100 100),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3233 63),(R Z6706 u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z565,(R Z4147 u96 96),(R Z7624 u44 44),Z565⟩,⟨(R (R Z1525 u22 22) u26 26),Z4993,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2541,Z5954,Z2541,Z2541⟩,⟨Z3397,Z6837,Z3397,Z3397⟩⟩,⟨⟨Z709,Z4452,(R Z7758 u122 122),Z709⟩,⟨Z1822,(R Z5153 u100 100),Z1822,Z1822⟩,⟨Z2755,Z6162,Z2755,Z2755⟩,⟨Z3613,(R Z6991 u122 122),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3654,Z7034,(R u1 Z7 1)⟩,⟨(R u79 Z743 79),Z4512,(R Z7807 u122 122),(R u79 Z743 79)⟩,⟨Z1906,(R Z5434 u87 87),Z1906,Z1906⟩,⟨(R u63 Z2815 63),(R Z6223 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z162 u20 20),Z3829,(R (R Z7197 u44 44) u82 82),(R Z162 u20 20)⟩,⟨(R u86 Z1058 86),(R Z4712 u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2121,(R Z5603 u96 96),Z2121,Z2121⟩,⟨(R Z3097 u44 44),Z6561,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4028 u72 72),Z7386,(R u65 Z434 65)⟩,⟨Z1404,(R (R (R Z4865 u72 72) u100 100) u120 120),Z1404,Z1404⟩,⟨(R u110 (R Z2399 u106 106) 110),(R Z5749 u96 96),(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,⟨Z3264,Z6738,Z3264,Z3264⟩⟩,⟨⟨Z607,(R Z4321 u87 87),(R Z7655 u44 44),Z607⟩,⟨(R Z1628 u24 24),Z5024,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2609 49),(R Z6026 u122 122),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3465,(R (R Z6877 u44 44) u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3684,Z7062,(R u65 Z28 65)⟩,⟨(R u15 Z765 15),(R (R Z4544 u96 96) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1947 u40 40),(R (R Z5456 u87 87) u96 96),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2920 49),(R Z6290 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R (R Z7237 u82 82) u122 122),(R u65 Z227 65)⟩,⟨(R Z1151 u24 24),(R Z4742 u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2212 u44 44),Z5643,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3139 63),Z6607,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4070,Z7450,(R Z480 u26 26)⟩,⟨Z1447,(R Z4911 u100 100),Z1447,Z1447⟩,⟨(R u110 (R u104 Z2491 104) 110),(R (R Z5783 u100 100) u120 120),(R u110 (R u104 Z2491 104) 110),(R u110 (R u104 Z2491 104) 110)⟩,⟨Z3317,Z6773,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z645 79),(R Z4339 u87 87),Z7694,(R u79 Z645 79)⟩,⟨(R u42 Z1727 42),(R (R Z5092 u87 87) u100 100),(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨Z2659,Z6067,Z2659,Z2659⟩,⟨Z3521,(R Z6914 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,Z7116,(R u1 Z45 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4580 u100 100) u120 120),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u104 Z1966 104),(R Z5475 u87 87),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u42 Z2979 42),Z6426,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R Z273 u22 22),Z3898,(R Z7262 u82 82),(R Z273 u22 22)⟩,⟨Z1287,(R Z4767 u72 72),Z1287,Z1287⟩,⟨Z2275,(R (R Z5669 u100 100) u120 120),Z2275,Z2275⟩,⟨Z3190,(R Z6671 u122 122),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z529 15),Z4106,(R Z7592 u44 44),(R u15 Z529 15)⟩,⟨Z1494,(R Z4965 u87 87),Z1494,Z1494⟩,⟨(R u113 Z2528 113),(R Z5857 u120 120),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,Z6820,Z3352,Z3352⟩⟩,⟨⟨Z688,(R Z4365 u87 87),(R Z7736 u44 44),Z688⟩,⟨Z1787,(R Z5128 u100 100),Z1787,Z1787⟩,⟨(R u49 Z2719 49),Z6106,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3578,(R Z6970 u122 122),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R Z7151 u122 122),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4632,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z2058 104),(R Z5501 u87 87),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u127 Z3051 127),Z6495,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3980 u72 72),Z7299,(R u79 Z344 79)⟩,⟨Z1356,(R Z4834 u72 72),Z1356,Z1356⟩,⟨(R u110 Z2330 110),(R (R Z5715 u96 96) u100 100),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3238 63),Z6713,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z579,Z4154,(R Z7632 u122 122),Z579⟩,⟨(R u86 Z1534 86),(R (R Z5002 u96 96) u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2545 49),(R Z5963 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,(R Z6843 u44 44),Z3418,Z3418⟩⟩,⟨⟨(R u110 Z715 110),Z4466,Z7766,(R u110 Z715 110)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5159,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2767,(R Z6174 u82 82),Z2767,Z2767⟩,⟨Z3617,Z6998,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R Z7041 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z748 79),(R Z4518 u96 96),(R Z7817 u122 122),(R u79 Z748 79)⟩,⟨Z1913,(R Z5441 u87 87),Z1913,Z1913⟩,⟨(R u127 Z2846 127),(R (R Z6231 u82 82) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u84 Z175 84),Z3842,(R Z7219 u82 82),(R u84 Z175 84)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4722 u120 120),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2134 u106 106),(R Z5607 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3118 u122 122),(R Z6567 u122 122),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4036 u72 72),(R (R Z7391 u44 44) u122 122),(R u65 Z446 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z4873 u72 72) u120 120),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5757 u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),Z6745,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z615,(R (R Z4325 u87 87) u96 96),Z7665,Z615⟩,⟨Z1659,Z5028,Z1659,Z1659⟩,⟨(R u113 Z2623 113),(R Z6034 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3491,(R Z6884 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3699,(R Z7077 u44 44),(R u65 Z32 65)⟩,⟨(R u79 Z785 79),(R Z4552 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z1953 104),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u49 Z2929 49),Z6310,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3878,(R (R Z7243 u44 44) u82 82),(R u65 Z238 65)⟩,⟨Z1247,(R Z4747 u72 72),Z1247,Z1247⟩,⟨Z2219,Z5649,Z2219,Z2219⟩,⟨(R u127 Z3153 127),Z6619,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z496,(R Z4078 u96 96),(R Z7456 u44 44),Z496⟩,⟨Z1456,Z4920,Z1456,Z1456⟩,⟨(R u104 Z2497 104),(R (R Z5787 u100 100) u120 120),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3321,Z6782,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z656 79),(R Z4352 u87 87),Z7702,(R u79 Z656 79)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5097 u87 87),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R Z2671 u20 20),Z6079,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3536,Z6924,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,Z7126,(R u65 Z66 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4600,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1977,(R Z5479 u87 87),Z1977,Z1977⟩,⟨(R u63 Z3019 63),Z6442,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u86 Z293 86),Z3943,(R Z7269 u82 82),(R u86 Z293 86)⟩,⟨(R u90 Z1326 90),(R (R (R Z4803 u72 72) u87 87) u100 100),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z5677 u120 120),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R Z3200 u46 46),(R Z6682 u44 44),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z544 79),Z4114,Z7599,(R u79 Z544 79)⟩,⟨Z1499,Z4982,Z1499,Z1499⟩,⟨(R u113 Z2532 113),(R Z5869 u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3373,Z6826,Z3373,Z3373⟩⟩,⟨⟨(R Z695 u46 46),Z4422,Z7742,(R Z695 u46 46)⟩,⟨Z1808,Z5136,Z1808,Z1808⟩,⟨(R u113 Z2733 113),Z6131,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3589,(R Z6977 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R Z7164 u44 44),(R u65 Z128 65)⟩,⟨(R u84 Z1006 84),Z4648,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120),(R Z5505 u87 87),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120)⟩,⟨(R u127 Z3062 127),(R Z6514 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4000 u72 72),Z7343,(R (R Z376 u24 24) u40 40)⟩,⟨Z1366,(R (R Z4839 u72 72) u100 100),Z1366,Z1366⟩,⟨(R u110 Z2377 110),(R Z5721 u96 96),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3248 127),Z6721,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4174,Z7637,(R Z589 u44 44)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5008 u96 96),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2549 49),Z5982,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,Z6848,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z727 15),(R Z4476 u100 100),(R Z7771 u44 44),(R u15 Z727 15)⟩,⟨Z1873,Z5163,Z1873,Z1873⟩,⟨(R Z2778 u22 22),(R Z6194 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3632,Z7006,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R Z7045 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),(R Z4524 u96 96),(R Z7841 u122 122),(R u79 Z754 79)⟩,⟨Z1922,(R Z5445 u87 87),Z1922,Z1922⟩,⟨Z2870,Z6250,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z195 1),Z3858,(R Z7227 u82 82),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4730,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u42 Z2156 42),(R (R Z5614 u100 100) u120 120),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3122,Z6579,Z3122,Z3122⟩⟩,⟨⟨(R u65 Z452 65),(R Z4042 u72 72),Z7415,(R u65 Z452 65)⟩,⟨(R u90 Z1424 90),(R Z4894 u72 72),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5765 u100 100) u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),(R Z6754 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4330 u87 87) u100 100),(R Z7679 u44 44),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5052,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z6043,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,Z6895,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R Z7102 u44 44),(R u1 Z37 1)⟩,⟨Z811,(R Z4560 u100 100),Z811,Z811⟩,⟨(R u110 Z1958 110),(R (R Z5465 u87 87) u100 100),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u113 Z2953 113),(R Z6330 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z249,Z3882,(R Z7248 u82 82),Z249⟩,⟨(R Z1259 u26 26),(R (R Z4753 u72 72) u87 87),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2230,(R Z5654 u96 96),Z2230,Z2230⟩,⟨(R u127 Z3164 127),(R Z6627 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4085,(R Z7480 u44 44),(R Z507 u106 106)⟩,⟨Z1470,(R (R Z4956 u87 87) u100 100),Z1470,Z1470⟩,⟨(R u49 Z2514 49),(R Z5811 u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,Z6790,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z660 79),(R Z4356 u87 87),(R Z7718 u44 44),(R u79 Z660 79)⟩,⟨(R Z1763 u106 106),(R Z5101 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6090,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3543,Z6934,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z88,Z3759,Z7134,Z88⟩,⟨Z936,(R Z4611 u120 120),Z936,Z936⟩,⟨(R Z2002 u40 40),(R (R Z5485 u87 87) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3030 63),Z6462,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z3963 u120 120),(R (R Z7284 u44 44) u82 82),(R u15 Z305 15)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R Z4808 u72 72) u87 87),(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨(R (R Z2294 u100 100) u106 106),Z5700,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R u110 Z3217 110),(R (R Z6687 u44 44) u122 122),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4132 u87 87),Z7609,(R u79 Z555 79)⟩,⟨Z1510,(R Z4988 u120 120),Z1510,Z1510⟩,⟨(R u113 Z2536 113),Z5891,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3392,Z6830,Z3392,Z3392⟩⟩,⟨⟨Z703,(R Z4432 u100 100),(R Z7747 u122 122),Z703⟩,⟨(R Z1813 u100 100),(R (R Z5145 u96 96) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2744 113),Z6147,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3596,Z6986,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3810,(R Z7172 u122 122),Z141⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4684 u120 120),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u42 Z2086 42),(R Z5587 u96 96),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z3073,Z6534,Z3073,Z3073⟩⟩,⟨⟨Z406,(R (R Z4007 u72 72) u96 96),Z7359,Z406⟩,⟨Z1388,(R (R (R Z4849 u72 72) u96 96) u100 100),Z1388,Z1388⟩,⟨(R u110 Z2384 110),(R Z5730 u96 96),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3253 127),Z6728,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z594,(R Z4180 u120 120),Z7643,Z594⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5012 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2570 113),Z5998,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3454,(R Z6855 u122 122),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z732 15),Z4492,(R Z7788 u44 44),(R u15 Z732 15)⟩,⟨Z1892,Z5188,Z1892,Z1892⟩,⟨(R u86 Z2797 86),(R Z6199 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3641,(R Z7015 u122 122),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R Z7028 u44 44),(R u1 Z4 1)⟩,⟨(R u15 Z739 15),Z4508,(R Z7796 u122 122),(R u15 Z739 15)⟩,⟨Z1899,(R Z5431 u87 87),Z1899,Z1899⟩,⟨(R u63 Z2808 63),(R (R Z6214 u44 44) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z154,Z3826,(R Z7191 u82 82),Z154⟩,⟨(R Z1046 u22 22),Z4704,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2099,(R (R Z5598 u96 96) u100 100),Z2099,Z2099⟩,⟨(R Z3094 u44 44),(R Z6550 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4018 u72 72),Z7368,(R u1 Z424 1)⟩,⟨Z1394,(R (R Z4858 u72 72) u96 96),Z1394,Z1394⟩,⟨(R u110 (R Z2395 u106 106) 110),(R Z5745 u96 96),(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,⟨(R u127 Z3260 127),Z6733,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z604,(R Z4317 u87 87),Z7650,Z604⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5019 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6018,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,(R Z6873 u122 122),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3680,(R (R Z7052 u82 82) u122 122),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R Z4538 u96 96),(R Z7852 u122 122),(R u15 Z762 15)⟩,⟨Z1943,(R Z5453 u87 87),Z1943,Z1943⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6274 u44 44),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R (R Z7233 u44 44) u82 82),(R u1 Z213 1)⟩,⟨Z1141,(R Z4739 u72 72),Z1141,Z1141⟩,⟨Z2189,Z5623,Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z6595,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z470,Z4052,Z7444,Z470⟩,⟨(R u90 (R u84 Z1435 84) 90),Z4908,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z5779 u100 100),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3293 127),(R Z6762 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4335 u87 87),Z7688,(R u15 Z631 15)⟩,⟨Z1712,(R Z5089 u87 87),Z1712,Z1712⟩,⟨Z2652,Z6062,Z2652,Z2652⟩,⟨Z3506,(R Z6907 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,Z7112,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4577 u100 100) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1963 104),(R (R Z5471 u87 87) u100 100),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u42 Z2968 42),(R Z6347 u122 122),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R Z270 u22 22),Z3889,(R Z7255 u82 82),(R Z270 u22 22)⟩,⟨(R u90 Z1265 90),(R Z4764 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2240,(R Z5662 u96 96),Z2240,Z2240⟩,⟨Z3182,Z6666,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z519 15),Z4098,(R Z7573 u44 44),(R u15 Z519 15)⟩,⟨Z1482,(R Z4962 u87 87),Z1482,Z1482⟩,⟨(R u113 Z2525 113),Z5828,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3335,(R Z6813 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z679,(R Z4361 u87 87),(R Z7731 u122 122),Z679⟩,⟨Z1773,Z5125,Z1773,Z1773⟩,⟨(R u49 Z2707 49),(R Z6098 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3561,Z6963,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R Z7144 u122 122),(R u1 Z104 1)⟩,⟨(R u84 Z952 84),Z4618,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2010 104),(R Z5498 u87 87),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3045 127),Z6486,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z3975 u72 72),(R (R Z7292 u82 82) u122 122),(R u15 Z317 15)⟩,⟨Z1349,(R (R Z4827 u72 72) u96 96),Z1349,Z1349⟩,⟨(R u110 Z2327 110),(R (R Z5712 u96 96) u100 100),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3234 63),(R Z6707 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z567,(R Z4148 u96 96),(R Z7625 u44 44),Z567⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z4999 u120 120),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2542 49),Z5955,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3399,Z6839,Z3399,Z3399⟩⟩,⟨⟨(R u110 Z710 110),Z4456,(R Z7760 u44 44),(R u110 Z710 110)⟩,⟨Z1828,(R (R Z5154 u100 100) u120 120),Z1828,Z1828⟩,⟨Z2756,Z6163,Z2756,Z2756⟩,⟨Z3614,Z6992,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3656,(R Z7035 u122 122),(R u1 Z8 1)⟩,⟨(R u79 Z744 79),(R (R Z4513 u96 96) u100 100),(R Z7809 u44 44),(R u79 Z744 79)⟩,⟨Z1907,(R Z5438 u87 87),Z1907,Z1907⟩,⟨(R u63 Z2820 63),(R Z6226 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z164 u20 20),Z3830,(R Z7199 u82 82),(R Z164 u20 20)⟩,⟨(R u86 Z1059 86),Z4716,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2130 u106 106),(R Z5604 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3105,Z6562,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z437 65),(R Z4030 u72 72),(R Z7387 u122 122),(R u65 Z437 65)⟩,⟨Z1413,(R (R Z4866 u72 72) u100 100),Z1413,Z1413⟩,⟨(R u110 (R Z2400 u106 106) 110),(R (R Z5750 u96 96) u120 120),(R u110 (R Z2400 u106 106) 110),(R u110 (R Z2400 u106 106) 110)⟩,⟨(R u63 Z3265 63),Z6739,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z609,(R Z4322 u87 87),Z7657,Z609⟩,⟨Z1629,Z5025,Z1629,Z1629⟩,⟨(R u49 Z2610 49),(R Z6027 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,Z6881,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3686,(R Z7063 u44 44),(R u65 Z29 65)⟩,⟨(R u15 Z766 15),(R Z4546 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z5458 u87 87) u96 96),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u49 Z2921 49),(R Z6291 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R Z7238 u82 82),(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),(R Z4743 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2214 u44 44),Z5645,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3140 63),(R Z6610 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z486,Z4074,Z7451,Z486⟩,⟨Z1452,Z4912,Z1452,Z1452⟩,⟨(R u110 Z2493 110),(R Z5784 u100 100),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3318,(R Z6774 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z646 79),(R Z4340 u87 87),Z7695,(R u79 Z646 79)⟩,⟨(R u42 Z1730 42),(R Z5093 u87 87),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨Z2664,Z6070,Z2664,Z2664⟩,⟨Z3522,(R Z6915 u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R Z7117 u122 122),(R u65 Z62 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4584 u100 100),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u110 Z1967 110),(R Z5476 u87 87),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u42 Z2982 42),(R Z6429 u44 44),(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R u86 Z281 86),(R Z3930 u96 96),(R Z7263 u82 82),(R u86 Z281 86)⟩,⟨(R u90 Z1315 90),(R (R Z4800 u72 72) u87 87),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2278,(R Z5670 u100 100),Z2278,Z2278⟩,⟨Z3192,(R Z6678 u44 44),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z531 15),Z4108,Z7595,(R u15 Z531 15)⟩,⟨Z1495,Z4979,Z1495,Z1495⟩,⟨(R u113 Z2529 113),Z5859,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,Z6821,Z3357,Z3357⟩⟩,⟨⟨Z692,(R Z4366 u87 87),Z7738,Z692⟩,⟨Z1788,Z5129,Z1788,Z1788⟩,⟨(R u113 Z2727 113),Z6110,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3582,Z6971,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R Z7158 u44 44),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4638 u120 120),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u120 120),(R Z5502 u87 87),(R (R u104 (R Z2077 u100 100) 104) u120 120),(R (R u104 (R Z2077 u100 100) 104) u120 120)⟩,⟨(R u127 Z3056 127),Z6498,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z354,(R (R Z3991 u72 72) u87 87),Z7322,Z354⟩,⟨Z1357,(R Z4836 u72 72),Z1357,Z1357⟩,⟨(R u110 Z2331 110),(R (R Z5716 u96 96) u100 100),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u63 Z3241 63),(R Z6714 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z582,Z4156,Z7633,Z582⟩,⟨(R u86 Z1535 86),(R Z5003 u96 96),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2546 49),Z5966,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,Z6845,Z3432,Z3432⟩⟩,⟨⟨(R u110 Z716 110),Z4468,(R Z7767 u122 122),(R u110 Z716 110)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5160,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2775 u22 22),(R Z6182 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3618,Z6999,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R Z7042 u82 82),(R u1 Z16 1)⟩,⟨(R u79 Z749 79),(R Z4519 u96 96),(R Z7834 u44 44),(R u79 Z749 79)⟩,⟨Z1918,(R Z5442 u87 87),Z1918,Z1918⟩,⟨(R u127 Z2849 127),Z6234,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u84 Z181 84),Z3847,(R Z7221 u82 82),(R u84 Z181 84)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4724 u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u42 Z2144 42),(R Z5608 u100 100),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R Z3119 u122 122),Z6570,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4038 u72 72) u120 120),(R Z7396 u122 122),(R u65 Z447 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z4874 u72 72),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5758 u100 100) u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),(R Z6747 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z616,(R (R Z4326 u87 87) u96 96),(R Z7673 u44 44),Z616⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5034,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6035 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3493,Z6889,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3703,(R Z7081 u122 122),(R u65 Z34 65)⟩,⟨(R u79 Z788 79),(R Z4553 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z1954 104),(R (R Z5462 u87 87) u96 96),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u49 Z2930 49),Z6311,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R Z7245 u82 82),(R u65 Z239 65)⟩,⟨Z1248,(R (R Z4748 u72 72) u120 120),Z1248,Z1248⟩,⟨Z2223,(R Z5650 u120 120),Z2223,Z2223⟩,⟨(R u127 Z3154 127),Z6622,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4079 u96 96),Z7458,(R u90 Z497 90)⟩,⟨Z1464,(R Z4953 u87 87),Z1464,Z1464⟩,⟨(R u49 Z2509 49),(R Z5788 u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3322,Z6783,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z657 79),(R Z4353 u87 87),(R Z7707 u44 44),(R u79 Z657 79)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5098 u87 87),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R Z2673 u20 20),(R Z6081 u44 44),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3538,(R Z6927 u44 44),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,Z7128,(R u65 Z68 65)⟩,⟨Z917,Z4604,Z917,Z917⟩,⟨Z1989,(R Z5480 u87 87),Z1989,Z1989⟩,⟨(R u63 Z3023 63),(R Z6446 u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z295 u72 72),Z3950,(R Z7270 u82 82),(R Z295 u72 72)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z4804 u72 72) u87 87),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R Z2291 u106 106),Z5678,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3201 u46 46),(R Z6683 u44 44),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z545 79),Z4118,Z7603,(R u79 Z545 79)⟩,⟨Z1500,Z4983,Z1500,Z1500⟩,⟨(R u113 Z2533 113),(R Z5872 u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3375,Z6827,Z3375,Z3375⟩⟩,⟨⟨(R Z696 u46 46),Z4424,(R Z7743 u44 44),(R Z696 u46 46)⟩,⟨Z1809,(R (R Z5138 u96 96) u100 100),Z1809,Z1809⟩,⟨(R u113 Z2738 113),Z6134,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3591,Z6980,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3795,(R Z7165 u44 44),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4676,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),(R (R Z5506 u87 87) u120 120),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120)⟩,⟨(R u127 Z3063 127),(R Z6515 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4002 u72 72),Z7353,(R (R Z377 u24 24) u40 40)⟩,⟨Z1370,(R Z4840 u72 72),Z1370,Z1370⟩,⟨(R u110 Z2378 110),(R (R Z5722 u96 96) u120 120),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3249 127),Z6722,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4176,(R Z7638 u44 44),(R Z590 u44 44)⟩,⟨(R u90 Z1545 90),(R (R Z5009 u96 96) u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2550 49),Z5986,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3439,Z6850,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z728 15),Z4480,Z7773,(R u15 Z728 15)⟩,⟨Z1874,Z5164,Z1874,Z1874⟩,⟨(R Z2779 u22 22),(R Z6195 u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3633,Z7007,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,(R Z7047 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z757 79),(R Z4530 u96 96),(R Z7842 u122 122),(R u79 Z757 79)⟩,⟨Z1924,(R Z5446 u87 87),Z1924,Z1924⟩,⟨(R Z2880 u40 40),Z6254,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z199 1),Z3860,(R Z7228 u82 82),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4732,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R (R (R u42 Z2158 42) u44 44) u46 46),(R Z5615 u100 100),(R (R (R u42 Z2158 42) u44 44) u46 46),(R (R (R u42 Z2158 42) u44 44) u46 46)⟩,⟨(R Z3123 u122 122),(R Z6582 u44 44),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z459,(R Z4044 u72 72),Z7423,Z459⟩,⟨(R u84 Z1428 84),(R Z4899 u72 72),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5767 u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),(R Z6755 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4331 u87 87) u100 100),(R Z7680 u44 44),(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5053,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z6050,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3500,(R Z6896 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,Z7104,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4568 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u110 Z1959 110),(R (R Z5467 u87 87) u100 100),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u113 Z2955 113),(R Z6331 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z258,Z3883,(R Z7249 u82 82),Z258⟩,⟨(R Z1260 u26 26),(R Z4756 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2235,(R Z5658 u96 96),Z2235,Z2235⟩,⟨(R u127 Z3165 127),(R Z6654 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z512,Z4086,(R Z7481 u44 44),Z512⟩,⟨Z1471,(R Z4957 u87 87),Z1471,Z1471⟩,⟨(R u49 Z2515 49),Z5813,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,Z6807,Z3326,Z3326⟩⟩,⟨⟨Z669,(R (R Z4357 u87 87) u120 120),(R Z7724 u44 44),Z669⟩,⟨Z1765,(R Z5116 u96 96),Z1765,Z1765⟩,⟨Z2700,Z6091,Z2700,Z2700⟩,⟨Z3553,Z6936,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,Z7135,(R u1 Z89 1)⟩,⟨(R Z938 u20 20),(R Z4612 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2004 104),(R Z5486 u87 87),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3031 63),Z6470,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3966,(R (R Z7285 u44 44) u82 82),(R u15 Z308 15)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R Z4809 u72 72) u87 87),(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩,⟨Z2295,Z5704,Z2295,Z2295⟩,⟨(R u110 Z3219 110),Z6702,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u79 Z556 79),Z4140,(R Z7611 u122 122),(R u79 Z556 79)⟩,⟨Z1516,Z4990,Z1516,Z1516⟩,⟨(R u113 Z2537 113),Z5915,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3393,Z6831,Z3393,Z3393⟩⟩,⟨⟨(R u110 Z704 110),Z4436,(R Z7754 u44 44),(R u110 Z704 110)⟩,⟨(R Z1814 u100 100),(R Z5146 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2745 113),(R Z6150 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3598,(R Z6987 u44 44),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z146,Z3813,(R Z7176 u82 82),Z146⟩,⟨Z1023,Z4692,Z1023,Z1023⟩,⟨(R u42 Z2087 42),(R Z5588 u100 100),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z3080,Z6538,Z3080,Z3080⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4008 u72 72) u96 96),Z7360,(R u1 Z414 1)⟩,⟨Z1389,(R (R Z4850 u72 72) u96 96),Z1389,Z1389⟩,⟨(R u110 Z2388 110),(R Z5731 u96 96),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u127 Z3254 127),Z6729,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z595,Z4184,Z7644,Z595⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5013 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),Z5999,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3455,(R Z6858 u44 44),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z734 15),Z4500,(R Z7789 u44 44),(R u15 Z734 15)⟩,⟨Z1893,Z5189,Z1893,Z1893⟩,⟨(R u86 Z2798 86),(R Z6202 u82 82),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3642,(R Z7022 u44 44),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3652,(R Z7029 u44 44),(R u1 Z5 1)⟩,⟨(R u15 Z741 15),Z4510,(R Z7803 u44 44),(R u15 Z741 15)⟩,⟨Z1900,(R (R Z5432 u87 87) u96 96),Z1900,Z1900⟩,⟨(R u63 Z2811 63),(R (R Z6215 u44 44) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z156,Z3827,(R Z7192 u82 82),Z156⟩,⟨(R Z1048 u22 22),Z4708,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2102,(R Z5599 u96 96),Z2102,Z2102⟩,⟨(R Z3095 u44 44),(R Z6551 u44 44),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4020 u72 72),(R Z7369 u122 122),(R u1 Z426 1)⟩,⟨Z1400,(R (R Z4859 u72 72) u100 100),Z1400,Z1400⟩,⟨(R u110 (R Z2396 u106 106) 110),(R (R Z5747 u96 96) u120 120),(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,⟨(R u127 Z3261 127),Z6735,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z605,(R Z4319 u87 87),(R Z7651 u122 122),Z605⟩,⟨Z1619,(R Z5020 u100 100),Z1619,Z1619⟩,⟨(R u49 Z2598 49),Z6022,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,(R Z6875 u44 44),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3682,Z7056,(R u65 Z26 65)⟩,⟨(R u15 Z763 15),(R Z4540 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R (R Z5454 u87 87) u96 96) u100 100),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6282,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R Z7235 u82 82),(R u65 Z221 65)⟩,⟨Z1142,(R (R Z4740 u72 72) u96 96),Z1142,Z1142⟩,⟨Z2209,Z5624,Z2209,Z2209⟩,⟨(R u63 Z3136 63),(R Z6598 u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4062 u87 87),Z7445,(R u42 Z472 42)⟩,⟨(R u90 Z1436 90),Z4909,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z5780 u100 100) u120 120),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3296 127),(R (R Z6763 u82 82) u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4336 u87 87),Z7689,(R u15 Z632 15)⟩,⟨(R u42 Z1723 42),(R Z5090 u87 87),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2653,Z6063,Z2653,Z2653⟩,⟨Z3517,(R Z6909 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3721,(R Z7113 u44 44),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4578 u100 100) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u110 (R u104 Z1964 104) 110),(R (R Z5472 u87 87) u100 100),(R u110 (R u104 Z1964 104) 110),(R u110 (R u104 Z1964 104) 110)⟩,⟨(R u42 Z2971 42),Z6410,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R Z271 u22 22),(R Z3894 u72 72),(R (R Z7256 u82 82) u122 122),(R Z271 u22 22)⟩,⟨(R u90 Z1267 90),(R (R Z4765 u72 72) u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2241,(R Z5663 u100 100),Z2241,Z2241⟩,⟨Z3186,Z6667,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z524 15),Z4100,Z7585,(R u15 Z524 15)⟩,⟨Z1490,(R (R Z4963 u87 87) u120 120),Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z5834,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3341,Z6816,Z3341,Z3341⟩⟩,⟨⟨Z682,(R Z4363 u87 87),Z7733,Z682⟩,⟨Z1774,Z5126,Z1774,Z1774⟩,⟨(R u49 Z2713 49),(R Z6099 u122 122),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3575,(R Z6966 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,Z7146,(R u65 Z115 65)⟩,⟨(R u84 Z953 84),Z4620,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u104 Z2013 104),(R Z5499 u87 87),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3049 127),(R Z6490 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3976 u72 72),Z7297,(R u15 Z320 15)⟩,⟨Z1350,(R (R Z4828 u72 72) u100 100),Z1350,Z1350⟩,⟨(R u110 Z2328 110),(R (R Z5713 u96 96) u100 100),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3235 63),(R Z6710 u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z573,(R Z4150 u100 100),(R (R Z7626 u44 44) u122 122),Z573⟩,⟨(R u90 Z1532 90),Z5000,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2543 49),Z5958,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3403,Z6840,Z3403,Z3403⟩⟩,⟨⟨(R u110 Z712 110),(R Z4458 u120 120),(R Z7761 u44 44),(R u110 Z712 110)⟩,⟨Z1834,(R Z5155 u100 100),Z1834,Z1834⟩,⟨Z2764,(R Z6166 u122 122),Z2764,Z2764⟩,⟨Z3615,Z6995,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3658,(R Z7036 u122 122),(R u1 Z9 1)⟩,⟨(R u79 Z745 79),(R (R Z4514 u96 96) u100 100),(R Z7810 u44 44),(R u79 Z745 79)⟩,⟨Z1911,(R Z5439 u87 87),Z1911,Z1911⟩,⟨(R u63 Z2824 63),(R Z6227 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z165 u20 20),Z3831,(R Z7216 u82 82),(R Z165 u20 20)⟩,⟨(R Z1075 u87 87),Z4718,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2131 u106 106),(R (R Z5605 u96 96) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3114,Z6563,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z440 65),(R Z4032 u72 72),(R Z7389 u44 44),(R u65 Z440 65)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z4867 u72 72) u100 100),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5751 u96 96) u120 120),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),Z6742,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z612,(R Z4323 u87 87),Z7658,Z612⟩,⟨(R Z1630 u24 24),(R Z5026 u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2621 113),Z6030,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3488,(R Z6882 u122 122),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3688,(R Z7067 u122 122),(R u65 Z30 65)⟩,⟨(R u15 Z767 15),(R Z4548 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1951 104),(R (R Z5459 u87 87) u96 96),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u49 Z2926 49),Z6298,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3876,(R Z7239 u82 82),(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),(R Z4745 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2217,(R Z5647 u120 120),Z2217,Z2217⟩,⟨(R u127 Z3151 127),(R Z6611 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4076,(R Z7452 u122 122),(R u90 Z488 90)⟩,⟨Z1454,(R Z4918 u120 120),Z1454,Z1454⟩,⟨(R u110 (R u104 Z2494 104) 110),(R Z5785 u100 100),(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨Z3319,(R Z6778 u122 122),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z647 79),(R Z4348 u87 87),(R Z7696 u122 122),(R u79 Z647 79)⟩,⟨Z1735,(R Z5094 u87 87),Z1735,Z1735⟩,⟨(R Z2669 u20 20),Z6071,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3524,(R (R Z6916 u82 82) u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,Z7120,(R u65 Z63 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4587 u100 100),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u110 Z1968 110),(R Z5477 u87 87),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R Z2987 u26 26),(R Z6430 u44 44),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u86 Z283 86),(R Z3934 u100 100),(R (R Z7264 u82 82) u122 122),(R u86 Z283 86)⟩,⟨(R u90 Z1317 90),(R (R Z4801 u72 72) u87 87),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2287,(R Z5671 u100 100),Z2287,Z2287⟩,⟨Z3195,(R Z6679 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z539 79),(R Z4110 u120 120),(R Z7596 u122 122),(R u79 Z539 79)⟩,⟨Z1496,(R Z4980 u96 96),Z1496,Z1496⟩,⟨(R u113 Z2530 113),Z5864,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,Z6823,Z3359,Z3359⟩⟩,⟨⟨(R Z693 u46 46),(R Z4367 u87 87),Z7739,(R Z693 u46 46)⟩,⟨Z1789,Z5134,Z1789,Z1789⟩,⟨(R u113 Z2731 113),Z6122,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3585,Z6972,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,Z7160,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4640 u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),(R (R Z5503 u87 87) u120 120),(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,⟨(R u127 Z3057 127),Z6502,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z364,(R (R Z3992 u72 72) u87 87),(R Z7327 u44 44),Z364⟩,⟨Z1361,(R Z4837 u72 72),Z1361,Z1361⟩,⟨Z2347,(R Z5719 u96 96),Z2347,Z2347⟩,⟨(R u63 Z3244 63),Z6719,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4158,Z7634,(R Z587 u44 44)⟩,⟨Z1536,(R Z5004 u96 96),Z1536,Z1536⟩,⟨(R u49 Z2547 49),Z5970,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3433,Z6846,Z3433,Z3433⟩⟩,⟨⟨Z718,(R Z4470 u96 96),(R Z7768 u122 122),Z718⟩,⟨(R (R Z1844 u40 40) u44 44),Z5161,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2776 u22 22),(R Z6186 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3619,(R Z7000 u122 122),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,(R Z7043 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R Z4520 u96 96),(R Z7835 u44 44),(R u79 Z751 79)⟩,⟨Z1919,(R (R Z5443 u87 87) u96 96),Z1919,Z1919⟩,⟨(R (R Z2855 u87 87) u120 120),Z6242,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3849,(R (R Z7222 u44 44) u82 82),(R (R Z189 u72 72) u100 100)⟩,⟨(R u86 Z1110 86),(R Z4726 u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u42 Z2145 42),(R Z5611 u100 100),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3120 u122 122),Z6571,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4039 u72 72) u120 120),(R Z7397 u122 122),(R u65 Z449 65)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z4875 u72 72),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5759 u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),(R Z6752 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z617,(R (R Z4327 u87 87) u96 96),Z7676,Z617⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5047,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6038,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,Z6890,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3704,Z7098,Z35⟩,⟨(R u79 Z791 79),(R Z4554 u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u110 Z1955 110),(R (R Z5463 u87 87) u96 96),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u49 Z2932 49),Z6314,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z244,Z3880,(R Z7246 u82 82),Z244⟩,⟨(R Z1256 u26 26),(R Z4749 u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2224,Z5652,Z2224,Z2224⟩,⟨(R u127 Z3162 127),Z6623,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4080 u96 96),(R Z7460 u122 122),(R u90 Z499 90)⟩,⟨Z1465,(R Z4954 u87 87),Z1465,Z1465⟩,⟨(R u49 Z2510 49),Z5803,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3323,Z6784,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z658 79),(R Z4354 u87 87),Z7709,(R u79 Z658 79)⟩,⟨(R Z1761 u100 100),(R (R Z5099 u87 87) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u84 Z2682 84),(R Z6082 u44 44),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3540,Z6930,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,Z7129,(R u65 Z70 65)⟩,⟨Z934,Z4608,Z934,Z934⟩,⟨Z1990,(R Z5483 u87 87),Z1990,Z1990⟩,⟨(R u63 Z3024 63),Z6454,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z300,Z3954,(R (R Z7278 u44 44) u82 82),Z300⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R Z4805 u72 72) u87 87),(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩,⟨(R (R Z2292 u100 100) u106 106),Z5679,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u110 Z3211 110),(R (R Z6685 u44 44) u122 122),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u79 Z550 79),Z4120,Z7606,(R u79 Z550 79)⟩,⟨Z1503,Z4986,Z1503,Z1503⟩,⟨(R u113 Z2534 113),Z5875,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,(R Z6828 u122 122),Z3378,Z3378⟩⟩,⟨⟨(R Z697 u46 46),(R Z4426 u96 96),Z7745,(R Z697 u46 46)⟩,⟨Z1811,(R Z5139 u96 96),Z1811,Z1811⟩,⟨(R u113 Z2739 113),Z6139,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3594,Z6982,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R (R Z7166 u44 44) u122 122),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4680,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2083,(R (R Z5507 u87 87) u120 120),Z2083,Z2083⟩,⟨Z3068,Z6522,Z3068,Z3068⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4004 u72 72),Z7356,(R (R Z378 u24 24) u40 40)⟩,⟨Z1381,(R (R Z4846 u72 72) u120 120),Z1381,Z1381⟩,⟨(R u110 Z2382 110),(R Z5723 u96 96),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u127 Z3250 127),Z6723,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4178 u120 120),Z7641,(R Z591 u44 44)⟩,⟨(R u86 Z1546 86),(R Z5010 u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2551 49),Z5990,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3451,(R Z6851 u44 44),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z730 15),Z4482,(R Z7782 u44 44),(R u15 Z730 15)⟩,⟨Z1875,Z5179,Z1875,Z1875⟩,⟨(R u86 Z2788 86),(R Z6196 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3635,(R Z7008 u122 122),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R (R Z7048 u44 44) u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z759 15),(R Z4532 u96 96),(R Z7846 u44 44),(R u15 Z759 15)⟩,⟨Z1930,(R Z5450 u87 87),Z1930,Z1930⟩,⟨(R Z2881 u24 24),Z6258,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R Z7229 u82 82),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4733 u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R (R (R u42 Z2159 42) u44 44) u46 46),(R Z5616 u100 100),(R (R (R u42 Z2159 42) u44 44) u46 46),(R (R (R u42 Z2159 42) u44 44) u46 46)⟩,⟨Z3124,(R Z6583 u44 44),Z3124,Z3124⟩⟩,⟨⟨Z460,(R Z4046 u72 72),Z7424,Z460⟩,⟨(R u84 Z1429 84),(R Z4900 u72 72),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2454,(R Z5775 u100 100),Z2454,Z2454⟩,⟨(R u63 Z3274 63),(R Z6758 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4332 u87 87) u100 100),(R (R Z7681 u44 44) u122 122),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5054 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z6051,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3501,(R Z6900 u122 122),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3713,Z7108,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4572 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1960,(R (R Z5468 u87 87) u100 100),Z1960,Z1960⟩,⟨(R u113 Z2956 113),Z6338,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z260,Z3884,(R Z7251 u82 82),Z260⟩,⟨Z1261,(R (R Z4757 u72 72) u96 96),Z1261,Z1261⟩,⟨Z2236,(R Z5659 u96 96),Z2236,Z2236⟩,⟨(R u127 Z3166 127),(R Z6655 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4087,(R (R Z7482 u44 44) u122 122),(R u15 Z513 15)⟩,⟨Z1473,(R Z4958 u87 87),Z1473,Z1473⟩,⟨(R u49 Z2518 49),(R Z5814 u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,Z6808,Z3327,Z3327⟩⟩,⟨⟨Z671,(R (R Z4358 u87 87) u120 120),(R Z7725 u44 44),Z671⟩,⟨Z1770,(R Z5117 u100 100),Z1770,Z1770⟩,⟨(R u49 Z2701 49),Z6093,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3555,Z6938,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R Z7136 u122 122),(R u1 Z91 1)⟩,⟨(R Z940 u20 20),Z4614,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2006 104),(R Z5487 u87 87),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3035 63),(R Z6474 u44 44),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3971,(R (R (R Z7286 u44 44) u82 82) u122 122),(R u15 Z309 15)⟩,⟨Z1341,(R (R (R Z4810 u72 72) u87 87) u120 120),Z1341,Z1341⟩,⟨(R Z2318 u46 46),(R Z5706 u120 120),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u110 Z3223 110),Z6703,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u79 Z557 79),Z4144,Z7620,(R u79 Z557 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z4991 u96 96),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2538 113),(R Z5935 u44 44),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3394,(R Z6834 u44 44),Z3394,Z3394⟩⟩,⟨⟨(R u110 Z706 110),Z4438,Z7756,(R u110 Z706 110)⟩,⟨(R Z1815 u100 100),(R Z5147 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2750,(R Z6151 u44 44),Z2750,Z2750⟩,⟨Z3601,Z6989,Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z148,Z3814,(R Z7177 u82 82),Z148⟩,⟨Z1037,Z4696,Z1037,Z1037⟩,⟨(R u42 Z2089 42),Z5589,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z3082,Z6539,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4012 u72 72) u100 100),(R Z7361 u122 122),(R u1 Z415 1)⟩,⟨Z1390,(R (R Z4855 u72 72) u96 96),Z1390,Z1390⟩,⟨(R u110 Z2389 110),(R Z5739 u96 96),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u127 Z3256 127),(R Z6730 u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z600,Z4186,Z7646,Z600⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5015 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2593 u82 82) u122 122),Z6006,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3456,Z6860,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z735 15),(R Z4502 u120 120),(R (R Z7790 u44 44) u122 122),(R u15 Z735 15)⟩,⟨Z1894,(R Z5190 u120 120),Z1894,Z1894⟩,⟨(R u86 Z2799 86),(R Z6203 u82 82),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3644,Z7024,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3653,(R (R Z7030 u44 44) u122 122),(R u1 Z6 1)⟩,⟨(R u79 Z742 79),Z4511,Z7806,(R u79 Z742 79)⟩,⟨Z1901,(R (R Z5433 u87 87) u100 100),Z1901,Z1901⟩,⟨(R u63 Z2814 63),(R Z6222 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z159,Z3828,(R Z7194 u82 82),Z159⟩,⟨(R u86 Z1057 86),(R Z4710 u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2109,(R Z5600 u96 96),Z2109,Z2109⟩,⟨(R Z3096 u44 44),Z6558,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z429,(R Z4026 u72 72),(R Z7372 u44 44),Z429⟩,⟨Z1401,(R (R Z4863 u72 72) u100 100),Z1401,Z1401⟩,⟨(R u110 (R Z2397 u106 106) 110),(R Z5748 u96 96),(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨(R u127 Z3263 127),Z6736,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z606,(R Z4320 u87 87),Z7654,Z606⟩,⟨(R Z1627 u24 24),Z5023,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2607 49),Z6023,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3464,(R Z6876 u44 44),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3683,Z7058,(R u65 Z27 65)⟩,⟨(R u15 Z764 15),(R (R Z4542 u96 96) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R Z5455 u87 87) u96 96),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨Z2912,Z6286,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z225 65),Z3873,(R Z7236 u82 82),(R u65 Z225 65)⟩,⟨(R Z1150 u24 24),(R (R Z4741 u72 72) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2211 u44 44),Z5630,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3137 63),(R Z6599 u122 122),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u42 Z474 42),(R Z4064 u87 87),(R Z7448 u44 44),(R u42 Z474 42)⟩,⟨(R u84 Z1440 84),(R Z4910 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5782 u100 100),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6769,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4337 u87 87),(R Z7692 u44 44),(R u15 Z634 15)⟩,⟨(R u42 Z1726 42),(R (R Z5091 u87 87) u96 96),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2658,Z6066,Z2658,Z2658⟩,⟨Z3519,(R (R Z6912 u44 44) u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,Z7115,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4579 u100 100) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u110 (R u104 Z1965 104) 110),(R Z5473 u87 87),(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,⟨(R u42 Z2977 42),Z6414,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R Z272 u22 22),(R Z3895 u72 72),(R (R Z7260 u44 44) u82 82),(R Z272 u22 22)⟩,⟨(R u90 Z1268 90),(R Z4766 u72 72),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2274,(R Z5668 u100 100),Z2274,Z2274⟩,⟨Z3188,(R Z6670 u122 122),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z525 15),Z4104,Z7589,(R u15 Z525 15)⟩,⟨Z1491,(R Z4964 u87 87),Z1491,Z1491⟩,⟨(R u113 Z2527 113),Z5853,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,Z6819,Z3351,Z3351⟩⟩,⟨⟨Z685,(R Z4364 u87 87),Z7735,Z685⟩,⟨Z1786,(R Z5127 u96 96),Z1786,Z1786⟩,⟨(R u49 Z2718 49),(R Z6102 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3577,Z6969,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R Z7147 u44 44),(R u65 Z116 65)⟩,⟨(R Z969 u87 87),Z4628,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2029,(R (R Z5500 u87 87) u120 120),Z2029,Z2029⟩,⟨(R u127 Z3050 127),Z6494,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3978 u72 72),Z7298,(R u79 Z341 79)⟩,⟨Z1355,(R Z4829 u72 72),Z1355,Z1355⟩,⟨(R u110 Z2329 110),(R (R (R Z5714 u96 96) u100 100) u120 120),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3237 63),(R Z6711 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z576,(R Z4152 u100 100),(R Z7631 u122 122),Z576⟩,⟨(R u90 Z1533 90),Z5001,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2544 49),(R Z5962 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,Z6842,Z3417,Z3417⟩⟩,⟨⟨(R u110 Z713 110),(R Z4460 u120 120),(R (R Z7762 u44 44) u122 122),(R u110 Z713 110)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5156 u100 100),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2765,(R Z6170 u82 82),Z2765,Z2765⟩,⟨Z3616,(R Z6996 u44 44),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3661,(R Z7040 u82 82),(R u1 Z11 1)⟩,⟨(R u79 Z747 79),(R (R Z4515 u96 96) u100 100),(R (R Z7811 u44 44) u122 122),(R u79 Z747 79)⟩,⟨Z1912,(R (R Z5440 u87 87) u120 120),Z1912,Z1912⟩,⟨(R u63 Z2826 63),(R (R Z6230 u82 82) u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z167 u20 20),Z3832,(R Z7217 u82 82),(R Z167 u20 20)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4720,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2133 u106 106),(R Z5606 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3117,(R Z6566 u122 122),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z441 65),(R Z4034 u72 72),(R Z7390 u44 44),(R u65 Z441 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z4872 u72 72),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5752 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),(R Z6743 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z614,(R Z4324 u87 87),(R Z7662 u44 44),Z614⟩,⟨(R Z1631 u24 24),Z5027,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2622 113),Z6031,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3489,(R Z6883 u122 122),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3697,Z7072,(R u65 Z31 65)⟩,⟨(R u15 Z768 15),(R Z4550 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u110 (R u104 Z1952 104) 110),(R (R Z5460 u87 87) u96 96),(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,⟨(R u49 Z2927 49),Z6302,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3877,(R Z7240 u82 82),(R u65 Z237 65)⟩,⟨Z1235,(R Z4746 u72 72),Z1235,Z1235⟩,⟨Z2218,Z5648,Z2218,Z2218⟩,⟨(R u127 Z3152 127),Z6618,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4077 u96 96),Z7455,(R u90 Z491 90)⟩,⟨Z1455,Z4919,Z1455,Z1455⟩,⟨(R u110 (R u104 Z2495 104) 110),(R (R Z5786 u100 100) u120 120),(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨Z3320,Z6781,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z648 79),(R Z4350 u87 87),(R Z7700 u44 44),(R u79 Z648 79)⟩,⟨Z1757,(R Z5096 u87 87),Z1757,Z1757⟩,⟨(R Z2670 u20 20),Z6078,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3525,Z6922,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,(R Z7123 u44 44),(R u65 Z65 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4588 u100 100),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u110 Z1970 110),(R (R Z5478 u87 87) u120 120),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z3018,Z6438,Z3018,Z3018⟩⟩,⟨⟨(R u86 Z290 86),Z3938,(R (R Z7267 u44 44) u82 82),(R u86 Z290 86)⟩,⟨(R u90 Z1320 90),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2289 u100 100) u106 106),Z5676,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R Z3198 u46 46),(R Z6681 u44 44),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4112 u120 120),Z7597,(R u79 Z543 79)⟩,⟨Z1497,(R Z4981 u100 100),Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z5868,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,(R Z6824 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R Z694 u46 46),(R Z4368 u87 87),(R Z7740 u122 122),(R Z694 u46 46)⟩,⟨Z1791,(R Z5135 u120 120),Z1791,Z1791⟩,⟨(R u113 Z2732 113),Z6130,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3587,Z6974,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,Z7161,(R u65 Z127 65)⟩,⟨(R u84 Z1004 84),Z4646,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120),(R Z5504 u87 87),(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120)⟩,⟨(R u127 Z3061 127),Z6510,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z3998 u72 72),(R Z7338 u44 44),(R Z375 u40 40)⟩,⟨Z1364,(R (R Z4838 u72 72) u96 96),Z1364,Z1364⟩,⟨(R u110 Z2376 110),(R Z5720 u96 96),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u63 Z3247 63),Z6720,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4168,Z7635,(R Z588 u44 44)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5007 u96 96),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2548 49),Z5978,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,(R Z6847 u122 122),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z726 15),(R Z4472 u96 96),Z7770,(R u15 Z726 15)⟩,⟨Z1871,(R Z5162 u120 120),Z1871,Z1871⟩,⟨(R Z2777 u22 22),(R Z6190 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3620,(R Z7004 u44 44),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R Z7044 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z752 79),(R Z4522 u96 96),(R (R Z7836 u44 44) u122 122),(R u79 Z752 79)⟩,⟨Z1920,(R (R Z5444 u87 87) u100 100),Z1920,Z1920⟩,⟨Z2860,Z6246,Z2860,Z2860⟩⟩,⟨⟨Z194,Z3854,(R (R Z7226 u82 82) u122 122),Z194⟩,⟨(R u86 Z1112 86),(R Z4728 u120 120),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u42 Z2146 42),(R Z5613 u100 100),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R Z3121 u122 122),Z6578,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4040 u72 72) u120 120),Z7413,(R u65 Z450 65)⟩,⟨(R u90 Z1423 90),(R Z4890 u72 72),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5760 u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),(R Z6753 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z618,(R (R Z4328 u87 87) u96 96),(R Z7677 u122 122),Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5051 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),Z6042,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,Z6891,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3706,Z7099,(R u1 Z36 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4556 u100 100),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1957,(R (R Z5464 u87 87) u100 100),Z1957,Z1957⟩,⟨(R u113 Z2952 113),Z6318,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z247,Z3881,(R (R Z7247 u82 82) u122 122),Z247⟩,⟨(R Z1257 u26 26),(R Z4750 u72 72),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2229,(R (R Z5653 u96 96) u100 100),Z2229,Z2229⟩,⟨(R u127 Z3163 127),(R Z6626 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4084 u100 100),(R Z7463 u44 44),(R u90 Z502 90)⟩,⟨Z1466,(R (R Z4955 u87 87) u96 96),Z1466,Z1466⟩,⟨(R u49 Z2511 49),Z5807,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,(R Z6788 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z659 79),(R Z4355 u87 87),Z7710,(R u79 Z659 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5100 u87 87),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u84 Z2688 84),(R Z6083 u44 44),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3542,(R Z6931 u122 122),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3758,(R Z7132 u44 44),(R Z87 u82 82)⟩,⟨Z935,(R Z4610 u120 120),Z935,Z935⟩,⟨(R Z2001 u40 40),(R Z5484 u87 87),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3025 63),Z6458,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3958,(R (R Z7282 u82 82) u122 122),(R u15 Z302 15)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R Z4807 u72 72) u87 87),(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨(R Z2293 u100 100),Z5698,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u110 Z3213 110),(R (R Z6686 u44 44) u122 122),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4130 u87 87),(R Z7607 u44 44),(R u79 Z551 79)⟩,⟨Z1504,Z4987,Z1504,Z1504⟩,⟨(R u113 Z2535 113),(R Z5887 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,Z6829,Z3380,Z3380⟩⟩,⟨⟨Z702,(R Z4428 u96 96),Z7746,Z702⟩,⟨(R Z1812 u100 100),(R Z5144 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2743 113),Z6146,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3595,Z6984,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z139,Z3800,(R Z7171 u122 122),Z139⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4682 u120 120),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u42 Z2084 42),(R Z5508 u87 87),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3071,(R Z6530 u122 122),Z3071,Z3071⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4006 u72 72) u96 96),(R Z7357 u44 44),(R (R Z379 u24 24) u40 40)⟩,⟨Z1382,(R Z4848 u72 72),Z1382,Z1382⟩,⟨(R u110 Z2383 110),(R Z5724 u96 96),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u127 Z3252 127),(R Z6726 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z593,(R Z4179 u120 120),(R Z7642 u122 122),Z593⟩,⟨Z1553,(R Z5011 u96 96),Z1553,Z1553⟩,⟨(R u113 Z2568 113),Z5994,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3452,Z6854,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z731 15),Z4484,Z7784,(R u15 Z731 15)⟩,⟨Z1886,Z5182,Z1886,Z1886⟩,⟨(R u86 Z2789 86),(R Z6198 u82 82),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3639,(R Z7011 u44 44),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3674,(R Z7050 u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),(R Z4534 u96 96),(R (R Z7847 u44 44) u122 122),(R u15 Z760 15)⟩,⟨Z1931,(R (R Z5451 u87 87) u120 120),Z1931,Z1931⟩,⟨(R (R Z2882 u24 24) u40 40),Z6262,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z201 1),Z3863,(R Z7230 u82 82),(R u1 Z201 1)⟩,⟨(R u86 Z1122 86),(R (R Z4736 u72 72) u87 87),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R (R u42 Z2160 42) u44 44),Z5621,(R (R u42 Z2160 42) u44 44),(R (R u42 Z2160 42) u44 44)⟩,⟨(R u63 Z3125 63),Z6590,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4047 u72 72),Z7426,(R u42 Z463 42)⟩,⟨Z1430,(R (R Z4901 u72 72) u120 120),Z1430,Z1430⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R Z5776 u100 100) u120 120),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨Z3290,(R (R Z6759 u44 44) u82 82),Z3290,Z3290⟩⟩,⟨⟨(R u15 Z622 15),(R Z4333 u87 87),(R Z7686 u122 122),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5055 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,Z6054,Z2645,Z2645⟩,⟨Z3503,(R Z6905 u82 82),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,Z7109,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4574 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u110 (R u104 Z1961 104) 110),(R (R Z5469 u87 87) u100 100),(R u110 (R u104 Z1961 104) 110),(R u110 (R u104 Z1961 104) 110)⟩,⟨(R u113 Z2958 113),Z6342,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z262,Z3885,(R (R Z7252 u44 44) u82 82),Z262⟩,⟨(R u90 Z1262 90),(R (R Z4758 u72 72) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2237,(R (R Z5660 u96 96) u120 120),Z2237,Z2237⟩,⟨Z3175,Z6662,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z517 15),Z4088,(R Z7487 u122 122),(R u15 Z517 15)⟩,⟨Z1478,(R Z4960 u87 87),Z1478,Z1478⟩,⟨(R u49 Z2519 49),(R Z5815 u120 120),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3328,Z6810,Z3328,Z3328⟩⟩,⟨⟨Z676,(R (R Z4359 u87 87) u120 120),(R (R Z7726 u44 44) u122 122),Z676⟩,⟨Z1771,Z5118,Z1771,Z1771⟩,⟨(R u49 Z2705 49),Z6094,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3557,(R Z6941 u44 44),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R Z7140 u44 44),(R u1 Z92 1)⟩,⟨(R Z941 u20 20),Z4615,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2007 104),(R Z5495 u87 87),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3036 63),(R Z6476 u44 44),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z3973 u72 72),(R Z7290 u82 82),(R u15 Z314 15)⟩,⟨Z1343,(R (R Z4811 u72 72) u87 87),Z1343,Z1343⟩,⟨(R Z2319 u46 46),Z5707,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3225 u122 122),(R Z6705 u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z562,(R Z4146 u96 96),Z7621,Z562⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z4992 u100 100),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2540 113),(R Z5951 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,Z6836,Z3395,Z3395⟩⟩,⟨⟨Z708,Z4448,Z7757,Z708⟩,⟨Z1821,(R Z5148 u100 100),Z1821,Z1821⟩,⟨Z2753,Z6158,Z2753,Z2753⟩,⟨Z3602,Z6990,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z150,Z3817,(R Z7178 u82 82),Z150⟩,⟨Z1038,(R Z4698 u120 120),Z1038,Z1038⟩,⟨(R u42 Z2090 42),Z5593,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨Z3086,Z6546,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z420 1),(R Z4014 u72 72),Z7364,(R u1 Z420 1)⟩,⟨Z1392,(R (R (R Z4856 u72 72) u96 96) u120 120),Z1392,Z1392⟩,⟨(R u110 Z2390 110),(R Z5742 u96 96),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3257 127),(R Z6731 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z602,Z4187,(R Z7647 u44 44),Z602⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5017 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,Z6007,Z2594,Z2594⟩,⟨Z3458,Z6861,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z737 15),(R Z4504 u120 120),Z7794,(R u15 Z737 15)⟩,⟨Z1896,(R Z5191 u120 120),Z1896,Z1896⟩,⟨(R Z2800 u120 120),(R Z6210 u82 82),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3645,Z7025,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36685 ok36685)
