import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s34870 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 12348489770) (lf 57349)) (node (lf 8486322024707295297670) (lf 8855274904083629555728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458639373) (lf 1135043460572610680) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443662547) (lf 5905874956) (lf 16443662547) (lf 16443662547))) (node (node (lf 1138699) (lf 3391869) (lf 111063023042616) (lf 1138699)) (node (lf 31339638464533) (lf 9298059818845317169180) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882121) (lf 14966636582) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775554745) (lf 891794094777729044) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1243022085866012676) (lf 1080959579020197934) (lf 1098987168515063878) (lf 1243022085866012676)) (node (lf 11585104751532957843482) (lf 8043699249423435006004) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 942181) (lf 15570108511) (lf 942181) (lf 942181)) (node (lf 1827007) (lf 801731996492808228) (lf 1827007) (lf 1827007))) (node (node (lf 10478164982626875817996) (lf 1117002666804314179) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 118211393167559) (lf 9150566950839874437184) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789388489) (lf 9127149576) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211559) (lf 115455969345572) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3293529) (lf 134148203937834) (lf 1597575)) (node (lf 58827831894059) (lf 1008918476381323280) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998051014) (lf 122604674187272) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434676557187077582389300) (lf 97862440861708) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9887797112474236461060) (lf 734172510832263184) (lf 1098979471933505592) (lf 9887797112474236461060)) (node (lf 16443154581) (lf 9150666010240467468316) (lf 16443154581) (lf 16443154581)) (node (lf 138003407855819) (lf 1004410480989077554) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 9932455956) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 1116991671687872547) (lf 134154512400466) (lf 1237015)) (node (lf 2072733) (lf 9298239976024551850036) (lf 2072733) (lf 2072733)) (node (lf 1925283) (lf 74769206706184) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 344100) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319063) (lf 1135019264605519907) (lf 1319063) (lf 1319063)) (node (lf 48933166964745) (lf 1008919579651063880) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846250187) (lf 828737104132898824) (lf 16846250187) (lf 16846250187)) (node (lf 3506479) (lf 1044926379994726438) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630814725) (lf 3309923) (lf 891810588660383794) (lf 4630814725)) (node (lf 16174817455) (lf 9298275985030361579536) (lf 16174817455) (lf 16174817455)) (node (lf 14698569875) (lf 12819005460) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 990899676335603724) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 1116982327450206224) (lf 8560199085085080240196) (lf 1187857)) (node (lf 100617327796375) (lf 9150485876150976970798) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305051) (lf 105015709368376) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658419804) (lf 7305793440084505690132) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12416458889) (lf 918836589504331834) (lf 1098999263142838360) (lf 12416458889)) (node (lf 17248559289) (lf 1117015865104990262) (lf 17248559289) (lf 17248559289)) (node (lf 16443580645) (lf 7231790284410349322248) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 12348489764) (lf 3178765) (lf 3178765))) (node (node (lf 4362346513) (lf 123159933378650) (lf 4362346513) (lf 4362346513)) (node (lf 1044945627757707400) (lf 9298239987019668127816) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449927727) (lf 909801898767892488) (lf 7449927727) (lf 7449927727)) (node (lf 3391803) (lf 8117396146029278461990) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3539315) (lf 8560280139982768406578) (lf 13355835527)) (node (lf 100617462112403) (lf 1008908581581832220) (lf 100617462112403) (lf 100617462112403)) (node (lf 134154513055892) (lf 122609103093796) (lf 134154513055892) (lf 134154513055892)) (node (lf 9150697582724241866934) (lf 884748) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570453523) (lf 123155771842588) (lf 990899677409542212) (lf 5570453523)) (node (lf 8120639541) (lf 1008908583192444980) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976811278492) (lf 122608834936902) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1007727) (lf 9932832788) (lf 1007727) (lf 1007727))) (node (node (lf 12550643867) (lf 123158187761728) (lf 12550643867) (lf 12550643867)) (node (lf 97926681079912863791333380) (lf 9298059838636526469184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 990866690986508296) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 945864778902454308) (lf 3391773) (lf 3391773))) (node (node (lf 3557072901) (lf 7895909104260166680592) (lf 3557072901) (lf 3557072901)) (node (lf 120410416439435) (lf 1008926177123582030) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723052) (lf 9003056017858387312648) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3260741) (lf 990883183661350950) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155659) (lf 3490127) (lf 1044936275599491114) (lf 155659)) (node (lf 3825524745) (lf 7896071233846752313360) (lf 3825524745) (lf 3825524745)) (node (lf 121509793849541) (lf 122604673597448) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846315731) (lf 134148203511820) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033517067) (lf 3539325) (lf 9002920936257845018680) (lf 5033517067)) (node (lf 11363446580124630417428) (lf 1008918477186629660) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 189124053770312) (lf 122606687453222) (lf 189124053770312) (lf 189124053770312)) (node (lf 136905641238713) (lf 81371108507668) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12147925139) (lf 864790095440904244) (lf 127556905664586) (lf 12147925139)) (node (lf 138001260109979) (lf 9298077846437966217268) (lf 138001260109979) (lf 138001260109979)) (node (lf 942115) (lf 1826924) (lf 942115) (lf 942115)) (node (lf 8658067569) (lf 11140382756) (lf 8658067569) (lf 8658067569))) (node (node (lf 14832378013) (lf 1135017065582231619) (lf 14832378013) (lf 14832378013)) (node (lf 118210990497927) (lf 1135030264285593664) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117024664621465828) (lf 6789203534629336137736) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506473) (lf 7248478244) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1597587) (lf 3440987) (lf 7305739413381651562546) (lf 1597587)) (node (lf 10994736881380117200906) (lf 8043708236831480463376) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 122608834625548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250566708) (lf 909828284765110284) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5301739535) (lf 837759150552727568) (lf 9003056044246666379320) (lf 5301739535)) (node (lf 31339772698647) (lf 7600869301964008489006) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675210) (lf 14966734898) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 6789203541226405904404) (lf 16980599003) (lf 16980599003))) (node (node (lf 1499287) (lf 864791194952532022) (lf 16375513176) (lf 1499287)) (node (lf 516151) (lf 7527136373262611120182) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 882780298318807048) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 134148203560996) (lf 3187075) (lf 3187075))) (node (node (lf 1269911) (lf 981897979403911246) (lf 1269911) (lf 1269911)) (node (lf 57729259970569) (lf 8043744296414825070664) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930637) (lf 7305793433487435923464) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309875) (lf 7231925408891845099558) (lf 3309875) (lf 3309875)))) (node (node (node (lf 107762072748165) (lf 3178861) (lf 909824987169898546) (lf 107762072748165)) (node (lf 16174817425) (lf 7527082315773431414812) (lf 16174817425) (lf 16174817425)) (node (lf 16443482323) (lf 122605479329812) (lf 16443482323) (lf 16443482323)) (node (lf 8121147447) (lf 13288128524) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224988445433233416) (lf 819744752848519196) (lf 120959433146436) (lf 1224988445433233416)) (node (lf 9076653869361651925142) (lf 1008923975952810030) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353243) (lf 13154902084) (lf 16980353243) (lf 16980353243)) (node (lf 14020088513050675347548) (lf 882786898073387028) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101165808402568) (lf 1116994973108994106) (lf 1044956067077619804) (lf 101165808402568)) (node (lf 1597507) (lf 1008911882130030650) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 8117233999950018412552) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 1044936275599491108) (lf 3326221) (lf 3326221))) (node (node (lf 1319057) (lf 131956429316208) (lf 1319057) (lf 1319057)) (node (lf 50033081294923) (lf 9150512914241415659596) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194319) (lf 127552476479496) (lf 16175194319) (lf 16175194319)) (node (lf 3522875) (lf 882796792335859750) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7305658333200028598407) (lf 3309941) (lf 1098976173398786098) (lf 7305658333200028598407)) (node (lf 6863008549520194945170) (lf 8043645193033766928412) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 65426915254355) (lf 115461539381284) (lf 65426915254355) (lf 65426915254355)) (node (lf 70926621122649) (lf 7248478220) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 14161191059) (lf 1134996726765027356) (lf 909835983628353606) (lf 14161191059)) (node (lf 136901614297269) (lf 8043645206227906461748) (lf 136901614297269) (lf 136901614297269)) (node (lf 778319) (lf 122609103208522) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 134150351650836) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 1080971125838446656) (lf 12550627467) (lf 12550627467)) (node (lf 112713432342661) (lf 1008918479602548800) (lf 112713432342661) (lf 112713432342661)) (node (lf 8121032807) (lf 747672307753074696) (lf 8121032807) (lf 8121032807)) (node (lf 3359007) (lf 1098987168514752548) (lf 3359007) (lf 3359007))) (node (node (lf 3691372583) (lf 9297861653864642740240) (lf 3691372583) (lf 3691372583)) (node (lf 8043708269824413548682) (lf 1135030265225117774) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248952553) (lf 801722100888010764) (lf 17248952553) (lf 17248952553)) (node (lf 3211591) (lf 1044926380263669798) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3227987) (lf 1044942872669356074) (lf 1106053)) (node (lf 7046897701) (lf 9150449830861283524624) (lf 7046897701) (lf 7046897701)) (node (lf 120960038027460) (lf 1004410478170505224) (lf 120960038027460) (lf 120960038027460)) (node (lf 2007157) (lf 11140382732) (lf 2007157) (lf 2007157))) (node (node (lf 15944059559947) (lf 3441023) (lf 127555697705016) (lf 15944059559947)) (node (lf 12416622771) (lf 1008919576698273820) (lf 12416622771) (lf 12416622771)) (node (lf 104576584825608357357961242) (lf 122608700391466) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284664) (lf 91269397528596) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537312389) (lf 918833285130903604) (lf 9002956974950468698186) (lf 10537312389)) (node (lf 16980074677) (lf 1008923976355463220) (lf 16980074677) (lf 16980074677)) (node (lf 1990885) (lf 122609640079442) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 1044926379994693668) (lf 8657969217) (lf 8657969217))) (node (node (lf 270359) (lf 963882483530252364) (lf 270359) (lf 270359)) (node (lf 8486430125394151096454) (lf 7600977402648716738632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664621449416) (lf 7748434226463977652232) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3244331) (lf 127550597431332) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3178845) (lf 828760195219259442) (lf 1409359877)) (node (lf 11745419407) (lf 8855401004873196158992) (lf 11745419407) (lf 11745419407)) (node (lf 12470512453668972421186) (lf 122609640030220) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980582645) (lf 1044936275599491084) (lf 16980582645) (lf 16980582645))) (node (node (lf 11745239183) (lf 900827137522073616) (lf 891820484265033796) (lf 11745239183)) (node (lf 93696104730989123407855654) (lf 9150404811357684154414) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956382669815962) (lf 122607492759602) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 97866467393556) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 927841589735833654) (lf 15570141288) (lf 12282159239)) (node (lf 1564855) (lf 1008916279908171830) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 990866690986311688) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 11945787428) (lf 3260675) (lf 3260675))) (node (node (lf 1237135) (lf 1117005968225271886) (lf 1237135) (lf 1237135)) (node (lf 12101532535098123517960) (lf 1008926176720928840) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13429788193594314408012) (lf 8117450172732132589576) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3359031) (lf 8117369124431514189862) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 120958225186866) (lf 4764803079)) (node (lf 63225610018867) (lf 8855247889082935050268) (lf 63225610018867) (lf 63225610018867)) (node (lf 16443400341) (lf 122606686879780) (lf 16443400341) (lf 16443400341)) (node (lf 16712130791) (lf 13556596748) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956873) (lf 878307490923020316) (lf 945863679793578052) (lf 9731956873)) (node (lf 35737953558581) (lf 1135030263077634094) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305037) (lf 122608700555332) (lf 15101305037) (lf 15101305037)) (node (lf 17249050869) (lf 891794095985967124) (lf 17249050869) (lf 17249050869))) (node (node (lf 1946378251) (lf 918839888039215168) (lf 1946378251) (lf 1946378251)) (node (lf 680003) (lf 1008918479199895610) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 747672307484622856) (lf 6912794663) (lf 6912794663)) (node (lf 3490065) (lf 909834881834975268) (lf 3490065) (lf 3490065))) (node (node (lf 15101075617) (lf 138553499082876) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233316286277107722) (lf 9150566957436944203852) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 9002956938666584981512) (lf 16040911055) (lf 16040911055)) (node (lf 3440961) (lf 108862791794726) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4899086345) (lf 3408249) (lf 882806687940509752) (lf 4899086345)) (node (lf 8929061901273685835922) (lf 9298023790048298139676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 12818677796) (lf 135804116164807) (lf 135804116164807)) (node (lf 66527500640313) (lf 127550597431308) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161240211) (lf 864786796906020910) (lf 127556637229126) (lf 14161240211)) (node (lf 12953526453) (lf 9298023803242437673012) (lf 12953526453) (lf 12953526453)) (node (lf 1827023) (lf 14966997074) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 81371108933652) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 918844288233209928) (lf 1286173) (lf 1286173)) (node (lf 8412634141899923931268) (lf 8043708263219759530048) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121098345) (lf 91268592222216) (lf 8121098345) (lf 8121098345)) (node (lf 3522847) (lf 111057922768932) (lf 3522847) (lf 3522847))) (node (node (lf 88859811120685952352403462) (lf 7527082309176361648144) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 1117015867252473942) (lf 1679437) (lf 1679437)) (node (lf 8255348851) (lf 1044916484389896204) (lf 8255348851) (lf 8255348851)) (node (lf 3375433) (lf 882803388063301674) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 15570108458) (lf 1597573)) (node (lf 1333122668064718884) (lf 8855337954478412857360) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 12322920488879339945998) (lf 14966390792) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867109) (lf 127550328487948) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9887580933094851559428) (lf 89620667195420) (lf 8560235107285029503032) (lf 9887580933094851559428)) (node (lf 16443154611) (lf 1008926173768138780) (lf 16443154611) (lf 16443154611)) (node (lf 138003542139091) (lf 1826858) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 8560036929110215540756) (lf 2056315) (lf 2056315))) (node (node (lf 1220741) (lf 123157382332451) (lf 14093582418) (lf 1220741)) (node (lf 1581213) (lf 1080987067951743028) (lf 1581213) (lf 1581213)) (node (lf 1990887) (lf 127556167499880) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 101158828195876) (lf 17249018097) (lf 17249018097))) (node (node (lf 778267) (lf 1080976071694614604) (lf 778267) (lf 778267)) (node (lf 48933166964805) (lf 8855355999663247949896) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960491) (lf 9002812823478508863496) (lf 7449960491) (lf 7449960491)) (node (lf 3359023) (lf 828753594659717158) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 8560172053591711318066) (lf 2483134469)) (node (lf 1071961176664227982) (lf 1117015862554853392) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698602707) (lf 122605478903828) (lf 14698602707) (lf 14698602707)) (node (lf 16980549861) (lf 909834881834975244) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745222791) (lf 981874338628845584) (lf 111063828348996) (lf 11745222791)) (node (lf 101717107957911) (lf 1008911881324724270) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 14966784056) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 101165002326036) (lf 2072701) (lf 2072701))) (node (node (lf 12416376969) (lf 1080963977066709046) (lf 115455969394770) (lf 12416376969)) (node (lf 1441222253865320504) (lf 9150503894947532996662) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7315693605) (lf 666607514057605128) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 97863783039012) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627507527822) (lf 123159664943190) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 128106595131529) (lf 1080987069293920328) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211051) (lf 891787498916200456) (lf 7584211051) (lf 7584211051)) (node (lf 3506487) (lf 7231952430489609371686) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134560903) (lf 3457393) (lf 945853785531105330) (lf 10134560903)) (node (lf 63225878470707) (lf 7379517370382741323804) (lf 63225878470707) (lf 63225878470707)) (node (lf 16443285653) (lf 122607492284452) (lf 16443285653) (lf 16443285653)) (node (lf 16577880247) (lf 14093533196) (lf 16577880247) (lf 16577880247))) (node (node (lf 1543675923) (lf 918841536836894748) (lf 1044942872669519940) (lf 1543675923)) (node (lf 66524816023607) (lf 7896026217641687826484) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218653) (lf 13289119814) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056891) (lf 111060607123476) (lf 1056891) (lf 1056891))) (node (node (lf 3959644171) (lf 927848738507571264) (lf 3959644171) (lf 3959644171)) (node (lf 1728707) (lf 7527172407557188288576) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 882780298319003656) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 1044942872669356068) (lf 3277077) (lf 3277077))) (node (node (lf 352291) (lf 6641530507245635469328) (lf 352291) (lf 352291)) (node (lf 129207314784459) (lf 9150666036628746534988) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974385) (lf 1098953083654438920) (lf 1974385) (lf 1974385)) (node (lf 3547567) (lf 120957419880486) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9731907717) (lf 3539321) (lf 9002893914660080746552) (lf 9731907717)) (node (lf 64325255864371) (lf 8043681221830785957916) (lf 64325255864371) (lf 64325255864371)) (node (lf 999917328870719638) (lf 1004400584578973734) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643491687329514818043960) (lf 81366679322644) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 29139004465171) (lf 963865988708352046) (lf 108858899628102) (lf 29139004465171)) (node (lf 1531963) (lf 9150485879449511854132) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 14764728412) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023663) (lf 1044916484659019796) (lf 2023663) (lf 2023663))) (node (node (lf 51129237020685) (lf 981894683016511560) (lf 51129237020685) (lf 51129237020685)) (node (lf 47834057990151) (lf 9298086860234290741312) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803303) (lf 747672312182259720) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260709) (lf 15570108452) (lf 3260709) (lf 3260709))) (node (node (lf 819750800901554310) (lf 9297969740255699828752) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59929625469003) (lf 1135030266030424154) (lf 59929625469003) (lf 59929625469003)) (node (lf 7718199347) (lf 107756703219724) (lf 7718199347) (lf 7718199347)) (node (lf 3162443) (lf 97863783039018) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 90117) (lf 3408207) (lf 945857082320945194) (lf 90117)) (node (lf 3825524773) (lf 7379562399781945344016) (lf 3825524773) (lf 3825524773)) (node (lf 59928551661581) (lf 9298276037806919712880) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662515) (lf 120952453365772) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885787659) (lf 3416479) (lf 909828285704781880) (lf 2885787659)) (node (lf 64325255864357) (lf 7600977378459460927516) (lf 64325255864357) (lf 64325255864357)) (node (lf 189121973370952) (lf 1004418176765280294) (lf 189121973370952) (lf 189121973370952)) (node (lf 136905775456441) (lf 9932406804) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182836931262867980292) (lf 1116988376039227438) (lf 115462277578826) (lf 10182836931262867980292)) (node (lf 12550824091) (lf 1008918478797242420) (lf 12550824091) (lf 12550824091)) (node (lf 876647) (lf 15571083368) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 828753594659684388) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361557) (lf 1117002671837872200) (lf 10537361557) (lf 10537361557)) (node (lf 127007486189767) (lf 9298140903429819285568) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835899593) (lf 74772696612872) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375401) (lf 1098993765584617508) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1204363) (lf 3342681) (lf 127550597431338) (lf 1204363)) (node (lf 10994520702000933650442) (lf 8855355968876922372112) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 999912930287337614) (lf 1098983321566609416) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250681396) (lf 1044932977064558604) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1171471) (lf 783715955024183312) (lf 8560280143281303289912) (lf 1171471)) (node (lf 1098979476296319124) (lf 9298275991627431346204) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 120410684874907) (lf 1004411580500721714) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 81369766379540) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 1116991671687995444) (lf 14764703832) (lf 5838921751)) (node (lf 1135012671697354908) (lf 9298276004821570879540) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1990851) (lf 747672307484426248) (lf 1990851) (lf 1990851)) (node (lf 17248821441) (lf 5905924132) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319055) (lf 1135019267223158860) (lf 1319055) (lf 1319055)) (node (lf 57729259986953) (lf 8855365006862502707272) (lf 57729259986953) (lf 57729259986953)) (node (lf 137454927306954) (lf 8560117987306438590472) (lf 137454927306954) (lf 137454927306954)) (node (lf 3522863) (lf 91266713206822) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 8560181060790966075442) (lf 10000343173)) (node (lf 1581201) (lf 7527055294175667142684) (lf 1581201) (lf 1581201)) (node (lf 16309182611) (lf 9932890132) (lf 16309182611) (lf 16309182611)) (node (lf 8121147507) (lf 1044942872669356044) (lf 8121147507) (lf 8121147507))) (node (node (lf 9346855575561) (lf 1134996725959720976) (lf 909834884116725828) (lf 9346855575561)) (node (lf 135801968418983) (lf 9298059828740921819182) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890977997) (lf 1099000916973879352) (lf 123709890977997) (lf 123709890977997)) (node (lf 14020102025499227619436) (lf 107762072190996) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 87970997764232) (lf 927843788759089210) (lf 127550597431384) (lf 87970997764232)) (node (lf 1581217) (lf 1135030263614505014) (lf 1581217) (lf 1581217)) (node (lf 15638241477) (lf 7305577260705321746440) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 945857082320945188) (lf 3244301) (lf 3244301))) (node (node (lf 1319069) (lf 123159933640794) (lf 1319069) (lf 1319069)) (node (lf 127556839325832) (lf 9298276015816687157320) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449731119) (lf 115457848393736) (lf 7449731119) (lf 7449731119)) (node (lf 3440955) (lf 828753598149492774) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208417415) (lf 3178869) (lf 990889781804892210) (lf 11208417415)) (node (lf 133602945179827) (lf 7379562406379015110684) (lf 133602945179827) (lf 133602945179827)) (node (lf 134155184144532) (lf 1564708) (lf 134155184144532) (lf 134155184144532)) (node (lf 2039929) (lf 16375513100) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 123158389817372) (lf 1044942872938086468) (lf 10134659219)) (node (lf 8120705081) (lf 7379562419573154644020) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 1099000917913403462) (lf 1826911) (lf 1826911)) (node (lf 974959) (lf 120956211920916) (lf 974959) (lf 974959))) (node (node (lf 14698127515) (lf 123158390112320) (lf 14698127515) (lf 14698127515)) (node (lf 11953940559313576148996) (lf 7600977398250670227520) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 1044909887320260616) (lf 15503777959) (lf 15503777959)) (node (lf 3473693) (lf 108857557303332) (lf 3473693) (lf 3473693))) (node (node (lf 6778429477) (lf 1008892088101863440) (lf 6778429477) (lf 6778429477)) (node (lf 129206509461643) (lf 8855419053356566134862) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657395039200723048) (lf 1098953083654602760) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3293509) (lf 1044926379995103270) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286739) (lf 3539279) (lf 101162317971498) (lf 286739)) (node (lf 7046897703) (lf 8043645186436697161744) (lf 7046897703) (lf 7046897703)) (node (lf 120960038027460) (lf 1004393985495842824) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846315699) (lf 801731996492808204) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624270987) (lf 3359103) (lf 115461069619256) (lf 13624270987)) (node (lf 11363716797751741530148) (lf 8855355975473992138780) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1794139) (lf 1099000915765919782) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 747678904822841364) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1220755) (lf 900827139937992756) (lf 13556875338) (lf 1220755)) (node (lf 1126004372998078618) (lf 1008919578308886580) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106994141370981130044981282) (lf 16376127604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 945847186716147748) (lf 8658067521) (lf 8658067521))) (node (node (lf 14832345237) (lf 1135017070347386952) (lf 14832345237) (lf 14832345237)) (node (lf 127008023109831) (lf 9150666030031676768320) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110461640) (lf 7231925392399170682888) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522857) (lf 134148203937828) (lf 3522857) (lf 3522857)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 101167015591986) (lf 7158066364012550996100)) (node (lf 1433647) (lf 1008919575892967440) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1564684) (lf 1728595) (lf 1728595)) (node (lf 16712114419) (lf 12348489740) (lf 16712114419) (lf 16712114419))) (node (node (lf 5301985295) (lf 864780748316999696) (lf 1098979471933669432) (lf 5301985295)) (node (lf 65424767508519) (lf 1008905284254859310) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191345281055680184474) (lf 1004418177570586674) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598971) (lf 7231925398996240449556) (lf 16980598971) (lf 16980598971))) (node (node (lf 1761431) (lf 900819991971561526) (lf 127558113624156) (lf 1761431)) (node (lf 516143) (lf 1008911881861595190) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 909801896485683208) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 828760191729549348) (lf 3195139) (lf 3195139))) (node (node (lf 1269903) (lf 123159128072270) (lf 1269903) (lf 1269903)) (node (lf 57730333745161) (lf 1008923977697640520) (lf 57730333745161) (lf 57730333745161)) (node (lf 110016824881924623630630988) (lf 7453367386077380771848) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3326259) (lf 97867675353126) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1105927) (lf 3244397) (lf 9002920932959310135346) (lf 1105927)) (node (lf 131954281660560) (lf 7600869292068403839004) (lf 131954281660560) (lf 131954281660560)) (node (lf 14832787605) (lf 1044940126843371540) (lf 14832787605) (lf 14832787605)) (node (lf 7986896951) (lf 108857557303308) (lf 7986896951) (lf 7986896951))) (node (node (lf 1224996691971784716) (lf 837759151358033948) (lf 127556503011396) (lf 1224996691971784716)) (node (lf 9076653869361651826838) (lf 1008926174976098350) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 13154115652) (lf 14832853149) (lf 14832853149)) (node (lf 14020102025498824900700) (lf 9002893894868871446548) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 101165808386184) (lf 900825489529700416) (lf 1099005860212736104) (lf 101165808386184)) (node (lf 565315) (lf 7527172404258653405242) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 8559955857719852957704) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 101162317971492) (lf 3375377) (lf 3375377))) (node (node (lf 1581217) (lf 136354475565176) (lf 1581217) (lf 1581217)) (node (lf 58829979639883) (lf 1008923977966075980) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194287) (lf 9127690248) (lf 16175194287) (lf 16175194287)) (node (lf 3350935) (lf 8560172046994641551398) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3342709) (lf 7305793459875714990136) (lf 1122313)) (node (lf 8929061901273753084066) (lf 1008911880116764700) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48934106587159) (lf 122609640030244) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528306077785) (lf 134148203937804) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013723795) (lf 810743601377476654) (lf 115462009143366) (lf 12013723795)) (node (lf 12953526455) (lf 1008911881727377460) (lf 12953526455) (lf 12953526455)) (node (lf 1843423) (lf 14093533247) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 945837291514511380) (lf 2105583) (lf 2105583))) (node (node (lf 14698111115) (lf 1116998271643877440) (lf 14698111115) (lf 14698111115)) (node (lf 15369576645) (lf 8855355995265201438784) (lf 15369576645) (lf 15369576645)) (node (lf 7047274569) (lf 6567788562548890320904) (lf 7047274569) (lf 7047274569)) (node (lf 3408159) (lf 13556596772) (lf 3408159) (lf 3408159))) (node (node (lf 6912598055) (lf 1008901983706660880) (lf 6912598055) (lf 6912598055)) (node (lf 8634004080183119200394) (lf 9298239990318203011150) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140753663541480) (lf 882786895388639244) (lf 140753663541480) (lf 140753663541480)) (node (lf 3260743) (lf 9003056034351061729318) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 107759387836458) (lf 1138821)) (node (lf 7046733833) (lf 9298023783451228373008) (lf 7046733833) (lf 7046733833)) (node (lf 14765629636) (lf 1004411577682149384) (lf 14765629636) (lf 14765629636)) (node (lf 68727597867123) (lf 1044926379994693644) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 42333143932939) (lf 3473791) (lf 12348915768) (lf 42333143932939)) (node (lf 101716973740181) (lf 8855364982673246896156) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357895706) (lf 122608834625578) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1121531563521933496) (lf 7748380189865518874644) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12147990677) (lf 918841538447507508) (lf 111057922883658) (lf 12147990677)) (node (lf 1532061) (lf 9298122882434240004148) (lf 1532061) (lf 1532061)) (node (lf 1876163) (lf 122609640243282) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 91266713174052) (lf 17249050873) (lf 17249050873))) (node (node (lf 270351) (lf 981896882039767116) (lf 270351) (lf 270351)) (node (lf 8486466154191170060422) (lf 7896125307828606435400) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 801715506368626696) (lf 1925227) (lf 1925227)) (node (lf 3260715) (lf 1099005860212703268) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483101701) (lf 3244381) (lf 7305793456577180106802) (lf 2483101701)) (node (lf 16040452263) (lf 9298122862643030704144) (lf 16040452263) (lf 16040452263)) (node (lf 12470404365078690807826) (lf 127556167467020) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712114405) (lf 101162317971468) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892722831) (lf 918823943845543952) (lf 8560181070686570725444) (lf 13892722831)) (node (lf 93696104730989123407855638) (lf 7379535394676855488558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 1099000916571226162) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 801722103438393364) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 981884785264377910) (lf 134155988795496) (lf 14429905047)) (node (lf 1564847) (lf 9150485880549023481910) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 1044909887320064008) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 945853783786012708) (lf 3285391) (lf 3285391))) (node (node (lf 1564823) (lf 1135020366734786638) (lf 1564823) (lf 1564823)) (node (lf 128106595147973) (lf 8855419050058031251528) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429788191944845590604) (lf 882780301003620360) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3408183) (lf 8560090982201348735014) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4765048839) (lf 3375473) (lf 127555295051826) (lf 4765048839)) (node (lf 63225878454323) (lf 9150395794262824747036) (lf 63225878454323) (lf 63225878454323)) (node (lf 16443482309) (lf 12818137124) (lf 16443482309) (lf 16443482309)) (node (lf 16712130775) (lf 945866977925742604) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715081) (lf 900809546141335580) (lf 8560235113882099269700) (lf 10805715081)) (node (lf 3825655861) (lf 7084369478396991160372) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 122608700719172) (lf 16980386013) (lf 16980386013)) (node (lf 17249050845) (lf 8560181044298291658772) (lf 17249050845) (lf 17249050845))) (node (node (lf 3959660571) (lf 918839882200670272) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 1008919578711539770) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 74769609555976) (lf 16040927463) (lf 16040927463)) (node (lf 3522833) (lf 13153894436) (lf 3522833) (lf 3522833))) (node (node (lf 1335331) (lf 1117024659922944112) (lf 1335331) (lf 1335331)) (node (lf 120410416455883) (lf 1080987069562355788) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911023) (lf 990866690986934280) (lf 16040911023) (lf 16040911023)) (node (lf 3473729) (lf 8560181054193896308774) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 8117450199120411656248) (lf 9740205138888510980100)) (node (lf 1482805) (lf 7527172387765978988572) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 14966161444) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943320) (lf 1099005860212703244) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161436819) (lf 918829992434565166) (lf 134153707094086) (lf 14161436819)) (node (lf 16711622837) (lf 7527172400960118521908) (lf 16711622837) (lf 16711622837)) (node (lf 140752589668572) (lf 1564760) (lf 140752589668572) (lf 140752589668572)) (node (lf 2056431) (lf 1098959680724205588) (lf 2056431) (lf 2056431))) (node (node (lf 15944730714125) (lf 963880282359513160) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 1008919579114192960) (lf 1630279) (lf 1630279)) (node (lf 7584161865) (lf 747672310840082440) (lf 7584161865) (lf 7584161865)) (node (lf 3178789) (lf 14093533220) (lf 3178789) (lf 3178789))) (node (node (lf 100617059360903) (lf 8043591143241168617488) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458688581) (lf 1135030265761988694) (lf 51132458688581) (lf 51132458688581)) (node (lf 7852679251) (lf 91262015537164) (lf 7852679251) (lf 7852679251)) (node (lf 3424585) (lf 11945787434) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138823) (lf 3178841) (lf 884778) (lf 1138823)) (node (lf 1333122666856742920) (lf 9150485859658302554128) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 12322920488879339913230) (lf 1004418174752014344) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867061) (lf 828760191729549324) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887797105876965343236) (lf 95668450910254) (lf 945857084065988664) (lf 9887797105876965343236)) (node (lf 134702322573461) (lf 1080987066341130268) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510733439131) (lf 122609640030250) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615731) (lf 747678909252026388) (lf 8389615731) (lf 8389615731))) (node (node (lf 1482901) (lf 123157383241780) (lf 120960372670546) (lf 1482901)) (node (lf 2072769) (lf 1117015864970772532) (lf 2072769) (lf 2072769)) (node (lf 1892547) (lf 1099005865245966440) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 107756703268900) (lf 17249018081) (lf 17249018081))) (node (node (lf 188431) (lf 1080976073842098252) (lf 188431) (lf 188431)) (node (lf 57729259987013) (lf 9150503904843137646664) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255266859) (lf 7231952413996934955016) (lf 8255266859) (lf 8255266859)) (node (lf 3408175) (lf 882796790993469478) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 882803390747803698) (lf 4630618117)) (node (lf 1581231) (lf 1135030261064368144) (lf 1581231) (lf 1581231)) (node (lf 16309215443) (lf 1004400583371014164) (lf 16309215443) (lf 16309215443)) (node (lf 16980549813) (lf 13153894412) (lf 16980549813) (lf 16980549813))) (node (node (lf 13892706439) (lf 123156242235408) (lf 7748542345840383574084) (lf 13892706439)) (node (lf 135802102669491) (lf 7527172397661583638574) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718491165) (lf 1004418177973239864) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727732084845) (lf 828743701202665492) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10805747849) (lf 1116992774085738550) (lf 1098993765584666706) (lf 10805747849)) (node (lf 11806492703664705568800) (lf 1008919578443104310) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564549) (lf 666607514460258312) (lf 7852564549) (lf 7852564549)) (node (lf 3457287) (lf 882806686598234148) (lf 3457287) (lf 3457287))) (node (node (lf 1318945) (lf 123159664312387) (lf 1318945) (lf 1318945)) (node (lf 127556839325892) (lf 1117015866312949832) (lf 127556839325892) (lf 127556839325892)) (node (lf 7584211047) (lf 891787500258377736) (lf 7584211047) (lf 7584211047)) (node (lf 3522871) (lf 7453313359374526644262) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 990889780731117618) (lf 11208302727)) (node (lf 92487031301390908245950482) (lf 1008906382558543900) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134155184259268) (lf 105015708942372) (lf 134155184259268) (lf 134155184259268)) (node (lf 16577781975) (lf 720908) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 927831143905607708) (lf 107759388000324) (lf 1812111379)) (node (lf 8120639543) (lf 1008906384169156660) (lf 8120639543) (lf 8120639543)) (node (lf 16980353229) (lf 14966898758) (lf 16980353229) (lf 16980353229)) (node (lf 1056887) (lf 909808494495481876) (lf 1056887) (lf 1056887))) (node (node (lf 6107389979) (lf 981890282822516800) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 1008916280579260480) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 891787497707962376) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 107759387836452) (lf 3293461) (lf 3293461))) (node (node (lf 417827) (lf 7379400270195359711248) (lf 417827) (lf 417827)) (node (lf 120410282221707) (lf 9298239989218691383372) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129856946281) (lf 8560280116893024223240) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178821) (lf 127554489745446) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13490004101) (lf 3187075) (lf 108863999754296) (lf 13490004101)) (node (lf 29140480991253) (lf 1008916278163341340) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951382) (lf 1004410480183771174) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445145505848) (lf 801722100888141844) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10182836931262867980292) (lf 981880387217866798) (lf 1098987168514900038) (lf 10182836931262867980292)) (node (lf 67623924949035) (lf 9298059832039456702516) (lf 67623924949035) (lf 67623924949035)) (node (lf 140752589668512) (lf 14967079004) (lf 140752589668512) (lf 140752589668512)) (node (lf 2023647) (lf 9003056024455457079316) (lf 2023647) (lf 2023647))) (node (node (lf 10477894764999764770828) (lf 123158725419080) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 98531217785703672605851654) (lf 1008923977160769600) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404873) (lf 9002758780282980319240) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309861) (lf 884772) (lf 3309861) (lf 3309861))) (node (node (lf 1035927981531652258) (lf 8855256889685120040976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132458688525) (lf 9150666044325327929434) (lf 51132458688525) (lf 51132458688525)) (node (lf 111830139851395719213236274) (lf 108856349065228) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3293515) (lf 1098976173398310954) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 155653) (lf 3440975) (lf 101160975794218) (lf 155653)) (node (lf 2617548809) (lf 7527136352371890192400) (lf 2617548809) (lf 2617548809)) (node (lf 59929625468941) (lf 1004384089891045384) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577880275) (lf 127550328438796) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033271307) (lf 3441021) (lf 8560199078488010473528) (lf 5033271307)) (node (lf 64325255864341) (lf 7896125283639350624284) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549304248486510664) (lf 122606687289382) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 141303956283625) (lf 81369766330388) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1243022086335799300) (lf 1135002774548742190) (lf 13556711498) (lf 1243022086335799300)) (node (lf 16845856947) (lf 8855355988668131672116) (lf 16845856947) (lf 16845856947)) (node (lf 942183) (lf 1564780) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 882796790993436708) (lf 2105473) (lf 2105473))) (node (node (lf 14832345243) (lf 1135017065582231587) (lf 14832345243) (lf 14832345243)) (node (lf 113812943986823) (lf 1080987068757049408) (lf 113812943986823) (lf 113812943986823)) (node (lf 136905372803273) (lf 1044909887320309768) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424553) (lf 120952453791780) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1335435) (lf 3359067) (lf 134148204101674) (lf 1335435)) (node (lf 10994736881380318601250) (lf 9150503874056812068880) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1071978770998050958) (lf 1099000913752653832) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724918087124272316468) (lf 97863783038988) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1140973575) (lf 810737552788455440) (lf 990893080339775544) (lf 1140973575)) (node (lf 1499191) (lf 7084360467899201519662) (lf 1499191) (lf 1499191)) (node (lf 138003407855771) (lf 12819251250) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599027) (lf 1044916484390076436) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237139) (lf 1135006073083625524) (lf 15570108504) (lf 1237139)) (node (lf 532543) (lf 9150422830154240180278) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 801715503818178568) (lf 1990819) (lf 1990819)) (node (lf 9482761497348356702400) (lf 127550328487972) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1564833) (lf 1135019264605519939) (lf 1564833) (lf 1564833)) (node (lf 57730333745221) (lf 9150512912042392404040) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930667) (lf 828737105475076104) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162419) (lf 1098969576328478758) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221568645) (lf 3178857) (lf 9002902918560800620594) (lf 13221568645)) (node (lf 1974465) (lf 1008901984511967260) (lf 1974465) (lf 1974465)) (node (lf 8929206034056095482002) (lf 14966489108) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147495) (lf 107759387836428) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143082815497) (lf 783715955829489692) (lf 115461874925636) (lf 18143082815497)) (node (lf 7010591510958326464662) (lf 1008918478394589230) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218715) (lf 1004411581708681284) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025499227619420) (lf 882786896731209748) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 101165808402580) (lf 123157785894970) (lf 1099005860212703320) (lf 101165808402580)) (node (lf 2105537) (lf 9150666024534118629430) (lf 2105537) (lf 2105537)) (node (lf 16443547845) (lf 81372987424776) (lf 16443547845) (lf 16443547845)) (node (lf 3260685) (lf 101160975794212) (lf 3260685) (lf 3260685))) (node (node (lf 10805813393) (lf 1080983768276009050) (lf 10805813393) (lf 10805813393)) (node (lf 127556839309448) (lf 1008919579919499340) (lf 127556839309448) (lf 127556839309448)) (node (lf 16175194347) (lf 9127526408) (lf 16175194347) (lf 16175194347)) (node (lf 3473723) (lf 9002839861568947552294) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355901063) (lf 3228021) (lf 1044932977333436466) (lf 13355901063)) (node (lf 102816619585683) (lf 7527136358968959959068) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 778276) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 115455969345548) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10403094675) (lf 1080953531236483100) (lf 9003056050843736145988) (lf 10403094675)) (node (lf 11511308769138242404404) (lf 7527136372163099492404) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 778331) (lf 13557555274) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 127553281785876) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627475) (lf 1080969474624847936) (lf 12550627475) (lf 12550627475)) (node (lf 11953940561512599404548) (lf 7896125303430559924288) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1908841) (lf 74774038741000) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 1044943972181000228) (lf 3490077) (lf 3490077))) (node (node (lf 10773348927598900822020) (lf 8855139796094808195088) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314768011) (lf 1080987069696573518) (lf 129207314768011) (lf 129207314768011)) (node (lf 1657395039200706664) (lf 81366276538380) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3342661) (lf 1098969576328855590) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548883) (lf 3162451) (lf 1098979471933243434) (lf 548883)) (node (lf 7046750217) (lf 1008911879311458320) (lf 7046750217) (lf 7046750217)) (node (lf 13758972100) (lf 860285394489851912) (lf 13758972100) (lf 13758972100)) (node (lf 16309182643) (lf 828753594659684364) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624369291) (lf 3383707) (lf 12348751928) (lf 13624369291)) (node (lf 11363716797751741530132) (lf 9150503880653881835548) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 51133398278219) (lf 122607492284458) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284712) (lf 6567788569145960087572) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537312403) (lf 918833285130780707) (lf 134153975529546) (lf 10537312403)) (node (lf 1581243) (lf 9150512901047276126260) (lf 1581243) (lf 1581243)) (node (lf 1892581) (lf 16375513183) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 91265370996772) (lf 8658034801) (lf 8658034801))) (node (node (lf 990879889489084564) (lf 927853684363739212) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466157489772093634) (lf 9298239982621621616704) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117020816129425608) (lf 7305712368694143107080) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162411) (lf 1044956066809085988) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3490139) (lf 828760193877082162) (lf 1089541)) (node (lf 61026049810447) (lf 9150512881256066826256) (lf 61026049810447) (lf 61026049810447)) (node (lf 63228026216531) (lf 778252) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905641320629) (lf 101160975794188) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731956875) (lf 878307490117713936) (lf 7453376426261984362564) (lf 9731956875)) (node (lf 65424767508503) (lf 7379517380278345973806) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956933029675162) (lf 122607492595762) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 7305712375291212873748) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 900827140072210486) (lf 14764834908) (lf 12282159251)) (node (lf 1581247) (lf 9150449851752004452406) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 9126903816) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 882803388063301668) (lf 3219847) (lf 3219847))) (node (node (lf 1564827) (lf 123159128334414) (lf 1564827) (lf 1564827)) (node (lf 12101532526851584983048) (lf 8855401035659521736776) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 13429788193594314408036) (lf 107761266884616) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375413) (lf 7748434242956652068902) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1543577607) (lf 3260781) (lf 115460666966066) (lf 1543577607)) (node (lf 1466419) (lf 7896017197248293535772) (lf 1466419) (lf 1466419)) (node (lf 16443400389) (lf 122605479493652) (lf 16443400389) (lf 16443400389)) (node (lf 7986667575) (lf 1044943972181000204) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971784712) (lf 864780749122306076) (lf 13154222148) (lf 1224996691971784712)) (node (lf 9076653868811560468630) (lf 1080987067549089838) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766861) (lf 14966882372) (lf 139103053766861) (lf 139103053766861)) (node (lf 16980599029) (lf 108861583835156) (lf 16980599029) (lf 16980599029))) (node (node (lf 1269787) (lf 900827140743299136) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 1008916280176607290) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 666607518889443336) (lf 7047274567) (lf 7047274567)) (node (lf 3440913) (lf 1098979471933243428) (lf 3440913) (lf 3440913))) (node (node (lf 1843361) (lf 136354475827320) (lf 1843361) (lf 1843361)) (node (lf 50033081278475) (lf 1008926176989364300) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943823) (lf 134149546344456) (lf 16040943823) (lf 16040943823)) (node (lf 3375425) (lf 882796793678037030) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1140924423) (lf 3252619) (lf 7453367412465659838520) (lf 1140924423)) (node (lf 8929043885775664726162) (lf 8855301932278463594524) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 14965997604) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528306077753) (lf 1044956066809085964) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161207443) (lf 819750800632234030) (lf 13288276038) (lf 14161207443)) (node (lf 136902151184567) (lf 8855301945472603127860) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827035) (lf 14094426194) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 990873288056700948) (lf 2105567) (lf 2105567))) (node (node (lf 14698373275) (lf 1135012670153392192) (lf 14698373275) (lf 14698373275)) (node (lf 15369609413) (lf 9150503900445091135552) (lf 15369609413) (lf 15369609413)) (node (lf 7584161893) (lf 6789149491433807593480) (lf 7584161893) (lf 7584161893)) (node (lf 3473695) (lf 945866977925742628) (lf 3473695) (lf 3473695))) (node (node (lf 3691307015) (lf 9297942718657935556624) (lf 3691307015) (lf 3691307015)) (node (lf 8634058123378647646346) (lf 1008926177660452950) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1990771) (lf 909808493555515404) (lf 1990771) (lf 1990771)) (node (lf 3293511) (lf 1098969576329019430) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3293523) (lf 720938) (lf 1204357)) (node (lf 7046897673) (lf 7527172381168909221904) (lf 7046897673) (lf 7046897673)) (node (lf 61028197556295) (lf 1004413776705437704) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528306159669) (lf 1098969576328445964) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 15944059559941) (lf 3506559) (lf 134152767569976) (lf 15944059559941)) (node (lf 134702591025331) (lf 1008923974744850460) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825607806998102042) (lf 1564714) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153058410315186360) (lf 747678907909849108) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1286293) (lf 963869287243235380) (lf 1098989367538155594) (lf 1286293)) (node (lf 2072763) (lf 1008926175378751540) (lf 2072763) (lf 2072763)) (node (lf 1876131) (lf 1099000918718709842) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 1098969576328445988) (lf 17249050865) (lf 17249050865))) (node (node (lf 221207) (lf 123158993854540) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 8043699260418551283784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 8117369107938839773192) (lf 7315742795) (lf 7315742795)) (node (lf 3309867) (lf 134148204101668) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3277149) (lf 107764085456946) (lf 4630585349)) (node (lf 16040452239) (lf 8855419019271705673744) (lf 16040452239) (lf 16040452239)) (node (lf 12470512451469747699730) (lf 134155384815628) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905641205941) (lf 1098979471933243404) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11745222795) (lf 918841536031588368) (lf 891820485607211076) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 1008908582789791790) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605901) (lf 891817741928415288) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846119099) (lf 8560090972305744085012) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659209) (lf 123157517459510) (lf 16375513196) (lf 10134659209)) (node (lf 1581121) (lf 9298059833138968330294) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 74774038544392) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 97862440861732) (lf 3293443) (lf 3293443))) (node (node (lf 1826967) (lf 981902377450422358) (lf 1826967) (lf 1826967)) (node (lf 110514274869385) (lf 9150566955237920948296) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594314358860) (lf 9002893888271801679880) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3424567) (lf 801732000385220646) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79187223900077411688054791) (lf 3408241) (lf 11946262578) (lf 79187223900077411688054791)) (node (lf 63225475784723) (lf 9297969746852769595420) (lf 63225475784723) (lf 63225475784723)) (node (lf 14832672917) (lf 14965620772) (lf 14832672917) (lf 14832672917)) (node (lf 16712130743) (lf 990902974870536204) (lf 16712130743) (lf 16712130743))) (node (node (lf 87970662170760) (lf 900827138327379996) (lf 945863681135755332) (lf 87970662170760)) (node (lf 66524279136309) (lf 7379517383576880857140) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101304989) (lf 1099000917779185732) (lf 15101304989) (lf 15101304989)) (node (lf 16980549853) (lf 891794097328144404) (lf 16980549853) (lf 16980549853))) (node (node (lf 6107144219) (lf 918841539252813888) (lf 6107144219) (lf 6107144219)) (node (lf 1630403) (lf 1008923976758116410) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 801715503818375176) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 107758045659172) (lf 3178773) (lf 3178773))) (node (node (lf 303139) (lf 1135039058432458864) (lf 303139) (lf 303139)) (node (lf 129206509478091) (lf 1117015866581385292) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040714415) (lf 1044909887320686600) (lf 16040714415) (lf 16040714415)) (node (lf 3506497) (lf 115459861659686) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9731907719) (lf 3449251) (lf 8560172056890246201400) (lf 9731907719)) (node (lf 31339638579237) (lf 7600959364060951412764) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116066455) (lf 134155384815652) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950943288) (lf 134148204101644) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7748434236364146507923) (lf 918841538044854318) (lf 945864780647383110) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 1008916279773954100) (lf 16711688377) (lf 16711688377)) (node (lf 123709958095008) (lf 1826904) (lf 123709958095008) (lf 123709958095008)) (node (lf 2056415) (lf 8560280123490093989908) (lf 2056415) (lf 2056415))) (node (node (lf 18143888187405) (lf 963880284506996808) (lf 18143888187405) (lf 18143888187405)) (node (lf 47834058006599) (lf 8855365002464456196160) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121032777) (lf 8117315064743311228936) (lf 8121032777) (lf 8121032777)) (node (lf 3195173) (lf 720932) (lf 3195173) (lf 3195173))) (node (node (lf 127005875364007) (lf 1008905282241593360) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710789) (lf 9150666042126304673878) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852679219) (lf 97859890610188) (lf 7852679219) (lf 7852679219)) (node (lf 3490121) (lf 97862440861738) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1204359) (lf 3211609) (lf 16375513130) (lf 1204359)) (node (lf 1333122668064718856) (lf 9298059812248247402512) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 131405532717255) (lf 122604674023432) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528306044981) (lf 882803388063301644) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 9887797112474236461066) (lf 109964249595939) (lf 1044936275599753272) (lf 9887797112474236461066)) (node (lf 12416622741) (lf 1117015863360159772) (lf 12416622741) (lf 12416622741)) (node (lf 138003542139083) (lf 14965997610) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615723) (lf 9002758786880050085908) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537312389) (lf 123157382455348) (lf 127557442535506) (lf 10537312389)) (node (lf 1482909) (lf 1135030263480287284) (lf 1482909) (lf 1482909)) (node (lf 1892515) (lf 134155384815724) (lf 1892515) (lf 1892515)) (node (lf 17249018049) (lf 108856349114404) (lf 17249018049) (lf 17249018049))) (node (node (lf 86441664369572614215221262) (lf 1117004868713644108) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 40136939708425) (lf 9298077857433082495048) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181262891) (lf 7305739390291907379208) (lf 7181262891) (lf 7181262891)) (node (lf 3440943) (lf 11140415526) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 9002893911361545863218) (lf 2483200005)) (node (lf 1433745) (lf 9150666003643397701648) (lf 1433745) (lf 1433745)) (node (lf 14430134419) (lf 1004410478975811604) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 945863679390810124) (lf 16443547829) (lf 16443547829))) (node (node (lf 13892968591) (lf 123158389719056) (lf 909834882774548548) (lf 13892968591)) (node (lf 101717107859607) (lf 1008916279371300910) (lf 101717107859607) (lf 101717107859607)) (node (lf 1567320846287716428) (lf 122607895248952) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 70926889558125) (lf 8560117993903508357140) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12416458901) (lf 1135007172595253302) (lf 1098993765584830546) (lf 12416458901)) (node (lf 1441222253865320480) (lf 8855401025763917086774) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852564517) (lf 6567707497755597504520) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 891813885987192868) (lf 3211529) (lf 3211529))) (node (node (lf 2214830097) (lf 123159665205334) (lf 2214830097) (lf 2214830097)) (node (lf 110514207752328) (lf 1135030264822464584) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584211023) (lf 9002902895471056437256) (lf 7584211023) (lf 7584211023)) (node (lf 3277113) (lf 101166210285606) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355786375) (lf 3506545) (lf 1044932977064869938) (lf 13355786375)) (node (lf 92487031319405306755432466) (lf 9150404801462079504412) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120960373522580) (lf 122608700391460) (lf 120960373522580) (lf 120960373522580)) (node (lf 16577781943) (lf 14764703756) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 981874339434151964) (lf 1098986069003272260) (lf 3422724115)) (node (lf 4362543157) (lf 8855256909476329340980) (lf 4362543157) (lf 4362543157)) (node (lf 14832738461) (lf 1004418178912763974) (lf 14832738461) (lf 14832738461)) (node (lf 1056879) (lf 909808495837659156) (lf 1056879) (lf 1056879))) (node (node (lf 10537361555) (lf 123158187737123) (lf 10537361555) (lf 10537361555)) (node (lf 11953940561512800755778) (lf 8855337980866691924032) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040911015) (lf 9127100424) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 1098986069003108388) (lf 3326229) (lf 3326229))) (node (node (lf 1368227) (lf 7526974222785304559632) (lf 1368227) (lf 1368227)) (node (lf 129206375243915) (lf 9298276018015710412876) (lf 129206375243915) (lf 129206375243915)) (node (lf 13577380161132323242088) (lf 990866692060708872) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195205) (lf 11140956198) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13490069641) (lf 3219847) (lf 8560181064089500958776) (lf 13490069641)) (node (lf 64324987412517) (lf 8855337961075482624028) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553853078) (lf 1004411579695415334) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955257345633878072) (lf 828743699055018004) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1243008891726479364) (lf 123156980588590) (lf 990900776921169990) (lf 1243008891726479364)) (node (lf 11585104751532957909034) (lf 7600977391653600460852) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 843877) (lf 15570108479) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 1098959680724369428) (lf 2023615) (lf 2023615))) (node (node (lf 85837127537679366701088780) (lf 123158725681224) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217821732469624815622) (lf 1008926176184057920) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915977) (lf 828737101985300488) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326245) (lf 16375513124) (lf 3326245) (lf 3326245))) (node (node (lf 1035923583015338118) (lf 9150404794865009737744) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551710733) (lf 1117024664016584816) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577896691) (lf 111055640756236) (lf 16577896691) (lf 16577896691)) (node (lf 3342667) (lf 882806686598234154) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 990893079265738794) (lf 155655)) (node (lf 7046750245) (lf 7600923328666862616592) (lf 7046750245) (lf 7046750245)) (node (lf 12249124504285601103884) (lf 105012487553032) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577880243) (lf 7248052236) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885804043) (lf 3506557) (lf 909828287046959160) (lf 2885804043)) (node (lf 64324987297813) (lf 8043699236229295472668) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549304248486510664) (lf 1044926379995160614) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 141303956283577) (lf 1044916484390027284) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537312403) (lf 819754099167117364) (lf 120959835799626) (lf 10537312403)) (node (lf 16845856923) (lf 9150503893848021368884) (lf 16845856923) (lf 16845856923)) (node (lf 942187) (lf 884831) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 891803990382395428) (lf 8658067577) (lf 8658067577))) (node (node (lf 10805813397) (lf 1135017068199903304) (lf 10805813397) (lf 10805813397)) (node (lf 127008023060679) (lf 1117015865776078912) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579048063176) (lf 1098953083654062088) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457321) (lf 127550328864804) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335443) (lf 3391835) (lf 7231952437086679138354) (lf 1335443)) (node (lf 10994736874783047434250) (lf 7896134284241535614992) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071978770998018190) (lf 122607492284428) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936101522781798452) (lf 882806686598234124) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3154255887) (lf 819744752043212816) (lf 1044936275868319800) (lf 3154255887)) (node (lf 31339772796967) (lf 7527082325669036064814) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407790235) (lf 11946156082) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599019) (lf 1098959680723828756) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237127) (lf 837769597188259894) (lf 884824) (lf 1237127)) (node (lf 516155) (lf 7379562420672666271798) (lf 516155) (lf 516155)) (node (lf 1597603) (lf 828737101985054728) (lf 1597603) (lf 1597603)) (node (lf 3162371) (lf 7248101412) (lf 3162371) (lf 3162371))) (node (node (lf 1826977) (lf 1135019269370642508) (lf 1826977) (lf 1826977)) (node (lf 48933166948361) (lf 9298086864632337252424) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727060930661) (lf 9002839845076273135624) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227955) (lf 6789203551122010554406) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221666949) (lf 3211625) (lf 7748542335944778924082) (lf 13221666949)) (node (lf 1974417) (lf 7084360458003596869660) (lf 1974417) (lf 1974417)) (node (lf 14832787653) (lf 1004418175557320724) (lf 14832787653) (lf 14832787653)) (node (lf 8121147479) (lf 909835981346619404) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035172900632860393480) (lf 810737553593761820) (lf 13154058308) (lf 10035172900632860393480)) (node (lf 9076653869361651925158) (lf 9150503890549486485550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853197) (lf 13153894463) (lf 14832853197) (lf 14832853197)) (node (lf 14020102025499227553884) (lf 8560172037099036901396) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 101165137297544) (lf 123158390063162) (lf 134148204101720) (lf 101165137297544)) (node (lf 17248559289) (lf 9298276005921082507318) (lf 17248559289) (lf 17248559289)) (node (lf 134155989721284) (lf 666607517547266056) (lf 134155989721284) (lf 134155989721284)) (node (lf 3293453) (lf 990893079265738788) (lf 3293453) (lf 3293453))) (node (node (lf 15100813469) (lf 131956429054064) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 8855365009061525962828) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 120955406614536) (lf 16175194343) (lf 16175194343)) (node (lf 3506491) (lf 107763280150566) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3277173) (lf 9003056040948131495986) (lf 13356032135)) (node (lf 133603213631667) (lf 7600923335263932383260) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106587207) (lf 1826852) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440393817) (lf 127550328864780) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12013707411) (lf 1116982328255512604) (lf 1098986069003436100) (lf 12013707411)) (node (lf 12416639157) (lf 7600923348458071916596) (lf 12416639157) (lf 12416639157)) (node (lf 778327) (lf 14966931530) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 9932996628) (lf 2105595) (lf 2105595))) (node (node (lf 14698111123) (lf 1080969471201927232) (lf 14698111123) (lf 14698111123)) (node (lf 13758963909) (lf 8043699256020504772672) (lf 13758963909) (lf 13758963909)) (node (lf 7584161895) (lf 1098953083654012936) (lf 7584161895) (lf 7584161895)) (node (lf 3522845) (lf 108858899480612) (lf 3522845) (lf 3522845))) (node (node (lf 1368103) (lf 9150287701274697891856) (lf 1368103) (lf 1368103)) (node (lf 8634058124478226456770) (lf 1117015866715603022) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194345) (lf 747678904554258444) (lf 16175194345) (lf 16175194345)) (node (lf 3162439) (lf 8560280133385698639910) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195219) (lf 13153894442) (lf 77978150488493595035746308)) (node (lf 3825508361) (lf 8855301925681393827856) (lf 3825508361) (lf 3825508361)) (node (lf 14765629642) (lf 1004400582565707784) (lf 14765629642) (lf 14765629642)) (node (lf 9224480056519836713138) (lf 882796790993436684) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 111061010333835) (lf 3408255) (lf 120958627840056) (lf 111061010333835)) (node (lf 11363716797751741415444) (lf 9298077833243826683932) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 104575551798932480008470554) (lf 105015708942378) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445854497302812360888) (lf 7231871355800711905300) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12147925139) (lf 918833290969448500) (lf 945866979670638666) (lf 12147925139)) (node (lf 1532085) (lf 9298086853637220974644) (lf 1532085) (lf 1532085)) (node (lf 1925349) (lf 16376389748) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 990883183660941348) (lf 8658034753) (lf 8658034753))) (node (node (lf 270363) (lf 927853686511222860) (lf 270363) (lf 270363)) (node (lf 7896134315035445444742) (lf 9298276011418640646208) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117024664621465800) (lf 97865662087176) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3195179) (lf 120953527566372) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3539291) (lf 8560118010396182773810) (lf 872488965)) (node (lf 11142328850567594819598) (lf 9298086833846011674640) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618214931) (lf 1826828) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549875) (lf 990893079265738764) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956871) (lf 900809545336029200) (lf 108864805060676) (lf 9731956871)) (node (lf 65424633258007) (lf 1008906383766503470) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029609626) (lf 1044940128856637490) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 7453286327881157722132) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 918834390481076278) (lf 134155183489116) (lf 14429642899)) (node (lf 1564859) (lf 7527172402059630149686) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 74772696367112) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 891810587452260388) (lf 3227907) (lf 3227907))) (node (node (lf 1826971) (lf 1080977171206242382) (lf 1826971) (lf 1826971)) (node (lf 12101532535098123534344) (lf 9298122893429356281928) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 13429734148749317144652) (lf 882780299661443080) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3424565) (lf 801731999043043366) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617319431) (lf 3342701) (lf 11946098738) (lf 2617319431)) (node (lf 32439284441139) (lf 1008905283046899740) (lf 32439284441139) (lf 32439284441139)) (node (lf 14161584277) (lf 1099000914557960212) (lf 14161584277) (lf 14161584277)) (node (lf 16712130803) (lf 108858899480588) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224996691971768328) (lf 864776894858919964) (lf 134153572876356) (lf 1224996691971768328)) (node (lf 1515577) (lf 1117015864568119342) (lf 1515577) (lf 1515577)) (node (lf 121510733389981) (lf 1004418178778546244) (lf 121510733389981) (lf 121510733389981)) (node (lf 16980599005) (lf 7748524305053594992660) (lf 16980599005) (lf 16980599005))) (node (node (lf 1946378259) (lf 918839882200645667) (lf 1946378259) (lf 1946378259)) (node (lf 614467) (lf 9150485882748046737466) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 9002677715489687502856) (lf 7449927719) (lf 7449927719)) (node (lf 3457297) (lf 891820483057057828) (lf 3457297) (lf 3457297))) (node (node (lf 15100813457) (lf 138553498820732) (lf 15100813457) (lf 15100813457)) (node (lf 99740291179273090748661770) (lf 8855419052257054507084) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 945830694444744712) (lf 16040943791) (lf 16040943791)) (node (lf 3408193) (lf 9002893904764476096550) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1140924421) (lf 3375481) (lf 107764488110136) (lf 1140924421)) (node (lf 8929061900174174208146) (lf 9150449837458353291292) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038939215052822) (lf 127556167467044) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528305946681) (lf 120953527566348) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013756563) (lf 837765199141748782) (lf 120959567364166) (lf 12013756563)) (node (lf 16711622839) (lf 9150449850652492824628) (lf 16711622839) (lf 16711622839)) (node (lf 1827031) (lf 14093639762) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 1044916484390453268) (lf 2105535) (lf 2105535))) (node (node (lf 8043618171440365453450) (lf 1135014321366990912) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13758931077) (lf 9298077853035035983936) (lf 13758931077) (lf 13758931077)) (node (lf 66528037642313) (lf 7231871349203642138632) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 111056580591652) (lf 3490079) (lf 3490079))) (node (node (lf 6912663591) (lf 7084360451406527102992) (lf 6912663591) (lf 6912663591)) (node (lf 8634058124478159274122) (lf 1080987070233444438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986913395) (lf 9932275724) (lf 7986913395) (lf 7986913395)) (node (lf 3342663) (lf 828760191729549354) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3342675) (lf 14764703786) (lf 1335429)) (node (lf 1333096278577676296) (lf 8043681215233716191248) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 43435743043599) (lf 12818907144) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727329415221) (lf 344076) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 42333143965709) (lf 3539327) (lf 945857082723811384) (lf 42333143965709)) (node (lf 12148170901) (lf 9150548916650155622428) (lf 12148170901) (lf 12148170901)) (node (lf 121510733439179) (lf 778282) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410180968632) (lf 8117315071340380995604) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12147925125) (lf 981883685752750132) (lf 990902975944425546) (lf 12147925125)) (node (lf 1581237) (lf 8855419039062914973748) (lf 1581237) (lf 1581237)) (node (lf 1925351) (lf 134155384815704) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 97859890659364) (lf 17249050849) (lf 17249050849))) (node (node (lf 221199) (lf 123158994116684) (lf 221199) (lf 221199)) (node (lf 1646665) (lf 1008918480139419720) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 8560090965708674318344) (lf 7315742763) (lf 7315742763)) (node (lf 3326251) (lf 801731996492840998) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 882803389405626418) (lf 1409392645)) (node (lf 131403384938639) (lf 1080987065535823888) (lf 131403384938639) (lf 131403384938639)) (node (lf 12470512453668770955282) (lf 105013292859412) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712114357) (lf 891820483057057804) (lf 16712114357) (lf 16712114357))) (node (node (lf 13892706443) (lf 927831143100301328) (lf 9002902928456405270596) (lf 13892706443)) (node (lf 101717107957927) (lf 7527136368864564609070) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398229021) (lf 12819300408) (lf 51133398229021) (lf 51133398229021)) (node (lf 9298289549712696230074) (lf 801722104780570644) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12416376981) (lf 123158390030390) (lf 1044950569250914386) (lf 12416376981)) (node (lf 1441187619047669792) (lf 1008918478931460150) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7315693637) (lf 1098953083653816328) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 1044932977064558628) (lf 3318163) (lf 3318163))) (node (node (lf 1564815) (lf 123159664312355) (lf 1564815) (lf 1564815)) (node (lf 128106595147913) (lf 9298140907827865796680) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 108860778528776) (lf 1957999) (lf 1957999)) (node (lf 3473719) (lf 9002812839971183280166) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9597689991) (lf 3441009) (lf 134152364916786) (lf 9597689991)) (node (lf 32439284424723) (lf 7084369465202851627036) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443482261) (lf 105015306240036) (lf 16443482261) (lf 16443482261)) (node (lf 16577880279) (lf 111057922768908) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 918823944650850332) (lf 990899676335767620) (lf 1204243)) (node (lf 4362543159) (lf 7527091336166825705524) (lf 4362543159) (lf 4362543159)) (node (lf 123709890863261) (lf 1004413780866187334) (lf 123709890863261) (lf 123709890863261)) (node (lf 1153060609606975708) (lf 9002902902068126203924) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3959644179) (lf 927847087293972544) (lf 3959644179) (lf 3959644179)) (node (lf 1663171) (lf 1117015865373425722) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 828737101985251336) (lf 15638257863) (lf 15638257863)) (node (lf 3195157) (lf 990899676335603748) (lf 3195157) (lf 3195157))) (node (node (lf 319523) (lf 1135043456478969976) (lf 319523) (lf 319523)) (node (lf 113813212455051) (lf 1135030265090900044) (lf 113813212455051) (lf 113813212455051)) (node (lf 8855513644349823500462) (lf 74774039166984) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3522881) (lf 11140792358) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13490004103) (lf 3473785) (lf 882806689282687032) (lf 13490004103)) (node (lf 31339638579221) (lf 7896107269240841109532) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951430) (lf 801731999512805414) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445950812216) (lf 747678904554389524) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1220629) (lf 927837191689322542) (lf 1044943972181147718) (lf 1220629)) (node (lf 1116998273120780468) (lf 8855337974269622157364) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1153045214564941984) (lf 14765514844) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056383) (lf 990873289130475540) (lf 2056383) (lf 2056383))) (node (node (lf 51129505521685) (lf 981894680869027912) (lf 51129505521685) (lf 51129505521685)) (node (lf 56630687948871) (lf 9150512907644345892928) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751488355205487820872) (lf 8560036922513145774088) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3227941) (lf 14764703780) (lf 3227941) (lf 3227941))) (node (node (lf 127005875298439) (lf 9150395787665754980368) (lf 127005875298439) (lf 127005875298439)) (node (lf 42336231399437) (lf 1117015867520909402) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986896947) (lf 101158828146700) (lf 7986896947) (lf 7986896947)) (node (lf 3539273) (lf 1044932977064558634) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1335431) (lf 3277145) (lf 127550328864810) (lf 1335431)) (node (lf 1333122668064702472) (lf 7896125277042280857616) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 113813078204559) (lf 1044940126038065160) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936103172250681444) (lf 11945787404) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9887797112474035109892) (lf 112161125400643) (lf 101162318233656) (lf 9887797112474035109892)) (node (lf 16443187381) (lf 1135030261869674524) (lf 16443187381) (lf 16443187381)) (node (lf 121510733373595) (lf 134155384815658) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 801722100888190996) (lf 8389615707) (lf 8389615707))) (node (node (lf 12147990677) (lf 123158390014004) (lf 14093746258) (lf 12147990677)) (node (lf 2072757) (lf 9150666023434607001652) (lf 2072757) (lf 2072757)) (node (lf 1990891) (lf 666607512983797768) (lf 1990891) (lf 1990891)) (node (lf 17248952545) (lf 111055640805412) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319067) (lf 1117004870861127756) (lf 1319067) (lf 1319067)) (node (lf 57730333745223) (lf 8043708267617806041160) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943819) (lf 101164197019656) (lf 16040943819) (lf 16040943819)) (node (lf 3457327) (lf 91265371029542) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630683653) (lf 3260771) (lf 108863597101106) (lf 4630683653)) (node (lf 1974447) (lf 9298239956233342550032) (lf 1974447) (lf 1974447)) (node (lf 16309248211) (lf 1004411578487455764) (lf 16309248211) (lf 16309248211)) (node (lf 9298276040563618513076) (lf 107758045659148) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7600842263877932630150) (lf 1080953530431176720) (lf 8117477227315245695044) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 8855337970971087274030) (lf 135802102669479) (lf 135802102669479)) (node (lf 1567303803656044572) (lf 1044940129259290680) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 68727329366109) (lf 828743702544842772) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12416360585) (lf 900827140340645946) (lf 1044956066809086040) (lf 12416360585)) (node (lf 1581241) (lf 1008926175512969270) (lf 1581241) (lf 1581241)) (node (lf 6778560549) (lf 6789068426640514777096) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 909828284765110308) (lf 3326217) (lf 3326217))) (node (node (lf 4362346525) (lf 1135024764781297750) (lf 4362346525) (lf 4362346525)) (node (lf 1044945627757707400) (lf 9150666034429723279432) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 909801897425715208) (lf 7584210991) (lf 7584210991)) (node (lf 3359035) (lf 828753596807315494) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 1098976173398622258) (lf 11208351879)) (node (lf 92487031319406406267060242) (lf 7379535384781250838556) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 134155184259220) (lf 122608834625572) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577650871) (lf 15570108428) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 123156242333724) (lf 8560280149878373056580) (lf 5570207763)) (node (lf 66524816023605) (lf 7084387492795500675124) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353181) (lf 122608834773062) (lf 16980353181) (lf 16980353181)) (node (lf 1007735) (lf 115458653700116) (lf 1007735) (lf 1007735))) (node (node (lf 10537361547) (lf 123158188548160) (lf 10537361547) (lf 10537361547)) (node (lf 11953832472922519257092) (lf 9150485886046581620800) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577781959) (lf 74772696563720) (lf 16577781959) (lf 16577781959)) (node (lf 3375389) (lf 13288128548) (lf 3375389) (lf 3375389))) (node (node (lf 1466531) (lf 7600761199080276983824) (lf 1466531) (lf 1466531)) (node (lf 129207314800843) (lf 8855401038958056620110) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657386792662171752) (lf 1044909887589253128) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3227973) (lf 134151559610406) (lf 3227973) (lf 3227973)))) (node (node (node (lf 900799099506311300) (lf 3375485) (lf 9002902921859335503928) (lf 900799099506311300)) (node (lf 64324987412501) (lf 9150485866255372320796) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798001593970114710) (lf 12819152934) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554793) (lf 882786895388770324) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1243022086335799314) (lf 123158389964846) (lf 9003056051943247773766) (lf 1243022086335799314)) (node (lf 11585104751532957909018) (lf 7896125296833490157620) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 876645) (lf 15570821224) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 91262283989028) (lf 1958079) (lf 1958079))) (node (node (lf 10478164982626875818004) (lf 1080973874818842696) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217821735768159698950) (lf 8855419045659984740416) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803301) (lf 882780298319052808) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162407) (lf 115454627168292) (lf 3162407) (lf 3162407))) (node (node (lf 1035927981061849222) (lf 9297978747454954586128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59929625468997) (lf 1135039062526099568) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846332147) (lf 294924) (lf 16846332147) (lf 16846332147)) (node (lf 3490125) (lf 909828284765110314) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p34870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb1e19882c685970cc416542cd86620b32185c32f061507fe0ee81fe83f707740fd420183ba0802134c1df04d109b60ef826c888b0d6422241f983ba07e21c9c355072511fe277847e88fb13bc23e447b89de11ea162c33105890b2619882c884e3077c138426b83be09aa137c1df04dd0e561aa839487230d541c8438d86aa0e321c7c355071d0fae1ab83ea87db0d5c1f6447789de11da23cc4ef08f112c627684b0895b13b425644ab89da12aa257c4ed095d13d627584f489e713ac27944f989d613e292bc35524ad48f617792508a4f149c91e517f89de45fa8d5c1df23554636198918c8b6b07742da52798a8218fa93bd15703fe15641e05275825249ce08a8142a4e300fc1b15213a4260d8a937c0df248549b62a0858924d7146431f478590ea1e12934c12b2482050a3dac8750f69499e8b6825aa4cb18941b192638fc621a2930c0dd2485497e3ad8868a4bb017c92a81fc8d1f15842ac868ea4b707340a4525980b6019c1e042378e0608dc0dc525780ce158c1ca5255817202d4015436386960d8a929c51b004207f2928c3310caa04a416444f789a613da1c3c12b070d493e0df815302fd49360b580ad03711d9e3ec8766a49715642c645c58b8e17142945249866204a4162487390ea21ca923c5590b11491637486f10dad490e1a5803f0202484c1b1438789de196c1c3847ca48313bc8ab92350cb611f291fc1cd028948f628d802103fd48ee27581cd0e2e13da91cc5970106142c11388430f2f1f2c3cb5237a46648d602d81fea46715842ae870284b7076c12d51b38e2a46ca918c129059545960ee855903f51e668b28798a45f029c117522d8e0e186c362522b8106165c04c90f7a4523952858c1d90106088a737c5d30b9e14a272bc467090939560ec8083045113ee38f84fa9c83390486c83a3216139061d4839d21ed38e671c8e551c820fd47374e559c7239541f98e449cab0fe471cce571caa0ffc71c5229a2c61d02913c6f10dce1a52912c7090d894386095847a87f70fec1fb90e0a44700ec1b25221833e06a40a1521f83b2022411443658a6e0d92394c4030a6e165c1a581d9010600ec39447e3906e1f8a90ec19f0352052290dc0df007a0a1c8c09219a2f204023adc8370eb5485e2f485e70e0548560ef812701d607fc28c826ca4271f943aec7cb0eb948461ff84011a69483e28b85190d6d483628785110d6d455e2b19156a4171c2434f85a9096a1b1c2f0888111062152904c70b0675481e29c859703b2020c8ce8227240b458c3b952038bea0374080825b24031e943aa51ffa38e1c4c38151f98e4647e28fec6830d161c0a8fdc089044d1e9643d87a4a3f313ac0e884faa3ef07248fac0b301a947ce8f9820f04123c128f9cfb9040a3cea8f8c14b219a14ec89a414b8a6a14dc8674147828e06840a551ef81e61112159c329056547b601a8360a3d70d5403080bd072947a60ec81db1fe5479e15b9156a3cb431c2018e5aa3c71f348f0c88d0f31477e0d281b701a91d864418760a3bb072c8edc12b029146ee32491baa3b3178c8ebd1651001471e35386a50a5107f60ee81fca2af07748ab50b9a3aa43348e390b8a3ab47541fb83f51cc1475688584031ca1474e2d083eb07ce00943568528a3a308147bd51cf8a8218c42c451cd8a821a242c451cb832e032a8e4c1550925471e1fe83f51c7547162df85e2a38716fc0f4822e884b13c405e8424a3831ab421f84aca37f46fc86684011cc146fe1ff84051c7546f672e912d080643228ddc32903d216fc117819b056946e609481cb05d605228dbc6a302b60bfa8dac32f0d6646ce2e28702a36313ac26a84f6a35f13b419786b50e0546b60238370a3571834079826ca343142c8d085b2a3531544029837c8e7b1dd443e873c8d2f1aac38146938d2e1ba434951a78e2a1b5a8d2c84b0eed468e35f84050b650d761a5835ca343212443d883aa33f1afc313519d83aa00e40f2519b8b2a16ba8ccc34b06c9465e2cb85aea32b070c0a2519386c246462d9918b8fbe212e436884a8f1b462c3c6518f909216ba399c73310ce189a394c2290f1a1ca43ed8364a31b197c09982c8a31721ec3ed518982f2027a8c3c13b026a06e28c2c53b007e0d928c1c60b0d6a09ba8c0c53d050e07928bfc65f026611ea8bec3510be6037c21b517b820645e63bc875990a21d623b5c19d104e220c3b551778cfe1a1438151758d5212b28b9c4eb09f516d62ac82bd00c607fa2d8c5b509fe16c28b8c13d22df04dc0dc40e381ca038c0dc516d8f4a21ec43144258baa10928b5c4f10baa10a28a9c1df0536454a8b4c4f108491fb641b87eca2bf457c3c651678dca178c4459165911a214a3fcc87b0ff11f9e39487e69e3f165c2ca8f1ea2c721ec3c64847825606e2409c73310251cb639688468fd31cb43f451618e6e1e528afc87b10911fee38485e28f1f00cc0178dfe8e6f1cdc3fd47818f0221f43c7477f90f61dfa3d3c7a70f2321b43c8474f90b61d3a8aec131025a00aa8adc127024a00aa8acc0a70199455e03381fe867b0c9419e51558526039c1364b2d85ba0b841698b2ca2a7039c301826ca0db454c843840320d9454e1fe83f720ed45461cd83a9074a36e28a7c05f00c606e21afc34b06bd45368a6914f005e00cc6f2514fa29a34e401c8d1ea29b00c401b803d1a41) (ReplayFast.packedGroup 6 0x70c08a8144a6570dcc20d53298b664c9e3a4884ea64b0f244008418a647195c381532187924c7e2e18418a63b181c38147378e6e1db298dc03b013d4c660e884f6a62f1c9c3b981e489ef1c5c27b531582a60602989c0a701954c4637c8238a61f054c3508300a61b1c7c27c484789de211a985c70b26130cf4363930790ce1f3a982c36707894c0e08a8146a60310e487049218e22248297fc19725dd4bf63be87e4a5f747843a544938d460f2424952f9a2ba0b2a97bc6b50961053e0a7817ea5eb10e425852f382520b2295ac5bd25694bc6054841b0746178a977c33d257e032a490d2c9255a1782412c5a90e1212ec0aa869f07921b1c49084928ebf20943af52ed8ece2222975c15b0d460c023b1c1810ec6032a58dc62f0dad142e2858b1aa5d3056c24952b7a56e050a973c36708194b960d181b102854b8e02d81fca5c31d943dc51cba396060296fc5cb0bd54a262ac81fc963f1c2c19e44d9838e136427c4b0d839a13da285c50b15f31c7c942450b8a162c6a577c5bd0831294e03880cc93ef158c1c9450b8a1627dc26bc4d7038e13d24fbcb1f25121c8c577850b0dd61c1452981bf25921f443ea87d30fe61d4442c84d125ba27dc9578af90ae601c42f180cd0b7a028c2098b0d06b6109c1b983aca5bb13440e784f4a5b7055425c8b238d3e124a285c50b16352c1e1098dca8a172c7c9448705160e1c5c391850b1247071c26a84f492431fd4443450b95de2c8c2d489231242294c25d92c90f9e1f4c43388590d961b1c370869d0d36142c2ee52d9815216f406682130bc54b5e25992aea5ab136c95751f780fa47da969c53924fa46942d952d187ae023a967c3d308494b3626884f8a5970f4c0b686b5095d179626884f28bbf179436e85dea59306fc963c71106794b1636386e10bc14b0e0e79172a583033495fc7510fa94af61e38410a5771d5408052b9828e4ade09482f6a56b02a420c52b38a821632958c8590bc54abe1b38412a55b1f5c42f52ab8e4e1f6a954c4b309e54a9e0e784f8a54b058c951c1c3022a0632950c1c709f14a7e93b807ea53b16f42f1529b90021d2a94cc5c3045d4a5e2ac92348f171e2c42f5295819a49342f152938302033c3b1c74f0ec54a4640987e0a51f0c34137528d8d3e1242945c009013d4a269428b1aa50f06c40a45285839a45ca941c7e30ed94a063cb876ea4ef015c02c81b8a4eb0474086802aa4e71cd43b65269833a210292ec0cb0bc249363a9885ea483172421352398a764992285c52f0c4a159c428850aa46f12cc2315231838649ca917c1630319488e0e19274a43717242f55215870211f2904c69f10b5480e05480cca3f703cc306826ea3db219c36551d38d8a14d43634237866608da8e4c1d92471464e1a59192a37f077493b51bd83ba49a28ddc331246146ce0ee9236a347076c901519f85b646ea8c0c1dd24b945660ee9240912f00c408048958a6a467a449c535234522468df91bc89ef13ac27b488f89da49321fdc3fd07f52236201922291171a9c8d94883865648ba440c129242921f6192920890f7075490d436586960d9243ac34b23d921b62ce91fa90b713948e44839807a460241bc35723a508960ec822484530764114422783b2089a416c1c122b10df61a6837c856b0ca415a41f183ae07c2117c32b045d0f3e1a783ce85630ca415842fd864e0bf2111c1d9044507960ea81e484bf076c12f425d83b6097219dc32506750ce61928338866f0c9419b436186960d823ecc03f06bd10d61a8843486f70d341bd437f869a0dfa218c351086110ce1a88432891f1394247449389ca124a20cc4e908311cee3ec873a8faf1f643eb47c98fb21f223ddc7d90f751e8e3ec87a28f171f643c547538fb21d4a0cec83903391d9641c87648fff20e43ff4809907220223fac83910591d4641c87508f9720e43fa400f8f96003a3bec7cb0ef91d263e587488e7f1f2c39f47ab8f961eaa39ac8370e69208641b88208e8f20dc3a34815906e205202ac85b00a9216642d8858900f216c403479f90b61e7a3c3c85b0f0d1ebe43a87ae8fe721d43f9486791062202413c883104d1f0644187c0907b223441e4739911a1ce2412c88d1049206644688189003223440047bf911a1efa3d8c88d0f6121464288866906b214441a481f90a2207a3dec8510f7920ce43688328e8721b43a1481d90fa20723b8c87b0ee11c9e43d8726901b21ec40646e591261b92430c8970dc9210e44786e490832254372483f91221b9241ec88b0dc917ee43085fa8a1720fc285483b907a142a3b8c83b0a151dbe421850a8edb2104285419d8ede06723b4c76d03391cee3b8819c8e731da40ce40558e760152007c739001d1cd639a800e8e631cc4007472f8e5e003a395c72b001d1c9e393800ea4ff104c1f642ff864e0bfa180c32706011256272849489231394248446f89ce11ba20dc4e908350f461a783d0886f0d4421b517589da45d227dc4eb09f548d60ee9234a1c313bc87051e78ac6479a90fc59d243d47be30691eea30b0d2c8c2527d8a72467293dc1c72361460e0ef9182a36f0c9c8db51a9869a46a28d6c3532359470627691c084730ccc11c442989e210a21b8c35306e112a627684a887df0d5c1f743e986ae0fa21f3c35707cd45560ef9154884713c4211442189e21082213c4f1084d)) (q (ReplayFast.packedGroup 6 0x9b418554d3a9a6319aa6fc5a50aed537617c826ea9b71afc30f54d985f21ca29acd35906c1535e1a5942523162232a69d4d3188953563f287492875534e68182130422306409f8cb8a9a30cfc12554bf81c209723eed4bf0fb9533e22b8c44a99b0ea443a54cb98a2495c62f535da6ba0d8266bc4eb09da2fda60acc15296a335a39dc73b083153264048418a98f13bc2788c8524ae337aa62c4ef09e2322c92b8ce2a92713bc2769492a987039c137519d8a664672a60c48d086d52fe39685768537180c073829b04dd52f6a02935d06c952ee029855106f552e64098730a96f2f5c26f8a88a96b13bc27894b48e671ccc3f054b580ba0ed41c754b38a3209b2a58c51f088951d6a3a87e4a95f1ca4a56c2f9064552ae301826ea9534c1c36154a789de13b48f754a589de13b4278838d071e145c00d83eea94703742fa853d007a5286080925f0c4d527e40e87dca93b037c2f99272a9371c442de81c129334ac419d54978e220ce2958d2b10fa5525698386c4a92703a422251ef86b247ba9a2c05d071d4bfe25d8097037a1c2497f9344a6131c2c34f9308a8a714dca29549184fe46da4fbc06713ed1a5e38a8696a40303742fa827f0202480412e52a78e364a9aa0dc52f2835523e2ac947aa91b1f0417f47a784ba1e9ca014d3d9a7a09f413f8d389a7b34f41438d54a9170be4a0154898aae0e42a43c7590e891ea640a87a8a90b1c6434694838df217aaa40c61f0b5215daa3fc08507fa026a1e7c0850b2a0f3aa3ec54d074601441bd547b856e07fa1e7c3fd079d51e615b826ca8ef205ca3ac75d0201486690c927ca8e70e64a38c40306c14e8632f93a0a8df0e341ca805d078951b601c80331a5151ae1d28cfea8d314fc02081e4a8cf096ca32c7a50ee5518e0df9344886f03842fc8436a8c30fd42ca85b2a8bf1f5c43c545d90a221323d5c25d0f561dbaa2dc70f067551662468436a8af1c9c3aa54558a3214442c65453a332462c2d7545186c64a4421a544f8c060a64135544d865e0cc414b937aa897091c2c5525d8b524972a12c597112546968d285aea3bf0ccc196824a98ff31fca1293db0dfe1bbc199832d23be50662f5824a98d31e543a3940498af037406f8c57283231a2a24c5f30cc61892a23c78d06c151168b18228a887038439354418a3e18faa1fc03b06c24d74a02543d84d609a428c801d040150ee041809aa873165c3b85425a84a31faa1bc0dd04fe50cca1ad25f112d50ce297827f285950c621a942f90261faaa16c5f5283550ae40a877aa8531cd43bd54278dee06b4226845309595096198833322c9508e8cc93e70fc950869a0817ea83f01741c94089811216741e8409f810a027aa0ec34d00a21cd2a0dc66b0c4950661978331282f03cc3068270a82b0ee4a09c04506e1504642585aca81f500404d47698f3e1da235ec6bd24d1502e2fa80dd2816096c3d4940d8eb60402a05c2db2813040492f8624a80f180c13554058106027aa01c5971ca950063a18776a7ff0e9c1b153fd80824e929fdc55707254fe62fc80e108694fde4288778a7eb1ae40b88322a7e74f8c17b53f182021d643bc81e4a7df17d431253ed8a7a17d49f5c62527d321ac9f3c77d03c94f960d981a502854f8e37786fd0d194f863188322a7bf0bcc9eec11b02894f6e198833327b3016c0fc53d7864e1a8441e53d58e224bbe0e092eea63b182c98e53d38d421b1a9e8ceb9212a0a1c7a053cf812e06f40c053cd8c5e18e473753cb839a04ac27c86e908f919ce32384810ce54f263759172a6d715949b583c0a63f02ac98f53c78256050a9e2c08b08194f0e2b283bea78305b435a84aca77f1c4c3188690a77b1c6c34853bb815a02bc01553b989aa4ede38d92a0a76b057c0ae93b380f201d401553b1a57e0cea9d7c1530d420bfa998c1d126614eb632e82cca7571c6c8b953a98c9a048c15a53a78f6a1f0a9d2c53f06c509868ae802b04c20b229d1c57125394e86099847ea22f191c33b50bf9c720fec85f8403222d4e7e07880ed03714e7622084e0a7374bcc094829702894e66197816103714d2605d85c926914e5e2ea80bd084d4e56931861ea5a302dc968536f82464dba9c9c30127231f043e7538f8d464ba22c8c3d30815163e2c7850d0b21472e0de87510eca472a9c6c1230c9a06743dc82b2a717042c08c802aa71310e423d53878d3e1b1a9b2d36502fd4e160f3824d05994e0e162865904dd4e060ae810d03194dfe12791b6a6fb093c17f537582464dd29bdc0e704d14de6099847ca6ef04ac23e537589ce0c9c326824f26e70acc9b8c7bb10c14dbe32682b28e771cec405536d82ce06e29b5c06b01994da694d80cca6cf4bb40c052cb898e4b2a9b2c7650f8d4d8e3fa87c6a6c30a0c7bb4737883610642a6873707a14d7e04d935d8e921f929adc7350f29053e07c814ea6b31cb43ee530d838e4c329abc04324ee00aa9aac55f07254d4e0e784faa6a31c7c279534f87a613d4279819f0dce12ba9a6c7f502aa1a7c0ce846b09214b360e8872325994d2e0948144a6930e1421353479b9235741038d70a363071c38f91b0a68b0cf49a1c18126831d943ea533f8152032a99ec4db08254cee97e836289b31c5c26c5339878e109299bc15d02be00aa99ac1b9058208e2999c82710054cc639184f8a65f15cc0389294a65b) (q (ReplayFast.packedGroup 6 0x4bb2aedc4b916cd576613d9064a8df51bc1dd55d78aa6162aaeac1bf0675570617395c0aba7146428f85d6a5db05fc976922caba34f5c3e655cf85920b1c09881fcab9b10ec23d55cb86ce118aae4c1dd03be0b1aae3c5530b114d969d7815326c94d3e2e8934eab8b14a41ac835508ed570e0ef83590c1a14a2ae0c26325e556fe13f8f34ab7b1a8c0ad8490ab773d941ce8f588db71834230467d8876438233cc67d0db619e2adcc43b08ed56de43d911cab6b4494863839b21d956ce2499333264156c634f81550d8a4bb40bf55af89ba104aad6c7b5056556ae848907b073641baad4c1330599568e09f83c49df71bac37c868c9d5b3bec75695a31f2555be76b8f7d1d0609fc7984d3d9a7a55baad3c271054556966968e5f075238eaad1c27f050e3cda9b8c3290c9a4dc49d455a1833e12b2a92d5251ef1567e26984629da33b14768839b1ddd5496a928f5290e3219c4384ead9df63a1a740cead1d0145463da82b49c8339048a84f4f87520e8c7a7559d9aba3d4c1d48f78a3db01048cc506da3da1f3a714d06d1c66389c1fa8e28a8530374a14559b82660b2aaccd1632a795046a088776ab2f068423e5595a0de367c1ce907aab270a1c7ef5591874243c2ac7ce8d04fa3a72ac6ceef04f64172ab4c0ef2ad1562e0df887cab13450c733840321b1561e41387ce9b7713749514d4f9a9e375c6dd83991b65353e6a790b50742436a6a7c39d074e43e269ecd3d1a9e09ec6cc4e2584fa3892ac2c2872845560e331858eab0355cc03385d52a5155fe2598412aafb018c0ff557b85ea163a7b4c27f1cf13a067b48e8104fe3cbaabcd1fb05993dc67ad8e0707ee3dc2266c4cd0dad55de7ba8f53074e3572abac16d061555ce03381fcaac3018cab0557187fe37e2ab7cd3d1acd55b619d945f0cf545466ea91511b5d55ae6de8de1073636d2ab4c30304dd19de383861b0ced559e7be82791e61555679d95551aad559613f8f00aac7462c1b25561857a07faaafc3991ebd555eaab955f1ab20e646ad555f87420e9c7a7555d87fa1062aadc13908f955666b3839d1ed1555e6af8f55073a3d8aaaac39d1e79554e0188d58aaa354f43c6888caa9f039c13640a1a73e111204ec0a100060272aa6d283230952261db805d29113d4643988569bfb37f47a883fd1bf137f620183f51bf9552e7a984031bfd5526075826caa8f01741c8425d8bea037412e554581ba5422a90c15d01e9486601c9218a8170a14a05538d89ce4e328c9c5372325478e0e091e289fb010427e54db8a6a536aa39c03b28e54e6e173939aa3674f6c8d951a384fe468aa8fd5212a3d546e077951aa8b314c4a2c526784fe499a34bc32f0d2d518629b9460a64302ac990449382b6124a989c1c12625470e19591c2aa7f14fca9f546d808251b2aa1c4d109e92c7e0df8b1eaa8307348ed488d86962232436c1d910d920e60ea8838aa7f01041b054cd8a625332a11c53f284554f6041953b8b2e089a9ffc53b27fd54e624b83eca6f3197c9bc55378aa6155438154158a865052a9ac649056554ce0b184acaa631be4379860f0b8954be032838eaa5b06a40d0818caa57167c1f755298ab60e42a93c0610371478e19b91e3110536a66d495272a420e8c8655527aa3e36b26d4d5272a3e36a2a93d521215d54961cd8f5ea0cf36046968dcb240e357276bced7208b09ec14390569daf3ba413e8eb09d5b3ab413e827b1dad3ab6756828720893bee77d9067050e3ad277dc27d04f63beaa91d0b704fa40caa90c3a9073a43c2a8fcdc9073636daa8ecc7f040e080c65f551b835e06b4a8cd31d04dd20ce27880b3037120464198810aa2f2b3c0538a38aa2b093c14652f18b7a02a43ea87d30ea2202442c92f101994d3e2e685288987130c9a75513815216f420d5511811a127c1f654238082508aa87c6eb0de61b5aa86c7130d194db60e4888f276613b49b6550b8c6e1a4a98ac1bf262954262fa825aaa0f0a1c13f8c58a8b30e6c9384cbb99ea32eca2c94fd88a633eaa2cd4eb073e32ec27584ef034e06bc27684b328b2119ca7e8459031a541c5e584b717d9541e27584ef152953f623384eb09de0d9c5d55459997611346784d1181be516265ec46727f132ee2b294d3199a53aca718c81197a3444a53860329fa035c06f8c6b042232ec15b94ff852a09b2a7ed4a70a6200fc1b187e1103e03dc64094eb248609cca7e8e5719e153f60da81a72a0d3446a758ccd29c614c4688924318ce09ec6544d1181ae53fca824cbd999a14c4a7594e3197a32b406e924304f631b265ecc8129fa016c66694eb29c614c401f83630fb6458c27684f1294e180c6888c6d01be07549218273050232f415b947b03f209b428b822b00460fbc64e886d19d1541e33194f30289541606f80dd1955540e06e827b248554061758144a9ff13bc27686018c021112a7ec0f729f7069c0da8142a9f3180c31f54f788921a32a7ac4b9152929de2338a76a4cf03742fa9267286548160ea8839240a21b2a79c2b729e30cfc17b47ed8fda1deaa65c4ef09e2532aa77c2b705ed45e68bc94e8a9d753ac66d54ed89ba0632a75c4ef09e2495c640526581be04022b5c44508c113f627e85050ad615a493254e9807a0402a73c4ef09e2304c92b8c0aa9cb081c1098c0aa9c70e7c1cd8cd0a87307642969438a9c3) (ReplayFast.packedGroup 6 0x163ab75c2ef23755ba6329868cadcf0e0490a81b1084d5b969d880ccadc715f42c191c6adc31c4c36b56df87024e5ab6ec5710e1a029c8e2879923855b6e37185e2adb3379413f8df49ed33da478b56d7804a0fb2b6ad02d214209f47a256d38ca611f29bac2d126e952f620194bcada31c6c27956cf8b7e029c99756cd8abe1c0ab0bd221031943ee86e90fb1bb141feb0b907e82230444083833324aa06e40af9274ad97077411c56c9802e007c03f4601a6220b321c7c4630c021172030c061071d5b1e2df9634ad8b070419e56c3a8025012b60c1c10e224bc419e56358e1a58d2b56c5c3263e5ab411756bf8b7a43fab5ec57129355aee03f805700ba109ab5cc38d2d6f0e4c03091688f67017403f467985c619e20c8c5a107cd063e0c8818f0f6542fe3e887cd0f6a1efc85f82b2ad6b1b9c3788690ad6715ec2c091c6aaf3078c8d0413382664de48bf95732af15ac6318950cad5f15fc2bc91c6ad5b20243d041059976340a07fc1cd27550016082800501fd5aae2ab83b70b155aa60cb8418ad4f29acb52cb8909722df2b51c5730bbd5a8683783a5212151ce29b9472aca714fcb2955cd8cae5732affc70d2bfd56e632b95b8a7ff00d49ff55c18e364b0aacdc6592b8119f632b867cab03197cacd55738ac655ca9a6c4e526991cee274873a8f57076c3d5540d81be503299ac33326692cceac08b3316d9560616b82e316712cce16d8b28964f2ccc16d82e3164d15762ae9580ad3f046c2314fbfa13a3d141038fbe96672ccc16b8b5ead3b15c42ba8bb8ad375a6c108820b1e195a6e7c382031fc55a668488fbd040e3d02b4bd0931c56100c8375695a3160d72a6ad4d506c15a4e7ed82031ef15a4610582111e1d428e7e282071e993f067e090a3040e3d1ab47c5530a86162a994c03926515a3610e968b8f0a1f42b44c2071cbd5776aee917ead0f5a1c857839f219554a602e9528ad0f0e641d290f0ad0b396c88283f7218d5a0e7ba8fd7040e4492b40c38126f110762ad841d2a8d59fe02d964eacfb06a4256567b811a128c0b756799cfe3a3c1038ec69ce7385470482071ce559de01f80411d0507c602981f0aceb3d4cb39cfc7040e432a8fac1cf23e959c616b82e31681595e5bd8481170d35866b09657042608147f3566f8156470ab36c55d03f54a062ce928110d935d66ba960aacd716542cb8ffeacd3046c0a34d799af23d2cb348d649af359acb3482031af159ae6d282051f8559a610782091e25599e6ea8d73040e357ab32c4032325595606e92189b07481c6c151d19fba47446e55633ac663fa47c882051bbd58ceb198d65040e35e2b19c2132ca943fe6ba92c69bb70ea41ce90fe9aeb4ab4b194d619aea35841038ddaacc738141028e12acc3083c1028fc4acbf082478a565d80a649cab2dcd23040e34cab2cce05041a37cab2bcf8d041a3c3a99dd4690a7e010499d56559e2608347c852fda8d24bf4a9f514b870a0ef23c9c8510f251cf601980730e7a07926bbc533229535b6b228d6d1ac635441058d569adb35b410882031aed35b66b68da2aca714dc2988f90aca314cc29c853f21c5593e2ae81fcac9b157411981fc9adb081c6b64d918be617d46c8564b8bea189a6b4cd85040e35a233cc5710cf159266e282131ee9591e6e28f75040a3f5ab21cd712c855916b22821504123f6ab22d091041a3ef26b8d6451ae23572b22c209041e3c22b21cfbd1e8208146cf563fa1223ef41068d9ea68f58fc9a34d71840635c25ecc5750ae62f62b20d641041a084c77f56419e4a08147d0563fac7e08341098f08ac7f3de41028fdaac7b456c0a4563b807a3502994c59701064ca404d563980a2013c7e852b18e224ac4964563782a6518a33cc70f0cf20ceab1ac56f0bc558ce38885e0ac631c442ee562fa55a4b1ab16c1a10362035254bca5d26de2a5ab15c35506a60ef2b14c0f308c1589e34f815509721242b12d38909c14f260e693c8a0db41b4aea4879ac4a21e29e7c15309664f3c26d8b68ac4b1f5caea55c58cfa5712b11c1a90362023c8ad47b38f6654d23e4c3270c920b5412788610f761f24b10d535217f065417f4e3989921b5a1fdce39217e0fec20284012185124eac38492a99353243ea506d897641b233cd45f0cf1523613383229087093c42187c18f824eba3d9d48d0f65587e2609330a0c31c3c83055dbabb62dba88bd45f222d5876848866b2129586e8469619a25219b489256179b4e0e7483c5615a19e43cc1ce8dccab4f0c3cad35597ab2e45ca87dc39d21f515ae263856aac2703a422d5611a3f60a6c22e560f8b2e464a131c2630c1d52fe2fa94be96371bcc3758b1aa0c31c1c5c44ef59dea3e3413d9060ac1b429c718840320e9582e388833aac1352ac8fd8460ac0f093c59b56058ab60e52b01ce8904fe3ce2b00c60304d957fe3878b84abfb09f475b556d8e1e55b259ec6470c922cf2ac6d58d1f0d57ee6e290c7073a43b2afccdc5218e0ea489255f78ab60e322ebc50d0bad57d676c8ee707ea3b0aaefc6032bbd57ce9b7824f169157beaf789ccabe31c3c3888bbeabdf26f4240897c8baf143c2eb55ed897612e45e655eb8c72543aaf4c30b0645579e2cf83eaabcb03bc1818268abc7093c9b7555baa8e556aaf0c35906a6116aaefd5c308c1577609995c305994bb634f84b902aa)))) (q (q (ReplayFast.packedGroup 6 0x253647184b91385216e577933310b522b611f88ac91c30d541ac88d1825611e2456c42912b225a42de88ad01520d4c1aa88e12f0225bc384978312c65e1446880cd265e1d444a6885d2786178a468c1bd09ae2342bc2c96912de1c241a9835712aa16a46d98dc10bc20fdc42e875101915e0e47088ad00e258ac4a65781961a258a470c0210032238403f55e18c625782470d78106a60d5447083ba88531754214578181fe258a214c35506ae02f4214516b817a45aab26d4ab23f603bc8ba413185da195419882c9058e06d4098964d0e051a3e32a82c70d1e573ab8dc5852e353dc6177934a9bfb37f47b8522f838648babbfd42320dd5df6b8591fb24795dee17592489a3305a40474c339a32100c6195779a5ea1382bbbc08d07dd3b2e2af8653283d392e7258ecaabbb197caee4ef39de63a1413e8eb2aeeb19549df5773884a2112bb8d7650cd65002a20c50f28815dbea4080f322fd5db60979750aed71be4375869487c702dc1f15651aca2594c7ad852d1eb119b67c3866d1f1554d638e95348223070c0888144aed30ccc05a808d03715d9e21e8460aecb4d7c72f57638caa0b32bb0c49709c15d7e270849708c15d767a4866b1e990f8e1f1916889ff00ec041809b0e821d248b187e5044e13fc1b057558b925812ba8c65308f52b4e16d8ad2a5ef1c4c97b55a993ee4e5aa6fc1292af9484e9098004a903197cad44ecb9d963d72634cc6928054e9e359830a90df093c9bf93a726dd211643792568a13100c28490349077006c009807e902f168424e83ec901f15fcb78473f893a0642005c4670a9a0d3433585f30e7e002c003837d0fd61f9c3f48851108a20eca6f861e8a131014284905108aa3ac23f7c44720991cfe2f9854d0a6a119c3358435101e20343968863290114262029755088e4142039c0df06a200dc02883a108ce205c284850506fa1fbc3ae873f001e03f40488072902f037c01b805108ce10d4ba88816aeab1014828975520995d6e1a8805108ce5d66007881708691cf614388390e7a1dec04b97578eb60012baac45301be03dc798956f24315d4e1439218aea31d7439f80fd012e01caba7c1b1034601ec08c8142add71954b7552bfa57e0322ba6c61b0d954c8e2779322ae974c74138525d8e124972a04c4632a7211820c9c5f301be5022074c23103f9033e02180e8819303240c980ceadb71c343e887d310e62164b6d867a8d8318642d386c0acbb1c2c0aa84b928c54f5605493d4a6d302a49b49512a7274b240a99392ac434bec066553585da195434a551b8a2e147c13795cea803500473154878ae2087212dc0e104b55006867840322694d7e8658403226140f637c967f05953b2e725903d04f63b2a993c4031ef546c601c81e52802026285fd127220a0ff472d49678a2e143c2c448e18a36144c2c448cf8a3a14542c4486fa2fe455a40ed3792ae656023e4c2df0c360a323d8c65505911eb62a18557076616323abc32f06620a4c134467782520cc438191bb059a0b9c184951a8bf7165c2d9454ba64e501217ec1d901061c9a0ccd487020106560eb965c831f13bc27883b32e89059ea49845a82b34d7c43a415782ce03d202ac2d5049e192435087070c3642fc3d8818f0f5a21bc43f887d2a2a0a2c33b86750d8a1b0c01e81d50a5a12ccb1087c3275e0bfc17e8197032a06640ab81590b2e54d43e487b70f76176c2a585750426081c07e87550eae207424188cf0ee21c9c2fd846700a9233e46788e106322582467d331119e46c44b356218c361a84383824f05aa1ec4324886f0cea1eb414587b5040e0ac20c7c2d5049e063a3d8c7b10f7e5882ba4c6c30dc21772319c6330c5614a2ba3c3330ba61c0a692cd251a6e09f469042a185420a7c0a257458aae0e32b96c16b2e595d0e09597418386050a9b3d3670d895cfe26895baae7b0914191573b91121f5c19e57398aae507ab9bc65324295cd62a085eaae67517c33a57319092465ab73c6eb0dd25b9ab97c2f504955cb60b3802aae570bcc0a357298e321c0cb6486acae4f1724aeb5341a6820ceab6bd6d70a512c3638b8b0ca5ef1724b5787028d6305b497b46ad8d5a1ac429457258b9245a2b91c0b3084d5c862aa86570a515c7e2e4971d8e3217aab8dc7192dd15c6638d96e8ae2f1304add5715808a0ed43d9518f8b2e0892408c595231d10c627284e70be612f44088430897b139425e571389ca139c2f9971306c912f635f84bcae274a442185711903e1faab87c045077201fab86c4e509ce037c21940e981d200aab85c65321c15c26139933a84b717e412d43d18b2a0f42b56c0ab2d594a060ec9280ae0f0cc432a8702ae0b1c44b6756ff80ce5c1aaddc1cd09e9453e2bf85790a513aae8a782009c975bfc143827d1d551d7e3af817e9c7f38fc725839b1ccd3d3eb828f4f2b755c1e2b18390ae0b358c6ac839b1ab55c0e32d847cae030d6421e9254adff39fc13f8f2cadfb145c287858cadf74c7413553eb8a7a4faab7ccd931b1a0e646c5538d849e4e32b7bc6090c0a1c0a23fc6570e06182423f56f58ab207fa438c87124595bce2ff85fd0e05445e0e0870f222e0cea529c5850bd504760e08a52821b043408e9254a53302ac94c47618ec21f3c19b56f18ca2193c29445e18b7a1782b72c1c12dc95bbe0e080a90e2216f494a56ed85e6) (ReplayFast.packedGroup 6 0x9bc34c923d126e1934421451388da0d54b68899b13a21c24214899311c60d641a9845b0c2222b448984e7129a270c0aa869f244a221c43f87f512aa20f21aac35508da0d4c1ac811b08b90d561aa8513123d0d564cf846d06a60d6422e851305c257bc489835306aa0ef409f898e933f144c4e6499b88da57824cbc24f0246193417f82d32b5a1f0a489c9bd0a270d64236835308ba046c22d85230a26244a4c9c46d06a60d6408a845c9323115c348498f86aa0d6483d8467211525c6177977492df06a40a248ff89120d7ea4f835e91eb15c48b348d98e165b921a4c35306b20d22236c99112e211b2456c325065622b447f48b58e22178a214c5bd0b7e26b421488fe88db399c4cb89911cce25c447a84d3132225bc7338af912e2269c6e788b513365e0c38484c113261a7c4c784e70966135446c81bd02aa4d34236498f8152029c4c7497186a60d541ac89711c8e374c1fe8eb31c7925c61aa83591ca63a8c1fb8e6508ce393a4b7c99112de25c424084d101fe267a4b8c4d112e13ace2338e369ba70d4c1aa835706b2374a723c40307ea391a729c35306aa0d6486a8467216923d6192832b115a23d2723c35506ae0d6472384671ca5264647089bd09a225bc4c84ea386aa0d5c1ac910f08ce43a21a4c6370691399e1a983570819374e85d84672159373e03e962a8e775084b62448f864a4d343ea8b1e88d70f2419593210b8602ac401873b104e11ac2474dbf879248226dcc6550d2136be0df815502fd368634f870b0d89262e04283f7007214fc2ce9199288a1f6a458d391275d146e0d7870289ff1954163434982361182010d1632e61006627f835306aa56d427f839706920084289851b003222c24c1c1d50072021498b48b1a89601fa27fc4ff06a60d5cb424527848a1daa27fcf750a4e22c44cb84ff0a46144c1a983591306117426980ff0c7d260e291851308ae244e91d96d10c7d13fe489834906a60d6427f897f827e11824bad3b90c7d22c67ba852706a60d5c99988b106a6104a458c3490a46144c1a9835909a225d431f8461027e247c27fc52300520d4c1ab88b1050609d482f911521ba09bca9f82f90fb613fc81048b18a4600a41a9835712fa41c4137953f05f21f6c8b188b092eb1344291802906a625d44bf84571d8a247c13d8281206e41c4177826c92ff0d641a9834921ba118409f90710506247a4bac3490a4600a41a9835706b254fca1187db22c625d4230813f12fe09bc13682f92dd622c492982dd115925fe010851b247a07fc4be820305063f924bed02d04fa42824bac3490a36115c4ba897d04ea09ec75d868905de3bbc91a82071d2925f61a4851b1d660a04816868905de417491a82071f5d25d6291802906ae09bc13682f905de22c41408edb243e3a8a458d083243e4012293c52704e64cec7ba452786a6431a1a4c35306aa57ec1a444ffa2c6487a1a4c3491162149c6e2893f0a2658ac28d858d1b8a0bcc27f493f925a3f8c1028f86925b084c1068f0c916322c46e2490ba88e54f2458c34905ce13fe846820f1ee90d26b158353069236bc7aa88b109fd235623086d508b922c61a982131b42436227fc35906a643441ab90bd1216148c014892d04da40dc13e827b049e4374762893f091a115c86b4349ac56242c291802906ae0d641a48f6f1efe13fc496826d1e6a093c49f848d11623e1227fd62b0692242c27f82dd23721daa27fc35906a613fc308845b116325f4268966312e113fe7c58f4506b2242c291851306a60cfc3b584ff01ee117436a82ef0c7d13fe14787af12ea1f44458949712fa4d4c4bf4349ac560d2448588d51b72262c13a827d042608146d08353213a3f8c19f92530ed6399cac4901f045613fc4bac35506b24e844ba82ef222e260a6dcd62b06922354109820f040a368484e82b71fc53686289851b0b16163411f92532dd5262e289851b0426081482e8faf0b1608fc92948d58a4600a413688d5040a149c7d748d58a4600a4136892d12160d5c1ac827504fa09ec127893f1b423bcc76d8ebb1dd60cfc246876b1dda1b544be898b09a21354385897111aa0fd48364da1925a242c127893f04f609f413a835706b23684850911522760cfc246876b2282062c4be88d509a606fc4c5870b2b613686291851308ae368431f96d112f93686289851b0c62084c10285270b1a3f8a1a4d62b1216148c014835706b2373c6df8d5f069224b41368d9304fa09ec1278dd91ba6351a1a4cd5f2f12368429f97872c56242c1a983570692364c13e827b1bb2351cb2c8971113b115c2084349ac560d541ac93a112ea0d5c6df8dcf1b722274291802906920adc1378d7305f2014c49f842f06c61f6c3f38727079a52eabc4c3571b7e0d646e7962b1216148c0148281050609d46a38dd91b2609bc17c8dd3927e123422b8dd2af0f00d40208d5eaf0b09f491c57838b7e16f44c7c8f50852263abc0c5370b5e462c43a566386a60d5c7aa8f6f07ee380292dc12905de496ab2cc35306ae36bc6df83f51bad4f0e2468088a667136c2055295831611824aac46909211dae1a98357081a2552236c84108d211b43b5849092f31c6c2f2495592aa25be1a98357217125364a689d0915b08f445649698e1a02a42de85712529258e15f81fe927f0d5c1ac893f0d6225e24acd6590426598a456c23b1159)) (q (ReplayFast.packedGroup 6 0x238c19141ef932623c40df89970f9e219c3ea87f50eca1f443da84c303ba055425c869f133648b40bf8491120609fc21596eb2e1623b49b788f8839f12e46d74003920a264c4788349118a06fc365887d0fa621643e687bf0faa1d943e8887304e6073c48087111136074c0ee830f11de054c9d7930f135a0b9c17988cf11da240c2b8825704b2192433a86190b32000c2dd81ef190e4f5a001c76d0ede1d6c3cb82270006020c080817a8b3316642d285dc8d97073c0ef82cf134d0d261a484c3063a23aa261c99305ba23c21a4c3490fa621643e788671202241418e88eb132623c438884c311e616a436584d792064ee447e44c389ae23f21a4c99311e2525c48041cf839e267c1a4831d11890d260e789050c22264c478834911f622244cd4349932623c448081cf133e2414308871111c623bc35084c30691222644487d7163d130e47188ef0d42264c47881bf0e220c9425d88fd11e6130c31b88f7120613a42de89bd11da192416c883d0f9a21f24dec99311e20c940ef81dd290223e4323883d0f9a562c1679248933f2414308899311e214940ef851503ba23ac31f88fd0e364ee446281bf132e1f343e787bf10ce266c47d88e3098223bc27c93af049e0684bb188ec933712e46d04997932623c40ef81dd10fa0b3c168924911d9073e0e786d50da213e447e41cf91fa264c0e7824a9327077c0ee89932ef623b24c9c99b132e0c34477824f0636091418c8905120223143508709275e1efc43f89930d89265e4cb83191189265e4cb831b1209265e4cf830d11de1a8430881dd2dd623b417a871d061a23bc0a986910ca623e44d6899711d526b60ef89a782360a8a4cfc9030c36266e18b88ea932712cc99888fc91c705b4471498f8b9e08e24c3c70f2dc925ce329970b12e62f324bbc0bd047125ce38d94f72da11b2e30d85712e911b2636586d90d91255600c96af242d2536132830a92971754af34947807e14eca054937803218c437896e32a1922be2de884287172ef453d84b91761056e1438839007a45ea013c019016602ec05b81b7036206ac27887190b92009c0ad85252dee5bcc98e927501ea00ac0d8974f2462234c230415b82b60e2c45748d3808a01fa45ec70b292a0ce2457c0ff0b921c642f580190b9202cc05d81b709e21a0c8fe85850af215fc1c984210b425b5c8a79729002e0dc44bd88adabf6234c45783991b6d0e2e00c815b004e172438c80b3036217ac2c28579117a0f541c5914e82b7009c05981b12e6e056c1c5d6c92461056e00c81b12da60e2c20f82ef05e65c2c215871909e206dc2e486530e06009c0b880ff016602ec05b81a3035617ac93a857f091e4f1c356970f29da42e40c684b3160652dc5e68b3716a2056c9bf93632519009e05981b10346009c329970b2e6e5b4c20f88ad126e5b249e3844b089e102a456c0270ca603fc4568995126f006438c84f1036e172438182f505e617ac24792f7064522b60d180270b9206c4b9b96d3115a107c85c48ad8e3217ac2bf9415235a4f1a30bc4e1071d123e00c86af0d66453a013c01901fe22b42e4871905de0bd417982cf016606dc05184f1004e17ac34192f70d2e246c4a283271382237c4dc893502aa23849c640278b921c642f58019126e0fc407f88ad0b9202f417780bb03f20bd417980b3036e028c33184f123fa1a242c28579117a0e4c1ea83230d5e453c01381df2d921114247891b128e185c6c88d990bf2374230bc1df129a185c89085f920ad251eb6481df03a6251c4a5894d12e600cc4aa85390d7e415c4bb82051c2925de890901d21e63f7c1a880e10106165c0cac551032925560ef81d320aa00cc13e9101227a39d44aa902492e725dc4b98f3892ef1afc7be49739c0e3c9c7b38f81005e255604180e12eb525364618071130d252e0ef81d31a4a25344a58d531ab635946b38d51069a15442cb86bf0a6a46824a6c1df1b1d252e01c827d1af6378c6c38dbd1ba2165c29c8083069a15440708194928f077c4a58d2f1abe37646c98039128d252e0ef91290f1e3dd4827894784fa4faa247d6c907e2251c2049123091e371c1d090ee928f5b240ef8947091e555c45796f911a6508c1cc827d21e5234e6d688af87420e9c857448f915e252c469898712e625dc0de848e928f57ec4bd4937915a172405d80b7036e13c4b8f91fd0b0a15e41c984210b420fb248fc2f50645244e0df81bd1419238e0ef86b5061523860df81bd115522f62e48719017610845298392915b172438c81b709e222b48fe85ea915b0bd417986a90d6a0c8a421c71129311dae978960a8d6314ec1b1452783fe4d1a291c3a320d5144e6ce839b1b4511b61ce83a920f910be41692fb110510a632a82ca86ef1864309954c86b30ddc217927286af14c4a2c854d25050d5626d845a86a739e474f827d1d4d0d26a4a8b1e805320243fa83c92d522c8a00cc01911c211b41a9835913260d54b6888e308b611744cd861101ee274421489c9005225344e183490eca221c6d08526869305546d7817f0ed606f412488bc805311b41aa96d1133627444c988e30692247c1ac835308ba03dc22d86110a4600a41ab86b1128e09bc91e8937049e4ebc3e187af05a65452214c46d06aa5b444cd89d10692247c456899311c6244c273852300520d5c1ac84290e12144c35884a9128e) (q (ReplayFast.packedGroup 6 0x71c18b824b03d2145428e889f0b1223144d3893492f7071c00181e912f625944958939063a0c5c2df857311924ac4494497b8a2a14744bd86e5133e16324d3c1df03ba0ba427f499f838e25ec0ee82f32c8525ee00f8017125f091c03f41c7800608ac0e3833f12f624bc57c824a925f25ec49781dd03be04a416686e9258525ee0e3833f12be071c001897b03ba24bc16796eb133e22ec05389871395267e49781dd03be071c4bd8129059a1bc437486412dd60b3c10688bb133b01ac0e083370fa21f543e688730eca1efc48d89cb0e1e19d4308861b139e48c418a89010dae237c4a289c1096652449274999840e44c24cbd175064525ee12381dd03be24bca4081c7059e5bac467899512ea01f49a3497592ea25ea4cac9c71396525c4c9c5712db525d64e58481137124be0e3833f059e000c0f48929125e091c49c94970fa62164001801f0a3a22d42b28573125601f4293492f838e0cfc00181e912520bdc167822b114e092c0e083370faa1d4449793b9126924be49488a71192264c4ba892e9327000c04b931292eb1c642f28934838f22cc0e38974931b000c45380a706320c8449488d9127925d64ba8af9000608ac8fc824a92eb000c0f48934838f22cc00181e9048624a448382dd113e090c494824712721c4419c87d310b2000c2df81c692db091c467889e92cb077c0ee82e72491256e06e85f50f552566b208d691aa5255e1058f2492a301f4a09494d9f3e081c80f494389ba4aba267c4cf0819250663f8c6f0416316a490c6370545243e7cc82072011241670682071c61146e0d6851a91ef144447b4903896a36fa45ac5bf116904c638e813092031aa471c48fd83825c1208ec0a9023923ee0b2894c87c717341f1475781ce1d5a47cc0190456000c92a456b8ad6118a47bc5192bbd23ce2739370899f104c26783ee91e33e741028d8091df02cc8b448ed83821d2c3a791e10fa6220c36e833a91d7194cb5846e583ba4d1a157c7a10f3e067415786e4845b08b441f48e58072238613e93ec91b71f5419b4889927a236c44488c891b72324493899b11c624ca46bc16309964a8a462c2470a2a1474ae08588918700eca0248bfad363efa45cc2091e1922de2b885e29167077c0ee9248915304acb6948a38c621a4a412ce8904ee3ce20e3c5650bc5000e001823f038d1dae70896891bfd07be38a85ea838f071c001830103de26ac4e3876b117608ec4af81c1104a5afc46f85a90642273a0f7c1ef038e265244fc89f03ba5a64450c1dd2d25227e0ee85652d32082c1088f08913702a4b7241ef800608ec0f7485b86ce0eea30ccf311e8209dc74141ef838e271c3b581c71176071c4af81ef0c32071c00183011356209638896c50fa621643ea8751038207742de920325b24ac41068f0883df000c18080250a4220941f781ee904b133c952476b847a000a3b0cfc3214e081c7a546cbac624ab4a4b4619838e237a2eec1c10e221daa129c1c12c15071e12981dd00061bac11c81a32a86071a2ccc2e30ae2210a129c5e5038f000c0e3823f04a513a64ac965b1a41135e7068df7040a349a129c23b047a094a249c1b104711066292851512e9094e180892304a50d2635084b507924ba2129c521004a0fac1a488bf135e259447280a90382025c06592ef0e961b74385880113aa106412983c913890d26290802507d60d241298493116e230c45088ab0b7a16a449044938926236c47488cd0b52130e0e096be8927025c0de84930b7a02a49ea925d12d9124e4d992ff12ad0d26249831509ae0d2404b81bd098626cc4d4965d12ad135e45b88c311722094450449389ae22dc45c88a1115622a425b88e109264b1a26bc349012e06f426189a912ae250c25b87112c6d130e2de80a927aa032c4ad93250e950d2646d88dd119a16f405483c90382532496342538e2e131435483fb0952113436b41c7800608f4459800303ba071c12989990b9608e40d184fa84a7235c1a489a304a61c4498c895084a7235c1a489a300060c044c685bd037a02a444f81df03ba08ec18a895112824b243ea87d321fe4ac43a8880910b21594296856724062bbc96c9641041a4a0418f8f0104a6243a1a4c003060226342de81bd0152227c0ef81dd0e1208ec4a88921163e4ac42d387d50fa615942b885670ea2202442c899d24062bbc96c806b2c825914106928124b60bcc780892f04a2243a0e3c30109aa071c9868998860302f42ea96ca838f071c18096cb0dd64a82180c1df03ba06c416686e909e5071e4c685bd09d2071c45981df03ba24bc1808239035613e426c93b726621c1437389a3133a2544185864903820b6419d95d112810c06375927a84b30f2442d41ef89ba103a001c8fd069223f412c86b903de0c3c47786a1118a054c4c988f10e16000c26181bf0bb21c7c58f87d50f9a1f3c3b287bf10ce0c0495493152616474c010c0212a79130e001824709ae264c4788259118a228c04b84c3120a1c2c0f7830f2c6e23ba0f7c905118a264c0f744c3932623c412c88c5037e0c5418f88ef11d64c54261876089af096446284bb11fa0d26586890484b3000c47e825909664c3212cc31311de000c190831d120a23ac12c824711450966350899311e207044cb87cf10ce48b426b400380062c3447e4003932624141a488c5000607be47581ef11f6) (ReplayFast.packedGroup 6 0x237434f88df117a12ccb6842af862a0c84465422d853e08b431882f9053e0c8c20c82af049e246a157c1df03ba382c7da85091f2e00dca0294bd0e8a3ea43ac844d01fa037c7d64257853e2334190841912bd08b617c817127c1074e3cd82a5002e0cfc44f82f7053a09cc16781c70006077c0e981dd111208b474d8e771d1a379c74585970a6a269c93e88c50bea22343b987790eee3a3c8b1880d10a2212ca018627284a1a843838e97088e15a4749422d802e0cfc3cd82a505ee0a74187831f04e60b3c0e381dd04ae08b44b589d7129222843e887cd0f0a1efc9d785f51192037445d422d84ae1e6c1528017067e0bdc13982cf038e000c19581df03ba19242e08e0b1f6a3c0463b85091f2e0ac40ba859725a60abc3da87070d7608b22e0c0dd0b8245e441c45c181ba17d400181d303ba3bfc6f98f13006e1e9c0bc85970a6a040417d8f0f0eaa1d643ad880d0fc221a444686271e0a1c1c2238f0b0ad30d449fc87710b8223ca12bc79b054a005c19f82f7053a0c3c18e831f04e60b3c0e381dd119a239c44c88cb11d22304002870f0672184c12b87550fa2056c3c28eff1e2608642b4943891130774444489f838e0774331889f02e20454453888991123a72453c1dd118217d44648eff1be63c4c73b80370a6a231c4538193297a3c3c78584471e09232647088ab0072379a460c1df03ba382c7da8f010a123e5c74680372d8620e244fc6630f36005c0e381df03ba227c46088c91c163ed478085091f2e3a3401c813f1f5e35ac4768fa9089e11547d68fb10be6231a476c3a711fd232633181dd0bea231477f8df31e2639dc09f8f0d1aa200bc4638f0f08aa3c1439483a7049e48e2463d42528ba536a462c1dd11c200e40198de7027e348a460c1c703ba3f7a44fc79b002e071c179889e91773c3410c8217286a506a44fc8a70cc60cfc16781df03ba242446381bf066e1f443ea87b50fea4ea448a865302565c2c9c4842b122e222444f8df31c1622ae01e88e0913f055401b817909221b7c35192010561222645381df03ba3c547db8e152caa3fb23cdc017067e0b3c0e3879b05de0bcc48388bb1156229c44f8929022a23240df83370faa1d944448b0d126922264648929127a222419186bf11c636bc49948ab91761e6c00b82f305de0cfc0e381dd0c221a2446088ed1be63c443188889038622ac0a1806b118923b63cd80170d120bcc1778907038e077c0ee892704f623b47d9492791821e6c00b8689038e077474c88ed842618c4462c79b002e184419f82ef12520bcc16781c7000624f438583390f9a478494c89311112263412391f7127215cc495488992520c8c17c888891831e6c00b82ef08ae5b4449a48bb8f36005c17982ef120e071c0ef81dd1e263ed413d827d1d363fb409f86892c6522ae0ee8e77006e3bfc0b8952d08a652f478248a783be07744538f1504f63eda453c1df03ba0a1cab2489f83be0774ac78e768f371e6c49d8003038e005c167833f12d622843e691e1253226c40ee81df290204a416686e9114e091c44f88ab23ea2652453c1dd03be04a416686e912ca000c0e38017059e0cfc4b588a10f9a478494c89b10456092c46088a7243522ae96191f712e92286a4b833713a6070412388c08f37005c19f82cf038e0774450892905ee1c3c19c8273053a0a7c3e888ed11761e143cd8219042e3c54335892c9143005c45088ab04e60a7414f88c49177077c0ee8df31c16379c45d8e1491db077c0ee8f131f6a3a6c7f688bb81ba22ec41c48c5838e077c0ee8f091fba38447d58e911fbe49f406e88bb8bea519a455c017067e000c115824b03ba077c09482cd0dd21be42f58017067e000c115824b15f222ec453c017067e000c115824b15f215940ee81df02520b3437886e90c820b3c0e3895f11da267441648a584f63a2a450c1dd03be520412388cf02520b343749347113f091c46781dd00fa4b0c3ccc9752d05005e00b81c703ba1e6478188a5113e228417188a7062e22cc48348a783be077492489289143142c4b2893a913f005c0e381dd0f323c0c45282e1116624ea3ccc1c7002e228444f8799114b0b4c16d82d70a160c5c4b548a1802e25b244fc8b3002e071c29281df0a2a077449d889f048a0c5c18d8939119e241c31f85711f6609f417090a8913f000c45380171276071c115852503be14540ee892904960b8c0e083370e1e3e9c7068fc323c61f443cd86e30b6e21cc139827d1f8a19d431f856503dd005e0ef81dd09fe005c07f89348f831164209479b8a7200e4483927d063e0c7418b830f0ef61ddc49e88c91252249c3a3884b163e1f343df930f0f360304123943b0b5224e23cdc0030456229c12580970bb2465a00bc1c703ba005c7de47418e821d1c8b1877b133d005e00b82d305ae1e6c44f8243118a257a3cdc8a5062e22aa00bc1c703ba3c24060897b03ba35c4108879b038e007c00b807f1142077c0ee83b9076e3f1c7eb8fab1f3a3f747e889a728e51e6e0e381dd1c210abe2cb832b007214e493e92d30ee61dec3bb91630e8e212ca0194050b5e1a840a985bf0e12470c3cd82af0f81269e3ed87e522c61df44cfd403049e49f24bdc1c70f3307747de46e58f3247120e3c6e5038e000c0f4896515f224d2372c97b038e000c11583170496267c17988cf00fa1b924cfc0030456))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c4e880ab0a7a26fc1b3818f187e338422786bf19ba337c2f9876d0c3e21944258c93284a30a24dfd57f015526ae29e827d2c951cce2718815135626fc1a684b308b6059c21594a70bda27042a88c8918f631e4020827d0e65270629e81d501560fc44e091ed19a6328413e862710c61dc42cb8c90938314f40ea87db0fc21dc4428862704fa27542cb8c8c937f138c40a834d03aa02ac1f884b31916347466a8551029647b43ed81670bda26fa4d5c103138226ac62749c182061afc62689ab89c620541a681d501560fc425981670bda26ac0a586bf191633542a891ed0fb626fe3b88597193d26ae2718c89040a04fc61048159a121bb437a84b30dae343c35f837589d613bc5f980ab09d626ac27584f106ea2fa23b6c4eb09de2fcc2408bbc89c7040c4e88c51187231d463986bf13a614d425980ab07e2138c62f85ab831e104a271c5ab03ae138a081c9d101560fc407b810318ea3144639853503ae1afc2d589bf0eda318440a8c5f09c70d342714815815612ccae594a48edb31d44df81d718e60f1c40a876c937f17cc2fa89bf18d5205605584b30aa2317c0c7840a8edb0d3c2d58c750a6a1db43b8881510c6344444a8c6b294e27022d5c59718a9040e08185390a7a3472081c0f70b562734a5389c3294e32cc06e803d03ca1dec3ad810302f230d24e6c0f7139916ae07b80ab0966572c143803d13a202ac1f88d090d7e275c44a86290a0e198c2c785d90b564f9c42749d7850e00f49f449d589de13b465891ef1a2527464e88c8093a717b42f9949318d5274663389cf840e340a4e6c4b308bd271ebab877a937f529c62c48f580461112271c55123410c9e8c2803f28e90b460f394e5041a3022127ccab08ce328a098cc3504fa309a055c9bf09d602ac4e38b50815713ac4df89cf160613c45e280ab1442093c5ea8131158a08ec11f8b6917a60b84b5e40ab89d613b45e686a309e22f142778bcb036a1bec123823d04862f4c5628b690b7a02ac38882dd26ea525c59b87cd23c21efc1179385236d093e27584ed137e2f3435189cf160613c45e284ef179604c4562823b047e2da45e982dd0e2216f465c937505de2cda098c2f9026213ac4df89cf160613b45e684f1178a06d437d8cf1091a339cb5683e707d2079c28f802304de2734654413189d626fc4e78b0309da2f342778bcb0dea138ca5389c716a21a8c168832716d208ec1228ac517a616fc2e18ca917aa093c0988b368b87191c38688f485a313ac4df94a7138e2d442778bcb064a0b444e88bd50c8e1c3c2e187cd0671170e27584ed179a1a8c2788bc509c620f42de85c317a608fc56249d189d626fc4e78b03294e271c5a882d109d613b45e684ef179621bc91e8b36938f0c5418989c6939f0c7c18e89c685a326fc0da84eb034e1bec16789cf05922f5459b82d127be2c0a4e7c1b509d61bec16782d905922cda4e6c2cd2c0d272e68a827d1955272668b827d1959271e4df84eb09da2f5c5e684b91511271668a828718d5270e4e08c4f187209f461d49c1aa0e32cc13d8c7482cf059c23149a393462c724dfcd09080a30ba4dec4db0c6249124dcc2cb059a0b9c13749b58df21bac2e885cd136718b43484941aa3a25024d8d603050e57f2234c469092918d608d972a8c5b18d431682ae935f55cc9bc49ab86ce2ef24d4c0b701761d02399c53b07fe1afc3998364800f001c0978478934f150434494f89347293c25c8b14933f053434c830a933b04a4166499584fa3e9a4c6c647090255b24bdcdf71c6a09f470d4973850e3aa2266c6a9099925b6329869092d71344ae5496583864a8c08a896e92bf01ac0a346578972195a4a4c1a322e5251618d824a927b07340a1493b8732393249cc2b1028524d603295269267160c2be82ae9263025c8e541c5838a1374496c8df031924ae95c9230925307140c6492783ce48cc2ac8104924b02ec015491783e6180248ac2e72695195e0aa928d2b0e562a003c47726f2195c13640018002001c08049098afe123c356816e920f0c54480816e91e70c1c1914029896a16f401448ed8e1216a49c341a1898213e40d093888ab7156cb6641118886180c07a401980320442407c019101d033e00c80ce8c67006431946ad80321ab2474c0192e41239e00c972c821b006408648df80324cda46ec0192d5d233600c96f09197006497c48c980325aca462c019229d230600c963c91770064b1148a780324d3a450c01926d9227e00c9530913300649e6488980324eca3d3c01927691e6e00c93ba84c300641304745803249d23a0c01927151b2600c8e6e8c1300649ab45c5803246022e0c0190b8915a600c91fe8a5300648e3441980324572158c01922b500ae00c802a855f00642944257a60e1b22116d6d91c11074e30484990889071e31385071125009601e93f0802f077c0ee81c7002e0b3c19f879b054a074c308829f05ee1a241168631004a0ac408a8e9b1cee3a346f38e8b055e1d0401c824f05f6095ca028925080a22f2012c171004908b611682af0c6205c4344829f059e009619188e3004a03fc4af40258c22009429081bf066e1f443e787b510ce4ea420c899b137e5c2c226844924fe10441fd89a28833009429089b52e161134224927f08220fec4b942af853e184416782af05620c4c20c894485630c8c46688e911c6) (ReplayFast.packedGroup 6 0x84c681824f1cae320c15b937b22ca0be41158c9b216230c2127c6ed04e6198c12794f31905093e3f0881f08ce120a098c1b5034e0dbc0a180ab19f6115440a8a5306e613b430f8105026232cc62c863d1942093c9ff87e1103e120a40ac36f102a319a0d7c397035e340c5e68c13074e331240acc19040a53aa276c36f18da20546248c1d09da0814a6344ed815633ec22a8cd1183a00cc0988cad0dda13b42788a53274a1f6c8b182050426321468182b7291e45548b2801b0a3e08ac64e83ef10da33a21b7c6ed027e3114082836e902b041468b828718d90dbe687828718cd04160828c66835f0e5c1d289d2820b06bc4e78104835f06bc01e80ab19f61b5422b86ed089204c413984f10d1215044d384530c7e32ac656836f2a0a17b429f881529125154127839728a120560558cfb08ae53ea3ecc0ab29f91f0602d948e8e67270c241461f815633ec21584490896187a376c6ed197106be05594cf19f5059e1d08166826306bc09846fb873e059a0d7c27b18cd04c66228c67015633ec22b824d0dda09cc13e8cc3026202ac67d845708aa335429f818b09d613b40d784e10d723474201888d0fbe212c2fd8c9e835f02ac67d818b049a136c0d746ed859e06d40d381450fb20b8416786ed09d613bc37d869117e226fc16782e1015633ec3e08455089627246358c5d1386205439949c98506080c68a84672989270e6358467299526fe4df8c75050a30e24dfc2810506313a493d163280520560da81a709e20524a448c5f07322194b888e568fb302ac22b8cfa8f83345c1418c6c8edb49640ff4103840e319a055c1030156340c1088c668e6703dca69470184fe498237ac283284516ae153825a823f00fca3a87d8815702ac96b811e86eb203465e4103820632e2174c5570729059e2338865285e4fe208fc1031972040c37d81b5023e0b2c37683750b561bd438081670d2218dc174416786ea1bd438085ab02061bec0da811f059612cc08d82e928aa20540b34701823e16ac08186fb036a0b2c38093bf06362c9a380c1150e651bd608f8bcd18fa080c62f45ab8206069c0da814486eb047c642820318d90ba61cc845108b2454c62e84ef073231ec6508ccf054e09d42338ad8823f040c0da81a7028a0ba408f924a85d315041ba411f820602ac25986ed0df61f0434841038206079ca7581030dea1c0437682e9124e079c08284ef09e2495c08f80ab06ce15043449247077a08fc971436f994209ec61e42e9820602ac27784f124ae047c1b382e9077906be37a81af067e57a2174c4b30156047c09f95ca823f040c25986f5036a1bb4174813f06de047c6818ba924621b5c399411f85d204fc08f84eb0b562bd460c83a119e916ae081836f05d204fc633876d0b5618f23b6c76d0b5713c42768103056e0ba48aa851f0ab251ec00d83ef137e113c2d5476d85d226fc227810306de319c27584ef1392272c1d08baa8c7b309413e8c0e86eb12cc288854302cd0dbe0f3836f02090ba60da81a70286047c08181e7015612cc27581a705d2041422f83750856187c57a4375834e12cc055810305d2275468142e985d2118c1b7c5410d12492a174d29706da3dc4925411f8206077405583750d720ba43b6863d06de0db49258d03023e270c02d88d3038a1ccc4eac39f19e9270e35c84b3034e06bc5d489d4823f0dd4174876d020602ac35c863d06da492c681811f027e2ea4399463d820618f4259969e8c7b079c38086f50dda249c082863d0b190ba627784f10206495c05586ed0df618dc34682e9252e270c14e8cf506ea18dc08186ed0df61a341749297182a12cc0d386b9035e0e844ea4c15984a1afc610437589661bd4376829f0dae0dd2605c5590b150dd614e84b3053e0dd42314ba9873e0e8c60e4b51aa8a45b44d549d791ea0fba4e8d4b107dd24be28b92e28207319c0818cf489c7091c469410396a2138c3b689d11a062f34081868909d613b460a813f18165bf42c7844d13ae24bc66e848d1761275e67885d901560fc427784ed08ce2ea424689d6982b06d427584ef034e050c2288459199e33145d5c46717552d46271810313a2340c34485410eda02ac1f881b5034e0d6c29f835d0fb61f9c5a88cf51816050c22889c100a20814641858d08ce15241be4c0b815612cc27784ed09e204fcb7e838f00460fbc2054b5189c61db44e88d03179a31f405583f10a7e0d743f2875d06b62d4409f820518252d4625984ef09da11741c78c3f294e035c5a894e889c71db44e88d03179a138c67a8ccd0732336a5e6c4ef09e25d125a8cc3f04f6328a529cccd073a3062271ccf513a2340c0c78103089a1164344876d036a13ac27781a709da050cb7e858f14a6138c66e848d19ae12045f644e399e213ac27784ed09c5294e2ec80ab07e224bc4ebcc45007a0d340ea84ed09e233c46738c8101be0fbc0298c991a12020400785390b2e213c2d7492f80d602ac1b784ed09e230541f7801b125d27560c6873293a7538c27784f119a233141d593451821274608182071975273601f9212938b08e412549c386ce0ef24e0cc1d1816306c432c46723511db696b80aa8e6713ac276838a8c3f13b427789c323de271462345ab89d613bc2768cf519e2339c271c467091a2fb2081c9d1015612cc39981030b56338a081c73309c6040c37686f50966)) (q (ReplayFast.packedGroup 6 0x17a4add8057003a007c00d94150a8603dc22c811502761a4437e9245119a18240a6840f078e0f6411c82450ebe04165688b43020a2fa23afcc8d12262b2c96d84b90ebd2b2e5658b3f020a2f82646ca4514b604145484c73877203b402d805900ae0074a448543008a163c2c5968f1152155463985550a32163c34482f5027e0504345845f0496304c2228333094a2f32639c9c503960c1c22c814498db1ab425744eb8b2a0d3c29a85f309d5123e197848f0dd931765d4845e9623037c1a785951efa37fc7848085006e17cc29a8194833300dc0cc947e8aa7119c06f85f3286221921edc3db15e9138e06f975287b71204588430785ea1c74348424982d200aa076c045282a0ee44698c6d0a3a06bc27181c901da317422a84c70812092445d814484930c1c2c782490b1e04e41ed82f6860f04e42aa855305ea1a2c1838c730dd90c1e0e48307241d31e606881b8860f1bdc0688307037103b602294150772234c636851d035e03b263ac6ed0dae31ce1978322835f04540e240ed81da06bc2718c6d0aaa154c28c85170772234c0e49489282a04fc9bb845f18ea1a2c17a8c7906460cbc8d78c7298f313344eb840e98eb0ee409c813f0aa6234c0e4858f191a0cc463a8c78991b092417b4c819de60a1c13d905e98f301141edc33118f103b60d78c6d0aaa147428c83b911a60114a4494151902072445496b50d221bbc0768741026a02b40dc82d1811a103a076c45f028a03b422281a905620f6c25741af89c631b42ac85530a3a14641dc88d3008a0724060941507e211642268453038a091c2c796eb0d1218c49538145035206cc09282b1102209b404084ab241e0be40d782d11913322414082751d61322675c827b20550b465278c8905a23ae2644cc8305a205e484742d18406320c1688fdc835f06bc6448a4e99173ddc0bc8dfe835f06bc644cf771bfe05e47414c879bee3d1c0bc8e7c835f321c6fb8f4b1e3206bc9154c879d0609dc79c8f171bea00dc91544ab87b612aa642cee11eea09ec8274c839c22080c71544e38772234c27186371903091c2c74c7dace2595a271c3b911a631b408d85590a320724271858f2dda5bac9ef8c7b824a569a271c3b909c531e62aa851d0392034452981b91142483c63bc16902ca00aa63ad4150e2a3174266845f18e703440504c6d8772234c2a1944a98d71a44633c64f04d931862a183b92e4e01146264c5fae065b4c6244c5d89b6505223ac47526a9316e04683ec98b35a1cada4c55838601d43d381b9015a1d140c64c51866204a40dc4c4f804605ac8c184b08213042408b88f88163072405881b8989b5c8cb5d4c498a860ee42c64c4789824e2437484f8898b1c5c26284f8988b073461fc12b028930f629f91ec987723e411c45ab84f216aa61cc06300be06e261ac23d03f130c613d9422985f03cc3069478985314fca814c2784fe55121f9c3f32785309605485bd265d3086143933a983b0fac1f485a1095924d6329869491df1be42af88ef072102ae05589348ab702ac2ad49558156255260dc0ab2df530660559768803302ac00c4c1581565d2a609c0ab2e8d19de055867688ff02ac23f4c1181565462607c0ab2ded302605596f2980b02ac7554bcd81564a7a5d5c0ab2e0d2ea6055918695b302aca9b4a538156485a34bc0ab0d2d2756055931c93a702ac9cc49cf81564e7a304c0ab0c11272e0559334939302ac93b4237815608da445c0ab1115270e0559232937f02ac8d94815815647f22b4c0ab0ad1204605591768fb302ac8da4703815645c2380c0ab22dd038e05580e28ddb02ac38141b9815606e231ec1bf2682493a302c1c32a5a0512050c0ab2dee0282278c8cd0d2113be0558935072106be01c80371cf9063e28c860525c60b32081c53106c502ae67a80ab031e340c08194ea831f063c278948919b5069e02d9288820b07a4b5640ab81560e6405581052676319a055cccd19ea02ac31e8cf08157069c6668d0f0be602ac67d8c2f031e52d466d846708aa311406f8037035e10d2275c77110210b4693e8039281d06d628c85110b15069e3ec8ccc831f33d42758c09020a13bc0d3818f267630420c7cc09015633ec22a8447180a306c01e85f301be06bc21a84671826539c0c782d11a0506be06f810528ed069e0558cfb036a069c0d78c1108aa050a0d7c35b035d13be0558cfb184a114c60884ef035f0e640d744ef8dda3022275c0ab19f606d40d3814308aa1c0427584ef18ce08142788815020a26fa4e0c3bd0aae16224dfd33b18f5205692b83bc8e6714442c444eb8e0204140da84eb034e050c08d8af48e030e5c1d583a11a062f3466d46ed820a4cea31ec0ab088e33ea30fc397267513b629d870086df491c166424fa51208fc9234131a3de1182082c4ed06de187c08280ab19f606d40d3814308aa20545298131049e31d46358c5d181214ec01a83630fb61f843f3881f10ca1cca127c1b5034e050c0558cfb08aa294c08286ed04e6093c66a8c11199e014423385f30c7a395c40d91630fce2034432837d086a31ec2a48009056e07ec9bd822b05f2088c648463d8dda09cc331820529e631ea127c53f008206d40d38143015633ec22a8a5306c61f8440f87db0fce1bb4139824f1836270472b82b70cc653c2127c53f00820d8c3f0881f0fb6458c3768273040a) (q (ReplayFast.packedGroup 6 0x334e1eb916899a32bac30d8b8680cb019420f81b8999f02ac1c943fb987207e20c8c6cf0d5206441fd4ccd993a0c2c15d86ec993b1bc418282cc91f71b3c64e424991f60922662cc990dd9330e3788305059132ee7a68f2b04fe39f265cc741028532367a58c8d1d7d32de6eb90db0752450a659c713175532c617392f2995b270c0ff4cab8dda270c64c81fe99530afc3764007a356001a652c6af055d328e991865b055d320681d827b1d912d367798c812b7e3e2a49dc93b1c6e0e7c721493b874a24ea598cb4d16622ef402a8bba99431acc1574c9f8666156c8f54c9d8da61bb21c8c55b0721326e64d8ec71a960e747694c9b99360ea41cd8d42993735041d18ec09933197432c82ae895f239c2574c938456000c2e985cf0c663bea648c5a10dd9323613d9030990f1a0434386ec98fb09f470f4c759eba19ac7ac447581ea23e2032c06508e9258e2b0896298e70dd47414c5f81ce1052624c8cd0ad12f860a0813903712c4646f81b894ef039c015498382aa1a7c9b3495ba1ee50ea3d5cf3d190e3d147a1839f14ed1e460d581b101e91d5638985290dad1af65858a4f163216562de92b089d70ac48ca4435811a06e220bc8e709590dd614082851ef90416139826c82030f6c28540ed8c6613c206dc08d01162ea2069c0ed00b6007400d804b282a0fc41dc810508a6111c22a84c709ba1024069816f05f2522418184eb01b60dd420b843521f2040487444359d9a14e406f802486eb3d8487a83751d9d036e17c834d01b610d47418f811e163e0c7b68f330aa214d42ca895a886b3b7c1ba910f227a399482c853d01ba260a1bac03d0a7207943b987790eee1e94428884b06ea444412e904686eb14e48cd85d90b1e198c89093ef2099036e06d8ee1082e0dd41a682f902023ac47748e910b2a14e42fa80e10aa21eaa1bacedb1dba37b4757927d285632f206dc41701be00f406d837508ce442c29c81e50ee6203465e84350be6412a1bac2f920924454a5f94651071036e20b803d01be0d3417c837501b614e40f289830ee639ac71087a5297d0dd620b803d01be0d34080853903ca260c3b983751c3d105e7418f6b082e04047c444eb860655ba080ce6106a204048808ed51ece14f406f8982820302141a8846702023b9c89a81d50072037c2f99758882f0d3c17c80df16223c1c6fd81d7006e0214397879128063c7206dcef1228e39a488991391f12037c1a7853d050e260a069cbe1291203b408294150812111c22983b900b6015c4e480d30396036c20b44e3a2523b8488c8e5b224e138c7ba441787e2150c894911921da44148938fd70aa213aa06dc0ed17c227240a08105282a102422a844708a6036c728910b221a440c8408ed90a6a19bc14280370325036e0768be101b6272220ac9d504d904067bd8e8316223d7a06dc34f0a860ee4076805b028231740828455088e114c00e804b29122fa406d90f322423ba4731846701be021401b87270e621d544098101197a10d413990570bda09b206dc0ed00b650541dc81050376034c0e5854302822fa41a7948908aa111c02b804b07e231246758cef1faa3b7c845911f21d63964142866f0b2a14d42a88085006e317c12585d90b5e212442687f90ee21c9c42883cf0bde17c406c80db0c52105c20a86bc98bf146c11c4c5da3765bac2aa858c98930ee4069814103962f84a0a81050812115422985430a3603b402d8057003e012c1f88be918ba13ac2a48c490b165ad452985a3119931761a78ee71cc2424c14280df010a00dca2b926489d72fa428d84eb0bb227125f4c1d503ae3c225f0d48901da0414a0a8409088e114c1f8832d066631fc0eb8075049617646858cd91a0a33b4672855109d52d0e6858ca518c622ac620410581da01d40824909803a007c00d857912111d7e55c8b732cde2caa28dc5e72bad129e2d083ee820b03b402c8057291231cc2f485e7020a04fc0a08c5f094e117c3af8683168606b428d80a096870ee43af8c730bd2179c0828141094e0bcc341941505ea01145e686f71b7631d23afc543077203b402b805b18e617a42f3810502821d7c09f84a708be522402c8c5f003a01142c694550aaa11148d782710a362f346858d05188232946318c2b167f0374ba9451b894a146a3afd6eb18a216342aa8676894f03b41dc8105028231cc2f385e900b6015c2a186890b1a1554250867718a11286344829f29e1041663985e90772150c3af858d0942129c56c823f01da016c2aa91bb2dfa56ec00d9415081e0f1c1f786a90209129e63f8cb70406318a250c0ed00b2505435c84a1065a06b40d2832f1a0a33dc6dd86bf1a160a8419144a198e6091463985e90772150c3af858d15b203b4b7e80570036505459f840f07de129c2508c5c967f5224076805918be1ae41dc805b0a861d7c2c685552376515463985e70bd256ec00e804b08b2113431f8b3f091646bc13891e916862f8483d8eb91c5640ac8459001069a00dc04180dd297232f25f0cc7d164d2d0e8f491191cb63b84827901506a2037c21b8083006e52e259fc6b9061e483a3afcc730bce03b402c801d003e5224a0a8543115215e43af8145034a072c0e18b3f1686179c378867f0c9e233422f844507b2168a5a1c5e70bd2123c348863706452cfe4de856895975a3419d475f81da016cb758c730bce) (ReplayFast.packedGroup 6 0x44ac7ec82071eed389673a8e251c0d450ea4385710f0e21dc33d5141847a4f6289ecfdf040e44ca89dcf6b07fa3dea68bcd171e6144e628b9235131d4466867827d2069445e7488ee5040e3a0a88ad7550bd5444e15c830303711e4ea1987932a79437601190dd037144462688412a21f41340f2510b84721754b02510987060f541575105884a495a0c4c189030a06e22e6c4232e461734a8850db88c6436c23044b191ce12c2881c6ad095944060ef88dea1f35dccab950f78df2336a87ac50d24d543b613795d3182132d60758cb4a1d742a413e902e9253058c4944f699ed23ca2874c303030a0c8a767cecf169924a626589289d7b3af47a4827b205d4376166816929552cb623084632812125ca5840efac02180c07780eb165a09aa81dc50b0aea15c457b4bd997b240ea86dc49b0889435e64883eca1ab54cc19150d18e22226a85ec59f0b4220544b350bb9ea64c9c6ff4c918b3e324285ac4a72a562eaa4adc59712b542867a08f672efd0fde86583f72211304e364903c846f304cab08236a1072eac656508181ce58a2838c43f08c141ae8359075073241f2835c39f074a41aa826c04120992e2e2ba8573171541b6370930a998b0cc466243f787ee397a82fc65d25c5416628b850f0b151b6e36d856a99d700ec675504d807200f46f5504b8ae62a6a824c6f10dce1a320cac59703291cce28c8732a08f074c40a4aa18ae615d4550503f914e109a81dcb9b0ae22e62812c57114494086385889a8fbb14c43ee4ea59fee09ec752501f90da458404447dd8fba0d8a196c1a70659123e38c848e937304a44dc4fc388063f0a005c39f0015063e306818e91db12d44764fb78e223eda762c03b297923de28f88f698c3182c76240d398c2034a802c60329fd12ae0b584aa81630ccc05849a7852a269a184c60b06113f961db97389387079c4e14fe38ac21bb239dc1bd0e75056601a81589f87165cbc0400b8a5e002a7dfc70d27451b0638686c09f731c1cba64fb78ae64a72099c65f02653ec60e1961684c357241304fad956e07a45944f9fa31a07d4ae14f8ba78a02fa7c1d1e5224d3e062cb8e7c9e3f3a3c13d8fa89cef14dc78f8e7699e3005c6784f7f85ce46ea7b7c46108c6132c2224f6d802a2f327b3cc7327a136466c8840c9ec310341f78f33898e104a691cd231ee93c9e16495c90831340e68181dd0589339e673858c9e3b3c7475182e116d93c767518ae49e2305a44444f0f87ce0fa428b801b03f93c36270849b08c133466688b8898db12c42258c6c919757244654f0b862a47ec46a45ada31616b2783d09320de0ffc8474cb581de06e24d9ccc9073232d2407c5790e32203c4d94f059e0a3dd413a904e9e0b348c13a9035073240fa780c39920f529be011816929c1295e53782db14ad11fe09593770dfa11fa779cb9b16962e7402a8b2e94b3296453f487d8e1652a443e4ef18e0e186c33a4dc18d5a183a695c6610dd933c62e08cf094bf3544bbc846294b3297c540805514b10fd66e08d2b07ea34d26e0c40307ee37021c7c45d139e0e3a0e9c1d308c53bae24c84609dc322a409594890291328e65186ec9dbb237440a4edb8f36211a76cd4df039230e405881fc9d9f3a041cc8e4a86230a8c18882709d8b0c141354eb384e60bda757c08d07d13aae61c81fc9d530c141488c108fb31f644624ea782d2211a751c2dd1d3f0b8c2854e9d82265caa49fc93f2ccd045e3878338821f045c0874e9782ca2222749cc512ad24922746cc51011a222273ec5371cef5a542d743dda3e6366a097c12f2b7200ac1ee82ae9cdf50440f24d73841e080c6b940afabd602ba58dc1e703f6270e63f89c2815f2c6c2e040ad815a02bc3a04e6ba8d63322734d4812ae64e82733c55b199d399638c85e70d06123a4d7c9af2901394e37386f30bd539367dc820d1b35391eb74844d2ea138f60d4808f08310c2618480ef04e138e61988419005606e407782cc98b7239c62d4e378a624d642bb4d5188c611840c2849b09c12aee6a88aba88ff11fcb8182ae99d700fc6f2412f825e33aa710d29509c138367dc8f3b040e41d26fdc20b04223c126f6c2031fd524164828df69bc73e6c1039010965b0cbc0dc4ad3965a2b4a6e9c6312dc1374622781429b9f1bbc37f85ea9b7f1ba4a414da381c6273c2304d9d853253e26c8c3ef093e104a6b5cf5f1eea0e846ae4d698be6037cbad4d5183d22cba6a1c2b10056038c0a24d25a35a11542074d23aabe3d4a68ec0d30f5a31824eac331055e32644ea95ce832b0d340ca4d178bea3df268acdcb041e3dea1c6d6ff071a54bc9d64d13a9025bfc9bc4ad38a160b8c56941d383a61182330c5550cc134465fb8be716ae56cc5674b4f969e2b045da95b3174931ce639837586ea0a0c7744d0f874e0e84a914d09969a392c1d38d3c9a0732641644cfb99324bca67bc1b10346051267ac5b502850cb60e5832d237248746024cf18b460aba676c3d50b4533ae21e8478887f10fc27046af8d661abc4994ce995b24732673d24b275919ee386867a99430c2c3578ca099cb1504604863e980b15646024c0f9812303c2304ce38df21bac3484ca5865e1bb43ec8ca4821f043c0154ce1a24e372c1d390cc8f531ea49fc4cdf9b3e33761d3906e99b71bc42d18c9899b31ad4aba4cd78e3a24d266ad18d13ed)))) (q (q (ReplayFast.packedGroup 6 0x326a1cdc39b1b1923ce0dc88f30dd94c1e22d930708892fe66da827d1b1523a6474937697af2f5c25b8bf8a60f584c23146238c46300265cc1cd19714bee2688462a20b068c9d543bfa20a0efa97cc035007e34e297bc66b0c414bc615b943c884332644ce40bb8846108405d964ea5d346ac2304f51a1020b3233dc56f0bbe3d4433d52d9874e0e8481952d7abf24b5c1d283ab1b594b5e86583a71b9135be1038d6e9fd737841028feaa5a7084c1038d7a924b02dc49252b99b9a4ab61028fde9f5344cc86783a91b9902b6b1681c901aa02b40a14bf5a8da14f40f293f7135526764ce82f6967b2cf45a2864d17e911ee651847a8d631ac429d93949e5b362c7d482051e594aa67a98fc7040a36b2953c2051afd4a961a583512189106620c82cc86df32641b7525da4ba582a950d259237d4a7eb85917f05ed4a762b885dea52b15c48e252879eba36d41028fcea50349640fc527781e259ea93acd671f26083478a5273812e032292ed2ad0bbd437686e8f52a4a700ec6ff4ca38de21be437e8ca2a4674e5c908d15712ed11d60d58474a3db4a5c8ab83baa3cb348410a8e049ae328e404b8a9c8b5f35c42d751a58a1a145c28c94c319f542de9088db3080a34a26edd56b1bb642dc1d190e494af295c17182d714b92f2e5ea84811795462e00e93fa98d305e463450d9815606e427780b7005541d6ab185b08a47039c6084513892610a2236c52308da144a79ec01d017e32d2787c65123d9390632892529b63165c62f4d9b880636c2291d0750a46366a71ec59728a535f604583ec9ae3462c1b04cdf836238f2311c4b917ed069601a80411aad052e66f8d71029608fc12295731e1e188c0d28e412cd2487a0d2c623029635c411f8f0f048a337c0f38c7f243a051c9278d7d0349188e0a58d71047e55ccad58cdf03ce31fc90e924f0c4635f60e68c5107f5188e2ec8ce507e2188c79e8e7d0b2e3c6480482131af93cf683a8d9b04263cea787c7192ed6489c5d58b1a9e0f08fcab94d998c5e18e4157447388c211cc8f24d738e325dac2f54209910608240664d71829635b266fc14b0789317e29c91a503c9052e57c814a932b3cb413c8f5c917322e414182791aa922e66cc82751acd1f668138f3b04fa41e22d6ccd909c1059e29b85ad06c5052e0a58579047e051c3ec81fb132a059c45c414b932a059c0a58245047e317a66dcb5b05c62eea62fc14702362b4c90f8c5f0a8622b4abb95731ae5317e9258c5c932b42340b3c1470296091411f8167034a051c3ec8579047e07ec6b841a582362b4c40e810105c20b745c3416782ce15e411f81470fb207ecb214167834a051c0a585e70bd2005cb7e8cdb0a861eb422a8459089e492c62e847f02364364080816718be08144ca966099b7337c0a58cdb19cb5a5c5cb4cdb82965bf492785e7047e590c2ac957303fa109c00d8f6093ab1134ab74927ad6e5d1241bd361225d052e66d823f0bd2179c2bd80170b0209142c28837028e046c56989d50b42052c927921d24ba0ecc22a844f24823c3a0a5c367047e0ef4ab983f1048a161441b81a5028e15ec2c083970bce17a400b85d902362b4c4ea92490b26147ca6182f9062a33946bc814b1cfa16bc8f988491a52249c6bf4837a49e051c90e857b0b0208fc2ec927319b63cf478383b32482113c41b8f0f895a3c3cb214f07872e0ef4783957324653cf693992ae99b708fc2f485e70b02005c0a3811b2c86459466d857b002e16048b289d5194a3cf2939c147047e115492e526b880a38aa919cd791f323e041ee51c7a466471c1574f999e323e641028d7ca4bb0ef4ab99642a4b7114c9984eab93863aaa815ccb504d934fe69f902a913b116444e525582564de4b8181fea1df43bc233911a8fb3005c38c923d0caa1a4414d86030fb106960d281b30291494e378864f19e1493e0d19286a4670abc3308c90a457155c667521f9d462d7c1708ae2a42f046c7514f039e06349a909c44b082548261018d6e9e0738c41098df682cf3c0c6ab81671e55327e7a492fd20e9263e92b8c9f131d480621380bb251147fe84991fda002481c71551f7889610428fac543248d25de2ea8976a3db194c1c94f639abe0e8c7b151e588c2118c2389624a3c7129c2d151c788e232428dacc99058d0d7e1af8484a367573c8b251ad845645928cdc5310a6e429a8cac5410b11461e87c83c29b4b32d41384629aae60ef2311d0a71b4a084c7a545018c5214043115185a122367c1098f409d7f42ac7a5828704fa3afcaa790309a7f425413e8f40917335cc45c4c5f9aae369c13e82871b12317c69f5181acc23d3279ed289003a546a23cd1572afa5b4a0b3cf3d02ce3d0a23bd17f22ae11dc23c85612af945e62ab858a917322e46af5177996a09ba8b8c26d23565db286cc4152356039c22f505b914e108280fd2fd1ef13fee230849708c53946b05833b2bfe2ff270bce51203e385a7b4ccc91856100c682435386a63da413d82871ff53bb682d8eed04f63e1286ad3c121a93f267e48f55040e43628b7c58f1f062f648ae44a78ad62cb224ec413081a1274253516d96be15c45ae5161a1be508c7c6515da1b2508c7c3515ba0a609ec7bc515594f62ec432b8bbca1bb0e947bc4fb5840e3a6c13d8fb49c73437471c499993323f728a7c6c90471451e2c294849ceb) (ReplayFast.packedGroup 6 0x91c61a817684432fbc2b88c9882ef163c776903b227d0596123863102b612a40e484f70c76114c22684590a8a090c17b929f0252050ca09807500f205dc5f78cc505ee0b3c080897502520cc4123858f0d7218440e480d10372103c7468165048e2fbc1f8806b01a208f40dc840f1a0205341e38221170e2fc45fb8b57159e0c94a4b87110d4616fc3ea87cd107a1fd42344221abfe088432384810cea29ec43c8b5a84432dec4dd89b717da2a545aa8ac9064a525c3519393044216fc3e887cd107a1b2c3c286430c8a55e410f417785ee18441238177186a32120bbc58f2076142c58c8a4f15d63bbc0bb867897df2ee45f7848117f93316b4e8c998ae62eea3ccc65b2a8e01741ea88ee8953072427b863102b6114c22684590a8a509c3549175095206a40d592211142504c68e851d03ba0f4caa388d10f3130d60ef8473856e0aec06883311c710f8eb4e958c82b7114c22c807d24424a8c229815b08b201f4910844d07c647049e0829f0a8a247c31f43e3853e056c1b384532b762a7c22c807d24424f94123847305ea0f8a239c15b06ce114cadd8a9f08b201f497281c92442314423982f68eaf3e3c77b827b20c5145e52784b7162911ce34492e5039248846288143024e30d46b043e3a1ea0f8a0adc45900fa18c40ad43e3a4da3b646b0415ba5ca07249108c510c76090c17b412f836203d4492412d802e04bc09683e3048a04fc1e2813f0e2a24042c285811192179c17b83bd0dae0cc466284db08e64d240ad44738e2a112c36788fb253e156c1ca801b07d239021f1c12d025e0f8c84087571d520cfc8a395a305ee0aec52943e3825a04bc2ec8397002e0cfc57c8115027e0c8c11f8cd9228e568c12482f7133a1604a40865919324c1c2c984e107e2474473e92a882b70f8c3a0412da28e04bc0968715067e0bdc19882a527422404acf8461072e08fc18a8f0b0266145c2f38c0f088a035c2398629280242ecab7815b209a4cec04b8deb23463872314d56f160511ceab789f4825b04b4097824505ee4de41c4865f2d025d9c094833115f2005c11f8f07026632741898a5308e60f147c5807b02823a9c0154249834e18a2096c12f048a0bdc1988af908c20e5c00b823f1f0215ec2c085e90bce303c1578ccd00ee01ec0d3812d0de20aec72082491ff60c8c22281711286035cab7815b9606500485d933b02b63b0a666c12906620ef491092312ae633341914f81847e04bc12282f702522be42318461059e36fc1e283bb0a2e01ac0a095730e0a0b348f786db21d23fec62890b901462da4b728a209cef23247294e419c8243dc17b49d798be433228bc3c50776017488a44a5963612941fd412f853a0b9c57c82f3047e118423182730bb2005c18f8291063a0c3c28b857b0b0217a42f393b32ebe04bc1db93e5181e471a097cffb08c20e5c00b83bd028201dc03d812f13ae4c3c1ea8443055d275e1f88f8b0142332499d8f391f02314a28bcaf908c2118c2ec8547078a0eec6e79281028204e403b8517276649dc9d8975e8a2f0eec23083970a2e14641c383831cee3fec4eb4e77a17239dcb3a53b7807a317a73bd33b1cee3ce29dac07b00554ece206907109c23bac67853b183724f1420f80be9c8b404c0418e449e733e5479c84ed1d113d4674d84031bcd36ae6d98dab07fa34a2003d379000d04b619886ed03a604b47a853a5a10210529d1c69f16f94c366ff8e63050e37ba47ac8f507d910569868414a743136c231539f99b20aec8d75399802200749b850ad86960d3485645ad8b5a0c8a6ecd07904fa409a6c9cdd91b2609f46af51a5a5c646949ec539580ee24e2130c29f0d1249b20fbc1f704c14e465be84b516d12a7e5eb8a89153e12d454c40c783824ec40634fe383f659b49078fe29b83138421f8dc085d30ba41de4109834606c40848144a71b082c7bc5185a30a4e346e482111ab94e3610a820f1ef1233646686950afa03b23c8c2390f2230ea9c5d1570779337e66f8428a70b371c7bb8213225506461f881909947328cae25357a6ae5862754c6e71d5124d638d893494ef077c53b435986a20d62636c6ad18d9170e27385c28ec706f43b1437786960dda785c31f1e153a360e48e8c930712e44c14357869a0d5a7cfcf9f2b013aa63798ea880cb1bf403253758b7216ec3b84cd38baa4dc466946238c462a729b8c385261d48a604194052452089a9b6cd2d0426397a9b3cf4125fa41ba9b1c07b00ee00aa651c6e919454d8654e84b717ed4d66b0d961d26af19bc3389132938327041e2535591f2092a9a9ccb504d12f5eaf68bd6a69f1154add51eba3d6495c11c5337abb629925c1cb83266e29c269bc15f011d17468b484230ba20e4a68fcd211a3e0a1c69b48d380b6234a9a6c02301ea11041f6534b8356316c21140bb884a55cc05d5341914e45a25c1c4b709762e0a124c249274d4cde25a8a68a66b4cd401b803d1bfd4cd674180391bdd441e8838f77202e44bc9028ee2a66326a48b453259352109a991cdc31ee6084c88e46dba1021b6a7b6d5e51eda09a2210c42105ed4c861818322a63b0cc49f95319a8f21464a3d53158ae21222989c2bb060a1bb2987c925084d446688c8f52a61b0cbc1344cd38056249466948f386460cbc47950419d8e09ec81c434186821c9281bd6f9206e0e74820530b850e)) (q (ReplayFast.packedGroup 6 0xcbc5d4436d847a090c07a80d10c0a113c09a811b01620384123807d02021a4c96e836d00ea07242558ad3086a4384374801708f510d608d86930f565b544ba8d25128210d43a0460581ea01e405880e1039205140948605135a0c3c151941708be102445d4605816207240a281290256038412380f500fa040434992dd0486175e5698f670f5512ae924892f1a0507162558fc0835f4d14aa3865b21c103d60e480b101ab58b40a440b3a782265a058c24701aa01f4080807900ea04e4059811501c20724494892301ea077c8808291038a24b4058941309be144418c8313263a4834135883305de0aec2eb83410dd903d606a8079039202cc08a8075048e01f4080813901c206bca0985150f4e24b422380f50f360cfc0dc831d263906be00b81ae81ab02cc08a80d48b9b161c7c885351f25161e299852f0a5a3e52239c4731ab514965ea8fbf1789145e28b8b02816702cc09f80ad802e02b2290c8150b1d11ce6c6827d1b7911ae8a2827d20b910f65558aeb163211a4527443b8ade5b6a1c8d133223a3de443d8ee486672e2c8b642d1ad3a32645fe41659ec60eac1cf8d5a82af37846a582871ac502ce06a807d05a2111c03c80750272072405990e111a21ba437886fd072220cc0ab94130a1e145462d88ee82af102447740b381660c7c05982f3002e091c03e81010392055c37793db22e60ccc67f415785a2111c05982910272055c17382f105e6091c03e8101096601e403a80e103920c3c068823d037207e40a6843d28261384286850f25860e4c62d86eb189a059421d8bd908e62d3c2b88b5d14fa2eb45d18bb3157e06fc2354473873e3d7c1038fd082cb42fc5ec8164887b07e41238101088e1344199843ba22e3de4adb91328667091c110968282cb44dc8a28eef10f63e1a059c24700fa0404168844701660cfc94f41018a860592059c07d01c20724123833301660bbc175801708760c8c35c84f70a421814080443b8392034433c8c5081670ccc19f82d100fa04e407081c905ee4c7400b843b09ee543426d8ecb087a20cc05985cc887b091cab78af515d62c642b986bc88770c8c22381c902ae570427080d1081206e468c8e9686670b4403e807902720724123833306620bac15d843b09b623eca0985112ad202c441985d68877077c0e4832321d209943cd8c5086670cfc09c95e501c2072498e8c7885a3091c03e843b2dda0b9c17980e108be0ccc21c843d2b760c7c00b888900f21e6c0e4807d048e11cc54f82d1108e33fcb4e862288e707248de8e74866710ecadd831f0876091c03e82f105e614941998cf3044211cc5f74525802e04e4070845f08760bcc17882e7048e01f4b7685250392161c54f80d1139e06e416888888a4b117c03e863b12ea161c292463b9f0a44fc10391411fc11496123872500fa01d40e480d1047a273c0dc80a1088a222404685d12ba510ee19f843a8a432d3481d91451dde3e1ca51905c887714842928d1d01c2117c03c813905ee4c74152863b087610f4322823d135d19160e481df04de0c0c76d463b839213dc35c8d1d01c2117c03e82470c76191481d8101228a3bbc7c38b5120b9191631d807d048e2d34302c2211d59148619f85251a3a038422f807d00f204e40e482f7263a0c8c290850d0a2a1e6421e860526f11486070845f06461b2c123895125ba1c943cc843b26f211c4322851d03ba1484aee4645839219123ccc45f0c76056a365c8e30b0d18ee0ef858723dd149609c82f505de14922c3c1c90882223c444452581c2117c03e80790392161c28685150a864f8c82496e10646149421e96d30c0b3c4486c458781c201f4123816520925b84070824700fa059482493e308be46acb6883230a4a10ec21e956f123629bc4444525a356056e0e480d119b2273c0dc844502d2149444440e188b2114c0ad860504860382255cf8d04063f9a070c587048e151422c815b028e01f40b2895125ba114c22686cb0c7607240a2814700f215144a8807d048e0594365827305321e64255812901c24504b4d40e19c5a3d1484b902d1d76038490c909e895704ac4ba83e309560ac23ccc1c9028a04a40a391411ce91b2e0e48145025204ac09281b30352051c03e82472c022b4c36586d10d9a399c3cc87aba076040484e47999d7a32243d546cb824a04a4b00863f0bfe05da2c3c2470a8a11640ad814700fa05940e481450252049431b86312c02489c1218177835257a20b2d17901a5056e229845902b63ec40ad845308b2072403a8079002e24b20adc54502b6161ca09813902ee114c226862b0c6e1a0434382f502ca072419193c1002e191233cc1691d2d1916191832f01a206e4479840f02d2229ca95458788b203560e492e501a905de14f817688f74384468879908f5055e0e4888f02ae22220bbc1650a8a18fc33e815b08a611640e4817725ba496ca0992b6895304a40a14177848e151487a85870c7e1494a2094f90392090c17b8421066204a476c8143035622840bb810107c6088477a43e38716188c2408bf329ea2fb20bbc1770c460f8c4d1416586420592239c473095212045c38a9d08d22b3a254ca7b157a11a45ad447396f62a5456484698b7e4ac20b2c1c909ee18ec318815b08a6113422c82470b1e059412182f7253e04a40a1807500f211a44ba8101044211cc77a446985ee) (q (ReplayFast.packedGroup 6 0x4e3c57446a78d4e168a083c1072a4122ce38786749163150c60546df8dbe4662450c043028907167e096910389223ebae86710cde3e4a419d36117a91eae3d58832825b091c096488985e618dcb5a41af835e23421e4c3c9256921e638485a90bc120ce1c096e71292109a3c5c78b04391f766ba87d50ea22024aae80ca8f570e0437586f92b2d1e9e431943285d30ba41e2479b936a109a3ccc59704511bfe83992fd1e8d1bbe01d935d26351b7e8268cea8d9722c458f46c7ac5e22d227cc70b0d8d06862608439034213e437895a08d7b1bb415d8c1a84bb09fc12e46b7802a007403f467b9502175c5394679835604ba32dca7d13b629d42618a628c8b2e0c99b44fd89fa1f7231dc2bf03f505f60de809702f918be61c896281a303441098dfc8c5315cc601461988722a7a30bc0470ba118162008e248baf12ec25a8a788933118c2308c0f09c2126421c8d2a8ba3150c1b8451d9dca44cc1438f7889ab373489983a321e511ce53f8b5f176a59745e14469a616376a21ec42b22a90fd62d4867a858b2bec57b85a915e50ac636f867483930b1482f92f28367156c1c940f1a9024eb41ca40d5aaae343c07840d187ea36aa056c2730645021604283d0813b2a8453f857114f901f64d890691f2a09ec77e4079a8ee45f203ac2331951019603a80ad0392045403c831d062602740a28129024a09a44b284dd03660c644948321187e01f40b88065048e08f400b93d90562020406880d5036a41647b786b70c661a1456c40d5aca2030428a9675222e5a0c4e690dd2362320a068cad32d2e035204ec07500ca05c406080d1199230ac7b4809d0e921f944468d0481a302b406880750272062400b8c54883b0bac92491bb0c0e3a4a110c39d1d99063e6e688e11b1d05de96b93fb1159056e6e68d5d04fa363a078d6f92aae2fe4239827d073243ea06ac58f15a62f6475e858f2076424203ac0d501a2056c0e48c5101e2063c06a91f925ba2c3403e807500ca091c11e92c301fe56ec0fc86e70dde163c26081b91752211c0bb827322de0884b3a9699074a5d9459942218b1e2c9cb4b8bd9193d05de09281772c0204c20c7c0d502b607240688c5101aa034412180d500fa03c403281c90442107437e86ef0dfe06cc0a2811b11e64efc0c7441d8442035403e815b01e201940e4824703722ea44238125087a10740da84690c2e135431b95a689ab0c8c1368cd888d34efc318871311aa1be448080a0887b056c0e481b9024a211c06a8ba9044201f403c807501e2019412384690ba2063c30b83e109a9063e123858f2ca21ae418f8ad32d2e063a110c0f100ca072499e82210dfa1bbc37f81b327ba23ca110c06501aa08f403e807902b603c40e4824703722ea44238125044210742b281b50ad618dc136843d0a2b322430c441d824a1a4c31b841c8443088496884d5802e0ac2110c58f2a5e3164593822088d3163c9a28c59164e3392110c58f211a0884848441d8d26489c318960102ed035607881c901a906a6b4e8bba82b703c40e481a902b62c3490e8145023647e430241ad84063f2a0adc24301e2056c0d481c927b9056e0ad807d00f201d40d681ab01e201940e48247083a15942c784d50b16145433c8d430646023411e849b217211a226ac51d0ca219e49df8322893726f49df441d82b603c420e86930c62181220ec06502b6594403e81ab035203c40e481450216181435c933d031e5a5c85c8ad311663a320c7c24701823c745ec8e31214e3d24994900882b74874078c24302b60a7c0568139039203440788c5103720bdc37e86ef0dfe18c447940f1847a02b40ad829f00ca01e403a813f0bae0c8c46a8f0b0c6218bc07882f7135e005c473844482b70194056813f02b6072427b92dd08c2091c03e813901a208f407f91730b1e1bbc00b81b90cf20c8c93b827305ce42e49ec8bd92cea508c7bc415b848e0194056807d027204fc0e480d102b609ccb76831f061e59440c781b9199233cc7b48e6b284630dc62b9242831f11846a892770819056e11e80ad01a204fc0328461027207240ad833118a2063c6d19569135e436a0adc0ad01a204fc032846108c601f409c81c923560bdc331849b0d061a2c26a832311e616b4197815b081a107445444d588c246ac18a93a109aa2d0c0dc44d5a35649dc85c8628893704fc032846108c604e40e4931d0372126c26a86d30c0b0c8c2ebc0170cf11356230931d1df65ba4050449f893e3aba234ca8917a62da42348ac4894709f45fa447b89c24c1a21acc0d1846238460343ff937a5ac21b6c9f7047225dcafb41018202390c73883ff1cd9040608090e308024522080c4050806437a070c689208d02c620880f1011a128c4e8406580ca045405880e10392091c981807d02020c7418c896509aa11ea07ac2b10e820512032c0f500fa0db403280b101c2046ca0985110392245463d814480cb03d403e836d282614442868075016207240688243047a07f403284f72b7645cc22a86e90dce1bbc0a291bb205605da032c07d28261454288850f048e040403c8075016203840e4847b0216113c3a084350bae438446888ef035e316c032443584de10d468c45d7826a1a4c1628ad31a7e1eaa23dc693028a04ac09485d686db181422a810b023603d4068836d081e10d603a807914ee077c746808d26f6) (ReplayFast.packedGroup 6 0x148a647c1631d5532260b19176990f058c9154c7f82c6435a63dc1631b4531e60b18cb48313058c0c44c7182c642f2637c163192131ae0b1908298c7058c76e438f82c60e3a62dc1631ccd315e0b18d4291f7058c47d4c0f82c6303a62ac163199d30160b18c0498a7058c6564c4d82c6321a1fdc16307f531260b18c489873058c61c44ef82c613ba055c1630155156e0b1855a92ab058c4aa4c1b82c6306a60ac163182930460b18c109813058c6044bcd82c62f32423c163108d2ea60b18ba895b3058c56c4a5382c6294a304c1630c1127260b189c89117058c445481582c620522b4c1630ad120460b188108e07058c381470182c61c02071c16301c51bb60b186ec8373058c0dc4c4b82c632aa620d389087259f261bc163002e469c4458d98986709d41408eb49863058c87680231e7930ae17789918caa1c6cb6881cd13223dc23eec1c10b7a02a43ee8252983f3dfc59941f78ac207da60bc16319d21b341304b23837a06fc588c06514092b260b181c3162129e67b394070a2926ce094801884cb00541328f269253374c31886a90d4a4c1a3b4c0450ed119b6884934089f32b945828afd21a227c213fc40301ba09fc19344a1880205e456444358b924e5c90041998a8624a20c0c4b90d3e05540df87d50f9e1d943fa88671b5e0604591849109f248b406f819886630cfc7154259896e0962197c88f0cda3d120b1c32f18c6058c63f8205182d058e0698162865f373c21a416382c612841988c1f18de33241978c4b289a04fc6578cbf04ea30cca11432f99920cc40b18c6f1866561468d832f186232ba198ccc9185600ec03291df19e617641d2833118e2314c2018a788663081c63f432f865e0cc4a2744a182c612841068c7e894331fc1028c6e82c7058c21ac06523bd058e68281630b2e32520b1ccc90942058c67985d918c60104a2684350086246c62f85af1e0a04fc4d944a1880630aa21ac1631992318c020944d18fe0cc40a584a1053a53c43318205086929e62cb85ae82c7332463f83312cee058c25080651ed2477c2ec8a79186e38f41018c8e986f31fc1018cc094f33da453c8cc882c73324b3b806523be3da42ec816314f3314c71e8c7082c73da453c8cc8814306ac0b180a0986b15648d94c2395b21a52606c23912ee54a2603c7112ba92fd638c92de97e73b540bc8e4e8847249421140fda51603f25f8c3a722512d460188b5080f3037c03c4ac5837e516a511d10d226a0ff473148b7a04a288a3cec14122e508861108d448c4f14d4313926311191da602e83b500fd1cf6195876923850bf68a8879c845f16fc11742b18e1a22da0bac3310cbe222a0b9c6d90561056628c959b03fd03660228ac4809b020c29b834b0b2e05d40b9802f232616bc43a81590e121f6c06191632a7a16fc2f1885d033a036402682fc87430e8439e4bed856e40125dac08b124a0faa1bdc37b09020dfa5d6c2a5184d2e2e14c94aa84030a941004b5181ba17d4a5049d181ba4c5a4bac77b007a0a1ca0646fd86a22742317c6fd0c5d10760e5841c84c71964131401f803e2d42074c6f912e9017e02f80e88def05a418543798dee3aa21a7c34f21590d661bc835896bf09cc75f4b55802e453a2d7c5370b5d2d4600893708a5f14bc97b49278aae249a0b2c1651ef124b60e1892c969f12cc2078a9e835b06b47ac4b4d969a1c443858bda969b2dac3848b6e96870a1c8724adf8dce57a2569d2272ed6168a564c03706c21f943ae86ef001203f2562c05b00fd2afe022807e81a701940694a9584ea415a034c06918ed29e662095851a1529beab7851686db38ac0bc8eb880c327dc4bb806106d927460ed9442939f495c16346a78b9e1a9a4ded24712ce46d2249c7190d2104be032824a820f001492f93ee817f06dc17980bf03863dc418986870642041c0979741137a324c24949bd836e2366032972e825f01948ef8065002e01ec03b88df038624b40db82f306420c4c7b8940705ea02fc466812f190e08d4125412f88a6005c22484cb253e04bc907946e820f501c0f38c7f11b201ec91a89bf119a4f6447c920f0882041a46cd1571f62114c1e048cd8386005c03d8077027206244964107802e06c497280b9016a041c9da41b7838605140a380bf0d265dac7b881b106322364a96845323d902fe0328017038606dc34481471ee21a1405f85830632092c89c88cc836f06dcba081470b6a0bd4032824b12ee070c05f8f7106264f9474e93530d065d0c2c180172a5a124c37986c90c1e111c09382e8836f02fc0e18f71252e06dc671831911b301944e241b780ca005c03d807711be070c09c91df037102fe0328cf705ea02fc05e824a817f070c0d581b725ca2724032801706263dc467b82f305ea1a249dc89bd0d161a0c167806b014615f42c180bf046a15a460d956f15d627d446c8b1c937b02d412549bb80f6162a460c0170c1223024dbd15318d526d66fd8e0c9363369c13e8d88935f4a9c7cd49ad807250ea4cbc1ff0a32369231dc6f10dd2270c31d49758dd20aec20a42ed8e3a0bb46dc48a1834606c4450495198b2551c96b49498046004c61d411f84ee037408f49418296163a497c285064d24a62ab83b30b15246e03283b70f6523be91e858e91c71e34a9e44ab825212aa03fc06500fd034eb8a80d291ab4afc12948b595be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154467b80ee99df01dc03d8c7699af005c4d497249997177c9269272994f244c5354c99ad42423264bd56f0546142a644c01701ea072c1254c659e82311e97e8ffd20ee481c71349b19362355a0c3c55929bd060e0c18187037130f602092f8982300fc01e9552980707349e341a1898206825dbc71312012a56387870b180506562fa80dd03292a3e0bc82de951b32a4644467b8dda0c1460845d78bae19ec25c84b71739175e5ca85d7176d21b614b954e90d70a0c54a455b95b2156c1e0486390c621ac8b1877d03ca3dac4368f2081fb1d1c3ad8179080a03f23d4c7a904b52a2e05380cd25364c7a4a3ca8b04063cc47a98f7d128e3a0a545cfab1f8e3a444a38fde951337bc76184031dcd2a1e20690b905bd152e2a59196950b58046204a838fc630f2539c2332cfd29962fa80412f09292633f8c6f086d273e01d8035008234821cad18d072a157c4e74a4384063dd24eec5431159177612682fe85bf31942ee8a8b15122c3454791f914ca56ec25984c105be1a7c54346dd81662a7a16fca8900ca27740e0833505be2a1432383250e1a0734171960b0f9a1f3c40988670b7e16f45218a83245a292408d891524650b7e16f85dd992e2a3216fca6505be2a22248c1cb02560bd4b9b8ee119ad0b7e57c8491188a177416f811b14911776248954100d63114545870f00ca277412986dd0fa21f4c541887310b21eac53996350ade1b8c33a8b0d02362a3c30d8a4889232a2c0e6870f00ca277409582cf04a61f443ea87d310e61fd442c85dd0f564f2453996350ade5b1c37186e10bbe19d452180bd108e2c34623814d151e2a1c35f8491085611dc11c45dd80ca277454582cf04a61f544048751039a07040958a830152544c36e949b0bba0dcc0358a7326d637444684c9781fe2a2236ec1c10152226c90189870dba1d2c5468801265622a2632caf9151125be0cf896e9887428c85441c78d7e071a620cfa7040e40ba105c20b1e2915460e581292a0107c62a881f0819f019400b812b23b643840a2805d1076033a61cc597276d0eae1d283ab1add30c661883a7074a377a618d0e3075636ca60ecdf91bd609ec70e441fa64a107a5e5c45508b21b5a5aacbcb172d1b2637686ad18fd1af675c909510f6422a32ed6f925b240da2ffc0332c7517f66e686bf1b95170620a8c9918210dc60e68c5084d705bc5e641df8bfe17f452940eb80ca03ac18a829b1e1503ae368860305320c5413586cd0a8a077c27382c30d7a170413780eb053605140e581a316aa092a0efc6d50a8a180c14c831504de00542e081df114e5934011952b06e21b243688c3104d647ec8bf801d2c0a197407583c30282304a1b8c40f06e119762e086cd0da22b648e745c18c060a6418a826f04d647ec14d85452ad21b5436886cd03be170427386bd0cba00541b88023183a0ee40a34c1d83be486c60e90f68cbb09ac32e81df0b822eac1b3858d1b7d0db61b6908e938719544aa458b8a822b642c541fd938607f2616c2c30ac207fc430c01d1829100611580030d91094620082508e7b100439e404d88020132420c40124d120fe2009166907b100441f419d8802067239cc4010e7120d62008860906310044204813880220f2273c6d10d9a1bb2272d29719e912fe61c81fe897b04a456444378a82302415744338b2e48a2218c6e90bc906860d086e9188110066838401188610c4219845119dd10ce25e8c2d111a1f6c406843109ca139c219843701ae329c5c582f90e52325a200c431102633bc2248c2d097a0d6c272840119f205e425f88350fc230f46324813985a12f4b8688130fc2223468344bd999630b42188453086211646218cf91a0e05e420284e5097e10c425e883098831b9c620484d95b2163225ec80d2e1a11346774103874a040a218cc2d1a1a341c2188cf9097a20d44269425192d10c66868d0718ca346c665803b0a6a100c8cc87e50efa10c467788390896310a68dc431088e33ba218cd1b199610c467c8455188621ec6324431880a10c268dc03b08065c4a25ec405097910066168cf90802332a687c71b12d91fb601d853728e10dfe3f6837e85fb0bf4441425184a21a6c9b94d0b996a3f1a3a2cbd52dd62cda275c07b00ee1d142754c178632092a130c2610da2305a682d4ef04662052680c6bf135533fe79d84031e9533ceaac8f5c883f4b9421343938726107c4234ceb8022006c9ca4ce9807a45ec0f24ce59d820e7c7634ccf822a3ec24c1c1bd1305124e0da864f092533362db92b09993186c8544cc58e1e5ccc5624cc18d12150c65d8715197f16343668ad899771a242c74bf397e643f2246cf3f1e8612347a34973997625cc774827b20ad25ce13e8972995f14e465742ff82a60bfa657c5351e9932ae6579698920b32ac48241ad835a383265ace1108063f724dac1ab093e544428f903e835b26d40d64caf995e080c1088fda995f4e347844cad995a080c1088fe8995732ac10182111c2532b67c8820b1e2532ae702820b1be5058e6f38de5040e37c2050c1630141308e0b18c2297c3058c5f0499782c6265a460c163118123360b188cc81b7058c06d449982c6126235ec1630d7906ce0b181b29953058c889407582c601d264fc16326a512960b184a49933058c98940e182c60382290c1630a4132560b18fe29923058c7b6452382c6) (ReplayFast.packedGroup 6 0x241a0b0c92316d22df414f8aeb022a2f846be95f51bfa09ec18991b71691057e491815f06422e220afc49512ca0a7c35c944102be070c08a818d02c24e045c581ab245e0a7c03280171f620e3c46688d30a8a10820afc92312ca070c08a818d02c22d2424a829f15d61ae4a20922f16fa057c0d582cf278e4a7c466844d16b649fc3518411272112564918965053e2bac167811503863dc418986310d121a1c5958b4917121a846c6818d245e05345be8d0d10de1f1c5bd87f52a5a2df4ba88e4708564a3424a92bd2721363649183131692070c08a8f711656132c2248b7d2e1621bc5bd4965924604540e18c3f16f625942658b7d028a04a4595831d15d60c4c5a482d310dd36261898b488d472e2413986a3170e3344830922d0aea221444388730fea19d433995bd0c822dec21590e08c5318a45e14d3189764d0cac5436f92ce0dba1fcd0b71a62366c6ee43d187f20f42675c01719d535d693c81df24d92a9eb6e823b154d355eb2191cd268d1a5e9c191ba8ccf199c165462f8a3e198463743d787ae10321c3d2450d2d05d61c38175194636641b5812c846f18bc11b497d90d625f2616c6e9185902860cf80a099f714e48cb4cd58e1a4a52611c651184500deb3b803681c316140704a958e222a525dbc631176d334e0758d9c8bff01042ff42658046099200fc01d003d330e28c8dc0995b04fc8d249bd807e468a018c0310325233e46789bc8dbf0d6c36f4c8f866a394211bc237191d319e4358dd88ec332b43b0410f802e043a4a8c39712a1072609481c882ef0e5c0bb43018602334a20ac415058619ea142c279050a39ea621c7e306c2433a56ace8304223b921e9c3d30175082e6218ad50422082a13bcee920ae09dc4b94c3981c2492a60fd09520de56147a04c1583ba14640ff851f0c0633ea4bdc33f07b325ec43583d91c112f5e19f8e3095ab37b47c94ac7802e33bc1854a8ba0da43fa390ccef243917ae04a8192885b093466c4359885a0d622e5c1f71595171e49182de89571a6436241f783ce25da0c4caf90b8e005c0fb94150bd208fc12281470312185c73b8bca8313505441b814708aa0454227811b1e3a590c847818722ca2a7c0c490d483ef20dc0fb845926b22f520fbd185048e32ac469836b0b8e07bc41b81f716061454a7c8f6683ef461402282471956016c67b85d9002e2f5c4698ad506d6171c2f58721106e09cc0fb84bd1666424c75c8f41187240020fbc24712de33dc03582df164608fc97193d9095607dc14c808f26b20f1c5128ac715162f222e3c5e7230a179c2e585c725c632aa5ebc8370f5a091c1228f072e2a36fcb1f8bab983e3c72571c0af03dd2b564d49240906f2b5441b94150c691bb64088bab0dda193cad34ad5aa1620de56a9415028e20dc56a941504761c7422c96b505da2c6cb214ad5906e24ee38e92272a6a08ec58d8caa906f2b5441b84591276489cbb5971d089a03fc4b781b708a612b416f8dd317ae423c7bb8ee305022c0a56ac83708b250540a348378d262b8c56a941508aa5ad4b6896e1089e435460a8837211d30569818a9e95c703fc5814ad5828e034c349493b92762926a0a89d78c2e051a49dc6930a8a1164a09814689530bdc0e684a89243445c3b581791ce9242629e85392269241eaf98aea8d9324ec71f4667a4921964a61465d867a4b1c54a41fd8d9a1b44629807503f913fe333883e891f335427f40d581aa197413e90fa87b309e46fa41898de2330c16482970a4503b6a118ec92186439c902901281c315e42bf8065002e0f643418a5305e61adc4aa8e650a3604e417a80ed1076034c38c832303121b24013955b01c1009e01397248313104c24e802703110f6603280ed12de1adc2bf8579002e146c11f81a72dd60f642478ca1061e319a1ecc065047e069cb75857f0a3603b435b8719182a24842bf851b00ca08fc0d396eb0e321adc60a80ff01da034c2bc801707b2292485c840d0b3f145458143d980ca15fc28d80ed10761adc0698719002e5ad4278849312da478a076c13b026a4f7c09f83d90926019438c80ed008601fc3d981352da604ec4e4883b0d6e034c08a80ff120e11ec0b6973c87b3010c03f813b139215fc2bc87190cfe0f6428f8c6f19e2045448443d98af21c6400b81138bce10da076c11300ca04fc021807f027627246ba80ff07e2016cb7580570f66034c2bf85790e32176400b806b2bca03b42c983d50b3e44e45248245139e0f646918d6f2846275a1ecc3d91aae203e56a82d715c50f6688c8d6f1cfa3dea089c0650d6e20ec09f804300fe04ec4e48d75002e044c40783d9061e05ba6bac0d3081935be4358d3e939f273c02080391c753566179950a939f494c7a9402f939e51b46ac802f1bf1349606d810e924b24940158d2522d1358600b939919f24cc26abcaeb13ea2aa60e083370faa1d44901882d155100de8268df9006e39fa6a5c6411b7e159466245c184e61704ab74d438382346a695d3c51a4b02340dc48a78c56229c4084d1d8d7226aa68dc70b2e763682686c6a126f9265e0a9937c83f30adc0fc442380ee042c67c842283f301dc0a081f904622f84677899688fb0f5482d40cf8256033c23e49a9935233da683d26b212509060fd824105ed269e07589a6997b0e6465e929127f933e606d874099eb04a4aa440ef8396)) (q (ReplayFast.packedGroup 6 0x1504923812904c20b2a016c059084646542aa858f00ee1504ae389670e6600b448d8065002e0b6c9cb903f20b603b46b0930f2696092c0d88d7d269a0d1c17891af280d0b6e02c84230c22159459b8bd317aa0b6c38686490cea21dc42c852488470164016891b282a198c34486371606108c31586310c6e19fc34286890a82005ca0a923d02520b2c609855900b6069c1188c6b0c6612f435986ad09c25842211cb3705a641bc846907b1e8201041cc835f08ce422c22891ab0a2903b64d4903e80b3016408d806500b203b4178824b282a0bcc211823505ce0c7418f83410931108e5f0831f1aa103b6016805912de0a8c67b8017282a0c74187831f2d3e1184840975f282e023c015805b00ee337c2c7405980b200b4a0a8065027e05042308b032ade420447b91ab067e4d545464059805a246c0328017282a01ac2b28b03050a3d9c003908100b201fc67c842301da47bc22d8e2117a628845e296ef06362da2076ca77230612bc2258c4e80b301dc02d8059003a06d42c7842904da0a14581402d80f600b4021859f18e62c0c4b9807b0b1e167cb5a8ce3008600b4639894720b200540098065282a0a8c376871d04960c741158b972812297c09889270916348c70b942301da481c807459f80f6163c342858b111225cc03d8541181631740da8043002a09b42cf494792e6010c03d802d0b1e06d400a94150c621c4c34896b50caa26fc188826d128d25ce167807b005b25cc2c796eb0cc606d4021802d002a26ac75c8e832dda32ec1368ee911c23ac24d5c58f2dd650544e8906f1f7a307c2a089ab211a5aac7808aba93a3163c46c89ab8b1e5bac0da804301a648cc4d58cbb0a8233dcaeb82389357010c00a806500d6307cb76957b04da55bc27c49738b1e010c069929718160bbc2a090a086930d9c1a449658b9e338c2e98632836f04540db492d8dd613ca465c64f0c1d0046008801b03e6232a483d37711271ba4942449f9122127c85c4885aae610d205fc115017d21fe0e493d88f8b054c35088408f3f34ac206478f81ba00923c1c5391aed19b68c28c0b2c8514ce8f28211041e34ca012c53300490ad625d8930847b19b481f420d842a083415a4133847a04ca0e3c27d20ce00cc0f287730ef21ddc8b188511096071c72e8d011cc1071e13e87832036071c80b4783a1620be468e83228ebf3dec6ff8f211eee3df4a9e915f2849026e3c1855900be3cc43af8ff31c3e3ac42848083240e54f401c813f0f2a458c6c787470fc6212404d8cfb018201c42ec81330fda0984a12911908aa41423c1c2b718c234148b2475f9dce415415b86a3abca1c0a12ec1330a7a0a1c41c803d0d461dcc3bc87a510a209743c1875f20aa30bca779449223d1e0e70f8c2f29de512472c475f8ebe092c8b285d9056e3fcc2848db08ebf08ac9038ff30d8b0adc6308d0484bb309c12e82a505f253c48b283230d061a9611988fa8d4720e43bd875b0ee61e948b182870d461a9480b8e5d0b2e3954a9e82f904564bc48b28bad20a11a9641c877710961de442882870d7e225428089ab0a0e198c44994ef1c3d1a8e730912d02f200122e0cee31dce37bca128ea0826717042f3813314a6205415f82f6826717042f485e70de21a8c099901c8d475cd4604868909ce18fa099c5e70ab2017c2da81dd1cc6242489a86c503061a8c42491632a7a500c11582f922ca0c8c09986cf0a521aa43528543260d1b16041803903aa3ba411f9165251255cc15b804b21e6415c76b834d13a117061308e63203a44d4125875f045608cc36286e7240e1704ab7801d291d1d7e13091351cc6092c682822b0d8a3b5c90346c584c2398c484822b226a54f48b188490f2a1f8c9038273027e37341028fdf0b6a156402f82330d46205429091f5072e1fb486746a383060cfc00b86f10dce1a8c09e88f28d471ae429485fb0a86500233ecf7d1aba3dd47bd8dff1e421e3ca9e81d901061e548b187e310924ffca128f531eee0ecc22384551ebe3dcc6b48e828cf33dec97e90cc850b34fc6b7956684ef25cc13b8283050919ce7f592748b234f6420a81c889bb05240a284cb80ee33e224ac4b32b750dc690e924f06e10e3e58f958725b50d262638590831b136c49b8dd282c3382c71182071be9057e190892311ae2df40af8965059e04540e18b8902c22d6c18e8aeb031a2cac1778b8719a24184774857506262d2435184b327020e3c13d8348871f2d248db90570f8609bc439867d0ce62dea1a4c92305de2e1c5ad857500ca28340388aeb059e04540e1821f0f061e1c3df8877236e3bc4339824d0c822dec4ce93c711a6118a0c6c92312ca0c745758b8911ae2df40af8d89059e04540e1892300aa21bc9bf8b8716f61f1c09593c72e165b4c3fa842b0ed248dcade416192462e2446b8b7d02be259416781150386005c189831d16922bac0b08b871ee22cac437937f16f61f14329812b278e5c2cb8d879f242a01ec46697010ebe2e120b0c92306262d24350831d15d604540e18ceb12ca005c02a8b2b02525d0403d88cd11be24b46dd84b309962da49168b7d110e21fc3fa87bf2b7a0d248db842b16e6093433c415f92ca0b3c49181150386184414f8495170e057c259818509be132c26e8453171251048308b7d0d3e1b14442887f0f6a1efc0b0974302862dec0948b2b0626) (q (ReplayFast.packedGroup 6 0x15fc2bc88dd01c223143aa814b0b4610244eb4057872e179c00a826b0a864cf41888247029620ecb7e82c9002e0f9c38a890108b611841f688fb0276335c3a0811b035e015c7498660862300541358af9072e179c123801707ce0b24b7e8543267a052c35b883b0e2a24041f684452172560418886f10d9e033c09d846286231b5c22583111ece2c0a135c397002a1c5442686cf04d6104c069964284d70e5c38a884d0d9e1aa435585e7059200541cb8a49048e052c231883b0d6e010c09d811504d50b2638a8541197e005c46e8810802b103c16485e7072e0cfc00a84c90bce005c6318715072e0b24207833f002a1b3c426854311f60f9c1c3845f0cbe0c7ca78445f848e0e5c2308445003a1adc0bb43878bce005c6318715072e1b3c426854311f6155419f96fd027e0a7422588ad253e04f4b5c9511190d005600b8c6307ce1c541c386d7248a1aa400a8463095e0a744ce4015adfa185c2e885430f5a117c00a847f0889103e1cb85e7002e318c38a8541197d0b261cb933d1982179c00b8c630e2a0e5c99e8543109a1aac26d86f12dfa0cfc164831f08be47ec4ce42c9895e0a742104187830e0b221f3c5190a3e1444624945487c309344cf43818d5e489a16dd2450d210976125822b200e429471792071e8d071e095973682d7025c69841698db21b842f140bb8036008c98c89630026019405d809b0356171405a855904960dbc72995e88177019420780230036004c05d83231a321bdc2e280b50dce1bcc2ac941881771a941b7409b80ca02ec00d80232632023c0b4816b033e34dc4b1801306460dbc1158233047e071c12e88fb013604fc27a82db2a1a5bfc5ec8b97093e56446e4436f84964a24b2781ee838f288c02c8323045608cc12e88fb027e1d7c48481c684bb0c8c47d923b04b90b6e4b18133002e22ec47c822b05b64c64191836f11f648ecad1825c85b7258c09980bb03ce08ac1678065002e09cc18f829d05e60564148939b266a050c0ff91bd00d644e4286920f088a312c27183910e0a161c43182db00b250b451142db85be22dc59182db0676226c3e88bc717921e14a43436f92c604cc05d9319064623ec91d825d089e04fc42283c284bb29bc8834133853e139c191409b80ca534461d801b12c623e411d822b002e04c413085b52dea523c56482e705de0dbc8fa852b0702346419188fb0ebe04cc12e81c701350e0639989670b1e04c40468703077a0f9c1c083e111ea11821f3cc7107ce04c44e085411ff512fe177923311b112c67758f0d2ebe4bd2257c2930a45129e7318c7d1bfd127eb249124836701740d94499965619345bd41138bd2044a006c7a52a1217d40068770892f35746e6828702b6553c6a244298bfa371a211c4370d0a4aca1c9c23118a212fa055c0ab07250e6ea0f921d18a90d3e7cf917e868f14fc93e8ce90ef600243a3840326350a86150839b1b2d0a861ce83a92085068e18795e8826303b401691f900ca005c1258131016a248c0e69285161a1ba43758239252e31449cd8cef064504c609880ed005a47e4032824b002e068c02d823100f6073462b41a3805a505415090b90346171a150c0ed076e00b48fc806504964e5c4a583eb047244144b341a3826203b401691f900ca092c1cb94152172068c1a78171045647e41a3827305410d3e8fc80ff11262eaa1a3d0b918c90b2e8fc82a1961a0c8a0d1c0ed026200b48fc80650496005c0d182a1008601dc0e680f483474eac0d1896504710a8603280ed005a47e41258315061e0be4a0a90b9076e4e5c0358f1d24da3d0427c8eb9050e38d4806907913164222098c0ed076e00b48fc806504964e5c1cb8017282a01ac2b282cf027e04e43ce80ff124601ec03b81cd161a56ec483870512ce00ac25983eb01ae42e45438b2305b62b2c0f382a1005a47e43ce86e70dd203fc00b941524da267407984b102610a8685c8b2305b609cc01b82cf05220a848f882ca85b72db45b18b6b12d22812165d0b9069e2b2c19d81d70fa21f543c28765043e4bf40f287730ef61e9462182cb0e4e014c0f69033184e3b02165c1511c8a518cba9817e81db00b406dc0ff0b1d00b60168065282a42e444882cb01b6008c16d896707d64e5ca689415005a42e444882cb01b6008c16d896707d64e5c39980650d6e007400b84eb128a0bc42a080ec85b70194a0a802d2172224416580db0d6e008c40b801d002a005c16d894b102a2044b4b84eb05e21c4c63590bb0406342a178ccf92ebd0b6e46c8c88859701941db8fe520b2163c41d95392e15036e0168065002e505485c889101b606d482c858f1076544440b83eb11524e5c12581cb0e3a18242c584a681b7036ca0a802d112242e428f95110e66144485d801700f601dc17881b7176a5a5c5d482031a164a5c60a897120e1036ea0a802d217642e400b80db252e342c16d893318e20b2a16dc02d282a259c44890b92a2242ec00b82f10595036ea0a89cf005a42ec1cb889121720b6c2ac81a7272e127c39f8a7304620d1c4b3919507d60f9ca0080db0916125c5f08f67151201e461090c4868f069c02d9415112242e400b82ef19662044094801917525d7a16dd6eb005a505444890b9002e259ca8882db05e301ec5da8be085b750540168d0b0597080cb4b40599c3e142482a402d80b2108c01691950aaa) (ReplayFast.packedGroup 6 0x4324205906f06864a94862876f0dfa16ac12d8549009608047e3440b83163d4c29c81e50ef22144663829d067e0c8c86386b90a5e0c4431085bf0e1a13fa1a1cf5304fa0b9476180390a7207943bb884b284a112c86442e59ea60a1c903840b081e08ac17c834305ca107c59f9034883f47ec148906f0cde431a172cf5310721de442882870a0205c47a988390ef21ef414382f90d720c8c45582f9206a1b2ca0b8291054a0b94837440f9ea621ec86243439ea620e43b987a5067e0d141a1831b062e41bc20789752189103e7a9828723f640d406e9509054a0a9c7e384a51929102e7a98287138e20e2204c08326b654f2163c7812a7901ce6cf907b1c56341c8478455088e3ae4039908a830f061c16343e789762a2a076d5ab01da56521dcc8251e950ece14082751d6d0e1e2998f0286db1a4c9ac82850a1500b618d813f008604ec03286b70f6601fc02d836d09ee00b403f805b0d6e092ca878c3a86db019400b824b113230ea016c4db08ae1154016869326b231645dd416f8d6e2f3441d816e8613597c8c0429b99fe37da130c19d0f4208ba127c3672221077e6af8dd71b0634ba033c067015e15040ef85570b1a093c0a38459029615040ef806722f1093e2ab891b01c226ea0efc067015e15040ef8147049e30e4605424f815e077c0a380d3049e3f1c7eb8e111fa23ef47848e910a7e0e6414089cd02f249bc7ec84491fa9077e0ef829b00ce1164057826112810a6e0338459049e02bc2a0804300fe016c6858c5d1f8e3f5c7e88fbd1e12454c1cc92fd04ea3eaa0efc06708b2093c03285410536010c09d851b03be01fc5e688110d0a19fc02d8677061211447e38fd71fa23eac7848cbd1fa90a6e0338459002e02bc2a0851b12821a1433f836d0ab2302c652823f053630d21b6c0af2c85098633f93be849f02bc12781e72c85093e0338065015e1504069851b1076098412780e110221274098424f815e019c2a0851b04c2019441d80d3002e5bf42c788e915f2093a130c0652d762284213424f8a8216342aa8a532dfa02bc24e83eb21722d54521908c8227115cadd4067849e116412782610da21b3456c8067002e02bc8ca85e70226168c265814a84c3019c12781df8a82046c93681df0c7d019e33f86850b0a15f4127801704c204c40338459077a114487c8d5684c319fc342857d049e005c319845708b231bc205424f815e051c1278585026219fc342857d0772005c3198c6f0819093e057814700f60edc1dc8077072e1504130857b15f2093c12280af070e070c1d9958111a21124209889116660db416f43b3848a0e1c0e1854119a602bc67b85e70472005c2f484371812051c2a081c90c5e1984678888b0d5a49e4139840d21722d3c5d584e10dfd0e1e2f380170bd210dc057896f19ee211c6288c570c5e023a130c0af19ee01942a092472b8e271418d831724d902be130829f015d05d649888da82cf22cca2f945a815f269c122868905ee04a400b854119ce15ec0579441022502be2a082450d120bdc0948ce7015e005c46486d50af6366461b82bf0b26116409f86b9072e17640178166815f1b542a082450d120bdc0948ce7255e05d4122868905ee04a41f38143037648848a686890aca184416786d50a82091417b812919ce15ec00b88c9186e190419b87d110e622cc15f8d9924620c5411f8593015e1ae457c8397054a17640b383b3089a107c2568387106634420b3d1d102ce4aa20bac2450d120bdc09483e724621b542a08ce70af6005c4648c37057e36642c981750d722be41cb85d9229a4b5420491d102ce0194b2392a916d229ac1d9844d080a025c8778a08881334b46ff82051c210f9e122868905ee1b542a0812919ce15ec00b88c9186e0afc15282cf0c220ee42098af9064222445b4838785be352c3a240338066317a188c5391cdd0b6e0e081bf13c90b26054826b8b7a47645774191982239fa04dcd4104f6362a033cc6f0c65006e135809b0c7655cc18d854300ca092c03384350b021c545299285003606445cb409b863e09ac18d85430a22143c0ee82c912660bdc15f82db046623ec18884630ab2017c2da813d1832026a188c1dd12660bdc0f9874108c50b6e119826b06360c7c0ee85110a1e0b2449982f7057e23ec2a1841285930b2411f823300ce09ac2c78713057e23ec2a184f31122104c5cb42c9863e09ac18d854305ee455c34188a9046623ec494426b86360b242c0812f062a144418f82db29860b242c0839704d61ae4188822b0a863d04623933b07e2409c83c813109450c4616d8511062a0c7ca61828485b70b242c0814725aa04c2164c26b0a860b2402b9697267a2c345cb42c98b1e1c4c16d82c904d6150c033969709b62e5a164c58f09a649149de426b86360c7c18a826b161a0774288850f1266150c164908104dd0b26142850b05c62baa135c06706360c7c18a8559243e09aca6f823305921ec4142880e859330b49df426b8a221c4c94491650d1e007418a826e80cf0e5c02b88b10ab2015c1cb858f0e26019c032883b02624b8c94b82ef099a10344b695a92169019e1cb80570b1e1c4c45689f722ae019c2ae8c6b0d560c7cbbe858e80af0e5c00a8559047e55cc971805713ba492a02bc015047e459400b89c280374a24442801b0939005600b83970bce0f9c00a82c900ae)))) (q (q (ReplayFast.packedGroup 6 0x1e540078f73013e035c06e8f3117da03ee223875e813f1d6c21480fa801f1d6c1a880df00021cd2004c00b0096002404f9347046608ac007409f9a8a084c772400f886a06249a3809f001e37342a2906704e609ec0c78d8e801f06249a3821322661514007827304f6414c0c7c2b719a631846264189960e44c204fc287001f481c9b64009801608ac02580670012041c8e888f1001e08146e6828720cd003e7ef8287240e3842004c5590466150c1158003047e491c60581990d162054357800f00ce150c9238663229a063cab78089121245340f2877b0eb61dcc8b1809f20aa3fcc44b85970012089a04fd56f0112453447083a081133a847738059a40e37ba007c2b710c251ea006c05920aa33ec7f9400b8096003c022800d1d0602249ec805b03f601fc2a8933506ce034c7bc8f7b0a5a37fc123805b06de3dd457c85d927b23c843b48f5f001606242a5822905ce05c42d68c8a801710142138f771ee6114c0058f7c811300340698f2103b21da47af8f790a9a0d347418cab1e12014c7bd93351bfe01942968597010653442ec808908a63df4223949d1ee50036069800d1332027c060d019040e3e7204fc0d3001a32ac03294d10bb21dac88b803d0a72013c89e845301131dac73a8921080a152a027c59701060194a6885d9007a0cfc143883906221dcc3bd87772ea61ae48b1875b0e8e212c06e8799000a030417c817105220c8a006c04501a629cc9ec92e300b607ec28685490ac201fc2ec824702520e5c57c81ef2e3a4cd4006824919a605149ac8f671212070c0f287750e5a15dc89890191cbe35c46d8400da66a152415281d501a60a4c65890f5121255bc0f2850b0ee61dec3bb874710960304044809f009e165c0068e62813f406480e866b2029022689a8ee72262499c893404f8f4a096c0ea85971b6200342029121088e44ba007c04b229a013cab9800f1a8a3a0c7508ecd041e084c0288eb91dca08a40338ee71bde3ac4ab78ee924fa020c3b987770dfa212c76f84470b81003e8a682fb1aba3c840a395731ebe01441a681d903ce08a47bd8dff1e62020c06e87310e56003c39784090eb21fa43a180891ef2019cab788968113213c3fe8597069a0764a3e852d0a9a4a64b56876f0f420ff4044809f0bf21fd4b1385fa85f70bec1828229081d0c168c280670609103e17d9573229a0e84033840f04f6363c1099052881f019c21a936d2ae6107c3bd87770e8e212c06080dd081d107e93e919d2261103e0418067081e37246e5919d083e1dca21ad0190426360220fc08300ce103c6e48db7069a1534a1c85f9089a370a207c1d50426507487843a183aa453489a8dcd203a43cc73190572ade020c1a68051285249f217dd14d050e0bec0a388390ef61ddc3ad87471096030406e94e88183415402c8ff31c3e33eca1d85d901810bee114814685cb179c2f4867a84530cfc14882b729de45940f5d66d2e3a2362027c04f020f103c6a2404f8742012cb218be923a24d1c033914d002e041c139956f261a0b9414385351aba3c8478485970106013c11491fb083e0d4406f949d03d61022114ce6511b1041eb2193470cc6474419f8067229a005c21a82291e423df46ff853500623dcc21382fb05e6041a17dc2f91cca256c060c0c129a1041e0188f7323f63cc417d93f5020d08a6484820503ca3e747ef8e110ee6165c04188ab27d6458c90c8fab0bda08a221acd811aba37346968597010649f445593eb0ee648646c785ed22c608a606b829129ba08a21d0c04b2c864d1c03387ad081617641d09646883f3dcc1028fd4874347448a6841f081e10d41029593074110d67908f7d1ebe37fc6b58f090a6a154c7b984270a9610a62238c8a884f10142238f76874358e448482051f3a3f7c7e88e11074236c220fd14d1a8a36046ae8dcd0b2e21ec1438dc30622111c214440f9d060814748440b80ca53421a1cd1521250c167be8dcd041e425217dce8316a23cc2172d2b91ef90a4e43f8caa84930adc9ec4237a0a6081c7d541fba7b201942a8824a8097403c86681fb1b5a08dc0258f531c76500c8b1877324fa04fc83782110506432c03390ce83f738ec7a982370096500c8b187730426081493e90cb1f8e083c13980670ab241bc88c80e7056e0de40fd833f1a0908de7618293219608dc1248dac8527012c7a98067219e0b9441c42379d860bec7a9804b067e050471d940322c61dcc41c927d219e0a4c139827b00ce40d4b3a8305060653bc343823685f73d4c761803d009614e4837828103ca0b963b99163280638ea025ce3b1ea6012c867806721960b94108906e85cb012c17c8293a19e019c86580831ea60cfc149822b2a7a1e543a382131b5a59d409f8a7300b608c4761896317c20b940c281328527433c14f80672196020c7a980390a720a4c76182fb25e255cc81a90af04f60d342a681e50ee61deca1c87470bf20b9422490c485f7019cb3a42e59ea600e4864889123110a4e09f8dad219e019c865824984263d4a025c2f905ca3b0c025903504920a4c9bd82b7027e4aa2124c04b206a0b947618f5305f241bc14192070456039c14b826f26f61444303860b23760bec529824918150bee7a98201a0de0844865404b85ca3b0c0418f5300720be42cb853903aa09f417d85f503ca481c3b987770efa08ac3d2884b284a) (ReplayFast.packedGroup 6 0xa12002c115123d00060258001000a00242a1844f001e005c0128683006604540328051053a009402c804729a2042c61d40598d060cfc73289550645014605786f30bce183c20094d080671a0c345829d01ce0194172867b29a208d414e870305de5792012c29d0a86034c02387ad00ca009407380e905ca571c61d94d0804b0a7419f8137022a011c4ce86e90de22f2caf48323035601a2007c005053a113c00480af0a8607742ac800f23ea492c12082b7057e227c2da855903ba0a7402f813d0bd20cfc5298183119223ca007c009000a16d42ac81dd053a02bc2a1868b0d06017c19f8183027a0bbc8b2845504661d544794009801204fc0024009800a4d1c14e833f0012003c0f582f6801f00149a380092ae6002c14e844f067e005c7348065022a0bbca68849f0786394c57c845515c643541f19384801300149a3833f053a005c1188009057a07cc0c18047027a1c0c071802b08b2023405d4009800a08ac14e844f067e0bdc331932308b21154004875f270a17cc0c48435118e4db2005c29d04520adc11886a280133df489982131b9900160029185008e32ac02d807f022a04ec00581ab00be08c41fd85190ac20a4c9cd94c3089e116422a869306ce4f049ac95bb0011002e0029185008e32ac02d807f022a005c5d4872111ce046c165845908aa1a4c1b39359001320cc07d8f76800b113c069964306860c142a1800b045608fc336819923ea00248468073000900260048d5d0506419a005c0d32c860d0c182854300ce4a248b2957300c6002c14287b11a06233c2c985d9001e00246ae8dc51a5a363c33788e4801f034c7a08d9f211a01cc019400ba51200748b2829700ca0b0c19682e5049500261078f751e423dcc6ff866f0be6231c22a8f76800b0d9c41b4001801608ac001804b00121da4069800f1d063d7c7bc834d0a9a009402c8f2100ca3dd400081d900a23dec7988d171efa50e43d340019d061da47af80d31ef21534022805b00fe0e5c7ba8f410ce200047b984891d06208c3ae8429000900062338e571036208c3f3875d00020df202cc04b00160024069800f19563c247ba804b01a63de43b48f5f073e3a0c0228141011e3cc41488058811f012c3b48f5f00a6075c1a68e83045603747bd9335013d0096069800f1ef21da47af8e83008a09cc0128cab1e123dd41cf814100b23cc4ab786fb089a3dca02cc0591ee6022607991fb235623e465440598aa621942338f7d0fd61514669881f0cc61212012c22b0006011402d807f004a1514032827301a60144229851512de3ddcadd80ef01d6334c5fa8098804b3d9c0fc956e801f034c1158003001e019402c802501120764028956e8113445c73a8287011d00960078059004a0222047c45322790226069822b0ed6034c4cc92070181009603280d30456000c0ec808f011208ac001806503b2034c01280dd01be1fba012c03d29d200943ac91310ef214e40f2408fa2563b8c3c7905080b3003c032804501a608ac00184b301fa445c7738a730462016c46981d91d422f84add88df00b2023cab740fd801e0194069822b0006063c07e82872ade076489e40fd801e063c484803d00ca08ac00181fb03b207943bd875b29d203f406e905481fb1d6c01e94e901fa037470f41fb831e24243b480d3133244f4b4186bf007a07943b987790fce214444a85010a0e141432185f10cd619a41888cfd21e23f6c41f80530b7a0dea0c7c18f001d07660fc88d2831f0764259806501a60cfc02895bb1332063c11b80dd24321daa0c7c141053e15140328045031d07662a284b300ca0114069827304f60cfc0a095bb00a208dc0c7c60301d6334cab48bf5179a026622684b306ce02fc36e408f80ca014409c8545008a023c340823919a6113423a408f867e12cc2738133089a4f0404c405182720cfc022822b000629cc118805b11a62f844b18ac919de04ca018cad51d71003e0698cab001e011402d876900fe01941158003047e08ec028803101fe06dc2299227011e09cc22690d506ce2a7c07dd12b0422423a047c08f089a105c04cc367153d00c66558545182a25bc032822b19a6113431f8515063a114c1b395bb0062023c8ff8ad50422295c0bc8e5e811f0974108912a806308ac00182a503ea440c54f803080a3011402d807f12de1da418f8321161a03ac36a86cd0da21454629844d06ce0a948ba85170063414489190ef0f52446a007c04501a632ac02d8f6700fe1a4c9ac850b02b2325c3b4925512de08c41158003001e03cc8f7802b06d6023c1f282af03ea569a007c39104221af2004c00b0456012c004918500ce3d9c007834320ce083c8fe400fa30a590c115800f047e22c2007d18500ce19f2004c00b0456012c004800f00ce00c407d8f728063003c0338f7d1aba3dec741914d04560d4406f818f00621eb47af805101320a448f4809e813335740338f7d006202640ec40319ef614d4331803083b33cc40338f7d29e20a948d1409980ce02647be418f801e019c7be8e8304e655bc04cc099047e3c240cc96471ebe35ac2a9409f9e4210246ff4099867e1b12007cd5d229a08ac9a3800f1e4207647bd8e831bfe54f404187950e8e027c7b9835101be1cd4036805101323d7c64591e708a655ba04fc273185e2752007d3471e4207647bd8e83229a08ac6ff953d0106)) (q (ReplayFast.packedGroup 6 0xadc00640e1a3a2465c478408b80f20d6c0278003080647548e8889107e208fc442863b0e7e294a03cc35b0296013e123804f00ce0384069804b01160e5ca2a8079045204fc021813b12362f34691942304e655a46b7422980f2013c06989cf009608a42ec942303323dea114c04f048e022c1cb86b700ce09cc7b3956f06f203a45294079848e013c045839701c25bf441d80d3139e012c033800307e24c9c20191d5112250041f5953907da1724b5d911f0916010c544828700f1022e02780d300ce022c11482f1052a5004143813f15110bc6027808b01a64cec0254295809e034c025806723e2273c1b087df1096176414a9135232e407214ac04f01a6012c03391f1139e0d843ef884b0452022c143813f0bb23b9c8cb8ea08453013c06989cf0096176411490932d2e16bc2cb90008453022c02780d3009608fc0d3822905064bf41018cb48453022c027823f034e019c1018fde8117013c069804b00ce47c42ec80031ef642ec3f687df1096465c790404f8bb2000c045813f266a013c7bd80010806066671e8f20813f3dd40c7839f0331013e027808b027e08fc04f8ee7224e00044cc83a527b20adc6149054813f022c09f93350bb2034404f8e3d0001034600184030001027e027808b048a08fc80a813f1d42091c00080c1074a308453993d925c6016c1b7901d2e3a0b9c87a404fa262013c2cb9018809f40647bc9131011604fc7729335047e1764001804f28a60002027d13126be1014027912b08a644ca045c001047e022c1ad809f18b1022e001808b00020d6c993935f04225a5a045c5d90006022c01d800081170004b2983610fbe212c045919722623dec108909281173c8480c82112001009e2ec91351b9a3f0c80e4015aa7a3c82005c23f0e3203840338247002e002c0a582cf0d06179c19f89551cca005485c840d05e6306c0138229000a55ba00ac0e10296005c3418a531cca25542f387190b42231400a829d181d00560028c0e80170bbc070814a8007002c73180031bfe000400a8d2d1cb6022c72f8e530ed6084418283a514e638ac626813f053e53bc6f78c291c3d022e00580d0802b002c1968e628017000c6ff8611001600541398283261a129c71580e701d20b949b64015801634b400080150ef61f8c9ff8e5a802b0004a348dfe8017396c30880030bb200041ad89cf1bfe002c715813f1bde4c3414a8e5f05e2387c3e0808b002a3082045c00b1c560bc470f8291000600046ff835b139e176472d8611027e4c3414a8e5f01c237bc19f82fb21d2308443d958517c20e5c72c83f123aa022cb7e953885e3000c0008dff06b6273c2ec8e5b0c22002c715813f261a0a5472f80e11bde2be419f8017137a13b406e82a50732015c19382f71c920fc48ea8891063a017417842958cd60e9427e400b9bfe0b3c00182111cbe320c11f81a6800737fc0058d2d041e000c03282948017002c7318dff06220cc4141813f1c550cc61888043066201fc02d8dff027e320a198cdff0c3e0002188c00b1bfe0004986861f000637fc032824b0aa24f643b5957b1905002e032800b000637fc12583051cbe02bc0d38c82860b37fc1088330852b53447154003860a000c005c32d1a59000e0008dff001637bc72d80031c920e646148e1f060a180c1ad83111c5602bc14a83bb0ed651e41a1c0650d6d0c461828dff04220c42182c0011bfe396c0018e490732002c6f78c211cc5002e001830500020d6c005832d1a5a010c02d807f00ce0eea196cdff00d6083c9b680af1c55002e72d8001000639241cc8dff06b6398c1a18d2d065a0ef49b6958300150d0e0008dff1cb6000c72483991cc604fc715828326750c166ff8e11040a320c09f8d2c80070c14001832d9c5637fc1078d2c80070c147158dff0006084472f4003860a38ac11580031bfe00042ab948902620edc21285d507e20f5421186f51cc50c1672d832d068604fc6f78305076e163a182c0011bfe397c1d28c29060a387a1a1c32d1cb6000469683a71bfe0814708856323ce4db48ca84a726750cb619680af05de455c3b5432d8cc6396c0008dff0a7e0d6c4e78e63065a34b417982ef027e37bc9868193115639648d58e1e865b00043318dff074e08145328e1123ce387a005c00114ca081470f800b1c210c460338e5e860b397c3b5821123ce38aa17dce5d0826398444886bf16110b365dc95f100ca286404b92ef01522e8c0e68bbf066a0b8c09780bd059a05349cb8c5124210b360328a19012e06fc69882cb961a2f02121c097267d0746b0f81d1048613dc5e0424397661c8c121927b14f9090e5df824314321c8c165831715ed0b2e383861b1306025c2f28b98857b2c9c09482cf19b60aa608d923e8527029c41a88410f460aa4441425d837a0704531425baa3e0002124c0e7082909061369171231508de4ed8a03143a0e3c50b422993e22bcc03889f115522b920fdc53d0f0507e60b1827b02c107ae8ad8ee483bb080c6bd41d99bfe3dec2028f7683331da47af418fa1ba3dd207ec35b000103ee1ad91f10a6e14c4033913081a3019c73140bb8076535204fd573195502660dc818326420b32047c7d9074e26c2039c7ed10ea349a034d62f0bbd018e3c585e280bf3e3c70184031ead016670382131ce100cea1b8f94804b03441fb400f91f2237c0dc400990da) (q (ReplayFast.packedGroup 6 0x3f41e0411f823e3cc2027c067001b034c0058131009e0034139956f000f001c36d404f809e002c1db9489097e163a006c0d30096013c8f8800b02620fc4b3b91990fb61f9ca118f7d1d06348c7af800d06be11948d48f08801b034c025800b02623a0c69186db001a3df21afc0d300961f0494b8f31054a26f2027c0d300963d9c005813107e2508c069804b093e59dc7b3800b02620fc42b28f7d1d063dd4497804f0cde035c91c835f0bda11942b5449f801604c41f880d32141013e3379677093e1844005813107e20d6ca118397001604c40278d16893f14ec005862510d21f8c8cc83f102624fac7bc43e3921e3c621eacef9040e3a6a071c0e30b010b66170857105621b8c778424586a247e41a8824510be0f540e684fb073e15c40e684fb073e0cb4491836b037e1b1c24f8fbf2466125a16ac5bd2c6909161f182d507aa1f5c122832d28b606fc1a8892306d509163d187bb07c60f54122839f0476467c24f42d587aa0b6419682d5062e12b22c6c233025d0ee60e083b8832330f42ff8190848f084c6a44017802e4d8a032c065048d038603280e0846f019411b42db80ca0b6a0b7c06502dd003e00b800e80a30194028458b802e25921c0c0170701063600b818c89bb005c26e4587802e349223ec01708f9160600b89248aff005c453457b802e26a22bcc065194d13c600b84f08aef005c67c4569802e33ba2aec065182d156600b89b4897b005c25e4555802e2b222a9c017136508f600b823c8a9b005c63b454b80ca196a20cc0170831152600b879a81eb005c07a4543802e330a29fc0171959108600b84208a7b005c9874539802e4c92299c017197114c600b8ca08a5f005c636452d80ca20ea294c0170d5d149600b8c488a47005c316451b802e24ca28bc0171271145600b89368a0b01944894019802e0062280c0170c6513fe00b88e6821b005c08644fd802e237a27cc065179913de03287b289d70194b5d44e3802e328a266c0652a2d132e00b87408993005c30444b1802e15a2257c0170a5112b603289f8894f01944f744a580ca27d2015c0170055128e0328a00855f005c157449f80ca27b224ec06513d5125e0328a2e88ff0194513447580ca28b2238c0651455117e0328a28888b0194503443780ca28e221ac065143910a60328a14884f0194518442380ca28da20fc065141d105e0328a24881f019450f43f780ca286a1f5c06513e10f9603289d887c701944ff43d580ca29021e1c06513c90eee03289e6877301944f143b380ca27f21d1c06514790e8603289fa873f019451f439180ca28321bec06514210dee03289e086df01944ef436b80ca27a21a8c06514750cc60328a32865b0194509432780ca28d2188c06513e50c260328a0a860b326c13d825c84af095ca4b42fb853e5102178c0670d290b96605801b80ce006a166c53700e507766b68067059a369c0ee8d66859b598418442218442343a165cc8d07660ee215dced119ca0e641d28ed285432ef45ad8d1b17610a56005858e84e30d2c94187ec84df42ac13e903084bb0a8481c90330746362a125cb9120422e72123c117066e070450d422984ba248c5ad422180ce24d20e8d2e12bc506660e58653019d041e0838bb882b7025c00141078596056c5ae892314fa041c5d984b902965cfc5cc415b83a2041c5d993b914fa5b4425984d109a62e645e0814b23f22d720a5c1bf2cba0e3c1fe9308820f052c5cc8bb909825b44b0f8923020e2d720a5d73f1771041e1668a7c80b3016469a404d8106100c29b804d0ddd038653589e3153603060e08068813f16146b940799f9a081c871404f80ca013c021813b179a0c0c41d804314ee016c09d8135027e1adc14b86971921013e03286b700960fc4005804f0c0659dc03c80af200a2fb4b2882bb05d626e48cc824b05f21f6c1159163013e3dec8c78f20813f26648c780c080f3012c02796770c06019435b83f100ce59448cc87db22c601e47a0942304e609bc00182f92126500c800407980ca013c1f8804b0d6e01e40018b8b1ef653647904079a846084414080671dc9013e03286b707e2002c027858f036a01e4454856a80f3002c2c7806500963f9402e8f0f23e2000c36f970b060e1f6c1259163045601e41398f6701170bbc8d54079a84600547bd404f80960fc4b9f84610db623dc03c8471009e022c34980cf2142072c108809f19b5022e03286b70016022c17782d081170a44136407980ca1adc9bc8007061e09c2027cee5226656147bc403595f21382005c00b009e00041ad90bb1aba00d47bd85d9033100e625884e0804f3df4741800d89da3cc2005c001000600e4027823f0bb20d6c0059347031255cc2018c5900f1002e005800d004d002e013800b06b6013c11f80030116100cac282212ae6041a045cd4f2ae64742013c06706b6013c11f80031b9a009cb0a95732559002e02780030016022c0338dcd17e2009a045c35b0115002e1ad800b0117013c00192d7007217640c4840300f316bc2cb843480170d6c03c8585001501e61ad804f0006003403c840319c101e6a11835b0c2201e4006808b072e515413e814b01c208147d540e184e60384aa7414b84e6013c0ad849701c3039c15d82e48117013c11f95731159003603c853f000600e4027823f0bb2022c1b092fd0fbe09f442580e122ca) (ReplayFast.packedGroup 6 0x16ec7788cc5134a26840f6c61d047d05de49182df07d62c142858b0916021c340aa84b902ee1cec01a4177960a0fac1758aa715ad05be09680ff15f203dc8fc810712460b3c0e6816f092a05b20b7c2df006a301c3e887af15e62e6c0a9815516962e542628b9d085a1f220b6c03505be041c21487110e7504be13a825c825b046c031954101ee073449180ff02920dc48fc8b0d2b76049c22a8177164e5a5c16f8b9d17362bcc59184c125da2e52071ca7f012e0fda031c1cd008613e4942813f00c502de0b683ec80df14f402e858080c71c8c38b800b0262073427a811b08ae43a41b640458736155c2af8694806b2da407f8b69161a02dc5b48923098200d405b8b690982018c5b2801f16b22db42408575124601bc5888071039a163c6ea832302de09cc022915c816f56ec5b4406f861e01bc5b58af916d101be03781ef16d23c741698c2b165101be5b480ff003e2d642ec8b1100e22da449182df1646018c5b28b6d0c8e12044b4914316c607dc097401f96d25c5c0318b65025a2db43238b6915f22dac588806f003e2ca4599923302462adc7d685bf05f9007e5b4806f250a1bac1548b6f16ce1a7c491864515f22dac0968b6d0ae2018c5b28647039a04a40098d61247e245416781ef10e23bc2009d2850dd6007c0e68533127a004c05b80e280df0aa45b78b670d3e2da4491864515f22dac0968b6d0ae22d3416f8b2300c62d944a78b1116c602a44b485bd04d60ac403783cb079a217442a87f51012219cb13841b0d820d62096c0ff16d1018e5b481cd09f607b4096865f16d2073406782e703de2d646158b6d0aea0b3c9bc8373162201c41bf82df1646253c4a98b6b0e1a25a4b678b63156e25dc0f3948700c61e243c387850dc616e42dd87cb10ee215c33a8ef1075a5a8c29d823f8c2a4682096c1ed16d245fc215937906e61eac5b1837f05be2c440d08b0d16ce2dbcb13882b100e544c5b59351047e1124223812d10390dfe4918b6885532c345b441ed96d206845b38923039a04ac58682df16de2c8c07f8b6d03da30fc15480f725da07ba0f6cb6901fe073459482cf05ee09cc08d84f516d203fc5b68c0300d6126c5ac8575161a2dbc383864912460b7c59181a1039a2d9c2328b1122e61ba4870869f065210ac22484472c4e47c4414882b0fea1fcc3c2874f1062087c10e92030a9e508c88781ed06fe0eb224dcb6912460b7c5918b1115f21eac5b5896916c50f2626f8cce854f08ac28742598a2a374a0f7caeb00160734add954309822c340f78ae515da2ba457884b50b521c2425393872416221c2df87f5056a291c5528313267222d20f7cae5094e2bb45748ae70792200442981ef10f22bc20f7c4a715d22bb45728ae707922bac405875309b2090c52341e981520962070c31f00af2c345db805706420a9c17782cf0c622df4595807101c215942b98efb03de2e12070caeb07720c545a4937f0f861f1c3c28751043a480c0f381e916e625dc55c405786420a9c17782cf0c621c4c5db805701c2491436b950f0d1a1a64355856507720cdc3e687bf0fa21e1424d857f0b0a5b0436385ab132e2cec2698aae8b572ad42698b528b0b0cdc3ea87510fa21e14038821d105a03340f380a304722b322bfcb19066e1f443c296c10d8e2c2c55584d380e207dc10e449b87720cdc3e687bf149e296c54c937f14c10386177832101fa136c001850f009648cc24d80970806412c070449b97a65b045e240578c62015ca4242a78afe01ac31887130d22193c32a80fd028e553c03586310e261a4432a96b50dae25b41cb84d30936012c45683a713ee42347c1904f1fae0a9c59b457f8c621c4c34886550d26015c67186b901fa126c9d281311b1e367c0258dcd1b9617d413c8627000512de4bb812e829712dc0a54243837a090a114c1c10451066617a81988a1f002c09743478a1e0d1a2bcd3cf0721094632582508a8714442a1454181ce26da28ec27314f1139609f88cc899f144460a44bd85222a32249c8b9136111f62499454815702ac27743478a3e11f2155c5410afd034e18e8347055602bc17b84e500ee01ec1db80d3097a04b44b3812f02624e5c05a84ce89cb0d1c91182f6868f0aac0e1811505de161407e88d919d613941a3974312ee0ba21a3c0af01a6250c09681308557002c05781150555057608a83970016057405782ab81fa06d402792312e8604947b7415d801604bc15581c3022a05c4190815d05de03f428e91bd031e000c0009683222e0d1c1d291308a3b0e5c0308c5885570c740058923022a15e407e839725ae012c1a182ab06260e9428e94ab03d515e61cb811501fa15e40258c85074a07aa2d0c5d50ba625422bcc31305de0c740e18115193e09a41a192e486a30454495415d863a0bdc00582cf1246057c54a83390fa21f543e988730ea221642bc857502ba129421182d906a105760af81291246070c08a8071023a5b940e08acb0146079c62889d302ba04bc4bb860116162e2c28e4579952a0ce43e9885917fa10dc2b988fd1f6e01c40e08acf0b962f9a168c5b715960ab605181e704710aae168912484c30cac15582ad04c10ee628283b90af1167e1a2867a8ad70d1420ac2330829023e435808f12f9127e0fa812e834b06940f08f3a836f0b5c31e409f813e06da178c71d05e105ce0b9922c86bf))))) (q (q (q (ReplayFast.packedGroup 6 0xc42097c12f1e9d07de02f84052ae105de2df80a7065609841494085809603d409f9677026259441cb968301560d8a01ec03d01fa0cbc1cb804b1d063dec7ba803f2a9623fa01ec0f526ae00f407a8211224900f607a82111dca03d41cb80fd007a0dd4349850b054607ec0f2933b0ee61dec3fc875b1042499424284650422438c86991ef09163fec86080851c8503d60bb839700023d0407a8eb906b60714033969706d907167198eb900024ff43f2877d0fb6458c41c933b20161d8489a82730596020c0e282f9061a0a9c11141c581d6501c160932d0aa20c8a0bbc39700023d049fe87e50efa03d475c817710724cec0fb90a91d7a40242cb81c483ef03d40274177872e00047a093fd0fbe212c0bb81f719f640020fbc00106b65a5a0bbc00106b65a5c7a0820702ed071607586031e820e5c000933b04e64ff43ed916301ea03bc67a850f265a08ba0bbc06b00023d041cb93fd0fca1d243ed9163200205dc00141b9aa7a0c5c15340f5808600041cb8077026a04ec07a8f4b27fa5c2499d87db22c606e4855827d206229dc26e8081210e073c8058e330ec216744c581f7044d06e61cb800101ea3d2c9fe87db0ff204d409d84512136137422b908720160fcc85240f580020e5c29b81b9099e0d743ed87f900ee071409d8135008603d426e845708a2020479f8f47091a0f42267c00106b60a6a0e2c1c500020e5c29b835d0fbe212c0dc807728c215dc79f41c580020e5c29b835d0fc221440dc8f4d211a07142678693111e142c9f782971e55133e03b800106b617ec09841c583723d3400083970a6e0d743f0881f211a186c24441b9800204ec09a835b211a0e5c02093fd0fc2207c26e8e292cd64bf42d783650372073c0e28488839f4b9c09841c58ae233220dcc13b026a01dc02180f500020d6c26e8e29008259ac1b2839701025c249fe87e1103e1f6c40687f922c604542288457113a04c416f81c5099e073c0dc8569298614fc115953b1ffe401c7f794c12005073e35c810b0086171430390f4838b07140e784b907a1181e84683970cc61222185c54d061517fea9e878d0fd917f6000919b24e23ae22fdc57708190056025867925fa00522fcceff12ae0f8a2f9cb431d8d00ee0258891000600ec07d83610fb6458c11590932a7a40022f6d7652176081c68545e9a0fe09f4814400980123d9a2ecc4350aea17622d9c1c125820cda29ac233046248d432888f2886b2ef42f38b61086a14d461582d7166914d62f38b61086a0b8c5e14435977a5cfc2f38b61086a041c12987d50ea214d45de89231502018c5ce895f24e514d62f68bc30bd22b0c2f98295020e0b3c21a8bbd12462a040de85e716c2210c92e86e302ce14d41738b3504a6526c5d387d10f6a073414e8977237a079c9d48bae8a6b14d408385bb0b722ef44918a81131210d44c28afb0c2a4dd43b788490f2e08bc2d980971c3117ce2f68bc30ae2041a2f6c0ff177917a615385e7a3f22ef2178c2ef0caa0bc418345e583e6132a2d8c57107ed140e2d785b10a06186c71b416d8472143a005c00b02d912de00584b68b1b002c2c6449f8016127a172c00b05c9041e005810685b7002c16d402d801600b2076c00b01d9036e00580da897f002c25f4131801604c22ecc00b0c51174e005865c8ba3002c54a42c580160b122aec00b0ab9172e00595f0817f002c05f454b8016152a2e4c00b11dd06a600581a8813b002c04e433380160cca2e3c00b17dd0d0600583408b83002c59e45b58016323a2d5c00b17b1163e005903a836b002c0da4589801641622c2c00b0e6516060058aa08aff002c4b3456180165bb22afc00b2d55155e00595fe8a9f002c923453d8016162229dc00b0e4914ce0058a508a43002c56e44a38016128a27dc00b17c513d60058b7489bf002c5f244d980162f7a213c00b084d108e0058422883f002c20f43c380160f0a262c00b14d912d60058b18895f002c5c244a780162dfa1d1c00b07450e8600583a0873f002c1cf449b80162c8224ac00b159912460058a9288e7002c5fd445580162ff2223c00b168910b60058b048837002c5c6440b80162ffa1fec00b17d50c9e005832687db002c58b40c58b6e23ea05dc7ed0fbe212c3f287490fb6458c201853529ae02eca0194050bf603149b243cd8016102a1e5c4af0b460aba1cdc00b163a16a458c43658a6e46441b24395a4ea4b4c339438d835657a208bc11706721c2c551437f8ac24b8a1b6d58521550d6605280cc85fb3ebc1d28f1e8563344c1c642a982be29aa135ce0b04f6379a12ec39522ad08fe98183b8845f08ac11d94ad044907de11582f90a7d073e7dd8f3f040e4212042c3fd01090666a9e8a830f2905dea9e89ad1186029c11781bd2c4105ce04b85a9086905be248819882271c1c2b881130dc61b84438867482271c1c2f1885710aa21cc433817281c719ac9ff80aba93e1222031c17701c6018c0e680ff2b76115445692d70aae5bf4a8880aa81c72c3408995bb025a0cfc0e7934f02de248c94286eb0e3e1c6c2908f832ee213040718472839f1b9c9424177a69e42e40b7c11b2e2e2c340b780ff15f2248c09682cf01ee05dc8fc82df006a2c8c5a6833b0faa1d940e781f7179e4bb45ed41cf97a2073c5ee41f78ade2d34591803506761f4c42c87d110e658d492e86e30b72) (ReplayFast.packedGroup 6 0x248c07f971707e20e5c586864500260824014806f171e2e041be81b716ed01be0f485a9253a217442a87650ea21fd43ff88671f72088c04b806f037a032c2038b71032e1a7cb13817d0d8249ba111c44512060c22104c41f098a106c27a84a7120620ac3a782428027143c0e68b0d017a48cc212812918a2004c26e856905ce0c8a014c4c514e2299c0148a6883df160c28d84010b450406080821307f107a6196806f16f106de34f81e883270c7400a417b89a24f2a014c02910f105de0c6803482eb0a7c14e82911f263a1c2768f3682d709ec6c741678fb2319c4ca414b986232da0a4c86b04dd044e569850081db18341aa40df8b46151c15740d7854609dc00a407f80b6010c00b807e814b0ad442e8887258900a6014885c813f0c5c00a406f848649347df406d8c36044a00ac015013e07ba00ac01501ae142a00ac0df0cc603b40a5870f00da0294192806f002a0734aa1814915fe0b7c3d581a125922bf458087cd0b7a1a7c25c8d4325621994409414980da029403780150b524bfc0a48a4d0f56292a0a5c0a500de00545868b13039a3a8c3d59543161e1f7458440df80da01bc00a8b0d01be29540e6954302b62c2206fc0ed002a01b403781c1039a550c06f82df0b5256ec2598a8a8293130c03740df802a0734aa195bb00de03b458f87d50fea1d9497f8911121a1f34323870f03820c9400a84b309822a2c8e58b010b4e025434f8d432c4e36bc409861301be4dd495d40ed80da0054586849b0a660734aa1842d02965c5c1f640a78326589a052c0a501da041c216814900de070400a89232da2029c29984b305ae05d20a4c06f00e20054586849b0382142c7518987032e248c0b5853281db02940378015161a070419a80d70a16163c751945b0b3249743e885b7058a1e140389487130e079c051816c81af03fc00a40a7802a30ac29040a5ae7e0052037c015044601bc04fd1f9002901be03681ef07ca142c7518015161a12b4ac581812e2e0c42036c9230029015e91380672d6900fe0368358802b00fc0378af5094a07bc00a805701c23a7a02bc1ef094a070425a8711067a1f3c433805716062c7497f88ed149e235c58a406f894a07bc25a805716060054167806f163a4bfc527809f1d4501be0f784a5038212d4388833d0faa1d443b28057160600541678321062a293c570809724e6054c035817b01ee051a02bc4a5007e07bc0e084b50e22005475182e305ae2b6cb7581e700de2aac19e87d50ea2015c10a8573014e480c57a8b0b259e18c405f80a4818348f432a826504ce03b202bc03f03de12940e084b50e220cf43e9885900ae178a053c015059e159434940a5963a293c0f784a5038212d4388833d0f9e219c3ea87f5162a268c0aa869f1336589cb2e91d30bd61cea02bc03f014a1efc25284b5002a07bc75182d715b65bac0f3806f155648f41268655059e1b842de8b0b014e035c132826701da015c06040ed817a0c0411e836900f6160c1e24057802a00fc0f78ea3094a12d416b8adb2dd6079c05286e10b7a2c2c3df80a7149e48f412680d715ea01c402b8b1d163e1f443ea87850ea2086c064927d0ee61fe41e7838f25962c5206bca4f05fe2b82053c4a5096a005401f81ef1d460b5c56d96eb03ce01bc5558655059e00442a940a5894a12d40f781c10f9a4b1a037c7110b7e10bc44182150dc900fe00a84b5094a00fc18c8a4f06362c74384806f061a2b8411d86a102a62aac0bb82f115b501be25a84a5007e0054285823b155616fc0538cd510ba214c3a891e1041100fe25281bd0632293a00ac4b5094a029401f806f03de070400a925d1b96084c7bd4015807e01bc287822b00020d6c07683970006100c3f6878d0029029601f806f007e01ac0768397096a246448e84a503de143c388825311aa226cb72813900f601dc11587cd1616028c05285550f7e2f84527856909fe025c04a8ae1162a2c0c975939706020ed406b84090cf101be25a84a504760bd4175806f155503b657a84b50ae61294076814903de143c38881c12dca0b444214149867e00fa076caf500e21292037cadb2dba142a01fc03f028e129425a814903de094c3e9885900de142c3868115149e03b42b891c51f7e2aac585811902160c040ad8b02829300fc037850b096a12948dc8adb2dba08ec55540ed894a00fc6cf807115e901be07e806e807f00041ad803f00de03b401fc0f515ea12d4285856f00d6000448c84a5211a0f6c095932d149e06f40a48eb9187e00fc0e581ef24ba210c46a86e30b7616e404b816706ee0d920a4c0f515ea010c03f805da11a00041ad80f500ba0a5483540eda11a051c07a800115ea0e9406188a3214e3d241cd94228187013c0a3406f896a03dc08a8a4f00de030c58e825912e20c5418d84b315b62b840f78711036d01be07681ef00de326457a40ed95ea1c740b781cb211a011483580ed2b2a019c0218ce309f2162429685391b2101be25284b50aca045452781bd115e2c2c42185bf155602f42db8149026a2ea409d804301ca01ba0a4caf5094a01c46cf40c3894a045452784b5072e03d41308293018607bc97f93668187487425281bd096a072c178830d047605246028adb15c2135c555812102a6030c39e429381ea0f12130c0f51b3d088e58691f92da24ee44bc84ad03de13041f283eb0296)) (q (ReplayFast.packedGroup 6 0xc6400f85750129007e00f8111005200d404ac0c1072e0a540ae90908053007c0148035874a0002014c111001a0e5c07f80f1003e02542e38a9d258e4ac43e887d50b6e1e143a8802905ba10dc03880cd055a0872014c397003e171c088800d01fe03c496387d50ea21f443c28a9d256216dc14a80690456005418f843700e200d406692730146065c5aa823900523ccc0f380d901f50256088800d01fe03c40898273063e10dc03885d30faa1d4401a80cd0146065c0148439260211dc98840298ba61f4c42c87cf10ce1f543fa85d10c46115454e8c0117ee05a404a873b0052029c9124113801a0e5c14a8ea30b6a1f443f9878521220bdc9bc8373086e01c42d9821d075a028c0f3835b0b4208e2088c23b01ff143c18c8455099a2b3c21b8a9d0b7e06f499787090636300200fc01f01fe2a7422a8573072e0a54266843700e206f4066874d0fe60ec41d7835b06e6316207fc55d003f11541cb80f104560a5400f82cf047632ac0068ea305ba03042b981e7086e2a74187807116ae4b2403492b10fa21f5437087850ea24e4c10d9207006903ee03880350436481c6c240f1847600340e08436803f15cc078823b003d03c6388833b115e1f4421b8be70f0a134a070d1351a9a0a1c6b240c992ee03c2060c00d05ba064a054c4530789024608584cb002e452a036c0010dde000a01ac071019100a62b685a70bbd004e07e83c4801b004c1c8802916b612bc0368505003e03845c487092d9e2ae46128b730ae601c40f4803512c22574006801500024b3c21280fb16fa5a941e3815525b64a4c415882f012a02443a78767233200fc0a792aa801b003400f4029802601b41c8801f01822dcc05480291712096418a84b31692054c3b1809702ed00a600f8029002a003631b86351ab2046c0064029818201b4009812300522cac16980fe8053048c088806d002603045b98505095e0e4400f8655005246ec0f39257024a159410a869324061d2c8f0880125324ad455c83c703ea044a092c6552376079c979824d095e1c242de850507220b243fd83c710ba214c3a891e10f7e480c94c93af00d62ae45a4835f0702099c0f740298caa2dec257870916e616f41c880f5211a46ec0a3921d24ae0d7c2b285830afa0b2401487fb078e119c42e852f0fea589c5be4123822201b400980c116e614142578391003e048c9bc918d06e60934014951326d2159410a8213100a1a4c3d786110515048e2328111003e004c1c884af00da02940608b73072e198c59582d304c203d48468487103e22a43f0837322ae03f401494cd1c99044600984af01822dcc0368391003e0b3c17780ff0ca65c2c454842b06e6544c40188272c4e4c045be40ff96560ca41c884af014a1c245b980a90b7a14144b0895d16f6126409187c504a22d2407f81110f721edc3da8809033a216441e815502a217842f1869d0b4e1cda088c123065212bc3848b730b7a4dbc106824d107e33649d140ff82460ca41c88b73015212bc2de92030e9a1d2c3da873910260f849b740c181fe00540368013003e071c5bd80c1171225c412c831516562d2416981d10af1030600f801301fe01b40b884af0722029401a836707ae056c00b81250216057c2b48111070612dc91a92e305de0302088c367068e216c28d85290222110c47b88ca82bf01b407f93f482b70d9c1eb834916fa1ae40e38b7b002a056c1de8b49070a132c0a382cf05de21bc59540a58e1216a425d80a482b7071c1b3930507ae0ef429483850556132c91086db2bd103fe00f8d590c6a0bcc2bd85830abe1522036c0130551007e0098b8701fe004c036801f0722056c154401b8036153a036c06d09b64abc07f406d833615c407f8397002607b403d80770412057c1f882232d4e2e2403682730236013c80f8000844713f46dd415f841207b40af813101fe007c0cd857100262e0c2708b890b524522104c0ff03da01ac0cd85710026082400f88d714d60e440f48b8884130d241c8815f16e60ee44b441ed8026155c0cd857101fe0e441548b8903da12cc25d96a5006a0d241b38b73257a0b220f6c0131712066c2b880ff03da16a401a836700da09ccb348209098e5a7c057916080db0054170806c8413046c0098b8916fa1a7c1c88557033615c407f814705ce2cac19486492dba20fc55c85bd04125b7c5b9406d80da0052104c01316f62e245be869f03362cac19485c30b7a48cc5b941ed8026155c0cd929d10aa219c7dc93d3002a0c3c5a4419b802612ba07fc333002603fc0cd80150412155c17084af12ba25841548b5b0a0a01c4b678c2515722dcc4bb81e7290e1e243c387850ea221dc42b92730bbe0b842f182d90dc616e42dd81ed0ce908260098b868337004c5c3801316b6004c2ab831d077203fc1998295095e29acb678c2515722dcc104837324220b9c1878b49033612045bd918d05324d620cdc4af00e20ebc3f887f70fe61efc40c875310ae0334b1a816903361b8c2378b7b0bba4632104c013063a0ee407f8557095e30945b996cf272e2ae207fc391002703fc00941e98b52332a009c00100260ccc14a973f06b65d9401a41b7a68a31620bec4d100c5032e14a850f04563f2c09f90e31eb209cc2f990f505ee507c15290b31c86404416381f080df481c80840298b7a544c8eb87fa8027004c12780348027) (q (ReplayFast.packedGroup 6 0x9cc101827505020dd403383451d323ad4539856b0b21018e04f827300d60cfc130821104ea0a04031837500ce03bc75a406381fa027c139833f00d60984108820304ea072c09a811d0246137403181cf05f206b47f48e130e523e82091c27510d6019c7d9411d868a0e5c1398a73023a092443f8ff72072388c832822b0bfd047611d81a680df438c0378e42822f408c1038fa282273e5c1038ff6822300342cb920702c639cc0b0883901ba17d43b9877919d2458c4288225112a58da087c21d2d1603fe19b949705b503ee09f804e81e3007c15e40cf84760242053c23b006902962d481bf07cd01162ed8812806b011401a850f23f2127424a83190149011628791f9008902960528a4480ab542c00a404586362b4201ac50f067e143c18b850f012200540228067006a015406780f505290156183864f001100d62878091002a011403380fd0396051c8ee921d00aa1c748fc8057000e150462d80351579015607e850f00ce47c48b28d79002a007c0678585034a0f74aa7836112f61f6cacc8f98808b143c0e580a7017a01149ec921d07f5011600a8045019e007c287831b01f603c41868aad1586015455940fb803e2b04078c0f51ad9033e17082d31561011628781cb0e3a05bc07e9227163624140d68761008a1fb43ed91632a7a03061f185f90422080c7d04045917e03f40d6839707320e940228fd320fa080c7b240bd862e143a053c50f062e024609481cb028a04a48dc81c9207a024418686668123039c1bf859e800f019c05e8007063a338c18983190316157407e810d08b608e48fd80ce800f019c05e80070a1e0c5c38e82ed002a1504142400781fa001c1de80f100ce338c05e857d045602444b683890e26030428f80a722fe112c20986190ebe371c107908e814f08ec02b847910da08e405381ab021e57a2060c0670122338c2be85830a360d3c23c823903625732048c007047603f41de80f100ce338c02b80bd0afa160c8f584252466195465980c10a36024407d97610a86098ca4640fb81fa116cae181868183147c67680c081e3001c02b80670b0603f48fc871b1322088428784f1077a48cc4c740cf81fa001c05e802f001a019c67180570afa160c1cb801507b2059c928957d03064874af482dd0d7212c4292864f0b2659945af40c187be11ea05ec147000f019c07e83b7026202f4060800701ad030603b85fa817b04c407e840d017a01dc2c340bd80ce035c09883b701fa22a436d40b7827601dc07a813505ba1e7c087801481230f5c04840b18a9e15fc21040a79292143a038c30300c5017e02f81f70c0a3d6a031c66726f500d62498167073a00d443585e880bb04bc236403599e6555413c8f2e803f0e5c00f805d006a300caa0829523f20a7494f844f25ad00d602e812b003e00d44918b0d072e01ac8fc850f001a17440318071059e0b9c8ac80b1181a08e437c937680e30d0c2968c45025a042403f8c0d02f5018e1cb801f00ba47e4287806b006a07344918b0d00c6311406784310259018e00685d11d460ce43e8878506464a7c17b842b00c602c46544063872e520466c81e7043a15cc2ec85810cae11ca02ec39700c6003403880b7014e14b41a180430056485c02e40a7872e018c053850e816f01c4031850f027e0e5c053c061052a096a038c01f161a018c00685d100e20b3c19c87cd0f7e1f443da850f006a07344918397052a018405384a9028645340b28273061e245414f812109aa23849f58a970be217bc17f82b31649029e1cb803500c6143c030801f00e20b3c586800d0ba2248c14a806b0a5a0d0c0588be101fa029a058c0a3017a5b941d183bb08ea15cc2ca40a7961a0e5c05381b722d62cb414f82fb016e0c8a053c4d1272e02c422e407180c600342878035003e248c5868397052a48fc0a3812702522afc03082bb2a4a1b24ad5828105ae084452b844700e22ce40bc942309a2437a038c3b314ba2d1c03881e8806b00d4031d1f9003d00d60538397052a007c287803500c60034387857512462c3417181170fa21f543e987850ea2216406682d503ce25dc1b781c10181029e00681bf072e0a5400f850f006a018c387833d0fa21e1405381e7019b0b8ca4340a7801a06fc387833d0fa621643ea87510aea165458689770182125c171898d014d03062f180cd0b6e028c11c4063801a1c3c2ba8923161a0b6c171833b15961f443ea87cf03ce1e143a887f510ce087c031811d12ee12441fe80c1131a068426c40c192ee13ec0aa899b2c4e12e443d873a80c70b8c49182db161a0e5c1cf83c312ee018c4c68427035e06842158657064d018e49f80630902109a01ac00d0aea007c491806b006a0b6c03882e300c62634213406392460f0c586839f1806068407b811b064e4bb400a4035803e00d40388062814f060423f81a108bd018e00682cf2e7e01ac2ba8923161a0e5c0318c03014e10ec562836b06f60b7c32383f4814f1204198837b081e06fc2d48068806b01ac2ba8397052a424400682dd005359a400a401f803e00d401483b90a1e0034171945b0fa21e142ba80a7084622bc4c9847112ee079c10e83a70001029e00683b905c6516c3ea87510aae15d4038811d130e2b2c05181e712ee08e426f8ccd152100d61cb8035003e15d419f82952121025608d8014806b007c170809e8053) (ReplayFast.packedGroup 6 0xc8c47d845a809b005c6b6401d80f20cfc02680af0532005c00e80a3a9de4d1a00ec079009a02bc14c80170d0e028c8028c61003a314c9a340a385de01e2032c01707ba47cc904404d814601e41488015067e01941cb80b70aca143c006822b064a030410286c5009902de032839700f20cfc0518291002a005c1e091e70182084c10280c880cb01e403280b6809b01347a88de71d360664745404d850e38547f6804d1f4902de05b8079067e028c14880150182084c10280c70193005c1ca8c211d310306287822b018102de03c80a30522005403280b68183005c0708d1f111a1f6c8b1953d1a760a1c6c340b7802e02dc8f3814b2b4a3ea4201958501820ea41d38eee8183005c7d495851a8e0eac0ab40a380f20cfc14880150146084c102850f0be61b1406040c7985e1182032c29100ca0a52060cfcf050e3a3a05bc01708d1028e00b8d41050e36d2038c77322c601c2050cd291b6654f46bf4079802e051a038c071041e389c83b81b91ff901c600b8d291b6606e46bf405b81ce010c09d84cb1182016c038406585de4ba201fcc331d79006609f8062802f03f400b803f0032013c031c3430a5a010c09d811d099100ee021807f187605f44964019802e01948468001008203f400c827328d21dec3f194230206583200cc03f068614b400b8123002a005c032908d00d6000407e803f0686018c287800d1d7225bc143827b003201e495181e7021e0e9401d4019802a005c0328eb904f60a1c000803f0686018c287822b00f2028420a86d3003102861658fef2aa2386a00cc017007e0d0c032806b0002005475c828704f6018c03c805b03ce4234020850f001a220420a80190e0a043c07f83a502061f440838435038a1f8443985a9103e028a03cc9050ec2082c62080c129b252aa032c063007e003416e80151ab203c201fc0630a1e005c00680fd00d60e5c130821105ba00fc99d822b00dd00fe0068131016e013a00bc13f0282018c07e850f002e0b9c14f803f00b605648de823117c247b41a190da807f018c00b827305e6007c09f80fd053e4cec006831f0ba20a44287822b027205044bb803f026215fc3cf8f60807f47c403c81111bc5005e00b806301fa00fc03282f7027e05040508c7919525822050c50f00ca53bc4bb82f700f623e4079976f12fe019c07590f528dd0196287813f05de46acaf28c6117c208d46268460807f005c07e8065007e005c03180fd29de0a5406384b70142045a063c01f020e018c00685cb052a005ca77803f068600540f180fd027e00dc167861129560c4c18a80ff1bc6045c21a87d10b5221cc1b187e1103e2534051c8ff090615c43238674807f005c1a180e9002a018c287822b01fa00fc2cb8065003e53bc14a810712ee0284a5580eb05f243d421a82252ab616a43ca87e3104254fc7e493150195028600f8107052a0d0c074850f027e0b3c006806b0a8e23dc2318f0b080210d433d85a90a761344125842880cb0d0c09f82ef2c024ba201fc343002e005409f8141007e0bbcb00826d2bca44d428c81b513920a1c0ff83d4807f018c1a18017002a078c287813f02820b3c00680fd03aa007ca77829500ca172c083897700f20f543e7828710ce44d4a5580eb06260c0c87a84350a9613bc12b86c3096612842cd869b17e60d5c7384017802a018c2878139027e050416780fd00d602847b8801700ce00fc0fc860101460324006801f0a1e03bc11585b3018d00fe0a0813f01423dc400f80cf020e005400b861103c6018c287822b01fa00dc167800d00d607540f3805b03fa019421a87d10faa1e143d78751043a03342b383f7130208a4089812b0b2e16a409288d5007e0a3491480f9081104ae0ea8c8110fa0d8c2cd869b250504962b388d5007e472412a84088227041c01b8ea104f63fd47fc8ff10b5223fa077cea50226081c45240cf802a028400b806700c6143c09c80fd010e12dca4093ad28dd03261ea8fb52bb1031ea9e87950e8e1f8c4d687ed0a1209ecb3c408780ee07f41188be109ca15a41914017828204fc7b8801f03c6018c287822b01fa00dc09c82cf001a392c03e836306a61f6c2cb91630efe54f41138081010e031c03b8017019208c463d40c9854a08ac13580c903e23a02063c06b0b92172c0838ead018e16c2050c015014204fc76b40a180c603f4050808585ee02fc03d86310d0e143c09c813f02820c8c29a8569096e2b1c66c93a717c21bcc05a879107de112433182cf08220212050c06305ee18c434380150a1e04e409f814101fa033c53991bd046214d45f0818501421172067c0630c62019c308850f045604fc167800d01fa07ac0f181d5040e3ed41358f1f019e0bf41d2827b1d29033e08384350fda159c2d287db04e2458c34d953d117a12847454063867e018c1a1809f04e603bc2b282070422049475c828704f6033c0958a851f8904ae04f8273019e018c1a1812b296648d2095c23b10fd04962b283430a5a048e03f8caa81df018c1a1852d013e09cc0e580fd01de010c264807f09ee06ac20e95e5023a04941018122824b0004846902f20fa09f465e90a908a2426208ec52d0262019c14a85891b22338c27540ef80c6027c13980ef1d720a1c13d811d205e019c82b411d80020d0c08e81b5251d04768548bd7214e52ac17c8729201103be0318343013e)))) (q (q (ReplayFast.packedGroup 6 0x8c424f81f30e0605340bf84b30232116c2a6809924ee0c8c35384e3077e2d5204ccb0d064613cc05b809903e6153202ec09b01fa02bc02e409b81660384308833f009a002c00b92e52442026c318923d0182057449180bf172e03440c440c1867e143c0068273059e002c00b83232bd2336434c86f30472455c06083c1086a175c45e409b802e038405992e501360124308833f0a1e00340f08273059e013400582f706a212a409486010b1a0afc0f9813309ce0c2c66c85ad0d322a7c06288bd1dea1d5c83a857117b9031600b81008167013413980e1089a151419f850f0016005c22992e52442333c05b80b301420bdc3188a9f1dea084c123827b1b29028619f81290c02163424f82bf0a6204ca038c29d00290176005904500fa0cfc774850f04fa08ac06680e6809b0284026839707e201740388007018a4bf41004071802e0174a3680a1009a0e5c1f880cf04e64bf4100806723e201c40f240eb91c60b32067c0a10176005401f804d072e017407b806500d208ec08a800b0232042c18080cf00ce006c0a483d902ce52bc06a40cf8016005c1e0925904b901a6034850e80cb005c0ee827d05060192050c01700ba0fc40268397019e09cc97e83cd04560a748a6829f23e207943b9916301420b9c102938b002e26bc7e6953d1c1d033e07584bf01d6033c02683f1002a01741e6822b015e039c2c18683001606340028cd90a52205437b80512a5647da079c01712b259ccb19890b09d103ae02e801507e2002c19f83cd05ee08ac06780af0162034c28680e7027a03ac00d81f3072603c619180ef82321532076c00b1fe609f480e40eb87e2005402e83cd0456033c05780e7067e0bdc094800b0c0202e405a84ca81d3002c00b8f2d04fa4a1a073c00b208a392c1a9807d1dd209f40cc8de8819f013402e80170789026e00590410426026a065c34111e502ae005801717f2084c065405d86ce013602e804d002e59a202ec01701fa005402683f1001601740678663018a019c435814902ce25f405582cc81ab002c435900d04fa3fba062c0bb03c6005ca368201070e24ec1b0800d0a1e1f6c16e822b22c60312067c0150176078c00b946d052a08046b6838706c21f6c8b180cf047601a600b921d039601a2067c2950a1e487c11580c5819e429a02ec0fd002a01340058017003e023c308806703ba017424791568177005c10882131b3d0136167833f001a013407e80af0176031418e829d063e118c97d8461098e10f2062c04d01760a5433180af01fa0f3411583f1002a039c06a83f1079a08ac02680fd015e0a5433180bb002a039c19f800d059e041ca4b87d310b21f5440487f50e221a0c2b2800b020e104c0c580e9018a178a073c00b208a392c1a9807d1dd206645328de88177158414a80af01fa0f340058017002a342405d80d580c2484cb8540bb8016005c06a404d879a08ac1f88017017609cc14e829f229a07ec0f2877322c603f407392fd0099039e179801e81770f3405d806101ce03f419f800d059e03ac08394970f9e219c3ea87f50016104c20684b3078e56bc4758435020e1c441918cd901da4eacb8c819f0c2212acaf440ed94f64b6c5d840e781d60f3405d8061067e002c17b82b122fe520432f85d501ce005c1a88015082610341e984b311f60f1c11b8229222210d45dd861b054103ae00b80fd25ad039e227844d01cd02ee1e6833f059e005c07e8da901d60ffc0068107292e1f5440487f5002a002c20980e9031607ac10980ba81d70cfc00682cf002e03f46d48107292e1f5440487f5079a002c1a8933d01d30c8c66c8435020e10349cb83c7046e4ad453a92db173d032600580171b26084c06440e7802a038600580171a7a084c75640cfaa7a4022066c5091bd1032e005903904fa4392064c00b08d500fe005827700ce00fa063c00b10d643aa04dc00b002e026a060c00b002e0c1205dc00b002e05ac6a240b7961a2b7c27940998dd21bac4a4841880df0c8c0e18c9e801703f40054069a3720fea026c0170142084c037401d91f21c0a008c585000e06d2005c01d052e039c00b801106f20cfc287800b10da579417b85190e0608d405c88150a4d002e00882b9067e143c00e804d00220cfc287801d01ce002c0348585027a046447c84bc80d3004415b96ea8017005c1e2801d052e005400882cf01ee093419f800d01fe1f443d7828d0c22151c28782b712ee0ae4073837901d25bac00f813d023230ec47c86eb0802173c38080990dae24040a6977701da12cc85c800a809b04340c14011803a0a5c008830d047602449bd4011803a00448a9886d0a3214440268069000e14f2034c0170eda35b2026c01708fa4612008c50f001a007414b8017002a039c07b824d009a00441cb8007022a161416e94c301fe0c543e887af051a0194060841480cb005c6cf946d00ca135c6bc80bb1f31004602680670aca143c006801d052e005c00a81b5052a55a44c886552eea162c11f869100221c1428981e709960b74565908d19ba041c21a8069115e16a45cb92d11741013600b83c5003a0a5c05b845122fe180cab480170c220054287800d01ee09340308da9020e1c4402682310466272c0dd833d0fa21ebc16e828c816f005c00e82970d26143c073804d046208cc20a82c10586060c05b831501830dc429d40b7a3f6) (ReplayFast.packedGroup 6 0x46ac01c4023800a42ea00ec005001e002c13982cf001a143c07f87d10faa1e143d78765004603dc09b810b02320a3c144801d11f2076c12685f5029a03f4ace802500660ee448b82f7004e00ac259817f14f500ae002959d005500ce08c850f02fa5b4404c82f6804b001408c84cb0a9a02341918dfd161a4ccc5cb4023800a03f4167800d01fe1f3c43387d10f5e143c007800b04e64884ace810700461844145824d004a18c46498c4d086a0c8c34c86b5244a12cc05b838a804b184408392e524420b3c00680ff0f9e219c28784a905ee04a405086010c72163421a83232bd214ec9cf869907164892011c00501fa56748a6800b04e600e4230808b0145003e19f8005004a143c115807b027e05046758139001609cc01984b7007e05c44a1800f11ae008c0018f21266a3dec1f4913b086500fe0028025001609cc01984b700f604e4006813f059e03fc3e887af007e1844145824d008203f4177808480830014167800d01fe1f443d7861105160934287827305ee26749d68601009a1be432c80b511f218e41e5879108824b541f4403f80f60504287813f072e03f4139803708c2022401c4033827e0504675850f14e608c44b1808717c213942b4832311f6572c0194025867e0092013c0270a1d00960058025007e070c08a81432a5a02a41e48273022a4b940e1814302520c4c037817109d201f41a98ec501fa392a01fc1c3022a050c0948ceb01fa46fa01cc00504e608b4725807d06a600e43f686b90fb60c8c8b1948a807300141168e4b00fa0d4c201960e806700147bb80031d0607645474027992608e2012d347067e002c012803304e6009c28782310b1a0bdc09e8c51057e07cc47d80f080670cfc2c68025006600fc01c8681189a114c09983c10d66158c280403fa3ce0d7a01cd56f001500ce2c68025001609cca7782f709520afc47d93050b590096012802781fa0bbc9504025867e143c118800b04e60bdc0128703004e0f12015c005005e079c10b821900563e240718f5a80570014308805f0b9a00ac1a594cd0fb61f7c42585030ace15c43b885a50d6100ae00286111eaa31d47ab8df9118e3c6a013c0e50a1e07cc2278047005602348c34025800a0cfc00582732442453417b82bf054a53bc167800d01fe1f443d787850f9a143c11883250b1a079c1cb8217043255bc30881330142139c145828f05f2068c29585450ba21a6401280591f1e12847ad4025800a03740fb8025299a1f6c3d2825f0a0e17dc0228e7c804b001460e8f5718d23c6a00bc005004e012a005c005002a002c179801f00d60b3c148829d053e0c7418b85cd001a03fc3e88785042e087c0f384b701fa009400b8f391eb5005e002829d0522005c7008f551d0a09fc79a4025800a415c77492611eb9005e14f829d059e0c7407f87d50ea20bcc18b806b0cd6008400b896b077210dc9018be6802f01ac17982cf063e17442f6801680430fdc5d281c12405005e5e4889b082d002e002801505220a7414f80bd0b9a08ac00583f1007e005c07e959d004a00cc01c80212a7a15c43ca87e310421fb42448f54807f00146908d6703be35946b18d551a721e4c6a94039800a3c8c7948e79286e3c5a005c015063a0c5c187831f01fa002a012c00502ea3d62005c005001a02f414f829d05220b9c179800b068242ec00285472b3a1184231939d087e5d7c01c81d308022e5c2ad80de8017001497282cf01fe1f3c43387d10f6a1e148a6822b0b9a300c0e681430242049c01283c1007e005c00585ab00820272019c0051f123cc40198e88801700142e68f911e4a020c00540418ba2024c04b8245097602942e083a10946083400593d2807f00148a68d21042e35946aa8d391aa6356c0eb805301ba0d342044025a2ae442a00bc0051bca38246fa8e05286e3802005c00504323e4c79b8e871e4a06547b24005804a09cc002800b002e00fc07e8067011e05240b391f1208a01041ec80d500ca100c3f680830b2e1bbc3ed966502e2458c35c822f00d100fe0028017070e009405d80c7007e11641008d6d25ae01a4115823b001a0b7485390092c1a03aa012c015023601e4002c005002a0bcc002801f26760002002c05d000a02bc07e833f0a1e09cc069813d026e00940558017013603448e840ab8d161a0c19f82310b1a2054479851505c9026e115801701d2000c076819923a1009609b813d067e034c139850f00160bdc058850d004a2c34191804d03e603bc1c9404d8646180464e838c804b0a5419f82f701fa143c01282310b1a006c15f80ca804b002c00b89772902180405c82e8800b026c07e827300ba0cfc287822b001a0b3c026800b002e045409e813725ae03fc3e887b5015618c43438681017e00140128cd9183231fa055c01704e64b5c08a833f0a1e08ac0f081e305ee115c06280f30462163415f81f30e0603bc099409b81fa151c055805d067e143c115800d059e01340058017022a4b5c07f87d10f6a026c91e80bf004a0314059823122ae156438140bf801648f40f081e3059e013400b80f303ce455c1e088a917264ea4597409b80ba04dc09e80fd01560cfc2878273002e0bdc04d802518321794059c0172c66100c274409b867e09cc17b82cf001a017408a80ff0faa1d9400b80fd009a4b5c064854701ee143c11581e103c6002c16f80f3037e)) (q (ReplayFast.packedGroup 5 0x26445640078016003c00380130636027c0418011014e00ec00440138016003c00980f5009e00c409880fd081a01dc04740138026002c00780fd072e00c40228067195e0082009c029001f0cfc00580fb001e0454007801300161a0c07b82cf00e2003407f87d10f5e00fc12685830036014415380af0896024a00dc5830afa1a0c25888150a5202b2009c00f01ee0b3c038800b001a03fc3e887af007e09341538075027a026c09b850d002601ac02980590995004e153801b012e00dc07780ac801f002c069800b01fa004c0c8800f072e005e05780fd0049004e0078eb3025224f41dc800b015e03f41cb82a7032200e4032824d059e00342da87d10f5e00cc3e9885925ca01742db80fd0aca3c2c2e885e308aa186c205400f801602bc02f80fd072e005a005c00b0026003c49d40138026003c00580f5013a029c01d82e105a647e45a0409d813e002a048c24d007d016e139805a807709cc1158090806b00ec01a409b84e602c204cc27304810016002818e802b0af400a4097872600d2049c0050ebd023e2c38014811b09cc2a0406180c200d2045c2732bd1022601a81090029021e61d8034810b09cc90f408384e635d2040d139006901f60028d2280f708ac9ec407984560fea03ac27329e101ce291801480df245400a406d8ac20052035c601006901a6002957680cb09cca77405f8522005202ec2390069016605c803480a702d401a404d800a3d22024c27304d1011e0028df6808b00147a54041800a3c6201fc005051100f6002828e806f07cc01a4033800a0a2a013c0051ab9002e01380150016000c07a803185ba0032013c11b0006002c002803d01ea03f485d8299072e0014000811f00610086002800d0a1e0b741158f4b1e3237dc14d8f3b2a7a1e34039401d800a3d02005d1850007000c00280fd031d000e0058319001e041c0068711059e0ce4002800f020e002c00e806b059e1f443c2821f0ada05c407e90bb00063c84a1f804a80170cfc00e800b004e0084318802a8043001400e800b04e60bdc167800d001e041c0138b0d0772582c3ea87510fa21e14287806b00661b343688075096e087c2b8802080670074013800b027e03f401b8f0b0071009e00e800f0016009c177827302820d0c191802b0c22580466c93ab07720e2c150402b81fa04fc01b802585de0092013c005003a002c13982f7001e041c0068711059e0ce43e88785086a143c09c806b004e01340f38216804f0014083800d0e220b3c19c87d50ea21f443d7806b04e60934a77828b096e186c010401d867e00740ae811501fa59440248023038604540b88517010201b2012c27308c2) (q (ReplayFast.packedGroup 4 0x3e18981c31ee21472000c00d015a0be416e804500260002002c00501fa01a2002c0090006001c02b800f000a010c07e806309ee3162007c16f0e3a06cc07e807c800b013c153800319ee0024003976b00ba03640024009800e003c0088923161a007c08382950016000c004830d014e00ec03d8a59120a1d840b992cd1de50026003800f068614b4008801f052a002c00182a7006a0022009c0470e520102008c007003e0a5400580030022002418d85510025002604282a700110046003800f068614b400f800b000604d408a802d00fe016c924801100270c345984011810a02b40228001008e5364020400f801e001c14a400f803e001c001800b001e021400e400f800648748dc80a7039601e46b6400b812a002c00180c28017027c0058003000e015400f801503520132005c00701b6027c1538003188a001c03081cd013e02240a3806f010203f462c8009164e1a4c913871b184601ca004c5fd008a010447180468007000c0338007036a0a5419f80fd00da034c1778009068604fc94b8105096e00aca448ece8013000c07e806723e2001c14a833f01a601b400681b50aca0b3c07f80230fa21f4c3d78859001203dc01e803f03b617d40258069004e0d2c43a81070fb61c449ba85e2801303f401782ef01a6001c03680171a12) (ReplayFast.packedGroup 3 0x1800b001200040028b0d0e36248c4c891f900ae48740a3808d011500160008007000a041c004800b0006003418d85e7014e1c24195803b0b7e24ec2b28067235a35e40ee83070d76190441f400d80020014004800b054e003400381070006015c981921d249e051c11f80f7258e1f443d7800f0c62228c67182e500b9003e006808b05ba0242000c00706860024005800300020c34053803b01fa24ec02480670032035a000c2a7000e0d0c29680090006000402180fd00c601fcbb58086800300240058003000e33dc00780010c62228c67182e502d9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34870 : (runProg 6 (evenMask 217) (s34870,get4 s34870 0) p34870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h48 h76 h84 h86 h88 h94 h104 h106 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34870 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R (R (R Z7427 u40 40) u85 85) u104 104),(R u1 Z3 1)⟩,⟨Z969,Z4846,Z969,Z969⟩,⟨Z1942,(R Z5871 u48 48),Z1942,Z1942⟩,⟨(R u113 Z2946 113),(R (R (R Z6912 u70 70) u82 82) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z194,Z3874,(R (R Z7660 u40 40) u104 104),Z194⟩,⟨Z1302,Z5156,Z1302,Z1302⟩,⟨Z2250,(R (R Z6268 u40 40) u104 104),Z2250,Z2250⟩,⟨Z3101,(R Z7044 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4358,(R Z7796 u118 118),(R (R Z483 u12 12) u42 42)⟩,⟨(R Z1471 u30 30),Z5554,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2511 49),(R (R Z6643 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3262 127),(R Z7175 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4583,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1796,Z5745,Z1796,Z1796⟩,⟨Z2685,(R (R (R Z6786 u40 40) u85 85) u104 104),Z2685,Z2685⟩,⟨Z3500,(R (R Z7281 u82 82) u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3730,(R (R Z7482 u85 85) u108 108),(R u65 Z27 65)⟩,⟨Z1038,(R Z4872 u48 48),Z1038,Z1038⟩,⟨(R Z2024 u104 104),(R Z6024 u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2987,(R (R Z6966 u70 70) u108 108),Z2987,Z2987⟩⟩,⟨⟨(R Z273 u22 22),Z3978,(R Z7681 u108 108),(R Z273 u22 22)⟩,⟨(R u94 Z1333 94),Z5190,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2338,Z6412,Z2338,Z2338⟩,⟨(R u63 Z3128 63),(R (R (R Z7075 u40 40) u85 85) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,Z4413,(R (R Z7822 u40 40) u104 104),Z512⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5585,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2536 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),(R (R (R (R Z7195 u40 40) u82 82) u85 85) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4617,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1827,(R Z5764 u48 48),Z1827,Z1827⟩,⟨(R u113 Z2743 113),(R Z6824 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3542,(R Z7304 u85 85),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R Z7600 u108 108),(R u1 Z45 1)⟩,⟨(R u88 Z1217 88),Z4903,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2116 106),(R (R Z6142 u40 40) u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3018,(R Z6997 u70 70),Z3018,Z3018⟩⟩,⟨⟨Z353,Z4042,Z7745,Z353⟩,⟨Z1381,Z5471,Z1381,Z1381⟩,⟨(R u106 Z2375 106),(R Z6486 u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3198,Z7128,Z3198,Z3198⟩⟩,⟨⟨(R u76 Z608 76),Z4478,(R Z7845 u108 108),(R u76 Z608 76)⟩,⟨(R u94 Z1645 94),(R Z5648 u48 48),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2569 113),Z6738,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z766 15),(R Z4694 u48 48),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1868 u108 108),Z5787,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2824 63),(R Z6861 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3591,Z7339,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3841,Z7627,(R u65 Z127 65)⟩,⟨Z1264,(R Z5134 u48 48),Z1264,Z1264⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6204 u82 82),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3068,(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z426 1),(R Z4175 u48 48),(R Z7764 u118 118),(R u1 Z426 1)⟩,⟨(R u20 Z1409 20),(R Z5528 u48 48),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2398,(R Z6596 u118 118),Z2398,Z2398⟩,⟨(R u63 Z3238 63),(R (R (R Z7153 u40 40) u104 104) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4539 u48 48),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1735,Z5716,Z1735,Z1735⟩,⟨(R u113 Z2635 113),(R Z6760 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3452,(R Z7259 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u20 Z878 20),Z4762,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1912,(R Z5828 u48 48),Z1912,Z1912⟩,⟨(R (R Z2883 u24 24) u40 40),Z6882,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3637,(R Z7388 u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R Z7431 u85 85),(R u1 Z12 1)⟩,⟨(R u20 Z978 20),Z4853,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1955,(R Z5964 u82 82),Z1955,Z1955⟩,⟨(R u113 Z2955 113),(R (R Z6916 u70 70) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3879,Z7666,(R u1 Z213 1)⟩,⟨(R Z1309 u30 30),(R Z5161 u48 48),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R (R (R Z2268 u12 12) u42 42) u48 48),(R Z6288 u118 118),(R (R (R Z2268 u12 12) u42 42) u48 48),(R (R (R Z2268 u12 12) u42 42) u48 48)⟩,⟨Z3112,(R (R Z7051 u82 82) u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u76 Z488 76),Z4378,(R (R Z7800 u40 40) u104 104),(R u76 Z488 76)⟩,⟨Z1492,Z5558,Z1492,Z1492⟩,⟨(R u49 Z2522 49),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3266 63),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4587,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1800,(R Z5749 u48 48),Z1800,Z1800⟩,⟨(R Z2695 u84 84),Z6806,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3514,(R (R (R Z7285 u82 82) u108 108) u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,Z7569,(R u65 Z32 65)⟩,⟨(R Z1048 u22 22),Z4878,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2029,(R Z6068 u70 70),Z2029,Z2029⟩,⟨(R Z2991 u42 42),(R Z6974 u70 70),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),Z4002,Z7686,(R u15 Z309 15)⟩,⟨Z1349,Z5423,Z1349,Z1349⟩,⟨Z2342,(R (R Z6424 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u127 Z3153 127),Z7095,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4426,(R (R (R Z7826 u40 40) u104 104) u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5599,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6721 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,(R (R Z7201 u82 82) u85 85),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z747 79),Z4630,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1834,Z5774,Z1834,Z1834⟩,⟨Z2767,Z6839,Z2767,Z2767⟩,⟨Z3560,Z7322,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3810,(R Z7607 u108 108),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 Z1228 88),Z5106,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2168 106),(R Z6152 u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3025 63),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4138,(R (R Z7750 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨Z1390,(R Z5495 u48 48),Z1390,Z1390⟩,⟨(R u106 Z2380 106),(R (R Z6542 u40 40) u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3202 u30 30),(R Z7135 u118 118),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4506,(R Z7849 u118 118),(R (R u76 Z616 76) u108 108)⟩,⟨Z1659,(R Z5659 u48 48),Z1659,Z1659⟩,⟨Z2594,Z6744,Z2594,Z2594⟩,⟨Z3380,(R Z7235 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4712 u48 48),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1873,Z5794,Z1873,Z1873⟩,⟨(R u127 Z2840 127),(R (R Z6866 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3596,(R Z7357 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z139,Z3848,(R Z7632 u118 118),Z139⟩,⟨Z1282,Z5143,Z1282,Z1282⟩,⟨Z2192,(R Z6210 u82 82),Z2192,Z2192⟩,⟨Z3083,(R (R (R Z7029 u70 70) u108 108) u118 118),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z441 65),Z4186,(R Z7774 u118 118),(R u65 Z441 65)⟩,⟨Z1424,Z5537,Z1424,Z1424⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6612 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z7157 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4544,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1751,(R Z5721 u48 48),Z1751,Z1751⟩,⟨(R u20 Z2656 20),(R Z6764 u85 85),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3460,(R Z7264 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u20 Z922 20),Z4767,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1919,(R Z5834 u48 48),Z1919,Z1919⟩,⟨(R u88 Z2903 88),(R Z6888 u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3644,(R Z7395 u118 118),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3701,(R Z7450 u85 85),(R u65 Z19 65)⟩,⟨(R u20 Z985 20),Z4857,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5992,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2965,(R (R (R Z6925 u40 40) u70 70) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z249,Z3883,(R (R Z7670 u40 40) u104 104),Z249⟩,⟨(R u94 Z1315 94),(R Z5168 u48 48),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2318,(R Z6312 u85 85),Z2318,Z2318⟩,⟨(R Z3120 u108 108),(R (R Z7061 u40 40) u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u76 Z496 76),Z4387,Z7807,(R u76 Z496 76)⟩,⟨(R u94 Z1533 94),(R Z5573 u48 48),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2527 113),(R Z6656 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),(R Z7185 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4600,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1814,Z5753,Z1814,Z1814⟩,⟨(R Z2699 u84 84),Z6812,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3521,(R (R Z7290 u82 82) u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3742,(R Z7576 u118 118),(R u1 Z37 1)⟩,⟨(R u88 Z1161 88),Z4891,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2104 u42 42),(R Z6080 u70 70),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3003 106),(R Z6979 u70 70),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z334 79),Z4012,(R Z7736 u108 108),(R u79 Z334 79)⟩,⟨Z1363,Z5441,Z1363,Z1363⟩,⟨Z2347,(R Z6444 u118 118),Z2347,Z2347⟩,⟨(R u127 Z3164 127),(R (R Z7100 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4438,(R (R (R Z7830 u40 40) u104 104) u118 118),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5613 u48 48),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),(R Z6727 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3323,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z751 79),Z4642,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1844 u40 40),(R Z5779 u48 48),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2777 u22 22),Z6844,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3572,Z7328,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R (R Z7614 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z1239,Z5112,Z1239,Z1239⟩,⟨(R u106 Z2172 106),(R Z6172 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3049 127),(R (R (R Z7009 u40 40) u70 70) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4148,(R Z7754 u108 108),(R u88 Z385 88)⟩,⟨Z1395,(R Z5505 u48 48),Z1395,Z1395⟩,⟨(R u106 Z2385 106),(R Z6552 u108 108),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u94 Z3216 94),(R Z7140 u108 108),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z620 15),Z4518,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5676 u48 48),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6748 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3397,(R Z7249 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z794 79),(R Z4720 u48 48),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1896,Z5809,Z1896,Z1896⟩,⟨(R u127 Z2849 127),Z6873,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3616,(R (R Z7363 u40 40) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3859,(R Z7647 u108 108),(R u20 Z160 20)⟩,⟨Z1287,Z5147,Z1287,Z1287⟩,⟨Z2229,(R (R Z6226 u82 82) u118 118),Z2229,Z2229⟩,⟨Z3091,(R (R Z7034 u70 70) u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z450 65),Z4326,(R (R Z7779 u40 40) u104 104),(R u65 Z450 65)⟩,⟨(R u76 Z1432 76),Z5541,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6632 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z7165 u108 108) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,Z4556,Z671,Z671⟩,⟨Z1761,Z5727,Z1761,Z1761⟩,⟨(R u20 Z2665 20),(R (R Z6772 u40 40) u104 104),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3467,(R (R Z7270 u82 82) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z943,Z4817,Z943,Z943⟩,⟨Z1924,(R Z5858 u48 48),Z1924,Z1924⟩,⟨(R u49 Z2917 49),(R Z6898 u70 70),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3652,(R Z7413 u85 85),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R (R (R Z7471 u40 40) u85 85) u104 104),(R u65 Z23 65)⟩,⟨(R (R u20 Z992 20) u24 24),Z4865,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R Z2001 u40 40),(R (R Z6004 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2976,(R (R Z6943 u70 70) u85 85),Z2976,Z2976⟩⟩,⟨⟨(R Z268 u22 22),Z3903,Z7675,(R Z268 u22 22)⟩,⟨(R u94 Z1321 94),(R Z5183 u48 48),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2327,(R (R (R Z6324 u40 40) u85 85) u104 104),Z2327,Z2327⟩,⟨Z3124,Z7065,Z3124,Z3124⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R Z4405 u48 48),(R (R (R Z7818 u40 40) u104 104) u108 108),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5581 u48 48),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2531 113),(R Z6702 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),(R (R Z7190 u82 82) u85 85),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4610,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1820,Z5758,Z1820,Z1820⟩,⟨(R u49 Z2713 49),Z6817,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3536,(R Z7295 u85 85),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,Z7594,(R u1 Z41 1)⟩,⟨(R Z1181 u85 85),(R Z4899 u48 48),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u106 Z2110 106),(R Z6104 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3008 106),(R Z6993 u70 70),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z343 79),Z4030,(R (R Z7741 u40 40) u104 104),(R u79 Z343 79)⟩,⟨Z1370,(R Z5460 u48 48),Z1370,Z1370⟩,⟨Z2358,(R (R Z6468 u40 40) u104 104),Z2358,Z2358⟩,⟨Z3177,(R (R Z7111 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z599 76),Z4458,(R (R Z7835 u108 108) u118 118),(R u76 Z599 76)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5623,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2548 49),(R Z6731 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3327,(R (R Z7225 u82 82) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z757 79),(R Z4678 u48 48),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1860,(R Z5783 u48 48),Z1860,Z1860⟩,⟨(R u63 Z2808 63),(R Z6851 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3578,Z7333,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R Z7621 u118 118),(R u65 Z116 65)⟩,⟨Z1248,Z5117,Z1248,Z1248⟩,⟨(R u106 Z2182 106),(R Z6184 u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3057 127),(R (R (R Z7016 u40 40) u70 70) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4156,(R Z7760 u108 108),(R u1 Z408 1)⟩,⟨Z1401,Z5515,Z1401,Z1401⟩,⟨Z2390,(R (R Z6574 u40 40) u104 104),Z2390,Z2390⟩,⟨(R u63 Z3232 63),(R (R Z7145 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4524,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5708,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),(R Z6754 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3417,(R Z7254 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4754,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1905,Z5814,Z1905,Z1905⟩,⟨Z2859,(R Z6877 u108 108),Z2859,Z2859⟩,⟨Z3620,(R (R Z7379 u40 40) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3864,Z7651,(R u76 Z178 76)⟩,⟨Z1292,Z5152,Z1292,Z1292⟩,⟨(R Z2237 u108 108),Z6244,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3095,(R (R Z7038 u82 82) u85 85),Z3095,Z3095⟩⟩,⟨⟨Z465,Z4346,(R (R Z7789 u108 108) u118 118),Z465⟩,⟨Z1447,Z5549,Z1447,Z1447⟩,⟨(R Z2504 u104 104),(R (R Z6639 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3257 127),(R Z7170 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z689,Z4572,Z689,Z689⟩,⟨Z1783,Z5731,Z1783,Z1783⟩,⟨Z2678,(R Z6777 u118 118),Z2678,Z2678⟩,⟨Z3493,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R Z964 u84 84),Z4825,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1932,(R Z5865 u48 48),Z1932,Z1932⟩,⟨(R u49 Z2932 49),(R (R Z6907 u70 70) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3661,(R (R Z7421 u85 85) u118 118),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,(R Z7428 u85 85),(R u1 Z4 1)⟩,⟨(R u20 Z972 20),Z4849,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1943,Z5872,Z1943,Z1943⟩,⟨(R u113 Z2947 113),(R (R Z6913 u70 70) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3875,(R Z7662 u108 108),(R u1 Z200 1)⟩,⟨Z1303,Z5157,Z1303,Z1303⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),Z6272,(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,⟨Z3106,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R Z484 u42 42),Z4362,(R (R Z7797 u40 40) u104 104),(R Z484 u42 42)⟩,⟨(R u94 Z1479 94),(R Z5555 u48 48),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2514 49),(R (R Z6644 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),(R Z7176 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4584,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1797,Z5746,Z1797,Z1797⟩,⟨Z2687,(R (R Z6788 u85 85) u108 108),Z2687,Z2687⟩,⟨Z3508,(R Z7282 u82 82),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3732,(R (R Z7486 u85 85) u118 118),(R u65 Z28 65)⟩,⟨(R Z1044 u22 22),Z4873,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2025 u104 104),Z6026,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2988 u42 42),(R Z6968 u70 70),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z300,Z3990,Z7682,Z300⟩,⟨(R Z1338 u82 82),Z5192,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2339,Z6416,Z2339,Z2339⟩,⟨(R u63 Z3140 63),(R (R Z7077 u85 85) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4415,(R (R (R Z7823 u40 40) u104 104) u108 108),(R u15 Z531 15)⟩,⟨(R u94 Z1549 94),Z5586,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2537 113),(R Z6715 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3300 127),(R (R (R Z7197 u82 82) u85 85) u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4618,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1828,Z5765,Z1828,Z1828⟩,⟨(R (R Z2750 u85 85) u118 118),Z6826,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3543,(R (R Z7305 u85 85) u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,Z7602,(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5093,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2119 106),(R (R Z6143 u40 40) u104 104),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3019 63),(R Z6998 u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z354,Z4046,(R Z7746 u118 118),Z354⟩,⟨Z1382,Z5472,Z1382,Z1382⟩,⟨Z2376,Z6492,Z2376,Z2376⟩,⟨(R Z3199 u30 30),(R (R Z7130 u40 40) u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4482,(R (R Z7846 u108 108) u118 118),(R (R u76 Z613 76) u108 108)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5649 u48 48),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2570 113),Z6739,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3375,(R Z7232 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4696 u48 48),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5788,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u63 Z2826 63),(R (R Z6863 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3593,(R Z7341 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3842,(R Z7628 u118 118),(R u65 Z128 65)⟩,⟨Z1265,Z5138,Z1265,Z1265⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R (R Z6206 u40 40) u82 82) u104 104),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3071,(R (R (R Z7021 u40 40) u70 70) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),(R Z4176 u48 48),(R Z7766 u118 118),(R u65 Z434 65)⟩,⟨(R u20 Z1412 20),Z5532,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2401,Z6600,Z2401,Z2401⟩,⟨(R u63 Z3241 63),(R (R Z7154 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4540 u48 48),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1736 u42 42),Z5717,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2636 113),(R Z6761 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3455,(R (R Z7260 u82 82) u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u20 Z879 20),(R Z4764 u48 48),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1913,Z5829,Z1913,Z1913⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6883 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3639,(R Z7389 u108 108),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3688,(R (R Z7432 u85 85) u118 118),(R u1 Z15 1)⟩,⟨(R u20 Z979 20),Z4854,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5968,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2956 113),(R Z6919 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R (R Z7667 u40 40) u104 104),(R u65 Z233 65)⟩,⟨(R Z1310 u30 30),Z5162,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2295,Z6292,Z2295,Z2295⟩,⟨Z3115,(R Z7053 u85 85),Z3115,Z3115⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4384,(R (R (R Z7801 u40 40) u104 104) u118 118),(R u106 (R u76 Z489 76) 106)⟩,⟨(R Z1499 u85 85),(R Z5562 u48 48),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2524 49),(R (R Z6650 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),(R Z7182 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u94 Z716 94),Z4588,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1808,Z5750,Z1808,Z1808⟩,⟨(R Z2696 u84 84),Z6808,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3515,(R (R Z7286 u82 82) u108 108),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R (R Z7571 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z1129,(R Z4879 u48 48),Z1129,Z1129⟩,⟨Z2083,(R (R (R Z6074 u40 40) u70 70) u104 104),Z2083,Z2083⟩,⟨(R u106 Z2994 106),(R (R (R Z6975 u40 40) u70 70) u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4006,(R Z7687 u118 118),(R u15 Z320 15)⟩,⟨Z1350,(R Z5427 u48 48),Z1350,Z1350⟩,⟨Z2343,Z6428,Z2343,Z2343⟩,⟨(R u127 Z3154 127),Z7097,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4430,(R (R Z7827 u40 40) u104 104),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5604 u48 48),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,(R Z6723 u70 70),Z2541,Z2541⟩,⟨Z3319,(R Z7215 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z748 79),(R Z4634 u48 48),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1838,(R Z5775 u48 48),Z1838,Z1838⟩,⟨Z2774,Z6840,Z2774,Z2774⟩,⟨Z3561,(R (R Z7325 u40 40) u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z88,Z3813,Z7611,Z88⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5107,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2169 106),Z6158,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3031 63),(R (R Z7004 u70 70) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4142,(R (R Z7751 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨Z1392,(R Z5499 u48 48),Z1392,Z1392⟩,⟨(R u106 Z2381 106),(R (R Z6543 u40 40) u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3203 u30 30),Z7136,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4514,(R Z7852 u118 118),(R (R u76 Z617 76) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5663,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2595 49),Z6745,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3392,(R (R Z7236 u82 82) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4714 u48 48),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1885,(R Z5803 u48 48),Z1885,Z1885⟩,⟨(R u127 Z2841 127),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3613,Z7359,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3849,Z7643,Z141⟩,⟨Z1283,(R Z5144 u48 48),Z1283,Z1283⟩,⟨Z2193,(R Z6212 u82 82),Z2193,Z2193⟩,⟨Z3085,(R (R Z7030 u70 70) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z446 65),Z4314,(R (R Z7776 u40 40) u104 104),(R u65 Z446 65)⟩,⟨(R u76 Z1426 76),(R Z5538 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6629 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7158 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4546,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u106 Z1752 106),Z5722,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u20 Z2657 20),Z6766,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3462,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u20 Z924 20),(R Z4809 u48 48),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1920,Z5836,Z1920,Z1920⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6891 u70 70),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3647,Z7396,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,(R (R Z7451 u85 85) u118 118),(R u65 Z20 65)⟩,⟨(R u20 Z986 20),Z4858,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5996,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨Z2966,(R Z6929 u70 70),Z2966,Z2966⟩⟩,⟨⟨Z256,Z3884,(R (R (R Z7671 u40 40) u104 104) u118 118),Z256⟩,⟨Z1317,Z5169,Z1317,Z1317⟩,⟨Z2319,(R Z6316 u85 85),Z2319,Z2319⟩,⟨(R Z3121 u108 108),Z7062,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u76 Z497 76),Z4388,(R (R Z7810 u108 108) u118 118),(R u76 Z497 76)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5576,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2528 113),(R Z6668 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),(R (R Z7186 u82 82) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4604,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1815,Z5755,Z1815,Z1815⟩,⟨Z2700,(R Z6813 u108 108),Z2700,Z2700⟩,⟨Z3522,(R Z7291 u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3745,Z7588,(R u1 Z38 1)⟩,⟨(R u88 Z1162 88),Z4893,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2105 u42 42),(R Z6090 u70 70),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3005 106),(R (R Z6980 u70 70) u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z335 79),Z4014,Z7738,(R u79 Z335 79)⟩,⟨Z1364,Z5444,Z1364,Z1364⟩,⟨Z2348,Z6448,Z2348,Z2348⟩,⟨(R u127 Z3165 127),(R Z7102 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4450,(R (R Z7831 u40 40) u104 104),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5615,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),(R Z6728 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,(R Z7221 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z752 79),Z4646,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1847,Z5780,Z1847,Z1847⟩,⟨(R Z2778 u22 22),(R Z6846 u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3574,Z7329,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R (R Z7615 u40 40) u104 104),(R u1 Z104 1)⟩,⟨Z1242,Z5113,Z1242,Z1242⟩,⟨(R u106 Z2179 106),(R (R Z6174 u82 82) u85 85),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3050 127),(R Z7010 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4150,Z7756,(R u88 Z396 88)⟩,⟨(R u20 Z1396 20),Z5510,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u106 Z2386 106),(R Z6564 u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u94 Z3219 94),Z7142,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z621 15),Z4519,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5683 u48 48),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),(R (R Z6749 u82 82) u85 85),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3399,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3399,Z3399⟩⟩,⟨⟨Z811,Z4722,Z811,Z811⟩,⟨Z1899,(R Z5811 u48 48),Z1899,Z1899⟩,⟨(R u127 Z2850 127),(R Z6874 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3617,Z7367,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3860,Z7648,(R Z163 u12 12)⟩,⟨Z1288,Z5148,Z1288,Z1288⟩,⟨Z2230,(R (R Z6228 u82 82) u118 118),Z2230,Z2230⟩,⟨Z3092,(R Z7035 u70 70),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z452 65),Z4334,(R (R Z7781 u40 40) u104 104),(R u65 Z452 65)⟩,⟨(R u76 Z1436 76),Z5542,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R (R Z6634 u40 40) u104 104) u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3254 127),(R Z7166 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z676,Z4566,Z676,Z676⟩,⟨Z1765,(R Z5728 u48 48),Z1765,Z1765⟩,⟨(R u20 Z2666 20),(R Z6774 u108 108),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3488,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3488,Z3488⟩⟩,⟨⟨Z960,Z4821,Z960,Z960⟩,⟨Z1929,(R Z5859 u48 48),Z1929,Z1929⟩,⟨(R u49 Z2920 49),(R (R Z6901 u70 70) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3654,(R (R (R Z7416 u40 40) u85 85) u104 104),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3725,(R (R (R (R Z7472 u40 40) u85 85) u104 104) u118 118),(R u65 Z24 65)⟩,⟨(R (R u20 Z993 20) u24 24),Z4866,(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨(R Z2002 u40 40),Z6008,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2978,(R Z6959 u70 70),Z2978,Z2978⟩⟩,⟨⟨(R Z270 u22 22),Z3915,(R Z7676 u118 118),(R Z270 u22 22)⟩,⟨Z1324,(R Z5187 u48 48),Z1324,Z1324⟩,⟨Z2328,(R Z6328 u85 85),Z2328,Z2328⟩,⟨(R u63 Z3125 63),(R Z7066 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),(R Z4406 u48 48),(R (R Z7819 u40 40) u104 104),(R u106 (R u76 Z501 76) 106)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5582 u48 48),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2532 113),Z6706,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3296 127),(R (R Z7192 u82 82) u85 85),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4612,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1821,Z5759,Z1821,Z1821⟩,⟨(R u49 Z2718 49),Z6819,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3538,(R Z7297 u85 85),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R Z7595 u118 118),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4900 u48 48),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2112 106),Z6120,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3010 106),(R (R (R Z6994 u40 40) u70 70) u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4034 u48 48),Z7742,(R u79 Z344 79)⟩,⟨Z1371,Z5464,Z1371,Z1371⟩,⟨Z2368,Z6472,Z2368,Z2368⟩,⟨Z3182,(R Z7113 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u76 Z602 76),Z4462,(R Z7836 u108 108),(R u76 Z602 76)⟩,⟨(R Z1629 u30 30),(R Z5628 u48 48),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2549 49),(R Z6733 u85 85),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3345,(R Z7228 u82 82),Z3345,Z3345⟩⟩,⟨⟨Z758,(R Z4679 u48 48),Z758,Z758⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5784 u48 48),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u63 Z2811 63),(R Z6854 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3579,Z7335,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R Z7623 u108 108),(R u65 Z117 65)⟩,⟨Z1259,(R Z5123 u48 48),Z1259,Z1259⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6186 u82 82),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3061 127),(R (R (R (R Z7017 u40 40) u70 70) u104 104) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4158,(R (R Z7761 u108 108) u118 118),(R u1 Z411 1)⟩,⟨(R u20 Z1403 20),(R Z5517 u48 48),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u106 Z2391 106),(R (R Z6576 u40 40) u104 104),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3233 63),(R Z7147 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4534,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1712,(R Z5713 u48 48),Z1712,Z1712⟩,⟨(R u113 Z2632 113),(R Z6755 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,(R (R Z7255 u82 82) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4758,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1906,Z5815,Z1906,Z1906⟩,⟨Z2860,Z6878,Z2860,Z2860⟩,⟨Z3632,(R (R Z7380 u40 40) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3866,(R (R Z7653 u40 40) u104 104),(R u76 Z182 76)⟩,⟨Z1296,(R Z5153 u48 48),Z1296,Z1296⟩,⟨(R Z2238 u108 108),Z6256,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3096,(R Z7040 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R Z480 u12 12),Z4350,(R Z7790 u108 108),(R Z480 u12 12)⟩,⟨Z1465,Z5550,Z1465,Z1465⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6640 u40 40) u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3258 127),Z7171,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4574 u48 48),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1788,(R Z5739 u48 48),Z1788,Z1788⟩,⟨Z2679,Z6778,Z2679,Z2679⟩,⟨Z3495,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R Z965 u84 84),Z4835,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1933,Z5866,Z1933,Z1933⟩,⟨Z2935,(R (R Z6908 u70 70) u82 82),Z2935,Z2935⟩,⟨Z3668,(R Z7422 u85 85),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3683,(R (R Z7429 u85 85) u108 108),(R u1 Z5 1)⟩,⟨(R u20 Z973 20),Z4850,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1944,Z5960,Z1944,Z1944⟩,⟨(R u113 Z2952 113),(R (R Z6914 u70 70) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3876,Z7664,(R u1 Z201 1)⟩,⟨Z1304,Z5159,Z1304,Z1304⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6276 u108 108),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3108,(R (R Z7048 u82 82) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4366,(R (R (R Z7798 u40 40) u104 104) u108 108),(R (R Z485 u12 12) u42 42)⟩,⟨(R u94 Z1480 94),Z5556,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2515 49),(R (R (R Z6646 u40 40) u104 104) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,(R Z7178 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u94 Z707 94),Z4585,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1798,(R Z5747 u48 48),Z1798,Z1798⟩,⟨Z2690,(R Z6790 u85 85),Z2690,Z2690⟩,⟨Z3510,(R (R Z7283 u82 82) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R (R Z7488 u85 85) u118 118),(R u65 Z29 65)⟩,⟨(R Z1045 u22 22),Z4874,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2027 u104 104),Z6028,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2989 u42 42),(R (R Z6969 u70 70) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z305 15),Z3994,(R Z7683 u118 118),(R u15 Z305 15)⟩,⟨Z1341,Z5420,Z1341,Z1341⟩,⟨Z2340,(R (R Z6422 u40 40) u104 104),Z2340,Z2340⟩,⟨(R u127 Z3151 127),(R Z7079 u85 85),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4418,(R (R (R Z7824 u40 40) u104 104) u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5596,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6718 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3316,(R (R Z7199 u82 82) u85 85),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z745 79),Z4619,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1832,Z5766,Z1832,Z1832⟩,⟨Z2755,(R Z6827 u118 118),Z2755,Z2755⟩,⟨Z3553,(R Z7306 u85 85),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,Z7604,(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5098 u48 48),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2135,(R (R Z6144 u40 40) u104 104),Z2135,Z2135⟩,⟨(R u63 Z3023 63),(R (R Z6999 u70 70) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z364,Z4130,(R (R Z7748 u40 40) u104 104),Z364⟩,⟨Z1388,(R Z5477 u48 48),Z1388,Z1388⟩,⟨Z2377,Z6536,Z2377,Z2377⟩,⟨(R Z3200 u30 30),(R Z7132 u108 108),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4498 u48 48),(R Z7847 u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5650,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2575 113),(R (R Z6741 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3376,(R (R Z7233 u82 82) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z786 79),Z4698,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5792 u48 48),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u127 Z2834 127),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3594,Z7342,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3845,(R Z7630 u118 118),(R u65 Z129 65)⟩,⟨Z1273,Z5139,Z1273,Z1273⟩,⟨Z2189,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2189,Z2189⟩,⟨Z3073,(R (R Z7025 u70 70) u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z437 65),Z4178,Z7767,(R u65 Z437 65)⟩,⟨(R Z1417 u12 12),Z5533,(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6602 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z7155 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4542,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1737 u42 42),Z5719,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2647,(R (R Z6762 u82 82) u118 118),Z2647,Z2647⟩,⟨Z3456,(R Z7262 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R Z889 u22 22),Z4765,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1917,(R Z5832 u48 48),Z1917,Z1917⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6884 u70 70) u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3641,(R Z7391 u108 108),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3697,(R Z7433 u85 85),(R u1 Z16 1)⟩,⟨(R u20 Z980 20),(R Z4855 u48 48),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z5978,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2958 113),(R Z6920 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3881,(R (R (R Z7668 u40 40) u104 104) u108 108),(R u65 Z238 65)⟩,⟨(R Z1311 u30 30),Z5163,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2300,(R Z6300 u85 85),Z2300,Z2300⟩,⟨(R Z3118 u108 108),Z7055,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u106 Z492 106),Z4385,(R (R Z7802 u40 40) u104 104),(R u106 Z492 106)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5564,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2525 113),(R (R Z6651 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R (R Z7183 u82 82) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4590,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1812,Z5751,Z1812,Z1812⟩,⟨(R Z2697 u84 84),Z6809,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3517,(R Z7287 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3739,(R Z7573 u108 108),Z35⟩,⟨Z1145,Z4881,Z1145,Z1145⟩,⟨Z2095,(R (R (R Z6075 u40 40) u70 70) u104 104),Z2095,Z2095⟩,⟨Z2995,(R (R Z6977 u70 70) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z328 79),Z4008,Z7733,(R u79 Z328 79)⟩,⟨Z1351,Z5433,Z1351,Z1351⟩,⟨Z2344,(R Z6432 u108 108),Z2344,Z2344⟩,⟨(R u127 Z3162 127),Z7098,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4432,(R (R (R Z7828 u40 40) u104 104) u118 118),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5606,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2542 49),(R (R (R Z6724 u40 40) u70 70) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R Z7217 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z749 79),(R Z4636 u48 48),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1841 u40 40),Z5776,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R Z2775 u22 22),(R (R Z6841 u40 40) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3563,Z7326,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3814,(R (R Z7612 u40 40) u104 104),(R u1 Z90 1)⟩,⟨Z1235,Z5109,Z1235,Z1235⟩,⟨(R u106 Z2170 106),(R Z6164 u118 118),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3037 63),(R Z7006 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4146,(R (R (R Z7752 u40 40) u104 104) u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨Z1393,(R Z5503 u48 48),Z1393,Z1393⟩,⟨Z2382,(R (R Z6544 u40 40) u104 104),Z2382,Z2382⟩,⟨(R u94 Z3210 94),(R (R Z7138 u40 40) u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z618,Z4516,Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5668 u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6746 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3394,(R Z7237 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4716 u48 48),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1886,(R Z5807 u48 48),Z1886,Z1886⟩,⟨(R u127 Z2846 127),(R (R Z6868 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3614,(R Z7360 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3854,Z7644,(R u20 Z147 20)⟩,⟨Z1285,Z5145,Z1285,Z1285⟩,⟨Z2199,(R (R Z6216 u82 82) u108 108),Z2199,Z2199⟩,⟨Z3086,(R Z7031 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z447 65),Z4318,(R (R (R Z7777 u40 40) u104 104) u108 108),(R u65 Z447 65)⟩,⟨Z1427,Z5539,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6630 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7163 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4550,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 Z1755 106),Z5723,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u20 Z2660 20),Z6767,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3464,(R Z7266 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u20 Z925 20),Z4812,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1922,(R Z5853 u48 48),Z1922,Z1922⟩,⟨Z2912,(R Z6893 u70 70),Z2912,Z2912⟩,⟨Z3649,(R Z7397 u118 118),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3704,(R (R (R (R Z7469 u40 40) u85 85) u104 104) u108 108),(R u65 Z21 65)⟩,⟨(R u20 Z990 20),Z4859,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1989,Z6000,Z1989,Z1989⟩,⟨Z2969,(R Z6931 u70 70),Z2969,Z2969⟩⟩,⟨⟨Z258,Z3885,(R (R Z7672 u40 40) u104 104),Z258⟩,⟨Z1318,(R Z5179 u48 48),Z1318,Z1318⟩,⟨Z2321,(R (R (R Z6322 u40 40) u85 85) u104 104),Z2321,Z2321⟩,⟨(R Z3122 u108 108),(R Z7063 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4398,(R Z7811 u108 108),(R u106 (R u76 Z498 76) 106)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5577 u48 48),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2529 113),Z6672,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),(R Z7187 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4606 u48 48),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,Z5756,Z1817,Z1817⟩,⟨(R u49 Z2706 49),Z6814,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3524,(R (R Z7292 u82 82) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3746,(R (R Z7590 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u88 Z1165 88),Z4895,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2107 u42 42),(R Z6100 u70 70),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3006,(R Z6981 u70 70),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z340 79),Z4016,(R Z7739 u118 118),(R u79 Z340 79)⟩,⟨Z1366,(R Z5450 u48 48),Z1366,Z1366⟩,⟨Z2356,Z6458,Z2356,Z2356⟩,⟨(R u127 Z3166 127),Z7104,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4454 u48 48),(R (R (R Z7832 u40 40) u104 104) u118 118),(R u76 Z593 76)⟩,⟨Z1606,Z5616,Z1606,Z1606⟩,⟨(R u49 Z2546 49),(R (R Z6729 u70 70) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R (R Z7222 u82 82) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z753 79),Z4674,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1848,Z5781,Z1848,Z1848⟩,⟨(R Z2779 u22 22),Z6847,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3575,(R Z7330 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z113,Z3827,(R (R (R Z7616 u40 40) u104 104) u118 118),Z113⟩,⟨Z1245,Z5114,Z1245,Z1245⟩,⟨(R u106 Z2180 106),(R (R Z6176 u82 82) u85 85),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3051 127),(R Z7012 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4152,(R Z7757 u118 118),(R (R Z401 u70 70) u104 104)⟩,⟨Z1398,Z5511,Z1398,Z1398⟩,⟨(R u106 Z2387 106),Z6568,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u94 Z3222 94),(R Z7143 u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z622 15),Z4520,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5694 u48 48),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6751 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3412,(R (R Z7252 u82 82) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4726,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1900,(R Z5812 u48 48),Z1900,Z1900⟩,⟨(R u127 Z2852 127),(R Z6875 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3618,(R (R Z7377 u40 40) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3861,Z7649,(R u76 Z172 76)⟩,⟨Z1290,Z5149,Z1290,Z1290⟩,⟨Z2235,(R Z6232 u82 82),Z2235,Z2235⟩,⟨Z3093,(R (R Z7036 u70 70) u118 118),Z3093,Z3093⟩⟩,⟨⟨Z455,Z4336,(R Z7785 u118 118),Z455⟩,⟨(R u76 Z1439 76),(R Z5547 u48 48),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R (R Z6636 u40 40) u104 104) u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3255 127),Z7167,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z682,Z4568,Z682,Z682⟩,⟨Z1770,Z5729,Z1770,Z1770⟩,⟨(R u20 Z2667 20),Z6775,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3489,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z961,(R Z4822 u48 48),Z961,Z961⟩,⟨Z1930,Z5860,Z1930,Z1930⟩,⟨(R u49 Z2921 49),(R (R Z6904 u70 70) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3658,(R (R Z7418 u85 85) u108 108),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3726,(R (R (R Z7473 u40 40) u85 85) u104 104),(R u65 Z25 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z4867,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2015,(R Z6012 u108 108),Z2015,Z2015⟩,⟨Z2980,(R Z6961 u70 70),Z2980,Z2980⟩⟩,⟨⟨(R Z271 u22 22),Z3934,(R Z7679 u108 108),(R Z271 u22 22)⟩,⟨(R u94 Z1326 94),(R Z5188 u48 48),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2329,(R (R Z6332 u85 85) u108 108),Z2329,Z2329⟩,⟨(R u63 Z3126 63),Z7067,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4407 u48 48),(R (R Z7820 u40 40) u104 104),(R u106 Z503 106)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5583 u48 48),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u113 Z2533 113),(R Z6712 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3297 127),(R (R Z7193 u82 82) u85 85),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4614,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1822,Z5760,Z1822,Z1822⟩,⟨(R u49 Z2719 49),Z6820,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3539,(R (R (R Z7300 u40 40) u85 85) u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,Z7596,(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4901,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2113 106),Z6132,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3011 106),(R Z6995 u70 70),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4036 u48 48),(R Z7743 u108 108),(R u79 Z346 79)⟩,⟨Z1375,(R Z5469 u48 48),Z1375,Z1375⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z6476 u108 108),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨Z3188,Z7115,Z3188,Z3188⟩⟩,⟨⟨(R u76 Z603 76),Z4466,(R Z7842 u118 118),(R u76 Z603 76)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5640,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2550 49),Z6735,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3352,(R Z7229 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z760 15),(R Z4680 u48 48),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5785 u48 48),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u63 Z2814 63),Z6855,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3585,(R (R Z7336 u40 40) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R Z7624 u108 108),(R u65 Z118 65)⟩,⟨Z1260,Z5125,Z1260,Z1260⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6196 u82 82),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3062 127),(R (R (R Z7018 u40 40) u70 70) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4170,(R Z7762 u108 108),(R u1 Z414 1)⟩,⟨(R u20 Z1405 20),Z5518,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u106 Z2392 106),Z6580,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3234 63),(R Z7150 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4537 u48 48),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1733 u42 42),Z5714,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2633 113),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,(R Z7256 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4759,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1907,Z5816,Z1907,Z1907⟩,⟨(R Z2881 u24 24),(R Z6879 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3633,(R (R (R Z7381 u40 40) u104 104) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3868,Z7657,(R u76 Z185 76)⟩,⟨Z1297,Z5154,Z1297,Z1297⟩,⟨(R Z2240 u108 108),Z6260,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3097,(R Z7041 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4354 u48 48),(R Z7792 u118 118),(R (R Z481 u12 12) u42 42)⟩,⟨(R Z1469 u30 30),Z5551,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2509 49),(R (R Z6641 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),(R Z7172 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z693,(R Z4576 u48 48),Z693,Z693⟩,⟨Z1789,(R Z5743 u48 48),Z1789,Z1789⟩,⟨Z2681,(R Z6781 u85 85),Z2681,Z2681⟩,⟨Z3496,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R Z966 u84 84),Z4836,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1934,(R Z5869 u48 48),Z1934,Z1934⟩,⟨(R u113 Z2940 113),(R (R Z6909 u70 70) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3670,(R Z7424 u85 85),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R Z7430 u85 85),(R u1 Z9 1)⟩,⟨(R u20 Z974 20),Z4851,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1950 u40 40),(R Z5962 u82 82),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2953 113),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3878,(R Z7665 u118 118),(R u1 Z206 1)⟩,⟨Z1308,Z5160,Z1308,Z1308⟩,⟨(R (R Z2267 u12 12) u48 48),Z6283,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3110,(R Z7050 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u76 Z486 76),Z4370,(R (R Z7799 u40 40) u104 104),(R u76 Z486 76)⟩,⟨(R u94 Z1483 94),Z5557,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2518 49),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R Z7179 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4586,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1799,(R Z5748 u48 48),Z1799,Z1799⟩,⟨Z2694,(R Z6792 u85 85),Z2694,Z2694⟩,⟨Z3512,(R (R Z7284 u82 82) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,Z7568,(R u65 Z31 65)⟩,⟨(R Z1046 u22 22),Z4877,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2028 u104 104),(R Z6052 u70 70),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2990 u42 42),(R Z6972 u70 70),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),Z3998,(R Z7685 u118 118),(R u15 Z308 15)⟩,⟨Z1343,Z5422,Z1343,Z1343⟩,⟨Z2341,(R (R Z6423 u40 40) u104 104),Z2341,Z2341⟩,⟨(R u127 Z3152 127),(R Z7081 u85 85),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4422,(R (R (R (R Z7825 u40 40) u104 104) u108 108) u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5598,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2539 113),(R Z6719 u70 70),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3317,(R (R (R Z7200 u82 82) u85 85) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z746 79),Z4620,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1833,Z5767,Z1833,Z1833⟩,⟨Z2764,Z6828,Z2764,Z2764⟩,⟨Z3557,Z7320,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,Z7606,(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5104,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2167 106),Z6148,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3024 63),(R Z7001 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4134,(R (R (R Z7749 u40 40) u104 104) u108 108),(R Z374 u24 24)⟩,⟨Z1389,Z5479,Z1389,Z1389⟩,⟨(R u106 Z2379 106),(R (R Z6541 u40 40) u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3201 u30 30),Z7134,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4500 u48 48),(R (R Z7848 u108 108) u118 118),(R (R u76 Z615 76) u108 108)⟩,⟨(R u88 Z1650 88),Z5652,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6743 u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3378,(R Z7234 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z788 79),(R Z4710 u48 48),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,Z5793,Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R (R Z6865 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3595,(R (R Z7355 u40 40) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3847,Z7631,(R u65 Z130 65)⟩,⟨Z1274,Z5140,Z1274,Z1274⟩,⟨Z2191,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2191,Z2191⟩,⟨Z3074,(R (R Z7028 u70 70) u108 108),Z3074,Z3074⟩⟩,⟨⟨(R u65 Z440 65),Z4182,(R Z7768 u118 118),(R u65 Z440 65)⟩,⟨(R u76 Z1423 76),Z5534,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6604 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4543,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u106 Z1749 106),Z5720,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u20 Z2654 20),(R Z6763 u82 82),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3458,(R (R Z7263 u82 82) u118 118),Z3458,Z3458⟩⟩,⟨⟨Z917,Z4766,Z917,Z917⟩,⟨Z1918,(R Z5833 u48 48),Z1918,Z1918⟩,⟨(R u88 Z2892 88),(R Z6885 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3642,Z7392,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3699,(R (R (R Z7446 u40 40) u85 85) u104 104),(R u1 Z18 1)⟩,⟨(R u20 Z984 20),Z4856,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5980,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨Z2961,(R Z6922 u70 70),Z2961,Z2961⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3882,(R (R Z7669 u40 40) u104 104),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1314 u30 30),Z5164,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2317,(R Z6302 u85 85),Z2317,Z2317⟩,⟨Z3119,Z7058,Z3119,Z3119⟩⟩,⟨⟨(R u106 Z495 106),Z4386,(R Z7806 u118 118),(R u106 Z495 106)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5565,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u113 Z2526 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),(R Z7184 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4592,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1813,Z5752,Z1813,Z1813⟩,⟨(R Z2698 u84 84),(R (R Z6811 u40 40) u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3519,(R (R Z7288 u82 82) u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,Z7575,(R u1 Z36 1)⟩,⟨(R Z1154 u24 24),Z4882,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2096,(R (R (R Z6076 u40 40) u70 70) u104 104),Z2096,Z2096⟩,⟨(R u106 Z2997 106),(R Z6978 u70 70),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4010,(R (R Z7734 u40 40) u104 104),(R u79 Z331 79)⟩,⟨Z1357,(R Z5439 u48 48),Z1357,Z1357⟩,⟨Z2345,Z6438,Z2345,Z2345⟩,⟨(R u127 Z3163 127),Z7099,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4434,(R (R Z7829 u40 40) u104 104),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5608,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),(R (R Z6726 u70 70) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3321,(R Z7218 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z750 79),Z4638,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1843 u40 40),Z5778,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2776 u22 22),(R Z6843 u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3566,(R Z7327 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,(R (R (R Z7613 u40 40) u104 104) u108 108),(R u1 Z91 1)⟩,⟨Z1236,(R Z5111 u48 48),Z1236,Z1236⟩,⟨(R u106 Z2171 106),Z6168,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3045 127),(R (R Z7007 u70 70) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4147,(R (R Z7753 u40 40) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨Z1394,(R Z5504 u48 48),Z1394,Z1394⟩,⟨Z2383,Z6548,Z2383,Z2383⟩,⟨(R u94 Z3213 94),Z7139,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z619 15),Z4517,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5670,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2607 49),Z6747,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3395,(R Z7248 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z793 79),(R Z4718 u48 48),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1894,Z5808,Z1894,Z1894⟩,⟨(R u127 Z2847 127),(R Z6869 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3615,Z7361,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3858,(R (R Z7645 u40 40) u104 104),(R u20 Z153 20)⟩,⟨Z1286,Z5146,Z1286,Z1286⟩,⟨Z2214,(R Z6222 u82 82),Z2214,Z2214⟩,⟨Z3087,(R (R Z7032 u70 70) u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z449 65),Z4322,(R (R Z7778 u40 40) u104 104),(R u65 Z449 65)⟩,⟨(R u76 Z1430 76),Z5540,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6631 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7164 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z669,Z4552,Z669,Z669⟩,⟨(R u106 Z1756 106),Z5724,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2664,Z6769,Z2664,Z2664⟩,⟨Z3465,(R (R Z7267 u82 82) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u20 Z926 20),Z4815,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1923,(R Z5857 u48 48),Z1923,Z1923⟩,⟨(R u49 Z2914 49),(R (R (R Z6894 u40 40) u70 70) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3651,(R Z7411 u85 85),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3706,(R (R (R Z7470 u40 40) u85 85) u104 104),(R u65 Z22 65)⟩,⟨(R (R u20 Z991 20) u24 24),Z4863,(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1990,(R (R Z6002 u40 40) u104 104),Z1990,Z1990⟩,⟨Z2972,(R (R (R (R Z6939 u40 40) u70 70) u85 85) u104 104),Z2972,Z2972⟩⟩,⟨⟨Z262,Z3886,(R Z7673 u108 108),Z262⟩,⟨(R u94 Z1320 94),Z5181,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2326,(R (R (R Z6323 u40 40) u85 85) u104 104),Z2326,Z2326⟩,⟨(R Z3123 u108 108),Z7064,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u76 Z499 76),Z4402,(R Z7813 u118 118),(R u76 Z499 76)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5578,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 Z2530 113),(R Z6688 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),(R (R Z7189 u82 82) u85 85),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4608 u48 48),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1818,(R Z5757 u48 48),Z1818,Z1818⟩,⟨(R u49 Z2707 49),Z6815,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3525,(R Z7294 u85 85),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R Z7592 u108 108),(R u1 Z40 1)⟩,⟨Z1174,(R Z4898 u48 48),Z1174,Z1174⟩,⟨(R Z2108 u42 42),(R Z6102 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3007 106),(R Z6992 u70 70),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z341 79),Z4018,Z7740,(R u79 Z341 79)⟩,⟨Z1369,Z5455,Z1369,Z1369⟩,⟨Z2357,(R (R Z6466 u40 40) u104 104),Z2357,Z2357⟩,⟨Z3175,(R Z7105 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z594 76),(R Z4456 u48 48),(R Z7834 u108 108),(R u76 Z594 76)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5621 u48 48),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2547 49),(R Z6730 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,(R Z7224 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z754 79),(R Z4677 u48 48),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1854,Z5782,Z1854,Z1854⟩,⟨Z2806,(R (R Z6849 u40 40) u104 104),Z2806,Z2806⟩,⟨Z3577,Z7331,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3828,(R (R Z7617 u40 40) u104 104),(R u65 Z115 65)⟩,⟨Z1247,Z5116,Z1247,Z1247⟩,⟨(R u106 Z2181 106),(R Z6182 u82 82),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3056 127),(R (R Z7014 u70 70) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z406,Z4154,(R Z7759 u108 108),Z406⟩,⟨(R u20 Z1399 20),Z5512,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2389,Z6572,Z2389,Z2389⟩,⟨(R Z3224 u118 118),Z7144,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z630 15),Z4522,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5703 u48 48),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6752 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3413,(R Z7253 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4730,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1901,(R Z5813 u48 48),Z1901,Z1901⟩,⟨Z2855,(R (R Z6876 u108 108) u118 118),Z2855,Z2855⟩,⟨Z3619,(R (R (R Z7378 u40 40) u104 104) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3862,(R Z7650 u118 118),(R u76 Z176 76)⟩,⟨Z1291,Z5151,Z1291,Z1291⟩,⟨(R Z2236 u108 108),Z6243,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3094,(R Z7037 u82 82),Z3094,Z3094⟩⟩,⟨⟨Z459,Z4338,(R Z7788 u108 108),Z459⟩,⟨(R Z1442 u84 84),Z5548,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2503 u108 108),(R (R Z6638 u40 40) u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3256 127),(R Z7168 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z684,Z4570,Z684,Z684⟩,⟨Z1782,Z5730,Z1782,Z1782⟩,⟨Z2668,Z6776,Z2668,Z2668⟩,⟨Z3491,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z963,Z4824,Z963,Z963⟩,⟨Z1931,(R Z5864 u48 48),Z1931,Z1931⟩,⟨(R u49 Z2927 49),(R (R Z6905 u70 70) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3660,(R Z7420 u85 85),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3729,(R (R Z7480 u85 85) u108 108),(R u65 Z26 65)⟩,⟨(R (R u20 Z996 20) u24 24),Z4870,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z2016,Z6018,Z2016,Z2016⟩,⟨(R Z2986 u42 42),(R (R (R Z6964 u40 40) u70 70) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z272 u22 22),Z3939,(R (R Z7680 u108 108) u118 118),(R Z272 u22 22)⟩,⟨(R u94 Z1327 94),(R Z5189 u48 48),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2330,(R Z6348 u85 85),Z2330,Z2330⟩,⟨(R u63 Z3127 63),(R Z7069 u85 85),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4408 u48 48),(R (R (R Z7821 u40 40) u104 104) u118 118),(R u106 Z504 106)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5584,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u113 Z2534 113),(R Z6713 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3298 127),(R (R Z7194 u82 82) u85 85),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4616,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1826,Z5763,Z1826,Z1826⟩,⟨(R u113 Z2738 113),(R (R Z6822 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3540,(R (R Z7302 u85 85) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3771,(R (R Z7598 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4902,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2115 106),Z6136,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3013,(R (R Z6996 u70 70) u108 108),Z3013,Z3013⟩⟩,⟨⟨Z349,Z4038,Z7744,Z349⟩,⟨Z1376,Z5470,Z1376,Z1376⟩,⟨(R (R Z2370 u42 42) u48 48),Z6482,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3194,(R Z7116 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u76 Z605 76),Z4476,(R Z7843 u108 108),(R u76 Z605 76)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5643 u48 48),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2551 49),Z6736,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3359,(R Z7230 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z761 15),Z4690,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1867 u104 104),Z5786,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z2815 63),(R Z6858 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3589,(R Z7338 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R Z7626 u108 108),(R u65 Z126 65)⟩,⟨Z1261,Z5128,Z1261,Z1261⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6200 u82 82),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3063 127),(R (R (R Z7019 u40 40) u70 70) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4174 u48 48),Z7763,(R u1 Z415 1)⟩,⟨Z1407,Z5521,Z1407,Z1407⟩,⟨(R u106 Z2393 106),(R Z6584 u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3237 63),(R (R Z7152 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4538 u48 48),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1734 u42 42),Z5715,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2634 113),(R (R Z6759 u82 82) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3451,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4760,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,Z5825,Z1911,Z1911⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6881 u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3635,(R (R Z7382 u40 40) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3873,Z7659,(R Z190 u84 84)⟩,⟨Z1298,Z5155,Z1298,Z1298⟩,⟨Z2241,(R (R Z6266 u40 40) u104 104),Z2241,Z2241⟩,⟨Z3099,(R Z7043 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z4356 u48 48),Z7795,(R (R Z482 u12 12) u42 42)⟩,⟨(R Z1470 u30 30),Z5553,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2510 49),(R (R Z6642 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),(R (R Z7173 u82 82) u85 85),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4580,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1791,Z5744,Z1791,Z1791⟩,⟨Z2684,(R Z6783 u85 85),Z2684,Z2684⟩,⟨Z3498,(R (R Z7278 u82 82) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z967 u84 84),Z4837,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1941,(R Z5870 u48 48),Z1941,Z1941⟩,⟨(R u113 Z2943 113),(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3677,(R Z7426 u85 85),Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34870 ok34870)
