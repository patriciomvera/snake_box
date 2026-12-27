import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s17407 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113255469662232) (lf 57349) (lf 57349)) (node (lf 102816619585683) (lf 127550597431391) (lf 102816619585683) (lf 102816619585683)) (lf 1925283) (lf 3293509)) (node (node (lf 79791760605869320014209028) (lf 864790089333997620) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 94298575369917379513745432) (lf 882780301003620360) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 7584210991) (lf 3219847)) (node (node (lf 3691192343) (lf 113263388573774) (lf 3691192343) (lf 3691192343)) (node (lf 1630279) (lf 882786895388819476) (lf 1630279) (lf 1630279)) (lf 8389615707) (lf 105564055601216)) (node (node (lf 352291) (lf 891794096455729172) (lf 352291) (lf 352291)) (node (lf 1728709) (lf 8117396146029278461990) (lf 1728709) (lf 1728709)) (lf 3211529) (lf 810727105817378832))) (node (node (node (lf 1204363) (lf 112160655605788) (lf 1204363) (lf 1204363)) (node (lf 64324987297813) (lf 6124985639985762959368) (lf 64324987297813) (lf 64324987297813)) (lf 134155989721284) (lf 3342673)) (node (node (lf 1206980094170578948) (lf 8855364995867386429492) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1126004372998078618) (lf 747678904554258444) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 13577380161132323242088) (lf 89619861667856)) (node (node (lf 10537361555) (lf 1135039055815114838) (lf 10537361555) (lf 10537361555)) (node (lf 57729259986953) (lf 9002902902068126203924) (lf 57729259986953) (lf 57729259986953)) (lf 14020102025499227619420) (lf 131948912115779)) (node (node (lf 88859811120685952352403462) (lf 108858027065380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1794139) (lf 1098979471933243434) (lf 1794139) (lf 1794139)) (lf 3490073) (lf 112159850414096))) (node (node (node (lf 4630814725) (lf 105561169854504) (lf 4630814725) (lf 4630814725)) (node (lf 65424633159703) (lf 891787497707962376) (lf 65424633159703) (lf 65424633159703)) (lf 9076870068535266164902) (lf 3318163)) (node (node (lf 13892968591) (lf 105558888218688) (lf 13892968591) (lf 13892968591)) (node (lf 516151) (lf 1098976173398310924) (lf 516151) (lf 516151)) (lf 16309182643) (lf 85766403588124)) (node (node (lf 270363) (lf 990866690986729480) (lf 270363) (lf 270363)) (node (lf 8634004080183119200394) (lf 882803388063301668) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2105595) (lf 702640708586242064)) (node (node (lf 57728185999369) (lf 107764957872170) (lf 57728185999369) (lf 57728185999369)) (node (lf 16980353243) (lf 7305793459875714990136) (lf 16980353243) (lf 16980353243)) (lf 3424553) (lf 13690535960))) (node (node (node (lf 11208351879) (lf 8053768232) (lf 11208351879) (lf 11208351879)) (node (lf 35737953558569) (lf 1044909887320309768) (lf 35737953558569) (lf 35737953558569)) (lf 1925227) (lf 3244397)) (node (node (lf 14161207443) (lf 1135012667536113728) (lf 14161207443) (lf 14161207443)) (node (lf 614467) (lf 81366679322644) (lf 614467) (lf 614467)) (lf 7986896983) (lf 138546787147816)) (node (node (lf 1564815) (lf 107758515421196) (lf 1564815) (lf 1564815)) (node (lf 7583948873) (lf 1098987168514752548) (lf 7583948873) (lf 7583948873)) (lf 8657969217) (lf 702640711539064848)) (node (node (lf 1071961176664227982) (lf 107764958199876) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 17181671584) (lf 8560199085085080240196) (lf 17181671584) (lf 17181671584)) (lf 3359035) (lf 112163071459352)))) (node (node (node (node (lf 155659) (lf 131949449314328) (lf 155659) (lf 155659)) (node (lf 8929061900174174208146) (lf 666607512983797768) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 7315726437) (lf 3260743)) (node (node (lf 9195012228) (lf 8855301945472603127860) (lf 9195012228) (lf 9195012228)) (node (lf 105565532897460) (lf 891787500258377736) (lf 105565532897460) (lf 105565532897460)) (lf 16175194347) (lf 3441021)) (node (node (lf 12282159251) (lf 13691191382) (lf 12282159251) (lf 12282159251)) (node (lf 98530627489893313900199942) (lf 8560090972305744085012) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16980599019) (lf 1080969474624847936)) (node (node (lf 10773132748219717271556) (lf 105013293449236) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 16443400389) (lf 8560172046994641551398) (lf 16443400389) (lf 16443400389)) (lf 3178765) (lf 7600923328666862616592))) (node (node (node (lf 1597587) (lf 1080976071224852508) (lf 1597587) (lf 1597587)) (node (lf 12148170901) (lf 7231790284410349322248) (lf 12148170901) (lf 12148170901)) (lf 7986798631) (lf 3277139)) (node (node (lf 3154255887) (lf 1080962874669400116) (lf 3154255887) (lf 3154255887)) (node (lf 2072763) (lf 91262015537164) (lf 2072763) (lf 2072763)) (lf 1990771) (lf 112161125957648)) (node (node (lf 14698111115) (lf 107764958093380) (lf 14698111115) (lf 14698111115)) (node (lf 7047028745) (lf 801731996492808228) (lf 7047028745) (lf 7047028745)) (lf 141304224719069) (lf 13691805782)) (node (node (lf 1035923583015338118) (lf 12818677796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 104576584825608357357895706) (lf 1044943972181000234) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3473695) (lf 981863889644470288))) (node (node (node (lf 107762072748165) (lf 119852807815208) (lf 107762072748165) (lf 107762072748165)) (node (lf 101717107859607) (lf 74774038741000) (lf 101717107859607) (lf 101717107859607)) (lf 66528037642281) (lf 3228003)) (node (node (lf 1140957193) (lf 927853686309896256) (lf 1140957193) (lf 1140957193)) (node (lf 1564855) (lf 990893079265738764) (lf 1564855) (lf 1564855)) (lf 68727597867061) (lf 98966985670696)) (node (node (lf 778267) (lf 105012488142856) (lf 778267) (lf 778267)) (node (lf 120960038027460) (lf 882806686598234148) (lf 120960038027460) (lf 120960038027460)) (lf 2056439) (lf 837748699420622864)) (node (node (lf 10920940896786378424328) (lf 1044940128856637490) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 2072797) (lf 8560181064089500958776) (lf 2072797) (lf 2072797)) (lf 3309867) (lf 95662343831576))) (node (node (node (lf 13356032135) (lf 6715425586424339398702) (lf 13356032135) (lf 13356032135)) (node (lf 66524279136297) (lf 8560090965708674318344) (lf 66524279136297) (lf 66524279136297)) (lf 7181262891) (lf 3482023)) (node (node (lf 7748434236364146507923) (lf 131955086458952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1663171) (lf 891794094777729044) (lf 1663171) (lf 1663171)) (lf 16577781943) (lf 864786796906020910)) (node (node (lf 2214830097) (lf 7248535564) (lf 2214830097) (lf 2214830097)) (node (lf 184725470298184) (lf 134148204101668) (lf 184725470298184) (lf 184725470298184)) (lf 2105537) (lf 864770297587630096)) (node (node (lf 1974465) (lf 945864779774967878) (lf 1974465) (lf 1974465)) (node (lf 942147) (lf 9003056050843736145988) (lf 942147) (lf 942147)) (lf 3522875) (lf 13690798104)))) (node (node (node (node (lf 1138821) (lf 85769960357916) (lf 1138821) (lf 1138821)) (node (lf 31339638579221) (lf 801715503818178568) (lf 31339638579221) (lf 31339638579221)) (lf 7852630117) (lf 3244363)) (node (node (lf 5033271307) (lf 927840484519903284) (lf 5033271307) (lf 5033271307)) (node (lf 1531963) (lf 9002920909869565952008) (lf 1531963) (lf 1531963)) (lf 16040943823) (lf 3383707)) (node (node (lf 10330428900450345598996) (lf 981897974504931406) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 113263053914246) (lf 8560117993903508357140) (lf 113263053914246) (lf 113263053914246)) (lf 16846250203) (lf 13690798115)) (node (node (lf 1368103) (lf 91265840758820) (lf 1368103) (lf 1368103)) (node (lf 2007237) (lf 1044926380263669798) (lf 2007237) (lf 2007237)) (lf 3326221) (lf 9298023783451228373008))) (node (node (node (lf 1409359877) (lf 98960878764072) (lf 1409359877) (lf 1409359877)) (node (lf 16443154581) (lf 8559955857719852957704) (lf 16443154581) (lf 16443154581)) (lf 16577798375) (lf 3424599)) (node (node (lf 5301985295) (lf 864791192066850870) (lf 5301985295) (lf 5301985295)) (node (lf 2072769) (lf 7248052236) (lf 2072769) (lf 2072769)) (lf 7986896979) (lf 10939072536)) (node (node (lf 15944730714125) (lf 666607518017028104) (lf 15944730714125) (lf 15944730714125)) (node (lf 12175256455500754599946) (lf 1044926379994693668) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1056887) (lf 13691805816)) (node (node (lf 22542605918217) (lf 860285396503117862) (lf 22542605918217) (lf 22542605918217)) (node (lf 1126020867820241050) (lf 9002839868166017318962) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3227941) (lf 810733698323546136))) (node (node (node (lf 4764852231) (lf 113263388508200) (lf 4764852231) (lf 4764852231)) (node (lf 9076653869361651925158) (lf 8560036922513145774088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 108807456308923179341512744) (lf 3424615)) (node (node (lf 1204243) (lf 1135019269169315904) (lf 1204243) (lf 1204243)) (node (lf 1441222253865320504) (lf 891820483057057804) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 13724918087124272316468) (lf 105557613084712)) (node (node (lf 1319067) (lf 105013292728332) (lf 1319067) (lf 1319067)) (node (lf 1695823) (lf 1044936275599491108) (lf 1695823) (lf 1695823)) (lf 1958079) (lf 927820693310210064)) (node (node (lf 10994736874783047434250) (lf 1098983324787834936) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16980353181) (lf 8560280143281303289912) (lf 16980353181) (lf 16980353181)) (lf 3506479) (lf 98960878764056))) (node (node (node (lf 22541129293831) (lf 112161863565358) (lf 22541129293831) (lf 22541129293831)) (node (lf 66524816023605) (lf 7453313342881852227592) (lf 66524816023605) (lf 66524816023605)) (lf 68727060930661) (lf 3342709)) (node (node (lf 83417800140907063963435012) (lf 1080977167783411784) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1459205866317692932) (lf 747678904822841364) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 113643749955258445950943288) (lf 95668451344430)) (node (node (lf 4362346513) (lf 81370236092436) (lf 4362346513) (lf 4362346513)) (node (lf 1728595) (lf 1044926379994726438) (lf 1728595) (lf 1728595)) (lf 3227907) (lf 79172890591248)) (node (node (lf 1466419) (lf 111057922941002) (lf 1466419) (lf 1466419)) (node (lf 1990885) (lf 9003056051943247773766) (lf 1990885) (lf 1990885)) (lf 3440961) (lf 8053653528)))) (node (node (node (node (lf 1138823) (lf 8855247889082935050268) (lf 1138823) (lf 1138823)) (node (lf 64324987412501) (lf 1044909887320064008) (lf 64324987412501) (lf 64324987412501)) (lf 7852564517) (lf 3211601)) (node (node (lf 15944059559947) (lf 98964100153396) (lf 15944059559947) (lf 15944059559947)) (node (lf 11585104751532957909018) (lf 1044909887589253128) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 7584211053) (lf 3539327)) (node (node (lf 1946378251) (lf 1135020364117508174) (lf 1946378251) (lf 1946378251)) (node (lf 57729259987013) (lf 8560172037099036901396) (lf 57729259987013) (lf 57729259987013)) (lf 68727732084845) (lf 113260637044808)) (node (node (lf 30239724199943) (lf 105015708942372) (lf 30239724199943) (lf 30239724199943)) (node (lf 14832672917) (lf 1098976173398310954) (lf 14832672917) (lf 14832672917)) (lf 3277077) (lf 1080943082922901520))) (node (node (node (lf 2483134469) (lf 105557948629032) (lf 2483134469) (lf 2483134469)) (node (lf 31339772796951) (lf 74769609555976) (lf 31339772796951) (lf 31339772796951)) (lf 16040911015) (lf 3195229)) (node (node (lf 13892722831) (lf 9298023806540972556346) (lf 13892722831) (lf 13892722831)) (node (lf 1135012671697354908) (lf 1044926379994693644) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 16846332147) (lf 13691805720)) (node (node (lf 10478164982626875817996) (lf 860288693024784392) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 113813212455051) (lf 101158828195876) (lf 113813212455051) (lf 113813212455051)) (lf 974959) (lf 131952334995542)) (node (node (lf 57727112241161) (lf 990896932522786854) (lf 57727112241161) (lf 57727112241161)) (node (lf 191323345494106) (lf 8560280139982768406578) (lf 191323345494106) (lf 191323345494106)) (lf 3162407) (lf 98959536488472))) (node (node (node (lf 9597689991) (lf 138552156323880) (lf 9597689991) (lf 9597689991)) (node (lf 1515577) (lf 828737101985300488) (lf 1515577) (lf 1515577)) (lf 131957033582820) (lf 3309929)) (node (node (lf 5570256915) (lf 981890277923536960) (lf 5570256915) (lf 5570256915)) (node (lf 1581217) (lf 1098986069003108364) (lf 1581217) (lf 1581217)) (lf 2023543) (lf 10939449384)) (node (node (lf 1269911) (lf 105014500835340) (lf 1269911) (lf 1269911)) (node (lf 130855776895174) (lf 1044942872669356068) (lf 130855776895174) (lf 130855776895174)) (lf 8658067569) (lf 79172890460176)) (node (node (lf 61026049810471) (lf 945863680263340100) (lf 61026049810471) (lf 61026049810471)) (node (lf 778331) (lf 1098979471933669432) (lf 778331) (lf 778331)) (lf 3359031) (lf 100060390408216))) (node (node (node (lf 40134926082057) (lf 7084369478396991160372) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737953443865) (lf 9002839845076273135624) (lf 35737953443865) (lf 35737953443865)) (lf 1639378441600868458) (lf 3449251)) (node (node (lf 10537312389) (lf 138546787303496) (lf 10537312389) (lf 10537312389)) (node (lf 15369609413) (lf 747678909252026388) (lf 15369609413) (lf 15369609413)) (lf 13872528070710125199416) (lf 98966986227764)) (node (node (lf 1319057) (lf 801722103908155412) (lf 1319057) (lf 1319057)) (node (lf 12470512451469747699730) (lf 9002812839971183280166) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3326211) (lf 918833289694183440)) (node (node (lf 92487031319405306755432466) (lf 1098993765584724050) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1990887) (lf 3178821) (lf 119860458373144))))) (node (node (node (node (node (lf 90117) (lf 113257751363608) (lf 90117) (lf 90117)) (node (lf 6863008549520194945170) (lf 1099005865245966440) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1990819) (lf 3342661)) (node (node (lf 79174032212100) (lf 918839889179967540) (lf 79174032212100) (lf 79174032212100)) (node (lf 94300641436780481776877608) (lf 9002893888271801679880) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 7449960527) (lf 3375485)) (node (node (lf 5838675991) (lf 113263388852302) (lf 5838675991) (lf 5838675991)) (node (lf 47834058006599) (lf 1098959680723828756) (lf 47834058006599) (lf 47834058006599)) (lf 8389615675) (lf 112163273834560)) (node (node (lf 417827) (lf 945837291984273428) (lf 417827) (lf 417827)) (node (lf 2007251) (lf 8560118003799113007142) (lf 2007251) (lf 2007251)) (lf 3293449) (lf 918836588229115920))) (node (node (node (lf 1335435) (lf 927827290380369948) (lf 1335435) (lf 1335435)) (node (lf 12416622771) (lf 666607514460258312) (lf 12416622771) (lf 12416622771)) (lf 1892455) (lf 3162451)) (node (node (lf 1206980094371930116) (lf 927840487338524724) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1581243) (lf 828743699054886924) (lf 1581243) (lf 1581243)) (lf 16175194345) (lf 783715955024183312)) (node (node (lf 10537361547) (lf 1135039055815180400) (lf 10537361547) (lf 10537361547)) (node (lf 7047028805) (lf 9003056024455457079316) (lf 7047028805) (lf 7047028805)) (lf 14020102025499227553884) (lf 10939727944)) (node (node (lf 127005875364007) (lf 115455096930340) (lf 127005875364007) (lf 127005875364007)) (node (lf 51133398278219) (lf 891820483057057834) (lf 51133398278219) (lf 51133398278219)) (lf 3490077) (lf 112159850692624))) (node (node (node (lf 10000343173) (lf 13690798120) (lf 10000343173) (lf 10000343173)) (node (lf 93696104730989123407855638) (lf 909801896485879816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1908841) (lf 3514795)) (node (node (lf 1187857) (lf 1080969471201968192) (lf 1187857) (lf 1187857)) (node (lf 516143) (lf 882806686598234124) (lf 516143) (lf 516143)) (lf 2007157) (lf 783715955829489692)) (node (node (lf 270359) (lf 990866691188293640) (lf 270359) (lf 270359)) (node (lf 8634058123378647646346) (lf 891810587452260388) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2105591) (lf 79167521751056)) (node (node (lf 10920724715757726105608) (lf 107758515421226) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14832853197) (lf 8560172056890246201400) (lf 14832853197) (lf 14832853197)) (lf 3162411) (lf 113254932480024))) (node (node (node (lf 13355835527) (lf 119854821228584) (lf 13355835527) (lf 13355835527)) (node (lf 35737953558553) (lf 74774038790152) (lf 35737953558553) (lf 35737953558553)) (lf 7315742795) (lf 3309933)) (node (node (lf 12013756563) (lf 113263388508232) (lf 12013756563) (lf 12013756563)) (node (lf 680003) (lf 801722100888141844) (lf 680003) (lf 680003)) (lf 7986798679) (lf 810743601377476654)) (node (node (lf 855771900466610318) (lf 115461539381260) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 5302198289) (lf 1044956066809085988) (lf 5302198289) (lf 5302198289)) (lf 17249050865) (lf 918820095554453520)) (node (node (lf 1433745) (lf 107759388057668) (lf 1433745) (lf 1433745)) (node (lf 876645) (lf 8560235113882099269700) (lf 876645) (lf 876645)) (lf 3391803) (lf 927847081589604376)))) (node (node (node (node (lf 548883) (lf 1135039055815114776) (lf 548883) (lf 548883)) (node (lf 8929061901273685835922) (lf 74769206706184) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7852597349) (lf 3293511)) (node (node (lf 9664798854) (lf 864790092555223092) (lf 9664798854) (lf 9664798854)) (node (lf 12416630964) (lf 9002902895471056437256) (lf 12416630964) (lf 12416630964)) (lf 16175194343) (lf 3506557)) (node (node (lf 12282159239) (lf 138552156323926) (lf 12282159239) (lf 12282159239)) (node (lf 98531217785703672605851654) (lf 9002812830075578630164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16980599003) (lf 105564055994432)) (node (node (lf 10773348921001831055364) (lf 81371108990996) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1810629) (lf 882796793678037030) (lf 1810629) (lf 1810629)) (lf 3244301) (lf 864770299064221712))) (node (node (node (lf 7158066364012550996100) (lf 112160655999004) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16443154611) (lf 7305577260705321746440) (lf 16443154611) (lf 16443154611)) (lf 6912794663) (lf 3293523)) (node (node (lf 5301739535) (lf 1135006070466347060) (lf 5301739535) (lf 5301739535)) (node (lf 1581237) (lf 101158828146700) (lf 1581237) (lf 1581237)) (lf 8255348851) (lf 112163273441296)) (node (node (lf 14698373275) (lf 105012487356424) (lf 14698373275) (lf 14698373275)) (node (lf 12101532526851584983048) (lf 828753594659684388) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 17249050869) (lf 119860458971226)) (node (node (lf 1035927981061849222) (lf 7248535588) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 138003542139083) (lf 7305739413381651562546) (lf 138003542139083) (lf 138003542139083)) (lf 3490079) (lf 79172890968080))) (node (node (node (lf 1105927) (lf 131948912115752) (lf 1105927) (lf 1105927)) (node (lf 100617327796375) (lf 1098953083654012936) (lf 100617327796375) (lf 100617327796375)) (lf 62129453998121) (lf 3260771)) (node (node (lf 9731956873) (lf 112163071639616) (lf 9731956873) (lf 9731956873)) (node (lf 1564847) (lf 1044936275599491084) (lf 1564847) (lf 1564847)) (lf 66528306044981) (lf 100066497314856)) (node (node (lf 778263) (lf 74774039224328) (lf 778263) (lf 778263)) (node (lf 13758972100) (lf 909828284765110308) (lf 13758972100) (lf 13758972100)) (lf 2056431) (lf 864770297587499024)) (node (node (lf 32438747488267) (lf 882810542673657912) (lf 32438747488267) (lf 32438747488267)) (node (lf 1810589) (lf 9002902921859335503928) (lf 1810589) (lf 1810589)) (lf 3326251) (lf 112161863352344))) (node (node (node (lf 7305658333200028598407) (lf 810743595270570030) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 66524279136281) (lf 9002812823478508863496) (lf 66524279136281) (lf 66524279136281)) (lf 16040943819) (lf 3539313)) (node (node (lf 1220629) (lf 13691191368) (lf 1220629) (lf 1220629)) (node (lf 1728707) (lf 1044916484390027284) (lf 1728707) (lf 1728707)) (lf 66528440393785) (lf 95668450951214)) (node (node (lf 4362346525) (lf 134153237331980) (lf 4362346525) (lf 4362346525)) (node (lf 184723188547600) (lf 801731996492840998) (lf 184723188547600) (lf 184723188547600)) (lf 3162371) (lf 79169669365776)) (node (node (lf 1974417) (lf 990900776048754758) (lf 1974417) (lf 1974417)) (node (lf 106994141370981130044981282) (lf 1098986069003436100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935) (lf 5771952152)))) (node (node (node (node (lf 1204357) (lf 7084360458003596869660) (lf 1204357) (lf 1204357)) (node (lf 64325255864371) (lf 828737101985054728) (lf 64325255864371) (lf 64325255864371)) (lf 7315693637) (lf 3260747)) (node (node (lf 5033287691) (lf 98961818452020) (lf 5033287691) (lf 5033287691)) (node (lf 32439015923739) (lf 8560280116893024223240) (lf 32439015923739) (lf 32439015923739)) (lf 16040911055) (lf 3408255)) (node (node (lf 10330428896601853558792) (lf 113257751429198) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1035941177349128326) (lf 828743702544842772) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16846119099) (lf 13691543624)) (node (node (lf 30239724216359) (lf 12818137124) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613973) (lf 9003056034351061729318) (lf 1613973) (lf 1613973)) (lf 3490067) (lf 112159850299408))) (node (node (node (lf 2483101701) (lf 98964099989544) (lf 2483101701) (lf 2483101701)) (node (lf 1098979476296319124) (lf 666607518889443336) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 15638257863) (lf 3490135)) (node (node (lf 9731956875) (lf 9298023804341949300790) (lf 9731956875) (lf 9731956875)) (node (lf 1482909) (lf 801731996492808204) (lf 1482909) (lf 1482909)) (lf 7986896947) (lf 95668450738200)) (node (node (lf 18143888187405) (lf 74771018842120) (lf 18143888187405) (lf 18143888187405)) (node (lf 12175328513094792527882) (lf 91266713174052) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1056863) (lf 138552156905596)) (node (node (lf 57727112241189) (lf 860288695038050342) (lf 57727112241189) (lf 57727112241189)) (node (lf 1126020867820175514) (lf 8560172053591711318066) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3260709) (lf 864776894657298456))) (node (node (node (lf 2617434119) (lf 13690912808) (lf 2617434119) (lf 2617434119)) (node (lf 9076653869361651925142) (lf 747672312182259720) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 108807751456828358694338600) (lf 3506535)) (node (node (lf 3422724115) (lf 927847082126590016) (lf 3422724115) (lf 3422724115)) (node (lf 11806492703664705568800) (lf 945863679390810124) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 13724936101522781798452) (lf 10939334696)) (node (node (lf 1319063) (lf 81370235961356) (lf 1319063) (lf 1319063)) (node (lf 100949364644899552838074382) (lf 101162317971492) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1153058960071049406) (lf 79170608758800)) (node (node (lf 10994736881380117200906) (lf 891820484734795844) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16980353229) (lf 990893080339775544) (lf 16980353229) (lf 16980353229)) (lf 3162419) (lf 112162266054680))) (node (node (node (lf 22541666230281) (lf 927837185985019950) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339638497305) (lf 8117396129536604045320) (lf 31339638497305) (lf 31339638497305)) (lf 13429788193594314408036) (lf 3252619)) (node (node (lf 10182836929063844724740) (lf 113257751363656) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11953940559313576148996) (lf 6789149498030877360148) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 13872528070710259515448) (lf 1135002774548742190)) (node (node (lf 10805813393) (lf 860278798225293332) (lf 10805813393) (lf 10805813393)) (node (lf 63228026216531) (lf 1098969576328478758) (lf 63228026216531) (lf 63228026216531)) (lf 3252619) (lf 1134986279256391696)) (node (node (lf 32439284441139) (lf 990907373118521426) (lf 32439284441139) (lf 32439284441139)) (node (lf 1876163) (lf 8560280153176907939914) (lf 1876163) (lf 1876163)) (lf 3506497) (lf 138546787188760)))) (node (node (node (node (lf 1204359) (lf 810733702887145500) (lf 1204359) (lf 1204359)) (node (lf 31339638464533) (lf 74774038544392) (lf 31339638464533) (lf 31339638464533)) (lf 6778560549) (lf 3244369)) (node (node (lf 9887580933094851559428) (lf 1135006070465953844) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11585104751532957843482) (lf 9003056017858387312648) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7584211049) (lf 89619861536784)) (node (node (lf 3959660571) (lf 1080983764853276758) (lf 3959660571) (lf 3959660571)) (node (lf 40136939708425) (lf 882786898073387028) (lf 40136939708425) (lf 40136939708425)) (lf 70926889558125) (lf 10939449416)) (node (node (lf 56628003266567) (lf 101161445556260) (lf 56628003266567) (lf 56628003266567)) (node (lf 1098999269451923604) (lf 882806686598234154) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3293461) (lf 79172890853392))) (node (node (node (lf 4630618117) (lf 112163071459368) (lf 4630618117) (lf 4630618117)) (node (lf 65424767508531) (lf 801715503818375176) (lf 65424767508531) (lf 65424767508531)) (lf 16577781959) (lf 3244381)) (node (node (lf 11745222795) (lf 981886979388538938) (lf 11745222795) (lf 11745222795)) (node (lf 1564735) (lf 1098969576328445964) (lf 1564735) (lf 1564735)) (lf 16443662515) (lf 131952334995480)) (node (node (lf 10478164980977407000588) (lf 882780298319224840) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 120410282221707) (lf 127550328487972) (lf 120410282221707) (lf 120410282221707)) (lf 974943) (lf 10939727958)) (node (node (lf 31338833158153) (lf 105014501408806) (lf 31338833158153) (lf 31338833158153)) (node (lf 191321265094684) (lf 9003001997752602951730) (lf 191321265094684) (lf 191321265094684)) (lf 3211559) (lf 100059182333976))) (node (node (node (lf 10134560903) (lf 113255469662248) (lf 10134560903) (lf 10134560903)) (node (lf 35737953558581) (lf 882780298319052808) (lf 35737953558581) (lf 35737953558581)) (lf 15638249700) (lf 3342697)) (node (node (lf 5570453523) (lf 1080969471202082880) (lf 5570453523) (lf 5570453523)) (node (lf 2105537) (lf 1044943972181000204) (lf 2105537) (lf 2105537)) (lf 8121147495) (lf 119857706909736)) (node (node (lf 1269903) (lf 105015306240012) (lf 1269903) (lf 1269903)) (node (lf 113813011087502) (lf 107759387836452) (lf 113813011087502) (lf 113813011087502)) (lf 8658067521) (lf 1134986279256260624)) (node (node (lf 11142328850567594852366) (lf 990899676537126980) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 778327) (lf 8560181070686570725444) (lf 778327) (lf 778327)) (lf 3424567) (lf 112162400288792))) (node (node (node (lf 79791760605864921497911300) (lf 819754093060210740) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 66524816023593) (lf 7305793433487435923464) (lf 66524816023593) (lf 66524816023593)) (lf 1639378441399517284) (lf 3506553)) (node (node (lf 12147990677) (lf 1080983764853276744) (lf 12147990677) (lf 12147990677)) (node (lf 13758931077) (lf 9002758786880050085908) (lf 13758931077) (lf 13758931077)) (lf 2056315) (lf 107214464286772)) (node (node (lf 1581217) (lf 860288693830090772) (lf 1581217) (lf 1581217)) (node (lf 12470512453668770955282) (lf 7231952430489609371686) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 3350935) (lf 7600869285471334072336)) (node (node (lf 102816619602099) (lf 1044956066809110620) (lf 102816619602099) (lf 102816619602099)) (lf 1892547) (lf 3195205) (lf 131955086458904))))) (node (node (node (node (node (lf 90119) (lf 1135020364117164056) (lf 90119) (lf 90119)) (node (lf 8929061901273753084066) (lf 1099005860212703327) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 8929278100447367282850) (lf 3162439)) (node (node (lf 79174032212100) (lf 7600923348458071916596) (lf 79174032212100) (lf 79174032212100)) (node (lf 105565532897460) (lf 8117459179931387346952) (lf 105565532897460) (lf 105565532897460)) (lf 7449927727) (lf 3391869)) (node (node (lf 5838659591) (lf 119860458373206) (lf 5838659591) (lf 5838659591)) (node (lf 56630687883271) (lf 6789203541226405904404) (lf 56630687883271) (lf 56630687883271)) (lf 8255135803) (lf 927847087293972544)) (node (node (lf 1368227) (lf 990873288258060308) (lf 1368227) (lf 1368227)) (node (lf 1728661) (lf 828753598149492774) (lf 1728661) (lf 1728661)) (lf 3326217) (lf 864770298124697616))) (node (node (node (lf 1597579) (lf 1080949679992668188) (lf 1597579) (lf 1597579)) (node (lf 101716973740181) (lf 6567707497755597504520) (lf 101716973740181) (lf 101716973740181)) (lf 7047274567) (lf 3195219)) (node (node (lf 1171471) (lf 98964100268084) (lf 1171471) (lf 1171471)) (node (lf 1532085) (lf 882786895388639244) (lf 1532085) (lf 1532085)) (lf 17248952553) (lf 864780748316999696)) (node (node (lf 14698127515) (lf 12818571276) (lf 14698127515) (lf 14698127515)) (node (lf 4899512329) (lf 1098959680724369428) (lf 4899512329) (lf 4899512329)) (lf 139105067245789) (lf 13087211592)) (node (node (lf 819750800901554310) (lf 120952655151140) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 67626072694859) (lf 1044942872669356074) (lf 67626072694859) (lf 67626072694859)) (lf 3522845) (lf 1135019265948090384))) (node (node (node (lf 13221568645) (lf 113254932742184) (lf 13221568645) (lf 13221568645)) (node (lf 93696104730989123407757334) (lf 990866690986508296) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 66528037642341) (lf 3162467)) (node (node (lf 1140973577) (lf 105561169920064) (lf 1140973577) (lf 1140973577)) (node (lf 1581247) (lf 909828284765110284) (lf 1581247) (lf 1581247)) (lf 68727597867123) (lf 89620667629596)) (node (node (lf 778273) (lf 1044940126038065160) (lf 778273) (lf 778273)) (node (lf 8634058124478159274122) (lf 1044932977064558628) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2105583) (lf 783705503086870544)) (node (node (lf 10920940896786378440740) (lf 134153237332010) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 139103053766861) (lf 882806689282687032) (lf 139103053766861) (lf 139103053766861)) (lf 3195179) (lf 131948911853592))) (node (node (node (lf 11208417415) (lf 131949449314344) (lf 11208417415) (lf 11208417415)) (node (lf 66524816023607) (lf 1098953083654062088) (lf 66524816023607) (lf 66524816023607)) (lf 7315742763) (lf 3342701)) (node (node (lf 14161240211) (lf 13690912840) (lf 14161240211) (lf 14161240211)) (node (lf 1614019) (lf 828743699055018004) (lf 1614019) (lf 1614019)) (lf 7986667575) (lf 819750800632234030)) (node (node (lf 1318945) (lf 120952655151116) (lf 1318945) (lf 1318945)) (node (lf 7583948817) (lf 127550597431332) (lf 7583948817) (lf 7583948817)) (lf 2105597) (lf 8855139796094808195088)) (node (node (lf 1974447) (lf 1098986074036666436) (lf 1974447) (lf 1974447)) (node (lf 876647) (lf 8560280149878373056580) (lf 876647) (lf 876647)) (lf 3440955) (lf 1080969471201902616)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85766739132444) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482805) (lf 747672307484426248) (lf 1482805) (lf 1482805)) (lf 7047258181) (lf 3424585)) (node (node (lf 9664798852) (lf 9298023803242437673012) (lf 9664798852) (lf 9664798852)) (node (lf 12886417590) (lf 8117477194329896861704) (lf 12886417590) (lf 12886417590)) (lf 16175194319) (lf 3539325)) (node (node (lf 31338296188949) (lf 131955086524528) (lf 31338296188949) (lf 31338296188949)) (node (lf 98531217821732469624815622) (lf 7231952420594004721684) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16980598971) (lf 1135012670153392192)) (node (node (lf 88255274414891845003001860) (lf 1098959680724262932) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2007261) (lf 9002893904764476096550) (lf 2007261) (lf 2007261)) (lf 3260685) (lf 8855301925681393827856))) (node (node (node (lf 1089541) (lf 95662343831592) (lf 1089541) (lf 1089541)) (node (lf 12416622741) (lf 7453151213295266594824) (lf 12416622741) (lf 12416622741)) (lf 108203214782563847118569510) (lf 3342675)) (node (node (lf 3154239499) (lf 864791188845625398) (lf 3154239499) (lf 3154239499)) (node (lf 16980123829) (lf 107756703219724) (lf 16980123829) (lf 16980123829)) (lf 7852679251) (lf 927831143100301328)) (node (node (lf 8043618171440365453450) (lf 74773166129160) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663051) (lf 882796790993436708) (lf 1663051) (lf 1663051)) (lf 16980549853) (lf 131955086876784)) (node (node (lf 8486322024707295297670) (lf 134148203995172) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 138003407790235) (lf 8560118010396182773810) (lf 138003407790235) (lf 138003407790235)) (lf 3178789) (lf 1134986279256768528))) (node (node (node (lf 2617319431) (lf 8053653544) (lf 2617319431) (lf 2617319431)) (node (lf 135801968418983) (lf 747672307753074696) (lf 135801968418983) (lf 135801968418983)) (lf 66527500509225) (lf 3309923)) (node (node (lf 10805715081) (lf 1080976073640771648) (lf 10805715081) (lf 10805715081)) (node (lf 1581121) (lf 101162317971468) (lf 1581121) (lf 1581121)) (lf 68727329300533) (lf 102265520603176)) (node (node (lf 778255) (lf 1098953083654234120) (lf 778255) (lf 778255)) (node (lf 14765629642) (lf 945857082320945188) (lf 14765629642) (lf 14765629642)) (lf 2056383) (lf 79169669234704)) (node (node (lf 58827831894059) (lf 1044940129259290680) (lf 58827831894059) (lf 58827831894059)) (node (lf 16980353229) (lf 8117477220718175928376) (lf 16980353229) (lf 16980353229)) (lf 3359023) (lf 819754091852234776))) (node (node (node (lf 1122313) (lf 864786790799114286) (lf 1122313) (lf 1122313)) (node (lf 35737953542185) (lf 7231952413996934955016) (lf 35737953542185) (lf 35737953542185)) (lf 16846250187) (lf 3178869)) (node (node (lf 15944596496403) (lf 138552156323912) (lf 15944596496403) (lf 15944596496403)) (node (lf 1613893) (lf 81371108507668) (lf 1613893) (lf 1613893)) (lf 66528306077753) (lf 95668451065902)) (node (node (lf 2214797329) (lf 134148203995148) (lf 2214797329) (lf 2214797329)) (node (lf 184725470298128) (lf 828753594659717158) (lf 184725470298128) (lf 184725470298128)) (lf 3187075) (lf 112159850037264)) (node (node (lf 16174817425) (lf 108858899685446) (lf 16174817425) (lf 16174817425)) (node (lf 1892581) (lf 8560280150977884684358) (lf 1892581) (lf 1892581)) (lf 3375425) (lf 119852807815192)))) (node (node (node (node (lf 1335429) (lf 810733699665920028) (lf 1335429) (lf 1335429)) (node (lf 29140480991253) (lf 882780298318807048) (lf 29140480991253) (lf 29140480991253)) (lf 7315693605) (lf 3490127)) (node (node (lf 5033517067) (lf 981883680853655604) (lf 5033517067) (lf 5033517067)) (node (lf 67623924949035) (lf 990866692060708872) (lf 67623924949035) (lf 67623924949035)) (lf 16040714415) (lf 3473791)) (node (node (lf 10330428900450345598984) (lf 1135020364117229646) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 126457193447558) (lf 9002839851673342902292) (lf 126457193447558) (lf 126457193447558)) (lf 9298289549712696230074) (lf 13690798147)) (node (node (lf 25841275035655) (lf 6375686180) (lf 25841275035655) (lf 25841275035655)) (node (lf 2007189) (lf 1098969576329019430) (lf 2007189) (lf 2007189)) (lf 3178773) (lf 79170609152016))) (node (node (node (lf 4630585349) (lf 864791188308672552) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 9002677715489687502856) (lf 1499191) (lf 1499191)) (lf 15638257831) (lf 3391835)) (node (node (lf 9731956871) (lf 100061330079798) (lf 9731956871) (lf 9731956871)) (node (lf 2072757) (lf 828753594659684364) (lf 2072757) (lf 2072757)) (lf 7718199347) (lf 10939334680)) (node (node (lf 51129237020685) (lf 105012487553032) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175328519691862294538) (lf 1098969576328445988) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 1007735) (lf 113260637110350)) (node (node (lf 31338833174537) (lf 882810541465698342) (lf 31338833174537) (lf 31338833174537)) (node (lf 1810525) (lf 9002893911361545863218) (lf 1810525) (lf 1810525)) (lf 3309861) (lf 85766739034136))) (node (node (node (lf 4765048839) (lf 131955086458920) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651826838) (lf 9002758780282980319240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 131957033582820) (lf 3178857)) (node (node (lf 5570207763) (lf 927847084408291392) (lf 5570207763) (lf 5570207763)) (node (lf 1441222253865320480) (lf 1044942872669356044) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 16980549813) (lf 13691543592)) (node (node (lf 1319055) (lf 12818087948) (lf 1319055) (lf 1319055)) (node (lf 131405532717255) (lf 1098979471933243428) (lf 131405532717255) (lf 131405532717255)) (lf 2105473) (lf 981863889643962384)) (node (node (lf 1433647) (lf 909834883244310596) (lf 1433647) (lf 1433647)) (node (lf 14832738461) (lf 1044936275868319800) (lf 14832738461) (lf 14832738461)) (lf 3227955) (lf 98964099989528))) (node (node (node (lf 40133852274697) (lf 1080959575597318190) (lf 40133852274697) (lf 40133852274697)) (node (lf 66524279119913) (lf 8560117987306438590472) (lf 66524279119913) (lf 66524279119913)) (lf 13429788193594314408036) (lf 3375481)) (node (node (lf 10182836931262867980292) (lf 119852807929928) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11953940559313576148996) (lf 7231871355800711905300) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 13872496543863466164280) (lf 112162266964020)) (node (node (lf 1319069) (lf 105013292908564) (lf 1319069) (lf 1319069)) (node (lf 12470512453668972421186) (lf 7231925408891845099558) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 3285391) (lf 7084360451406527102992)) (node (node (lf 32439150206995) (lf 1044950569250971730) (lf 32439150206995) (lf 32439150206995)) (node (lf 1876131) (lf 1044956067077619804) (lf 1876131) (lf 1876131)) (lf 3522881) (lf 113263388508184)))) (node (node (node (node (lf 1335431) (lf 7084369465202851627036) (lf 1335431) (lf 1335431)) (node (lf 64325255864357) (lf 1098953083653816328) (lf 64325255864357) (lf 64325255864357)) (lf 16443580645) (lf 3260753)) (node (node (lf 1206973497100812292) (lf 1080976072835465268) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12550824091) (lf 1098953083654602760) (lf 12550824091) (lf 12550824091)) (lf 7584194665) (lf 734172510832263184)) (node (node (lf 6107144219) (lf 119854821228630) (lf 6107144219) (lf 6107144219)) (node (lf 7047028807) (lf 9002893894868871446548) (lf 7047028807) (lf 7047028807)) (lf 68727329366109) (lf 131948912115747)) (node (node (lf 56628540137479) (lf 107764957872164) (lf 56628540137479) (lf 56628540137479)) (node (lf 12618104422856248672278) (lf 990893079265738794) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326229) (lf 1134986279256653840))) (node (node (node (lf 2483200005) (lf 927847081589604392) (lf 2483200005) (lf 2483200005)) (node (lf 65424767508503) (lf 828737101985251336) (lf 65424767508503) (lf 65424767508503)) (lf 16577781927) (lf 3277149)) (node (node (lf 11745222791) (lf 1080966172667084858) (lf 11745222791) (lf 11745222791)) (node (lf 532543) (lf 101158828195852) (lf 532543) (lf 532543)) (lf 16577880243) (lf 10939727896)) (node (node (lf 10478164982626875768844) (lf 882780300131205128) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8634058124478226456770) (lf 134148203560996) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 909407) (lf 131952335061104)) (node (node (lf 57728185999397) (lf 1098983323579875366) (lf 57728185999397) (lf 57728185999397)) (node (lf 1810651) (lf 9003056040948131495986) (lf 1810651) (lf 1810651)) (lf 3309863) (lf 105557411561496))) (node (node (node (lf 11208302727) (lf 113257751363624) (lf 11208302727) (lf 11208302727)) (node (lf 31339772813337) (lf 891787497708011528) (lf 31339772813337) (lf 31339772813337)) (lf 16108036326) (lf 3178861)) (node (node (lf 82814444134824463330082835) (lf 1080969471739166784) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 565315) (lf 1044956066809085964) (lf 565315) (lf 565315)) (lf 8121147479) (lf 10939727912)) (node (node (lf 1564827) (lf 105015708942348) (lf 1564827) (lf 1564827)) (node (lf 130855776895118) (lf 1098986069003108388) (lf 130855776895118) (lf 130855776895118)) (lf 8658034801) (lf 6641530507245635469328)) (node (node (lf 11142328850567594819598) (lf 1044942878508122180) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 778319) (lf 891820485607211076) (lf 778319) (lf 778319)) (lf 3506487) (lf 100063611633688))) (node (node (node (lf 79791760605869319544422404) (lf 819754093999734836) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 66524816023577) (lf 8117450172732132589576) (lf 66524816023577) (lf 66524816023577)) (lf 1639378441600868452) (lf 3539321)) (node (node (lf 810733704834072708) (lf 131949449314376) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 15369543813) (lf 801722100888190996) (lf 15369543813) (lf 15369543813)) (lf 8389615731) (lf 864793393975787578)) (node (node (lf 303139) (lf 882810540257738772) (lf 303139) (lf 303139)) (node (lf 1089990970752647314) (lf 7453313359374526644262) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3408135) (lf 810727103535677456)) (node (node (lf 100617462112403) (lf 120953527591004) (lf 100617462112403) (lf 100617462112403)) (lf 1892515) (lf 3227973) (lf 13691191320))))) (node (node (node (node (node (lf 155655) (lf 119852807929880) (lf 155655) (lf 155655)) (node (lf 8929043885775664726162) (lf 134153237332076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1876069) (lf 3227975)) (node (node (lf 79174032212100) (lf 8043645206227906461748) (lf 79174032212100) (lf 79174032212100)) (node (lf 105565532897460) (lf 8560181037701221892104) (lf 105565532897460) (lf 105565532897460)) (lf 7449731119) (lf 3416479)) (node (node (lf 5838921751) (lf 131955086458966) (lf 5838921751) (lf 5838921751)) (node (lf 98531217821735768226848834) (lf 7305712375291212873748) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16980599027) (lf 105564055715904)) (node (node (lf 1466531) (lf 1044940126843371540) (lf 1466531) (lf 1466531)) (node (lf 14832787605) (lf 9002839861568947552294) (lf 14832787605) (lf 14832787605)) (lf 3440907) (lf 918839886764048400))) (node (node (node (lf 1335443) (lf 112160655720476) (lf 1335443) (lf 1335443)) (node (lf 134702591025331) (lf 6789068426640514777096) (lf 134702591025331) (lf 134702591025331)) (lf 7047274535) (lf 3227987)) (node (node (lf 1140973579) (lf 981883682867068980) (lf 1140973579) (lf 1140973579)) (node (lf 1532061) (lf 1098959680723648524) (lf 1532061) (lf 1532061)) (lf 140753663541480) (lf 89619861930000)) (node (node (lf 14698111123) (lf 105014501302310) (lf 14698111123) (lf 14698111123)) (node (lf 57729259970569) (lf 91262283989028) (lf 57729259970569) (lf 57729259970569)) (lf 16980599029) (lf 113263389204558)) (node (node (lf 1035927981531652258) (lf 127556167467044) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 104576584825608357357961242) (lf 107759387836458) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3359007) (lf 927820696129224720))) (node (node (node (lf 13221666949) (lf 5771952168) (lf 13221666949) (lf 13221666949)) (node (lf 101717107957927) (lf 1044909887320260616) (lf 101717107957927) (lf 101717107957927)) (lf 66528037642313) (lf 3195235)) (node (node (lf 18143082815497) (lf 1135012667535720512) (lf 18143082815497) (lf 18143082815497)) (node (lf 1564859) (lf 945857082320945164) (lf 1564859) (lf 1564859)) (lf 68727329415221) (lf 95668450738216)) (node (node (lf 221207) (lf 1044909887320743944) (lf 221207) (lf 221207)) (node (lf 121509793849541) (lf 1098976173398310948) (lf 121509793849541) (lf 121509793849541)) (lf 2105535) (lf 810727101253746704)) (node (node (lf 10920940896786378440712) (lf 882810542271004722) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1810637) (lf 9002893914660080746552) (lf 1810637) (lf 1810637)) (lf 3244331) (lf 8053391384))) (node (node (node (lf 13355901063) (lf 138546787581992) (lf 13355901063) (lf 13355901063)) (node (lf 31339772715033) (lf 7231925392399170682888) (lf 31339772715033) (lf 31339772715033)) (lf 8255266859) (lf 3285391)) (node (node (lf 14161436819) (lf 119860458373192) (lf 14161436819) (lf 14161436819)) (node (lf 1630403) (lf 882786895388770324) (lf 1630403) (lf 1630403)) (lf 16577880247) (lf 837765199141748782)) (node (node (lf 2214830105) (lf 127556167467020) (lf 2214830105) (lf 2214830105)) (node (lf 7583899665) (lf 1099005860212703268) (lf 7583899665) (lf 7583899665)) (lf 2105585) (lf 810727101253877776)) (node (node (lf 1581201) (lf 1098986069003329604) (lf 1581201) (lf 1581201)) (node (lf 942187) (lf 1044942872938086468) (lf 942187) (lf 942187)) (lf 3506491) (lf 105561169854488)))) (node (node (node (node (lf 1106053) (lf 112160655343644) (lf 1106053) (lf 1106053)) (node (lf 31339638579237) (lf 74769609359368) (lf 31339638579237) (lf 31339638579237)) (lf 7047258149) (lf 3162443)) (node (node (lf 2885787659) (lf 112162266218548) (lf 2885787659) (lf 2885787659)) (node (lf 12886417588) (lf 8560199052099731406856) (lf 12886417588) (lf 12886417588)) (lf 16175194287) (lf 3359103)) (node (node (lf 31337759285257) (lf 1135039061183922288) (lf 31337759285257) (lf 31337759285257)) (node (lf 126457663250626) (lf 7305739396888977145876) (lf 126457663250626) (lf 126457663250626)) (lf 16846315739) (lf 1135012667535679552)) (node (node (lf 10773348927598900822020) (lf 105014500835364) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1810581) (lf 8560280133385698639910) (lf 1810581) (lf 1810581)) (lf 3293453) (lf 864770301345923088))) (node (node (node (lf 872488965) (lf 864790088797028392) (lf 872488965) (lf 872488965)) (node (lf 16443187381) (lf 8117233999950018412552) (lf 16443187381) (lf 16443187381)) (lf 16040927463) (lf 3359063)) (node (node (lf 3154239495) (lf 918839889314185270) (lf 3154239495) (lf 3154239495)) (node (lf 1581213) (lf 127550328438796) (lf 1581213) (lf 1581213)) (lf 7852679219) (lf 89619862323216)) (node (node (lf 1286173) (lf 666607515869544456) (lf 1286173) (lf 1286173)) (node (lf 12175328519692063694914) (lf 990883183660941348) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1153060609606975708) (lf 131955087138928)) (node (node (lf 31338833174565) (lf 105014500868134) (lf 31338833174565) (lf 31338833174565)) (node (lf 990912328639266970) (lf 828760195219259442) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195173) (lf 1080943083460100112))) (node (node (node (lf 4764803079) (lf 138546787188776) (lf 4764803079) (lf 4764803079)) (node (lf 7010591510958326464662) (lf 6789149491433807593480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 108807751488355205487820872) (lf 3342691)) (node (node (lf 87970662170760) (lf 112163071918144) (lf 87970662170760) (lf 87970662170760)) (node (lf 1441187619047669792) (lf 1098979471933243404) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 13724936103172250681444) (lf 105564055535656)) (node (node (lf 86441664369572614215221262) (lf 1098953083654496264) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14765629636) (lf 990893079265738788) (lf 14765629636) (lf 14765629636)) (lf 2023663) (lf 112159849906192)) (node (node (lf 10994736881380318601250) (lf 105015709368376) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14832738461) (lf 8117513249515194957880) (lf 14832738461) (lf 14832738461)) (lf 3440943) (lf 864790088797028376))) (node (node (node (lf 13745036271623) (lf 9298023799943902789678) (lf 13745036271623) (lf 13745036271623)) (node (lf 35737953542169) (lf 7305739390291907379208) (lf 35737953542169) (lf 35737953542169)) (lf 68727060930667) (lf 3277173)) (node (node (lf 29139004497941) (lf 113255469662280) (lf 29139004497941) (lf 29139004497941)) (node (lf 1459221259681833026) (lf 1098959680723779604) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 13872528070710259515496) (lf 1080959579020197934)) (node (node (lf 4362346521) (lf 105013292859412) (lf 4362346521) (lf 4362346521)) (node (lf 184725470248976) (lf 882796790993469478) (lf 184725470248976) (lf 184725470248976)) (lf 3219847) (lf 79170608889872)) (node (node (lf 131954281660560) (lf 1098987168514957382) (lf 131954281660560) (lf 131954281660560)) (node (lf 1925349) (lf 1044943972449714246) (lf 1925349) (lf 1925349)) (lf 3408193) (lf 131948912115736)))) (node (node (node (node (lf 1597573) (lf 810733700605444124) (lf 1597573) (lf 1597573)) (node (lf 64324987412517) (lf 891787497707765768) (lf 64324987412517) (lf 64324987412517)) (lf 7852564549) (lf 3178833)) (node (node (lf 80396297311661228071944203) (lf 1080962874132201524) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11585104751532957909034) (lf 9003001974662858768392) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1974385) (lf 3506559)) (node (node (lf 10330428900450345582600) (lf 1080977168320561230) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4899528773) (lf 7305793440084505690132) (lf 4899528773) (lf 4899528773)) (lf 2072701) (lf 13691805768)) (node (node (lf 56628003282983) (lf 97862910623780) (lf 56628003282983) (lf 56628003282983)) (node (lf 16443482309) (lf 828760191729549354) (lf 16443482309) (lf 16443482309)) (lf 3227925) (lf 981863889644355600))) (node (node (node (lf 1409392645) (lf 100063611633704) (lf 1409392645) (lf 1409392645)) (node (lf 31339772796967) (lf 747672307484622856) (lf 31339772796967) (lf 31339772796967)) (lf 16040911047) (lf 3490139)) (node (node (lf 11745239183) (lf 112162400829494) (lf 11745239183) (lf 11745239183)) (node (lf 2072733) (lf 882796790993436684) (lf 2072733) (lf 2072733)) (lf 16577896691) (lf 13691543576)) (node (node (lf 10478164982626875818004) (lf 74773166325768) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 120410416455883) (lf 97859890659364) (lf 120410416455883) (lf 120410416455883)) (lf 1007711) (lf 1080977171206242382)) (node (node (lf 57728185999399) (lf 945860936248999974) (lf 57728185999399) (lf 57728185999399)) (node (lf 68725718605853) (lf 9002902918560800620594) (lf 68725718605853) (lf 68725718605853)) (lf 3326245) (lf 112160655245336))) (node (node (node (lf 79187223900077411688054791) (lf 13691191336) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 9076653868811560468630) (lf 801715503818424328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 131957033582820) (lf 3211625)) (node (node (lf 3422740499) (lf 9298086860234290741312) (lf 3422740499) (lf 3422740499)) (node (lf 1581241) (lf 107759387836428) (lf 1581241) (lf 1581241)) (lf 1135041812513980596) (lf 113260637044776)) (node (node (lf 1564833) (lf 6375637004) (lf 1564833) (lf 1564833)) (node (lf 113813078204559) (lf 891820483057057828) (lf 113813078204559) (lf 113813078204559)) (lf 8658067577) (lf 1080943082922508304)) (node (node (lf 25841409253391) (lf 945863686705791044) (lf 25841409253391) (lf 25841409253391)) (node (lf 16980353181) (lf 9003056044246666379320) (lf 16980353181) (lf 16980353181)) (lf 3309875) (lf 864791188308672536))) (node (node (node (lf 40134926016521) (lf 6863008549512073887796) (lf 40134926016521) (lf 40134926016521)) (node (lf 66524279119897) (lf 828737105475076104) (lf 66524279119897) (lf 66524279119897)) (lf 1639371844329750628) (lf 3424633)) (node (node (lf 10537312403) (lf 131948912230472) (lf 10537312403) (lf 10537312403)) (node (lf 1459221259480481796) (lf 8560036929110215540756) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 13872528070710259417144) (lf 112163273736244)) (node (node (lf 12953329809) (lf 81370236141588) (lf 12953329809) (lf 12953329809)) (node (lf 12470404365078690807826) (lf 801732000385220646) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3293443) (lf 810727102596153360)) (node (node (lf 92487031301390908245950482) (lf 115455969452114) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1925351) (lf 1099005860212736104) (lf 1925351) (lf 1925351)) (lf 3547567) (lf 13690912792)))) (node (node (node (node (lf 1597575) (lf 918839887569354780) (lf 1597575) (lf 1597575)) (node (lf 64325255864341) (lf 666607514057605128) (lf 64325255864341) (lf 64325255864341)) (lf 15638241477) (lf 3293521)) (node (node (lf 1206980094371930122) (lf 112162266611764) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 16845856947) (lf 81366276538380) (lf 16845856947) (lf 16845856947)) (lf 8657969261) (lf 878287698908119056)) (node (node (lf 6107389979) (lf 131949449314390) (lf 6107389979) (lf 6107389979)) (node (lf 4899528713) (lf 8560181044298291658772) (lf 4899528713) (lf 4899528713)) (lf 14020102025499227619436) (lf 131952334995528)) (node (node (lf 88859811120682653817520134) (lf 107758515421220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12618104422856248573974) (lf 1044936275599491114) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3424537) (lf 927853683088670736))) (node (node (node (lf 4630683653) (lf 1080969471201902632) (lf 4630683653) (lf 4630683653)) (node (lf 65424633258023) (lf 882780298319003656) (lf 65424633258023) (lf 65424633258023)) (lf 15503777959) (lf 3293533)) (node (node (lf 13892706439) (lf 112163071524928) (lf 13892706439) (lf 13892706439)) (node (lf 516155) (lf 828760191729549324) (lf 516155) (lf 516155)) (lf 16846315699) (lf 89620666974236)) (node (node (lf 990879889489084564) (lf 945830694914506760) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8043708269824413548682) (lf 828760191729549348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 115457138689183988937637950) (lf 138549404860536)) (node (node (lf 57727112224777) (lf 105015708942378) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832853197) (lf 1098976173398786098) (lf 14832853197) (lf 14832853197)) (lf 3326247) (lf 4832165912))) (node (node (node (lf 13355786375) (lf 131948912230440) (lf 13355786375) (lf 13355786375)) (node (lf 66524279136309) (lf 990866690986557448) (lf 66524279136309) (lf 66524279136309)) (lf 16108036324) (lf 3195245)) (node (node (lf 12013707411) (lf 9298239982621621616704) (lf 12013707411) (lf 12013707411)) (node (lf 581699) (lf 747678904554389524) (lf 581699) (lf 581699)) (lf 8121147447) (lf 138549404860456)) (node (node (lf 1237135) (lf 107764957872140) (lf 1237135) (lf 1237135)) (node (lf 130855776862350) (lf 1044943972181000228) (lf 130855776862350) (lf 130855776862350)) (lf 8658034753) (lf 7084252365015470014480)) (node (node (lf 11745419407) (lf 1044942872669577284) (lf 11745419407) (lf 11745419407)) (node (lf 2105565) (lf 9002902928456405270596) (lf 2105565) (lf 2105565)) (lf 3277113) (lf 105557948629016))) (node (node (node (lf 79791760605869320014209030) (lf 819754096281436212) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 66524279021593) (lf 8560172030501967134728) (lf 66524279021593) (lf 66524279021593)) (lf 7584211023) (lf 3187075)) (node (node (lf 1237015) (lf 1135039055815114824) (lf 1237015) (lf 1237015)) (node (lf 1026932878448541828) (lf 828743699055067156) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8389615723) (lf 102265521111098)) (node (node (lf 319523) (lf 882786897200971796) (lf 319523) (lf 319523)) (node (lf 1810643) (lf 7748461264554416341030) (lf 1810643) (lf 1810643)) (lf 3457287) (lf 8855247882485865283600)) (node (node (lf 133602945179827) (lf 1098999263142862940) (lf 133602945179827) (lf 133602945179827)) (lf 1990891) (lf 3260741) (lf 138552156323864))))))
set_option maxRecDepth 524288 in
private def p17407 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x79c0454697890e077234ac6290bfd1a4e07a800901411a462e585928d1f016402d81628d0f15dc2c34685829e1922340c48d094d19fe07384c1041119e616e8c1a885305fc2144673806630d2337c037181919a62088c248ccf1044614457b858615ea32bc7bb0fb9194e15e8c4a8c8705f461c42f785ba0bda320c2dd1881167601f859c8c6f0b7c32b45f7807a304a199c17d186d06260be818883b70b0c0ed41cf8302073a0e9c18103a507460c081d0860f0b7c1834245858209120cfc17f033d06860bf81a083bb0b0c0ee429785c20cca0fcc2bf052d06360be818c831f05f40c74183830607e2169c2bd05a50b4615e82d0859f0af4167437985c60de2184c2df06110c2e16f830a86eb0b8c1ba437785c60dda1d4c3d9075117d62fb85f48bd317dc2f4414f8c86053a06ec64301b9168e32185a28c2b190c30a45eb8c8618da2d0c6430b4100362f5800c8b6f17ac2db45918bd616422c2c5eb0b0915de32085768c7f190431f461f8c82187a2c7c6410b1d18ae320862a8af319a42bc442d8cf210b2318c6790c61183633c860c8ca31a1c34246358d0e18d22f1c6870bc5191e34886468afb1a442be462f8d2218ba2f0c6910bc1176634885d88c9f199c337463d8cce18f22efc6670bbd18ee339863a8c3719cc30d46118ce618422c5c6730b15186634086188b4f19fc2d3456b8cfe15aa311c67f0c4514fe34a853e8c9b1a6429f464b8d2614fa324c6970a7d191e347853e885b194421646458ca610b21f5c64b07d516ae32483ea8b53191c1f545a78c8a0faa2c9c64f07d5161e32683ea829f16ac0a7457f8b52053a2bec5a7029d03762c980dc812f161c04b40578afa015a2bcc57f00ad00362bc800c8aef15dc00645718ae200322b5c56b001931561a7834285330afc14c429b857e0a6a1d3c3d9074d0e761ed839c873f0f6c1cf435387ba0d4a198c2e106610cd61708334865f0b84197437b85c60dea61fc43f187d308e2348c5482470ba40914c1785ba305a5fdc4151845047e15f811e861b0b7c18641e18596078217fc2e505fd0d161748344867f0ba419f433d85d20cf2128c2c904a10956164825484af0b2412b42a1858e0a820d5c185035506b60c281ac8407061c1014207830e081a1bec2eb06f906960c281a4862b0b9c18a424f8592093a129c2c904a5082e0c3820a840b061c1024209830e0822189c2e706250c3e173830e86230b9c188434185d20d021a1c2e9068520d61748bfa8b3f19e42cf463387f2135a2e9c1f70ba619fc33684d08b8319e42e045db8c8618ca05ec6790bb502ee05e80bb00550bd616e82f48b4b17dc2d247d7886a116a244c48b0912101233bc6790ced1eee3eb88350f7a09943dd483584fa09ac41a47d784fe09a413d87d698cb10d422b48378086020a2a4c5430a9214ba3eec8370fb922c63f880730f35172e2f585ca906f22c413c8263106d22c6420826711611f763ee87c704c21f9a631c01b0105318621e84390aa507de0c181f698bf19642c1c6410b0531760218088834f061421a81a68af702a40ee4429885212cc11f83eb033e15ec3274c5b8aae13242904bfd8302023c0e9487f88ca06040478c4903a621e660385888f9b2ff43e68c5b10f209f443f4c5b84c609ac44547cd97fa1f543e682650f9d31662ac852098af00ec17b4c55830202540e942f788260bda2b6c41308ca0b740c0808f007615b2300c6410c0130e606a803d0442304c60780f28b3719042cd459d85ba04d460b8c390c0617ac2ce451587ee0fe428a45bf887e16fa629c54d0a9615240d1825702be0782628c0b906b9313e2b483e0989b120416180a903b5312e2ad82d285e70b7420982f29893023c6134c47882a11940c0808f18460744622cc070b59310e33f85d297d702e40674b2d97d606ec0da8b2c97d72dec0d88b4896bb2d7420c841517d52d765ad841116b9090e16082428b0316042fd4c41806a0bca61fc2470b7d048e0928123067d30f62f685cd8d2217320b0c15702c2033a5ffc5090a0e10120d4c185035116fe0c28bfe8a0b03042df411f8a0a047c14c4c3b858e144c2a94c398432034c07a4c37881e0632186c42b00aa0c3261ac1b11867062c618c07b185f16bc2c0c6810b0130b62e185b0985706fc0c54c298a3a11ea613c02f0cc3032404e45738bfa12742b9866108ed0bbe16e82ee984b14742694c2382fa00e40c74c2188c611da60fc2dd05ed3076232847698370bcc23d8c198bfa170e33986608aeb15d433784d28adb074c2e1856d0bf20bda60bc417007e0bda60ac0d501e9304e20c8221031d304607a8c0f8b6616663338598981b04d4051447d8206137408a84f708f31684321867a811b13dc2ec86910ce9022e046800f01150f8e23e83e308f1302e231847a98130f9422845bf892a0d722bdc57b0b7d16f62de860b8c82182a307c67f0c1d18162b68604980f19fc2e14c0585ae0a3a314c5750c51195e212830a8adf15bc32b4c038c1e19fc32e45bb8d0216ea2dcc67f0b7117562ea85c78ce6171a267c4f7099d3006085810900552ffe03481aa85ab0af416a4bfd97fa2ffc13b825f0fad2ffe5fe88b104ba1f9a5fec27104b609bc3ee4bfb824604941a1418b82fa062a178c2dd05e12fe65fc8bfb005e00cc54f4bfb97f2287c01c8a0897f300c401b803d1415) (ReplayFast.packedGroup 6 0x1c3e387818c9953257c02080ad0366329e0c5870f8e1e16d2652c4650ccd327e1d18334985b30b423b4c6f884a12746374c9785960b140f74c6f863a1142611c07b18be11424dac58f184d15462128450815b02b44da8c9f0aa2151c16582c502c2129c0f74c13811e2702348c03505ea160403d460b8c16161a2bac5750c1111a62348691184527764ee840f081a26724eec9dd0836269a605c03d021e06ec64b49bd8f9a0a244e549bb8082304c0c641ad840a080c1fc801b035921de16382c913ca21dc4e349b9811e02724dbc8a508a126d645c80ac9367003c17f49b188d20a5a4d7c7fd131f22dc131826b119d25661ee80b1029d249e2bb85b491c30e2c1f0454d8a9a05741c0838b076122e616482cb034d174620a818f185a302a056c0ad0ba121be60f82670c0519a62d685b50b62183c2c785c3052e02741b28476860f1094183438980be0c52097c09508d20cd2056c9af071216b462185b30c9e04bc106898f007a16d42cd80f501e619a4056886f137902b6056816b025e08344ac84d309a2156c13e82d3136617c411180bd13621e6c0fb4669931e19a44dc841b083226d41cb89bc8713263c01e812f041a0e240c74669931e05f443789bd0bee21bc4de8959025e08342d9864f0cd121be4c7803d025e08341c889b5083621bc2da818e90df263c20d803d0e1f180460f45dd86460bd2056c98f015a0e2620d8419136a0e444de40ad931e174401e812f041a063c2da89bb137a0e242cd812f041a263c01e89af01ea03cc0b3817d124e0b1c15d82c905960b1426a88e10e1e22e4459886f0f36046c08085dd029e02bc0568576871326ec4de8389025e08ac4d884b5070626da1c4c9bb137a263c097820d0ba200f40c785b50c02166c2d68623135e03d41c685d1135e263c01e89b9076e307c1bd89b5071226da4ddc98f025e08342e8803d031e16cc327895918de26e4334c669137531be4c7812f041a174401e818f0b6a180460b838b136925662578959136126be06a80d3136e26c4260c2c70592082e07384c1041525ce02282fe92b30b1c16484a9095a082c07389b68ba325644b9812f137632944c78231137a106411489b1041a2fec63785b10a3a170c23b89af17f616d42c785ad180e00e46238bfd011e21a41498481013a05a42bd81370b461742637cca5131e04bc1068c6e994b11944d74ca3831232862da858f013921de25d820490d3023c05047af88ca2ff22c5c58b0b6119c601e80f3181e0632130c0410f5d073643d87d104c622020e5c64f0b6504be4c78ca1059209841658869058e21dc4c7867112b226ec4d7803917f607340e585b50b62163c2e182c7058a11ec0508517025e0ae2338c671137a10644c74671931e106c1c889b4850b106425784d10ce2099e2db818e84c30b241628285194a0b144d98ca304c2099c3e74ca38f72098c4174ca1994226c416482c51945329665089b105920b144c78ca3841e0a144d94ca1858e0b241028c8d097625cc4de8221131d327e16482cb00ba069264ec2bf0a06191a64dc04105de20cc0c544bd897e12f264cc0330376106410e8c9780fa30bc0c64c958256144c1d84c778aca31da48bc11b0a060a62272c17b189d09162728107048923ce08184dd0739164e2db85928f5f106c17a47a7980200ac0fe82528f3709ac08084df0489039626e84f281c30394070816287ab05bc2ad826f05a503e607c83d511fa0d9447943d586c60d9c48b40f98f5e1e9c1b0879a81ef0f5407c80f70055324e24a80c106bd32462f185ee88bb11741f6845e990b01340cf4121990a04da07bc12101ee04fa647c1f3023d323606f820299170cec09483b299130cdc643c5410a8a0ecc0ad835c990b168c2f34c838b22180a640c5770b9131fe0ba889e98fb167c2f882d298f705ec2b48c4098f305e4612c565184931de1e683e08df705d42b386fa98d705d41e7889e98cf0b5409c85a30be5306e1e9834e982720cc17a43d18aca0f42455c101022922a623d88a78b22199225ec4bd0aa5076e24381da914b15bc2d748a38a9e078214dc11b0a060a6a44fc56707c1226616a85230ca217ba07cc0f9027d222e2b283cd185120ce2db860290370b4c2d081148d1b300412a45a58b4a1a323eec05d03511f5624784a68f0310d40d4460d8206045219cc55b05a90cae19c856710660cac44f83cd18520f843c0816502f6222c3ea8279183601cc2f8859f022a040c45243d182ea0f441f0432b8672159c44f8c13113e1f7444c88ab1116156c19c85671066206c0b582d50be218340f5878106c601dc451848d094e110c1e383e1069e0554176835f06020caa3eec339113207b43ee46fb87960f8237cc43f06290ce644f88a7079e05d4633854511521bec37c889906c20d9c451878118a202e41af8beb0672017c62e813f024200ac022834e9873056c06748a79152319c2b485651156227c2a28c6b1036222c61c85f30bd622641b088a318a20cb419b88a718eb04741db8c738a020ea2638c41518df2fec636cc2d08f531ae3c08367113131a619b850498270f3c6094c679152227c44c83670f02312e0bc8c41878e0f8261cc16b186f158416a4c35883a116a335c5f50cd530a60bc83e0984b0f241f04c1b84f20b3a609c17507c116862d085f2981b0f2c09f47dd8f0207a41b388a88d33)) (q (ReplayFast.packedGroup 6 0x31f4088457f895a13422bcc04d0ce515ce16b81ee8ae315cc2ee453f936e062a291c3270c81138e4538c2689b7103c61544a98086121602e80888143180c2c880a088ff21a464182f688d30154215830a884709fc23e43ff85620a3a1d4c041194d076e05881da874b095410243058ac20b4217ec1e7051d066e110818c8307017c188413189ba040c2af827d05a617c42cf86310cee045408fc39f064213da082c55b0a022262057c4131249014603486f8808f054461c400f808a011c00882fb074a12b4057800f143e03541c58a45026a0144521834307423302028c045008e287c1c584ad065a330a007c0af074a047c00780510442106425682fb008a00b40088bfb182216b409a862306f60e841a1838b0cd22a32028c02d023e0e9420c800f044205f4256804505c617dc32185ad0b6a16cc311859b0c9e0dec1bc8c1509a613441ec8103026604c409a85570a02137429186890d1618c42f5839f075202442bb8051029e0e2c4a0400f823e0e9420c80af095a0bec0228047005a0044007845f0209003e08f83a5083202bc25682fb008a011c0168011001e289c10e8105820a063a007c011008e0114057811f074a106425682fb05fa00b4009800f0306062c082c5ad0c460dec1d08343145a0e8c08241838306106425682e307f2066c1a18a2d0446108c1fc817d04120a442348a22833712b41d0837b0c5a172c65d8a32823f0e9420c817d095a0bf40228047005a004c00782e301b60354512811f0b5a063c0c5821d144e28cc0c183f9084632ec2e385ab08ca288a0c1c45b146206cc65c8a20823f00440238045015e035406d8a25000e0e9417d8013180e16e43078183041a08745138a3319760fe40cd8343145a118c08f419b85fa01140238013001e0dc418a8a2b07163254101845b046a091c5188a21084a06cc0cf4183895a10640168047008a03540c785b30c9e134c1c58a2f0a3a28ca08fc0d9020b0e2c51740af815e0e9206cc091193d015e2d3808f0302301c5fe805703a102be23084ad008a011c016800f05c6060c0f880d9143e292451c80d508220604047847f17fa074405780570b4d02be022865d0ae1015e17186230ad60dec1bc8105015e066c182811f0bc6015a06cc18303e2003c009802d008e011417e83ff08c212b4171817d083212a40c780d501b216b42d98931125e28cc5118c070b4e193c6238bfd09a6134424285030aae136c32585e30531060e0228047030612a406d80d5144912a620c800f002600b4023804505fa0ffc256818f0b66193c26884d30aae16c42e1817d08c20b8c2d685a70c460fdc1bd837907b2140418a84a90cce138c1c58a5e89c7138c0be808f188e15ac1618485020a02bc0cd83050af214fa254ca631512023c182856a8307003c009802d008e011417e83ff08c212b449b8a1f1266292451c8a3b01aa10440c0808f03060a4c23f81d10952170c2b8c66707162912254c0d5095a0b8c31385970b5615c41bc8c15020a02bc0cd8305026615fa23fc3f708c20b8c2e485c70c5615dc2d58379060a11fa0c1c1830baa1eba1ffc3ff08bf117c10b8219143d117e512822114750ffe10683ff07ee12b41718209040e0a4422f8a1f149228e406a821f0302023c3d78a3d0b92091c2bb8a3700aa11fe18a8a4088bf0fdc230817d0442106410e8a331446289c3d782470b8e28842d5842708b628c21d2c2fb05fa0114023802d002600440078a3514960e945488a9d08fe16b45fd8c6f041a085454d8a6b08be12a41fb845a89530d041a1848d08b60fe42188209094a30ea23fc045008e28d406a8a4b153a0e9454882fb00260044603862308fe083410a8a6b0b0e0d0c1d0837b095233122c3c3ff198911fe022802d008e28d406a8a4b153a11fc60844b187ce0dea1d2c045153a02440228047146a292c17e802d0026003c1d280a108ff04d41c58a96874b118c20a809102fa25344a782e30b1216442c7860f0cca16d414b833508ee11ec63783a3074a125c2ac847f18b22a6c22c86830846191c25885868cd302442318668998b082414887af14c916662cc858c8aff15e42bf4c1198222fea661c0d51486291409a83a319830dec65bc6270c760eea2ebc62b0bad153e2a784a698df103c0c7818b042a086c0d98a6b14f229541238cb707f206aa452c40918de22940c54cbf8122027265ec49d08ed0a5e0488463052d32ee111820905221ebc5114cb9848e06aa642c42719093116106821514d632dc1048a55052206cc6228a64996f083410d8207048e29e2622c465031631145fe4cb5807200cc50a4955883601040c7495192aa257c049895b12a232ce10a886e996307dc62185ac995f0ce42be85ec98cf05ac6334cad81b612d41bd486f883601044374cab8bea19f2654c16f05a5258e2af84f30cfa17d416948778abe0b4a049c09312a9130616382c90981024e0f880930836106443b822b13c9249660f8c1908ed1c3e020870e898312ec11582048127024c113c2c9058a195a049c95f191a32a44a880ad008213040bf892512c62574113896b0442024c2fb4227858e0b2425d82270409024e25680d505c602b40bf82bb0b5a16d42d986230b36193c1bc837b182a03cc26884d309ba040c28083b7023a059c2ab84f708fa19ec02685eb029e15ac04983a8991b0b1c16482291919) (ReplayFast.packedGroup 6 0x63460780f09a8f111c27b4cdd87fa337267cccf910610166043805900be0d7a67cc847109a1dac67c88389a870c54031835c9a03017c043492784f634020c4c17d0362013449381889a1b34345e183171791347e20d8d1e8ebf05b43af4cb9887e32e2622c039188934866908d471a86233a6a3c27b04fe1f82597c1b7037a2cba5c3cb8703662d526a2cb8117a206cc5a74d4384f21ff26a0c0130036022262cc1c70b8217c22d0c015003a022208ac1150b420b3a1aac43706aa316269fc05d087126ee20d89ba9a7b2fa40d98b8c9a772b9c57a81b31631068602a81a097d705e45f54d359a6a33ba69cc839109a09f43df4a0d943206dc5064a5394a62d4c69c8a4894a734ec69c81af14a534ee53b81b1170934e60dd81b5166534de5308c47143121e66248879160d2fde5fb8b9116ca06c454c4bf797ee29240d98a5297ef06fc5fb4d358cd61282699c0b7019d34c603c8114942f285c18c8a189a5b34b45224d2f864e0c6c5f849b1889a112c404413182de04c204ac095136134b65258a3f1416287c2ce8a3a9a572abc0d88ab89a5306ec0d88b869a4f06d459a468780aa1a1a692ca0d03662862691caaf03722aa2690c7c110ae09f441d4bf7966606e45b24b3192aa20cc1304a51881e2fda527cb31149e291c51b81b71479293e52781bd035e2942527ca4f14e92cc669081c1036a06ec5984d219a422cac0dc8b509a4306fc0d88b829a3f104c2068b649a3b103c20a841b17cd10e621c81a8949f06cc5274b7398ae2dca68dc2550cad293653081b31499346625684d2986306c46184d018892340268bc36110a13456226844b1219344e58c832514612dc65b881b9037e2c9a5b8cb3b03622dc2618c04d082a00cc618818c9947023c6514d11807a28a2454c465011e22a404e4d0f88262d7245dc11d023622ea686c323063a2f02685c16f04fa33ba680c55f1a020b4a684c41b1935341e132827d0fb52b6e18d8ada894315842504d0582a6057c06742438a0204741db83a6828f090c0a382989a0713241ea8d01995613d267fc055033d33f603a811299f70c8c2068c9a99f313242ab817104e2194c072ccab01c91d7e0b781670ebd0f061e0852e99ef29e418d8bc699eb33d467b878f04ee1d2a67bc26f04e21d6267ac32b0eea09f43a34cf3878e0d22678c3190aa113e601c84f899df15841694ced81fe0952675c55f191130ce0198c32993f157c64f4ce9886e0c3a45ac103020222d22c3c1030b0d339e2af856111f921f626e887c99cb104c3484ce388d60d0214ec0e3053a080a08fc27d023d169628083b7023a1692670c5db0be5337e217845899bb0074189494d994e0c7c4a64cdb82d60b4a08fc10309ba05bc2af865316c217c43188677023d169609b85a518b53366137832a99af32742f64cd586e218c447945e78bce0a62669c185030e0942090c91702360482668c0331862136a298c3cf185105de1e38176860714c4181458782de161a667c447013d161e0778586813f099404f462f80ce095a298c4dd0c5e19d427b44f9882a062a27ac4f90a6213d2666c4dd09ed332e0818b6083f3140c0fc45358cee19442648534936f26dc5f4831d17bd2ba64a0894d0642329a4a0c94115d2332c5b34ca78276329a29ac51f0a6a13ca665c21904422d12664c31716b1331e0a883b08607040c1818c6f89ba0e7a574c94115d525364a68ae8983f010460f48a189be09ac27b477f883a107c5414479822a11e42794635808206322c5c77f06c62282122ca9917ce0c6c5f7408d811a091222fc0e318dd050631a85ee827b00e409e89b8800700e4001813d8b16062a09dc45f146a085453541178276050409e4113822e050c0894cc5844221ba661c7e9117e09f44754cc18abe2d8265ec27f0fc92d860b7881a968708645704ae996c22ba410c8b42878b0f142974cbb82560a8265cc069035132d6117828e994f117c5254c9f82de32261698cab09ed321626480e499072a2c54d8319150531be14e820898bf155c26484f298bb004400c808880b7017402d825697bb306417b40df81be081a051c321064e2f7203dcc5f00f5027e26f84f68007028c001809e8b0316043204c5980be0c4a62bc0d30c55304601c8c108cf3104c33c48a580722292627c4091979302e10d8c0a987700e40c545d5807a17524acc2c312b130e60dc8c849857010465a433982d60ce260ac2dd18ad05de0bb8c4e8bef05f42fb4bfd863a0c8c5ab4523881a148a583c08f153b11940e84a9780be3172548c42f0862154a546c41f12e5090e26f824294f704941d84a638436087c5254a4380ce0c42517c15902a604fa512c46b0689288e0318162926705cc05a8162925f24cc511892f063a29fa511ca2312670c944994a23925e29ea4dbc31706462fc24a6c94d042e0854590494d960e08845db494192822ef41108b089283085c10a8b2292670ca418f8bda925f0c8c18b8a86924b02b40d981af1399226625e82088df302e40b1411182de044231dc16b02e205bc3a046278c76189a345c3bf066e32241d9c3e102a205541d9854b06b919ce2a2854b0a5d18ae25781f68bbb18bc33a45d584360632258c22f180903661d184b101b10a1e16b828689b700cc26d45cb848e0a1a268c44d09a1172602284848b8f034c0fb41cb839606322cbc26f0b0f))) (q (q (ReplayFast.packedGroup 6 0xca449e8149093a0f742fb85b50c3e35520a4c0dd093a102c021897f0bee16c42e1898c81c30e2c04bc097001e127417883dd01c20e044f983750c4a18641b4836d0652030c045894281c3003c24e82f107ba0384194814c81c30bc4007849d0c4e01c41ee83b90c7218641b680c306d610b204bc07105e2003c06e849d0816110c1ed892913b6189c28e89d9065e27540708329127a0d5404b890b120e159425340e185e2073c007407185e2003c06e849d07ba0384038842113a501c6070800f093a0bc41ee838100e20dda070c0e105e2003c06e831d13a627ac313844e81c30bc400780dd01c20c740a440e185e2003c06e80e102930e2c4e940e1801e0bc406e83070c1218a41bf838b0661037620583230291003e178800f0816278c19182ef0bf2188c1ba89f701ce0dfc06e409780be0e240c183f9066e0d5c1be80e100262602007c00f05e20f644b48333012e27c41a389fd07260e044c589f7026a32dc1ba433385e2184c31483e480e31814311830706ea27a2007c9ef00e20c8c19489e305fe25cc496800f085901c617883ed00e2107c1c3833314020c7419484b486670ccc20f838113ea189c1c589fa865f118c1978c0308e50cce194831d07da0ccc2168389089f0e044f4442d870224fa199c407085a0e2c25683750c5a188c2db866d0c4e0ccc1c98984866700f4199442d87160e044d2862713450e1e1c3807088430c1c303861b06d10fc602f808887cb0dd41c089f6870f0f6c17c88e486ef185c1b4436b808a3402179c3dd093a0da431086190c3e16dc32f865917f611dc1f183e50992113a038c071078e0bca198c37513b10bce17885d513dd01c603882f113b60bcc4ef89e30662278c28e83e3092e1172198c6630c7e0ee2184c46518d90bce03882f10baa276c4f181cf87ba12740a6c3690c3a18f41dc41498972052206ec9ef06920cdc06e414987ba12741b440e787b20f6c47a40dd87ba0f6c477407180e2110c210409787ba0f64198407185e2175407382f30c0613442db8071129624dc0208377127e0e1c2fb893080e317ec30c83dd07e20dac1b480c912ae101c04b80711935025e30185b70bee17e420380350bfe193c3018585085a131c64c807d036216dc04b821712a9025e2e7814d0a7a07742f283db0c0a0f7418485b702fa183c19784070d2a301c16e85370292052c14c846f01ba003404b8465039d11be29e853b0cf61914237442d880e10b4263c073193510b633b83db0c0a0f7418480350b6e161429e853b193201f40d8842d08df05f420382dd12aa131c2d3846f0a7614cc26744c787ce131c33c42f3880e19044a5893700820bca268c5ff0c7a13444a583b9128513462ff863d080e0fc41dc84d1019225921f8c9ab152e03244b440e785e217544e1840707ba0f6c1f8804b00be0bbc2fc85ff0c0a188c31e830906ea0ee44f489eb070e039a1f8c40707e217e417743f18c460dd44d0883701cf270c4d083dd01ce268c4b88c170bf618641b48957092e310c60383ed132a2c1c3d781d5052207bc3ee82ab05ae264433f899b132e087c06982370c55039e4e183f104c2180c2db897701ce254a4bbc5f71305254e13086030b6e17dc4a940e797f617dc106821712f2039c10482910ada25da4e1c9a1135609842fc86030b6e18144e188370bee262a4e1c3dd07b6012c02f830913d92686061840709a11a5617a869506e913461ee836b097312e4177433384421344199496d871e25fa1bac4ad07b20f6c1ba45d58baa278c4cf840712da16d42d8858f0b86258401c89a11372270a4d0c367131b30744e1496d93c6267c2fb897f071e276c313838513b1189e1ec83db095a0ee4313837487730f641dc45d5864a0c5c4b685d4930305e4042496d87b225b449b804106ee24fc1c28931182e17fc31e837f0772250a1bbc3d907b60dda4b6c3d907b6253c4d0804112da27a41bbc4ad06ee0bda4b6c86f04420e144c043b98a3a0ee24a7c3ed071117561f684b593da0e244a543778d2a0dd2197c3dd07b2118c19742f185e20ddc4f3430787ba0f6c18343bb837a1752178c4b5131a253c01f83d913f227fc17885ff0c7a0eec09a896c93f3253c1ec83db13de0efc47a49ef87b62392198c0910661253e1bb89e7064a0c8c18b894f140a27bc219838886ef25b425a898d07b20e2c1c089ff13f204d465b83d907b603541bb4d5586da030c68049ad8ace1a0225ac9ad09692a5e1ee8d56935b26b454b894f1aaa0f7413085fb0c320dac064896c952f2a5c02189ad07ba09842fc85fb0c0a18641b580c301060f741ed804b00be0c244f74d5784c212e41b54a97862e2a5c4f74d55864a12d61c989e6884712d40fb433588c60cd2189c16d00e6108a034c0690625354e2b3848d07c205541af4d51872604fa5d1cba3174a0c8452d47678ece01d43dc443f8fa201cc3bb4313887e0c4a6a7c07900ee1d1a6a6c3f707de116a6a5c80d00e61ed2637c7e90f2601cc4214b4386de12e630d85fc896f12e425b85528d2f05c4072c55f01ca0b4a058c0b10d2d2cde0af835e8103040c637407f96862cda000c081000201fa6a4c30f19d233de21d8552979733dc5e5477b830a07822c5c58b1a921ddc1b0877a9a930d9c1b288908b17162c44b48a39146095a67cccf9109d018e0318310981f05c416a40f1807a) (ReplayFast.packedGroup 6 0x140c2ab81ed0dde10b428f847105560abc0f386e309ae03f404186c700ae09dc5aa8d29162a01c46228a9a885b0f6c1f282a30dce0afc34486830cee191c24d84ee83db1acc1f281ed0d461b1c0b6807304fe11e21f2c3e507d30ac437943e58de21324174c2ab0dc504ae09582e8873705d46064377802a0074042436d999a1774040436b808a021a1aec42b04bd0d0e06486a685d3061c28982a085cf05ac0b486a485cb0c9c5d44265857a047465741d3806a0dda07dc4ff09fa16a2014c4df04ca13ca012c16f19dd005e00b82e6803f0f4c1cd4017802e0d0c1b68728802f0d0c07d8029003e0094172801705d20dac0e943498aca30a2175c27d198103ee1a480fb06860bac2cf85f106ba0f941f4855f19510d76216835d089f157c13e82d285d70d0c1a4810306ba135417282eb04fa0444075845087cb09f41aec2ad06b90f5e20585750c6d0d261a483d7068503ee1a4834301f60f5e1b686f681f70f5c17282eb09aa03ea1a4c44f07ca00a400f802505ca005c174834903a50f9622783430052007c012801707c9113e08184dd0686113c1ae816f0abe09dc17282eb05a6165c2f880eb0cee13cc261845187920e6a227c2b1068510b60b3816d0d3d0fee5708afd042e2c0a1f9c3cb09c90b9e00f83f305ca0fec00b82e70e4a116c044892e8853040c088442384e609fc195434388461ccc1e3834288470b941748cf30052007c01280170e62074c38b8729023e0d740f381e90d560d9c3974421889233321f4c1e706b90f961e981d2877305ac08e8136876714042ad8520875705a409043a99922245a1c3c41b0c6905f60be841508c6164c0c7437d88360ea21bdc033082a30b40c543778b0201f21bac42b19fd0db617282e906d70f4c1a4435d85ca0ba41a5870286af348c0df8d2a86ab1574224831281f703ec1cd434385ca0ba41a44337891a0d62199c1fb051d0b8e21d8388857709dc41742959a3a347c5ad840916b10a4e01d82f4850302e40598340833f12bc109819e847f11b41d58342846f0e2c5dd423189ba351a105c26311550676621817f095e034c2d3856b033a18aa0efc1df035107fe2ad811d076e319a0fbc4e704aa095c0ff828e83b3013420683270d21026e20a809a83af124c1c441d38d721adc015419989ba327433a8ccc831311240e34133826633643fe413384e209f43e9410d82de31f2078c0db0845037620d840f1785035e13d8cbc81a3202413c88dc813700e406e405787fa0fd422b4053883e10cc22d400b858a0b2415d80ad125205fc4ce8333041a0acc15a89c112be2784609803908ca2fec62385ad0b6a07646038c4303a6014c4f280570016272c116897d01a618ac11f8199032615dc36086d10dc204cc167851b19ad002e2328bfb0b5a301c0e985b10b8616cc2ef85b50b1e310c62381d703b2105401c81af0015015e02989e5133a257c199820d13c22fec2d684151382119401c8c13015a05fc16382c9138e082c06889d705c612b40c48056801711941498295095e08dc0fb800b000e035c2148337013605ac0b382808137026c0b8881c80a727044f0846512be304c4ce8333041a2fec2d68c0703a616c42e185b30bbe310c0568c4703ae076420a8039056a05fc49482bb05920b141158231045e271c4be89cb05260a5406981af046e07dc1f484b30ad6014c19b8133021a03c219bc14f0be6192419b88b3186e11d219bc55b0aae0a0a199c2c9058a26f2068c0d1058e0b2410582030452275c06a897c8663105461684f8865f109c228430788ca11ea0cfc427046e06dc22986550b72310c0cf800703ed0bc6453886883030604047856a81e71664079425f82fe1a1a0e5c0c90279052e32086030b2219820a3c419039634620a2c55b04e2194c2f885350bdd049e256837a81cf049c074409784be07cc26f8503012e19d462f40978bb217840a340719422287410b8a0a801f0f6c1ec83dd012e244407383bf09ca025c00784c30a760f740a2814b0a660f6c1c888ef1226234c400827d08f201b41978071039f10cc18740e785e2025e073868b012e15a42b383db039e27bc4848447120d039e04b80e7060e15a4199430781ce025c29e83d9028a0f6c2b3856911b2246c18388f5088e34d2183c00f098614ec0a28533093a0cc2073c3d907b6247204bc09709ca30a400784c30a760f640a2814b0a660f6c18387a911b2201c0738075066e2472183c4e51852003c261853b028a052c29983db0d160c1c4f788cb0fee01d4484833784fa11e2183c4e5001e130c29d8145029614cc1ed878b0ea61e543d5827d060d0cce1ec83db11b209f4403432f864a0c7c4e94071865e01c44ef433185a632ac278432f86460ca449e430788f20ca464f40e1891a337a06ec66917f5003e04b80e1001e037464383b285e7143c288840485df12341ae400f801e0bbc04b84e5039f14ec0a2853307b6232c48481cf0fed0bc61ee83db12010bbe1778337012e037600783db07ba1394469853b028a244c06e880085df025c07041cf84fa32220a4c0b906bd03861ed83d909ca2364007853b028a247440380dd84fa33aa04bc3c707b20f6c1de890480e30c944a3400f81c20bc400780dd12c20384178800f01ba102c03882f3133d01c6070809700e20bc400780dd0292267a0a6c1e31971052606e896d01ba)) (q (ReplayFast.packedGroup 6 0xa4408d82b90ac603f436586d907b6053c07f82570a920f4c36a41f384422c1207ec11b03e6323c14c84fb0a5e0f4c1e0872a810b142c1e24015802a015c36e401580ae005413b86b0802b01c40ea85730029009e26d85ad0b7230e411a8288803b040c2cb401580ae008c0c382f3004e132426580fd15560bfc00e80150192021451e40fd842e2ebc55f830909f1009e011807103aa061c5d88b55042a2c540f7820d004e005415780fc85e7061c5cb8b39042e2e82011c20d0482100c00e83f5004610041fe84d70a4e14b46128383072205440aa8315076231541ad424185fe09041ab82f306c60eca179cc7b0e01090617f83dd04820f9438f4241848231ac1a1424185fe0ddc179824086af1c9c1b1871285e70bcc1b186b50e46115438d424186ae0ad415983e704820bfa1f3c2ab18f61bd21eec3dd0d5a0d8435343dd86ce0d9438c43b398f61c121bbc0570d7d0bfe02b86a084830a9403882c3030e061402b830b05fe1b3435f86d702e2156c1d9811b0a060f7424385f30bda256432380ff09b209041bb435780ae1b221a1c0570da90c2e02b86ce85ff015c36f42f380ae1b5a033c0671445075e05c8beb18a2075c1ad42a182e604fa14dc60b0615097e21b8cf6802f005c17941ed802e1a320e3c0170f4d03de00b80f6833b005c2444199802e2ffa0cbc017180100ae00b802a813b005c20240838cde14742c685910c9e199426983e70ccd015e041823500ae021e16b828c8107015c16b8087013a020c14784b1041a08b40cb409d810e015c16b828f09620834116819c8107015c12c808305ae1c2c0cc85ed0bc217cc39d83db00e20b0c04e8039051e1af410682b505660a94081816f17f61cfc36286ff0b6a046c14d858f029e02a44dc409d80ae020c16b8087013a0a3a0ccc305059e1cf40b881eb0d5d02760c2818716520834116822f15be2cd406984af0822174a041c05705ae021c03881d5003a005404e81ef092e11ec106822d045e020c0ce8199032f061c0c28aa915662a840cb8aba833b061c0c28b3316ee2be45ca819781a6065c2fb4199830a06645938b35146e11942088c49114e11da0ccc187030a10545fd85ad0b62310c2e18c1d16d62dcc5784197895e32c204ec1eb00ae0b5c12c808700e20a3c15a82a5013a157c16885f10bda170433b85cd0162065c5f5806d038e112439c84790d75065e39b84210e69027603887090e1a1bf438587070902157422483db0331021e1fa83fd08b606142d08a4f05420a342d0847b030a293c1168bf908ea0d5c0478bf708ca08bc15083f5002a021c17f820d00e2065c0c3801d07fa0c5404e81eb03da097c0d98409189e292c51d8a41143e197416f819c83db07b41a1425f830e29a45238a9b14622a1c20a84af01a60b7c12f409d830a061c03881d503de341412b85431895021e1fa83fd010e116423d820d00e207540c285a10966293c1508bf708ea0d5c24e822d045e07bc0478bf9018602742c8858f0c0616d45fd8b5916ce305c575408788f608341fa83fd092e021c22d84b2810f007400a81eb010d12ce14a818517ee11d41ab808f183a198c332858f0c0216dc6138bfb148e28fc250c323052511ee602805688f3040c08a4057803a061400a847903d6015c0448a4e88f3061400a801d0106293c1fa83fd08b511d60c2847396e2293451c411582de0452238c0ad134e06dc4cc446f956a06cc56542318aba08c21e0c50b078111562af84548777103c1dd40bb802e075403880ba88af00e4651445584fa161a228c27d193d10b62af8cce885306fc668409f8abe027a1f4c1030db10a1610b8284848317b42e685f3058602a40b8857b0482053a1d9c55b181e0ce434e437784ae1b2a150c18505ae293a119cb8517aa044e0d98b52816f12843358304812f0d341c5834a80e301c40898097016e1dec2a28c4a83db01dc03c869a812f025c0c280710a8a07840ad8155022607b41e78d51069d07b60c380970a820614038854503c2056c15081ed0ad2159408982b9078e0d3c1468391072608ca04bc07102260ecc1fa83fd08aa025c1d98187030a31040a9815502f6228c1bb43e586c60d9c39b437786ee33740c3818507ca24bc1c88393051a2ba452782330d910f9638c86a706ca1c7a1d9c185091e159c0f0815518810d5e0c282e986ae349450542a7956a2aac0d88a1283db061c0c285430a8a095c0af81e0822701c40f180710d521c4c0f283670e59025e06084950ef501c615386f3056a1b8c04b80710dd207b4361816b059e17c42cf82e90d8e07ac35186b301de01cc08942a780e21ba435986eb0de2047c37641ed85d207b41da8c7e83db0a9c37382b705661bcc371850303da17bc32883b285d30ba41f282b70d850f9617482b50dc60f9407786b287cb1b8c37680710dd205ac3778561012e0b4c2f8859f08521aca1d9cc5b0de10ba637982e90d860f9437780710dd205ac32985f10cee0eca1f2c0710dd21acc13e86f085d30ba404b82b30dc5025e03880970dd10ba617485f10cee1bbc03886e90767158437886ed04621baa174c0710dd20c1437742a3876e0eca0f6c0710dd20f54359409784da1b1a038c3e905d201c437282a30dce025c378407185ae061c0c286ed04a213641f486b30de2040c1f282a30dce100c0c38027003a0fd40c280150a2e) (ReplayFast.packedGroup 6 0x14445a28aeb16b21674287408390de34f456a80831631036e5f2886f16c500b614783af04b20a3411a820d054a0ad412482b3011603346a08c5d077a04b43478089005a142c0f5845d018601b423a846b077a142c1ef837f08e2097c1ed886f0a262ecc5c48bdb15aa2e945f180db032a081a124c08b03d6117414782b3054a08340f180cd0196350462e806d090a32e41248d3f0fba00b40b1814907ee04b41fe834108d6147c1de8471062a26dc1ed851d10de17445f0451f97ce21bc5b2431597ea2d8c56e809b17e5097e12f83148a270a5427f85130b5a310c69d81b31a7a0c2c5d9451b82060992289cb8b16de311c55b451196d212745b3450f955e1274558450b878e0d3a27fc4ef031d097e28a825e89fb149c5484017802e0ec227dc3ed0c65116648688cd0ff60bac483407f80fe2cf211fc459047d13ce41882770f7d124e5888b51042a2eb2122c245067911ae27d8d1510aa111c42b424588d6091223ccd3f02910aee68b885480b30fc402c418383060e242498c5084e311e413882bb04fa336215dc2bb108113be02084fc88b3113427788dc847f13bc41f40d7847e154a068c0d10f8a13cc41f40d181ae03421f7c3f707de1162248c03b092113f601c803d15490d76232835c89f7210c475844911d113ce13e886489e3101469c44ef8896111c42044ed9052112441544cb82de249a25fc3bf07be145426541ed875a07b223fc01318c5049e192812685e71024179426582d6099219dc415060d00a62af8028840b00ec23f40e1897e081202cc05901c104a6094833a89970644265426587b209920e3ccd3038d13a613f878e87fb0d2c1a283c387860d3a1e2c88f11da23ac41087e911ce038e0b383c480b7016c07140f1995a175c078419784a6334c0cb424f87fa061412744e7867a0cfc1fb84e1803206a2137c27b04f2200a0f6ccd303d9096e0e6825b04de1f620c9c83910da064c45644d7863e2f020a2c16f0289081614f820489a709b413d832a89a3040c40d4173863a2a2a067c173019d044e0898b84899f0c7c5ab44cd965a29b21c6c38d069d04fe0b9813e899702b463042e1997210cc317831482fb0b840be44c7894e1a04512413f808e04fa25ec5410a96129a202c4050fbe09ec3f8438788160e1a25cc333051912d60bc80ce84af0e544a840e38592065c015816301c6095a1f3ca7317a206fc5a7416182e605846828047019e24cc1f342a1808e0a82259cb9d026a2bfa248c03f153d11e6211847904da09d43f3447988f20caa1f8c04507e112265bd8b4903662f0a23dc1af172511e613f827b0f9d11be2378aaa88eb216441d88570f82214c2ab8cca88e3239447587e9117e0bae08182ea86af07f41ab446388c60ca41928bc288db150c2a7446394da0c8c53a433384aa0ccc12b445b96860a4a124c24905190e1e0dc838688431f0c42e827d1079105e20b8bef06522a2220bc31d063e2a62202c27f04f223121aec2df06b904fe1c5813e84e31ee43de82710f8d100e187831107da26ca200c7f30fbe1ed40ff87ec84c726bc1318d070fc1098e131898e87fb0eb412943f58ee201d442643eb8aba13da1f4c4170836343c5b443e7816603da1f2c22d05110f762898cba87b72ff46648b5e878b03bc2d241a580ca069210ccb55167e0864572426b84d6285c1938ada80cf019c18843b384aa095c1d7c223051d06ae63081aa84d72b4456a83211429098e131826b115d0c6e1d78b1914620c6c58f43af875e0c9c18c8a2a875f28a41908b16875b13a4273809c848b11b42a940a3848a028c540831915110b965d183ad05ca29721d6c319063629820cfc4ed0816067a1cec1f705190e1e0268427184506660cc852e870716d401b859b0b1e1a4a103c2df040d09065e78135158d066e20c803d0335023626f808c840f26e40c0858881c30e2c070415d897a081a070c08b03d6022c06680e102ba1a3c20f845907ee0064546854d0481057620f838302ba10c41a143838946337a0aec15d094a11720aec15d01c20064546855307060d342368344870705742a983ad06990dde117828681eb316416940d981aa04d401b80d90b2a03d2048c09105310026208846305c20e8c25685ab07d61844314800881e700dc0798cbe86e72aac5a7813515c90cee19d83ae81c301140444059883e0384022805884c7098c13e88b686af0424074408d832609a40464059829201621a1c41f08b50cd620d8c1e817702ec0f0406580ca01840b1412382b6048c41a849106bd0c2e10c8c568613088459842ff807200dc57242f3893a3072173c37309c20e72151c05d0f010a665fd80391941099e24e853e81b3183c31180d884830d141a6418783d6022a0a5c41b04361c3a099c1eb06d5049e01a814a80130cd400481268257099c33240ff870e106c4198c1e803b05bc00e40fd8266233c3f08277110501c613b8d0280472494238401580ae1a8400a86c9054a1b3415986bf056a1b7c15586cf067217b408d82e700e202a4161800f0afa0fa43584015802a008c02b81e9061609bc358402380ae00540118c6b0da9008e02b8015092e008c120835103d20c2c35086bf02e20b3c2f985ed0bde17ac2f0865101fa1b3409582a90db61b7c0ff82a318ea0edc08284cd052e300c61040fd82e201c405480570d7e08341618187030a)))) (q (q (q (ReplayFast.packedGroup 6 0x2c8c2078497063206041308cf083032bbc2928b23037a2c540f4802c809706b45928525146a2bbc5538b03082a06040648c49027a012c2c441ad96062c940ea8525146a21e455341818a4a21fc51a404b980e0a440478525146a00bc23281b105322bec1068435035a000c65c804b03ea2c8416f81808853083414743bb864a0c8c51a852516450ab6207849d18120cc2130c6590c020982145c1b90961099e3d1874f0f0e04c43d041e1801625ec4cc8cc513a1018e02880c100c607820ecc0ad03220b24162852507260a3412440dd81ba28f45a88b4903b22caa06ec0dd1a1229b42bc8b7a83a302b44cc893913ba15e20d4c1b31149044e24e81128097001402581d103aa06a211bc55f04f6322205dc28d055a0a2a008c021002202ea000c1bf0776043c617800080072d1c2718b7900062ef411b8a6b0652013456080c9085108de0018bbd04ce08dc1918bb5008a0c746808bb684cf2d1c29484e316f2000c5de8427168e06cc2078267177d14a601c8ac0846f000c5de8237176e138c5bc8b4703662b044528bbe846f14a411b8bb48a532d1c0018bbd09c62de40d98cfa846f000c5de823706520fc4535423787e22d1c06184e316f2000c5de8a6b009a10a2001c4e316f214945358b470362000c5da83251a11000e1c98b0b09c62de45a3852514d606c42948bb5158203245df8415000604d411b452989c62de40268b4703622c2c20d8325181626ec5d8820d05ae14a2271c4e30af62ef40f2845c8af72efc2718b9903aa2b045838c070cba0bca271c4e3177a15ec24e8bbe8af7138c5de8b470af62ec40de840f19722b045db8c3b0b5e15bc18e85508af7138c5de8bbf15822d1c5cc846508ee0cc40df8a6a89c7138c5604529851e09c45d844e3854629ac2718bbf041a2d1c5fd85b50b1e0a8c5358c491731138e5a38bbf082a14a43c08cb909c6012c5db8bb10376032418f8c328a532efc0ea88791731138e17e8b47177e105429482d703de2e6424b84e3183914a60478b988a4b141404542958a52149425b82948aef07ac3eb8575811609222b5c0750ed9153e43488a7060d080e6a28b2f040515360b784dd04fa258a277c1031a6100262138008892313bc248454b83ce00b21d4c3a9067114160f5845c89f323a43c9836511c50b0616082bd1159114e2298329063a2a12229cbed063e2a4a0b9c453065205ca229cbf1063e2a6a190c8c3104a23ec0ff88fe86370c6c190438780620e1a083c8b50fd6041c3ec407b80f6114a26bc41518da13e222cc1bd037629fa12ec25d09ae087422c820f064a2ed226bcbcb09ae085c18b8baa87d3111c27a43e787d22d7203ec07d07cd135e26b8a6c88eb083c43741e180a207840608ce888832f4458881351595080e1018d44882310245b2841116cd1026207840b08122da2021c23f008510de54d8a310442291a101cb63035e2e3a0aec20302b90f7e31d87b28527150c22040a181420a4a03ec475152606f452240078b06001c03e413f951a04fa1adc01503d61c7a14dc2df053504fe1c9813e814300ec05040b78a7202da1acc35906b615141ef40bf8a0a32e405f42c78ec220941b2882280af015c3694203858e080a1c4c4370711019e37c80668637088418d453f89be21f21efc15507c10a1653382851505035e1ef80d6848f00d401f8a1e835b091c0d6453d837e342205fc35b06b202fc21c453b9026205c09887b08a6f155c1894535953606c45c94533837e06cc52a45218366288228fc4810c9111062a284408a27299c5ba81b1168113f662981ee899f338404044cd94962d9c0dc8b3486eb16f41ba44778d3200b2238cc930b7e03020e0ca0b03822aba137c26f11aa09fc23842f585ea11da23ac1bb03822d8a190cc831a5e2f7c1908be887fb13f461a43e397ba0f8a12ec25d099e28fa12ec317064a290212dc3bd07c1081e23a8206849307a4124850b10ae20ec3e088430262214a124c24903d209c424b8a53099a0a9c2098c150bfa170c60e83fc849308340f484970a1634842668249064a21bc51e41cd839a096c3ef825d1159144623284a88a1f00ec057c465015d0bd660c82f489e72f0c53681bf169113a60f28cb889630c9c6844249899a294c15384131662092422d44a9882a30b40c7449594f20884513447588ea09e427444758e9609ec3ac447184de1f8a22cc459043a084c51d445994d6083c525443b9a86073a1fecb3916da06c452c43fb8ed621141b2884a87b705e469943af8ace1f5212fc06904bd0c565098acb037e2aaa187c35f017e1e0214aca91013909d620f8c6484bf0c3c521843b04a9030624a80c103c1081e3a1877104fa1da20dac207141a07040da8ab88493032451e42258fde11243f842079596284c0dc8ab4832b2f645a98221042e2c4c06f8bae825b34a45aa40db80ca1e02065c0cb08461fc413a87d0819713cc426408394e6147453b402d805a0b24146407f87f601fc10a82211731016e48089030fea04c4464402d896200b2021c8c50892230a016c28f051a022c06680cb18ba16840168043044a12a402d8543071e30a2016c28f051a022c06680cb1a8231742d082a5075e0acc01680450056121402d868f0a8604b41de8c28805b0a3c1d782b5041a022c0f5845d0186096403682950492142c016847508d6116428f80db0106) (ReplayFast.packedGroup 6 0x51c1bc811f0afd065e10d8196848b0e4420e85768413306419d419d8a5a14ac614819c81bb293c06e419d84560ffc25d822b0552082423f822b05620e440ce80fd0986091423187e911d622fc2a688e4833b0e44296834e80f707ac00a819c801f003c03d4289801e1a12143c00f1939053e007814e84a3003c2be4219801e193210bc00f0c9508560078646841f14ac29381d283e72f4c24e8bd0813b1074107809c83db10cc61a41cd826a06ae2fb82210705068e3f98279118d065629c83ea80cb01940d540df83ba30f41e0407f87220ad403f40d9832a282a042cb7f156a2bcc5be80d9170101fe1c980df00fe055c0e683cd0aca14bc07083d10a1a0214445828903320734160800d0eee205444a88810fa221ec19588bb07b221dc08085f3029e02ac054889108e221aa0ccc2190332012c10a80028333085c0f940df81be0f342b282f9111600540cc843502ae15241f0810982a60eca06fc3cd0aca14bc25e81570a1a0be44458015033219cc2a484fd044e04241d981a303dd01fe445801500fe0bec1e685490aca14bc28682f90332055c339850901bd065609a8a44813328cc04c8a1a81bf005414780df086a068c25e81ee81bf07b41288021044d01fe17c888b002a0f342b2852f0332038403f80590866037c1c9894c81bf01fc14383cd0aca0be44458015033210cc21a83d102ae145c1958059088600343e6845d1aa60e4c29d853f01be33ac15381d080ff0f342b2852f11160f440ab8517097a01fc1c982890f9a0cac0ca837301be2a8c55e8acb159a00f4223851081bf037c5e98135162506563ae83671031037e1b98c7108ca12ca03fc3cd0aca14bc07085071116055c28b82890f9a065406f8393128201fc204829081bf2b3c06f8aaa85230bfc2a7837308ca22a426b8c7100ee022c653425784ae11ba145c28b035e06f45c8425784ae06bc0de8ab885172d940db8b3284af2abc0db8aa88017002c14a40678016019a06bc00b01ad0916005831e847f002c12241ab801606aa0d2c00b034901960058064844f002c44c420f801612da105c00b1a91080600586f883c3002c54841d980161a3a0e9c00b0aa5058e005816283a31da441c8363107906e6107821b1611067e10d8b18832f0874025415782f631da09cc16f0415010e021823f107104360b587e081e70d9c1b0879e8027004c100819681db1234649830e815f123418e8336815b0edc280811d02d617cc2f785a30bd619441dc813918e60e9c62d80d501e5028601c84150a9d024e13b8c8480f70b0c28f404d8576210a011c10d0221001e20c8221000d002e011838b0015008e2a3815707c10036148875f07bd002e057800d004625144d3800b058a01344c38c8d005a272423a89cc809b002c01180af134e331450184c119662722011c2c5004600b4026800d001602b449a81b302962522026c023001a0b14016892a8047089c4cc80af00460df4005400d801602bc05682c9058a0034049825712a2259c4b5895b064e067c1f2895c801b0134061800b015e27740e8800d00f5013600580af13ba074403681d9001b02b40dc8327009a00d416e817f05920b140f089a913263394047852303a60284301800d01da0a24116896e83a302b44d381b106f901ee03680ad0046002c16482c5064e01ec3dd81d083c30a2c05641d9815a064416582c506e901ee0268035081a109c193807a83171034250414b883601040c585b50c023052057c0af0a0a325a057c1d9001602b4164832f03c20ddc2828c97092e0c8c19880af12ea052c4df4331801602b44c489cf029706bc0a543238646002a0f0c00b065e141464b849703c20c8e4c980af13510786005832f12a202b4164832307fa119419884a9035e083414381e087fb25d466289c48647281c662898881b722e406d40df841a088410b8aa301be2afa0d6c505091211bc0d68323081a030c089845a835b141423780c316a2122401d8b9f035a26e21e0c56119b50eee65c8478813304d454a403f98de01dc03c874e801b0264037800c806300dc018803f14290eae0b5887686f7296c5078a6514ae167452f43299a961d820c0cd13065206020eec48103b908162b68205075626e2093c08f0826049a1bac24903dd001e01e819b0ce2001c2da436b8aca0f020efc06103bd0cbe1768490832b08340ca431f8a560ff217ac41305e90c76219843a86330f3425f42ad86ea11a214cc68b10910a460b3816902d61d2a130c26117920c7c53a4261863a0ca453741f5871613920d6c5910c060cd20c0ca31064628a2099c1330ac2156c4874133919a1564468405d84422fa2025caef030228d402e8b1d077604cc0258b2283032c9402e8b1d082614945918aef008206042b8404b9a1206ec0258b148267017458e83270a790176099805d08b904ce5538b25164604cc51a8aef035a06cc2e48afa835b2c8c24e8aef066206062328b0282672c945918aa715de017e0df84db0b5e15bc19482ac80bb2c0c592846500be017451a849706f62bba02fc05d146a017c58a81bb15dd017e02f804b1645017e02e8a35037e2bba02ecaef0a4a2c8c099805d15f6017c5908497063a06cc207832f0cb616dc61d8aa6826706b45908133030106b60f581ad06d62c720d6c1ad06fa2bba0d6c52516462bbc0d984e915f506065778b1d0a4a)) (q (ReplayFast.packedGroup 6 0x2824516809b1465042e0ad815503520ec2084c17102d61d92018c03115cd02ee0ae822f048a1172010c1e91a41002e15a800b086a30d425181e90ac607943ee8cb90fae107c6a681a70f02042c00d801903820aa415b8443044e02ec195828f04a613642a483d3068200ec07e8883004233aa05dc28f04b9002e00582c1036e002c004818a80170f2400585630a920b5c1f081090175002e25181eb002a353400584d5033503ee116828e8103167c3188677009f07f4306804f0ab60af466680810a9a13742058551084a131432a856f0c0a169c07d8637090608620a2c8ed001e22fc447814511d504160a0824307460412107c8550f8a0144425885f026231ec41f41fd82de133c43b40e983fa03a2102c45706ce1442101c201011624ba100c92f0a96079c686850b1a41070665c80ec8333046c281828882731054528410197d60132067c8fd04fa230a04fc1c1037a06ec50c402984fa040404f802902721e6c1c3811080070664001821d019d077629a84cc82cf09dc02841418672050463a415d986a13ec218842f041d02e610180b90a3a05720a3c415183903ce2b080f2821b01040a3402182ce0432009c021002507660b7844e836f01fc60d418b8aee11720aec28b0465002e20e800a822b0574126818a819f084c10f8ae281730a4405c81bd036d000e02580030422066205cc47b16cd014602881dd00a2076408a405180a22194426836706c21dc442b885d111602e410080cf0a620f3c2a2835f07e20d3a028c84100a2215a0eec1e70ee104560f4886480a307ac1e387c70116218408181eb07ea213463588110ee20d8c08a885d04b21a2c6a9886300a20774124807f10cd0806433884110222194426836110ba215c345886303bb0ce42f985eb18ea0cb404b41d986ce21320a1c7c50f8e111c3df412593620892060c0790ead016e02d843f106102260ec8088801f1fa410287fb06ce0d843a787f502f202e40f387e104820a541e58c290fee15042a2835f06020144007812514f608041c28a2e801f1ff426e82bd040a1fec11b87ff0ab21fe406085010f96003c24085db042a0e7c2f6814303b9090610287fb06ce1d3c3fe83610fea02e411b87ff067217c405686310cee1fe41de8c290a8615141af842d0fee0c0402887db09ba08c41cf825919d908de3f482b10fc208143fd8d21056e0a541e085f10cee1ff411887f6840b07a410281eb0e9e1f840b887fd0f82110c11b84dd0fed08163f481eb0e9e0d8c4d687f483eb14745eb41ed843e087457641e182e205b43f241dd85aa30dc07941d3919a0d9c3c3402f858a30ac51f802f155906ae247848b091a1384671414b8f0210e4253413f8aae11f209ec41f0fad048e0208246807f31bc01f856b0f81047e28a81e081e7157c2ad892281ab12bc069835c80b7353c3b34009801207ac06a81f500b607ac3f48c6f11d622fc17588e481c3016c47187e9052a239c45f879311ca23b4055851a80b7099c1b1805a81ab00241c5813d1aa500261c5813d03ea00246148c790a8a05240a580d5010a0d843fa89031192047c48040d591d61fa447288bf09ba11ac2284009827a03846498351001207d4006814b01e61e4c66188eb0e221fa447288bf10e21a5c2ae84dd06aa0af443b80a9090217c42f686310cee173410a808109560352079c36704cd00261c5813d07260e6c091835903ea0e041c882b301e604fc17e82a1008a1214026827104ae0a44004823281e70e2c09e835901c313e407980e0835315041f0418b83a60a7c113417d87660a3209ec403027a02e425a894f12e5052e07088e8827b014c09e81f500c607ba09ec9ad080503860fa8907119a1fec098890c81ab0d9c2ae8c4d03ba119c02a842b055a0a6c22288a0813b2e045e98b4f186229ca042c05906c2202c46f89230262248202cc80511ae2464098891480770d2c14a403785e23072004c035007600d401b80d5095a00241108c11010a04d4220842702fa2f32004cb4f16a22cac5a5817f001100ee12081ab169900d65518ae500b22c4401d8a27162600d4586804507e22c3c0d4848515e5016601d8a27006a0164586403b96262b9420a803b1622032401a8b0d15fe312409e8591036219945798c1d092e09d201dcb1300be2b9201acb1300760bb424e8b11013a289c01a8ae4813b00ec24e8525162100ee5518b1305da2b9404e8b1301c22c4401d814b05ea119457f414b862e07b458740e19626062c2fe85c305e62bfa01acb13006a2c3404ec86f01c22bfa01acb0d006a01b40a5849703d6092425284a3002a2c4c21a809d064a118417a414b883a2c345518b13029606c46328af281c3012c5728b0d008206640f883350c0617f42c885c3067614741028aa280cb038414e8064858b00ec01a804114150b0e161819709290b0e51e8a63143d00160648415187630cc2da800513690b060f5841f0ae90aee15981e904e10a564158827052a203c16081eb0ec61edc039816d0c1a167c2f8887705750b06415880f1052209c160876306aa1eda160c829052a20ac41384dd101e13b41f5867d0bea0b0414a80250f6d0a5614a882a8583079c40f42bb83d2207a14ac7b704fe203a148cb8717ad06de0db8b34834310ac0d0419b89ca0a3a0a3c0331a2100f601e8643033616cc32785ad0c46088420c80d5095a) (ReplayFast.packedGroup 6 0x46600981ee8227004c3ab410b80261dd2080c0130eed03de009877c81eb004c3a3402b802a00aa078c0130edd03a6009876c81c7004c3b440df80261d2206ec0130ea1036e009878881af004c3ad40cf80261e12066c0130f39030e009876a817b004c3a640b980261e4a05ac0130f5502ce009878c8163004c3d140ab80261e82052c0130e89025600987788127004c3a9408b80261d62044c0130ee501f6009874080db004c3a5406980261e2a033c0130f1d0186009878280af004c3c3404f80261eb2026c0130f21011e00987a4808b004c3aa401580260052012c12b0675004e0f38045008e30a42a18d050026021c1d984b503be0fdc0f5804d004a007a026c045096a02cc5f58067069a01341a24047808a011c01283c700cd011e02281eb17d612d405983c7003e0ef419f8118804b009400981e7008a12d468280470a160a341478057016a02cc1c9838105f603a4015404d878e011425a83c30702042a012c01304b201342b0804f093a003c01288eb0be219dc66688e4809f013400988eb04b2003c01285f10cee05bc02781951a69013e0f5846a809b079c45f4049812a2b1200bcb4904422f1a009c1e303ce005c0a68191030a05e402281eb17d612d402380a501b601b4130801f0026013441c882d01be013c40640138092078c00b8179008a011c06d814d03ce2fac036826100d20d2403e8013044a0512009c04903c6005c0bc8045008e079c0348349096a077c21e81a5016601840c2804f05720d3c00982128093078c00b8179008a011c25a81df07ee0fb468281a5049e10f40598061038e08a40a0804880db07ac27880d106c209bc2104069802e01140f18179008e036c0f3814d00d209c413083c718f20ef41e583c480d3005c0f18045096a077c0bc8047034a0fdc1f68d05049e07ec21e80610166071c11480490632002200bc045002e079c0348d051896195c2a183b2802f1414044806d008a12d405980b5014a011c6828beb18f202240bc80c318960f1c0bb83110a860a4c130825501ba1b4c083838105f203dc00b8084811301140f5845d149d020652780bb010229e40448a4a810334a409640018192000203fc36311a901be022808a8083010428e8208809f01140b0401f809e23fc1e4804f11fe1594614879911fa01fc41280e31186013c27883ab0be219dc318859f0bda1fbc0b5801f11f6047467382bd11ee040c2a6845503fa18341738ccd04a201bc05583d6809f038c02788c280ff0d6c03f8799008a0584474407f91fa038c46187ef09e20f4447f871d0e4223dc014c16f010221da00fc8e911ee00a447f815700fe1fbc08188c311fa13c4673854d03b2008c26185f101d6335400f40298126038c46180290fdd024e04988f7077a0f4447f84e511fa155c3f7816d0e3a1c8446184f1181e020617585f10bea01cc04040938f32079c461804f18f223fa027c7ef0052013c1598896809f1fbc2ad83d50be219dc47b809311f900a641280b103fe0b3428b832102de156c16a85ed0bc217c433b80bd0c62167c2fa871d0e420ef447b88fd019e0bac027845511e601cc1b88029192a03c448b88bc816305bc2ad82d50be617ac41280b111f631d4196809711d102c60b7855b05aa23a405c88f101621e6406488fd05d623da058c3bf074217b42e685f30c2a17c431880c3008a12d41ed836f014a042c43a88fd0c2e0dc424381db0162181430788f3025e0c341a940b98172145c166868b064102e61a8816f0ab60b542f985eb104a0da4345861711f6183c63a8297020902365098aab156a30c45664085907220344278265109101b602281eb020101a60f38d20808b07ac28280690a961a6462e804500da08042858d2105c608dc0c18389041e035c63c81f310b101b604288430d3213c403681eb010a02340c8846b11d6003c45f855f02de03d2046c54b0d3213c402281ac810b142c022c00904820d1c066804502b2152c2e4869903c614140f583e10aaa150c12a8657010a041c05c81490f7e1fbc3f887c90fb21fac089808c829301b45b040b98086064c5c14085801203340228241068e0f842a183f1044e052434c81590b92152c12a865718f201a428281eb010a07cc05c820e83e707cc10881f517a9090604b800880d301a411986991a4108de0a681ac84670e441c6406987220e340f18069077607ac235854b0a0a0e445e181ad06fa2d42034c6990722152c261850503d6142c0268069001e23a447584cb117d089e066854511c1089600781eb076a23a42728349117e23b40b7851d11d6249c421420984120bda101c3bf1915075e0f282a281c7075c07188ff02ae23a2071c8fb01c60abc41240e391fa038c155889681c7038c3f741d782f615a412d41af815202ac439414185f6002209cc7610f0a1e740a08796826f106409c4089835e2952022c0450111019e25a813702f2341402380670012080a09bc1e703d60fbc14081198012075a08bc137022e046461341d783d6117411281d700d3080c12f8263040601a40f581ad00990896101802d02f2011c6828066843f0fe421a83a48123083454c8a19151e0244523421385f600aa108c447089601420d4c5bb1871069e1168c048337023c6408b0683170e3c01a409f813e0c520b8c86f050904b6693812c81830304107415d8efe21bc525415b943e))) (q (q (ReplayFast.packedGroup 6 0x140c08d82bf016608f411d814f0bcd02ce28182bf043202cc2f48239122d02ce0b48198812b0cac05980f7012a040463d80f5026203ea04ac09501670d9c44780b318f603ea059c32b0ac20af41b380290fa2223c059810d005e342c34585f10bda225433b8501018e126c10a84dd1125031e1958ccd112503160af81df04a902e622680b8805306dc1e88295056a30940b2817b001e002c07e802d0be2031401488e506ce02aa016c87719de00b2062c1030b3e19dc08880ef0056223c118832a817f2c1c15580be80bb017458c40c1882e05cc28e8452817f075403d402f8fe600bc05f802f0556226c139884e805f00bc63d88ec805f00bc066816d003e231c2b084d111f102fe0d1884e8173084405340118022030200fc011003d02ce00881608163004408440af80220562054c01102ad029e008820e813b0044091409b8022078204cc01101e5025e008813280870044021409180220512046c0110259021600880d08107004407c407f8022117203dc011023101ae008811280b300444044053802202ca027c01111b90126008891e807700443f240338022236a016c011121900ae008889c8053004448340218022237a00dc0c70241006605480a7153900560cb81ed16d1004e266853303b900462b3801500221a040098053078e354a009c50b0029004600a8c7b002201bc00c8015036e142c1e38013027a0d0c44f801b00b210c40a9836300420134098804e80270054635800d002201bc00c8443036e142c1e3813d0686227c21881530042155c0148013029a023403680db060601a2014c2591a35004e43b85f10cee13dc26e8029002620041b18092805303c41b1885a802701e4009402180a2020c024807f04f2004e0be80368023005463d84f10032073c037801518d606dc2b3850b078e025c010813d06860e0417d889f091610c40a8815302aa01ac0088129192a00ac05f80e7006e00d410f8149041a00cc064813501390046218832d09e201bc6a68345023e004c00884b9066606bc01b8107019200b40424019802a31ac0db8567097a0ebc2538c7b0a160f1c04b806f04160e0417c889f065a00a403d81530032080c0a5839d03ee195c13080370026041c06280c9036a0212016c073080100a600a84bd0ace0d1c2638cc7113d006e402836301ad00560f4803f0132002c00d828f005a003c12c8497056a00541b187150e2223ac476802911c9005601d8015012203a204cc03b013226b4428409983d200fc00d828f041a00b401d89ad0131024604880b1089a02e204cc03b002a238c481844d15322864547809b148d00ee010800903d200ec0aa889f002a02bc1de86fb184a038201dc015030e006c01f828f041a056c05d82ef0df600ec04c83bd0792038204cc20d030e2fe401f801b092e026406c82230a220dea05fc28d06ae0a3a00dc015030e04fc05f8124802b061c00a810b09d20454076801a822b26b400d408781c601e40364015803626b40f4800f001605bc00d803f03ca070405d844304b2061c246828d1a9a0a3c11a820d034e088c1678bf9010e17c426c8431002a170408a8343080e07240c785ad02ba21bc6218a290616144a043c08707660b8459b411580a233ac005401b8ace07a409c801b08da129c11f81ab0766054c1de889e8037079408a801b044604e42b3822d03d200b45fc822f041a110c0048d4d067a0d0400c814b077a227c0a9800b001e00fc1d98d2d09b211440b84139810e04560c38115027204fe0c3810a8273075c092c1e9007e002c007803704f2330c428836301d1006e09281870272002400d8248827304940c38115827206ac085401b8176128c0f281e90ace04fc273878106d6006c15c811507b904fe0928187057600fc01b41398ace129a092c1e9051d028606788c7118a230429b87de811b01fc03b836311a6016409f87e280ff01fc033408390060d8c045404980f201dc0454041978634245a84033808202ec5678aab006e00cc5668415083e00241c980350442020c0c685ad0b62183c2e18abd028e0c1c24b851d18ca2b24046834706ca0122041caab01762b3c1c98035044200dc01982a704ea125c2888abc808302ec5678aab159a2b0c55e80410612062c564405780de00da01cc221006900de5098a77147a105452c812514e600e402b8035026a028401b8083093a29e405d8a7480af015c1c98a6c824b015c536839700ae29b41cc8a1300ae29b453b8a3d0586026c53883470011015e53b82ed00ae125c22e849d14e9015e5098a6d0a1e2962005c00f117e233c02b88cb06c6232441d844d06aa0c4c4668557135a002c468410b8012092207dc10b01f62202085c10b0f9e220403a83631106221463581b70d1626b4409888d110e14941db8271051e0f1c53940c180ee0302091c1250285043616684f081f7042c1b388888093012455e402183d203ec010402f909e01cc06640218a4a0e4c05d8497071e0d3c01f8021005e29dc53c8a6d027229ca018c123021a00c209cc51d07c5004e009813882c3004c2c5410980260422060c0130181016e009805a82b3004c0e94157802615ca070c01301c1053600981d0801b004c006414980260ca20a2c013058d00fe009803e8283004c458412f8026081a096c01307f5005600a83ac8257004c67c411d802633d207cc01301f1) (ReplayFast.packedGroup 6 0x8bc15a8bf9026e063c2d68c070026018c0ea806f002a09ac0518b0705c900560ea8b31000e324c04640138152018c116822f026e0b5c12c80a9002601bc5fc820d026e063c2d685b90042010c2f886770b82004400f81d5004201bc649808d0072112401f80c703422a1a009c06f045a2fe4106818f0b6a163c2d68c4305ae0964008802f0022007c01080430be6168c2f88677041a0004649808d037e00e4048806b018e13d40b5851d098a0e2c08b85c7177100160058233005600040378ca7128206fc01140038002000c05d8048800300041c88001002a00640158393003601bc03f80050442004c011400580fe00140114015803200ac005807f00de0b0c00a8197006a0884567805f17ad007603781bd037629846238a98803301fc1068223001f0aac03d81d5001e015c011801780de027c0df8bd5188e2e7a007c2ab005900160378004800f01bc00781bf0075001600e81bf0a41000600082290015000600082d7196a0012000c001000a02ec11584bb08be00ac0ce84c300de001c040801705b20b6c032824b049a058c27d80c4802f01bc04f802104da00dc0df8bd5024e2e7a003c001002e3422000c005045600ac05d80170002001c0cf8040802f001405d822b005601bc231821b0301001603f8019000a005c111802b00de006c0128027037e00a2013cd09002d00960378437004a342200cc005002e088c015807f003230fc1928026805300741108012804f01bc21b837d004b004c0d98cc51441006e16b82230b95005e00282d7044600ac00b807f00ba009c2e58b8d04422bd200cc06f0635005e0378a2904422a0a002c06f000a0b0c0cb8035002a088400b8acf024e2e82007ca1515022c1c52d4005800a00ac1f384ff0b5a16d46038601066a003c0dd8ac3178a02fc5cd400f80de285454080bf14b5001e0378032800b003c4dd806f001e001c5148aa5000a2c6a003c00f003e01bc01883e703e2006400d800515b22b0c087800680372b5c0e58ba680330f9c0c685b30bbe16d42c785ad180e01bc01b893b142a2a045418a5b093e126401284570f5e21a400c851902d2245c1d480b30bc60a0c2758216801f03fc0f8803d0096006c01e804b0a1601bc01883e7031a16d42c7802b03e200a427282a5056602bc04b829502d60b542f685e1001e011c0878ac2807b07c4037803d1452006e00d8b1a807b00ac285806f00620f9c0c685b50b1e07c4022804d00520a9415582b3015e025c14a816b05aa17b42f0804706fe00f2023c0c91892011c0fc8060807b2b4c01e8ad8809b01bc0188a15040a296a022cbc515ae2a04064810f0089012e0378a1514522a0c0e68a7c803701bc018804b154a006c5804001803e01bc24e8bc516362b5c0008a80809306e4249403b97ce00ec56a4043859e0c14058402d802213c2011c023002231ec42140238086008c053836700520acc0954023814e0d9c42180a706ce20340538367005200bc02880230042029c68585f10cee0d9c13e8561005a3334423402d814e008c010816f00a20d9c68585f30bd61274010808d020a0a62011c045014e0d9c3df401d95d62bdc0d88a30803710640c785b10b8616d42c785ad180e009422b87af10d2329400d400d88920502005c38f00520e4c01580eb09ca008c1a7800b001e025c07e800d005a007402485f080470e4c1a7817507c2155427280eb0016003c07e816f005a008c2f881030093167c4728cfd0155010e00880c2807f09ec0c44011802200fc0218051055600840248067007d0126022813101e100fe00882ab007e0144010804d0052026413c816f05a617c42cf84ef016a0d9c024404d808a0d9c02c403f80220834037807f01722a64523803f00f6075469b403f80de00fc16b8036807f004401f82cd010a0d9c097403f85560082008c06f00a600446028036802300ac014801100860844028803f0042013403a8071011100fe0bd8569188200fa029c02b00de01fc02d809d008a014c033c3670021014e523821d04362a6c1ca8a30809f0aac015404380ee01e402240118022029a019c45909e50086010806d0066033c03987de806701b403b8086804300cc462802106ce019a019c06f008601fc027806d04fe00dc523828f041a21bc019404f80421f7c026c367008900ce03780328077311c5d24033805201b4019800b004201b4225803b078e01fc549403b80da008422583b5007615641b3804500fe01a4033812f14fe0db41c88301018100ee010802906ce0132019c0430141008601d8053013601b400f80770052008402780850086155c23e803280db038c0538367107101ae2ae82d10be219dc05b83ea8073324c0414015802a2d4c01c8bd880b700ac2118166808b003c0358c7b00da158402d807d012601140458095023a336c05680cc812b31ec04a82b501ad0256045806d00b6024c022807d015a0ce2049c05b0052035c04a802b077a024c272806d001a047404584c901c902561558095054a037a04ac02901ae016c03e80bd00da0ce403580a50902025404540cd8052035a05ec06b017a0d840078c6901b902562f6806b0ab20a1c26e809280b70fcc01480d7056600ac035806d0116047426483050be219dc1f480bc8057025402d80fb09ca0f1c015405b812a029c26982cd051e016c02b40c789be09a422483ea8167)) (q (ReplayFast.packedGroup 3 0x18c2e280050352000a003c001003e070c00681c4800700042088b651676023c001400580022fe450581c3149228ec50f8a39148205fc02a80d305be066a001c001038a2d9c5a28aeb167603545af4001804600040028013041a000a002c07f0002003c015400180fe00040118005005608b4117806f17f204dc0c785ad180e0b5c03d81d510de001a002c00500110006106800b00fe0b5c0118cb50001000e001802a800300040378941037e04ea002c015041a0014155807b03aa008c03f806f013e007400b8036802b00ac00280230026000e0058002802701bc0de81bf006d001603f80a900de001410682b3045a) (ReplayFast.packedGroup 2 0xc0038011000a0002003c02300060044000804f0809000600f807f0046015c0068000800701fc0014005841a032a000c00116a1000e16b842908ee0b5c011802b04b20acc01080430be217041168bf9045e088c03d81d500220a3411a800703222fdc1748473160e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17407 : (runProg 6 (evenMask 217) (s17407,get4 s17407 0) p17407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h84 h86 h88 h94 h106 h108 h112
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s17407 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5030 u76 76) u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1273,(R Z6703 u118 118),Z1273,Z1273⟩,(R u113 Z2536 113),Z3639⟩,⟨⟨Z167,(R Z5532 u100 100),Z167,Z167⟩,⟨Z1415,(R Z6846 u118 118),Z1415,Z1415⟩,(R u63 Z2815 63),Z3868⟩,⟨⟨(R u15 Z518 15),(R (R Z5790 u38 38) u107 107),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1765,(R Z7072 u85 85),Z1765,Z1765⟩,(R u63 Z3127 63),(R Z4514 u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6135,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z7339,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3352,(R Z4824 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5148 u38 38) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1308,Z6732,Z1308,Z1308⟩,(R (R Z2593 u82 82) u118 118),Z3696⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z5563,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1499 u85 85),(R Z6885 u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R Z2881 u24 24),(R Z3982 u84 84)⟩,⟨⟨(R u79 Z645 79),(R Z5861 u107 107),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1828,Z7144,Z1828,Z1828⟩,(R Z3200 u30 30),(R Z4579 u100 100)⟩,⟨⟨Z943,(R Z6199 u82 82),Z943,Z943⟩,⟨Z2295,(R Z7433 u85 85),Z2295,Z2295⟩,Z3437,(R (R Z4870 u38 38) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5266 u84 84) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1361,(R Z6755 u82 82),Z1361,Z1361⟩,Z2645,Z3756⟩,⟨⟨(R u79 Z346 79),(R (R Z5711 u100 100) u107 107),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6970 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2958 113),(R Z4123 u84 84)⟩,⟨⟨(R u15 Z726 15),Z6013,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1920,(R Z7217 u82 82),Z1920,Z1920⟩,(R u127 Z3248 127),(R Z4733 u76 76)⟩,⟨⟨Z990,(R Z6310 u85 85),Z990,Z990⟩,⟨(R u112 Z2377 112),Z7643,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3510,(R (R (R Z4928 u38 38) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5301 u84 84) u107 107) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1399,(R Z6790 u85 85),Z1399,Z1399⟩,Z2700,Z3813⟩,⟨⟨(R u65 Z447 65),(R Z5752 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7038 u82 82) u85 85),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 Z3030 63),(R Z4251 u84 84)⟩,⟨⟨(R u79 Z754 79),(R Z6063 u70 70),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z2036 40),(R Z7264 u82 82),(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R u63 Z3273 63),(R Z4758 u100 100)⟩,⟨⟨(R Z1181 u85 85),(R Z6562 u118 118),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z7745,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,Z3589,(R (R Z5003 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5054 u76 76) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1286,(R Z6713 u70 70),Z1286,Z1286⟩,(R u49 Z2542 49),Z3647⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z5539,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z6854 u118 118),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,(R u127 Z2834 127),Z3876⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5805 u38 38) u107 107) u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1787,Z7104,Z1787,Z1787⟩,(R u127 Z3152 127),Z4542⟩,⟨⟨(R Z885 u22 22),(R Z6162 u118 118),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u106 Z2170 106),Z7359,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3372,Z4851⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5162 u38 38),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1320 94),Z6738,(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R u49 Z2609 49),Z3703⟩,⟨⟨(R u15 Z308 15),(R Z5584 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z6901 u70 70) u82 82),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,Z2912,(R Z4014 u38 38)⟩,⟨⟨(R u79 Z659 79),Z5915,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u40 Z1837 40),(R Z7175 u82 82),(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z3215,(R (R Z4600 u38 38) u107 107)⟩,⟨⟨(R Z966 u84 84),(R (R Z6226 u82 82) u118 118),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2319,(R Z7458 u85 85),Z2319,Z2319⟩,Z3464,(R Z4889 u107 107)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z5272 u84 84) u100 100),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1375,(R (R Z6762 u82 82) u118 118),Z1375,Z1375⟩,Z2665,Z3769⟩,⟨⟨(R u40 Z366 40),(R Z5717 u38 38),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6978 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2978,(R Z4198 u84 84)⟩,⟨⟨(R u15 Z734 15),(R Z6022 u118 118),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z7228 u82 82),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u127 Z3253 127),(R Z4739 u76 76)⟩,⟨⟨(R Z996 u24 24),Z6438,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z7657,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3524,(R (R Z4956 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5418,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1403,Z6815,Z1403,Z1403⟩,(R u49 Z2719 49),Z3830⟩,⟨⟨Z455,(R (R Z5758 u38 38) u100 100),Z455,Z455⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7044 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z3062 127),Z4326⟩,⟨⟨(R u15 Z760 15),(R (R Z6095 u70 70) u118 118),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u40 (R Z2051 u38 38) 40) u48 48),(R (R Z7292 u82 82) u118 118),(R (R u40 (R Z2051 u38 38) 40) u48 48),(R (R u40 (R Z2051 u38 38) 40) u48 48)⟩,(R u127 (R u112 Z3300 112) 127),(R Z4773 u84 84)⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),Z6579,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u49 Z2521 49),Z7767,(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3596,(R (R (R Z5012 u38 38) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5071 u84 84) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1291,(R Z6718 u70 70),Z1291,Z1291⟩,(R u49 Z2546 49),Z3665⟩,⟨⟨(R u1 Z201 1),(R Z5543 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1447,Z6862,Z1447,Z1447⟩,(R u127 Z2846 127),Z3881⟩,⟨⟨(R Z588 u44 44),(R Z5823 u107 107),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1813 u100 100) u107 107),Z7115,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u127 Z3164 127),(R (R Z4553 u38 38) u100 100)⟩,⟨⟨Z917,(R Z6171 u82 82),Z917,Z917⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z7395 u118 118),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,Z3380,Z4858⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5225 u84 84) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u94 Z1333 94),Z6745,(R u94 Z1333 94),(R u94 Z1333 94)⟩,(R u113 Z2622 113),Z3719⟩,⟨⟨(R u15 Z320 15),(R Z5606 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,(R u49 Z2926 49),(R (R Z4054 u76 76) u84 84)⟩,⟨⟨Z676,Z5959,Z676,Z676⟩,⟨(R Z1893 u38 38),(R Z7185 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u63 Z3233 63),(R (R Z4616 u38 38) u124 124)⟩,⟨⟨Z973,Z6242,Z973,Z973⟩,⟨(R Z2344 u111 111),Z7577,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3491,(R Z4907 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5277 u38 38) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1389,Z6776,Z1389,Z1389⟩,Z2670,Z3787⟩,⟨⟨Z406,(R Z5724 u38 38),Z406,Z406⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z6992 u70 70),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,(R Z2989 u42 42),(R Z4211 u84 84)⟩,⟨⟨(R u79 Z742 79),(R Z6030 u70 70),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1977,(R Z7235 u82 82),Z1977,Z1977⟩,(R u127 Z3261 127),(R Z4743 u76 76)⟩,⟨⟨(R Z1046 u22 22),Z6490,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u112 Z2390 112),Z7682,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3542,(R (R Z4969 u76 76) u100 100)⟩⟩,⟨⟨⟨Z147,(R (R Z5464 u38 38) u100 100),Z147,Z147⟩,⟨Z1407,Z6821,Z1407,Z1407⟩,Z2764,Z3849⟩,⟨⟨Z480,(R Z5765 u100 100),Z480,Z480⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z7053 u85 85),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z3093,(R Z4362 u124 124)⟩,⟨⟨(R u15 Z766 15),(R Z6103 u82 82),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2083,(R Z7304 u85 85),Z2083,Z2083⟩,Z3321,(R (R Z4782 u84 84) u124 124)⟩,⟨⟨Z1235,(R Z6623 u118 118),Z1235,Z1235⟩,⟨(R u113 Z2527 113),Z7795,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3616,(R (R (R Z5019 u76 76) u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5112,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1298,(R Z6728 u70 70),Z1298,Z1298⟩,(R u49 Z2550 49),Z3690⟩,⟨⟨Z249,(R (R Z5549 u100 100) u124 124),Z249,Z249⟩,⟨(R Z1470 u30 30),(R Z6881 u118 118),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u40 Z2862 40),Z3886⟩,⟨⟨(R u15 Z620 15),(R Z5837 u124 124),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1821,Z7134,Z1821,Z1821⟩,Z3182,(R Z4558 u100 100)⟩,⟨⟨Z934,(R Z6186 u82 82),Z934,Z934⟩,⟨(R u106 Z2180 106),(R Z7422 u85 85),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3417,(R Z4865 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5258 u84 84) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1344,(R (R Z6749 u82 82) u85 85),Z1344,Z1344⟩,(R u113 Z2633 113),Z3743⟩,⟨⟨(R u79 Z335 79),Z5662,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 Z1549 94),(R Z6929 u70 70),(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u113 Z2943 113),(R (R Z4088 u38 38) u76 76)⟩,⟨⟨(R Z695 u30 30),Z5982,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1901,(R (R Z7190 u82 82) u85 85),Z1901,Z1901⟩,(R u63 Z3241 63),(R Z4682 u107 107)⟩,⟨⟨Z980,Z6278,Z980,Z980⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),Z7627,(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,Z3498,(R (R Z4923 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5284 u38 38) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1394,(R Z6781 u85 85),Z1394,Z1394⟩,(R (R Z2696 u84 84) u100 100),Z3799⟩,⟨⟨(R u1 Z424 1),(R Z5738 u107 107),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z7000 u70 70),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,Z3018,(R (R Z4230 u84 84) u107 107)⟩,⟨⟨(R u79 Z747 79),(R Z6038 u70 70),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z7254 u82 82),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u63 Z3266 63),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨Z1142,Z6547,Z1142,Z1142⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7687 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3572,(R (R Z4981 u76 76) u100 100)⟩⟩,⟨⟨⟨Z161,Z5510,Z161,Z161⟩,⟨Z1411,Z6828,Z1411,Z1411⟩,(R (R Z2777 u22 22) u38 38),Z3861⟩,⟨⟨(R u106 Z503 106),(R (R Z5778 u100 100) u107 107),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u106 Z1755 106),(R Z7066 u118 118),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R Z3097 u44 44),(R Z4414 u124 124)⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z6119,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z2107 u42 42),Z7331,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3327,(R Z4817 u38 38)⟩,⟨⟨Z1260,Z6671,Z1260,Z1260⟩,(R u113 Z2531 113),Z3632,(R (R Z5024 u38 38) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5034 u76 76) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1282,Z6706,Z1282,Z1282⟩,(R u113 Z2538 113),Z3641⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z5533 u38 38),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1416,Z6847,Z1416,Z1416⟩,(R u63 Z2820 63),Z3873⟩,⟨⟨(R u15 Z519 15),(R (R Z5794 u38 38) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1770,(R Z7081 u85 85),Z1770,Z1770⟩,(R u63 Z3128 63),(R Z4520 u38 38)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6147,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z7340,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,Z3357,(R Z4840 u38 38)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5149 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u94 Z1315 94),(R Z6733 u85 85),(R u94 Z1315 94),(R u94 Z1315 94)⟩,Z2594,Z3697⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z5564 u124 124),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z6889 u70 70),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,(R u88 Z2892 88),Z3990⟩,⟨⟨(R u79 Z646 79),(R Z5872 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u40 Z1830 40),Z7171,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R Z3201 u30 30),(R (R Z4582 u100 100) u124 124)⟩,⟨⟨Z961,(R Z6211 u82 82),Z961,Z961⟩,⟨Z2300,(R Z7444 u85 85),Z2300,Z2300⟩,Z3456,(R (R Z4874 u38 38) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5268 u38 38) u84 84) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1364,(R Z6756 u82 82),Z1364,Z1364⟩,Z2647,Z3763⟩,⟨⟨Z353,(R Z5714 u100 100),Z353,Z353⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6972 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2965,Z4130⟩,⟨⟨(R u15 Z727 15),Z6015,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1922,(R Z7218 u82 82),Z1922,Z1922⟩,(R u127 Z3249 127),(R (R Z4734 u76 76) u84 84)⟩,⟨⟨(R Z991 u24 24),(R Z6311 u85 85),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u106 Z2379 106),Z7649,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3517,(R (R Z4929 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5305 u84 84) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1400,(R (R Z6791 u85 85) u118 118),Z1400,Z1400⟩,(R u49 Z2706 49),Z3816⟩,⟨⟨(R u65 Z449 65),(R (R Z5753 u38 38) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7040 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z3035 63),Z4314⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z6078 u70 70),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u40 Z2037 40),(R Z7287 u82 82),(R u40 Z2037 40),(R u40 Z2037 40)⟩,(R u127 Z3292 127),(R Z4759 u38 38)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z6563 u118 118),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u49 Z2510 49),Z7756,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3591,(R Z5004 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5055 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1287,(R (R Z6714 u70 70) u82 82),Z1287,Z1287⟩,(R u49 Z2543 49),Z3649⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z5540 u124 124),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z6855,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,(R u127 Z2837 127),Z3878⟩,⟨⟨(R u79 Z555 79),(R (R Z5806 u38 38) u107 107),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1788,Z7106,Z1788,Z1788⟩,(R u127 Z3153 127),(R Z4546 u124 124)⟩,⟨⟨(R Z887 u22 22),(R Z6163 u118 118),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z7360 u118 118),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,Z3375,(R Z4853 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5163 u38 38) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u94 Z1321 94),Z6739,(R u94 Z1321 94),(R u94 Z1321 94)⟩,(R u49 Z2610 49),Z3704⟩,⟨⟨(R u15 Z309 15),(R Z5586 u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z6905 u70 70) u82 82),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,(R u49 Z2917 49),(R Z4016 u38 38)⟩,⟨⟨(R u79 Z660 79),(R Z5954 u70 70),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1842 u44 44),(R Z7176 u82 82),(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R u94 Z3216 94),(R Z4602 u38 38)⟩,⟨⟨(R Z967 u84 84),(R (R Z6227 u82 82) u118 118),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2329,Z7569,Z2329,Z2329⟩,Z3465,(R (R Z4892 u107 107) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z5274 u84 84) u100 100),Z88,Z88⟩,⟨Z1381,(R Z6763 u82 82),Z1381,Z1381⟩,Z2666,Z3771⟩,⟨⟨(R u88 Z385 88),(R (R Z5719 u38 38) u107 107),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6979 u70 70),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2980,(R Z4202 u84 84)⟩,⟨⟨(R u15 Z737 15),(R Z6023 u118 118),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z7230 u82 82),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,(R u127 Z3254 127),(R Z4740 u76 76)⟩,⟨⟨Z1037,Z6454,Z1037,Z1037⟩,⟨(R u112 (R u106 Z2387 106) 112),Z7659,(R u112 (R u106 Z2387 106) 112),(R u112 (R u106 Z2387 106) 112)⟩,Z3525,(R (R Z4957 u38 38) u76 76)⟩⟩,⟨⟨⟨Z139,(R Z5421 u100 100),Z139,Z139⟩,⟨Z1404,Z6817,Z1404,Z1404⟩,(R u113 Z2738 113),Z3832⟩,⟨⟨Z459,(R (R (R Z5759 u38 38) u100 100) u124 124),Z459,Z459⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7050 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3075,(R Z4330 u100 100)⟩,⟨⟨(R u15 Z761 15),(R Z6098 u70 70),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u40 (R Z2052 u38 38) 40) u48 48),(R Z7294 u85 85),(R (R u40 (R Z2052 u38 38) 40) u48 48),(R (R u40 (R Z2052 u38 38) 40) u48 48)⟩,Z3317,(R (R Z4774 u84 84) u100 100)⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z6587,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u49 Z2524 49),(R Z7768 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613,(R (R (R Z5015 u76 76) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5104,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1292,(R Z6719 u70 70),Z1292,Z1292⟩,(R u49 Z2547 49),Z3666⟩,⟨⟨(R u1 Z207 1),(R (R Z5545 u100 100) u107 107),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1464,Z6878,Z1464,Z1464⟩,(R u127 Z2849 127),Z3882⟩,⟨⟨(R Z589 u44 44),(R (R Z5826 u107 107) u124 124),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1814 u100 100),(R Z7116 u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z3166 127),(R (R Z4554 u38 38) u100 100)⟩,⟨⟨Z922,(R (R Z6174 u82 82) u85 85),Z922,Z922⟩,⟨(R u108 (R u106 Z2177 106) 108),Z7396,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3408,(R (R Z4859 u38 38) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5233 u84 84) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1338 u82 82),(R Z6746 u118 118),(R Z1338 u82 82),(R Z1338 u82 82)⟩,(R u113 Z2623 113),Z3722⟩,⟨⟨(R u79 Z328 79),Z5607,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z6919 u70 70),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,(R u49 Z2927 49),(R Z4062 u76 76)⟩,⟨⟨Z682,(R Z5961 u82 82),Z682,Z682⟩,⟨(R Z1894 u38 38),(R (R Z7186 u82 82) u118 118),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z3235 63),(R Z4620 u38 38)⟩,⟨⟨Z974,Z6246,Z974,Z974⟩,⟨(R Z2345 u111 111),Z7594,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3493,(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5279 u38 38) u84 84) u107 107),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1390,(R Z6777 u118 118),Z1390,Z1390⟩,Z2671,Z3791⟩,⟨⟨(R u1 Z414 1),(R Z5726 u107 107),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1629 u30 30),(R Z6995 u70 70),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R Z2990 u42 42),(R (R Z4214 u84 84) u100 100)⟩,⟨⟨(R u79 Z743 79),(R Z6031 u70 70),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2003,(R (R Z7236 u82 82) u118 118),Z2003,Z2003⟩,(R u127 (R Z3263 u111 111) 127),(R (R Z4745 u76 76) u107 107)⟩,⟨⟨(R Z1048 u22 22),Z6535,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2391 106),(R Z7683 u118 118),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3553,(R (R Z4970 u38 38) u76 76)⟩⟩,⟨⟨⟨Z158,(R Z5465 u100 100),Z158,Z158⟩,⟨Z1408,Z6825,Z1408,Z1408⟩,(R Z2774 u38 38),Z3854⟩,⟨⟨(R Z483 u42 42),(R (R Z5766 u100 100) u124 124),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1735 u38 38),Z7056,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R Z3094 u44 44),Z4366⟩,⟨⟨(R u79 Z786 79),Z6106,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2095,(R Z7306 u85 85),Z2095,Z2095⟩,Z3322,(R Z4783 u84 84)⟩,⟨⟨Z1236,Z6659,Z1236,Z1236⟩,⟨(R u113 Z2528 113),Z7812,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3618,(R (R Z5020 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5113 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1302,(R (R Z6729 u70 70) u118 118),Z1302,Z1302⟩,(R u49 Z2551 49),Z3691⟩,⟨⟨(R Z268 u22 22),(R Z5550 u100 100),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1471 u30 30),Z6882,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u40 Z2865 40),(R Z3974 u76 76)⟩,⟨⟨(R u15 Z621 15),(R Z5854 u107 107),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1822,(R Z7135 u118 118),Z1822,Z1822⟩,Z3188,(R (R Z4566 u100 100) u107 107)⟩,⟨⟨Z936,(R Z6187 u82 82),Z936,Z936⟩,⟨(R u106 Z2187 106),(R Z7424 u85 85),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3418,(R (R Z4866 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5259 u38 38) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1345,(R Z6751 u82 82),Z1345,Z1345⟩,(R u113 Z2634 113),Z3745⟩,⟨⟨(R u79 Z340 79),(R Z5667 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1553,(R Z6931 u70 70),Z1553,Z1553⟩,(R u113 Z2947 113),(R Z4110 u76 76)⟩,⟨⟨(R Z696 u30 30),Z5989,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1906,(R (R Z7199 u82 82) u85 85),Z1906,Z1906⟩,(R u63 Z3242 63),(R (R Z4686 u107 107) u124 124)⟩,⟨⟨Z984,(R Z6286 u118 118),Z984,Z984⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),Z7629,(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,Z3500,(R (R Z4924 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5286 u84 84) u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1395,(R Z6783 u85 85),Z1395,Z1395⟩,(R (R (R Z2697 u84 84) u100 100) u124 124),Z3800⟩,⟨⟨(R u1 Z426 1),(R Z5740 u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z7006 u70 70),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,(R u63 Z3023 63),(R Z4234 u84 84)⟩,⟨⟨(R u79 Z748 79),(R Z6050 u70 70),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7255 u82 82) u118 118),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u63 Z3268 63),(R Z4750 u76 76)⟩,⟨⟨(R Z1153 u24 24),Z6555,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7738,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3575,(R (R Z4982 u38 38) u76 76)⟩⟩,⟨⟨⟨Z164,(R Z5511 u100 100),Z164,Z164⟩,⟨Z1412,Z6839,Z1412,Z1412⟩,(R (R Z2778 u22 22) u38 38),Z3863⟩,⟨⟨(R u106 Z504 106),(R Z5780 u100 100),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u106 Z1756 106),Z7067,(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z3124,(R Z4416 u124 124)⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z6122,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z2108 u42 42),Z7333,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3328,Z4818⟩,⟨⟨Z1262,Z6691,Z1262,Z1262⟩,(R u113 Z2532 113),Z3633,(R (R Z5026 u38 38) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5035 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1283,Z6707,Z1283,Z1283⟩,(R u113 Z2540 113),Z3642⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z5534,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6852,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R u63 Z2824 63),Z3874⟩,⟨⟨(R u15 Z530 15),(R (R Z5802 u38 38) u107 107),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1785,Z7095,Z1785,Z1785⟩,(R u63 Z3140 63),Z4522⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6155,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7341 u118 118),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3359,(R Z4849 u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5154 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1317,Z6735,Z1317,Z1317⟩,(R u49 Z2597 49),Z3699⟩,⟨⟨Z300,(R (R Z5575 u107 107) u124 124),Z300,Z300⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z6891 u70 70),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,(R u88 Z2903 88),Z4006⟩,⟨⟨(R u79 Z648 79),(R Z5879 u70 70),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u40 Z1831 40),(R Z7172 u118 118),(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z3209,(R (R Z4584 u100 100) u124 124)⟩,⟨⟨(R Z964 u84 84),(R Z6219 u82 82),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2312,(R Z7450 u85 85),Z2312,Z2312⟩,Z3458,(R Z4875 u38 38)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5269 u84 84) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1366,(R Z6760 u82 82),Z1366,Z1366⟩,Z2658,Z3765⟩,⟨⟨(R u40 Z360 40),(R (R Z5715 u100 100) u124 124),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6974 u70 70),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2966,(R Z4182 u124 124)⟩,⟨⟨(R u15 Z730 15),Z6018,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1923,(R Z7224 u82 82),Z1923,Z1923⟩,(R u127 Z3250 127),(R Z4736 u76 76)⟩,⟨⟨(R Z992 u24 24),(R Z6346 u85 85),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2382,(R Z7650 u118 118),Z2382,Z2382⟩,Z3519,(R (R Z4934 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5310 u84 84) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1401,(R Z6792 u85 85),Z1401,Z1401⟩,(R u49 Z2707 49),Z3817⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5755 u38 38) u100 100) u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7041 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u63 Z3037 63),Z4318⟩,⟨⟨Z758,(R Z6087 u70 70),Z758,Z758⟩,⟨(R u40 Z2040 40),(R (R Z7290 u82 82) u118 118),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u127 (R u112 Z3293 112) 127),Z4765⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z6566,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u49 Z2514 49),Z7763,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3593,(R Z5009 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5063 u84 84) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1288,(R Z6715 u70 70),Z1288,Z1288⟩,(R u49 Z2544 49),Z3654⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z5541,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z6859,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,(R u127 Z2840 127),Z3879⟩,⟨⟨Z577,(R (R Z5814 u38 38) u124 124),Z577,Z577⟩,⟨Z1789,Z7108,Z1789,Z1789⟩,(R u127 Z3154 127),Z4550⟩,⟨⟨Z888,Z6167,Z888,Z888⟩,⟨(R u108 (R u106 Z2174 106) 108),Z7361,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,Z3376,Z4856⟩⟩,⟨⟨⟨Z35,(R (R Z5212 u84 84) u100 100),Z35,Z35⟩,⟨(R u94 Z1326 94),Z6740,(R u94 Z1326 94),(R u94 Z1326 94)⟩,Z2619,Z3706⟩,⟨⟨(R u15 Z314 15),(R Z5598 u100 100),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u94 Z1539 94),(R (R Z6907 u70 70) u82 82),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R u49 Z2920 49),Z4018⟩,⟨⟨Z669,(R Z5955 u70 70),Z669,Z669⟩,⟨Z1871,(R Z7178 u82 82),Z1871,Z1871⟩,(R u94 Z3222 94),(R Z4610 u38 38)⟩,⟨⟨Z969,(R Z6231 u82 82),Z969,Z969⟩,⟨Z2341,Z7575,Z2341,Z2341⟩,Z3488,(R Z4893 u107 107)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5275 u84 84) u100 100) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1382,(R Z6764 u85 85),Z1382,Z1382⟩,Z2667,Z3773⟩,⟨⟨(R u88 Z396 88),(R Z5722 u38 38),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1606,(R (R Z6980 u70 70) u118 118),Z1606,Z1606⟩,Z2983,(R Z4206 u84 84)⟩,⟨⟨(R u15 Z739 15),Z6025,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z7232 u82 82),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,(R u127 Z3256 127),(R (R Z4741 u76 76) u100 100)⟩,⟨⟨Z1038,Z6482,Z1038,Z1038⟩,⟨(R u112 Z2388 112),Z7663,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3536,(R Z4966 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z5454 u100 100),Z141,Z141⟩,⟨Z1405,Z6819,Z1405,Z1405⟩,(R u113 Z2743 113),Z3842⟩,⟨⟨Z460,(R (R Z5760 u38 38) u100 100),Z460,Z460⟩,⟨Z1712,(R (R Z7051 u82 82) u118 118),Z1712,Z1712⟩,Z3086,(R Z4346 u107 107)⟩,⟨⟨(R u15 Z763 15),(R Z6099 u70 70),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u40 (R Z2054 u38 38) 40) u48 48),(R Z7295 u85 85),(R (R u40 (R Z2054 u38 38) 40) u48 48),(R (R u40 (R Z2054 u38 38) 40) u48 48)⟩,Z3318,(R (R Z4775 u38 38) u84 84)⟩,⟨⟨(R u88 Z1228 88),(R Z6595 u118 118),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u113 Z2525 113),Z7791,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3614,(R (R Z5016 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5105 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1296,(R Z6721 u70 70),Z1296,Z1296⟩,(R u49 Z2548 49),Z3686⟩,⟨⟨(R u1 Z213 1),(R Z5546 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1465,(R Z6879 u118 118),Z1465,Z1465⟩,(R u127 Z2852 127),Z3884⟩,⟨⟨(R Z590 u44 44),(R Z5827 u107 107),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1815 u100 100) u107 107),Z7117,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z3175,(R (R Z4555 u38 38) u100 100)⟩,⟨⟨Z923,(R (R Z6175 u82 82) u85 85),Z923,Z923⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z7397 u118 118),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,Z3412,(R (R Z4862 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5236 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1341,Z6747,Z1341,Z1341⟩,(R u113 Z2624 113),Z3735⟩,⟨⟨(R u79 Z331 79),(R (R Z5611 u100 100) u107 107),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z6920 u70 70),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,(R u49 Z2932 49),(R (R Z4082 u76 76) u100 100)⟩,⟨⟨Z689,(R Z5962 u82 82),Z689,Z689⟩,⟨(R Z1896 u38 38),(R Z7187 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3237 63),(R Z4626 u107 107)⟩,⟨⟨Z978,Z6254,Z978,Z978⟩,⟨Z2348,Z7596,Z2348,Z2348⟩,Z3495,(R (R Z4911 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5282 u38 38) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1392,Z6778,Z1392,Z1392⟩,(R (R Z2694 u100 100) u124 124),Z3793⟩,⟨⟨(R u1 Z415 1),(R Z5730 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6998 u70 70),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u106 Z3010 106),(R (R Z4218 u38 38) u84 84)⟩,⟨⟨(R u79 Z744 79),(R (R Z6034 u70 70) u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2015,(R Z7237 u82 82),Z2015,Z2015⟩,Z3264,(R Z4746 u76 76)⟩,⟨⟨Z1129,Z6539,Z1129,Z1129⟩,⟨(R u106 Z2392 106),(R Z7685 u118 118),(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3557,(R (R Z4977 u76 76) u124 124)⟩⟩,⟨⟨⟨Z159,(R Z5470 u100 100),Z159,Z159⟩,⟨Z1409,Z6826,Z1409,Z1409⟩,(R Z2775 u22 22),Z3858⟩,⟨⟨(R Z484 u42 42),(R (R Z5774 u100 100) u107 107),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1736 u42 42),Z7058,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R Z3095 u44 44),(R Z4386 u38 38)⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z6110 u85 85),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z2104 u42 42),Z7322,(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3324,Z4815⟩,⟨⟨Z1241,Z6663,Z1241,Z1241⟩,⟨(R u113 Z2529 113),(R Z7849 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3619,(R (R Z5021 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5116,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1303,(R Z6730 u70 70),Z1303,Z1303⟩,(R u113 Z2569 113),Z3692⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5556 u38 38),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u94 Z1479 94),(R Z6883 u118 118),(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u40 Z2871 40),Z3978⟩,⟨⟨(R u15 Z622 15),(R (R Z5855 u107 107) u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u40 Z1824 40),Z7136,(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z3194,(R Z4577 u100 100)⟩,⟨⟨Z937,(R Z6194 u82 82),Z937,Z937⟩,⟨(R Z2212 u44 44),(R Z7430 u85 85),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3420,(R Z4867 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5260 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1351,(R Z6752 u82 82),Z1351,Z1351⟩,(R u113 Z2635 113),Z3746⟩,⟨⟨(R u79 Z343 79),(R Z5669 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6934 u70 70) u85 85),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2953 113),(R (R Z4114 u76 76) u124 124)⟩,⟨⟨(R Z697 u30 30),Z5991,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1918,(R (R Z7201 u82 82) u85 85),Z1918,Z1918⟩,(R u63 Z3244 63),(R Z4722 u124 124)⟩,⟨⟨Z985,Z6290,Z985,Z985⟩,⟨(R u112 (R u106 Z2375 106) 112),Z7631,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,Z3505,(R (R Z4926 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5290 u84 84) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1397,(R Z6784 u85 85),Z1397,Z1397⟩,(R (R (R Z2698 u84 84) u100 100) u124 124),Z3810⟩,⟨⟨Z429,(R Z5750 u124 124),Z429,Z429⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7031 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z3024 63),(R (R Z4246 u84 84) u124 124)⟩,⟨⟨(R u79 Z749 79),(R Z6054 u70 70),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z7256 u82 82),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u63 Z3269 63),Z4754⟩,⟨⟨(R Z1154 u24 24),Z6558,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7739 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3578,(R (R Z4989 u76 76) u124 124)⟩⟩,⟨⟨⟨Z165,(R Z5515 u107 107),Z165,Z165⟩,⟨Z1413,Z6844,Z1413,Z1413⟩,(R (R Z2779 u22 22) u38 38),Z3864⟩,⟨⟨(R Z506 u76 76),(R (R Z5786 u100 100) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u106 Z1758 106),(R Z7069 u85 85),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u63 Z3125 63),Z4470⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6130,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2135 u107 107),Z7335,(R Z2135 u107 107),(R Z2135 u107 107)⟩,Z3342,(R Z4820 u107 107)⟩,⟨⟨Z1264,(R Z6695 u118 118),Z1264,Z1264⟩,(R u113 Z2533 113),Z3635,(R (R (R Z5027 u38 38) u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5042 u76 76) u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1285,(R Z6710 u118 118),Z1285,Z1285⟩,Z2541,Z3645⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z5537,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1442 u84 84) u124 124),Z6853,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,(R u63 Z2826 63),Z3875⟩,⟨⟨(R u15 Z531 15),(R (R Z5804 u38 38) u107 107),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1786,Z7098,Z1786,Z1786⟩,(R u127 Z3151 127),(R Z4530 u107 107)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6158,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2169 106),Z7342,(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3365,(R Z4850 u38 38)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5159 u38 38) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1318,Z6736,Z1318,Z1318⟩,(R u49 Z2598 49),Z3701⟩,⟨⟨(R u15 Z302 15),(R Z5579 u124 124),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z6900 u70 70),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,(R (R Z2906 u104 104) u118 118),(R Z4010 u100 100)⟩,⟨⟨(R u79 Z657 79),Z5891,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1834,(R (R Z7173 u82 82) u85 85),Z1834,Z1834⟩,(R u94 Z3210 94),(R Z4590 u38 38)⟩,⟨⟨(R Z965 u84 84),(R Z6222 u82 82),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2318,(R (R Z7451 u85 85) u118 118),Z2318,Z2318⟩,Z3460,(R Z4881 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5271 u84 84) u100 100) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1369,(R Z6761 u82 82),Z1369,Z1369⟩,Z2664,Z3767⟩,⟨⟨Z364,(R Z5716 u100 100),Z364,Z364⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6976 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2972,(R Z4194 u84 84)⟩,⟨⟨(R u15 Z731 15),Z6019,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1955,(R Z7226 u82 82),Z1955,Z1955⟩,(R u127 Z3252 127),(R Z4737 u76 76)⟩,⟨⟨(R Z995 u24 24),Z6410,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z7651,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3521,(R (R (R Z4935 u76 76) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5312 u84 84) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1402,Z6808,Z1402,Z1402⟩,(R u49 Z2718 49),Z3823⟩,⟨⟨(R u65 Z452 65),(R (R Z5756 u38 38) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7043 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z3057 127),Z4322⟩,⟨⟨(R u15 Z759 15),(R Z6090 u70 70),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z2049 40),(R Z7291 u82 82),(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u127 (R u112 Z3298 112) 127),(R Z4770 u84 84)⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z6567,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u49 Z2518 49),(R Z7766 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3595,(R (R Z5010 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5064 u38 38) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1290,(R (R Z6716 u70 70) u85 85),Z1290,Z1290⟩,(R u49 Z2545 49),Z3661⟩,⟨⟨(R u1 Z200 1),(R (R Z5542 u38 38) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z6860,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,(R u127 Z2841 127),Z3880⟩,⟨⟨Z579,(R Z5815 u38 38),Z579,Z579⟩,⟨(R (R Z1812 u100 100) u107 107),Z7109,(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,(R u127 Z3162 127),Z4551⟩,⟨⟨(R Z889 u22 22),(R Z6170 u82 82),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z7392,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,Z3378,(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5224 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 Z1327 94),Z6744,(R u94 Z1327 94),(R u94 Z1327 94)⟩,(R u113 Z2621 113),Z3716⟩,⟨⟨(R u15 Z317 15),(R Z5599 u38 38),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R Z6914 u70 70) u82 82),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,(R u49 Z2921 49),(R Z4042 u124 124)⟩,⟨⟨Z671,Z5957,Z671,Z671⟩,⟨(R Z1892 u38 38),(R Z7184 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R Z3224 u118 118),(R Z4612 u38 38)⟩,⟨⟨Z972,(R Z6234 u85 85),Z972,Z972⟩,⟨(R Z2343 u111 111),(R Z7576 u118 118),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3489,(R Z4901 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5276 u84 84) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1388,Z6767,Z1388,Z1388⟩,Z2668,Z3774⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z5723 u38 38) u124 124),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6981 u70 70),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,(R Z2986 u42 42),(R Z4210 u84 84)⟩,⟨⟨(R u15 Z741 15),Z6027,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z7234 u82 82),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,(R u127 Z3257 127),(R (R Z4742 u38 38) u76 76)⟩,⟨⟨(R Z1045 u22 22),(R Z6486 u118 118),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u112 Z2389 112),Z7674,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3539,(R Z4968 u76 76)⟩⟩,⟨⟨⟨Z146,Z5463,Z146,Z146⟩,⟨Z1406,Z6820,Z1406,Z1406⟩,Z2755,Z3847⟩,⟨⟨Z471,(R (R Z5762 u100 100) u107 107),Z471,Z471⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z7052 u82 82),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,(R Z3092 u44 44),Z4358⟩,⟨⟨(R u15 Z764 15),(R Z6102 u82 82),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u40 (R Z2056 u38 38) 40) u48 48),(R Z7297 u85 85),(R (R u40 (R Z2056 u38 38) 40) u48 48),(R (R u40 (R Z2056 u38 38) 40) u48 48)⟩,Z3320,(R (R Z4778 u84 84) u107 107)⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),Z6599,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u113 Z2526 113),(R Z7794 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3615,(R (R Z5018 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5109 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1297,(R Z6722 u70 70),Z1297,Z1297⟩,(R u49 Z2549 49),Z3689⟩,⟨⟨Z218,(R Z5548 u100 100),Z218,Z218⟩,⟨(R Z1469 u30 30),Z6880,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2859,Z3885⟩,⟨⟨(R Z591 u44 44),(R Z5835 u124 124),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u40 Z1819 40),Z7128,(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z3177,(R (R Z4556 u38 38) u100 100)⟩,⟨⟨Z924,(R Z6183 u82 82),Z924,Z924⟩,⟨(R u106 Z2179 106),(R Z7411 u85 85),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3415,(R Z4863 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5245 u84 84) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1343,(R Z6748 u82 82),Z1343,Z1343⟩,(R u113 Z2632 113),Z3739⟩,⟨⟨(R u79 Z334 79),(R (R Z5623 u38 38) u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z6922 u70 70),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,(R u113 Z2940 113),(R (R Z4086 u38 38) u76 76)⟩,⟨⟨(R Z694 u30 30),(R Z5963 u82 82),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1899,(R (R Z7189 u82 82) u85 85),Z1899,Z1899⟩,(R u63 Z3239 63),Z4638⟩,⟨⟨Z979,Z6270,Z979,Z979⟩,⟨Z2358,Z7604,Z2358,Z2358⟩,Z3496,(R (R Z4912 u38 38) u76 76)⟩⟩,⟨⟨⟨Z113,(R (R (R Z5283 u38 38) u84 84) u124 124),Z113,Z113⟩,⟨Z1393,(R Z6780 u85 85),Z1393,Z1393⟩,(R (R Z2695 u84 84) u124 124),Z3794⟩,⟨⟨(R u1 Z420 1),Z5731,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z6999 u70 70) u118 118),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,(R Z3013 u124 124),(R Z4222 u84 84)⟩,⟨⟨(R u79 Z745 79),(R (R Z6035 u70 70) u82 82),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2016,(R Z7248 u82 82),Z2016,Z2016⟩,(R u63 Z3265 63),(R Z4748 u76 76)⟩,⟨⟨Z1141,Z6546,Z1141,Z1141⟩,⟨(R u106 Z2393 106),Z7686,(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3560,(R Z4980 u76 76)⟩⟩,⟨⟨⟨Z160,Z5509,Z160,Z160⟩,⟨Z1410,(R Z6827 u118 118),Z1410,Z1410⟩,(R (R Z2776 u22 22) u38 38),Z3860⟩,⟨⟨(R u106 Z492 106),(R (R Z5776 u100 100) u107 107),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1737 u38 38) u42 42),Z7065,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R Z3096 u44 44),(R Z4388 u38 38)⟩,⟨⟨(R u79 Z792 79),(R Z6111 u85 85),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2105 u42 42),(R Z7330 u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3325,(R Z4816 u100 100)⟩,⟨⟨Z1259,(R Z6667 u118 118),Z1259,Z1259⟩,⟨(R u113 Z2530 113),(R Z7852 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3620,(R (R (R Z5023 u38 38) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5139 u38 38),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1304,(R Z6731 u82 82),Z1304,Z1304⟩,(R u113 Z2570 113),Z3694⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5557 u38 38) u124 124),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u94 Z1480 94),(R (R Z6884 u70 70) u82 82),(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R u40 Z2873 40),Z3980⟩,⟨⟨(R u15 Z634 15),(R (R Z5860 u107 107) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u40 Z1825 40),Z7142,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R Z3199 u30 30),(R Z4578 u100 100)⟩,⟨⟨Z941,(R Z6195 u82 82),Z941,Z941⟩,⟨(R Z2214 u44 44),(R Z7431 u85 85),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3434,(R Z4868 u38 38)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5265 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1356,(R Z6754 u82 82),Z1356,Z1356⟩,(R u113 Z2636 113),Z3747⟩,⟨⟨(R u79 Z344 79),(R (R Z5708 u38 38) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6959 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2956 113),(R Z4122 u84 84)⟩,⟨⟨(R Z719 u70 70),Z6007,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1919,(R Z7215 u82 82),Z1919,Z1919⟩,(R u63 Z3247 63),(R Z4730 u124 124)⟩,⟨⟨Z986,(R Z6302 u85 85),Z986,Z986⟩,⟨(R u112 Z2376 112),(R Z7632 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3506,(R (R (R Z4927 u76 76) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5300 u84 84) u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1398,(R Z6789 u85 85),Z1398,Z1398⟩,(R (R (R Z2699 u84 84) u100 100) u124 124),Z3811⟩,⟨⟨(R u65 Z440 65),Z5751,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7037 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z3025 63),(R Z4250 u84 84)⟩,⟨⟨(R u79 Z751 79),(R Z6062 u70 70),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z7262 u82 82),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u63 Z3271 63),Z4757⟩,⟨⟨(R u88 Z1161 88),Z6559,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u112 (R u108 Z2492 108) 112),Z7740,(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,Z3585,(R (R Z5002 u76 76) u100 100)⟩⟩,⟨⟨⟨Z166,(R Z5519 u124 124),Z166,Z166⟩,⟨Z1414,Z6845,Z1414,Z1414⟩,(R u63 Z2814 63),Z3866⟩,⟨⟨Z512,(R Z5787 u100 100),Z512,Z512⟩,⟨(R Z1761 u100 100),(R Z7070 u85 85),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u63 Z3126 63),(R Z4506 u124 124)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6131,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z7337,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,Z3345,Z4823⟩,⟨⟨Z1265,Z6699,Z1265,Z1265⟩,(R u113 Z2534 113),Z3637,(R (R Z5028 u38 38) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17407 ok17407)
