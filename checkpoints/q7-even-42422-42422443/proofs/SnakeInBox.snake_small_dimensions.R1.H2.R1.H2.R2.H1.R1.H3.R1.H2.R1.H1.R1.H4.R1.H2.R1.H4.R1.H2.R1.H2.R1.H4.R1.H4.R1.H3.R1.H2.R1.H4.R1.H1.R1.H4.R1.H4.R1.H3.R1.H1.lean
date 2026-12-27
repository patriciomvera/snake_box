import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s35500 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 1098955282677432332) (lf 57349)) (node (lf 4362346525) (lf 7896134284241535614992) (lf 4362346525) (lf 4362346525)) (node (lf 4899512329) (lf 1008901981559586862) (lf 4899512329) (lf 4899512329)) (node (lf 16846332147) (lf 1004410478975811604) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 3506553) (lf 1062930883168501780) (lf 13624500363)) (node (lf 16040452267) (lf 7600878297068635340824) (lf 16040452267) (lf 16040452267)) (node (lf 12470512453668770955282) (lf 9150512902146787754038) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 17249018101) (lf 1098976173398417458) (lf 17249018101) (lf 17249018101))) (node (node (lf 29139004465171) (lf 981891933365026870) (lf 882808885621522488) (lf 29139004465171)) (node (lf 31339772813337) (lf 810733702350274588) (lf 31339772813337) (lf 31339772813337)) (node (lf 999919527894007962) (lf 8043708267617806041160) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2056383) (lf 115461539561554) (lf 2056383) (lf 2056383))) (node (node (lf 12550643867) (lf 9297861653864642740240) (lf 12550643867) (lf 12550643867)) (node (lf 1135011022429913244) (lf 1008906378532012076) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 135255904018630) (lf 105015306240008) (lf 135255904018630) (lf 135255904018630)) (node (lf 3473693) (lf 107756703383560) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1062926485121892364) (lf 1597587)) (node (lf 15100813457) (lf 9298167898639304491024) (lf 15100813457) (lf 15100813457)) (node (lf 14698504331) (lf 9297996781644673400884) (lf 14698504331) (lf 14698504331)) (node (lf 13724936103172250681396) (lf 1098959680724262932) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1171471) (lf 3539327) (lf 103361072824358) (lf 1171471)) (node (lf 92487031319405306755432466) (lf 864774698855563288) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2007237) (lf 8265006138411358617658) (lf 2007237) (lf 2007237)) (node (lf 16846250203) (lf 129755190755384) (lf 16846250203) (lf 16846250203))) (node (node (lf 99516339658901) (lf 1008916274136809507) (lf 1062964968028782648) (lf 99516339658901)) (node (lf 94905178124558541550665754) (lf 7379562406379015110684) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 9298167929425630068808) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 129755190755432) (lf 8657969217) (lf 8657969217))) (node (node (lf 51131384569869) (lf 7379481334988652527632) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953559201) (lf 105560632983596) (lf 12953559201) (lf 12953559201)) (node (lf 16040960235) (lf 6980100104) (lf 16040960235) (lf 16040960235)) (node (lf 3375405) (lf 891820483057057800) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617319431) (lf 3228003) (lf 7231925398996240449556) (lf 2617319431)) (node (lf 25841543503883) (lf 783709901133545496) (lf 25841543503883) (lf 25841543503883)) (node (lf 5302214671) (lf 8265105214304626065460) (lf 5302214671) (lf 5302214671)) (node (lf 139104664461493) (lf 14966128678) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7600842263877932630150) (lf 83567380365336) (lf 846770195413827626) (lf 7600842263877932630150)) (node (lf 1482805) (lf 8265105198911463276568) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 9298140900131284402234) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852565098911132447113276) (lf 891820484734795844) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12282175639) (lf 119859854573658) (lf 8707755018878469062716) (lf 12282175639)) (node (lf 35738222026797) (lf 8265069172313467502620) (lf 35738222026797) (lf 35738222026797)) (node (lf 106994141370981130044981282) (lf 1135020364117442638) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 945832893064773640) (lf 3285391) (lf 3285391))) (node (node (lf 846764701413228692) (lf 9150395787665754980368) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1459221259480481796) (lf 119854284357676) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788191944845590572) (lf 860290892316508172) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3424567) (lf 134148203970568) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205143287027277830) (lf 3285391) (lf 846758100785922068) (lf 9740205143287027277830)) (node (lf 59927477723179) (lf 8264925054926368129048) (lf 59927477723179) (lf 59927477723179)) (node (lf 6510206993) (lf 7379562420672666271798) (lf 6510206993) (lf 6510206993)) (node (lf 16577781975) (lf 122606955757610) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570224147) (lf 107215269134380) (lf 7748479285549995622450) (lf 5570224147)) (node (lf 134702322573461) (lf 900805692213264412) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711950537) (lf 927847083871420480) (lf 16711950537) (lf 16711950537)) (node (lf 1056887) (lf 1098986069003329604) (lf 1056887) (lf 1056887))) (node (node (lf 10330428900450345598996) (lf 8264825971336519286800) (lf 9002902928456405270596) (lf 10330428900450345598996)) (node (lf 68723570810925) (lf 1008901980485435436) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852630117) (lf 9298276025712291807322) (lf 7852630117) (lf 7852630117)) (node (lf 3490065) (lf 103358119854088) (lf 3490065) (lf 3490065))) (node (node (lf 1319055) (lf 9150422809263519252496) (lf 1319055) (lf 1319055)) (node (lf 118211393151111) (lf 7084387489496965791790) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911023) (lf 1062926485121916940) (lf 16040911023) (lf 16040911023)) (node (lf 3547567) (lf 846753699786440716) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 90119) (lf 3260753) (lf 8707709956493916209164) (lf 90119)) (node (lf 6509830169) (lf 9150512881256066826256) (lf 6509830169) (lf 6509830169)) (node (lf 13490503876) (lf 1135002771931398190) (lf 13490503876) (lf 13490503876)) (node (lf 16577880243) (lf 945860935041040404) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957921293) (lf 3375485) (lf 97860293378086) (lf 24740957921293)) (node (lf 1581231) (lf 9150404799263056248856) (lf 1581231) (lf 1581231)) (node (lf 16309248211) (lf 8265123229802647207990) (lf 16309248211) (lf 16309248211)) (node (lf 8389615723) (lf 105015977410616) (lf 8389615723) (lf 8389615723))) (node (node (lf 10182728842672787832836) (lf 963877535526600768) (lf 103360267518008) (lf 10182728842672787832836)) (node (lf 66524279136281) (lf 7379517370382741323804) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057755) (lf 9298086864632337252424) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 1062964968028889170) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 837748699420786704) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 864793387331960876) (lf 516151) (lf 516151)) (node (lf 13282196226605860044900) (lf 105015977410568) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408159) (lf 6174474248) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3178845) (lf 9003074034455920082956) (lf 1409359877)) (node (lf 352291) (lf 702645107706527768) (lf 352291) (lf 352291)) (node (lf 15906463941) (lf 9150449850652492824628) (lf 15906463941) (lf 15906463941)) (node (lf 139104933028083) (lf 105015306240038) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301723147) (lf 878287698908119056) (lf 129749620588582) (lf 5301723147)) (node (lf 102816485367955) (lf 7896107267041817853976) (lf 102816485367955) (lf 102816485367955)) (node (lf 134154513055892) (lf 8043681238323460374586) (lf 134154513055892) (lf 134154513055892)) (node (lf 2072701) (lf 134148203995192) (lf 2072701) (lf 2072701))) (node (node (lf 12147957909) (lf 109964249923656) (lf 134148203970616) (lf 12147957909)) (node (lf 138001394393267) (lf 864776897878818844) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 8043744299713359953998) (lf 1827023) (lf 1827023)) (node (lf 17249050817) (lf 134148204068959) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127663781805736280076) (lf 783705507516235792) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 963880277192015916) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 129757338238984) (lf 16040943819) (lf 16040943819)) (node (lf 3506477) (lf 1098986069003108360) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4764917767) (lf 3178857) (lf 846758097833099284) (lf 4764917767)) (node (lf 58827026554891) (lf 864774695634173976) (lf 58827026554891) (lf 58827026554891)) (node (lf 113813078204559) (lf 9150566944242804670516) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147495) (lf 134148203995174) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140973577) (lf 900827138058944536) (lf 882798992432857130) (lf 1140973577)) (node (lf 33538661834773) (lf 9150566928849641881624) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761433) (lf 1116994970223247418) (lf 1761433) (lf 1761433)) (node (lf 139105067180221) (lf 945863686705791044) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12282159239) (lf 136352529055856) (lf 945859282015502396) (lf 12282159239)) (node (lf 33539064504349) (lf 963856089681149980) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876163) (lf 9150566962934502342742) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 1098955282677071880) (lf 3350935) (lf 3350935))) (node (node (lf 270363) (lf 7379517363785671557136) (lf 270363) (lf 270363)) (node (lf 1613957) (lf 1135030259721961516) (lf 1613957) (lf 1613957)) (node (lf 1957999) (lf 1004410478438940684) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 666609713215078412) (lf 3391803) (lf 3391803)))) (node (node (node (lf 5033271307) (lf 3482023) (lf 882786896999645204) (lf 5033271307)) (node (lf 1351139265865949226) (lf 6862999526919656341528) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 7583899665) (lf 8265006136212335362102) (lf 7583899665) (lf 7583899665)) (node (lf 2039929) (lf 1062942977796333610) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 981891932828155950) (lf 7305793456577180106802) (lf 10403094675)) (node (lf 1098981675319574676) (lf 1008892084880769052) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1117015867253129368) (lf 963875880890449984) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 974959) (lf 122608834904134) (lf 974959) (lf 974959))) (node (node (lf 87971199107220) (lf 702640709660016656) (lf 1098986069003403332) (lf 87971199107220)) (node (lf 106115557187741) (lf 837768490630152236) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906676933) (lf 1135043453861691504) (lf 15906676933) (lf 15906676933)) (node (lf 3277077) (lf 882798990016725000) (lf 3277077) (lf 3277077))) (node (node (lf 1269903) (lf 7896071233846752313360) (lf 1269903) (lf 1269903)) (node (lf 7896134315035445444742) (lf 9150449847353957941294) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211053) (lf 1099000914021089292) (lf 7584211053) (lf 7584211053)) (node (lf 3260741) (lf 765688906225369100) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 882782499758440460) (lf 1106053)) (node (lf 10805813401) (lf 963849492611383312) (lf 10805813401) (lf 10805813401)) (node (lf 12175256455500754599946) (lf 8264961099116549947444) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9224480056519836713138) (lf 81370236551188) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887652997285959254020) (lf 3473789) (lf 108856349229094) (lf 9887652997285959254020)) (node (lf 12886327440) (lf 8264979098121896673304) (lf 12886327440) (lf 12886327440)) (node (lf 133605092909203) (lf 1008906379606097974) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255266875) (lf 122609103093816) (lf 8255266875) (lf 8255266875))) (node (node (lf 10182836931263069331460) (lf 105560632983587) (lf 891820483057057848) (lf 10182836931263069331460)) (node (lf 66524816023577) (lf 9297978754052024352796) (lf 66524816023577) (lf 66524816023577)) (node (lf 1567320846489067610) (lf 9150548940839411433544) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8658067577) (lf 1099000918718709842) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 963849490866208784) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 102262098051116) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860028488) (lf 122608700391432) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522847) (lf 882808885621522440) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 81370840088596) (lf 4630683653)) (node (lf 1876101) (lf 7084252369413516525592) (lf 1876101) (lf 1876101)) (node (lf 15839346884) (lf 8043681235024925491252) (lf 15839346884) (lf 15839346884)) (node (lf 139104664576181) (lf 105015977410598) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956871) (lf 963877532305375248) (lf 1099008059235991590) (lf 9731956871)) (node (lf 133603213631667) (lf 9150485864056349065240) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248672278) (lf 9298059835337991585850) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329366109) (lf 945860937725395004) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6641530511650192507012) (lf 963883583041880142) (lf 7305793462074738245692) (lf 6641530511650192507012)) (node (lf 138001260109995) (lf 7896107269240841109532) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248821409) (lf 9298122896727891165262) (lf 17248821409) (lf 17248821409)) (node (lf 1157563659344150720) (lf 1099008066416705644) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 103914386186389) (lf 6862999522521609830416) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630403) (lf 1117002666804314156) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 860268902083624972) (lf 15772246187) (lf 15772246187)) (node (lf 3457327) (lf 1098987168514752520) (lf 3457327) (lf 3457327)))) (node (node (node (lf 108861718642823) (lf 3309929) (lf 81370034929684) (lf 108861718642823)) (node (lf 129205167055019) (lf 1008889885857513496) (lf 129205167055019) (lf 129205167055019)) (node (lf 999912930287337614) (lf 9298167918430513791028) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986798647) (lf 1004406082405629994) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956877) (lf 107212585173016) (lf 846774590507515954) (lf 9731956877)) (node (lf 64325524332597) (lf 9298167903037351002136) (lf 64325524332597) (lf 64325524332597)) (node (lf 14430052505) (lf 7896107289032050409536) (lf 14430052505) (lf 14430052505)) (node (lf 139104664527037) (lf 122608700588100) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1253401) (lf 6641512492847125954576) (lf 1062952873400959036) (lf 1253401)) (node (lf 68723570860061) (lf 9298140883638609985564) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 9298167937122211463254) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 882786895388639240) (lf 3260681) (lf 3260681))) (node (node (lf 221207) (lf 819734304535265296) (lf 221207) (lf 221207)) (node (lf 98531217785703672605851654) (lf 8264952088618760306734) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584210991) (lf 1004418175020449804) (lf 7584210991) (lf 7584210991)) (node (lf 3522875) (lf 7231790286609372577804) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9597722763) (lf 3228021) (lf 891794097059708948) (lf 9597722763)) (node (lf 25841409253391) (lf 8043591147639215128600) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513271052682723344) (lf 7600959378354602573878) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 66528306077753) (lf 1004406082942500914) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161207443) (lf 878307492533633076) (lf 9002920932959310135346) (lf 14161207443)) (node (lf 31339772698647) (lf 6641611578635998052380) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398278171) (lf 9298140903429819285568) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105595) (lf 111057050501194) (lf 2105595) (lf 2105595))) (node (node (lf 3959660571) (lf 7084252365015470014480) (lf 1098987168515031110) (lf 3959660571)) (node (lf 139100906021021) (lf 98963563118636) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876165) (lf 105012755791880) (lf 1876165) (lf 1876165)) (node (lf 3408153) (lf 97860293378056) (lf 3408153) (lf 3408153))) (node (node (lf 1564823) (lf 9150449830861283524624) (lf 1564823) (lf 1564823)) (node (lf 1646665) (lf 9150485876150976970798) (lf 1646665) (lf 1646665)) (node (lf 13577380161132323242088) (lf 1004396185324437524) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3211591) (lf 8707664920497642422284) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 909804097522712588) (lf 1138823)) (node (lf 10805780625) (lf 9150566924451595370512) (lf 10805780625) (lf 10805780625)) (node (lf 14698537163) (lf 7084387492795500675124) (lf 14698537163) (lf 14698537163)) (node (lf 68727597867061) (lf 1062954525352886292) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731940485) (lf 3383707) (lf 134148203675686) (lf 9731940485)) (node (lf 63225878437907) (lf 7379562404179991855128) (lf 63225878437907) (lf 63225878437907)) (node (lf 1728661) (lf 1135007169977909302) (lf 1728661) (lf 1728661)) (node (lf 16980599003) (lf 6376095800) (lf 16980599003) (lf 16980599003))) (node (node (lf 99516339626131) (lf 1135014321366990912) (lf 1098986069003108408) (lf 99516339626131)) (node (lf 67623924949035) (lf 8264979100320919928860) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826911) (lf 9150566955237920948296) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 129749620613212) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129505521677) (lf 1116971880478507024) (lf 51129505521677) (lf 51129505521677)) (node (lf 11806492703664705601592) (lf 927847081589604396) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742763) (lf 122609640030216) (lf 7315742763) (lf 7315742763)) (node (lf 3309863) (lf 103360267517960) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1220741) (lf 3514795) (lf 765693304271880212) (lf 1220741)) (node (lf 10847144912192639614982) (lf 8264843990133075312664) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129755929673868) (lf 9298059832039456702516) (lf 129755929673868) (lf 129755929673868)) (node (lf 139104933028021) (lf 122609103093798) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13892706443) (lf 1116999919636250640) (lf 882798990016839722) (lf 13892706443)) (node (lf 1089973376620331187) (lf 927825093638864920) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16577650887) (lf 9150512904345811009594) (lf 16577650887) (lf 16577650887)) (node (lf 114852675792889672658419804) (lf 122608163815484) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3691175955) (lf 1117005970372755534) (lf 882808888037507132) (lf 3691175955)) (node (lf 9224227824150619963546) (lf 9150485866255372320796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876647) (lf 1008919573745631310) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 76969572139016) (lf 3219847) (lf 3219847))) (node (node (lf 103914654638221) (lf 7896017190651223769104) (lf 103914654638221) (lf 103914654638221)) (node (lf 1459221259681833026) (lf 1117005965339246636) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 68727060930605) (lf 765688908842614796) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277107) (lf 1062964968028782600) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9739988966106397196292) (lf 3260781) (lf 7231970434992514236436) (lf 9739988966106397196292)) (node (lf 128654538793098) (lf 6715398552731947221016) (lf 128654538793098) (lf 128654538793098)) (node (lf 6510207049) (lf 7084387493895012302902) (lf 6510207049) (lf 6510207049)) (node (lf 16712130775) (lf 1004411579963850794) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 981870486713819164) (lf 97863514652722) (lf 1543675923)) (node (lf 103915996995733) (lf 810733698323677212) (lf 103915996995733) (lf 103915996995733)) (node (lf 1843353) (lf 9150485886046581620800) (lf 1843353) (lf 1843353)) (node (lf 1153060609606910140) (lf 1062957277017636932) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 18143619751945) (lf 7379382255796850196496) (lf 9003074060844199149628) (lf 18143619751945)) (node (lf 35738221912093) (lf 1116978477548830748) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876069) (lf 9150593986731289870426) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 81370839941128) (lf 3244301) (lf 3244301))) (node (node (lf 516111) (lf 7600896307069098344464) (lf 516111) (lf 516111)) (node (lf 127008023060679) (lf 7084369475098456277038) (lf 127008023060679) (lf 127008023060679)) (node (lf 110620845065368920025317422) (lf 105012756545548) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3440961) (lf 666609717644263436) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11476787339) (lf 3375481) (lf 9002956945263654748180) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 9297969744653746339864) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618214931) (lf 9150485880549023481910) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872496543863466164280) (lf 122607492628530) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7748434236364146507923) (lf 107214464221236) (lf 1098976173398655026) (lf 7748434236364146507923)) (node (lf 135252682399922) (lf 7084360458003596869660) (lf 135252682399922) (lf 135252682399922)) (node (lf 104576584825608357357961242) (lf 1116998268758130752) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 1098989367538212938) (lf 2105535) (lf 2105535))) (node (node (lf 6107389979) (lf 8043483056850111528976) (lf 1099008059235991656) (lf 6107389979)) (node (lf 139100905971869) (lf 864791188308672556) (lf 139100905971869) (lf 139100905971869)) (node (lf 7047274535) (lf 12818104328) (lf 7047274535) (lf 7047274535)) (node (lf 3244315) (lf 97863514603528) (lf 3244315) (lf 3244315))) (node (node (lf 8191210140627507527822) (lf 8265042144118633463824) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047028807) (lf 8265105211006091182126) (lf 7047028807) (lf 7047028807)) (node (lf 8255332435) (lf 860290892853379092) (lf 8255332435) (lf 8255332435)) (node (lf 3342663) (lf 891789696731381772) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 7231970430594467725324) (lf 90117)) (node (lf 6509830173) (lf 8043708236831480463376) (lf 6509830173) (lf 6509830173)) (node (lf 57729259970569) (lf 9150593962542034059310) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662547) (lf 1004411578487455764) (lf 16443662547) (lf 16443662547))) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 1098959680724336660) (lf 7453250302387237781643)) (node (lf 16040452239) (lf 8043600154838469885976) (lf 16040452239) (lf 16040452239)) (node (lf 14698602707) (lf 9298086854736732602422) (lf 14698602707) (lf 14698602707)) (node (lf 140754200477940) (lf 1098983324385181746) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 29139004497941) (lf 981891933633462330) (lf 891816085010481208) (lf 29139004497941)) (node (lf 66524279136309) (lf 9150395794262824747036) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126021967331868826) (lf 8265069196502723313736) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2023663) (lf 115455701016658) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 783705503087034384) (lf 14698127515) (lf 14698127515)) (node (lf 1135012671898681500) (lf 100063074762796) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 62129454227529) (lf 122607492284424) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490077) (lf 108856349229064) (lf 3490077) (lf 3490077)))) (node (node (node (lf 873778601320824964) (lf 3440987) (lf 1098955282677727244) (lf 873778601320824964)) (node (lf 15101075617) (lf 1116971880479064080) (lf 15101075617) (lf 15101075617)) (node (lf 129207314800843) (lf 7379562419573154644020) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724918087124272316468) (lf 1099000914557960212) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3154255887) (lf 684626310546522128) (lf 1062952873400696870) (lf 3154255887)) (node (lf 102816619602099) (lf 9150449835259330035736) (lf 102816619602099) (lf 102816619602099)) (node (lf 1613973) (lf 864793390553235514) (lf 1613973) (lf 1613973)) (node (lf 16846250171) (lf 129757338239032) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537345173) (lf 1008916280780783688) (lf 1098993765584617528) (lf 10537345173)) (node (lf 94905178124558541550600218) (lf 7600923335263932383260) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 1117002666804641864) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 129749620686943) (lf 8657838145) (lf 8657838145))) (node (node (lf 85835946946058649289785356) (lf 7600842263873569800208) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17248559293) (lf 1116998268757737516) (lf 17248559293) (lf 17248559293)) (node (lf 16846266603) (lf 14966128648) (lf 16846266603) (lf 16846266603)) (node (lf 3391789) (lf 107758314094600) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764803079) (lf 3260771) (lf 801722104512135188) (lf 4764803079)) (node (lf 58827026571307) (lf 810731499300421656) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 963869283820683316) (lf 7449731143) (lf 7449731143)) (node (lf 16980549813) (lf 129755190755366) (lf 16980549813) (lf 16980549813))) (node (node (lf 1187857) (lf 107212584615960) (lf 8707709972986590625834) (lf 1187857)) (node (lf 33538930286643) (lf 963853890657894424) (lf 33538930286643) (lf 33538930286643)) (node (lf 1843415) (lf 1008908578629353530) (lf 1843415) (lf 1843415)) (node (lf 114852675792886373586534460) (lf 909834889686761540) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14429659287) (lf 123158389456992) (lf 909830485801779260) (lf 14429659287)) (node (lf 35738222026781) (lf 927827292662120476) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 9298276019115222040654) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 76971988058120) (lf 3293443) (lf 3293443))) (node (node (lf 846764701413228684) (lf 9297969740255699828752) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1646789) (lf 1135026961187029036) (lf 1646789) (lf 1646789)) (node (lf 16980484331) (lf 1004406080392364044) (lf 16980484331) (lf 16980484331)) (node (lf 3506487) (lf 129749620686856) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740205143287027277828) (lf 3375473) (lf 8707709960891962720276) (lf 9740205143287027277828)) (node (lf 59926403964941) (lf 783709905562746904) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583948817) (lf 7600923349557583544374) (lf 7583948817) (lf 7583948817)) (node (lf 16577781943) (lf 105014769811498) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570256915) (lf 123158389325868) (lf 846774592655032370) (lf 5570256915)) (node (lf 12685058197) (lf 927827290380140572) (lf 12685058197) (lf 12685058197)) (node (lf 15101141145) (lf 9150512907644345892928) (lf 15101141145) (lf 15101141145)) (node (lf 1056863) (lf 1099000917779185732) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345598984) (lf 684626315713904656) (lf 107759119597636) (lf 10330428900450345598984)) (node (lf 68723570810909) (lf 95665028186156) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693637) (lf 1117015860944175200) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 6979633160) (lf 3178773) (lf 3178773))) (node (node (lf 1564833) (lf 9297996761853464100880) (lf 1564833) (lf 1564833)) (node (lf 127007486173319) (lf 837765195719196718) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040714415) (lf 1062972117002059788) (lf 16040714415) (lf 16040714415)) (node (lf 3178821) (lf 76972793577484) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155655) (lf 3162451) (lf 9002857861673805905932) (lf 155655)) (node (lf 4362346513) (lf 9298086833846011674640) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 7084369478396991160372) (lf 1663051) (lf 1663051)) (node (lf 16846315731) (lf 945837291984273428) (lf 16846315731) (lf 16846315731))) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 1098976173398310950) (lf 80999653353768227677749252)) (node (lf 1433745) (lf 9297978751853001097240) (lf 1433745) (lf 1433745)) (node (lf 14698569875) (lf 981884781841825846) (lf 14698569875) (lf 14698569875)) (node (lf 8389615707) (lf 122608163455032) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182836931263069331474) (lf 981891934036115520) (lf 103361072824376) (lf 10182836931263069331474)) (node (lf 35737953542169) (lf 8264961085922410414108) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332555816989) (lf 8043744296414825070664) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 1062972121699680338) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 864770297587662864) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 900822184887795756) (lf 516143) (lf 516143)) (node (lf 13282160193960349040712) (lf 122608163454984) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440927) (lf 6979780616) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3244381) (lf 801722100888158228) (lf 4630585349)) (node (lf 417827) (lf 6420169582758764707864) (lf 417827) (lf 417827)) (node (lf 13624713357) (lf 9298023803242437673012) (lf 13624713357) (lf 13624713357)) (node (lf 16712114419) (lf 122607492284454) (lf 16712114419) (lf 16712114419))) (node (node (lf 5301723143) (lf 878300893047848976) (lf 134148203970598) (lf 5301723143)) (node (lf 133603213615283) (lf 8043681219631762702360) (lf 133603213615283) (lf 133603213615283)) (node (lf 1761367) (lf 8265042167208377647162) (lf 1761367) (lf 1761367)) (node (lf 68727732084845) (lf 134155384815672) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 99516339626117) (lf 1117002671837872200) (lf 129749620686904) (lf 99516339626117)) (node (lf 103916399583387) (lf 9150449837458353291292) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 8265105228598277226574) (lf 1843297) (lf 1843297)) (node (lf 17249018081) (lf 134155384815720) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663780156267462668) (lf 9150368766067990708240) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614467) (lf 981894675969933356) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 134153237331976) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 108857825738760) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 882786895388934164) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 900803493190008856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532717199) (lf 9298140896832749518900) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147479) (lf 134155384815654) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143082815497) (lf 927848735823216664) (lf 891806191687614506) (lf 18143082815497)) (node (lf 64325524299827) (lf 9298140881439586730008) (lf 64325524299827) (lf 64325524299827)) (node (lf 16711950551) (lf 1135009369001164858) (lf 16711950551) (lf 16711950551)) (node (lf 141304224719085) (lf 945863680263340100) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642887) (lf 5756068777307456864272) (lf 945859282820808764) (lf 14429642887)) (node (lf 68723570860085) (lf 8265123215508996046876) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925351) (lf 9298140915524447191126) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 801722100888010760) (lf 3178761) (lf 3178761))) (node (node (lf 270351) (lf 7600878292670588829712) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 136347495825452) (lf 1630279) (lf 1630279)) (node (lf 7584211051) (lf 909804096918732812) (lf 7584211051) (lf 7584211051)) (node (lf 3440955) (lf 6567707499954620760076) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2885804043) (lf 3539313) (lf 882786897804951572) (lf 2885804043)) (node (lf 11068532865973856059404) (lf 7084360455804573614104) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7584096273) (lf 864791191529979958) (lf 7584096273) (lf 7584096273)) (node (lf 66528440393833) (lf 1099000916034355242) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013707411) (lf 1008913530592428078) (lf 882803390479368242) (lf 12013707411)) (node (lf 1499191) (lf 85769423519772) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 8265123235300205346880) (lf 1794139) (lf 1794139)) (node (lf 974943) (lf 1062958370959122502) (lf 974943) (lf 974943))) (node (node (lf 1269787) (lf 6420169578360718196752) (lf 9003074065242245660740) (lf 1269787)) (node (lf 139101174472891) (lf 864790088797028396) (lf 139101174472891) (lf 139101174472891)) (node (lf 1941733) (lf 122605479125012) (lf 1941733) (lf 1941733)) (node (lf 3293461) (lf 891806189405683720) (lf 3293461) (lf 3293461))) (node (node (lf 1564827) (lf 8043645186436697161744) (lf 1564827) (lf 1564827)) (node (lf 8486430125394151096454) (lf 9298023799943902789678) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211049) (lf 105013292875796) (lf 7584211049) (lf 7584211049)) (node (lf 3293509) (lf 9002776796880513089548) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 8707745985290935238668) (lf 1138821)) (node (lf 10805813393) (lf 9298122862643030704144) (lf 10805813393) (lf 10805813393)) (node (lf 12175328513094792527882) (lf 819754095744565300) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007157) (lf 122605479362580) (lf 2007157) (lf 2007157))) (node (node (lf 86321394720907) (lf 3506557) (lf 6174474278) (lf 86321394720907)) (node (lf 1466419) (lf 837753101091291160) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 9150593966940080570422) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255135803) (lf 115461539381304) (lf 8255135803) (lf 8255135803))) (node (node (lf 86321931657363) (lf 105560633008192) (lf 107758314094648) (lf 86321931657363)) (node (lf 1531963) (lf 7084387479601361141788) (lf 1531963) (lf 1531963)) (node (lf 1567305453124927516) (lf 9298122893429356281928) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8658067569) (lf 6980100188) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237069845) (lf 981863889644126224) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564847) (lf 1116994970222805036) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 122608834625544) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 891816085010481160) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 1062930883167961108) (lf 10000375941)) (node (lf 15302295684) (lf 7379400274593406222360) (lf 15302295684) (lf 15302295684)) (node (lf 13557596300) (lf 8265042163909842763828) (lf 13557596300) (lf 13557596300)) (node (lf 16443662517) (lf 122608163455014) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745239183) (lf 981891930814890000) (lf 801734195918815274) (lf 11745239183)) (node (lf 133602945163411) (lf 9298059816646293913624) (lf 133602945163411) (lf 133602945163411)) (node (lf 12618104422856248573974) (lf 7896134307331279798330) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329366077) (lf 1004418178241675324) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237015) (lf 981897981551394894) (lf 7453367414664683094076) (lf 1237015)) (node (lf 7010609527555859234970) (lf 8043681221830785957916) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 140752589668512) (lf 8265123242996786741326) (lf 140752589668512) (lf 140752589668512)) (node (lf 3162371) (lf 666609712007053320) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186381) (lf 7084360451406527102992) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663171) (lf 1135017065582231596) (lf 1663171) (lf 1663171)) (node (lf 9224444023324234301610) (lf 1004384090159480844) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506479) (lf 945866977925742600) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13745036271623) (lf 3342697) (lf 81370840236052) (lf 13745036271623)) (node (lf 129204361715851) (lf 83570400264216) (lf 129204361715851) (lf 129204361715851)) (node (lf 1071978770998050958) (lf 1116991671688364084) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986667575) (lf 882810541734133802) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715085) (lf 1116999920173121560) (lf 882803388063350834) (lf 10805715085)) (node (lf 64325255864341) (lf 1116976278525575192) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711868569) (lf 8043681241621995257920) (lf 16711868569) (lf 16711868569)) (node (lf 1153060609606975724) (lf 107764958167108) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 13745439023113) (lf 6715299469142098378768) (lf 1098981670956793916) (lf 13745439023113)) (node (lf 35738221977645) (lf 1008892085954936860) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925315) (lf 1117010363386036310) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 891794094777597960) (lf 3293449) (lf 3293449))) (node (node (lf 221199) (lf 9150404794865009737744) (lf 221199) (lf 221199)) (node (lf 118211393167559) (lf 810743597954924590) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449960527) (lf 76971988475916) (lf 7449960527) (lf 7449960527)) (node (lf 3350935) (lf 7453151215494289850380) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10403029131) (lf 3277173) (lf 8707754996888236507156) (lf 10403029131)) (node (lf 61026049810447) (lf 8264952076524132401176) (lf 61026049810447) (lf 61026049810447)) (node (lf 1513271053890682896) (lf 7896107283534492270646) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 13872528070710259515496) (lf 882810542271004722) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013756563) (lf 900827139937992756) (lf 945853785262669874) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 8264925057125391384604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626206978123) (lf 1008911877164236864) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105591) (lf 122609103241290) (lf 2105591) (lf 2105591))) (node (node (lf 6107144219) (lf 7379400270195359711248) (lf 115455700992082) (lf 6107144219)) (node (lf 106115557138589) (lf 1116991671687872556) (lf 106115557138589) (lf 106115557138589)) (node (lf 1892455) (lf 122604941836296) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 846774590507466760) (lf 3424537) (lf 3424537))) (node (node (lf 1826967) (lf 9298023783451228373008) (lf 1826967) (lf 1826967)) (node (lf 4899528773) (lf 9298059828740921819182) (lf 4899528773) (lf 4899528773)) (node (lf 1990771) (lf 1004400583371014164) (lf 1990771) (lf 1990771)) (node (lf 3227975) (lf 9002812825677532119052) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 945832893736435724) (lf 1204359)) (node (lf 12953329817) (lf 9298140877041540218896) (lf 12953329817) (lf 12953329817)) (node (lf 15772278987) (lf 8264979113515059462196) (lf 15772278987) (lf 15772278987)) (node (lf 68727329300533) (lf 1062930883168428052) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10537279629) (lf 3408255) (lf 882808885621522470) (lf 10537279629)) (node (lf 92484965266054652776169490) (lf 7600923333064909127704) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16443400389) (lf 9298276005921082507318) (lf 16443400389) (lf 16443400389)) (node (lf 16980598971) (lf 14966030392) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312403) (lf 927851487487967304) (lf 108858631045176) (lf 10537312403)) (node (lf 67623924883483) (lf 837755300114546716) (lf 67623924883483) (lf 67623924883483)) (node (lf 794719) (lf 9298140907827865796680) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 129757338239068) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537050976269) (lf 1134986279256424464) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788228421268288241696) (lf 963875879145439276) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449960523) (lf 6376095752) (lf 7449960523) (lf 7449960523)) (node (lf 3326247) (lf 103361072824328) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1613957) (lf 3539297) (lf 7231889370199221420052) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 702645112269930520) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15839297676) (lf 8265069185507607035956) (lf 15839297676) (lf 15839297676)) (node (lf 136905641205941) (lf 122609640030246) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11745222791) (lf 1134986279256350736) (lf 93465468141610) (lf 11745222791)) (node (lf 1089971177462849682) (lf 9150512885654113337368) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14430036119) (lf 8265105217603160948794) (lf 14430036119) (lf 14430036119)) (node (lf 114852675792889672658419772) (lf 1062954528037240892) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838921751) (lf 1008923977362178134) (lf 8707746011679214305340) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 9298059818845317169180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 9150593980134220103758) (lf 942183) (lf 942183)) (node (lf 3227907) (lf 846753699786227720) (lf 3227907) (lf 3227907))) (node (node (lf 103914386137229) (lf 8043591143241168617488) (lf 103914386137229) (lf 103914386137229)) (node (lf 1459205866317692932) (lf 1008923970718318636) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 68726792429613) (lf 1004400582834143244) (lf 68726792429613) (lf 68726792429613)) (node (lf 3309875) (lf 1098993765584617480) (lf 3309875) (lf 3309875)))) (node (node (node (lf 79791760533807327459983364) (lf 3309933) (lf 7305757411287486660628) (lf 79791760533807327459983364)) (node (lf 128655344099466) (lf 6862972505321892069400) (lf 128655344099466) (lf 128655344099466)) (node (lf 7583948873) (lf 8264979114614571089974) (lf 7583948873) (lf 7583948873)) (node (lf 16712130743) (lf 945860936517435434) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 981891931620196380) (lf 1062947375842525234) (lf 1812111379)) (node (lf 134702859460787) (lf 819740897712635932) (lf 134702859460787) (lf 134702859460787)) (node (lf 2040009) (lf 9298059838636526469184) (lf 2040009) (lf 2040009)) (node (lf 1139548161054703804) (lf 1062957271447494724) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 31338296188949) (lf 7600743184681767469072) (lf 891820484533469252) (lf 31338296188949)) (node (lf 68723839311917) (lf 1134992876326748188) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315726437) (lf 9298167939321234718810) (lf 7315726437) (lf 7315726437)) (node (lf 3260685) (lf 1062930883167813640) (lf 3260685) (lf 3260685))) (node (node (lf 86441664369572614215221262) (lf 8043618164838932889616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118210990497927) (lf 819750797209681966) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943823) (lf 76972794044428) (lf 16040943823) (lf 16040943823)) (node (lf 3473729) (lf 8707529812508821061644) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13624270987) (lf 3424633) (lf 81370840530964) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 6863008534118911098904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668972421186) (lf 9298059833138968330294) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13872528070710259417144) (lf 105015306682418) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1220629) (lf 1116999922052169780) (lf 1062947375842918450) (lf 1220629)) (node (lf 1107989974220161174) (lf 7379508363183486566428) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104576584825608357357895706) (lf 1135012667536048192) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 1099000918181838922) (lf 2056439) (lf 2056439))) (node (node (lf 85232590957988797898440714) (lf 8264843985735028801552) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 864795044787683484) (lf 900819985864507436) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 6912794663) (lf 14965587976) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 1062947375842476040) (lf 3375389) (lf 3375389))) (node (node (lf 1318945) (lf 900799097828081680) (lf 1318945) (lf 1318945)) (node (lf 4899528713) (lf 963865985285799982) (lf 4899528713) (lf 4899528713)) (node (lf 8255332403) (lf 1004406080929234964) (lf 8255332403) (lf 8255332403)) (node (lf 3162443) (lf 76971988418572) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 846753701934104588) (lf 155653)) (node (lf 2214797329) (lf 8265069165716397735952) (lf 2214797329) (lf 2214797329)) (node (lf 7047028745) (lf 9298167915131978907694) (lf 7047028745) (lf 7047028745)) (node (lf 16443662515) (lf 909808494965243924) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 3187075) (lf 9003074038853966594068) (lf 1155085)) (node (lf 131403384971407) (lf 8264961083723387158552) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 8265105215404137693238) (lf 16309215443) (lf 16309215443)) (node (lf 2056315) (lf 1098976173398679602) (lf 2056315) (lf 2056315))) (node (node (lf 29138736029701) (lf 1008913531397734458) (lf 909830483788398648) (lf 29138736029701)) (node (lf 35737953558553) (lf 9297969746852769595420) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126021967331803290) (lf 927851481917931592) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2023647) (lf 122609640210514) (lf 2023647) (lf 2023647))) (node (node (lf 12550627475) (lf 810727101253910544) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 1116992771199516716) (lf 532543) (lf 532543)) (node (lf 66528037642313) (lf 12818251784) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522845) (lf 111055640920072) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3490139) (lf 1062926485121990668) (lf 1089541)) (node (lf 8265006124671490523280) (lf 1134986279256981520) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 129206509461643) (lf 8265006135112823734324) (lf 129206509461643) (lf 129206509461643)) (node (lf 13724936101522781798452) (lf 105014769303590) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301739535) (lf 684626312694005776) (lf 1098981670956531750) (lf 5301739535)) (node (lf 100617462112403) (lf 9298023787849274884120) (lf 100617462112403) (lf 100617462112403)) (node (lf 2007189) (lf 9150449853951027707962) (lf 2007189) (lf 2007189)) (node (lf 16846119099) (lf 134148203733048) (lf 16846119099) (lf 16846119099))) (node (node (lf 99516071190661) (lf 109958679560227) (lf 6980075576) (lf 99516071190661)) (node (lf 103916399648939) (lf 8043645193033766928412) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 1135017065582559304) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 129757338239080) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127537679366701088780) (lf 8043564121643404345360) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1153027620231151776) (lf 1135012667535654956) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906726091) (lf 129755190755336) (lf 15906726091) (lf 15906726091)) (node (lf 3440941) (lf 107759119400968) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 8707664924895688933396) (lf 2617368583)) (node (lf 58827831877675) (lf 819738698689380376) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302181903) (lf 8265123228703135580212) (lf 5302181903) (lf 5302181903)) (node (lf 9298276040563618513076) (lf 129757338239014) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9346855575561) (lf 878300893584719896) (lf 9002857878166480322602) (lf 9346855575561)) (node (lf 31339638579221) (lf 8265123213309972791320) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761481) (lf 9150593969139103825978) (lf 1761481) (lf 1761481)) (node (lf 139105067245805) (lf 909834883244310596) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159251) (lf 1117015865977405536) (lf 8707773033276978577468) (lf 12282159251)) (node (lf 68723839311931) (lf 8043744272225569259548) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 8265123247394833252438) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 76972793364488) (lf 3318163) (lf 3318163))) (node (node (lf 846763051944411276) (lf 6863008529720864587792) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13490495621) (lf 123152819290156) (lf 13490495621) (lf 13490495621)) (node (lf 16980484325) (lf 882810539720867852) (lf 16980484325) (lf 16980484325)) (node (lf 3522871) (lf 134148204068872) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138699) (lf 3441009) (lf 9002857866071852417044) (lf 1138699)) (node (lf 59927477723149) (lf 9150368770466037219352) (lf 59927477723149) (lf 59927477723149)) (node (lf 7584096329) (lf 7896071254737473241142) (lf 7584096329) (lf 7584096329)) (node (lf 16577650871) (lf 93465468461098) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 7516553251) (lf 846774593460338738) (lf 5570453523)) (node (lf 16443220149) (lf 963856087935975452) (lf 16443220149) (lf 16443220149)) (node (lf 16711950489) (lf 9298086860234290741312) (lf 16711950489) (lf 16711950489)) (node (lf 1007735) (lf 909835982755938374) (lf 1007735) (lf 1007735))) (node (node (lf 10268893333) (lf 9150269686876188377104) (lf 1062957271447470148) (lf 10268893333)) (node (lf 68723570745373) (lf 1135002771930857516) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564549) (lf 1135030259722092640) (lf 7852564549) (lf 7852564549)) (node (lf 3195157) (lf 129749620146184) (lf 3195157) (lf 3195157))) (node (node (lf 1826977) (lf 7379562399781945344016) (lf 1826977) (lf 1826977)) (node (lf 127008023044231) (lf 7379562416274619760686) (lf 127008023044231) (lf 127008023044231)) (node (lf 1076488969238724782) (lf 1098983321835044876) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3195205) (lf 1062926485121449996) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3227987) (lf 7305793435686459179020) (lf 155659)) (node (lf 6509830161) (lf 8043744265628499492880) (lf 6509830161) (lf 6509830161)) (node (lf 58829979639883) (lf 7379517383576880857140) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846315699) (lf 1004418175557320724) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887580933094851559428) (lf 3416479) (lf 103358120001574) (lf 9887580933094851559428)) (node (lf 12953444497) (lf 7084387477402337886232) (lf 12953444497) (lf 12953444497)) (node (lf 16309182611) (lf 9150566945342316298294) (lf 16309182611) (lf 16309182611)) (node (lf 8389615675) (lf 107764957872184) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182836929063844724740) (lf 1008911876090257472) (lf 1062952873400696888) (lf 10182836929063844724740)) (node (lf 66524816023605) (lf 819740901605031964) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605853) (lf 8265105225299742343240) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445859000902036996286) (lf 1098993770618060882) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 900799095143497744) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 927843783054671916) (lf 1581247) (lf 1581247)) (node (lf 13282196222757368004680) (lf 107764957872136) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473695) (lf 129749620293640) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3277149) (lf 81367618863124) (lf 1409392645)) (node (lf 1482885) (lf 6641530511643681980440) (lf 1482885) (lf 1482885)) (node (lf 15906463885) (lf 7600959377255090946100) (lf 15906463885) (lf 15906463885)) (node (lf 136905641320629) (lf 12818251814) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5301985295) (lf 878307490117713936) (lf 129749620686886) (lf 5301985295)) (node (lf 133602810945683) (lf 8265042148516679974936) (lf 133602810945683) (lf 133602810945683)) (node (lf 12618104422856248672326) (lf 900822187572265018) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727732084829) (lf 882810542942093372) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10537312389) (lf 1135017065582231587) (lf 134148204068920) (lf 10537312389)) (node (lf 138001394393259) (lf 9298023790048298139676) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510321697) (lf 963883577471844430) (lf 6510321697) (lf 6510321697)) (node (lf 17249018049) (lf 1099008064269221996) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736230924) (lf 9297942718657935556624) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 680003) (lf 1008916274136809516) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 134148203995144) (lf 16846250187) (lf 16846250187)) (node (lf 3408175) (lf 108858631045128) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 3228009) (lf 909808493555810324) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 927825091356885016) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532684431) (lf 1008905280094470196) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147447) (lf 105014769418282) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 981891931351760920) (lf 1062942977796407338) (lf 1140957193)) (node (lf 64324987412501) (lf 1008889886931681304) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101255833) (lf 9298276008120105762874) (lf 15101255833) (lf 15101255833)) (node (lf 141304224719037) (lf 1004418178778546244) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429905047) (lf 684626311150501904) (lf 9002956967253887303740) (lf 14429905047)) (node (lf 33539064438813) (lf 981870488190664732) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990887) (lf 1008923971792142422) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 81367618715656) (lf 3211529) (lf 3211529))) (node (node (lf 516129) (lf 7896026197850478526480) (lf 516129) (lf 516129)) (node (lf 47834058006599) (lf 138546787516460) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584211047) (lf 945860934504169484) (lf 7584211047) (lf 7584211047)) (node (lf 3473723) (lf 666609714423037964) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2885902347) (lf 3178869) (lf 8707745989688981749780) (lf 2885902347)) (node (lf 1351139265865949196) (lf 7379508360984463310872) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1513271053890732104) (lf 9150449851752004452406) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 66528440295481) (lf 105015306289202) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161191059) (lf 95665028186147) (lf 9002893911361545863218) (lf 14161191059)) (node (lf 31339772796967) (lf 1116978477548273692) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 981890279399964736) (lf 51133398278219) (lf 51133398278219)) (node (lf 909407) (lf 1062972120894373958) (lf 909407) (lf 909407))) (node (node (lf 1946378259) (lf 6641530507245635469328) (lf 108858631225414) (lf 1946378259)) (node (lf 103916399665309) (lf 900818886352863276) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443547845) (lf 14965792806) (lf 16443547845) (lf 16443547845)) (node (lf 3326229) (lf 93465468026888) (lf 3326229) (lf 3326229))) (node (node (lf 1826971) (lf 8265006115321614434320) (lf 1826971) (lf 1826971)) (node (lf 8486466154191170060422) (lf 8265042160611307880494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194665) (lf 122605478920212) (lf 7584194665) (lf 7584194665)) (node (lf 3342661) (lf 801717703244398604) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 9002893890470824935436) (lf 1204357)) (node (lf 12953329821) (lf 8265123208911926280208) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519691862294538) (lf 9150404814656219037748) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727597867123) (lf 105013293416468) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731940491) (lf 3539325) (lf 6979780646) (lf 9731940491)) (node (lf 32439284441139) (lf 9150422813661565763608) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728709) (lf 9298167919530025418806) (lf 1728709) (lf 1728709)) (node (lf 16980599027) (lf 122609640030264) (lf 16980599027) (lf 16980599027))) (node (node (lf 99516071190675) (lf 107215269527616) (lf 107759119401016) (lf 99516071190675)) (node (lf 33539064487979) (lf 7379535384781250838556) (lf 33539064487979) (lf 33539064487979)) (node (lf 1567320846287716380) (lf 8265123239698251857992) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8658067553) (lf 14966128732) (lf 8658067553) (lf 8658067553))) (node (node (lf 18143888187405) (lf 1008885487811002384) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 1135009369000722476) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 115461539381256) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 909830483788398600) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155205) (lf 3440993) (lf 1098959680723795988) (lf 1155205)) (node (lf 56628540203047) (lf 7600761203478323494936) (lf 56628540203047) (lf 56628540203047)) (node (lf 129755929673868) (lf 900818889037381684) (lf 129755929673868) (lf 129755929673868)) (node (lf 139104933028069) (lf 122608700391462) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892722831) (lf 1008913528579162128) (lf 9002812842170206535722) (lf 13892722831)) (node (lf 133603213598867) (lf 7896134288639582126104) (lf 133603213598867) (lf 133603213598867)) (node (lf 14430134471) (lf 8265069188806141919290) (lf 14430134471) (lf 14430134471)) (node (lf 68727329235005) (lf 122608163717180) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691192343) (lf 1008919579315667022) (lf 7748515319844572790844) (lf 3691192343)) (node (lf 9224227824150620029098) (lf 8265042150715703230492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 981897975981359182) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 76968364179464) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 7379508356586416799760) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728707) (lf 1008919572671741996) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 105012756004876) (lf 1941613) (lf 1941613)) (node (lf 3522863) (lf 1062960569982205960) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13745036271621) (lf 3178861) (lf 1062930883168108564) (lf 13745036271621)) (node (lf 102266259726474) (lf 1116976278525018136) (lf 102266259726474) (lf 102266259726474)) (node (lf 1071978770998018190) (lf 1135006070466281524) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130803) (lf 882798991828877354) (lf 16712130803) (lf 16712130803))) (node (node (lf 87970662170764) (lf 878300893853155356) (lf 945853783786061874) (lf 87970662170764)) (node (lf 64325524299797) (lf 1134990677303492632) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843401) (lf 8265042170506912530496) (lf 1843401) (lf 1843401)) (node (lf 9445872513900345131196) (lf 107759119622212) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 31337759301653) (lf 6862873421732043227152) (lf 1062952873401057340) (lf 31337759301653)) (node (lf 35738221977629) (lf 9150593952646429409308) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990851) (lf 1135024762163953750) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 945837291111350280) (lf 3326217) (lf 3326217))) (node (node (lf 188431) (lf 9297978747454954586128) (lf 188431) (lf 188431)) (node (lf 127007486189767) (lf 9150395804158429397038) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449927727) (lf 76972190040076) (lf 7449927727) (lf 7449927727)) (node (lf 3375425) (lf 7748299120674179547148) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11476770955) (lf 3309941) (lf 9002920916466635718676) (lf 11476770955)) (node (lf 61026049777679) (lf 810731503327019032) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 8265042165009354391606) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950943288) (lf 1004410480989077554) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161240211) (lf 927848737702264884) (lf 9002956961756329164850) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 783712104586002460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072694811) (lf 9150593972437638709312) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105583) (lf 122609103339594) (lf 2105583) (lf 2105583))) (node (node (lf 6107127827) (lf 7600761199080276983824) (lf 129749620686940) (lf 6107127827)) (node (lf 139101174472885) (lf 1135006070465789996) (lf 139101174472885) (lf 139101174472885)) (node (lf 7449944167) (lf 105013292728328) (lf 7449944167) (lf 7449944167)) (node (lf 3490073) (lf 882803388063301640) (lf 3490073) (lf 3490073))) (node (node (lf 1564815) (lf 7600959357463881646096) (lf 1564815) (lf 1564815)) (node (lf 57729259987013) (lf 8265069182209072152622) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852679251) (lf 105013293023252) (lf 7852679251) (lf 7852679251)) (node (lf 3260743) (lf 846753699786588172) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204363) (lf 3539287) (lf 945832894541742092) (lf 1204363)) (node (lf 15100813465) (lf 1008885488885170192) (lf 15100813465) (lf 15100813465)) (node (lf 13893197963) (lf 837768494254080052) (lf 13893197963) (lf 13893197963)) (node (lf 13724936103172250681444) (lf 1062972117538930708) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537246853) (lf 3441023) (lf 945859281344233510) (lf 10537246853)) (node (lf 92487031319406406334308386) (lf 8043645190834743672856) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14161584277) (lf 7379562422871689527354) (lf 14161584277) (lf 14161584277)) (node (lf 16846315739) (lf 12818645048) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147925139) (lf 963880284506996808) (lf 1098989367538040888) (lf 12147925139)) (node (lf 94902964506261946789871642) (lf 9150422815860589019164) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778331) (lf 1008916275210747976) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 134148203995228) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129237020685) (lf 6641611572038928285712) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601568) (lf 981890277923356716) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8255266891) (lf 14966030344) (lf 8255266891) (lf 8255266891)) (node (lf 3162411) (lf 1062952873400696840) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3162467) (lf 801722101290909716) (lf 1105927)) (node (lf 1400875) (lf 9150287705672744402968) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 927840486801653812) (lf 1695823) (lf 1695823)) (node (lf 16712114357) (lf 14966030374) (lf 16712114357) (lf 16712114357))) (node (node (lf 13892706439) (lf 1134986279256612880) (lf 1062942977796014122) (lf 13892706439)) (node (lf 1089973376486105234) (lf 9298086838244058185752) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 16577650839) (lf 8265123232001670463546) (lf 16577650839) (lf 16577650839)) (node (lf 114852675792889672658288700) (lf 1062972120223285308) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893331) (lf 117660831318102) (lf 9002893916859104002108) (lf 10268893331)) (node (lf 1548349) (lf 7896134290838605381660) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 9298167932724164952142) (lf 942187) (lf 942187)) (node (lf 3252619) (lf 882782497342062600) (lf 3252619) (lf 3252619))) (node (node (lf 6936696433977169445004) (lf 8264952072126085890064) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953940559313576148996) (lf 117655261069356) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13429788193594314408036) (lf 105012756152332) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326259) (lf 6980075528) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740205138888510980100) (lf 3342701) (lf 7453331363877431509012) (lf 9740205138888510980100)) (node (lf 1053944579064422538) (lf 7084333434206809341976) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5302198289) (lf 837769593765707830) (lf 5302198289) (lf 5302198289)) (node (lf 16577880279) (lf 1004418177033715754) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 1008913529384468508) (lf 1098976173398360114) (lf 3422724115)) (node (lf 12148170901) (lf 837755296490553372) (lf 12148170901) (lf 12148170901)) (node (lf 1646745) (lf 7896134310629814681664) (lf 1646745) (lf 1646745)) (node (lf 1153060609204256956) (lf 1062972120760156228) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 31337759285257) (lf 7895891089861657165840) (lf 891820485338775620) (lf 31337759285257)) (node (lf 68723839311901) (lf 9298275991627431346204) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852597349) (lf 1117012562409291866) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 1098959680723648520) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 8264979093723850162192) (lf 1319067) (lf 1319067)) (node (lf 127007083520135) (lf 9150404811357684154414) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040943791) (lf 122604942589964) (lf 16040943791) (lf 16040943791)) (node (lf 3506497) (lf 9002677717688710758412) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11476885643) (lf 3449251) (lf 1062930883168403476) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 7084369463003828371480) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12470404365078690807826) (lf 8265069186607118663734) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13872528070710125199416) (lf 122607492726834) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 15944596496403) (lf 837769590745808950) (lf 1098976173398753330) (lf 15944596496403)) (node (lf 135252682399894) (lf 8043591149838238384156) (lf 135252682399894) (lf 135252682399894)) (node (lf 120410684874907) (lf 9298276011418640646208) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 115455097012306) (lf 2056431) (lf 2056431))) (node (node (lf 10537361555) (lf 702640714223419408) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671898730676) (lf 963870381587218476) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16040911047) (lf 105014769303560) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 1098976173398310920) (lf 3391773) (lf 3391773))) (node (node (lf 2214830105) (lf 9150485859658302554128) (lf 2214830105) (lf 2214830105)) (node (lf 57729259986953) (lf 8265123225404600696878) (lf 57729259986953) (lf 57729259986953)) (node (lf 7718199347) (lf 882810540257738772) (lf 7718199347) (lf 7718199347)) (node (lf 3195211) (lf 76972793724940) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 846753702739410956) (lf 286725)) (node (lf 4362346521) (lf 927820695592353808) (lf 4362346521) (lf 4362346521)) (node (lf 13490512069) (lf 1116988373153480750) (lf 13490512069) (lf 13490512069)) (node (lf 16577880275) (lf 1004413777510744084) (lf 16577880275) (lf 16577880275))) (node (node (lf 24740957888523) (lf 3219847) (lf 93462246801446) (lf 24740957888523)) (node (lf 1071961176664260750) (lf 819738702581776408) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134419) (lf 963870383332311094) (lf 14430134419) (lf 14430134419)) (node (lf 8389615731) (lf 1099000916571226162) (lf 8389615731) (lf 8389615731))) (node (node (lf 83417800140907063963435012) (lf 927848738507571264) (lf 945859281344233528) (lf 83417800140907063963435012)) (node (lf 66524816023607) (lf 7084369465202851627036) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956382669815962) (lf 9150512912042392404040) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 1062964973599031378) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 819734300642869264) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 1135007169977434156) (lf 516155) (lf 516155)) (node (lf 108807751488355205487820872) (lf 14965735432) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359007) (lf 115454224302088) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3539291) (lf 1098955282677825548) (lf 872488965)) (node (lf 319523) (lf 9298275985030361579536) (lf 319523) (lf 319523)) (node (lf 8634058124478159274122) (lf 864790092018352180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936103172250566708) (lf 122606955348006) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3154239499) (lf 878285499884830736) (lf 6980075558) (lf 3154239499)) (node (lf 133602945179827) (lf 7600959361861928157208) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443285653) (lf 9298023806540972556346) (lf 16443285653) (lf 16443285653)) (node (lf 9298289549712696230074) (lf 134153237332024) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268876933) (lf 109958679560259) (lf 129749620588600) (lf 10268876933)) (node (lf 103916399648923) (lf 8265006121918684200988) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827031) (lf 9298276015816687157320) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 134153237332072) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736280084) (lf 8264925050528321617936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 927851479636181036) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 129749620613128) (lf 15906726059) (lf 15906726059)) (node (lf 3457325) (lf 1062957271447273480) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764852231) (lf 3342691) (lf 9002812830075578630164) (lf 4764852231)) (node (lf 58827831894059) (lf 837753097467297816) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717255) (lf 981883682330198068) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 134153237332006) (lf 2023543) (lf 2023543))) (node (node (lf 1140973581) (lf 878307490654584856) (lf 7305793452179133595690) (lf 1140973581)) (node (lf 64325255864371) (lf 981868289167409176) (lf 64325255864371) (lf 64325255864371)) (node (lf 2040023) (lf 9298167921729048674362) (lf 2040023) (lf 2040023)) (node (lf 139105067245757) (lf 1004413780731969604) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429642899) (lf 1135030259721961539) (lf 9002920938456868274236) (lf 14429642899)) (node (lf 33539064504365) (lf 8265105201110486532124) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990885) (lf 981902374027870294) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 1062926485121237000) (lf 3326211) (lf 3326211))) (node (node (lf 846764701413179532) (lf 7084369458605781860368) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1876165) (lf 1117015860944044076) (lf 1876165) (lf 1876165)) (node (lf 138554371817700) (lf 882782499154460684) (lf 138554371817700) (lf 138554371817700)) (node (lf 3359035) (lf 1099008059235991560) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2885787659) (lf 3457393) (lf 7305793440084505690132) (lf 2885787659)) (node (lf 1351112876580225036) (lf 6715425574329711493144) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 6510157841) (lf 8043645207327418089526) (lf 6510157841) (lf 6510157841)) (node (lf 9150697582724241866934) (lf 122606955855914) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10134659219) (lf 7516741676) (lf 9002857882564526833714) (lf 10134659219)) (node (lf 16443154581) (lf 981870486713892892) (lf 16443154581) (lf 16443154581)) (node (lf 16711753881) (lf 8043744292016778559552) (lf 16711753881) (lf 16711753881)) (node (lf 1007727) (lf 108858631249990) (lf 1007727) (lf 1007727))) (node (node (lf 10805780629) (lf 9297843639466133225488) (lf 1062957271447568452) (lf 10805780629)) (node (lf 106115557187765) (lf 819754091852234796) (lf 106115557187765) (lf 106115557187765)) (node (lf 16443613413) (lf 9298276029010826690656) (lf 16443613413) (lf 16443613413)) (node (lf 3227925) (lf 93462246801416) (lf 3227925) (lf 3227925))) (node (node (lf 1269911) (lf 7600923328666862616592) (lf 1269911) (lf 1269911)) (node (lf 8486466157489772093634) (lf 864786793483468846) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129856946281) (lf 1098955282677751820) (lf 62129856946281) (lf 62129856946281)) (node (lf 3227973) (lf 1098955282677284876) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 882782498953134092) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 8265105194513416765456) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519692063694914) (lf 7600878312461798129716) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16309182643) (lf 81370034987028) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887652990688889487364) (lf 3441021) (lf 107756703383590) (lf 9887652990688889487364)) (node (lf 1581201) (lf 7379535382582227583000) (lf 1581201) (lf 1581201)) (node (lf 133605361377491) (lf 9298140897932261146678) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332411) (lf 122608700391480) (lf 8255332411) (lf 8255332411))) (node (node (lf 10182836931262867980292) (lf 1008913531800387648) (lf 1098981670956531768) (lf 10182836931262867980292)) (node (lf 66524279119897) (lf 9150404801462079504412) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057693) (lf 963880278936961096) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105473) (lf 1098993765584724050) (lf 2105473) (lf 2105473))) (node (node (lf 8043618171440365453450) (lf 927820693310373904) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 1008908577555300396) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044872) (lf 107758515421192) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3490079) (lf 134148203675656) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 846758097832951828) (lf 4630618117)) (node (lf 1876149) (lf 6715317487938654404632) (lf 1876149) (lf 1876149)) (node (lf 15906414733) (lf 7896107282434980642868) (lf 15906414733) (lf 15906414733)) (node (lf 16980549875) (lf 14965735462) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956875) (lf 900827137522073616) (lf 134148204068902) (lf 9731956875)) (node (lf 102816619585683) (lf 900803495874592792) (lf 102816619585683) (lf 102816619585683)) (node (lf 12617996332616565440534) (lf 9150485882748046737466) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 70926889558125) (lf 1004410481660166204) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12147990677) (lf 1135017065582231619) (lf 1099008059235991608) (lf 12147990677)) (node (lf 102816351084699) (lf 7600959364060951412764) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695200) (lf 9150548944137946316878) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248821441) (lf 1099008059235991647) (lf 17248821441) (lf 17248821441))) (node (node (lf 86322065875085) (lf 6715425569931664982032) (lf 86322065875085) (lf 86322065875085)) (node (lf 1614019) (lf 109958679560236) (lf 1614019) (lf 1614019)) (node (lf 16846250155) (lf 134155384815624) (lf 16846250155) (lf 16846250155)) (node (lf 3440943) (lf 1062958370958917640) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355901063) (lf 3260777) (lf 945837291111645204) (lf 13355901063)) (node (lf 102816082649227) (lf 981868287690637336) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998051014) (lf 9150593965840568942644) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986896983) (lf 122606955462698) (lf 7986896983) (lf 7986896983))) (node (node (lf 10035172900632860393480) (lf 1008913529116033048) (lf 9003074050948594499626) (lf 10035172900632860393480)) (node (lf 33538930286613) (lf 9150593950447406153752) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711868617) (lf 7600959383852160712768) (lf 16711868617) (lf 16711868617)) (node (lf 141304224653501) (lf 107758515617860) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7896026202252887867526) (lf 6420151563962208682000) (lf 103361073086524) (lf 7896026202252887867526)) (node (lf 68723570860077) (lf 9150566931048665137180) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892547) (lf 9150593984532266614870) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 846758097832804360) (lf 3227913) (lf 3227913))) (node (node (lf 778273) (lf 8264961079325340647440) (lf 778273) (lf 778273)) (node (lf 98531217821735768226848834) (lf 1135043453861691436) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584211023) (lf 945832893937762316) (lf 7584211023) (lf 7584211023)) (node (lf 3506491) (lf 6936642381429482881036) (lf 3506491) (lf 3506491)))) (node (node (node (lf 5033517067) (lf 3195253) (lf 9002893894868871446548) (lf 5033517067)) (node (lf 1433647) (lf 7600869289869380583448) (lf 1433647) (lf 1433647)) (node (lf 1513262256589701136) (lf 9298023804341949300790) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 70926621122665) (lf 122607492333618) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013723795) (lf 95665028358190) (lf 891810589734125618) (lf 12013723795)) (node (lf 65424767508531) (lf 1134992876326191132) (lf 65424767508531) (lf 65424767508531)) (node (lf 67626206978131) (lf 9150566950839874437184) (lf 67626206978131) (lf 67626206978131)) (node (lf 115457138689183988937637950) (lf 945866978798223434) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946378251) (lf 6862891436130552741904) (lf 1062958370959196230) (lf 1946378251)) (node (lf 139100906021045) (lf 1008905279020367916) (lf 139100906021045) (lf 139100906021045)) (node (lf 2007269) (lf 14966128703) (lf 2007269) (lf 2007269)) (node (lf 3375385) (lf 1062942977795899400) (lf 3375385) (lf 3375385))) (node (node (lf 1237135) (lf 864770300809052176) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 900815590502498350) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8657969261) (lf 860280997248581652) (lf 8657969261) (lf 8657969261)) (node (lf 3162439) (lf 801717706465624076) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 891789699013197836) (lf 1597573)) (node (lf 15100813469) (lf 981863891120898064) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233317385788735498) (lf 9297978767246163886132) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727597867109) (lf 122605479460884) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537246859) (lf 3359103) (lf 129749620293670) (lf 10537246859)) (node (lf 32439150206995) (lf 9297996766251510611992) (lf 32439150206995) (lf 32439150206995)) (node (lf 2007251) (lf 1116992771199991862) (lf 2007251) (lf 2007251)) (node (lf 16980599019) (lf 12818546744) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268876947) (lf 1116999922857476160) (lf 1062957271447273528) (lf 10268876947)) (node (lf 32439015923739) (lf 7600896313666168111132) (lf 32439015923739) (lf 32439015923739)) (node (lf 1567320846489067548) (lf 981894677446475848) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 8658067521) (lf 129749620588607) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129505521685) (lf 79172353753104) (lf 51129505521685) (lf 51129505521685)) (node (lf 11806208975238779568160) (lf 900825483422728236) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742795) (lf 115455096930312) (lf 7315742795) (lf 7315742795)) (node (lf 3260711) (lf 945859281344233480) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 6567806583544469602324) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 8043483061248158040088) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15839346828) (lf 9150485879449511854132) (lf 15839346828) (lf 15839346828)) (node (lf 16980582645) (lf 122608834625574) (lf 16980582645) (lf 16980582645))) (node (node (lf 11745222795) (lf 107212048302096) (lf 846770192461004842) (lf 11745222795)) (node (lf 837769598330101906) (lf 8265069170114444247064) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14430134423) (lf 927843785336537146) (lf 14430134423) (lf 14430134423)) (node (lf 68726792364093) (lf 105015977771068) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838675991) (lf 113262784806990) (lf 882808887232200764) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 900805694897848348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942181) (lf 9150566958536455831630) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 801717702841434120) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638229) (lf 7600869285471334072336) (lf 103914654638229) (lf 103914654638229)) (node (lf 1613893) (lf 113257214492716) (lf 1613893) (lf 1613893)) (node (lf 62129722712109) (lf 122604942049292) (lf 62129722712109) (lf 62129722712109)) (node (lf 3162419) (lf 115455700910088) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40133852274697) (lf 3244397) (lf 1098959680723943444) (lf 40133852274697)) (node (lf 128655344124075) (lf 1134990677302935576) (lf 128655344124075) (lf 128655344124075)) (node (lf 8781650092016033906830) (lf 9298276004821570879540) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 1004410480452206634) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 878307490923020316) (lf 97862709346354) (lf 1204243)) (node (lf 12685058227) (lf 9298275989428408090648) (lf 12685058227) (lf 12685058227)) (node (lf 2040033) (lf 900825486107148352) (lf 2040033) (lf 2040033)) (node (lf 1153060609606975676) (lf 122608700686404) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 31337759301641) (lf 7084234350616960499728) (lf 1098981670956892220) (lf 31337759301641)) (node (lf 68723839311925) (lf 9298167905236374257692) (lf 68723839311925) (lf 68723839311925)) (node (lf 1089999768121016514) (lf 1008926170815397978) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3178765) (lf 81370034634760) (lf 3178765) (lf 3178765))) (node (node (lf 778263) (lf 7379535378184181071888) (lf 778263) (lf 778263)) (node (lf 113812943986823) (lf 6863008546213539004462) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449731119) (lf 122604942491660) (lf 7449731119) (lf 7449731119)) (node (lf 3408193) (lf 666609716838957068) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13624254603) (lf 3252619) (lf 945837292588253204) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 9150395792063801491480) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 63228026216531) (lf 900819988549009462) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528070710259515448) (lf 1004418177570586674) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161436819) (lf 1008913530995081268) (lf 97863514947634) (lf 14161436819)) (node (lf 104465887019158) (lf 6862999529118679597084) (lf 104465887019158) (lf 104465887019158)) (node (lf 104576584825608357357961290) (lf 9298167925027583557696) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105567) (lf 1062960569982378058) (lf 2105567) (lf 2105567))) (node (node (lf 6107127819) (lf 7895909104260166680592) (lf 134148204068956) (lf 6107127819)) (node (lf 139101174472861) (lf 837769590141796396) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274567) (lf 122605478772744) (lf 7047274567) (lf 7047274567)) (node (lf 3522841) (lf 891810587452260360) (lf 3522841) (lf 3522841))) (node (node (lf 1826959) (lf 8043681215233716191248) (lf 1826959) (lf 1826959)) (node (lf 40136939708425) (lf 9150512897748741242926) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852679219) (lf 122605479067668) (lf 7852679219) (lf 7852679219)) (node (lf 3293511) (lf 882782497342423052) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597579) (lf 3359067) (lf 76972794019852) (lf 1597579)) (node (lf 12953329809) (lf 9150593946049359642640) (lf 12953329809) (lf 12953329809)) (node (lf 15772377291) (lf 9150422829054728552500) (lf 15772377291) (lf 15772377291)) (node (lf 112434676557187077582389300) (lf 1098983322371915796) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 702640716170477700) (lf 3506559) (lf 103360267517990) (lf 702640716170477700)) (node (lf 92487031301390908245950482) (lf 8265006119719660945432) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443400341) (lf 7600923351756606799930) (lf 16443400341) (lf 16443400341)) (node (lf 16846315707) (lf 14966128696) (lf 16846315707) (lf 16846315707))) (node (node (lf 86321931657349) (lf 981894683016511560) (lf 115454895603768) (lf 86321931657349)) (node (lf 94905178124558541550665770) (lf 9297996768450533867548) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778327) (lf 9150593976835685220424) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 134155384815708) (lf 8657969249) (lf 8657969249))) (node (node (lf 51131384569877) (lf 6862972500923845558288) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705568800) (lf 1008911876090232876) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7181262891) (lf 12818645000) (lf 7181262891) (lf 7181262891)) (node (lf 3309867) (lf 1098981670956531720) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1006706695) (lf 3195235) (lf 6936777493816350752788) (lf 1006706695)) (node (lf 32438747504683) (lf 9297861658262689251352) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 9150512901047276126260) (lf 5302214727) (lf 5302214727)) (node (lf 16980549861) (lf 12818645030) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892968591) (lf 878287699444989976) (lf 7231970447087142141994) (lf 13892968591)) (node (lf 1089973376620322962) (lf 8043744270026546003992) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 135804116066455) (lf 981886980865081402) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672121417788) (lf 1099000917242314812) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10268893319) (lf 1008926176385433690) (lf 891816087292264508) (lf 10268893319)) (node (lf 35738222026805) (lf 8043708243428550230044) (lf 35738222026805) (lf 35738222026805)) (node (lf 876579) (lf 1117005965339525198) (lf 876579) (lf 876579)) (node (lf 3260675) (lf 891789696731021320) (lf 3260675) (lf 3260675))) (node (node (lf 720662262378037388) (lf 810727105280507920) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940559313576148996) (lf 1008926169741606956) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13429734148749317144620) (lf 122604942196748) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3359031) (lf 129749620588552) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205143286557491204) (lf 3211631) (lf 846758099980615700) (lf 9740205143286557491204)) (node (lf 33538124898317) (lf 7379481339386699038744) (lf 33538124898317) (lf 33538124898317)) (node (lf 7584096335) (lf 9150422830154240180278) (lf 7584096335) (lf 7584096335)) (node (lf 16577880247) (lf 93464864456746) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 100060054863916) (lf 7453331380370105925682) (lf 5570207763)) (node (lf 16443154611) (lf 864776894657429532) (lf 16443154611) (lf 16443154611)) (node (lf 2039961) (lf 8265069192104676802624) (lf 2039961) (lf 2039961)) (node (lf 1056891) (lf 1098986074036666436) (lf 1056891) (lf 1056891))) (node (node (lf 10330320810210796666888) (lf 8043465042451602014224) (lf 8707755023276515573828) (lf 10330320810210796666888)) (node (lf 33538661785629) (lf 819750793317302316) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047258181) (lf 1135026961187209306) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 3758407688) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 837748703044780048) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 9297978763947629002798) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911055) (lf 1062954524816015372) (lf 16040911055) (lf 16040911055)) (node (lf 3522881) (lf 76969572352012) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13624369291) (lf 3473785) (lf 1098959680724238356) (lf 13624369291)) (node (lf 11745452175) (lf 7379517368183718068248) (lf 11745452175) (lf 11745452175)) (node (lf 12470512451469747699730) (lf 927841586313281590) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130805) (lf 1062954527366152242) (lf 16712130805) (lf 16712130805))) (node (node (lf 29138736029715) (lf 878307492667850806) (lf 9003074055346641010738) (lf 29138736029715)) (node (lf 35737953558581) (lf 8264952078723155656732) (lf 35737953558581) (lf 35737953558581)) (node (lf 1126021967331868874) (lf 7896134315027861192776) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2056415) (lf 122609640112210) (lf 2056415) (lf 2056415))) (node (node (lf 10537361547) (lf 9150287701274697891856) (lf 10537361547) (lf 10537361547)) (node (lf 1135012671898730652) (lf 981884780365135916) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577781959) (lf 122606955347976) (lf 16577781959) (lf 16577781959)) (node (lf 3440925) (lf 103358120001544) (lf 3440925) (lf 3440925))) (node (node (lf 2214830097) (lf 9298059812248247402512) (lf 2214830097) (lf 2214830097)) (node (lf 7047028805) (lf 981880383795314734) (lf 7047028805) (lf 7047028805)) (node (lf 16577896691) (lf 882786897200971796) (lf 16577896691) (lf 16577896691)) (node (lf 3244363) (lf 1062926485121597452) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p35500 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21dc40347ff90ee1ffa3acc8770eb1176644385d8900b221c4024791910a1e42399c8850e65202e442880a8ddf2284377484791361bba422c89f0ddd210e44e86ee9083225c37745d990be17622a0c8430a8120fe4208540907b20fc2a04791907a15023c7c8470a811e36422854083b71e3c0ed478b8f1a076a3c3c79103b51de63c581da8e8f1e1c0ed417b8ef205ea007c747001d1d0e3a1800e8e7f1cfc007473b8e76003a39bc737001d1cce399800e863b0e1c18e4321870e0c82191c387064513e628e84f8895b147c25644b18a3e12c2257c51f095d12ce28f84b288230eac208441587561052207c3ab081d12061d684808a5f146c297526f841e49ba934c38f24d146fe29291bea4930e34924524b871e492a921c09b248547b639191eca40f183c90351cf874e473a8f4c38723d147c629291f0850f0e4c14344578a52115a27fc52509fd109e1d9842688a314a4228444f8a52113a22ac52908a90be61c882f885fb0e4417e433b871e0cea19ac38f06690cce1c7833289270ed424943ed87620fb2260c52709810bde1c882f685f70e4417d43ef87620fba1f5c3b107d50f9e1d883e687d30ec41f443a5871a0e92283c5250a0d140e29285028a03149428045058a4a1412299c5230a65474e1c891d2a50f037414f920f021d4a160b088350ee721f43b947898f12076a941c031077d4a062a68644a4ff1f0c40dc83910351f0643e87c0a4fb188c1df927b8fd621d293cc0dd24bd49de13f927580f20962939c76b10e949c605d80b700450efe1d383bea4df146c391852ea4db2f2c22f8bb88f0b1f843c25259841e4962935c21902d149a634d8334a4cf0e440a082f6a4cb20d443dc87d10f5498e9319265033e068479952659eae066c7a152639e9e3cec0ce8f98a4c31bcc37d86d2a4bf0e9c018810d24420efa92ecb9316562c741a08aeca4b72a8c54a834114a9496628d87230a5e47bc1ce524d876616c42ab4b93a49a2e8c1a18b92866f0e3c19b525783ba079c0b4525583ca07cc0b45253a49e08440f381c0a4a30afc011824f03120ce214fc22b053d493e1088168a49b0d341ac8ca4a4971a6c19b52498e520e92923c8510ea720bc3a95245871a086c1ba83a484f7028c13d5243842649061b8923c86730e3c19c523f871e1a6c19c523d8302070a91dc5b10102096a91cc7110c321af291bc56f05be08ca91ac55f0b1948ce2f085dd0aad48c6114806704991cd61318734982b100c2af83be981728644bf850d144d299e53e8a672462302c1888c14a4630c141848c2894cf29f453b8a67060e29aa917c039026148b638986bca45700bc1e0c56307811cd62b18599074e08a4033802f0e691fae41787eaa45315bc322476b905e1daa913c035046548962b386d10c89488e1d3819d239e212c910c7ed0edb1f4c3b6521f842e1bfc3788532a43b152c2a686a688a7148c05a8452a4370e343978223074948663978532a42f1ca436c52158ba20e2c0518278a4271c5c1cd43bd874e158c1de485780ce215a908c5610d661702907c7b70ec548368fc87250e191ede44287b6a4170864904c0b501a9481e07b849285e70e24179405b80560ef402d92058e9a1f928f6c38523d9480e01583bca4030ec402680bf07dd0ace011918905660bea8ffc5272316008c0be81f88f5722643d551fd83c607d406a51fb90661df6446877ca3f31a5c34a8556a3ef16a42f251f58d321b628f9c17309f546b629480bf235947c634e84890a0547be3ee8837907220da8f6c20f073d47ae01991b1004547a634981790641478e31b86d6838f183c07b82ba838b07140ee81c6a37315048f185c090970b3406e810e8e9b221c3a647398fca1ce442591b8a3cf205444c876ea3cb1ac42e04857804e0334047473d8fce17b439e88570b7d0ee61d383b8a3c72154442883ca3c31ac431251df81d6008a8eec3a70781476e2cc82630b7d47661de85c123af1f9c8eac87710ad1e7635986248e831d0443986248e6b09343ce87350fc60f028e9c665029a0bea8e8c32505791fee3fd88850fc5473e2b280310781473606f810ea397080c0ed852f0f0e226441851c9875a17d406f84808ed321843b451c782c6471633d91c38eea20e444051c18f7e226443c51bf8d32140a8dec075013d21be2cb85c08e8b15743a687530e721d1443788512377188c8dcc53b0b1946de82482e520ad46d617282d7208d46ce098801d2362034c04f51b181d2039c0fc51af8f6e2214436519f8b1a1e4e8cf8792a35b178c22946dd8a52178c22b46db8db61bc436e51ab809e008a8d4c14102d11e6e29484528e931d243cd47f78f3220bc3fb51a7910a1fea8d2c2e7234715bc11947ef8e6a1fba8d0c7ef233f2214424519d910a1e728cdc14303f1203e3a0880ea33315dc1e851978e72212a3dcc7410f711fc639c87f0a32b1ffc43b880ca3271fec44288548f2b221c3ca51918e3219da8c7c8850f2546362bc858ca317051c0a58022a31305240a28022a30f04fc09e8022a30b1a640c18502a307149420c845283b307640e9868d06461afc636c7c7113222221cec38507392a2604480ce94fb2a24636830f060629f2636ca8918da0c045514a89861a0bfc1858a88a303181415d517f83c207a40e1517da21617b488648d386160c3446943bb874e0eea8bdc20f0735) (ReplayFast.packedGroup 6 0x68a973c13b0ca64762970c6f10dea4b06282929383d21e6a62bd2df0351314e3c187ce989f1f243d64c4982e21a3497081a8987f00cc04f4c37870e1f1c3a3832102660a4c17d4c2983d214123cfc08f049b1d7c3f6416d849a01043a1879e820304040b64c1f8b1a2dce8cb87e4938340140668f9888a7314c97389c116e630fc97f845296e7116c22f92c096074bdc1cf48fba42614ba229cb03266e30a447d8c4f26820884299872718ae0d7462986f508a523ee629933718522c0c9a0929316e60d6404a8099010a4cec62b87230402119422f8c37187e02d460f932b0a16312420c92b90f361bd447d5293a66e30a4581930d18a62c0c232845f186e30fc949850b267d4a4e99b9292a6930d6499553478ee61f641cf53458b621e6a9a1c57f07d94d064e08c5325cf11ac97352c1a582313a95cc69925714cfe6248419267b0f0c219533b96064cdc614933984024b343ee88370a1e49ba53bc3d708a123ee47d850b14ee3124216818708a20f5c0115337851e2704629846b189e221e1118886a66b1c9c29952e584b209542d892e4a66715ac1195331903220d2997c4a708754cb64108832a6570e740d493298f061f72984c17126114c9e0be817f00454c261a89308a64b04d40b15323830248fa990c6f305f94c7e0be811b03814c7637986fb0db121763af885ca6371c9c34d86d8a633197438646098c121c3298bc5d704f14c5601c8232a62717dc3c853118d460ce2987c171068606a2966c35d2599092e1a8824aa61b0d645b94a7794ee142c36c869918914c2e0b893098d1a0c8a980c5a704ad466e293919aa5bb1c5c95d52c3878610c295dc39d0d7e21843eb520b823e044c0114bd5847e0c8a53bd2bb2602085c629833d11f614cc37887270e5e30a496189c101360a2c5ea837d030206fc9058a77241230fc05680d5015e02c410385d125561f543d58279047a0cec07580390045482e26e920b25b94b0e98092c318a54c1e393928ca603314c9808c4ea60b1a64981c18325714c0695d846b08be270461f92ff8426026c90452f3813a04b40df52bb98a64bcc95d8c4f25fe4bf44e052ffa5764b9e9618c4e983f05cc0b88c49183e1a6497352bb98a64bcc23589c1051e4aea97ec727251d4bee0f78168a5f30e6c97bd28b02c54bd68c482fca5e70e0c14783a307422704629846b0a66313a978c6a50a0d05b60b681a68ca30f342eac653027612ca125c68d02e20e1c28787150406146c41888330f8e1df443083230642069c0d486bf0d7a228403385990bee03742df8855233a1edc3c8824b053e19442ea8840a5df050417d52ed8a8e0aea975c69f030a0ad419d52e9903e1dea973c41925cb063428252e38efa1e22970c6bf25bf1e1444a52dd986e116c61f52db82f21a4c19144fb82f213ea96cc2af05ed4b5e1e18434a5ab050417e52d387aa155a968c4190a014b3e09b8162a59b1c5c1ce52cb83061412964c0850b6a10ea963c18106f94b160f480d488a7114c4e092c388d24b0626a8c3688a72c0c61492ad0fba1f4c26a8c3708b630fc229840b0832312495fc1730a1a4af634584faa5772c0c22f8c3f2576142c6248699083214140c6837aa57730a419e9258a573106428252b78422048c0df52b5883a020a959c41923594a2643187ab0f8e4a2413c41d98d1a1afc0ec88890f5609e2958c419255f06343528504a55b0804955c72107394aa61e1843aa54f1d843ee52a5873a09b4951c7a70fb54a86391839ca53f171494ec63f0da54a6e8fd81a8a5331ccc3b1810ca52f128421d529582e206a2949d25918514a4634c850490d71f7c435528f844214ca3b8c77d0ee14a3610b8532a5171dd43ee528983a60c8a911c80f0fd1486629786bf24272184419520390c21afa3c6c7eb0f1947ce4208830a3cb046c01151e38e861e328f0c7a704d947660ed8844a397159493e51b590be15028d9c0970045466638a917b8a1e14ba60ac7d110752a2607b860f0579228635e85610d7d227e01991b285670e44159489d8a36472a44dc3a723b1016e1d3805a913315848f048978ac24792446c1ff1511222e0158c1484f70e2c13d48878a464862442c38524250f061d383c090fb0e9c90148778062488a42bc26310ad21ce28e91f290d30ea48cc484b8062212a41cc72523c520be17191b4853708ac14d439f870a0e7a13cc38b04f10936114824c849708a412544178756105a1e7c3a9079d0bd61c482f48473089c11c4237844e08da11dc2270475104e1d58412863f0e1c18f427d871609f213bc38b04ed0a8611582a0853b08ac14e4825870a45ea1cdc38507350e661c28398872f0e141cb47e180620eea23fc3ad08fd0f461d483d088f70eb423d447d875a11f227dc51d09f513de28e84f68f0f1f843c347df8fc21f7a3e8c7e10fa11f163f087c48f6b1f843da47778fc21dda0edc83903b51e0e41c87828fa720e4412476190721d823bac8390ee9003e3e9800e8ebf1f4c3af47558fa61d523dec7d30f791d0e41787428ebb20bc3ae4811905e2042433c86910cd1ec643487b08f4f21a43d3481990fa2062430c88d1115208644688208f9322343e447a3911a1e8a420c89910811d1e44c8746903f226440f4815913220523e3c8990f8d1efe44c87be90bf2184439482d90c220b20bdc87702f520ae43b882a900f)) (q (ReplayFast.packedGroup 6 0x78c1c68d7902d238b40ae8a6b14d20d04521529da7da4fc41c781e303d60e349f393e90e021be494e9226a7f70e3c1c893faa7e337ac1c7839127ee38c49f893fb85aa0b247238e2927f3181415c53f1a7e636d46f593f71c62066c0f181eb037a0e349f88af8a7ef4fcc9fac38f03c607ac1c693e8a7e34fcc1c781e303d638c49f881bd15ee0d0456c53f38ad6489a9f8c38f06860d645b453eda3460e441c7934d1c5200e438086f907260e3411985450ad6095c7218e2527da4fbe369837ca7db16d47238701071e1be471886d505961acc18a8c20a7d7019c04851a38072468a9f4c1bf06f54f9e1c7838d06f94f9603a8254a7c70fd42bb9234a7c33034536830518454f7e42f8622a7bb17dc311527fa4fe12ca9edc35711094f661c3868d10814f5e3df87d493eb4f5c4fa8d0308c627e24fac46b08be27d29ebc9fb1a0a118468e449189221302304c60d0c114f5634686bea7a718bc31f9232a7a3192c09b84b2a79f026c9e6c21303854f2e020802b00be4f2690283baa35707e407891aaa78f192c09b820902c21dbc40a84b3278b0f2c20453c3831a1a9428152138e2a484a9e0c0af0162008a953c21d2669223644692a7073d4efe0b8868d06414ef61e184a8a777194c09d82f4a7730d9411f930aa76f143c0d453b5826e192c2584a4d88be2932624c35118914ece3e2883aa763462401182a505f547ae24b84c09a0f01d48f549ab9356119422f8d06a75f119422c8b42a75b117c59b53ab9a3611946af53a9840605cc285929ba53614ba629c20318a54e9e1848135274b193417a53a38a12143c57353a1829a13029cdc509147d4e661048162a6f3192c33b4b7d826a04dc5be40f181ea03c40fc5373825e06f29b8c1c3247a05fc12d53638d1a1a2c65f535183020db40de5345840e0d5c38b830b07354c161c7818103f14a860c08338a4db49b49508d2308c6341a950c45d08d234fa936ca231412116c4fe5243813a0f2421d51e580ae4c92664ca2708c2350a65ccad70a122b224f0d2f326a2008a4d5cd2308b234fa1e2c71f0b721a2c28486be856b4c1c65c83c527364dbc9cf9305056a33248f2846b143249b44f08377135627c24f0c2b523ca11ac1e28cb9260e4e6c9b7939f199249b49828a191356477c4f849ab93c2083c9c09243135549b645c926ca3cb332498383c5273e4e6c65c894523ca49b634d83710302492c36c86db0c0a1bd422a879b07aa106c95051e5a60e0f1415a8a1f273e4c146ac8cc9198a05e48f2833d24864d8a8f2d307078a33249cf91e52487178c9c691aca3cb4c1c1e2939f260a4dbc15a8a1f2732477e10a924899930ad498383c5273e4c149b781e1017202f405f93710ba23324235894523be4dcc9cc51df83d2477a664c1e103d2028445c8a19199227848efc37123be492a664c23f0d2605e413c87ad0f924e5c19189f1067a492215ad307078a4e7c982936f1292358c5118d5d041a0ad40f481e1017202f405f8c07199245fc0e0809d23c933261b8837719924e0467c42b5a60e0f149cf8a2326de4e6c65c92a9260a35744a48097013a490c8d6939d08360f5c1ea802302fa49b41b8924b0db60ad4950c63f0aad49b62f1825b050d490e9838d63041a301c5fb932319924e049ba8cf8878b0f1497f93a0878b4bfc1e24bf784b2176c9a243c5842632e49838bf7128a2f1c69d845b1a3e026c921843b0516331406a83c5180608fc05081e9015e02c41478023262e06fc67a80ed0f5a46fc3e493971ab132e698385b526f24e7c1098bf7178e34ec04d92430516331406a8c03047e02848bf9317067a1eb43d1826897ef4e84983939f042649b422f809b248603541458cb9014245fc1478bf7047e0cf467185d1254209e29d0d307273e084c6b18bcb1a7e026c921828b19920354603823f014245fc1479317067a33e4950c7ab041e1f54950539fa73e358c51184611a7d4e7e9cf846b08c634ea9cfca1f08be28229cec5e3017e11529b7d36f17954e6e9cd8a1f144611944fe539ba73611ac2348d1ea737358c2338d22a73311ac67a8cc51ab20d040bc9362a56b05fc05c92b4a3bf07848bf81c1013a477a99dc13b26754e5e1a09395847e4b6a9c4c097083a10ca9bcd379271217149c783710302492c9c881c4a72711ac68f539185ba4c529c7d1ad017e178c9c6d23b050d4e2e0db91b0a7134de49bb9387842648229c2c32326fe0e729c1c20f270308fc1a0869302f24a84191937f8f921f5a9bcd37b26f14df603a936ca6f710b48d6537981364dde1489375842a4dce1bb9248a6e3300c23589aaa6df2f1c2358998983f307c1df536d8b4e0962991c37126454dae10792a089f71a4c27d53698302492a9b3c20b242a1c843d587d5073d4d9699b818d25ca0ce29b1ccc5178e300c969c693189d314e0b886930a160c8c62981a8a5730f0c34c841925724a7c27f843103d212242e192d308a14d8608b812700454d7e4078480a6bb159c322535b808208e29acc5af04b54d5e08181fd034d4d5634586bea6a7051417b535182fa046c0df534f852a0c829a6c0eb056d484e29792130d794d2e24984a883b308fc0ec4c4f847e48546278322a68308fc90a533f830207028d9c1e7027e04f495b92f323654cee32982f2a66f1084986c18b0a094bde00d8130a5c3106497047718ee2) (q (ReplayFast.packedGroup 6 0x162a962c1dd2589514e395928ea8a3012c11b543980d250e2a27c06901be0674276810f0ec6469c4058415289b14f4240544b8ed21d6aa24c55104b5511e37e84fea88b20443dd54438d3213fa047c069011d50be2bc8041046d4fe62bb83fd00860f429fbc57707fa50ba9f4c48127d221a2918c59904c648c29f3c69b0da94cae2bc935aa4b715dc1fe858c9e5b10142f6858a9e1b1e5439b4f0790263c063b6810c9db301fc04083389d7719949d04eb18e3a0e6c753cdf50ced3a4e9668e5b8e8e1f5270fc201265538661768ea09c1303942fe84809bf30d145b54df58fbe220a660ccc1198e142c58f485990be21623c7c2a10f7a1e3a6f7c207073d37ae38e867711061f7c1cf4de58e3a0e7a6e6c35d1729011608787690fd24772007c22700d601140074dc189da12023a4c7490fd936c629d829e97bf190c1bf479d80825092123c38f0722091c124c2b7057200542a38232848f09249a694471bd60b0416b8de5048e3a346fa8e931c323a22123cde505ae0b041248b93269a511c6f58a69044e091c6e28ec91d5a36d41d685f50f3a394c43685990f2215e47694247858229a411383a7048e38246d88df90bea36d43598def0c4a166443687910af23852123c3a70df216d438086d505820e4438380311b9a3c042fa80df1b8236d43418e631d6e0984359879d17be21b45e78247060e2e1a6e0cdc11c3338643ce4bdf87220e4c1c68beb27ce2f7a6e6c6f90b6a1c0436a82c10e0e19c43418e1f0bea37347588db50d66396c1308bce9c3f188c70cd44310e937961608b93269a511c9fc8e1f1d4e3c3470c8f2684932e4c9a6944704924fe470f8de51e5a3c9c78693f305823a9c70ccdab1bbf0ffc0ae925e97270e3c1c8944484934d34a238deb071e1be4383838d0c263b641248e191bbe3c1c01880df0bea3a84169925b05ae3aec3418b931e41496e1c783910572151c9134249a69a511c124925b1b794d361c7839105ba4d3292dd25b05ae4fda92dc1e303d637040de8613071e1be4383838d1bb23656341867124b909269f6856b1bd64fcc9c882c105ae09246f78e5b1c9a00c406f8d95021a05746be4d958ed21fa48e742499b2a37d474980310bea037c1d38a69044e3a746c28579111601043f1918f0e661e4412482369b2b4fcc160925b1bf23ac406f8eb71b123654201925e972719c45c9862324e6043a92dd3f30582184c0f886f903c61c1c341816924b63c0470a8d9f01be0574200925ea4b70e3c1c6867124b636547048d750bea00ac201927c9b2b19c4018815d1b2a17d41ff927c9db3184c0f8838f0df2078c383838d1b8a3b642b593f327220b5c6fe8ead1d1a3b4c3418d8d02d219c40ae925aa88f511c2ae85651da5511e1c7839127f2157c79394458c0a0b7c15c53f985264fe416f8ede8b7f16642df54438fd6473a786c0d71e195106020840128490166020815d00b11e762fa879c848f29a4113838f07220e345bc8b89046a091c3c8543f860e0c4452c543d8ce2188aa1dc599112d50e62768414a80710142bb8043280550be021942ea86b15dc2f69434a86f0e4c1c68290a86b0fe42c5543380ba50c6923858aa85f10fc1e8542da85a00ac0138dc4a85b36340178d70a85715dc2c5542998c20c2466c4f0d81be0e3c1c88deb057e1814786542780ce01a472994011d85509601583bf240a0172a11c0dd1be950863f183be8feb1d043fa541f825205a2a0ec02b0fda1f943aa919700be0c2491a541b8eaa017aa0cc30906222de2a0bc0e50e65505609b93792827470c0b054118bee4f7aa07c63d0d055036021805ea817154432254098086057402f53f9871e0e4476f93f91ce5501e033808ea80b1fac1df540390d20174231858aa8030e3c1c993ff8b62020412e53fd8b321e429fdc59f08254fa640787f49c8f148405681da9c87254c18389569c7f4ca40d343cf8aee0f3a718c06f0b3e1052716c3ff077d38a61a88b889c4b2f641848a5c9bd70e3c1c88d7981ee183c15f4adb99f20c246354a6995b636d47128e2d14d20e3c37c83910e0e0e3471f8d791bd60b9c16e82e31c8e1a0c7148e310ce2497418a8c5f02423294182925a9af32b6c6da8e251c5a29a40f8838f03c60e441c680fb1c864fa416f82e51c5238c418a8d7902d2057453d8a47060e0d6c92d8639152d4fa607d8e3f15b636d47128e2d03e20e3c37c81e30e0e0e4c72386830ce235e40b4815d14ca295411f8a949c8703ec56d8db51c4a38b40f8838f03c60e4c1c68d7902d205745468a5d047e29226dac38f07264f9256dce2d14d207c437c81e30e0e0e3456d82e305ca37ac7238db51c7e1a0c3388d7902d205745514db59c7e36d45348adb05c637ac01682e51c8e0b5c7148e2d058215749f44adb9b6a38b4534838f03c607ac1c8838d1c62390c9fd82e71bd606f40cd8adb15ba2b7c183834524ba18e457753fb9b6a38c47218e2d071e1be40f181eb07221c1c1c693fb1bd606f40cd8adb15be0c1c341925ca7f7391c6da8e431c5a29a437c87071c7e1a0c338838f071a49749fd812114a9390e132825f1c854fee1c8838d27e32e8c1828b849c87390c71293ed871e0e4c98053e98bee03749f3829f0f761edc3b5886d021a0c4431153e7860e0c1494ec10d24e6188a535c571244d29a69f68deb253a38c49fd81f1071e) (ReplayFast.packedGroup 6 0x3c9444b802d005e32e470b48979e56225c251940d09323c12a06cf2b1dae15948ee87ed0eaa1f8c40591a70eb63bd40348a2d158217d427684110902382406b8e7d025213746d194871dd20f34a06548783e6149c382852907ce0bf4a42c54d0575225e70b94851dae15a444b5485833a21dc8e78e7d0fda51e43b68f05289f037c08448979c2e1d6c77a803b04660b04a2784951e091d6e44b8f050eb650ee24c8e16a463098ca1d519d8aa2124a3add19d1bba149c29283b3112e3c149038e7d0a521d6c79285a50852109c76b8f15003a21dc24986031e551d6e8ce8ddd005a524473380670a4e14941d988971e0a481c73e80dd04c63c540ce80910eb61da40844f019e021fb28cec5270a4a0ecc44b8f05240e39f406e8529085a01dc792842b084e3b5c2a285632461225e2928529112e377421680771e4a10ac2138ed70a8a158c8ce8e1701be48c601891dd0fda1db408682c1244d467644b8ddd085601dc76b842d1e4a158c1d98a2d1b461004291852926c2137401e89f50186016a44bd491145a521470b94871e4a3c54a498e670dfe1bdc29181e503da14940948123112e3ae419c86b703423304582833f074a2cb244bc1230252098c2cc94731e56225c42a919d24620c4c1c05493a90a385ca4386ff0dee468aa48c5250a52523e04085b1084d523630282bca90f149429485a50852109c76b8f1500ca02040178e67290e0eec3f6875f291602440d09488a917097ca44d4671d71521e21494871dad521606f802d290a3c942148ed71e2a067408487690fd20eeca43c3f107e651d47745485805a037c07d8475290a521c76b84a102121d9c4158f2b010a07940f685291e2a06fc3588517277a4eb2a43c02d01be0eb4a38922aa90b067478a40ab8032027a054c0a901561ccaa41d46b27e606faa3fc56f244d51f6192837ca8f3149c292946ea8eb149c292852907ce0fa42a58019084d49ce192837aa34751cc3694cb989463b5a53cc013084d29be32186d6946b49cc3124a2d9e2a1bfc37b87050a4a3a7c516868314f21b5c537837906ea32e451a8ac90a1628f251acf151d3e1bdc3828a2d0d0629e437f8a6f0dae0de41ba8cb903e6149451a8a9d060e0bf45414a358a52142c51a845f147532e60f985230e0a2b3c54f830705fa2a12537ca2d14f23cac74f8523197229bc5394cb985a651d470b4a6f8a5229bc22f8a7494f31bdc3828a2d0d063cac78a85230a4a468ca3c8cb914f2142430c8a7094f33a7c0f9870514f20c0c17e8a8aa8f32b445398619159d468e78a85230a4a4e6c37b8705145a1a0c7958e9f03e6149c8d1947915a2233c56786b51d7204bc1b984e9277a2a7c903830705f62a12a3cc5230a4a4e6c0f281ed0a52142455e812f037e026c2308966a3473c54291852527361bdc3828a2d0d063cac74f81f30a4e23345658ac90d6a3ae4097837309d24ef454e9207060e0bec5414a2d9e2a148c29291a3145a51e4a3dc64327374e6ca3d8ac50a1e2b2aa3dc50b0a1a2b42a3cd1a3145a3a7c78a81e503da51e409781c0a8f307cc382852506f20b6c1b982fb28f22a0c54e83070c7a2b22a3cc5230a4a51e454f8a85060e18f456754798a122a9454583070c7a32e2516cf150dfe1bdc29181e503da14945398a710a12142c53c8a2d253e1294a3c51a39e2a51f4a3f82c10ade51ec16091a2a8ff0b042918525273615bc9138ddd033a4c5470b547d9e2a51f4a3f5481894a385aa3fce9f058207cc382856f244e37748d18e17033a18dc51e830305fa28baa3ec2c10dfe1bdc0f281ed28fa070c9f986d8a8fb0ddc1b882c11d3e07cc38286370c7e18bc533947b05f6046c15e547b83ca07b4a3cd227037d4c5e0569316a8ef51bc25454758dfe1bdc309946b0da551ce01c91a4a8e3488408454698eb21d3a560cac103ee149c0f2852928d251c4a398d2d08c20354508547383ee149c0f2852908be11ac06a8a00a8e307dc291852703ca14a46958d4d08c6035450754698a46149c29494691a56353422d84dd1a1951a678a94690a46149c294850b28e234b45a4845909ba026c4fa54718a4e14a422f846509ba33faa34c5230a4e14942948d451a8e117c69454638e420e62560c5230a4e14a455a8ac108be2b0a92ec20f06b64aea076c0ed092537466ee94610abe51a46e1925d1b6600c41df87ed0eda37446eb819f021e0b3c6df4dd18a4e149406b80df01ba37446dd860f09254dce075922ea4bb51ac6ee94691b861bfc37b81e503da1c14a3180311b660b9c16e8dbf074a37a434183370ce24dcc92e546385823774a348dc328c2157c6df83bf0fda1f943b6919728c619c46f482e705be36cc6dd80dd021e067c6eb546f876a481aa34d46928c2157c1df87e30fda1f943db876d232e518ca378db31b7e19a43388de905ca48942f986030c0a37446dd80df058a0a7c184810ca8df5184a34855f077e1f948cb9463094a37a43388dbea8db4f2c6db546b8ad64c52a34c0311b66519e2b5946585c64c52a31c55f1b6e15e42c69461880635caa2fc5c70b4a10caa2ec7150d85516e32581370e3a0c441cf87d90ee6206443d816309660ff433d54598d4a063419c52bb8e2e1a2c95d45fb8bf61a3415053af86de492a9d6d3af275a2cba9cdca37273628e2907c0dd0bee0b34086920f0541515e1dc945596e6)))) (q (q (ReplayFast.packedGroup 6 0x149459f8d7701aa10140cc4cb9887e340259fc08503ee07942928529080e380c6bb80d52819066606689f6819700bc0cc80cb01192b9e3bb86ee958315e471a4649875628b4072864894f30334a1240ed8a4e1494076486f81d60af2413c4a3010a10ca3abc5791c7914f62d385c68937021400181e503da12947098e07037e01a429e8e1d14f21d5c413849b1c02157c01791dd0fc61fb43af8091034221bc6fd48279c2602140f281ed037e383427685230a4a2b9c5df81a1274637ec3688bc28eaf1d5c40582df1be628b424b8e0c8eaf01a43ab82e51bf60684048802f104d29e62528e131c0e14f470e83ab000629e43f18ac105ca384c042853d1c3a000c1d58ac10da2159c119803b28bd2b062b38dfb04be37c45608233007635dc4458e0094f3159c8c78a791bf6097c6f88ac10466009401d8df71aee37b47008403008215e411c855f283a4772560c5a70ace190c2e34a79901602140f281ed037e381c709886f05b637cc219849b1c1a28b62768e0890df1b4440591a70702125c70684ed287238242cf8df3064a37c229ec0030a4e14942ad886f1c1a126c3018e01092600bc8ee80150fce475429e8dfb11b315bc411486f8b2e0eaca1c91a70fc648ac413c4a11c01208e172823285c3181407582e105791f4633492348a7b1adc132886e808f13b421f84810a7a103a001c047094a385c0018da302ba3a7a3adc04b0af60f4239fc5f5146a4732023cf2b0dfe1bdc2918525008e3b5c39f8f15092a3c14215842f07863bd479286d309da1ac49d58d5a8e7f011c76b8da31e2a37740fb852303ca07b429484a31c2e06fc0ce80d5019a25d44bd8459078625ca324c80f0e7d011e74f8f2b008e00c470b84991e0a17d40178ddd000a159400181510dee148c29387050d0613a41f88f1507721f8c3f4880b10be12042768ef5085a3c943588625061e18722fdc40909d1011e2fd804701f611d41db84a88477082438d852f24ca19ea070c26327d5011e79585fb0bea1d6c2b291dd0fd2217c3f6875f1c2e011c3e88624808f208c70b8f2b0bf617d43ad856523ba1fa441687e31016463c1db83a7000605446b786ff0dee148c29385190a4a14a4160830f0c323c5427684f11dea524473380e10a2e06440fe804708fe354406b86d30b8629e40984047845204dc325847902c21dbc40a8747096601ac023873281c319a400181510a46149c27493c700061c6c1048d6f0a3211fc00580e102c21dbc3ba8747110219ec324864d1c8209c411d48239c2e3cac2fd85f50eb615948ee87e910be1fb43af861d0fa33c54292852909da14343588ef51e4a524421685a5084e399c6ee8065291602422fdc75b1e5615948ee87e910be1f8c3db87ed000635bc29385190a4a3c141da92071cfa50ec007c5f70eda15941d382cd10960374312862303fa05cc2fd82a1053e143427c8351026a208c41387c10fa21e1c9d3800f26151d6e795856523ba1fa442f87ed0eda1f8c3db83a7000635bc29385250eb63c141da92071cfa08ac2fb8f150932385c166884b01ba188c0fe8193053e1de428786248ef3148c29385190a4a14a46a28d3302764ed405488190ef11d6e3ad8f148ff704dc1048715250a14ba3adc0031e5615948ee87e910be17d43f1880b08f6120406f87fb1e4a15948ee87e3101617d424080df1c2e1fa442f875b0c4a1ad4a44475b9b4615948ee87e3101617d424080df1c2e038c06b800d000611ec09b8e090fd220b43f6875f1ade148c28c85250a5232e43ad86ad0d6a186475c88d909b6356469b82090a1e05845a7876f03761d1c6ee80a50119236675c82c11c2e000c0a885230a4e149429488d90a2634540c883f702623ba400883e891b3082428781610ede1dcc3e387d906424d142008ca916660da4669475b905a217c2b283b702a2148c29385110eb6187244bc66909d11fee2b283b702a21bfc37b85230a4e14942da86b10da6356c312861d061e1d6e33493c709d1000e3ad8ef5112e165c46c8ed71e2a2b0478284ed000628b479585f50902003400284150ff60f02001c597101a203c3ff87e9082a000c1e04a2da902236476b8f1515823c143ad8ef509da225c2cb803101be0f043f187ed234e202c3b69439090204346ee85f5058228b2560cf15112e236476b85270a4a0ed49038e7d0932385c01880dd07821fb43b68109021a067416082cd1bba28b6a3f8f2a91b3128479584951e0a17d43ad8ef50946236478a8e17100213b406f935e91b3125478284a11e561d6c77a88970b6a28b437f86f70a46149426e8f150da613b435888d91a3611646ad48d98b2e13b4207489791b2225c2508ed6912f236444b8ddd1e4a1d6c77a8497094a3c1470b8f1501be00c42768ac123ba14dc240881327e61db4160810c9583236424b8f050eb63bd478a84ed094a385c01880df145a137c79287e30fda202c3b68481021a04242f982c1033e489475c47418e821fa246cc8971bba3c94516842f11b204a49f948d99dae3cac29385251c2e12a401891cf076a481c3f68e7d0eda0374166810c912f225c46c84971e09236625084a51e2a1d6c77a84ed145a02140f692b71dae00bc03483ab1582149c29285291c2e067406f84dd11b22cfc0848b330ec60f343998ee9007a0fa2a06c0cd087e280a44bc8971e2932e61689488912f) (ReplayFast.packedGroup 6 0x5244727873584c218762f68bcc893b079437b83a50a4a2f0c6b08cf1093a3a2c1a9812f189512760f987050a4a0c1c17e8c8e848b079437b83a5007246942928245093a2d446b08cf106b21cd4745449d848a079437b83a50072469430e8ea31d16098472794911d2213b4218849d1d291876291861d0a1633dc6b383590e6b19c475f461d83e61c145968b5d060e0bf4588459d861613ce0b0928b073504e670980071c3a04e471186b10dfe1bdc36980491b66000c382852909e61674285861d013637dc34186711991187671180030dee1c146fb86830ce22d722cece2300061bdc38285251bee1a0c3388d6089e7388c00186f70a461c146fb86830ce2359a206cd5f16b5091629185251bba2bba09cc0071c3a01246d980351c261bfc37b852303ca07b4292947f246e0b946f98337038237ec36c86b719820c546f8807504aa0a2c8de40078092001c6d993f3085a381c09c8245081a388c00186ff0dee07940f6870505ae07046fd83391bee0e946ca440d8006388c2ae8df10b3e08a41d58d3703e61bdc29187051be617dc41e91971bda0bec6fb86830ce20bb42c6858908ca324a122c0491b6610b470381391be2167c11483ab27e60b0401a80031a6e48dc1728df31bf60c5424b8e0d085e09142af8e00848b03942fe878e82734fcc2b586ff03da169c03a825b048a0cdc16f8138848b169c03a825b06de171a09cc5a70dfe1bdc09c40078ad61bfc37b9467000e169ca3981398dae171a003c00709461032003d46700060e9c2af83ff1ba204e49f9842d000e001401582c105ce0b741228ef31cc21d5c75a8f1f1cf2167c2fb83150f1d09162af84f30932166c1dc87e31016091433885f51b823a42279cdaf0abe0ee43f487e510be465c8dd440da8ce07b437f833900061bdc3828e571da2372475793f305ce0b7477186830dae39d474786b5062a19c46664139a8ce000c59e83ff1ba21f8c3f487e527e610b4405885f232e0b0417382dd02721d5c74d8f1f0ce248d209cc55f02721264122859b0ce217d431286b51d15091677d8f11145a3a1a09cc55f246a14ec2bc927d1c95012600185250a520124a4881390b4a10a4213801300ca09142ce840d1cc2395ca338b3d1ca21fb40d0875f012202340668a78881b103429285290b4a109c00984292922000c2798b3d0fda1f943af91970c3a501ca338a788c3b0ffc2af946714f246946bf8d870b2219c46d744f39da2519c757825f03424fac3af87ed0006209c279440d8852021400181f703ca07b406a840d0ebe1fb459e8ed128ce033475781c304be06844b4440d819a02140fb81e501aa149429485a5084e01940099407011a097c0c880030dfe1bdc382852528ce469475f8eb50dae1a0c74586711815091604287090dfe07dc0f281ed1a6e37c4700856b07fe0e9c2af802f077e1f8c3f6875f1aee03540669407011a368c119840d05ae090c122833b050e267a09cc61d009252446f8884f0006384c04281e503da06fc2cc82631a6e156c39e8e23092e12847068e01005e04e43c68735113617f418986a90d6e37cc6fd82df07011cf62cc8263045236a43588e01092a38341d68e028c3b012430e884e8cdf2dcc91a461d8946000c2ad94910e7a19bc7308e57074e126472e922b0fd21f9442f91971c5a17d430e4e2da922000c733923527c60fc4a3a8e588c3b1ac430e466f8946000c24c8e2d0cde000c25184991c5a399c2ad878d0be6129478885fd0e6a3a1c18980eb05ba0af2733c0030af21294725478d874e1664114878c9c5b1664114855b1c5a0e9c6d487571dfe17d43c6c78d245538b62cc82630452156c7668ac11c5a3b4239ec4a30006156ca488499094a1cf472b8ecd15823b44771822904c61664716c3ad0d62380e2fa91b88e7b5244701873d1cd619c47274e0387e20fd420194751b251cf62cc8263005e156c39e83be9b530e9c91891d72455213e0018e1d109e157c2ae8eb91db9213e42780271b51213e00180491c3a380c73383bf1dba3ae47018e2d109e217c2b884991e1600e42fa823305823a7c3114e679c3a380c3f291971cce38b6716858d1d4619c475cc4a71e613a7e3388ea29cfb17d43114e67810a10ea716c5791c89385e00e81309c070fc4a3a8eed07ea128c76e4d5f9abe142c6b24ddd9792142c5e14da39c2606846fd4d7f8a4614a4231846b176935be07581309ad72dcc1df4b3f880621f259ec55f1c592b9e201941c94f3362c12f8d7e904f157c2ae866fa8e63b8a2cec02f004e36422cdcf110ce23a5229fc5a704b513ce042800303ee1bdc0f287051c5a51cc77186831d1e364406a8671019a266224dc20f0e460e7c8f7926e881b0b5c1728df31c4608ac9894199808229e209cc4031aed032e3be88330a5d0126042800303ca07b428c849b104e384c7038d6b037e388c1d580690aba0664700802f23ba1f8c3f687e5231e469c3aa875f232e34dc02484150a7e166c2ce8ded1aee010420180cb0e6648d402f8239027219ac338866f15ce0582024cd370aba00bc8ee87e910be1f8c3f783ab1ad6149c28c852509da13cc70683b5240e37cc11585f7167e19ac33787910b361034422881b167a12b425883f500920f4259ec5230a4e14a4695850b167934de2bc8dec967f17dc31182c71bed066600184951c1a13b404281f703ca)) (q (ReplayFast.packedGroup 6 0x10047034df7840637da6d1c50b1b452b062b38ac09ccf00bc8ee4e5d8ab650d2723c38b1c8d39660a482fc9bf719946fd4e5186b24ab2248c65d0921393e1a893be9c970dcc8ef4e4584024b32412c7231049390639492449c7714948c2400f801e390271cc37d0706060419d4b3f8abe2cfa71bc41d01721142179c64d05e538d62418e3293eb38ac4fa4e338306140a717c04f07d138b60f381df037d38ae7158e2d08ba11a469c4e2d9c56281422d8a1c8b5316a42134e2b88ce119422c8a069c4f15f41f54e23809a07e270eccdf08ba3352709c213016207e2706ce0d1c26381c1fc8fa49c27384c706c4011c19384e7038fa09c1b10141fd915c9c0f0ffc1f98fac9c0714a405a81f89c03081c0b04dfb892e4e826fbc50b0a5d37ce100820b040e252a6f8c4ed145a14546f6c82b101937a660180a3143d378e2ed85569bbf10646eed2e10a6607740f085050dfa1e6a6e8c2030e464d226e0c07504b536de37a86fd0da536ce34d82a306de0cdc0f382f69b5308541d24da382e635ea6caca0108be28426bfc203034d35ee10181a89ae708049874d6d860e0c145674d5f8e364de269bc5f7053d332622f8ba69983037c06e8e769897149c29286030925302e28492ba96a318143224b3d8ace169c560488ba6f2146640a887881db159c91286d10aa2171a023c71b2751003e0038e3d0a32003c07d84a90326146471a83f50ef2157c1df87e31016469c0078e3b167a03b40238e3881db003c71d85191c6a1de40c983f50abe0efc3f191a710161fb43b6875f11161f9c8ea87e5232e0ea43ab9491085a03b47138e450b2615142a880490bda16f42fe85870d521adc71586691c660b6c322488b967a14942948db7033a043c160888b0ace225c71c85a5084e29e60098232912f13b4a269438911736dc7228439292203847134519801e38ec2508e3d01f6064c0f281ed07f2146471c842b1b6e06fc0ce85230a520f0c9d68b348a331494294843f09da4ef4680400f801e125471a400f91160fc40c983a90abe1de41df87e910be1fb43b687e30f6e149c29283b5240e38ac1158475167a35b428c84971c7a392c16685f7001d222e0c984951c6a157c3bc83f5092a38d42938525076a481c7158b3d0a46125c72582cd0bee497c93e8151112d1f4600e8015013d1de60188006832f00a4a04419383261574725855f094238d20c9cd7b000e1de40c984951c760ebc3e88e4b14f235ec0038029007615c459e8e371c7a101c0cb94750ec638e44058dc08fa312840c94197967a043416082328327064c71d8497032d064e71a8d7b000e2cf43e88e2b1116064c725488b8ade38d41d38d7b11161f8c3ab87d11c5608ac2fe87910b2614a43f6875f0eda202c3db8403000e2cf401485251c7a302c516815d02a638e45a8842701da040c0328db71787033404647d19c6a0e9c6bd888b0fca465c3f4882d0fda1d7c0cb856f05be18145e187d11c7a1914354851509da38e4a488e271896489c3688db710ae3912625d4910dfe1bdc0f685250a521b6419c85a5057a00742134bc39af6001c71a8403074e222c3f6876d178615bc0148103181638f25e1c56f167a00a40878bc31c79065e7258d7b000e065c3bcc15d1c5d065e71a8d7b0806001c59e925f05a638ba0c9c3a711161f8c40587b708060b346ef925f02a62d42007c84b24fa497c312829f0326065c007850f0ef1302e59e925f02120b045e1c19d244e36da3e8cd7b08061d5c3e84b7386e21b5a5a8c5fd053e11fc9dd865324fd2cf606f80dd167a38ec3078e2a967b149c29280d701be124c71d4ac18da2171a53cc5270a4a17d42fb8e3b240e38aa3abc5790eae35ea3c6c01b05751d5e00385791c5e2cf47258a791582100c015878d058214d40ae856f092e0efc3ab8e3b0fda037c3b68109033a489ca364a798af238bc53c8b3d8f1a0b4c0034a798942392a44dc031077e1f8c3db80dd053e4e9c92f484f8e9a1d92413c7e70ff347542de478d8af238bc3c694791af6001c0148e3b01be1fe23c6c5790aee38bc39e8d370f1a38da3fcc15d0af214d429d8ddf021a2b043b584a110ea50f4725478d8af214d42b985270a520f9c7158d7b07e2101c06e815d24be2b0239ec0fb000d1cd68c7874a8b3701042c68793046d091603a825882731d543fc40ed8a4a14a403b8426809308a42ad93fc800f1bfc37b80070272468c09c8007009203b41228dd71bc61ac4a398de8848b07cc38282fd00721bdc0f291a50e6a151c2cd803905c6091239ac0390dee07948d2931505c6166e1d2859b1e623c7c35b8ebe8b371cd435886b51bc6166c75e47359bae3c6c3598eb50b370b8c0dd838281db04e401c80070092000c37b8705234a1a0c0768f1f1d3619c474d81f30e0a0bf471e8c9b05da39e424ec0eb05ba4bb49c840ed8dee1c1401c91a50d06000c0f980ed05c64c542ac85470ae20bf41228de91b9236dc6b994610af2010443e8dbf0ce2507464d42458dfe07b40dd838307020a3c61f91bd003a0aec19d40ed8dee1c1401c91a50d06000c122849d01da1cf439a8eb31e22166c3c647358006148c0f6852909da1cd475f86711ace350c9e78461144d1cd600188271e623beca4887351cd5209e338878d85a204bc229473d9d163a5439e84ed1d2103b6076812f0a8e4c5239ecea30006) (q (ReplayFast.packedGroup 6 0xc3c4ab552d86160c344b2552b88a626cc1888950aa530a8ca2683369c871934183923093a7274c72183110612271a4e9c9f112ca0c144e95527aa4e0d5c1ae896caa4f26041aa89c2aa4b0f84028515d83fa040c8ae532983a24ca24e6c64b1399387670e89ecaa470f5c0285521861e308a517ca31060e28baa8fca8d060e29eaa6cd51f29b22ab2a8fc46508b62ada47dc50f11f5547638e839aa9970ec4a65551b870e09f2a8cc57d07dd545e0818b06a9970ecca659515816a1142a89c71b0e3a33ca918c71d24611a3e37e8703091a1a3aa40ca87060e2a8256dd48115b5544618794baaa1f335c6918311155d321e325864d190d54361078203041228c2a85ce592761542600e82bca56f4adc61355078afa0f9aa82c01900224624028550385924372a80d10f20920b3486854ff965a142c6784c73955a0c4468f48f1826e04d463942b39cb20aca469c8f111a6114c18888c491e323c448b830f118d53f654f81fd164d13ce09b84f2a9f70c441868a6ca9f3157ca1254f7826212a2a7ac30d18f153ce38e87211a4553c662a835d1601534e2b19424a65308041aa94d32652068aa77c6fd0e061554308848d0045532e2a794caa9db45b41fb9162a9d7181491454e980e601c40fc54e7806e027aa72c0f3064e0adaa71c04d07d553862d58258a6770a5499d51b580fa07e2795c2d70675048609092529c8f0a4c8f44c6d854651349d747b398da4f52347c62f0c2109f628d8f2b1bed08d6326838b015a391c3d98881108a09f478a86770d1e1a4411a855d2369528e30c871b29455266285817311393abe1c494988197143c0658eaea9bf16ac12b54dd90361f72a6dc6311b6d504e3258137282619ea3ddc7bb0541536622f8aa6a9af00d48de54d58c6218428f7c1350c9a47baa69c20106aa0e6a247c48f0c21534611e833a95bb0c2c229433f867e2b641a18b68867f0d5419f8adca99f11d440c93b49d7b0cd475e8336a99b062412c53138e2a040c2879312a99320d42975345a9920bea753c311268a186475354bb8e22080ca5d54cb8aa61792a64c1e70675531e244841909fd1eee02e87530f7553160198130a98716842e354c183020db41518336a97f026c0e254bd8dfa1bd436b54bb86c652ea989c1fd0a5e20d441987730efa4c4c0b054bb8a1e1864a51d4a30a5d378e2ef8de2a9730aac19b54b795d60d745e654b5860a2e1aa59c30b09e552c61b18ade89e7081c27954af8dfa1c0c24286330c2152b62c2867c89e7040c1aa84f2a9570a9c17c54a98dea1c0c3168682a8332e5c1828b7aa7e350649f8460f876a183c2ab48c39186155a471c8e30aad1b8615382fa8cfb0c1c78a46798cfa1b8433c54a7818207e2a52c20312e1528e41a883310f6218433b86e524714b7e34581730d7a4b7c0d354a1826e49f2a4fc7c90f110c7e346831e91f723ec9ea548b90f6218430c948aa93b5274188830d14855276524830f16d5526e1ae8ae8a93305c48dd5497a82619daa4ac2a323a5088e1119334a8bb23eca2e5493827612c24c7c46b08be263a09cc13900b9522e35d86e50ced52260818160a90f1bd43818682a9030c441828c96a3cf479c0b154758ca612caa36c50f06ba3cc2a30c0fb0951514615193aea89b079c17d543d826a0bca39bc05d0e9a1cda94ac34d25291dc60818770879b0f3432584b2a87704d40b0477183fa1dc40b051b5a36a1892a1cc35f165150d68d8814ea83b116c66f540d8c9a0c2433d540988b611945da51c3a386058a359c6b70d6644a2a03c48309d14ff63a9805ca7af058c8e18676a79f053417e53bf88ca26529ddc4011f854ede4df845d18794eae14a8988a7473f0c8b383f722dd4e862bd9450a6cb11a422d898ea3e703cc8f9535f8e6a50ba9a4c8210fad06b60b98c5726a906ae0d581c903594c4e0e881a6a61f30f44df846118994c2e34184e8a5f3335c63b8305155d4bb697692f912a20c0c4a952f986120c3c4d752ed93a6114c1808964a59b4b342298c13061229d2966d2cd061e0c0c54352cd992e0c0456952b795420c3c67c52859652011c67651d185b6474293fd12b1f1a100c88b527d840e4be28dcc073237148160c6833aa38b48140314e9f8c9a471474f47938af250bc3c9858aa48b186469151a58e3a081c8d2523599c211846795231873637d433d522b8c324de239dcfb11f8a0fd47d4417b82f61cea903c04f09760fb28f9c327057947be3b987c110f60bcc0b082cd0ced47963a5805ca3af1c4430c8676a377193409a91d881570044055515fa2be2e1417f8ba2a37306cc04f4f2580663c928d9cbb106222e5a8d2d3a727ae0e6a8d1c307148918ee37a87030c761a0a8c2c32b04b5457e181830d16f145760b081d103453eb607582ba9f4b46c40984fa187fa100c8af4f31a4de47bc4124f2da48e0172795c69323e53c960dd8131003a027a78fc0f109253c56326867a9e2311845db4f0ba40a21f2782c87b10c93bee3f58b3e972b3bec1ab833f17293bee5c4834b17493bd607782ba9ddb00ac2018041285e3ba639a805c9dc7084c0de4edd8bee03741504ed7a8aa0efa75fc0dd1a6d3af603e82589d7325a44c48351133519261158648911b082c44642b38aaa0aca75ac55d28793ace2ad8f2c9d5f080c9db4e9f840a4792743c6a526c939ae0ef91b29c0f) (ReplayFast.packedGroup 6 0x6031800100c155d6172947e8a2b473caba8514ab4b04ac04e81c4ab47169421355a187ce541c905c57f0e1905fe08f8113072649c40fc817f24154ede9db959f136a116c4db559f88d2118c61653b7a76e30d2acec04d07d1566e105839cab330ecc1d785530a92171c2184df99bf2113aacbc5850cf55656ac98b6d172e0d5c5d95593ab26308c1ad8c38ab270d4c1b08cdaab231a34088558f8a86152c2e3558d87ce37e61f6804d0f352da65b48df916e9562e0ff8365011206b2ac4c5a30b8d4e1631b86828397190c36d4111868208fc39085d1022209e40e581d3270904463d687ab0f921f5419181c92555042e08880050215561e38f871519f556165938cf70a1a33aaac1cd571aca14345a94a3d947a44541f9911a80b300a402c51118d364442a96c2052a5953ae16f94eaaa271c64a89537385ba4dca370c65f0dc152ae32f94aaa87b0c24a1e55818d324b2a248c665279d051e0a38490a6d30dc49b451ab876246aa3c7c22b0f1d55fe68e8d170a162cdaabec71b0a5d55ee03e832f01e6063aabcd23b086555de0b1928b072d55d641587e6aae701fc27e818eaae30674087800d011955be1109208aad755ac5604c85826a04dc642556d854649a2664cbaf19922eb2650c4b501f1316e62d8ca0aad721ac34755699e72100c7fb5567a9b22aba79fcf3f07ea3d12ab2c40307ee45c2a2dc20728b54fee03793faaac731b45d05561843e0dd492451e380823ba2025c04b23c5557e033819d011955768c3926aaab7159492f4a6f86ea29baaacc5f50c494e065568a4b15322a3c52f93811555555e83584011eb112de25b8f6907fe3db225bc405096d5546aa88f9b07fe3e42aa8c405080244e2540c307150147de22391f6a38b21f401591c4aa9f00c48e54235846a553a650cca1164d553e37e86f52a8f190c369550daa1a2c845cb834d1939507eaa3941eaa974fc45244ca199420d345cf55439a460c1c63b550daa1a0d641a18b8aaa1b2b841a08b14a9fb04a492b54d5845a008a631c30918c5468e9f891a314a944461b78338995305cc0b88ca8947b0ffc1fc9110945f28bc51e54cb8f9a1ec498b54ad840e0c44560541faa1a53f2636cc6d15d60d0458d4a2f862228baa0ec23f262d46ce1078207155935b66b6954306222a1280bd1b314953c161038201146535fe0b9850b1afd2f9e37e870329a92b06390839e922731dc22f8c70922332441828acc8bcb0fdc80b42358516532c11a8219283d12de20090c8846b1bf437a823506f229ba11ac28b29961c0c560823484fb09f425b846508be333a25bccd708b2338213eccf3283a335211ac5c50516168411a822d2996190c1e194bd08120b8c2be93bd0bca155c246844707ae008c04a8432846b552c97e84b7051e09f4aa585c525fa0a2ca6584b7051e16d42e489112a9e08d4232845f199e190c6f194bd05ae52bc274423595b6190c11a94bc92232a7c63483091e0909f667c8cd908ca33d211ac71b0412146c1b786a905821bf42e48be718d6244c4888ba11652328c1c5864d026a05c411f827d046a33b4a568ce09e0b33cc6348cd50e321614782554f9542119454c4f059e2a3c142f844b7896e0de404d9532896f12dc10c828b2996507ea0f9553012a02648c3554d90ce17c262dcc5b16320d04574468f8e4217c225bc28b096e1684a6585c5078610242be85e5088e0f5c21980950132008c2ab868f0c860b5ca5e554b8dea1c0ca77c6390d0552b6a638de29ae710642284c6d86b20d0c5c84c5b86b20d0c5c744b78e06552c25b86f50516190c34186fd0dae0b5c2e294cb09d252bc6f189aa95830bf43849552896f12dc2e295510b422b0414594cb078610242be85e507ae111c219809501320b5ca778556896f1c74147954b2a8e1c0c25b839f073a0c446b994ad18da553a25bc6692a961c0c25b93cf09d11c2604a8099231112deaa584b718b61bf437a86430dae0b8c37e86f50c861b5c1b7828b05ae1c226b9c311060e35ca25bd54b0b8a1bf437a86430dae0dbc33484e92a9a0b8c25b47098cd21714a6585a10e0613a4a5784b72aa61c242858de30bca15f4260849509063834aaacd0108be345a384cde3275912de3858709085e025406880d3095203c425b8483031e07e2a66d269299a492a62dc7dd0f0620dc3ec887b051e552caa385c524de55441b78c5b010a55362d08ac10516532caa982e305ae19a42d0870309d252bcaa68495098215f42ab555383be07bc06a554d8faa1f1c3ec887b095212d42418e0d2a99554637e86f514dd5536aa69397995634549cb8becaa9f0d641a18a46a95b28cc51c8465147535ce53f8a8508ca2a1a256c64b0959316e38e852f2a9e35cc62d8cab295a330aaa7c71d16162cd4a568b52aa9b1c745c08bad295a2f12aa5c6f5251d55262c285f0aa8f5434103820114712c3e34581730a1a13e251ecb0f060a28f2aa2c7df1049550e6b68c92aa8314349aa49ab9356358c69d845b1a3d2a5654a830518bd54fe56b8305193554f62b38b5083a30bcc0e88320aa771184667553993e60d8c4d9553795123aeaa9ac04b0471470e09b91c326f154ce09781c4a2f71c448bd47b38f664c22a98c0a501462fd29edc6190e22082c18693db2a5f37d49bc552d840e07f44b84b258a122c92a90d521153154aea95952d13e2))))) (q (q (q (ReplayFast.packedGroup 6 0x140220bc47b04ba1bf424184fe84bb104423d83cf1c9211f4290851d0a3e146c49d8d451a5609743f886fd1bc6122420b850703d211423f8c51f0a36104412e83f10a4234ac28e8d45127611ec1e78e4908fa1e6c22781e9080e0f5420b95d5091214142d1855684bb147c28d841108f6148469591ad17f214746a283cf1c921fc43cd844f017202f41f6854b255e32ec12e95d71cc91fc628f851b0a4234ac28e8d4512761bf46f1848909fd104626b841088db0dd41d2441189aa130c236847b1bba11ec957888709860f3c3758521039e147c67f8d2f1966337426c8ab5062248c4208834500ae34c497e8a008d3b1a74350855688f7148428f851b0fe210644008d2b08f6135c697447b879e3c4c3f884190a3e2004290851b1a56221c66e847b244613647818ab5092a0c4476a8401082120063f883cf1e260f3c241847b1e051fc623684c30a3a146c23687f10ffb131468a47f1879e3c4c236847b1e0612d424a83f39dce0fcc76a447b879e11f46f6847b1e46203c214842d0fd23b546ed85138aca399a288c6eb039e1b8c188867b1bea2b02237c0b508a911b628e851f1a8e147c28e851b1a8a221c67385211a520f3c37581cf08da3524ae884d908d22afc506831125fa48c46a5835d25fe2d12236c51d0a36147c6a284e128a6342c2348a0c882f0fc42038da11daa3c0c01585651e5d104637581cf03ae1b8c8e3440f85ae08ca1e7c40f08fa0f3c25184951c223bf42fa847b101621b4ae98e98879f0f3c2f6847d0a42146c208840508d9104623e83cf1bda365a207c47d079e103c7678ee108fa38841e7440f8aba0ffc78743cf88fa1044207855d1db60ffc1dc87e30fde202c1e7847b1dd5103e20888030a223b8420888030a2210b4724847d081e3b3c762851d0a36340472a8417100220b4414440f9d9e10b476285210a3a146c2c985a3081e20043fe880f105a1fc4402847b0a260f3c2378ecb03223b0406184b510211446216847d0aba392428e851b07fe0ee478e87e30fd2030c3f7880b105a0f3c23d88091de23b9477785130a2212d40c886a92b122046ae89337101b00d404f480987fe148428d847d0aba0ee43f4882d0fc6469c724851d081e105c2c98d010b8e397c3548510900710444018432879f0fe41e74803900611f41ff855d07721f94402881107fe146c23e855d07721fa441685a51c921474414480388fa104428e851b1b8e3b3c6c7880d10062024405882d08f6144c6ff8eca9053144435485c68823369c2178429082120466ea880d1b351046208847c901b148428d88108823147428d84a3092a1044406847b1b9e3bf47778e0b10520674400882d0a251046290851d0a3e146c3ff8de11b96104420b80651b724db429f91ad255e34cc2618d289bc320ac3ff851d0a3620a47788ea91c09369e23e851d0a36369c6f08f190946125470d8f09033a3ca423d4811880a20426d3c47d1b4e200440791949b4f10ac73484051b4d39a677b84171cd2148428e840f0b263402aecc5a50aad575e11f8bba90230334237459f902221d220bc5210a3a01bc2cf8416aba70b4c75a4d97892a365a8cac47b092a3c22724c3c71c923b54724847d1df23b3c710856b1db537fe0ce84991bfd3406290851d0a3609146e091ad255e34cc26a8d009c43148428d85ed08db11b4404882d1c41392623e8ef90ab246542b583b90fc63924aeb4f0f9e1e574aaebc7e30fca1fbc40283cf2ba63bae7848eeb096a5744aeac4310832488aae9c5210a3617b423655d18a3a147c28d8d0b09aa3512911c5210a3e146c67f84d51a5520a6290851d1051465623e8ef90ab23684789887d0fd220b4710856b1e453cbe1df922308f53c76290851b08de3c3e3f383b89df33be420083ff1b413be676a8ee1880a363a23dc5f50a3a147c23d4ded8a3a147c2fa8e211bda11ea710c51d0a363882724c5f50a3a147c405847a9c431ac42884dad819a572a23ecdad08fa3b826f3c07100ee1e6a1e7c5210a3e0f3a414c069082111f67248e211e3a379c4148f2f0a42147421584951df23c3c2cb840f232a11f278ece491c42147428d84951e3a3c3c0ce847d1e5337b42894ea9833a144a23ec51d0a3e037c23e48298a42147428d842f1bce10a478e8ef9033a01a42898411234e20a2724cdad2ba1201e403884c9b5b36b47948ea9167e2b9c72455d189463b82ae7c579080a4cac184858cab9b17f414f44158b2e1052ae5c02700b92b9e2bc80410fc62b9c8c7935aab9300ec2b88232ab8f11ac2318c3aab8b0e4432d870cab870de436d50c98cb21a0a863d0c721920ff47b455c1833a1cfaadfcbb316da56f630c8bb0a6b30ed424392708c170cb49ac46078c16181c386447388e61f9e40387e68c0318042ff870caa5f082c38e952f073d56ee0ff8365011206a2a63c69d298d4fa634d833aa5170d6c1ce45f9823204ac93844ef8e46083c1cf87d910f6192c33d813725161614188864b0e46083c28d838508be17ac24d839f0fb21f543b98819108238049e893b50bf213bc06f804327d14a2e188928aa3431f6440c93d108c250ac8d08868ab73195c32a8556ab6f0f2c9ce55b58b4e3702ad9c72d2b5956c6325867aa5174e6494591ecab5f4e3c14855ad86e636a2ad5d28b158156a639286d2ab4f0f4c9ce4063862247b2030c213037d) (ReplayFast.packedGroup 6 0x1e8c3d64b458d3e52e255fc69b242d2ad60208a5b8abe283620194248697456413190c483a30d2c0e848fd830656048fa842d0385237e12a807923692296103934681cb0394ae648a38f7a214a442d0250ce240a2408d43503f1093601783bf049a02323dcc4332b4610ea3a1c8112a950a762b1855f0aca45e214cc65b05f50a5e15282f6846f3c3411b41f194d222147398ed31b1a3a342bc804105da08e43cb87b9052e07c414d829d01ba17dc6fe94731dbd07c60f88e8d110a39cc16082c728fe3b7a14bc1f11b6a394c5348ed30af222147398e8d05da363402082390f2e1ee414b83151d5a55d476f82c71a6d07c65348ed30af222147398e8d05da363402082390f3207c411383911b8a50b4a1388a3052e1d0c1d588df1d8608fca008e52852f29a476988851ce63a346c68297053203746fe94731dbe19c42ae8405020d228e6e29427285a29a47698579110a39cc74682ed1b1a010411c8799044e0e3c37c83910e0e23f43a180dd1bfa51cc76f86830ce2317a442c8a31d1907c65348701071e1be41c88393071a3a3444288a31ce60bb45ec8b5f06823ab40f8946705c651cc9f741f19b1a3a340f881e307220e4c6fe816902ba2962451ca69071e0e446bc824717264d3476494271dbe37f41d680df005a0b4c6c682270082057494c48859d1a29a40f8838f03c60e441c9838d17ae2f8417683051ce6296c9a68168812300b40cd809090ff0c14529458b8af2162a408c39523452026103820b12c1170623387d910f620643b9831108d61c6c9e881372b62357c9cc855d0086468214fc5990b8107de1dc927b1d69041e2bc82ed0b1a21248c787b70472002c14f406f80de3672043c85d27d501be001806f1da22cfc3f291970fda1d543f1918f0fde157c0038029102221fca01805f0326573c74d406f810e001c01488111012000c3ab887f08563bcc71e8e9b0756089c0ae805f0e961d548c7873310a608dc0378eb304de39849be8f1a810f001c014881110121cf443f81f703ca375c06a80cd110a5724160805d1d3649543a5875102ba228c4a68769114a021c08348859bae0334408800310fe53e47684087810e1cca43fc003080a367243cc22900ce1cca433d44b0219012e113804a90430b04ae4481788c62ed23cfc79f10f920460208e3c9013037c06e8e7928f23bfa402c717061a22143ec948b0fad1ff638a945c8e5f17d424041d186060a54326868d03a221e48eb41d18f7e1f1c0e846ed8a1e080c90946eb8d761b9c2f846e383061af610b81c08c57208440b451187261784386425d84064a6a0e7c511039e0974290851f098613542508ef919fd14460e785210a36147c69584c50c55062e0c585108c57146c29081cf1a063be4250825c8adb204435d450785be0cda1f9c4830a010f9662b86bc83af2d4c234897a839f28340eb83e5039e0fcc39784c309b22ad21f9c51b0a3a0f940e7851f1a8a13245628309092232220e7c51d0a3e146c0e78d450ffa073c1f281d70a3a146c283856d1ab61ca467583f31aad15b628381cf0a3a146c6ab85b9177d141e1f2850710fe219c0e786ed0a3a1b8c28d95491aad141e12e86130dd61b8c33b41cf87ca075c376851d039e147c39784c319ce351c1f984d51a161614ab543f384ba184c37581cf0dc617b440243e583ae0f9428e851f0a3635143958d4887cb130c0eb825d0a3a146c3408d58843b087418883071505087654e830918cd075e12e8abf03ae087428d851d07ca0f4c68a84a11df1075e28e851b043a0f9455f825d0c261bac0e781d70dc637ec64483f30c6618ac26284c9188a356468a8ac50606128440493d687e7087455f83e50a3a146c1f98507127e09746f1845503de106c2ab866123d50fce12e851d0a3615b41f987fc8a0f087428d851d07ca24fc55f825d168a141c20b844f0c06378a283c21d07ca147428d8abf04ba184c37581cf03ae1b8c1e98d150a0e18cc31584c9188a3564562830f292e4f5c081805716964bfc50a4507843a0f945a2851b0a3a24fc6f18506968b09742b685670861141e28d83e5043a147455f83d31a2a141c3cd43e5957e106424183e4957f087428f851b0a3a3514506c25d0832125c1f2421d898614cc10e8887251e097430986eb0a3a073c0eb86e30a3e377c5068ce7157e574426b80571a920c449eb4ab58a3a147c6738311157d280620c8430912b063435283369053086c1d24811912a1f7c1ce480988020fec7604805873e37d433a4803922233ca400c5df07be11521f9c3f307fe0fe476047f18766159caec4511830e008a23ec3091d3d11ee1ea85df08a9105e22784510e0607bc2604411889e114437e8c2887cb13fc28086fd25250f3e0c692f084bb104423d85210a3e146c12e83cf07ca34ac69e848328850f9620b83cf88220f3c28e851f0a36351426284c9098e34545628d591aae11a42888a15051e33aa12ec41108f60f3c72485210a3a146c12e84c507ca34cc68a84c9098e2b146ac87f108a212d423e47f18a3614742908d330a0f02d450a84691aad11f628d851d0a4234cc49f86e308a21e6c25c86fd1bc64f3c3088c89052650348e0943c87cb392423d841104ba11f4290851b082e24d426384831a76186461d850109fe079c0c581870df61a7426083e529a9105e23d825d082e1e6c22781e9096a)) (q (ReplayFast.packedGroup 6 0x22fe2d782448a3356c428c93d0917319fc340870c904f14e441348b79a422cd42868d14916b0dc40e0457b806215ea459c6570b0115eea3883be809715ec02548b1840608040ff89ec915f143c35f48ab9be60e5a454c8a91f220ff489c48a987ee0fd47cd48a7840e56ac70046898aca0efa0d6c23f052a42ca00bc01709ae06b472f8689002d06b672f81ad002e136c6bd468989b6248a0d6ce5f035a24a2343c72529dd155620190ca8aa70e140b98e928a9f196c17e45498e8e1dec0d144e58e2a14ba23ec0a325c656ea20bc3691b510f3610d83b58e520dac1d243b3805623821d8c6890d0e20f21d7c64d060e19da1cfc6fb0dad0a3638c847c834b081c56040a18e061302010cfa31f560fd47de4017802e008445c80a1128a13544a48469125502860108017117211ac4a44021802e0284010894481434bf4acc4021802e0ec41d995151272117c4a4401787620ed400b81a500420ecc1468417014227d2146c4c5002f005c49e81a5004224c41d883b32a2a22c20d6c3af076210220d2c0170986135472f891c8043005c49d83b1075e13147068922802f005c26c8021034a22d426c894308d2137449141a58042069423388b6834b008400b84dd1cc222ba010c01709b20ec41d984dd2a2a0084050c0a1123624a2050c45908ca24da010c923126a116c4a14017ab3239944648017118a0284467802107620ecca8a88cb08be2342010c909119a22fc00f88330efa080c28581730c860ebc1da88a7004251840d240218aaa15242a9854f0041028600b88c2803f1c6c6fb40179192566448483af076a04dc00b8643003e236c0fe80a10ede12a407d8161062222ac14688b306ea486c4a0846b127d0286acc89091192007c46d81fd002e04dc28f87bf102a02840d689331c1623a41c5874702d605c44819451275e2404149830905e506b609b8909079a247c0d684d5127d06b6484845f128102869e895991212007c05083b1076611142288932803f234c00b88c92b3206b43b987d9003e22ac272871d1bdd007e454801f0e3a0c441cf401f826e147c00f41ad91a6566400b81371192147c47988d5003f06b4146837524360dd445485550a92007c2a9854f11ba2f5c45a88eb02e624643c587b12492096447181dd1286444490a823f1209235632183af076a0c4446a48f3ab32005c3218137075e0ed445584e511ab518470048d3895638fa455c3112ac20a323fac55d0fea21a200bce6511922354325813703fa566447a88f70e4e005c443928f09aa184c14688d3115623cc38e805727ad23d61d883b31c2222aca8a88f508be23e2464ce652b32232498388f71c4222ac708c46b11f123261d783b50c863842461c4d51cbe2322010c0891185005e01083af002e0ed498394f69ccb0b0473248a983fa08144544e658a92005c1194e6188d624a245bc465116d397e1d783b11c19395627893b49ca756b40f393209c930db499f447d8b0a11f248cc0a50146246271fc52b075e0ec42fd4e3d86660cd40ee86f1074935ee23588af12370ec41d9845f2a2a246a5dac35d176924c622f8930916311ac4584bd7870a0e2c0d688ea923324d470588ea922f38fcacd41a7840205cc0d34915a6fe393a487c0891c3d242e32d82f881971c54065490785460be417b86fb17ad23fe5738b3e91c33c2c02f48d78af654d2463c2e5115b51cc0e245218df61b52272c28f051b0a3448784e51ca60ec41d99514851b0a3448c92fd09cb06b414841d9869e0762146c6a92b3106b672488ad1c7a0a3448c81ad1caa245470589070a92154c1d883b311c20dfc2e385b9228210fc8a241ad9caa39244568e3d051a246448a87131c16241c2e7852111ae15242a983af07660ed41e7890b02e61a2c28688e10b8e16e49aa889311121e0c21a80851af606b448781cd03fa210446388ff09ca245a72ac8ad1c7a3924146891911ae0d944704e49915a0a34724890f1c16394e483845f1229392697e88ac9c7b22b4710c3af0766026c2194e1b83ba0e92456c289115924261d983b5288523fe1d883b50c9a192c47f8ebb1211384609784a8915b22b4705890708c62452705c5e307620ecc05f84569c0b079c0ef81c09bff0ff48ad46dd817e1b7214cc2a3053137f60be8119038137ee3258311276a146433b4df5842a0dcc0e04ded841245ec9d9943c9bc308449824ddd8d021cc23d9c3510f651f9e3f384709bb72f1c5e48dd7971e07445c04dd58e4a4e126e7c459189916862d085a30e19372e09a83092731371ea7494a69b8b0d644c04db98de218426dac9971e222f126d3c545281536766ce8da7060a0c0461344258172109231ac6290c6a155a6d3ca7505fe2a826d0c72927cd36766098a87061631aa6cdc3b90af251526cbc02f077d363e1f78d8d8a96109a150d4450541357e038879a9a9715942af912c9a9317dc1504d458abe15e476b4425884a1e6a69dc461157134be09b91e727a1041e2fb82c7020d19be201866f167d34a610d91a89a1702042d882589a07192cacb4d0182e20d440d44cff8a1a06b2414c72d105133aea9b91d299cf0c149924cdd858251fa659c5272631319e30482be863b05c418e4c5f8bea037c94e4c57830e122c2804c29897e0fba5f0cadb15a5208e2b3882297b30e2409a878697af079c19b4bb58e2e05cc2868e1e96bf) (q (ReplayFast.packedGroup 6 0xc2af8197001d07b6084815103ca3b3c24a8007032605746c841e58212064c0f28309001e0bb418084a10e0a07cc17e8003000e057429385291b22360c77282df0c0a0aec3f284530036465c26d93e307d2364a0f2c4a10e0a07cc17e8193000e042437b81e503da208c1d281c105920c2ca8b42c983ca07b4250882303821c140f982fd0212054429185270a4a0b24274863d0c6e2bf460b42c98dee07942508823074a125c38281f305fa0424003819302ba05441f884db14ce0b7c6608d911b86362a0c9c0070006064c7478ee50fd2217c3f6876d0fc6157c1d3810902a21d5c291852505923b3c75594791cde08ac42582cd0bee064444c87910c4a3a8c2c986a915fa08bc2e342c9800e125c74a80df0326208c38281f305fa000c0c98e8f1dca1fb43b680311d16067c08782c105923b9c73741938212054437b85230a4e1c1437f4109832607cc37b85230a4e079438281090e7a36440b486ff8786128498541098ef21bfc39e86f70a46149c38281090d06495427441098e0a07cc17e80070006157c8ee87ed0eda064c084819d033e28dc53880dd021a0b146c34a719ce255d46dd4a378e0a07cc17e82df1dcd0426084810b01ae037406f82c11896460473b46ff8006157c8ee87e5232e1fb43b683b703261d5c1f8873d001e28dc2c68669092e35dc003819f0322148c29284dd2736190c37f4a3787e2000c2af8193277a51e40cb457b859a49e20cbc0031b0e36bc6c18671020d064e00386f70e0a03ec51b8a7103262a0c24b8682832703ec51b8a7128f2000c1f883c303263a3c737855f01ba15ec92f819d033e0b346df8e8b2aea3aaa0c9c3c307e203ec51b8a7128f200a400181930ea21d543b487ed1cea0374162810c832700a402f819703252a0e07d8a8294e307940f981691d9e3a5476f84a11d9928de0f281f301f605a429181ed0e0a149423a8ecf146e2a0c6ea939b037e55d40e04a37801e0fc41e18a3727963a3a51bc0fb03ca07cc0b484751d9e003c020802907e2017c3a5822701be0eb439983c3146e13b453894911dbe395c0338ef31b912a0e0f281f302d2148c29384e894e33a4476f84a11d8d28de38281f305fa079407d81690a4607b42928a831de606fc9cd8a370c6e190c0ce8ac914e20c0c6df4ef38ade148c0f281ed0a4a00d4aba81c128f608ca767c6f70a46149c3828683277a13a244bd1a71016225a57ececf0a1e142457e4ef1aab20bb443687b701c93b868e787e30f6e03742fb8ebf0aca473c77087e906124f7a6e1c19f0829208e29285292aea208a37fc6ff0dee148c2928191033a4e6c3178ef10db24fcc6e14ef1aaea489421d4eef85da03923f0c0311e021f82775c30118d136668ce84269aef35dca278d98882b00c408792210775003620a800d0e5d208e3dc843b0026208a4bcc98112f214244bd4ee78ade181415d801504653b962af803123b939d66c18b3f1ce93b868e780311e013b7e00188ff001d3b061038ec09db7527c5ea4df5825e37d239fc6b10e7d064e0208192915f1c4c1b285b9115d23a63299492919b2334a9482fb0de223a228dc7150a3648b4447888910f621042f586729dab149411a86390e4a1a64369870d1da7170c2e28e8c8a0f0b942834ed1817202f47104c5f85a6057462f4ecf95fe14346224ecb84f21b9c5ea4ec989060fb2762c3ed1c193b0e38a850924313b0609b859c91eb05cc47a4ebb8e564a3275ac29f232638c2756c23f29964ee2711c04f1c453aa6286958a94df1ca453748b5830222d2753c21124ae06f247ec2150e520ddc47e4e9f817a008a74dd2e11c15120606f84808b231a2c2848841106213922c7c09501a914d62c885350b1d3a6617195c88c6b15f4905462b8fee4e8227bc361247112b6256862b09ed005e00b86348d3b005c34e418b802e062a749c017264d3a3600b95b88bf3005c2fc417f802e05fa73cc01725e939ce00b955c8e13005c3844e6b802e5352734c0172a09399600b950a9bc7005c6f14e61802e4f4a72fc017278138fe00b93b09c43005c9b049e1802e2782683c0171a0d386e00b92329c23005c7354e0b802e4ae26f7c01724a135ee00b920c9a07005c8ff4c29802e47e25ebc01723112b0600b9186945f005c8c54023802e008a2abc0170aad252620c88f8928b0ffc6cb49438a1637423c7c0dd0bee1e3a28ac19d0a2925061039576927f140c3dc493d805e0eea47dc20311f5032e10180ca91b71c5c46d493b8e32340a49cc6990da513ce38e84f2926f15fc614446d8e5a11b2404c20f10110a5e0a28296926b1c8cac3493386de55b2305c0750c1510962ed84249263005c938492b871246ea494c02d2ae123ee38a88fa9247143496f491f860647ba48ec395145d13ce18884f28567197c159491b8e2e3a9a48cc363262524260fe917a920b02f4a914903860a469233ec71d0cf924060bc92d291f302d43cd48f78e4e47d2439c50b10e523d6286935691e71ffc9fd48eb8a3e192c42048e983be0e92471c21b249121ae9f4837a8d1f1a3c435946291c3082c56048dd83de0a1a46dc3452b35235634c86d691a71c4c2dc86ba91a3106496046c38bba0a1a360c6c30dbe1b02467c23f0ba24a242f848cd8df61bcc1b38e1b066d232e38d8f1491930ddc90b48c582f21a4c191826b0f4e1f32461c3370666) (ReplayFast.packedGroup 6 0x50c3334b1f86820d6c58f523186b20d941a68ca6a45b48b466d834f193948b61ad8341196131e663c8ab114fe0c1c54c522586a60d7c1b08b2c855f0abc1be4c79a8520c141888c78a44707445425221a8620002906c20512f5482e2d2879aa30b457c9774f2b86fe3cac1c1517980fa4612891d20b189944868af82faa23f0c04649511d86120c3c60850d78c0245e286ac5b30aad41c603e825a8cf71c6433d4e738e361c446b24a2d8132025473949e1950e2b5456981d11525204e19d869f20e11ef605789e0881b10342878509169917f63328e6488ff1bec90642a188fe437488e91292246037451685fd054111fe86a80df0bea11fc409880b0f7a21b46a490db1132435a86ad12121aa447c90cc0dd0bee22648d78d48a18b431444f4b258a1e2c9290bc5a10b8d479e2d791e6a41b16cc8af520b959a040c5a952059af212a28ffc6a5240947e62bc85772121062616b833b0312061473551f58ace369c2e351ef8b8a170c8af5141803245028f5c00307dd479e1968256a3af10743cd51d18412528a8e3ccdb1846186466c5187995631d48c38c32a383180491451bb81122c028dad58f29c52a0e3968a82a3630f0c20451ab80060fb23c6c78d0466004400a948507d51e362a185470f1a0faa806c4c507dd3cfe8af85288bcb403479f84030bc9469600183e8a347196c34351a18e4a1cf28ced28519f11fee28787faa3374cc49da500da01a40441fe8f3ca32b07840f49482a32703e40114eeb984a3bac54f518d8b461a7c2ab4cb3996619842ab518b94e60c246084e579cae33d28c4c50924b926be4d98951060a26ba7d2cf0919f90f661ec85808e6b1cd402f4c6998d23e9467a518783a2347a8bdc20912ad45e630384a8a2634bac19d90718d46155a836c55d2261123e34e848ea0d7420483684031eb5419e31a83ea9ea73d4c8358f5907ee41c27a9d06708060fd47a950679ea20ff4833515f8cc6197c2ab432b8726093c1958ac103f1456e12d8551057d45163958532a28300740a751318bee07da888c1f91022053c07884a8a19714a419d86090ccd431e195837aa18b0cac0fc4ca183d207bc4988ca1240142ce36486cf0a5140ee630830319b13e961848a9e9f430d94552411583c207bc08a81689f2708d4a6144bf809e12fa651c49109d12f76594834d194529965ee830514c93db6338913c946b28d40874f6b945e38ba797c3e109d13ca69d18fa11f4e0fd47d74555a18e3ca42aa8f6a9e530fd41fb8f6c9e47442c2028f7e9e3f3a343414ed782ca059c0fc48a991523b5c8984f1daad23ff278dc1191cbd041e338855d020d3c6636b86fb0b0230a2789c4bb08113c4619c86a302113c3e81d815d21713c364e8830513dd3c0678086fb0d0d3c2e039809e9e1331bc1848aa49e0732941a78cfc9dcf15ac29e4dc59b8a3b9a780c6390e4a1b5277fc251021308bc08447e78ac61f9c43e4efd9c3a11644f34ef983d207840e04ef78df61bc43414ea39dee3a8c5904ef786b60d6459d4ef3898a4d2a6e2c35b1b893b9e4b8836513e53b9603a85b124764f0c2134edf966e0d6466b4ed7a27e100c7c94ecf80820172766c2112335164e74685929d8f2b0446f4ebf8d961802755c97306ca27fa751c36519b53a562af8ed69d23157ca2a8d969d1f01042bc94329d172f9452f831117e139de06980d103f10f960b9868b07c9373e1e18dce9ceb07a40f780f89ce330a43694e6f939227f418389e49caf0c0c6344b67a2be2d9c5b58e23860e114a63fc46518fd338e34e84fe8e7f067439f4be181de053a39fc5610e7d2b6e56d948117c132066718305190131fe22c8c7e9c271c042824de199aa0c1c63a4dcf89ae27d26e4cccf08c6335a61ec609057530ee22d84591ac930b622d8b40912f30b444b845b1b9d225e6168c3d08ca30ea2d6c5ad084d219e09482e8907f54ec4f2480f8d3a14123ffc0df033a00b444b8763021d150649c818e801b15842cb83ab09da17d441f85410ffe203c006408f805a219c0474dc78312008a616cc35185a117c6194dc38a1e14245994dbf8312061401144bf897e4d0a6ddce5f01a936be0f092fa9b270e440a081f8824b084c37b4115822a049449848cd85460d9c4664d9189064f0a6c5ce1b1b0f24c41434d8388be25826bdc55d231935de19781f89a0f15949414cc1859a3afa633c84b24421a22625c69b06d61b5a60bc12d1c592bf603e81f89507196c34146ed8d1a0d443764a7182a6068a001c0031c4518d600186349173000c45c4a3780063e924a9c0031b8d168600185a091bf000c6f048118006204244fc00311bd208e0018c668a23000c288417f800605fa3bcc00329d1181e00186068c03000c30047578006568239ec0032b891c360018e128c13000c3044705800646aa37fc00327151bde00193048c9f000c68340f1800603c22c9c0031af515ee00191b08a73000c44f452980061c320fcc00303f1149e00186071e3d149600181af1f49148e8d68bf689df00a4066955e88ef342c95744138a72104a164c31109dd07ce30291d083db11dc32784b083cb136c22941978aca15ea0c9c5f705da3afc8d795d282132d142ab406f848a1514913400f80224bda003c95305fe255a001c06f0e7a07b408481510a461c1437b81e50d06149c27483f11d9e51e4003819302ba)))) (q (q (ReplayFast.packedGroup 6 0x55a454f4cf5861e0c2c67a50bfa4a20e0a0c4c37f03120e0a6bbd003217e098c89d41c385fa079c17e81df03852f8617480ef1cd50b565f08d7685970b2c16a903caae34f941b6806eaadb114c612831114e555a61868aceaacf1b6c0e5947e9d2b046c0d780030045209e1df88271d29558e0ff8960aabf0834101894aaabb0d346664b1d86ca0d3c58e554b8a1a356254bc103278d2a3654b8aa5069e2a32aa4c62f0c7e155a353c5af0d4d0cae195837aaa7712fc22b553785820e0a8f3c3a323ce14a2a9ac3db00a1094e1298286a71b178c36e80bf2719548e1259198949b29445268a52aa2f465c2f68534aa27457c17e4e2f89220f9c717857f05f93beea178efb0f31542e2f195048cb319641f6550985f212fc17b5505817e0a1aa45c25129152a5e1ad8341152d53e629486350ccd53de8af82f8a9eb157c2b1912aa9df00ac0188f4ca17b16e456b4fe9a17a3fa47ff462783d20a1a15fc0ef057d18860c780028a6f189c29b8620909f213c085541b8b721c4c75447e18fc21fb4005941a8a73034429c54e980ea538614094e0a9b3106ca6acde311f1532e2868a14a97302246d154b19f121ac47c640f381e60ce2a53c0ef0579528e3968da8912b4f0c0e38894a943378c227549faa26358aa4ed49d19b60d8c59053ef8aa24fbaa4ec35706aa2cea90ed21d07d9526e67d850919d9524ea1a81031859524670d8286a91724c43615399a73241a68348a2108c634f2834c45f08d6282a807c32d06f93f46834900f033e3f42834c1a1033641a290ed21d0c693cfe36586c51e7d52162f19518a9070f5420d8556976f2f1422c8bb69a77360c2358d3aa263061489854818d3a140aa3dc1b9036607e223fc70308fd4a062a19280a73328946b284611a8131b601180ef81de4e625eecc6d17ba558aa3cc3d9185151c620f818ea8bb1c1c37c8682a8ab159c2d086c50b8d4a7607980ef253a0ae2491d52d1245513e3928682a8972a6c550845f153d511613e8897061650d2992c729264950d6ab394d915721164566530f9bc611ba4dbd30f2b8e26dc22f89bc95bb0c4456e5433a44a50c61b283591855360e4b18d8312b550b6235846317e9248e0818922a8531c9478f52ffa5fe2e5aa13c7250dad3cfe1c88f3ea8431c0c37e86111bc5502e4c3846b1701500e6858434a75b12246714c2da75a2cd46168b52a7df151c2e34cb588d6118c65a53e78c661fc421953e3968625f42308b52a7bf378c22a4af78e3a2bda9c5d15f1cf14bee1518334881b14ac2064e9187fe3a420c9c2d303253b861668ee095ef0c44a5045538402154a0bfc21102fd0cfe57b833ea44b489497d4af786a62bda8cac3792329319e0188c66875f1c741d7458f815e163a6fdc71d1bf54b6634f938a9ce71c647395199840646620a2c14525b1312e3948c4a926f013c49b53d785ae0c942a385452a12096a23ec1ff08f94b9e28f92e6922f07fc48b4237844e08da0fbc56503ed1e7e015879e8aa714742a9459d840e1672487c359121d2e8e9938ba2a79305c49ab53c1a7824f241ab835d15fd4f4e3999420a79f2a640818b20a79330941b18b26a7832d5c67b835518a14ece1858ab0a447349c559831119b540ee81d82ff29e93bae5398acf1522488c5684d6d86220c1c5454c699ada31a2542ceeb276629cc17f8a84a7670c141858c10a7634f8417f830b14fd4e8e568830519294e6607981f8a7170aac19a538585520cca8c3d1871a414dfe57d8c2306ba30e29b0d49d14aa2b745d1532d923e1f625dcc311177121ce9968872a6ab29445e38311173d32ce659852895b32dd456c8b6a96d32e545b4534d885612a29a3d34714a1291e5238a48a5f74beca588ba491f70d4447d53479492295ca368a28a687081c402c35710094c4e9898b9ea6174c2c5244125870604941be533f85465332993caed06ba2f3a6e6c3431b992b661ae8ad8a64b1a6429453198dfa1b62523ca57068a291a989d49b179104ae08c812b00452c0e09b8b029f630fe47d8530b94ae0d7451453058426026c06a52ff97660d7457052fb86ae0d5457752f78e3a0e626c9cd9323e6499a435c86b07054bd696982fca2df3a4c8b752f1836639da977c63523554bae2ae8e8e9dc73e44880815d20b1370e751922d2b26084c77186f702563c6a45bc8b71b862cec2858d1a9c27088406a418b83161402582c1eb1c25020e0f3808317ad2be69128af906b62c12971c34d15f1230e15188c2a5bf0a8c1994af786820d6457b47bdaaa649aa386c09b042647f4aa992c501aa1c343de4d6b8136018696280608b0f157c6b58586a3d74b148fe920923d54b4e3849552a58300641f751afa35e4f7295cd28f09d11986330858087b319841ec529d871e07e294dc6372b5112deaa88261096d4a662ad857924414a26944840508024452949c0291d1d1f9e20087e6a5133e041ff8f8a9b2f152c1f7447388e6365a942cea3030248b2941c1b3064e0dfa93cc4a1081149c616d8b50a2df36fc1bf4fe99fd209847fa4fafa4e245bc2028faea4e30fe41fd8fc298bf00a462f5231a792017258fc5af04ad0ea69188b1f16260d3c596404b8752012a92fc2552282227a92ecef721921d5a85ed25d04ca097c85e525da21a098c85b52558bca15541318f28a4a30b5c8ff48a98bca3ca413288a8a467) (q (ReplayFast.packedGroup 6 0x22465b8461069a4ea469a498f8ad6563c2e385a5131d36d66008cc31aae0d34462498f878610cc20480ab2019205e6da898f102e26526afc56b01ee3f446af8f18a98b49d4abe4d5f8ad610b440693e31abd3c669f18f19085216942e387290dae30a41ea84089e3310cc203844e98bb1ca478c49c598ba32d44e240f79fa20b5407b856b29ae1f449f1822d2bfd4f8ea5e94c2990f4f8cab2846b190d4b8e4f381a1033e3f32643d3e3190e55926c5c2ab1b1503de1e184330ad60b542d285c7297a08b42628fd1044a0a448d880f7093204749718d8681ef0e4c17493bd01ee51bc49884fd08421c12a26cc6913a611ac56d4fd185aa1314a99812f085a4ef47e8958128de0ba27e8c12f2b1e4fbc7e881dd05d215ac407946e85ab1354a3582d496270d7c19f83471625385e46e82fc994f004c70b412d86a60d1c1b08ca6823704b408d8022a6df1f44a6252e3a476020468593c32b46008c1eb939c883f552c287850b1ac10b561e182d481e70aec07982b885ab0b54262841f27793f460e0817d0306124a20fc56b0466489c00a8fd127de171c249841f08653f461c694bd2a5e1ca4af64a978dea0e9228acc55138611ac62844eb96e226142358b6e85ab13141f8856b0466489c01281c5086610242d285c70d520b5427589b715fe520c2f9851513cf4124884819d1fe914567e88d4b07761fa442f862520ae067c89444eb88a633d4a95846b2bed0b562b59227086616942e386a90466004c16a95a309d62a5c28a89e7173d145688790492202442428a8ff493cf58041af835513ce2e8254bccf52a564e7c230830d061e2a6a16ac291046600442049485044a0e4c97180bf2b5e520ca2682d514ce54045cf960106be0d545248b9b152e4dbab00cb9f2c020d4ca1c846b12e12e7eb04835f06aa2e7ab04cae906a62c9aa1cd4391741581e0758fad0c1a0adab02d1ad0521580e6a9879aac032ba4575955f88d625a27b6cf6d227153362d394cd2601541639386d6a5c7541414852758412557a5b5c33f18324b8c5b548d58e4e2352142c28524e957fe6c38290abfb19c46bd47078de61c1aafdc1491209529610694a4ab77463419c5501ab765402041c08305ed57e609b94b2abef309c1888a74abeb03bc15b468f8dd21a3aaf9c98113e6259c2798a26a403480414355cd83c25732af8c79b08a2177c1f655d9abc6576461a55ef9aa62cbe6f1879a911725cc59b8463165d12ce3258137111612caaf6d0d7092557ae6a98454abd3119420655e3abc626fc2338c4cabc711a423289bcaba30e3c15b51d78046354c8eb51a5abc627ba701ce0323493dde00195d087eb0fd47bb4fa99f520ffc2008fc4a5cf05c497355e789864d2aaf2c1e10a653a560da8e94abc7279c4f640c1809a0302a26d15f05625134925484f909e017a65bc46b08c232da57fcaff12da11ac580554baa96359a544ca89095154be1c6839f26492cc64b98b21167254bc59847498e924caaaf0cf9f22ae296c89e55df99ae34941ae8b369f533ea4202916893cf117c23589e69a133494690845f1a11337e2318cdeabbb360c55b8463159921162e888449d3f39cc38a871f1ad1354e05c8e9e890b1214308439f8de60e7a643c45f12e9194e6438c970ca6354aaedc3df0cc157664da846b1865575e61486d68c1b183495055d58336407aae9c9ff1a4a118c68454798dfa51e2ae8c4e125fd5376a6e93d09b170aa46c555738866111c3dc48d781ea55ca3fbc7f711ad55969f1897b08c62d02383c6fb0e061c1c659529da53a0aea97dc6350aad493e091924e970b1a8c97d4a4394860c041878b84a2c30d341b28cb09bc30b4c39dc73b2aca45841fe91689a3f378468f4ea782463a9aae7c9311dad57360f481f525dd571e326951aab8b48746195313803214fa90ecd1f061a335267bccf72625188690e801900361882584cb09060e2ce2a19d43315f133deae28cf706ca2c9aae2c35b06b22d5a649c2e3070530466498453184a0c1c60846738e3619caaddd5bb05a60b1c81f55bba0ca0b148734e57806200ac7a746d598521b52649ce5705fe0c346494e1184223842adcd15f25a93b467688daea0772b049274c0da076303257ec07915f930366068452ab5704541434c0d981a0c1c6114e11824638440b455a982ca1de461f5521a3fe0f3e68583ce9f433e84a908a309f430d647d053e18ce2157462f53c186123162193c32705ed4ec625c94f8918b08fc4624007800e26ba97fc4cb07d14b0621292c09d473a8c97f537faa4e4f04912846726fd196632b865898c34f849d88a9906023182ad0d47f0875566681290291fca041c7f855398f36528405e83eca96b295ca5a8ba48d671acc89786b5224d549666d8ab3060a31ea2b6c7170ad94e8e9d18cf697032e04528552186b628fa353c3310d4d2e065cf830517015066a0c8a4a9e3b49fc1328f1c97172b841a88b8aa9f7052ca9244e5841a13929d9d52129f64ecc2294a43948a29541818a42aa4b02f4a92462b8c561d6aa93d5272a7225c2a4ed49d26fd31ce6398cd4ab2f27f41888958ab27022448ec91d160e28c41848b2aaa43548466c50d3859a434a41fc83f19a9020e0f78082ab170f5c2128e6aab0f0d941ac8fa4aaef05749e5556d93162664188894caad3352ca1252519c5a0bda67ad56d19ea) (ReplayFast.packedGroup 6 0xa3c56f8c7f15da0b242628ae498ff136c9354c7d851e2b7a48ac5c100c5244e68e849b19ad24462bc800c91bf2454722489580b6200a43fcba100b621fc5c1481180b650d413e8305102231fc489481180b650d4182891118fa31d23dec7170d7d181e112881082ff1bd498c416586d2225208fc38701463b6a03cc165023e044c1088607003201e40bf87bc8c0f096c12c893111bd124e3038cb309253b761668edca89312ec5b55431975e26342358baca85b3abc2744661896a1982427c029109d4ad60f492b4970f27544f98a271206259a146c28d170d10e691d8438a78f428c77d913a97332e6422f8ba08a73016c29c525b80ba491c92d53c5a5fa221c1c14db98de636e2994c71b2651203e5ee880f18b54eee25185fa8b5f16bc12c53b189461022994c71f179549ae9358ae08b3b4ca42ce535f880e11ba975c05b29254a666858436a4d71194575521da7c623e28e4c42f0db545c621786d297ef01d45fb516dab1e14f4add516b88ca2f725aec21322d52cae5ae8cfd06ca2caa8b5d2c5037945a60c78704a2cf563c2b4853d10253ec62be91f69f5710147d14ee99dd210141fc8faa9dd345b41fd8fbc9c5338a42028fb09c5345c41fd8fc4993f2ce466c8d19176a349a5c4ccd7166e345c5da8d2496d7013c0a74b238bda3a3a23bc47723fd2c5ea5b8ba0901f117c1a1c343101e2c5c1a08b22901f0d341ac8c9e89fb4a44ac7880e867f0cfc27e8b8916d5293601492ea8d4f016c52646098c121a9c2944a7f9c522e92478cee9265504ee4788aa9027629fa11cc57904713cb6796858ca2b71b9433a5071a0e20a1a871c63507d9427e0208f7e8cf3161433c4f078ba2546a710c8ff2145371e6938cdb060e31ea6c9d3bb22cd317e78391c898674424871909f22a6041c8a74b8d86b230b2560c42d297a1e6a516d4a90c76378a3dec1650af63b5c6e3889e89833d847cf8f7f020e3dca1a1cb9915c60d0c5c642b38ac2317a10cc07d01de0cbc8ad412780fa0cbca2494a6822f1c1c260405b80b6026c3de405b945a0e4410c814124d6049c08b8e5f0f7a1de47108e69000604a4159926710de06340b584a51b2639641cf84dd051e00f426f84d9010a2b040a880c315b2554402d95e1238e22dc619925924390a7614e916b22d215848b3516b8ab615748b5405b9efe4404887856500b52b669128ad898231a6c41c4c0da33a2b841aa8b9696cf54349258ea2945b2d9c0948a2c96cf137c26e8c11158205440618a2d094a51ac98a86db0ab20a3c5b38c0d1d4644048e28f7e96cf4a24aa8943316cd46761a9835f1641304614784dd1821325e17f830d192d388e92c919c98231ef40688a2d02520dec1c784d91582054406184df1dae129403994e5031a388401e946728ca15646088c0d1c463e2c7c48f8d0bda55fa711d425222a445c84785ed253130467d49289182211948b082c71c4545868b08f7907fe3dd28b0c405080243aa711cc271827388c6094a2d945a1ef2619cc33184630c45b6894315f536366c683e6809301243f14b8b8c5e4f7a57cd4cd0a792b6657c8ad8962b2e2c8b08b3b069e2c525c5cb8b17654cfe90282e8a64f0a3c1c147bd84321ef409381171b752e265c4834915bd365e12a82570032365a992c2872a16541a3a0c5650e8136661458d0a81eb01448b7407f81ea01fa589c6fb0de2515227ecb1316d501fe03f84fd1b314bee8929053033a3ff2560d325006e086497d809515814c9610c955325f7128c0b44b5da64e0d6c1ac8b5c8d434f0c91d825b0d4213fa63ec45b18f94b9e00f955508ca116469a4001a6be000296ec19d0a2d45ee40c93c527a12026404917aa3a320248e8820513d9273632689cca56b07bc07c8d52a51707f4ab1525d868e0d844f152358afe0fba58ecb1d2aba2d728e8c80922f62a7a8d2c9eb13da14244f94b25964a53fa57cd43115f135762848d5c9baf375c5e34cdfa34a48d42358cdea2f708348bd519386b64b72640c0231902027a61ed5d1187946362d092fa826306c409850cb81122d722d1c5a327621682806c60729f1198e33185109be737cc5184a8195022a6a00bc0171d1a14427e8ccb519851ae638886b89e333a4c8c94f11abe6284a73ac2871cea361a786cf0d12c5320674980f89397272c640452583d614925cac30f23a104b60968b9494ef02f453b4eff812e4ad2757c5df2bb53a7e2958e9e9b431c5c9454253816e094a2d5c36b1b410a162d582849b870cf46e14591871e432a28ec51d0b2111f61c5847c9b6b517492e4d838e5a3c7a1f2c50d07c935e677f8f108a4b0774292478f859a1e3a6afc36f267d34ae20094d28b9b137407b45cb8b9617343c84c638bc6317616a91d6969f4abc34c93370a7d107e20f8b5516ba14245a74be9a31a4a82532c74311bb561c48e40f789aa03da153c2a722be0bf470d88dc93970c44631498f94ca2fa216ac3d72bd503de2b580f71fa20b542da8d5f27c6321c40b898f0e521b5c342838d073e4c94625939f0512492462e947903f6077c20382fd1a56272c07d82e91af24ef2695c1cf2bba360c38c8d2b134e28144e789dd0ba202b47574d2b88c650b4a988cb51a5631f41c585d125cd360e50e80891b69272e38d8d8308be11ac4d189cb140627642e895c69b071c6c78c8d831b2a274418493c69e33))) (q (ReplayFast.packedGroup 6 0x9140da81af1b82151c2ac95c915de24c401181f91d2a39a40a582891f5a0cdc77b8a67147a044c1dc91012b2a13549dd41138092535c0d78075036a2bbcae48033262a151403c8e95048a0a2449880231cd251cc6e081bb0a8e3eb419b8ef714ce28f49f986b303f2052c36d87e9105a4eec0c8852b09aa145caca8c3280f32bbc03c404996ea048c24c8b750376044ca3993f30db64c542a395c92436528c6d486f30de24a8443782f9068e1084883910f2216440488690b71efe42341d685f5167e15e40244421a5da4b34213846b1dd6447488f43478db60d1c35992ed259a1084213c45308d6462a210c36114850d1e28a834724ba266a1a3c347179a11ac5e44347868e331c2358cca82272dd40d78aef00660a4421081132b9d1086a3993f3262a151c5ba8291012e542c0dd86db036a06bc0c8854515de00cc24c8c190036000c05d8d871cd21bf4a438fad084238cc533812d084e1acc5e14c1996ea025c08d4bc3a212441c8688df122092dd657787d101b248ba577c0850946091c0f884a5286e030c5348aef16ea36ac47f8f2696eb29a42b28b751b02367c1ff810696eb51045344aef95de29a2359c6b3221e4424358910c96d335841848c8e964b467c995404580620112096c12d164a30ac5ba834118412c963548b69069e0d6c60c44218302581c1994285889e0a14228413183ce07ac86240e981d204c21eec72914810b661e186db0b8a0b642198429098a2c1451a85a508521024aa992c523e21a64281848b0842155c1ee80232a2608b415d4b23a13e4232582d39128ed2b262628a350516554c8fe84db0d9e1b242b59467267a10a42d284090952544c31a91f7201928d61e182d9946a0b641b793f285b31024262809b085a026404a85c50b86136c51a86cf09aa1b2419e808527160b64061838d14d207c45828ac915df3a7455a8d8485b318d406980d10136026404a855727164eb416c93bd091a45a251ac28b26fa034c51a80d10ad64fcc57782e901de170c04a91b1277a39ac1ee860e95df4fcc2b58a35073e4e4409782f924d210b426282d981a2034c2bd93b100b62dac73b8779031e1264a2140eb85b203aa564c05b18d22b6c48e871f275208746468cef060a2b2253bc5650c49290610f83a4919f50040408c6c918336fc91f466d964a56122f8c1cf0b721c642e8834f0d1a17c433688ce90c717442dc81d890af14e412782a30e061bf49a245f18d1a1c649ec8863111217c433886ba900f016ca2547e18aae386c129461da2822bf2075c0eb00b636ec0db8d6e8a730074009824f1b0d11c60cd80e28757201c23840d982ce0362138c53926dd08de32d944e8227016c08987d0845306ec29c8f2481b3016cad4405fa1fa437402f8f7d2b9243b447f908a80cb033442b94692b95017e06c8ff300ca43fc02f90e704ca43e436d86b7034254cc5774119819a2c8a06cc0d900bf017c41740d9a116036403290e7018643fc86e828f21fa3df42ad85790bda101475992211092463c87c86db26561adc1828cfa81b3036402f904681b304bca6b90b500ca43fc7be805f105e439c13090e721ba43f484588ff21da472487c86b70c39017e03290ff21ba3df4014815d21fa422c20285790082017c9238eb280cb01947f980d91efa422c86e88ff21f9036621790ec811700a43f083ba80cb0b0403290b50116097c873882f1efa43740ae908b04521d443b490f9033a042a045d0dd01163df487e908b01b220bc08c829104de50bc3cc87530453033402c411986e608dc07140d98ad6022c116806521ce0ba487c93e30342038c08c8d8705224dd40328e3d24360ba487390fd1efa022c116856b0b8e530c2d280cd080a205c75c898d14ee04648eb408b80ca42d486e8e851d020a3c1458f7d2116022c17480d9025e038a06cd0e7034243e2045c041004e016c061806704520cf4417815d00b223045298a4914821d2c3a782710e661d6406c80db0116080472d92ac846f067487c40658b4e2f0c87391790ad6019429f93af0a7901967be908b008243f42bc8bc321ce20bc2d39179004e15ac7418065003a020487883ab1db609bc14082370a7a037c36786c92522372276dcbc321ce169c8bc856b26024ebc2e34dc9892643d25e1c56b067a43f46e4806515f2422c7be802704de50bc3cc875d21f206845e14dc9867a422c87e8f7d0b4e49dc2b5936d0a7e5384137828b1df614f4876842926d2492c87c879b03ba4cd40d08c8698ff32cc8714c7dab7a2eca165c2cb2a06415a290c6f30a411b7699286dc95db12e49774aeba9220a42574cef70da52b965d3898d08c62eba14fd3eb10ba0a7a571c1ef2a752b867878f6895bf0d541a980e2946b1be438086d6945307a40c0907092d34a8c134451f9b92279228cc71d2549038e0718a2900b625a426e84d915c2119c57440e381c62b7a27ac40b25ad0c6e2fb80dd146905ee103864b062237aa071c4d515c2038c4b4846915d5038e2618ae518fe2bac26b8aed0b0a1c6422d8ae308de0f2c63e851880db0c4438c864b0ba2028c102838b026e147ca5693670fb21f743ea87731032076c4208163276a01b427a80e30636014c02a817a98ff31fc57086f524d62ba45758469251e25a263ec31118f92b7e5748aeb15be557a63fcaeb09aa2ba4235896900b628a456fcaeb24d6) (q (ReplayFast.packedGroup 6 0x1040618d2a8e8329a46d288ff1d411abe5348e191cfd179e16393dc8bb305743fb4595878627d22bacd5308a1066e0cd90631fb6068483e4275874e010c1fb93d280d7100c035422b84c209947f540a98802065a01fc5610bee00a43a08d072a9e1abc35587e3007e1f92035c0310e8100fe633819703fa1edc76e8171198217dc06e822b00620e9c05483230b321e4401f8e330aea24aa01fc03f00d61cca054c64d071204d406e822b00620e9c3e587cf0f921f0443d81db108e226ca0680a90aea179c2ca82750bb11ece0b893d518921ecc4498879007e076a048c2650b2e01a4908885d01213a0e2018d4483373a0c0cf819b20413a0e804819d22a13a06740819f033a401a740d5d5229d317e06f8c5e9cb717dc9434e37996e3f4229bc8590a6d38ce5ec8883281937c61008de49b9301447354dc3880240423a0c7410d11366e2af8d9a9adf0ff4021925a9a13157c684482faaae10144174d61880221f2684c62524f62cfa506c04114192cf6a6f8b3c96bf4c5c5af826a95c7342c44f8b1f29be2b8c2944cef847e43320d7c093035e2f5c73b4cb98dbe456a1dcc043077131b616b95c898b70b6ca46451580b64ae21d6c3ad0a2904c60f481308dbb02fc36e452583d21492327caef0c9d16be2d792e495c71c0c5714abf86d62afa61dc185270920268e8852b101130ce101928a84a71774129427195de09c2615c20f0a56507c02d94a492470d8c4914c2189424f9a413c55b104d30666f1953897874a146e14b3d871a479a28ec7150a390b5600882d4882715342094b319f424c2a3fbc2d32ab51d6e3fb875a95fb07849798d528b4f4ba427d453f8d1627da12ccafd04b104ee38c87131a4d005e03e85a70b8a04ec59e86c5002e486c29f40178e4e005c90d82908a7f135439385c5260e4fb403e85a705220a0429f813b0c262cf43628643094a3cfcaa484a10c6a299c51e947f15f22cc229fc7270b8a4fb42d3853f196529e6261946e82774a9c09d41f783fa07fc10089568277135c39384d50a7e4cd40f081fb110e171498385a714f2191c381870722be1b5c9f6807d047a04ec91d879b0eae22ac2da833d03ed22ae63c89d308d22b6a0fbc1f7096312c488d83fb1f1512c61fc84051f0507de57282690f4e1f6c0fb88ab19ad04ee36b85c527da0dbc99995c9262a004425490e308aa0cf403e823d0b6a11d424a8e0d02762b9413487a50f4e20643ed84b103ee343a53cc07d110e1c9c26a853f05224fb414085288a7f17142d386fb0dfa1a6c6148257247614fc8d6801909860fa42c0461d8d360dbc28386d680fb0a2c03e44bdab6a55e203ecee700fa342c9be933c80fb29e49808c4b26fa4bf403e85a704b2004c68584bd0c3a52f4a6688f926660b744088c2d15f34b8c4f38ffb0336414230ec36f266501f698085a704b201f4a288013266512f61098af9097a4df49209300897b12f4059805b15f24fb4983821314f2169c5e186c922f207e40a68ac909d20a048d044bd95f202cc02d93ed0426169c5e1917906e207e429f861d097a0a048594bc38426169c04d937095f30a2c9be853d1a1615a42194a7994f2159c29e93ed1d7e169c79f8b3d05162be412c82df003a0aea53cc56729c23e4c53c4bb782063b025d5c23f069a314a5bacadb08ca31a2431c71310c52da62e28c2919652ccea048bb6951b1bec37985c32a8d290e5218d08948f4bac44b4a43987635042328d3c905f3d641ff8f508fd72ab44ac846b155d197666a846b19ad14661fb85192741181e201855f0c0d15ee2bd906f1eba420c81a88ff20ad19262768eb48af73d74841857b1fba19748428569007610a41199075206a010432443b980d2009c06683b923c9192683f8069004e125483c8405019a192402e882f0e9e41943ac81a101191976841855b0af63f740138405019a17b474790348af7420c2bd85ed0cb915ee01b908320ae15c4119857b20691e7e14780f68af715e4217842b210a41d483f855b1d66165c424884d231e475499585bd05da1adc2bd465d885e4212303d42500121e7a2bdc82f20c914663cc87eb10f9123e829802d1ff9104e32e848e881b1a2c76143d183d207840df43b9a34e1fbc021843f08260f4219bd50b2b3a4c92122cc5b22d654320fbd2ab199e118c4f241b58dfa38cc2d4418b881a560a06cc50f29950126577803328e6012416082e305ba06d4a6b8f0b187e02ac199807100ee036424c84a30316091426d84d7098e3bdc0fb90e312161cb430341f780ee38dc77b94271c1a2c5445b83b903ee4522122c1b5187e01dc055803315de036424c818b09463c2c02482dd05c60b04a3983370156130c26a807100ee57c41f48e0d09aa486c261807729ae0ccc05580852a1a10c42da856b048a0fa41dc85190af6290c89a910721c241b48a64a4389da07da2bdd10521be44cc836914683ef44dc8a991090bea07da28ccb331756334c5558d1903fa14621dcd14f227e450c8a584ed19710cde0da8c3f00ee2bbc06c84990946012416e82e328e60cdc1dc45158456505a213d09d11fe441a1dcc9f500ee09141a3c56b08610cde07b8430848b50846f341b5825e01220a4cb691595044e0a482f680f32a345234049a62a151402494d7036a2bbc03c92770af501e602494d700ea4c542a28079006651cc9f981bb0db6) (ReplayFast.packedGroup 6 0x155a39cc2e52b911a262b286890e72472a1dec02f0779227e12b8b3d113e152c2a881412465362637b8b9281233ecc7dd8fb91eaa3d040488f969b0b06041b481c09b034e7414843e980060fa21f2c1ff07c935c62f6882693cf0d249e44139a7f2010c09c4757a47610da1a1c4a109b20d0a34bc7432b26274a1a1d5c906861a5c93086868d2f0d0cae4860b9da61a1a1a1d2fd0e4e088c98383c7007614cc0f0834322e246f434a8aea86875724393853303ba18740f083c725fa088c1a186db0da61a5c34a860b15d50d0e97e8223078e57242518d710852005c26a84c3092a5814393853303ba18740f0930711561d5c5ee834308b654323abc7571116279c1488aeb05ae2f9c14347579e4612c436487568c17096c3058081086d35f6af293de9af717841484d718e4e14cc0ef8d711aeb498417e4d71a66a077c1e385c32a25340e04492a4864305c419045e18bc20a1a2a4ce170521055e0ab815d0a912da6081838c8a2b1bcc25c8514815302a45b441af815206ba571c0a915c50afe05482be845302a41144c7f815231fa576c0a915d9339e0548f76892702a42494cc18152438a10cc0a90431049e05481268c1302a43044cb9815257d2659c0a92319168e05485a2995302a48064c498152497a60fc0a91c051886054862097c302a45f04c0d815253e25c9c0a9294d03be05480ee96ef02a490b4b1381522c4a5b6c0a928f52c9605490b295df02a46594abb81524bc2540c0a9235529fe05490d694d302a48884a5b8152470251bc0a91dad28360549066939702a476645938152164a4a9c0a91ced149e0548526928b02a476a40038152000a31ac0a90c6922e605488b8928702a451b48f18152254a2d0c0a90b41227e054889e904702a4411477981521de2300c0a90c011d5e05487568e0b02a438246ff81521bfa078c0a901e122960548d028a5302a429441f9815207e2451c173128520fe4518efd107d228e41f84671c39226e17183a490bb0b1402f485382d646fc6544851975e022459b484580b60a423dec3a90f791fe61038ce68f7b038c6e68a7e8ea702e408d473383fa50ea385d43d075e0a4c30982e88e030c44a8e46318c6219042ab46f9826e1c8ca5946afa9062cba27cca5114a611ac4a6439187e23b12142d39d1a160a121c6d061071a418c1c890591e9e13e41f8840720b6010c72e884910a21fbc3a993f720ba10ac6d68fce89f33d3c1c690630722416482490610ab640bc357857b0ce213e47e78405085635ec82e905f0bda21342cb86b10ff113e606684f88d5f0e44250905889f33d3c1c89059071a418c19390610942101482f857b0db61ac44ff432789f20c9c82c8e57071a418c2b18f4f07e2030c83085ed1d1e40ba193c4f91e9e0e3483195c907e24184817855b0bda162c19388491f9e101c3f7905b27ee10ac82e44f99e9e016c1c6906320c210142f68aaf051e335c824831125f2348c1c9d2d30a9d0e461c6906320c217b47a78e571d0640ba1c7d431277e265a1c6cf4f071a3f3c2179059071e41821c6d061071a41641c7d04911fe40ba1c6d0612b9240bc193c0412092009c20280cd00ba1d2c3aa918f10a64cacafe82ed0af60b7c81f425988c64fea115cc0d16da308c1ac8afa835308ac867825f2051069e0548258811f1434345817304021f743eb87830fa621840d381a9257a13e43de923901be16e4047431599721aea161c9490832511a14dc30f245507d60f3832683e30e2c42241eb8ce215ea054c0a9007615c4119829b05863a746c281f101521c040fa86f903d610bc2159547286e4a3c74b8505260a101445b42c383e202a438581f50df20e441c6829b085650dc947879b10210a6e8fe9436848f229470042418bda162a0fbc9cb15022aea0f8c3c3015101960208064832707dca968df2815302a40c98d9e83c7157c60f41bd88ca31820c9c0a9037a0e441c68d85286e016c0f18d750326299c9fa957528b9064e53482e505ae36ac0c98d80815302a4a1b808523f9078e1c8838d05c651cca2e8a66815306f4a1b81f1048e078c6ec8e7b1d3a2bbcaba8e151e4e057405441e381860e4a0dec1bd03e229a41c78391071a4fb4a1b80c300b6078c1208d9f1b1236146be855f0af2097c1238d711b022bbc16182ed062a35d462c8a7b01ba0ffc188829b11461632120c1f1037a50dc061805b03c64fb41d38a69044e00ac02086af1d3a393474484031dda097c120805d048e36f43a58e6d15de508c39946af83e206f49f694370186016c534804103c6296c75b8e6304be091c6ec8aef0d5d1d06020802b0abe15e42018f2c8d5f29a41c783911d6e1abc73141e3a7da29a41c78391071a078c1c98eb71cc63a743a1945d28e62e4c357ce151cf60574176831514f50e4e55a8a6883c729a41c78391071a36246c28d7d0e8651745c98d8105da0c545bb41bd83c607ac1c8838d10ba50dc061805b07261d046c48d850e861abca2e808528e606f42388d748d5f0e341c887411b0a21fc02d81f1048e17b43574741818629a455a81f08d5f29a42bc855f07220e346d28ea10d5e100c3a1866916490e4e0f88a690e82091c1c98da50d5e00ac020840311e10e4e2af8a69071e0e4c5068d711b124f941308d7c8e83157c534874104ca28346c448798abe251242ecf2103e229a46cf94370fef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x361440184671e1936162348465139e27b41828960931f263c56d4d7b98c211945424d43985622c45934ae38e520dac5714d3ba14a23fc7cf42cf85a20b3c2bd4d318c6e0bd208cc0270ab6101408c4ccd9a7657720d8c1b1036e07e2652ca6700d129462358a5098b31c7438b8d68982f2b4c6918057144504ae09581be97474b142814b3381262f5c5b6460d856e183415d4b2b859a396a300cb130d96180459e4ae996562e8a253c02d00523cea21cc4a708712a5623f82f8931f116c0fb48f3812a01d40388d7a909b213422d8ad519f635a4a2d8d54909b2af46728d4328b634c22dfc02905da057406e85be8ec71f448de8d868b7f04343b183ada31e1edc6d8935a84b305c40ed87cf064502361c48385070e3162043c0870b7d01a60348fcd04b2412c217905320aa156c2f680691f9a096482595c91e9a40b4202858b109a4754215904d20a2165c2de86b10d6e46da034cf4d20a623cc82a8259209610140668027010a00ec999902d0082572c3a5874f0eb210a48268069011a125457c904f05ae0eb481e48f3880a033401385ed0ab63a3c81642599e9a1004829855f04b23f340668ae884b3414c2af88f320aa3d34200887d0fc6469c8c7898f152a10b4574903904b24132574c79d20592a567a6937d04de50bc81648f3876e16d44799052931f3d34829802b1d0640b2479d055209617b48168f4d29de3a0a461c5430a9656e2076c2e501d91fce10a8d848cc34fdc21f88f30fe5163e2fb82cd2a9d0ad6443859480f301e415a8f02894f547c18893c088732a5465242b586b60d041888ccc837b2a140de8d9c83870ad42e285c3038618dca1442b58386073e31b870a838719840e1809d012e2f5c0e782b5263a498415fc2bd05ed0ad604e80971cf1073e8f78e78838719840e791ef0cc2070c1b881cf0e06498415e82b505ee07bc71684a708720a1a15ad375039e49841488213260a4cbc15a41cf8cc2230c9ba82bf2a564c1c0e1837119ea0a4417c82bd0b1e2c942f181cf19bd163e6db87571c2d0afe15f866105fa077c2c742bf8cc20bf460b8e7883870afc0e148c386f2569415f8e591c7e025ca9942bfa63a0afc1cf4661a6ea299c1bc81cb0c8654cc09782e90ad652f4983870d0b8610bc46184a909d219843074987931e50fc71248c3894a03da447c171047e3b2a432d35106da230a375c1fd061e5222374c5eb108119d62dc9192862b1c4c375887b062a19d444886e92a991bae3898865111e1baa4bccdcf24d90fee02d8b0d14760c1459441659332261c0b2899481b325e406c8a1b0a1628821dcc3fb077123c674988f08d9b4b1419c46479666332215ec60505b647cc36686d10d8e0af4323805b251e2ba46de814d12a64a5a6ded29b09d12ba632382bd0c0a0b6c8f98ae90e131c244a94ae98da249e4203843a8c8f1b4432342bd857a1b4494b42bd8c0a0b6c77a91f30da2254c15e466389723032323c4a108760af615e836b0c0a0b6c17087d105760c94148950b0d9a1b1c33186130c7e18dcaa48e610fc21b0c5748c3f03c236bc3238533032636f46e0c9b7273e0c3466f4dbda73e37ac66f42bd8c0a0b6c17087d105790b86170860506f20dc415e801511b10b8631f82e0916b4c7417e42e1a3be22b414882e1085646b4983859485c310c4148809d012e05fc31b93070c0a0b84991827f249a3b1c45a84971dc922d69ce880107aa13a2170c2e124763be414344a58da222b436286cb057e14a404d93751cc20a4224fc05b26ed0afe15f86d111590afe25286d11c0a3be424f85ff0e06159c36286cb0b8647bc59e809b012e027438385571b7a370445a82bf00a232026e0c6d11df2170c04d85670bfe155c04e821505221784ada923726d136f6a37852726d208546e08d7a893f1b44ac08e3b093e10b40e24dad88de360215ac1e9037d073e15a846b06220c3453a4157839e055a0f8c1cf03e100fe0e7803e8f67073c3d9411f839e047a6d5c1cf23b111f60e7847c97b3073c5ec492b839e24aa61bc1cf27b12dce0e78c369087073c4214789839e1e223c5c1cf0f15076e0e781da8e8f073c3a34787839e1e1a377c1cf0ddd211e0e788469083073c4204ae98d9a1b1c294498b86f2048248dc21124ae06fa481c69b16e51c2e3928ae8871f0e3ca18846708d22f1217acef7284d074689385ed2249059638d894d041204d4184864d05ea1c2c41a957d02ca266c9ba80e30a16264c34c8a6f130a040c0b094970ede184c3df8c4b275650f20b2d57d05d6466428480e31326060c6fa898502ca07444c4470b839e0bd43268309026a1c6c10487730f8221ec48f8161287a19dc4c280fb0526184c174837506e60d9c144899b01c626244cb898323321a3441b81f085eb193418481350e3608244c5870b12061dcc3e0887b123e1fe40b0943d05ea0ebca068041005217dc2ae862510ea10149fe490393161f64031470b8c9a0c24a36891b01c62614097890313261424798926f067a20d43e0887b0e15240e184946d01c6060c48185031c6a36ac23a8991233649ba481c1cf0c9a0c2409a83890e36082434286a513120d14412927d1c863ac448187d90faa10143b9884102c217ac5264daba8da038c0c185031c6a11d44c88dfb276a1ad4aa2881c9b4b2db41bf4d9f9766266c02b8a56967b159c36585c30c6a) (ReplayFast.packedGroup 6 0x4045b88367119a29045c18997071223a423a828900662ef45268a53026e2d8c051949917820f3ca2c4101972200cc5de8a4d14a64664419877d10621eac41a87730a1e1cb4104813711ce239408188f506c624649ab815f03562f04080830103a605bc01386a517061cf414782890b92521c4cb8b6304f2184c0b685990ff9116614c95b316e22cfc5e28459179a29345298dd91b2111669ba8299967e0a6438684db071d0a6659f8bc517421c8c0198bbd149a294c09b80e329662dc414c850f0a162f345e084db08b10a665d08033177a496414c849a967f3a545268a5300662ef44438ba128b6135c5e54b1780ae3ac2526c4d914991abe35793de949b016c26e838e806700cc2648a528067131458b870d00651fe618881350cfa0ebc3fc93a7149a380258bcbaf132e130c2338bc480673a5c0198bcd01c62c5c5d08e450fba20dc4848e9c962f130c0198bcd178a038c75084c71796242441887c7106a21ec3e0877305821c5459f8b830e6650f4326830901f60a4c33b8613162e0ba2758c28f132d2cfe59f91d29d432f140718033179a2dc4a888dd91796364626d8bae8067131c74e8bcb00662dc407193291b211cce18487329b2314ac750883b0fbe018c5d095611b213a860fe852f003e2f0426284589d3b130c5e2403380660a3c2618d909d2f131c5e54d91898a0e3a019c4c3178a038c08182c102a22e841858adf0936142c5e086991b22120c1bd850328860e340ee81e90066106406a88169d2b13545d74e8f8c86541259fc2930546393c5c84b1791ce23945b8952306ce2e4214ccba115be2dc45ee8b17167e0a64a288b83060a0c1c52984e717950a660f3829909ba294a14cc31105312cfe5d08baf1d1e079c59f8a5328b60a661828bcb05322e0a747cba128a22e0c182830714a6137c5e54b3f8a562cfa744c3a1052102e622787030dea3a0c2278e8908a202e41e19195101a10ca744d4870b993a162a393e285970b2ca804e838ad62dda52acad3217a295273fce7b0ce23f0c0ae90809cf715ec0ae8fc69cef563c9f78d618ad6199c5bb4ae7a02a3d2481390011fce2b9c6b0494f92c6259c4a6895510c6253a736c17308f9398e7229349257d05b613d816d04f139862879523011234025efc33b17be21aa16dc2db2409110e2218c36908721ec4214e5da3c2224248dc1231235396e2a592c09c9b15d46a9807717ae07e2721c20b13f138fe9bc92652af921be43782fc9c77041c7bd4e3593fe34842358d24991f083c4024c89958a0c146444acb991e0c145654d4587fe35122c4c1071e6d14de35885970a6e16f2238c26508e1002e00588490b110eb606e82ed07591eee06e85f70f75373e84c8dcf1f1d38ce846910b1efe04648864e2d8d6257026e7d12f023244b2330cf7f220a42dc885866122050fce2a383f29b0b0d246e7400b858e002a47ac36311e9052e0a59534827f04fc0b44d6b80563a0a468c6fb11a10b2e16782ca803b004c00e4c598e423162380c2bd24e10b8625282e08a4b081c380413183ba04c210cc1e90431049e0f4812685ab006c16a44138a8e104a019c0330a49332617182e50af5248e0c889228153170c0544b678abe515a564c6d115910a7e131829e95db0cf45b345a38aa2168a4a2c2a305f123463798aec8433077410c412783ba049a429c2a305ed1a766c289fc8a5b036445b846903150fce2a8860523090d1e4fa841908220d1c2a183c708660fcc37e930309fe02ac76443f38832460c6fc81e907e50d1e20c8c57298e378caf788d107921a74ac7843085871164296841925c2531c4a482c30822315c37e848319820044af783c7068d14b62958a430a1e30b40978d6a88b314b429586990c8629bc719805b046a252413e943510a6191c23284590e1a251461689ab06b2516c0318d2d0fba120c3c18503288605ac71a48538c8614ac719805b046a2524a1a8a6f04fa14b4716866919921c341888c2d23da0d643ee878300b61a6427494071b22140ca2188531c6b4b14042842b28c2068a719c69913ea4b84a6388d1253e378a716c235129225144d54ba389062e8a537c69914dd38962058085086d13d604284f5257d387672382e89c3301241c64e158d6244b2701c07529cd007600e80751b0d37ee2ca84309be7273c23289d09bd7335c2338cf29a0f4adc56e8a75061a2b4a64bc20b040a2a82437d2670cbe21ba609cc1318d6309c1818cf89827325c6094c6796b20c4451d4bb3873a4aaca4f488f8a86152ca7b428d9336295c5d98bcd051a2f3a43bc7251da614a23d9c7251da624e23ccc7ab0f8e223a340c67f0d022dda1f5c3eb099e0fba2c7c65b1cf10e9e63481f708be2b6a0cbd0d3223103b62b58b1301da1b44a6188b8832b100c0158563280a1e6201fc2cd007d01ae2fb802f074e0b3443b80dd00d6341c633858f032e1f8c0ca871102a61edc3d98edc9bb3376429583f1051e0e3a6ecc4671bb20c2c2328ba09bb3246407184650e1a265a050ca2f0046354c1f080a108ad373e0b8934e883f062c45b8585083d2bde2298a75184e2bdc6214d378836528211cc4a30719002e3db918f05da34dc0058238967f016c1c746898ce21a223a4c749167d37363c587b104f136061888f0897171b442e28d81249207845c54dbd8ace2dda6d8d4212c0536169c98d229007)) (q (ReplayFast.packedGroup 6 0x15746b74903861601a247ec05b28310ebe97b87d910f60eba075c03901d508a61718228835f012402d8035093a06bc9b948e79af621fa472d2b5165d23261828b109143190c07b86da8a5314a47d885048d8716c436147678ece2aca07ac1e703d203d240acb511b4e205244ec699266d21a6019845f17322ee4353485988d62d82427d39f136e321c6668103061e01a2415c07710192056a7b8a66822f07bc6d7811709d11ff65b686da8ff7006471345d38c721a6c1b786d68aef1dcc40c887b0763116496780430e2e0e14ad893d102f6192c2ae942b0aee185442491970fde1e441d888690ba61bba3d9ce63161e13b495d475399ee119c6e240bd817a1d4c1e8479f841214723bfd37b13e91d9e54c88df151d078e2bc81e286970e0c10b834a8e930d1c296474584fa30b41ae8a428e7b459c1bf436386c62da2376cc3324ea483236fd375260e18dc39289f5120656ba35ac4f300d91aae185915c8bd317a435586ee869706fc96381c483530d2c0d4900a8cc742fc1bf43f7a83635621a5c1a906950fd61fb83f51ef10fde1fb840321dd188e138838c8afb07fc8cc91fb1cc1139628484e489ff0f0c50044f58f061f4c27a8da288b3081ca6e8de486a333641ae8b38854b0a9407c434998b2387a19fd36500650c864e98adb08c607da16cc2d908ce11a456642d992c611944b0427382e21a346d5423b8e5a4322046cc67165101ae147806b013608ec046838306fe09cc969885284e70a3c11d84d509b61cc42628e76811b135414784db04761cc42628e7704764b4c035809b051e0bdc04687bd05462b62046c06b04e6026404d83c307e2016c061808d26664dcc160838d06a200a40188f9084e7135414784db04761cc49f7806b012a026c21683c3081201f42b38b13092e4d742e394c329aa2ddc27f85a3126e2e1414b8272847701ac1e1840909b628d458986cb047618bc38191ef0cc501ae14783c30812136c26a83f100fa030caa992c500d615fcac783d50afa1c34592823b05fa48fc190880f011b44047bf8b232ad101ae9629553051e0f0c20484c509b60fc403e805b0b6a47ac10983490b8a170c56495bb2a9230a42ab82d9073e18448908499011a4cfc19f815f194a3fd488591011efe443c03590d086930f0c20484c523d6084c962828f069201f41e7c56b2b123caa1a4c4d5051e136c39893ef0786102426291eb04260784962955307e201f402d80c30ad639dc35782eb05ee0d241f794eb26e600441c69333094e0b041a8910b211a44043a48f7e86a30d448508f9b2aee44e21a8c3511a7644f21a8c6710d121d1484d80591f210d263de92df15b10c8602d83a685334fcc0304273831e254a007c1b1001d092e008933284771b2c31f862f0d8a32ca0e9cd230622335a0d5d1ef2a8d05b602d93b31a0e119467a415f80b60a3c533410b8ae200ec119810b09463f62085cf4502163fbc0af82e5204e17dc06e8ffd058200a40ae8495203e40740868c5f0ed613b443a9019113210a4812415f821603ec25082e882170b5c16f90271e8a3f8c0208ffd02ba401c160901f1d021ad4085884f0ece1d94415874d00b2119c28b410186da241a019c1ab02be2f3459f8bc502021c6c0198bbd0cd2293452984e902da2dc430c84b302ff0f2c8d8416d967e04043348a4d00662ef45298bc5035613a41e1816d1742057c5e6871b041205fc5c1823b0a1e1fec0e98ded1c7e03ec5c882930c260d9c174423b967e04043348a4d006613a40b68ba101c6085409795ad06e656946fe94bf0dea317440b41d382be2f3459f8bc502e20d4447d92c9019505fe0b68ba1119a2e44160815f179a040459f8bc5149a294c47388e502fe038c1258908835705b45d0815f179a2cfc5e281010e3600cc5de864b149a294c09b830f06122dc45c188cd05122e445b1838702fe038c484850f02e220c444e87c7186e09cc984417f9ca637d20afc101149a294c0b68ba102be0c3c1848b7117060dd40e591ef2492077c17e415f82da2e840af8bc1020229345298b3f178a08240198bbd035605fc5d7840507f234ba0bfc3c30e3619a48bd88351bee038c1bb817f094a1e7a0bfc21506ee4c7c1e1843b1192490c0bf8431012e31742d641ab82da2e840af8bc1167e2f140808033177a192c5268a530476142c0b7d37501c505b659f8bc5020229345298033177a516c0318baf0fb20f0c8bd415f967e2f14080871b00662ef43258a4d14a6082409b872911fa29bc0718b7102060c3c375949728261dbc309881512724ed49e8847507960fe4a218baf08521022080cbcb053204045e6815f17220dac608415f82022f345e5829902be05b45b8415f979611640718299167e2f140b7877302be36420b7cbcb08b2038c1a48a4d14a6040c0b786df02022f3459f8bc50efe1f2c6bf8d8506422f045c182930c6e1ecc17c416f82022f345e5845901c60a643968a4d14a62cfc5e2816f16e218dc0d5850b17821a6449c84db253e21dc32394c71bc5057e5268a53020600cc5de8209026e2c5c0af41ab841214bc8fd89e682df2f2c0808bcd053205b61ba8d3082032f2c22c80e3053229345298b3f178a082438a91990a1e20c441987c70efa218408089e706a21a3472786ed11f6340498488a10bee188c42c91da820300cc5de9199106a206438a872d1722) (q (ReplayFast.packedGroup 6 0xc743e587cd10321ec413b93170eb612449e88cd08aff08fc8e9811319a204dc0568ccf0a0a028c4f2823508de0fb42bf82f88a0b0e2c6e640ad871602b4a0e87b10f1506ae08892231b662af2088d50f00a2405c32f87191d1617441c58111157a1aa42f885b9018e3274a4a82a3298233445908ea30c9606ac669868b0a1a480c42341ab831a47fc68585048223014455e86fb03562514088465f818e3362088ce8b0716405c3428abd0cbe190408881d30622174438c8c9d047e17c4911869919a64b6c3e488470c961244668411199b2348c5f88111195d197e54c8aaf02222a3a320d50d038648b2283cdbf0a0d06ae4228051957a52ac028822f045a386c0d5938a88ef39ac16e811280a32af412985dd0a960a5c248822d1cd62f5c49880510d8656321a8c22f05ba53da18fcaa712b1084673582d7022506ae55e885700260a5c6c3923b04a602dc00c94ab092206ac11787e10b0257c471741ab845e457a0aad3b309b25712080c35102024ecc02d80c70a5619744f2411582022af429593b300b64b5432f9267028208446c480bf1b81040655e852b051604540aa8101035505562958abd05160894248831f0546241c0fa888f05f22a0438181551b5a20fa18fc52b02aa56bc41f4115957a0a5c248814111864b544298703022a56ac91d831f2b1a372218fcabd0a560504429828b0922006418f938d13e90d460638be4863f0fb42bf92d4818f2af40aa814100b6031c34e830d2bb2214c063831f02a90d1694f8c18863f016c0d5d5af13e90556063831f06221fac18f8abd27660554a4a83111552192c151811303563a2c06391b3155e50d480b80b506a257c4559841b1abd0c7e55e93b302aa0a8c08980c7292a06ac639869d1a4626ac80b80b52be2342c20c89331a32349c2dc918882ab06ac74580c718e64ecc55e8155062232bc34e89ab063e34649c18bb0863f02d46b989490e061bd437e82351cb233049818d2723a62ce414988de82ab06ac06391b327662ac4547831f02aa50d4559823512924e0218fc0c70fd506ae0638c730516565c235950e818f0e1455e81ab09b2031c188871d156611dc4ac872f151e0d1434688db0faa1f1c3d98a5f0922190455482930c961d9c18f8c37146608f42e4928d0de6385a3d9cabd155e1744420864b09222aa2397c4d927662af4151864185ee0be40ef86f30a650d46137835b0ba20d4223bc31115664ecc55e822105162abc74585d102aa2a3ca4a82a31552405c325835b06a23c140c0812f10c90d4638e8311070a0e743ea88410d1611dc555415586222abc1458e8b2b22405a063c4d90356349c06389fd27662af41458e8b1a461c5c558820702aa0d4459c839d0fba1f543e98641195e0a8c80b85b90f6611dc68c46418f8e4ee45d84155a7660a2c7458d230442026c39790172b2232ba063c1ab1a4e031c1ad8bb0818f136455880c30356349c38b820727662af41ce87d50f8e49b46ef8d190d16031c946921f0de61bd4a608caf25b605e411e8b731c2e028c74540c79a32349c38b8207073a1f541c28b39193e05cc28680c7122e05543a341ab8356136497e959683572c2426c80c327661c9c55e8343266a377c0ef81ab14f2190458ec5c30b8a544a320d3b3157a10ec218841b2a261904024934c83570bec37d81aa9613030c93692a706222a9e5578463154d2af663c805b1cde2af45848b1d254e347a58ec46b2a852c266e38c7916a22af458e933916112d4626c8d1e957b2af466b4b1d9c2231e255ecc791c222e5c5908c7900b639bc55e8dc708c6506c2358ccf19a6377c66a4abd98f2016c73792a708d6347a4e0c805191e390a29fc53f13fd002e2bc800a80430084a7684031bfd17f616b947c88a308b473242af852e0abc9a9443f8986344a1dcd00722863e6c1dc913e884b3394641830515790ad621f8f82822f04741a183c30b8610a44fa8569094250a408b82b50aae378c1ef879b1da213a215ac11d06860f0c4fa8429079215a42508495056a354c6d8879b081e3a121f3c2d90fd50ad608e86950a9a0d0c1e189f50852170c1e48569094250a424a811700360fb43838611055a4cca08bc4950ad2128c08b8450823b0f24ac793ef0ad2171ca6182b5078610bc21483e713ea1d248d684252bde37e43cd84c7090e08cc768811d0bfa239416b82a9138244248928f89080a2c524e0c38f13822c5458e82d906122cfe6f9846708d232424e0c9c11f320e340ae894e87cf572426b84d9110e15a429e958f0b8e530c15a83c30852130cac683e7067a3a8c3de8b85115612c21f3c56908520f0c15a888709ae130c1f385330de6563ca61958d27de136429e95890a9222ac575866103d23caa1f3c53d27de078457542b5878610bc21485692986563c1e48b3f0b2a0ad4261821709460f9c0df80f503892cfe05e879a8b430e8c2d04b2f937e46ec0194b17938626f428489ba887f10fc7c24b0f9da63752585c5a50d0f15ac74693330d0e171a564cb0b060a28e2529c17103b528d651a84a8825b2b640c0812c846f124411b84e8949b18bc9f743bd877a21f479c45d38e4a174a520c05b132e2e0251ac4c728dd1cbe1b6923c8b3f39f42cf872e93cf45dc7de907b056645ca488cfd71fa624447ea49d380b64be42dc9524932f016c44a85b9274524de02d87429213) (ReplayFast.packedGroup 6 0xc41168a2d11f22c2c78092c5279a07dc12b8cf7132e01642028f9c84af00c451688f9045a4b149e6802f1292106c3438f0103ee57a43aa866909421254251819b24c610144f341f7806208b451688f908361a1c7808949258a554c9e684db116e2f0c4e9915080634b1402d8031126e2b6c145822f130e03b403581f7074e02d49c3891d0d5e15441cf8b450872095c1a6823f00b217b4861439f80b603b41d3822f2aa6241403582e305ae0e7c735841d25ad0e7e02d80ed074e02d435792c52aa6123407c41f780621354076c05b15b62af42a0845b2ade07da018c05b006203b46514031806203b670980b1015e03ae14b8e6a806301ac017955300620a2c117822d2a260bf417b849110a60a5c2a586f30e060b7416b82df0daa2d743de806b236231746cb84071aed00c6aa9805b26aa08bca898869052e176cac5846e805f4b14aa9805b076e0a3c017803101da08bc11693cd01d624dc17e82f710a60a5ca8982df1cbe0e7c709876b26aa405c434958b081103ae9629553279a038c01983b700b6153c1d494191c0e11940758b808753016c035840909c2133c78083cb170252d48cc8835107620643ef8e4514922e6c5bc8b7d28e903b6147802f0062554c02d93610a9e03b4126c4db11f903b6aa9828f005e00c402d93610a9e4b141f88e0711ce03ae110956f19cd00be14783b72aa6093420083ff1e8a3d8c01783a901d651cc2b788d901da20bc00a8fc3092e3edc1e087e30f6e0ef48b082c51ddd0ef6380854f230103ae147824d08020ffc7a283a91ec60edc0618fa9077a03ac41782d3239e1fb43b6875f12523ef21dec3f12aa6016c17b91611b3a0b1c1768d7b08b655bc60743a9876e0b8c17282d70ecd0c9e25c923480cf00c4033824daaa6016c126854f021a01ac954424d849a135412fc05b09ae0432126d2c500b60934408854118c24e1c145822f05ca28b477b88f91a163caca278a8d285109361db806b0875090626d83a680cf019c01841999ffe17b47fe40678186002403380ed1a961e7484a8fdf0abe519c034807d10f206643f690870ebe13bc8494067a8ce01a403e80c31f163ce47b3855f00ce09340ce8f88801353d42b183bd0fca465c0048f8b04823d7a004d4f50ac60ef43f29197018600ac695879d001200f4021909521223f7c12685ed1d6611cc3f388270ae614ac21e946d07de131413e403185160ea41f8806b064e097c2af80310ac609942f68f391ad63f7a2b1c0c31f1a0b463ce909684bf0edc168902504be500c86642d18186158c1328fe30f3a3d12018c3a907e201ac19382d100623cd41328f6480630a2c1d483f100d60c9c168803128e61e2c24e85891c763f1a2c4c55f076e09942c48ae680630edc2e982650bb200c479945d39e8e097ca018f6e85a3157c061802b05a217643a083b3033219a417582ed110a057c16f8ff085a3157c1db80c310fa4714a1287e90fca0574004885f232e1d6ca3985d305a219c433785350a7617b430f8fe506ca09323add03304ca3f222e9d0b104ca2b9a193c3b701861d6c3d9855f108a23fc8e285d302ba19c41939473214921167ce8f611e7620fe01785d88ba7157c47f887d2146545c3f243a9876e554c02d83a92aa21d6c2af85d3021a20fc2a792f90bda38847ce483f80b60edcaa8810d0ad60e4c630822d0d0e15442d294d50f9b514c40845d39efe3fd40cc908c87534b142e987cb279a0ea497e82448ba7554c02d87cd1fd21fac41f822b178604342e9950c907f0edc20083ff096e3f0a3f5d2c527991f3614583b728051f2e03e856b247e45b23d9ce331fe91ec625a84a88f174b14aa9805b05ee4dcc07593cc8ed70dfc3de95508ecf45844178ee11f511d6625086da8e7b10bc962873c8eab3eac8b1474f9c2a44aa2ecc5ed1a89150602d8b7502190ee6a5f8f1b26090ece8f1932a81330a5c04d809501324b4c73c81f905ee214c379854125050eb60919252866725cc2358b36821b04449d9408ba55e16bc58f930c80b3022c251808b1f364284ae482c10666401c066910b071a01643a583ad21ca0b7c8ab810d22961254045433381160ccc7cd408b87664554aa88f9b2272442c11c83b9200e01249f9838d0582057404543b9a142010406695cb0eaa1fb449e43b3a272442caa88f9b0ac608e4850804103320ecc803815d1c3104367cd80df021a44e4aa885d92215043608683b922a90436885802901be17d4169815d021a1dac43a8899229d08e63ad8f9b0472401c199c42b2286453cae482c12216128c2508495071a455c8a5802902ba13b462f4239810a08e43b390c0847308e41c6910b1f36030c85080590e9e1d64277914e847308e4042876721821d6c8858571258a554c02d93910516428487282f706660bb453d8a45047e29623b3c07d05164a6211cc75b1f36442c0ae82388eb744e47cd90a1008200ac20080c324610ee61dc842f200d0ee604285692216045c0358429051e57247c988f9077238bc4088343236a384a397c4a32aa1197e9eb840e8c83086c44f45f1867a1ef456c8b312a5223749f84195832a50ba2bfc56b28bd09de2b585c6837f01440aa40c5810a03140df816b03b506ae1ca80c6822301444228051157a3a2c80b950f0ba2197c0889223038606ac32080c705d62a6459081fd193a08fc0b8857f0526)))) (q (q (ReplayFast.packedGroup 6 0x3405480d101a655d404c800d01a200d4599837b03ea1c22006d553001a0afc002400daaa600140548d74800b0014aa9803f05ae0bdc002806101aa084c01f82e5258a003414780cb051600c4a438ef711f2342c79540cb800a0184709800d051e02ce02d82411021018601f82d705ca0b8c00292c52aa6003414781e1016202bc05980b51cd603ac07c80311dee01840c481a70a960fac8a2849508122042030c005007e0b8c030403f800a02a4ae4843a800b0a3c01a80d1024a034401a9575001a0a3c02d800507060a2c599957114ce3bdc71c4005851e0014189809b06fd001604d9575010a0034147805b067a0dfc08981e725a6001406580d70cc63cac01f86851dee247456d87130b7209b43d388910fb61afc722850d1539035e02d80d1010a0034147833d047a53a406d826701ae1e9c518891d0fb63684a29941e81b7016c01f893728a6252435340d7847a021402d82670f4e1f6c7228aa10b720a2c52e8bf716be2a6a065c05b154a52d456a8a3f1516394418387d715ae1e8c77b94d104cd001608992d303ce0b040688085001a0a3c02d833d000a52d41e0828b03fa032c11e8bf704ce10943d087a70f561f6c98b83cf17d5032e147800d0782016c1149575010a02a419e86631e56056c77b841f02e60522002c1130582016c1149575010a003414780a9067a032c331823d29d22524002891d28a60932002c05b0186036c0c68e7b1cfe046400280d701fa51248408f5b121241ca0c6c5b927e2514c520850f24b22e6208cce7b1cfe0bbc0ae839e81b7016c0198adb04ce514c3d48895106e4662065c00d051e032c06d83fb02e633b41828c8a81b7032c0e482c12aea0214006828f0152016c19e87130232057406d80e306920bea06dc0db02ba05cc10e818d073d0466065828f00b608a400680a9199204640b982ef031b16e45ce830516fd046622080e281970a3c160805b0452034caba8085001a02a419e80cb03463322089c28f06fe0b0402d822901a600d4aba8085001a02a419e895302d606348b781190226032c664841f0347068c07183fb088316e4177d0811eb6411420281072065068e0fe81a30f021df43d387d71c8a0bbc5bc8c6b0b7209b2177c1fd03461e043d3877b103e1e143be805b071204d43c482ef15b633b4a4392bf0816110447c8ce085df1c4c177826d19fe2e72177c713071217a42f682ef2085107e02d94b5078207f40d187810efa1e9c3eb826d079e33ec63785ed20860bb481843cf860a4aac64c40cb8196056c1e0c8c91659056e02d8d81296a057407e839f02b60c145658c9b1146135c520415b99f633f467885ef09ae4ea452040cb82ba056c17d80fd01960f0473f839e8783016c52083c10b72135c56d43c189ae4fc21cfcf7b1f863f1c6a4855d235d0bee0718b29160e16e47bd82ed1ec9056e0ad830506221c5c17d80e307f60d262dc92a485f7016c5da80cb19124514646411980b604645508ad514762ed4563411980b600fc08c8aa5147e1c8470f8e5104024e6c3ec92a5228a14cc43d85ed14aa1bcc33e82fb1515046602d87130b7209b43d388910fb60464518954115390466389805b073a3944a0f91450226247201fc0e3149e29245da8a56801b00fc2b8811928ca01a4aba80a9018600348978f8f225a42642ad85ed080a4a4a006c03f078600fc2b8811928ca01a453582c10076103c0548085051e10ac04d837f06264abc00690d922564864892400d8186003484b8f8d21b6101401480410f7500362f68b89080a3d7c7c28f89092a089c2bc800d1f0d0466054828b2532046214ccdcf2001046601f857128ca0a3c08c806106fd01960858f8b212a019485d4119807e572401d8571081e519439c92c5051e02a41b6881323fe0cec37d86f10dfa3bdc2c0928f00b6101c274843707be102c6168a4304fa398c97d946d083e07446ab403f851e02a401f8009a512002488b8ff71f02423c08c9114807f0a3c01a80d1007e049616b840f070604942a38b331de900fe05480c3007e445c8959097156a3e3201fc05b045201a414580d12aea0214944828f067a00fc2f6834903ce0a6404a809b171216bc331429980b608a414580d301a200d4aba828f0812136c26a84c507960a641e08093073d0f0601a8085067a0dfc1e086632a4201d438243c18316388a14cc05b05310d26042833d12a62aec6d2816b031a2e2426d84d50316388c679834916a50e7e38284a8853335345668cf308b2358a01fcf8b21b244b401f911484af347459b80cb1a4908de2b19116815302a43869327046e0a3c2b580a92986171c2d288f900d6290c386839f0e2e09f211bc2e50e1a095c054d46701520de414c40a9a5fa0a3c36894670ad601f4035805b078202a4ae493f306f64b149f484a9046e071a054d2fd0d9e1b242b5806b00b63e4c23788f90c6a16942c980a909d10f0697e86cf0d9201ac02d827d0b860ea47c98aef10ee13a21d4c05b286a291c4818896873f15aca6185c70b4a23e402d806b286a30b40fe864700fa16d419e83cf04fa4b1404292a484af4fbcac794670ad601f444393c506fe198c16b91310e7a579a087c02901ba043c3b2874d1d9e425a0fbc03103ee093626d881083ef00c402d81f710fe2e04232824c83ef4b149e6805b04ae0fec1cf846503ed0e7e5648b2684af) (q (ReplayFast.packedGroup 6 0x3cea057c3f521d643a41fe8f7481533d141328fc281270754064894080cb08341028cd509b22a62030cbaf015e02a459b806500c234740498d17018e0f744fd8851019603146568d31069a011c69140cb815202bc03280c707ba27ec42888e3155e2ebc04980612afe2cdc61a835f0206188c80240c7975e02a459b8d2506ca018468e87150126019468b93a910a20a3c4fd40c58c86312a057c0a9015e27ec4288033018e30d40308d1d015e27ec0498d1701522cdc19e8da308c234143bd881f0f8e0194062821b2afe032c69283b5195a1a4c6298bab1b0a47a427d823d17de31dc149840b23a61b72065c0c7186a024c68b80a9166e0cf40308d1d1b461e0c44980c52afe1a2c27b84df1a45031e032833d0126345c0548b3702e6018406540c5867a024c68b80a9166e05cc0328061018e021406280cb86ea095a062c0c7015e024c68b80a9166e0cf40308d1d010a2abc4fd8173040655fc61a8f250206383c7ab80c500d1031e55780af13f60cf40498d1701522cdc0b980611a3a080cabf88511ff6374c7a180c58192055a057c28f00c902a603280a926ea3492054c0611a3a1c344fd820d175e019405481230fe632b41a780af186a0dcc09040af80c234740498d170a121a2c26f9245242502a60308d1d155e08240498d170a121a2c032821513f602a461a812f06e6392465684e5069e20c490987c70c263872054caaf00c234740498d170a1201941b08b951a461cb40548417195902a603280611a3a024c68b836113f61a2c0bc80a517aa02ba052c7cf106e1392032c06513f6335c0308d1d018a029405486df175e0a4408a91ed0faa1f1c2308d05017e178c0638cad26d20dc405e82e11581031e0498d1706821a4c0bc8323047a0a1a05ed36906e20b8436d40a580ca27ec0308d1d19ae1c8c0498d17014a335c05e833d2a6630d41a98032817b246c0308065018a1b7c4fa80bd19ae27ec68e87232b361f543e38d23155e24546878801018e129408b8291273a0f843d893890235031e0498d17087610dc1e384a30942125420d81c51ce2155c1b88db91c8e32b2062c0611a3a024c68b8d250a12335c5d7835b24b102a603289fb00c2347466b87230126345c052cb372afe05cc487803280cb335c0308d1d01261c34abf8baf1dbe4962030c0651a4a1c9c94789fb09ae348c0308b37110e335c03284d92a1e37c43ec887b10321dcc3ea8aaf0402024c68b817329e60e142618d0f026e05ec2798459259e07b4ad8874700a602943fa4065910e335c030806509b22aba030c4d71a46221c66b84d9155e543c9838d25124a249c0308207018a379204cc30f0ee1024e04c8093018e349406595df0151031e06380930132130c68782230d320d0c26c8e8f107208ac06a40c78132130c687833d018e3494111834309b2135c06acaaf026e335c691950f29e605ec29282470c261f6407d94cf0951031e19e80990153136405480cb0132130c68784d7018d032e4438098812702a404c84c31a1e4c1c26c84d71a4a024c19e8887018f348c3888aaf040a24944938cd72a1e566c062c7d90fbe15da049d3071a4a1364557921b0126335a057c28917dd026605480c3013227d2054c9fb051e335c0578d2525fa02a2057c9fb00b62abc38680648153347434c828f19ae02a419e8839018e244c161870d186a0d5459b40a9851e335c68e925905861c3461a8b3700b62abc1048723073a1f743c187d90ee61a6435586f9010a2e8c68740998186531c20c92e1068e1044a2186990c6a120c1a24065840e1c5c35483952bbe0e743ee8837166e02641ca86a9040e1c5caef839d0fb221ec40c87730fbe019204cd1991a39024e5d782071b421f6443d88190ee61f7c1ca8065924a249c2618d0f09ae348c0e983b080c3130c687403f81f6054c062400d80b621a49aa4005801a0014054805b007e55d401a80d101a608a4147828b00c2489c0378547253a0194049837b10d636fca7d814b25fa0ea413e40938ffa024c5174065851600fc030806f244e572402d822901a602a40689575001a001403287fd260e1c2c27484a9081203c4a24406581a6151c94e828f06f621ac8ff81852695018602d803f045202a40689575000a0dbc1bc870b25fa018403283c309d1019602d803f045202a40029575046a0de4145836f0e16003497e828f067a034416b8061085623e41d3806905820214255941f078630b413e864713560e5c3ee87d50fae20dc3e387a304ce1254a2182a125ce08fc9cb8bf508b63002030c03501a601842048095095210c446b870480c3016c03081cf0f6213a2030c03500b6073c04a84e90952121c5178dc8807f00fc110821f001a02a402d80612b9200240af8d9d09b635ea030c005007e087c0548061039e00c2030c0a9051600141b7806127fe10da030c2e5000a02a4171803f043e002414c822104264b143548495237e02bc03080650bda0f0c04c40af815e44ac2028f8c815f158405790bb0216123c97d829e815f10142f68f391ece098c0194099aafe244a030c2e300d20b5c16080a901863ffc7c690db224e0674087403fa58a554c00280a901aa02c4057828f007e0b8c17282d71cd603e43858031092a002201fc0d5051e02c4904800d000a02a402d95c90012070c0af837b0e4a1a6c26d805b141a3834630400d851e) (ReplayFast.packedGroup 6 0x144f640e5800a27c206dc00512ed035e002897481a700144c040d1800a2882061c005142502d600289f28167001450d40b1800a285a050c005137502560028a1480fb00144af406b800a276a033c0051431016e00289ea807b2b6400540318016101402c400d8d16192c37495b08013128489d4005800a1c34004806b0062003498e92f4801300c4006828f001200f4058865b1ba900f6018828f00ce00f44838244807b016c004828f001a00c48d1810d0016101411c4031801a0a3c0048067007a1504018863905e900f6147800900b600f426d8a66807b01ac0e5800c8063016c0de400d806219a4050800d087a00f4005800900b2101404a85ed016619a405a806b01b615c4ae4807d0c5a1aba059c0590bda19a4147806700b635ec51681f711f210b421580da80630284006803d00120a3c033854100d6016c56d874314ce02d402c85ed0516261c0188bf7016608bc35740b394ce430c96c823f0871028600680a1045e4b4c37094d92a2502861478009014201ac05940a1851e002405080b3872602c6033816c814300f4147800900b6016426d8d070bda0284338915909425682050c05b051e341c02c85ed2b92036a04ac0c3075614d2006c03d051e002403380a105d6025400684db00b65112006c00b00b21014033828f00b6030c0068cf51a0e043449a85ed00d602c480480270766428a058c00b00b60a3c033941f010a09c41c6815d254a201a04ac00b00120164202839305160a3c02d810d25a601ac48392f509220a5c8d88d97006208bc23f809512a651c4a8940a1851e002403380b2807b0a3c004806700b62b643de803d0e8a241c120403d851e1ef456c800900b6028401e85f10e0623e4532828b0546342c19a403d851e016c598806719ee2ba41848311007a0f2c49a87bd15b2507c34f86a30d4a19b4297883510324f44058822f0aad02c61ef890718c902861478ad901421bec378940e81430a3c56c822f051e2b643de80b1001200f405088f91db2366461d841b0aae0f8c73540b18aa20aac1458ebc81431bf422385db0bc618ec75e82ab29a900f614787bd15b2016c01e846f050a1c0c37e92d90be218ec987403d807a0a3c03384090e8900f614787bd007a5454237828508561bf4366403d80ce0a3c1e18744801300241e1803b2b9200141dc857100ce016c25084a3092a0ba4050842f0856472401e86b309d2290ca4388f88143128c0338af90516038c616809b0852487204dc4371a163fa201ec067085e10ac04a91c90d66290ca6a82ad01410026004806b00ce030c002828f2512018401e92c50fd61f2c12280fc807b0a3c2b5806b0b6a019c02d8085085a4fcc7c988f90c8e09f4a1a82070e42026c5c692a480130014058803301ae0a2c004910104c242e46858430801353d406b92890162002401980d101ca034c1458261007a3e2c6cd8f5e807b00d400280c30fee5094843803d00ea22fc9f2806f0c9e141c5f040b1816203c406bd11729ea035a078c5ed01e24452004c28f001103c63fb909481db4f449988df681cb0014005908d00b245f46b540b19f1617b47c6407da90e4d7a033c4d500ce1c3426184d725fa001490d822100b602c4030810d1d4645f4217807d0852563c8f586608163019cae4928f0dea1bcc25084c309ae4bf4002921b00b602c4215842f012a23e4228884d131e1aca058c0672b92135425184950986135c01d800524360884aa992c51b76307c15280ed0961019e26a800524360394ab78e130162019c9448e0d1c5e4bfc076406781ca001490d84d500ce384c97e917f1d45019e26a80052436088402d8067228a0432033c0050016486c072805901863fd488080670c0d039600280c301ca4a2407880fd80b2002c880855f16465092078c4d5000a486c110809b266a3a8a072c4d701ca001490d805b2aa203c449b92fd01362372078c00501ca554426a8e0d09ae00d490d92fd0136025428a8e6515b1039626a80052436097a06dc0050186016400590a30e8244ea06bd27f046d03561c38a5281972db41bd869b0705031e4e4846318e103162a5855107da4f7a017c38f0ea63a8a005c0c51efe002c0638f9c80173dfc02c80cb005e3dcc2ad84a11f3e19c40058f60819701642f68f9d1efe0314063c11701aa5722062c02f1ee601647bf8f6105da03141c682c51f2255442af8e5709820efc3f187b701ca125c7cb40c5805e0164a39872f098100be017803905ba031402c85ed26663e72062c02f00b23d842bc80c51f223a440d78f3a818b00bc16e95c8805f01640178f9d018a3e4472b85d91ec10316ae48059005e3e742f6855b071a0b0416f8f7f1f3e19c406380c5094e10ac7cc85371f2903160178f9d05820b7c7cf8f7f00b219c4063855b071a12547cc8f9701be167c71684ed0189031e02c85ed071a3e44aa88e572a9e14ec2c3402f9efe031c01782c105be3e7c06580d58ad63e4c035842f08520a3caa988f90062153c3e640cb80b23e44aa88e570d1100be7bf93f32b9200bc7c840c7822e3e44aa88e57018e102406586690b9a181416f8b13167a54f2065c0cb00b1031e08b8f911cae554402c80c7022e3e44065c1e31ec1031e02c81171f22157caa88e57077e1fa44168f7f071a19a43388f9f05be54f49f986a9094a3cec7cc926306664b72062cf950856))) (q (ReplayFast.packedGroup 6 0xc9c4439307022e4fcc9998013002e1ee446a91bf10d62c740e34327836e4fcc393853303c2077426c86c5110e045c9998291002624fc21980170c0617843f841b7822e0fac2e18681036e1b1420486352a9106de0db85c507d6045c9f984092666004400983268d031b2c3678690836f0fac0db86810d961a4639285cc8d0306dc2e185c507d61a443028f1f0b99181630286c5167906de2e285c30d021b3c36481b70d230fac08b8408836f0fac31a860f28d64ef20b3c167074206dc11246818da22c4c2b394c3117254f228ccff71ff23ff479c8fdf0abe1462209cd691aba358a193c327289e173436486cf164a32cca8c84132ae519de1258cc08cbb078405f9249052119369ce83ea83b317446908cab0e260762314cbed08d608821e8c3d10c45124e11991b1002a111c249461f879e0c4429d45d58b8e530c90545cb88ce056a27ac21f17da345465589011759120e32e824087f318a43628b3d0cd905b6112957b03f1001e241800706160c040b643b9a3ea159c340408b9a16022a1dac307075d0e2627a889285e71c443258843053507ae0f58068852b37ac0fe418d96da02aa0b1c3c302c3012421d40a782c6221c0b180a71106207441d818d0e920614068816104ae232c39b858502290586068871b0c9a232c33b855d02c21bac11c416181a208243098135052a0bcc3e1877502c203ec1c4429581a20824abe86130e360a5406980d91bee0e2407d87330ede1efc1da84c501850ed62fb88e908ea38249e1880b060a21b499d862487134ef4262847511d2030a0b1c0a7110606343a483b9030a0ed419e80b507f2187c12b85250fb217543e0943d0ee604d4103871d110619341c4816102c6247c78a86770ff2037402080290af215742fb805d0e961edc2e587911a921a4437745d58a4a1f643b98135040e1c74a06840502c50fe60538883103a06343a4818509b2034426e823911960fe42ea84c90185029e0c68749030a0cf43ef80a7016a209429280d109b2095a39bc4dd04711bae2328114814f221c06880a704ae1d1408a40a7830a221c06887770f8a06343a48dcb026a4e9ca1e820902c2010414a802901ba034c37583b106ce0c140b88bd907720ed414482bf022a029c2328736852b0dcc1b483b1052a0c123a4c1850612095c08a874509b203423a2c4dd08ca08e23a0c289057d031e1058148800b0014063451f800a147a017c005005d05960028164817b001405e4333800a0cca39ec005162d14fe002853e822f001408b411d800a04721f3c00507cd1cbe00289c08e2f00149db470d800a2cba18fc005063d001e00280068e1300143a446f9800a228234ec0050d391bb6002884e8dd300144154421800a1082370c0050efd030600280c08dbf001437642d9800a0b62190c005064102e600280b88dab001471a452d800a14b2366c005129d0d1e00283468d7f001474446ab800a23c219fc005067d1a9e0028dfa8d4b001475546a3800a2cfa34bc0051c050a36002828c8d1300146a144f9800a13e2343c005115519f6002880289d70014275466f800a1d8a336c0051715198e0028c1681b3001406c4661800a25e2170c00505c1196e0028d9e8c9f001434b4549800a15221c7c005071d064e00281928b2b00142ca4647800a222a024c005009118ee00294e68c5b00145724623800a2baa30fc005170d181e00288088be300148d245ef800a30ca2f4c0051399176e0028c808b9b00142e645d3800a27122d7c00519bd167e00294c48b27001478840f7800a03da2c4c0052899161e0028afe8aef0014aec41d7800a075a2b1c0052bc51546002937e8a830014ae9453b800a333229bc0050fa1145600292748a0f0014ab644ef800a549a055c0050155133e0029068898300149cc44b9800a248a258c005136d12ae0028c86894b0014a05448d800a2032243c00529ad120e00289ae88ff00146e24473800a3c2a237c00511611106002881688730014ad74425800a54aa20fc005237110460028de887f7001471543f5800a36521f5c00513e90f8e0028c3e87bb001493643cf800a4e7a04fc005013d0a460028290844b001411243c1800a258a1dfc005133d0ee600288bc876b001445d43b3800a26c21d8c00513850eae00289b2875300144da43a7800a26e21cfc00513790e5e0028950872700144cd4371800a26121aac00513290d26002894c868b00144cc4341800a277a19ac00513b90c8e0028988860b00144f142fb800a275a17ac00512a90bbe00289a485d700144b542dd800a260a161c00513390afe00289ac855b00144d342a5800a2762150c00514150a7e0028a08851f0014502428b800a268a13ec005140d09c60028a0284bf00144ad4257800a259a126c005143d090600289e4847300144ff4237800a256211ac005139108ae002898c845300144fb4221800a268210fc00513f108760028a0e842700145084201800a28720fec00513dd07de00289be83eb00144e741e3800a264a0e9c00513f907260028990837b00144b641af800a25820d3c00512b9068e0028964831b00144ea4185800a289a0b6c005138d057e002897082b700144be4157800a25ba0a9c0051295052e002897e829300144bd4125800a25ca090c0051445046600289d0822b00145124113800a26a2087c00512ad03f600289e881e3) (q (ReplayFast.packedGroup 6 0x21416f93ef1dce08b424b88e50c2636a43878be9002216d42608e3726c60d3c72e86ba8537020c01280b906e656ccac7856b2986171c2d281bd2b1a173416f93ef045a0b9c24b88e5079d09de02b80d884970d9c1d183a10c41020e0128ee70ad6530cac785c70b4a06f411693ef0172563472d809f09b630842e6824b05ae020a125c4db04b6199c2d041bda3620fac012856b0b8e1694a61844e830f111c62e40c788d628e205cc291004a3b9c05c83370c9902e626d80250e624fbcac78ee701720a5c6b040b9a7de15ac11689310c450136ac78ee70ad608b46c585c72262522a012c0c728ce0134063802507861b3c2e280b9030e1abc1ba82910bc629fa0c3c025009a171406386c90d9e1b442e18011277a489c24984328173013401280c70d921b3c36885c50b8600440f7942907864ef4a379121017232a420440b98896113405c4025818e1b442e285c3004a50a42744025809a3b440c380c70da20cf402685c50b86004413b85df0bc60a4435f8ae326ea092c1f69467244e4cccae49429004a13a45828151037a15dc147c28f0af601a4163904120564f2c7a5428f851e017c162819721324f2c7c7428f859a0b4c0cb8f71279642220dec0210e7617940578f530aaa0674166920f0632038c57881bd16020c5c627424b830e092a13bc187018e1b24367804d0b8a170c22a824b18fd061e06386c90d9e01342e285c306ea0dbc14885e3273a0cdc9898c7e818f013406385c50b860fe4a1440c7809a004406384e911c60a449ce85e30c02238c14885c5087246b42148b052496219c98a9256818f013432e85c30b9a11ecaa4404d809a13741f5404d8b861714009804d018e061c07b83ea830f190c00940c78c7250a2026c013067a0dd41bc860b018e061c01985af002201341ce87dd106e1e0c13b84ab051e37dc058428fa972118469a42778b6a2d4c6818200818f11bc063418780260dd42d7833d00260de4305844106de00441c2872125561f540c382770b9e118c19a824d012a087434988ea84ef004c1bc833d0b6a2d04681828e830f4aac3ee88370022117c25583cf08d609c4285957c809b1c743918d628023061c008804d04b7137426d80f6809b061c008804d2b1e4fbc2b387f1092e338a026c04d00261a04705404d8c861a64a1385cc8023061c12d83c304ee004420c92b1256610cc148804d0a6e0e042b5958b0b8d013604e837326650046ac783ef00220064027804d0afe2db404f4277a362061a13ace370669096e0c391b1030e1b3c2e185c504ee0dd4148889d06de096c34c86350aae0b5c13a42779c16004a13ac4890d32140c5f3862683b7307460d846b0765061e0c381db04ea29bc1a34275801a238c58784e883b7061c1d183470da21a642e185c506ea50a400984e9298e3b4433b93de830f076c148818703cf10641f54187913a4a445a786dd03ce07a40c383371b92004a0edd3ef1dce15ac31185c703d2169427e40ff8c7a360a063cc2b018e1a2201fcd671ac60fdc126400d801a221c1dc800d0026563c01f872d290e43246fc80678b4a09da01fc00d007e0e8c9f780130ad6171ca6195890baa34dc2d184912b9900fe01f80610c0615dc34e8619071e0d8408b913d1f3e016488788ff214900fe08b857707724a247d482d328d620ba006c117001a00fc2bb8067251203fc14a810588d2119407840ff8ace0c2c17f82d90d460fcc0a0854f0c89019e6ee85b500c2120c3018dbd0e5e19fc34e403f89ae47d4006c00d007e019c75d84d901fe341c234842480cf045c14886e10afd00fe006803f0aa2045c1c19550807f135c01f800d00ce136468380ff822e4a22033c01308d2019c072815f016a377c38c861900b612e426c810e80cf11a427780130b6a316426c8193084a130c1cd85930fba20146ef87830296019c47a81a2807f003426c84d700da130c01f406d875611a4613403f80da00fc277846929e101b653a8469072d00fe229852515ba1f6443d803f03ee015c57b403f88d224ec1d3400d802600fc03684d901fe135c00640ff8326527403080ff19b62a649e787130986135c66893b319b2471ca0a40ff80c216d439080ff100a2cec55984c309e6344a07fc0ff09ae2ac207fc4c309ae34445db8b3880db01842da857709061b54390872f0d3a131c26f83e7061601b42358b352bf23432036c1251232087a01fc03f0aee120c0368239043e0d5c92c8509068e08a2036c061007e120c39083850aee045c2da846b04162484690880506ae1a741a3959b09be131c68a87d90fba0f9c686868b25761dcc40c830b012604dc760856d259e076c07d810501fe186c0bb84f1146a12bc13a8196807f018400985b51d76136410b813b2766003401f8cdb19b209048e38a9909860194752912919a214cc14d813723864b8444088830192334c40d8e550f0d00fe26c803f0472074c9a18236807f13649d9813b032223843ec87dd0fae377c3b987a3007e24bc4968d271566130c689806d08b256dc5f9403f84160e1410b84d906ae20145588d1909861a2c688856d1d824b3c01f826d2b7d00369d9806102760ea461c8c2308a623846ef84c3070a1f643ea8c31185e21ec00646039a420c9e2358238838f071c08a845d1a81071e234845b0541004e00981b7822e4fcc2bf4013836e4cd40ef81dd254e) (ReplayFast.packedGroup 6 0xf0c1f3431997ae0bda18bc3d307b61aaa159d02320360acc7fd42ff816a2e940448b2c813f025404f42e785ce3efa091c19d0d62048a01ec383007903560b88a7101a90b7e06692a4856b538c14340c1801601648849153071a4f848a4407b80f603020d0c19d22250386019833f174e118c1154087808a3e0408b8f8d1f1617b42ad808703423e2401d8e9918da236403495c91ee23e3c16085f701ba52c444c886d10e21edc8ea8d490b7a0c4c2cb8316810f01147c08f67034215c4043946500d1021e0d08f89008a3e0408b8f8d01c252c47c795751f163ce42ad85ed033a00b404340e19f1201147c081171f1a0ad47c282df10b61d74070842b1e7103860ce802d01c10b7e0d0804505be3e0215ac1a1008a3e0415a82df85be1ce47c742df808a3e0408b8f8d0b3215842de85ed1f150ad67c480451f0221548d38e3109da0b7a0d0cf89008a3e0408b8f8d00161adc15a8f8505fe3e3c2b081a11ece098432482df892a3e1a0d0c0451f02045c17f86db056a3e247c6800b0d6e0b7c0348319034201d42438ef91c0a148c26086bd251a4c8410c4319808a3e042b882ff00d20ba491381a085ff01142508f80856b0ad403482df808a128c7c041a1801601147c081171f1a03ec0d042b5801603ec0228f81022e3e3421581a19e720714238419f89aa0042022c2ff1f1a004426a82ff1f1a0044443819f008a0edc2b58ee705224fbcac785c70c4609bc2d294e325123d7c7c182b50c55067e02282ff1f1a0044443856b052202fc2ea4045808a3e3c7c482ff1f1a004429586a9033e3ce428987e9105a145c96e81a100d2519c005419f85fe3e3400893070d5201147c7856500924fcc2b5848729de0b04246888700e247743f4885f0c4617cc31240459f123e2c2af82ff1f1a0c6402493f32aea01a416082df0016067c02280dd1ee10c667c5855f1e72399c3f4882d076e0bfc7c680110a5651cc03492dd0d5215fa18bd23b1f090bfe1db8f5f1f163e0417f804929de176217fcf811e723e2c41f8f5e85cf20843ff42db8b6a1eca036cc27075611ac612806d09aa308a158d5fb0bc602fc14391ad08f610e43618081028a008c1188557056253da166c15f164e11ac59442b78c6e00443854007950a11ac00342a78e3638fa14dc0110d4d09c656f943884b70c4422c425982721ff2105c13908750196105806483af0d0c00841bd8272570a0dbc8870021063e09c86da817b04e405e414782a21b7a09cd3070021023e1ae808e810f098c043412b870e096200bc0170021048e166831a823b0a9ca7b40f7869a1e62077c3fd02710256091903a810707a457e4011812a0042039c1d708ca172a012cb350112087a008c073068e020c03980ef0022047407b401180221324263802500e6018434e813b0256167c419886100c20094039860308d60ccc29f88ae8257009403985b51a42345459a8ea9043d03de07b84010ea903de7d183ff1f7903be01280730a59020e00884c5071d0096039802501060db40c0856b22d9020e012801101060a441b98da90dea04bca998ef9085a1e6c05cc4c507d502de1b9946707a1020e0398083016314f42b484bc810701cc04187030dea3a0a041c0110922009414381e903c202ec05b85f902563be4217809d0bf202dc05d81ef26b20b6c78c407380e61bf400885c518520f640774073804a170c00885c50e0e01cc148808301621b3c12d80b9093202e405880f701de004207bc0250b8600442e2870700e60a440418557272236e205cc0b10d9e00942e180110b8a1c1c039829101060ba405c80ef9d5e0faa05cc5c50b86183c08b84a8816300942e180110b8a1c1c039829101062bbc36b8e1b05ae52ba04ac4c50021020e36586c50a2218c2039c0250c8600941ba924903c2182c72087290b8a0044aeb80f710020faa012c011004a170c2e287070026020c25a83df1852155c03982910bc646b424886010852184424e84a880e7004401285c30b8a004c04183df0aae293400880250026170c26285c501060f7c61483e10e5231fc25a8447288611349ba855709761c1c62586d70c220e8407781f9031e01cc08b84328107004401285c500264e7433682910e52020caeb865d1001020e008802500264e74148866d189633ac2e185c50e0e1b245928de3028e0adc2424025802600341e991b08023004401281b6802302e404183732b6600942b594c32b1e171c2d281bd045a4fbcac685cd05ce0b7c24b88e5088202c40de80b901060dcc04a84632b660094ac7856b2986171c2d2958d0b9a0b7c9f7822d05ce125c4728289002211ac5fa4011837a02e40418373012a118c01295b32b1e15aca6185c70b4a56342e682df27de3b9c11682e7092e23945f4801108d609d469e8d33069e240204ac29b0106009405c83732b66563c2b594c30b8e16940de958d0b9a231c04282df27de3b9c11682e7092e239472d903b1b521bcc2288be9051200442f484c10a760254156845f051502562da838b0ba20254104851d08be09c204ac335012a0d3c46240b18172020c1b995b3004a563c2b594c30b8e16940de958d0b9a0b7c9f7822d05ce125c4728e5b207636a437984510512004432982ff022a09f41e08113040202c41c585d70f3d0bfe05c8083004a0dccad9958f0ad6530c2e385a5037a56342e682e7118e))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c05083a909b2221c1cb945b00d9028626a801e8057130c00fc577098a012c0088577096213fc05083c3073e033c218801f0a1604e42c3401f802215dc1e180cf0862102c354804b074e192c25884ff01420e7c38c802b0bda007c41a883110f6207c33984fb0c260ecc36d8c4b067a4964036401f8aee004400f81ab0b0d00ae3258577078612c421e85630022459426e814d1f7e04dc104802b0a5e0eec41a87e30fd2206443d87ef10be4f440f693f914ee19ca067c04b074e192c0088577096213fc050839f0ac60ec439e868b019e03840ba85c90ba20b54161939d235a0f2c205841d095a11e408d858710e6466208dc1910236105483e4175802215dc25884ff0e7a0ec4050839f1e2e137428e82090299038602580e10761033e02583b1019e03862dc8370819f00442bb84b109fe012c39e83c322c901562bb80110355012e07080110aee12c427f80e10aee1314025846b01c231042bb839509620a449ce83cb04b613740a6404b81c215dc2358c4500da012c26e846b01c231045398205026e01542c38b6f02e60044235941b051231445e885d10146141455f823f03b5015623580e1026e0814325857700221c640d584eb18a216e4345828917a20e2c2e880a303e221046d5881b11124ed427886b8809703842bb806d08d631043258c4500221c640fd81ab255213ac62880850d16185c30a84dd14e6081409b828917a20e2c2e880a303e21bbc6d5881b0ec21ed40bb817527a2033c90a827b00aa090c02541fb8c2603842bb806d08d63114008858703ae3144a0d8b6e83af0f0c3948431087601dc369869507c614dc77941ab82724b0a070c4690356135407041ab89aa567a070cddf186203840d0c88700d90386234800500a600340708afb176a389473140e19d76135422984d90e420e14234800514da1c5c0d58053295a377c3ec87d5186221ec34581a10bd6210432580e08343114cad880e1898630ba020ca831045005ea1780410e69004e36382bd0c4e2f7a002c727000a088c1a1933503be078407080130876005c26184d50686004c21d843100ee038499a81dd0e4e125c36391bf034218d46c6841b2a91068639380e10686004c218933503ba125c8df862f0c7e0af49838005044635f4a47886a802f032c369401381c24a9c99a8223000a1c9c98380130d92005c43b85e30d7d005e1bd86c90b8a170c00981df03ba1afca89939d0bc618d457780170b21038699a81dd0446001439380e10026068434d923f24961b5c3028284834310e400940e18686088c3938431087623dc36c931b00ee10e42d6400589aa4cd40ef83db0b8617140db80e12a260a440f081fb0c864a9c0eb85b505824c1c35484d70d0e0f7c2e493e31c36178c19e85f307ba4a24323851f0e3a0184ab58005076a021ca328069254a34240d043df836e0a4400b828681c34cd40ee83db0e4e135407081b70c3a10e21edc343086210ec98386e887a33e946b6953e877347e42c6420b86ea1b6a0f4cb59011204820ddc1af0d9a095c284807c82734dd40f482e1264604e40c781bd077236dc93081bb085602741488409244e385c1438543049232820f4c3b9041604e42b781e8877304e495442e1817a48ea105c2910bc636b4203820b04b30a442f182d505c20a4405f825903be00d421c950b119e4da2170c2e126d210e21bbc049092e3c620f4c62f006e102421882911c3601dc26284971dca0a1c0f480bb237e363a103c4d70021071e05594850cdd00de2158037085e02141e184a106ee0f6c1a183df067a107c14891ad038e03842b883d109b2130c330848d0e22085c1f483b90a3e091c18f820725490f7e1ed834306ee0f0c250842b085e572414884d909ae46b40e386b300a21a1c71783b987723eba1edc377078610ac1f591ad05210dde1bb83db06e657221edc377042a10ac1e1888707d600dc1ed879b263e354a1edc6f51b510dde21583c3110e0fac8d6838f06ee00dc2508537015618ec34b804908e615d46a991d72be21c0c37a86fd096a12ec29487790a5a0e8419c80c1162a0f66039836507350dde250842f0eb236dc1bb8de70c750f461488075012e23cc1bf838310260ca41558e1b21a9062603a80190512007437e8188877338a43588ee88247158409143b782b616e40694327864e022451f85b914750c9e12b85b90781091e02985b900c108e630f85ae829b29cc1cb846b14e9049e08187210b390326137829080a7014c559832709b23482029c05302a20c9c69080c909ae488a029c08700a6336c064c327110e3482029c23900a6018439088e10fb2206443d80c905820f4469381271a2605ec12d93b52b6217d423187f4824f0c9c2618d2081930c9c69084d7187201840648239064e3484497892d1a4e1ad421f40c9847208141938d2100c22fcc1db8cdb0e4223843ec81c7019246b49ce85e3017e10641e58d1b048e30e41e88d2704b6247c6898c7b23a605343328287024e07e42988608848f08e403088e10faa1c841c28205064e34841dc82470e8e03ec0b5817302f22cec658836d0d790f4619384d71a410ee60998135026e31ec689866505f90c9e1938060876f0a245f9439b8736119c2348d64875700cc1cec85905b90e6e08a838788ca03421aec46908ca0932199c3331669071e0e38540868f2f3c86581848637) (ReplayFast.packedGroup 6 0xc0463a846b046901c603783a3006a0a24aba80b926ea085401b8049151201c425480f3110e01ea087cde11ea501ee01a809704661564aba93f30366064400f8037021e2db42108069010e00a40cb91dd0fda1f943b691970286053408d846b00f63baa0a6c16508d6376a0a1c14d109643640a19088829b44b484c81438806162a08dc087014e16e493f82d080f7015c235918708621024224807a821f00d401b81ef145e1c142fd40f3812e0252038c215006e01248e9831905f201c403b86fb0e064b2c29384a880df085400f8049017236a437986f1006a08cca3f82890a8e0b2c0378b9301e601c473c40e1892e4f0a05cc0b906d202ac07080351b7d038605c836906ce042429b848701c21cb45418ef7290e30f419d41098092042410d8daf1a52038405c8367003e0da401a82330a86151c94e803702d2050c0a880ab07220a3a084c0370212038405c836906ce14dc37480350466151c9578ef2821302e41b383690a6e1ba401a848d04660e843bc8543240e221c2ba86ec81c355d405cc0b900921fca05cc049015614dc2438035091a38f423988c1246e0ce498886fb0de21bf434f8ef7074a077c17e82bb021215cc1d2821b006e486c0088de7017213a41f884410a7613042558365071a01640058ee316ce05748be40b9a43602e2063c0c70055033e5ab846b16b50296466801e810711ac0194055910e14ec041828900a9020e4438011019d015644380470056294404b88870022011c03e8055063610c203ec46b0055015610a8083110e011c5308ac500fa01541f3407d80560cf41b489011521015644380112486085498f81872361011e05280e100aa2b3403e8ac70066011c51d83e700220c6c218813915aa142424d8aa081c301541f3853b014a0a4415884db15b5029602a8acd00fa2b1c019804714760f9c008831b086204e456a85090d1614ec20592a924860854047801f014a038498f83691526136c27d8ad3103e222427b40e1811e007c10a8c5d030e1bd4726841709b62782052c21502fa107c54b8c5c811f37d4ad6817d0dea3172023cacd00560224008831b008e2b5438a83652751011e015808911462a842858047157e10c46d18a930816169a03ec055159a01f4148802b08c24acc55c407d80aa004403e808f0a6e0294a638a0108320f1c1e495ee814b015429d408f812e0854041853a80fb01540088437087610642ca405580aa377c0158ab909aa11740304055800a2b54019802b158e015451d84d5042e135c0308ad3110e325c5508da106b61f643ea88190f8e4a3426186f30dea2b0c9ed801f025e3924549843925b62ae411e86510a922a1a02ac00515aa00ac0448bb5110e2a82023c35f069a007c54986430b5500ae02a810f005601f40238153014a095c04780111cc62ed4205808525ae0f9a047c4d700aa023c12b80a5800a06bc0088055021e02940238153005601f40b983491ba20214067c31b0875023e0d183c1021e011c015807d02a6023c72240a5805601f402381530a1614340d7800504ad01561a4888707ce011c0a9802b00fa06bc28585ef0022015412b83c3255210c455f808508160bd427d92e9252901560238153005601f41e0836507120f12015c3c100aa377c015825e80ab004429d84ff07cd012e0028e9b0a75011e02384db00a9011e02580550022011c03e84ff0a75011e0d180e1034e192c0258047003e029412b8619035e0f043458509019e224c41b957d069207341b0851a81c3131402a40cf809606bc05282570a121a2c023801f034613dc1a440a58096015400893750a760c6c21d8259086101561f3804b910e001412b8047003e0f04087835709ae068c212861928c61f6443d84d50cf208da023c3c10096095c02386850d161a3403e82f526060db412f845f025e1b8c0d74047808e043c1a4804b04ae0a441e08055035e181c22f867504be1424959807c80ab015412f83c10057116c015406d8cd6234a02ac217008e04bc72484388097190c0de404786e60a2490d8e4b042a04bc6fa8e49030606ea015c4d5046d007e00f81a1003e1354015839500aa0184023804b14ea015c0368af7003e001462a835b006501b6261801e8097136400f404789ae007e0158033008e007c148806d005607dc06785770962569c621891503c9011e0158a7509ba15da00fc0cf0096114c01581f705122f4c0518011003e119c03084b103562c04023883101ee2afc60e40478e3637dc74d8c46803f00ac62a804b08a615dc2588047042a007c00883c324864c7c21881870811011e25885770056033c0088b010e1a0d9402384ff188d007e01584b1014a064438681f7019e007c19e828917a615dc08d8c4701c22eac3be8c1d10660dac2728c548237004427f40a5805607dc067801f16024dd462a833d06d2307425883a105122f4c08d8c47014a4e52041d3030dfa060c968841925e6315c041411ba60610640c1808b0dfa140462b92f31dfe020e041870508ad015601581f6803f0cf400f805481c31c345808da3188d0156067806d26d61f743c18291005612c42c381f7256652e4623401f867a033c036936b0fba20dc025845300aa0df40678723041e14bc00f84b118aa4ac42848c46819f00ac62640a183fe09ca025c4db0aed00ae00f845309b6007c22984d70aed007e025801f0056)) (q (ReplayFast.packedGroup 6 0xa4403c8009008a5194a398543290e00640ba9254803351942a282e3003e51cc02293d722f249dc4858a37039e0e0c37f81b1289228f439d82c7015d003e020807900121cb41d080190182226ca3986831dee08ec7068659097e573426f800e818b0d9c00f40c18946006602083a100f21cb426b8009008a006426f95c90ae21ce41449487098e0d9c78f8ef7150631242d9841b07f5006600c804100f21cb400480452aea15bc17288d9002a03040f98c5b077a49541948635240d030600c804105ca007c00480a9905e45841629288803301e4020872d0d06195411d8ef7074200241448019003e024446886592b9a12fc09891f3031a4a2402280a90af641ac1638fcb04c640da054c2d310b9006614480790e5a1a0c32b823b001208bc78f839100f256cc0208367074211b411d8ef7290e1cb40048045003202ac12a92550b66092c2118db48123043c51e404180f234c400480a909ae1cb441494a3074a07740f0817d2b9215c42518289098e03fc31e8037092a046c0488041003603141fd40918ae2152ca4093111a1602440cd80d9018209941598f4281b34e6c06c818b00ae16e493180ce833701141c6857b0eb60994113891102150246022819b018e024483e82771eb502460cd819701223ed41738f46832f057402b86b301a5031e06380468303011478e417d801201e405494a309ae34c41ec9550815300240be81812aa201140cb8d93015209946e140a9808a02a20cbd551080a065c13283ff1e79065e02283ff1f4d06060be80791a62002425195c9007612842b881c509ae137ca43811b044a06043de803083030a446c5832f055214e46bc827f03f2008c02788b282fb00d41488079001200dc0be92891c1a060419b8075090e163c75d867c8303131c03c411b8596046a0bec03700f2002404f84d300ea0cdc7064175aa160ad2073c291008a542c14387030dfa4b5407381552b920dec70689cb066d05561728db681cf0dbc19d95c90f1a383203cc19700f1020602281ca80f30554004807903460204073805701ca0d6c0c240e795460d6c56b408182ea0164004840500f300240d0817500160554043807902aa05d414883dd00162ba404380810302039c1b0801f285a35e2073cad719fa2b7448383d0810305d4005815515d20a441ee950b017e085c9ce91ad0872020491e81810dee027435e8a2f01ce2f5c5b5417780921af40c08438825b025c02486bd1df23814096817d1b9105d60aa829102ea0554148817702aa0a440d381b3010e198c1378009008a06dc0d181bb225649fc86d90970b0650bcae487390f2e0b04a08912e837716e452a8057030906de16b8325049106ce2489509066e13a400285fc834f055414881a709220cdca8482d70bfa070c93941af806a124419b80750cbe0c620d3c1550d0d068e00481a1800a01920cfce2f0641065e00484d900c905d69ce83dc82ab0024443806586ba019209dc01f016f190c10540659ac6119c09040098276221c09d800500a600241ad84d719b1002609d8005048e0114032800b00b2428c083855d0abe00248ac406580c204ec00280530e26091c05b817503a6336403282de816f0014123852b008a021c7e18f65016e135c0aa40b785c60b9405b417589ae04ea0b1c4a102b3011421d413b8d3a013402281ce825f542c1f54107852209bc2bc859a816f0114123804d1eb63f1c08382d31ef6007c16b921b09ae044202fc2d705ca017a058c2d7003d01361f58053048e01840268291017e178ca85823d0162120c235918306b6083c6058228816301840298713048e335410f835b12d2566a026c0b10e12013402294a3042a36a41d686f5263e490caf58f2f23ad02c60268247008a02c41d683e7016e449c7df815d2b9204bc83e40b1848e0a2402980610c52218c09d80b90162076209dc04d048e0184022915120421a942358024809b0e8c123828900a6018402695ad06ce18a438481d910c602c623582fa809b02c41448053008a007cae4869d0c3204ec026870882770e8c19e8053048e018402286c1112622443e987a704da021421a840b083204ec23584f5082e009209dc061044208a443192bf05f6105c09240b7808a42a48ba912722ca23fc7df40b1874602c411782e50d0608ec6c186550cae106c60c40b180a201141c095c9017210ea028c04506e65724026c071087501160b18289032e067c0268011000a48b4022837f09b2058c058950b063e05d4334800d00a2018409d93ef0b6a15aca338087016e01a40ac8085254a147a022c19f009a00440028197245a05d43348163001a014408b826f220201648468efb008901360b1819f00220014026800c832f004400281171dce058ca85819f00220014ac793ef1c1a0ad42b58e1a830f08fc13580f70f4105d61038163033e05d40bbd50b07b905d600880051dcd058e00888870521054e04e8097004505360db843080cf0044002806682871374023411b85d2007a079c19f02c501ee27084e3064101063969487008101c603781b326ea085400f8037009202e49f980352aea08cc2ac8547074601c43348a830d060ae403d8069010e065c01484db11a228f48ee80530fca465c1dc874f224901ee05c80350466151c037957500e22a0c15c83a30d0606cc10a801f006e012454184d709b623440878061051e) (q (ReplayFast.packedGroup 6 0x8e1b68d788043000426d83ce803700dc02480350002011426d84c509aa10240e38431012e04e4010801b00463a4c016950b050e48046c781ef1df2150c245840f01f100b6011803724761fcc0a2873114fe303419683311c0a0ddc08d401b806a012401b80010812011426284310042071c09c84d500360f5c05d804f1b0e2db491d948f01c21acc2604021800213140e38097006e1c0c37e85e305060a04a8c85a9036a39e400d804f0306125c5b68339267e183408d401d9a5a338469c89151a7d006616b80248003000400e8049006e006401781b9004204fc6d78057099217841c84021803a00bc0dc802d06f20a2416b822f004a00d420f82e5009200dc00486690032025c0108003006209fc4528a6880630074a8583371ed612d42ed4021808a3ca4010873b147a1ac41e8402f803a00d40168045091a19bc0aa8188805b007401b8289001219a400c801f00020124aba8091035e00b453e9288805b55d401b8049003e02449138543240e00d420f8daf00ae493c06580e71e5500760ac80010512006400495c918da128c250849505820074085802d225a3f1402f8cc90b7e42ba016c045005e00b4840903120ee41ec82186b10ac23bc2016c045005a00c487d90f30e7e43da018c031214e16fc7de4031805a01140ce812316560bb4856402f80d2123c89290d9024644aa00ecc6d0b0a07ac00e8671080a021a012c2970422094ca7b401dab920b0433480450532017c00e802515b6494404640259236499c03a401d803a16fc855819d1fcd00767e0819d1e9100061448019001219a402280012a1600740128fe907f622a40cf84cd066d009600c8001003a12dc00c8001003a002401285852a160a2400c80090cd2011493f8f29006a38bc56d8c132b561fec04f4025803a000400c84b7003a00640228d92803b0004a85828900320024022803707f63fa4ae484a109b206a403c867100b1006614480090cd2006400e802500c217b4004866900320074018851f000a01b4029800900c21c64022838506b64bdc3ec87d70fbe21ec430802f0dde464435681d080db17ac03040258a3e018400483eb000a091c029835b00490076a858061235a10e40368241090611ac00280531bbe334ca0d8b2100020db400e406d801219a400c80610e32000419e83990fae1e8c430806d0a5611ac24d81e70452142c1e2833305c2014a036c001067a08f400e836f048e09a2018c12f001219a400c8061047a000419e82690f4e1f6c97b8cd508d60902017c6e500d9009638c83990fb221ec347867a803b0024334828900320004137801f0012018438c833d0cd2021cae4801d004a0014274860719aa2ab42488399265a31d2012c045048e44ac84b8efb222d007619e823d09b20024030871919aa0e643eb87a304ce3844012401984de0072000c26f001219a400080190512007608081be803300c400480010512006402b8ea7003a007c0178bdd120e01d41ac808106ca33ea040c005052901d65948307161900be00080090512006402b8ea7003a007c017835906b60c1c04087bd120e2c42017c2890032015c753802f08d211fa017c289000a041200ec30d06be4894138815f000a11ac5cf4001851200640a8826f008a021c017801f2b92015c753801d233a44340008005048d015e01a8074805f0a2400c822d016a015c040802f00eb01d404f402f808a021c0608ea7005d030602c910d0806440401b82da80af02d402b822d010e0a2400c815104de0114026898b090e000457692370db5000602c908d1fea0ccc0448000816b136400c4057a9fa006200ec1812aa1006614480090cd200642748491016a036433e8087003a015c02c80c1080600dc880401d803a010202bc009008a015c2c28465225611a40544057808e015c0fe835b0229036600c80b5001219a4274849116ea0024334801909d2124405a8487018209fc1228181049e00ec25184a1092a1a84517816d023503060048669008a01642c28adb0f6502d60048669008a0134086801d00821b6ca398af906650106456818e803b0114ab34019801219a40228005051200740208111048e443400c8ea3250a012435e404185120024020805900161614023805703fa0c447914041800a0a2400e80090cd201040579533025a05dc0cf40af8f7a241c46e4079801219a400284a3006e1284a99811b0f7a0a8c46e4041800a0a2400e8045010e4a242518037094254cc0348af9032e2cc200ec009003e572400e804100b20d841a980b508d233ea020c01f0cd216146838047010e015c20181fd06a6440200ec0090cd201140869595048e443200cc0052a663a8a007c04508610026007804100f2002400c95c909ae137c17182d7121600dc00e80af00e619f420292fa815f19f4043401d80820064ae482d705c600ec00780790e72521c14884951cea00dc022836d0ead00660078041052201e40048019006a55d420f9487003a19bc0dc8035009212a405780bf0e0a4e72057c4c707d2383200cc0091c1a006406040a981a216e41004019801e0a4405782810032010403c8009008a10e4417928906260c9419680a922c222e406e829d1f5235243db886d0bcd03060578019008201e40048e2f036e02a400f82e51b6a1cac1fd40af801e0a4403c8009008a4954a85833709960fea00cc00f0082) (ReplayFast.packedGroup 6 0x2d2a005c00b00a213541448af316a61c4c2628b47008a137426d8a3916aa00dc3458b4b09fe12aa01bc64b03e2206c01d400b89aa002c26e85ee8017137401b86a90512002c6008201098a35340288047026e00f46ab818b1cd900f6600804509fe34e47568cc306ce3a1a01bc00b09b6358c2628d4d0c961c44028801f0c3200dc0239123026e0c3ca4b403782a2050a005c00b010a00f2005c03f098a002c10e864b05120ab42e885b90e260d94022826d0f4230dc19a80b92551002e01f85b906ca1aa4262808909ba0144022800b006e3f947a38fff204a221447f8739202500de1d08289008a02ac29b80b927ca123437483810ef20b5c1178a95029d002e022800b2012428c8868059006e23fc89d403f89b61aa4022803f09fe0f3a00dc01b0055013e027805180ba0144a99806580ba018eae4815880bb0a2405c93e5009200dc02e8045012e02744438071012a56ccad683730de63994032804d00c601540478ee315c213041e7834f04c2174c184911680cb019416c928906121a8a031c071012e0274ad686f31cca1c3c1b995b30582025444380b9009200dc10a805d0322013420483cb00c60154047829b03824cfc1e784c100fe184c036834f04ea38dc2e983f5061212ca036c38d0016016420a80df084d018e04e8097145e0c5a02ec05d00024dd4148404380c602f400d805708c6018c00e8043034a1f5c3d18291000201b40a88b41024e007c1b786f880c7006c02181a50fba1e0c39081510c0e0a44000938f012632d402e84ab00ae0354446405d808a06aa00ec01b08d6007202dd15f0b0100761488001098a007467c8ce9052200041e185af0e3605443038291000246b49598ced22f620d42978df7059a04e4a4d401d80360a44000805d008647b424d87d90fba11841e18819106e0074a8580bf235a4e742d8847b07964acc0ac804900b604dc2e084af082611d4aa484a880b7351c28584e5169204e46aa404382a200b6016829080370a44000801b040207f426d812100c61f6440c84c50242084c01dc17f27a1006e148800109b6006c126801b01e20c440d287d910321c841488001008613141a9821d1d8205ec9da80fb0c2611d49de401b80ea00ec00f830b052200041e1801b02b100ee148800109b601d402d82910002131403c8077007501e61fa82c9079d01de14880012a16178c05f91ad0b6248ec514847b004501d6148800109b6039403a80fd00b6057c38f81510c0e01142d783c3087646b4959917b04b217c4a64407585220176262800080b7017438f82910002136c26280e501fa16bc9ce92b3079603b402d405d852200041ac8e5100ae1f5c22f87a300da136c262829f05920fd2021c1510c0e0fc4078872109b61314126821d062204dc581825b02f6069445380430fb200a402e881910f61d2c3a893b52b62202c42f87690bea157407784812ab24734222855280bf0a44000814300be01b403a84dd00f901d626e802b08c62ada036c2912a1608f4133405f8f4e1f6c955805f08d6137454f405f89ba00aa02bc085009f0a44000803d808a4aa201dc15b02be052c16480da80630334015402784fe00e417181670656250a010c00700020fc4137804500b2002c0108027007a428c01d80170062572201ec00b000e0164010802700020fc4137855b007a013c77d8107002e3db4a398ee2809f00f400380590016008401380190d5200041f88d71213500f602c80070016008401380191a6200041f8826f2b9200c400b803d0bda07a201ec0590ce212848524031800e01640058021003234c40a8815d0062193a010c00107e209bc02290091fc2156c2f687928033001c13780450032572401e83832866016401090091fc206548014021804200641c1943300b200f4ae4801f000209bc01d85b905fe0c2c186832709ce0d1a01dc045278d008600c83832866016401e801f000e0004010803b03fa013c0448b28809f00041f8826f008a40247f085bb0f2500ee02c800700020fc4137830b061a011c29a84e7109207a48c7942f1fc1008667d830b061a011c2738d688033000426e80210032000426d80ae8033008400c800100b2137426d80570b1200c602f838c804308bc16b80250032000426e84db0b110066018804f00420064027802100be0004270803b015e016402b838c80bf0a5c1a8825308ed015e005800700020fc41378045094e057400b80572145008600084e1006200ec1f8826f003e0e0c98a88150041013e01d8001009e1384533404f8076001c00083f1008a013c17282d709c2193c56d83d10b725662027c03b000e0004270804e80af0c9c7f0404f808a193c56d83d1015e16e4804403b89c60002018c00107e209bc2b78231045e138400f8383004200c42718a668063138c9b98ca7063100be14086fd000e0004022802f0ae200ecae48e1b29b600c47f48f2b080e03d2018c02f0ae2386cae494a90502177408e85e300021374190402f808a001c21d400f85ca0e0a003c007006e003a010c2cf00b2002c1c6802902ba0b4c00b90a4800f006c0248035000201dc374809f0042001c3348289005b000411c82b10b1100862708887251a085c3798e7914ce392421c807a800f00dc0008035081201dc04f86e900360124010844708920f5c20d950b23ae11ec514923b0fe6051401180071b39)))) (q (q (ReplayFast.packedGroup 6 0x245b2403b8a560adc017803716c900be023802f110e0ab4023803b0b721c4c008804915e63aa42318bfd17ea13fc025c46917d901260288047910e0e7401dcc01006600be01786690006002201cc03908d6301c01d82908087007c081830f008d00ee01c802f007611ac604403b8076007c2958011016d00f61ba924903be004445a403b807200f4187804300760b040818047802a01a2021c2c10a5601941d5403d807200f402180551455010e24f803a807b0b0401c852b007a010c1d588e3067a1c6c044846b27522ffa021c7290a56004449c8015092e495c8df403d807211ac531403985ba044c0018465044100be01c82dd0522014408985b905d6080c1b288fb081a00bc1df92b105dd00e6148803908d601440194039807200ee2358af480730a4401c846b08ce137403040398072007c01d846b11da23bc2be8be280770d9c4668109007611ac603403b807611ac04483651fc2298c5ed8ff505da37b201dc52b075500e6235850f041a301ca88861914c600e4233806080730b042688bfb054e0c0c5ed8031802a34a2017c45f08d60a2a014c20d041200aa013c3f100320a448d6833e801b0044002800c802b03cc00a402189ae0e3a00ac4a3002a00641c78005001a058200ac8870946012400a401d871e00660008290802f005c0948018803700cc5e4846b0725006600b83f124360fac10d8daf074a1bd422a83f1043604fc1168169027a39ac903854d0a86107409e95ee802f086c1d286f507e2486c471801702d246a409e83fb0032481c2a692810576046a00ccdaf08a9005e024921b09460056008843a801f0014008800f0522089421d8409015614dc24680350cde318c3bc8f132a31004e0098032801f000c002800e80274d542358506801f101c1488007a73a1102001c4d5004e00dc1488039000600640348087001e001c26e826f008a0fc400a8017003a33dc02b802100263ff47ef8fff20020dfc16b855d0f2615e42db85b906263fb44a3878e802f021c0188016802b0a4400c80070cd2015c7fe8fdf20021574083400389b6001426e8037002a00dc14884dd004e00e40078003000a0cf4009822f05ae009402b800704de01141f88c69010e3ff47ef8fff1fda005c800855d044e50bc3c985790b6e17dc3ca8043121a20f2009c039006e015c26e800f03260a44013800707e2007c009823d04ce1e943d487a70ee61e0c3ed801519ea2ecc00b915d164d005600d801d008d004e148950b0dd9000e0028225052200bc0228021023614840148003003e0d4c1af8b9f003a28c2001c69b045a08bc6d982ab0552362c6f7948b0432000c2c08556801f00e426e8037001e001411286370ade064c148802f000e09bc32184a10466005401d80570042017c1bd87010026007413f90c704a233d40fc94f72892146201dc01f06a60d7c166400f8072137401b800f00760082013c027007300dc1488007009d009e01b947309ba009c010803900772cc426d84d5003a33da01cc0450db5009e9b980390522324c17180e9000a0dec01393e880530a449c7880e8043015c148800700423fd200bc045010e40047fe8fdf002e15847ff4017852209bc0838017005207aa01bc0370172058c01b80b9007a00ea023c46b008d00ee01b803b023613141e184a928de5164144808a807b128c0ac403b806e0d9c05c8062806f0114028803700761ca449c81d6807700dc321947f02c500de00584c500a2011426e84db0a2a3a7c01d8037008e00f49c7804b1636056c5a48af50d1a0d3c09b811f02f213fc5a6404b808a0d948cc850f106220cc3e3877d007e0224a5c929509fe32fa01fc3412772044a01ec03d233220d4418883310321df401f821302420d0413e864b08864f4201fc50f01124a5465b403d82b611845a14037801611ac005805109ba145401d85b908be136c74f84c5005600f49c7803f02ae052c06d82eb0d1a00da01fc5b9008a0d9447d840d09fe01aa01ec2a511f6035a01dc00b09b63a7c02884dd0a2a131401e803b007e0614061802b060a192c09b817100960a8405687408097136c74f8305008a4e3c27f82bf1e0e02ca01fc00b09b6014474f846b007b14ac0228b5b022a332c044834d02e209740c584ff098100ee2958051019e034a005c4d509b600ec0058289008a00f41a6803f180a03446b28901099e13fc6ad403f807600f40b88289098a13742f7803f00962984262828917f204dc01d8171069a0114036404b898a0a2401e803b02e213742f7803f069a0114025805d03aa01b61e180b70876007c042809880970d3401580471202012c562405d847e0d3402e86e70ba204ac09b8d4c80bb08fc0b8834d04f214143d68133190a1f2417b8293063900fe60184111ac6353c56785d1047e04dc282403d807a00ec00584c5198e13746618cc50e320cd40ff80890e5232ec0228a91016e04dc00f835f02060c3c3b8941502e6184c49c8cbc807b00ec00584c5008a137455f85ef051235440688d651ace2b44739803d01a2022405c8045007e007c4668c950612026a01fc35f061e3fd201ec089017201141b3801f02060c3ca0985ed1ffd00ee0058051008a2d5c01d8abf163100ee028814905122bcc0518b530ba213145a3800b16ae4d0411f87af1032137426d8a3916aa051c09b93b50a0a11d40b58179237e) (q (ReplayFast.packedGroup 5 0x36015803b018d001e26d838e8007000c26e804f0007000c009800d09aa0044003801919ba0054020800e802b011403880550036071400a401989aa00440228071003900560718363268d00360098003104201141c78005002a003403194eb0bfe0be200ac071071e001400a8bb1172e2dec02b8c7d075d00560389288801b01140018071010e001432d800d00aa032435980812a6e0abc01a808902a601b4734401389b60082001c01909aa0064001801900920324009805f0029004e00c80130022001c00ec01d0d66006a00ec18f001d004e00e802d003a004a00ac441002a1aba00ec4db00330064010801d007e1d0c0128a4b16f62ec400c8033172e08ac47087d9026a1f049d288190192130c5d493d108c618aa012c0190e86021c2028005051a009c012912a804f045c03380270865009689286b10d6e44b40128058807f032401f8e2f2a12017421c403f804601ac036804900d201f4734807f00ea016c03c400b8582010a000c00100150036160800c807b09bc01f402f858200ba00fc03d003d00c61608030811306bc0054085811e007a037c2c100dd0206160834a80ff03ac00f407d9c36002a03dc26f0c8101e63f0800a80ef0b0465c407584a6002a038c2c126c101b6498800a80d70a5c00f4069a956007a032ce41003d018e160922880bf18cc00f405d8546007a024c22f003d0096172801e804708b400f4015817e002a003c007002a572426e800f027210c200ac00706f21374007400789b6000c14884d5000e0b0400a95c90e62008c140900f14b6110420483d3056232a42544023aa161102003c4db003e0a4426a8003045a001c012841f0812110463183d50872008c29b4025803e0a4416b822f004a000c01984d509ba1d0c024816480af0b04aca40218032008202ac2c1002901160018018800f000c20384d5000d009e008842d110e0114148802709aa46b4316404f89b20072025c64b026e0282024c087019a066201dc0030075011e144800a807700ec00c80490022064436d83752b92011a024c011003206442508047829a1ba421d403b8002002c051808907d600ec0308053048e11ac1b2941b030e32ac9588d148077119c024803b008d01261cd819107b2119c23483eb001239cc000800b0032022405c92b10e12355c0b983e508fa186400f8367119a3fd47f082f11921011e6558469198500ee000800b014602240ff819101ee1dec38492948073137426a800309f1002e0058290805f05044378168801700ec017803916ca0afc604800b08d22fca01dc039000a2d8401c800518020ab4025800b007300e42958011005e00ec0e780390cd2) (ReplayFast.packedGroup 4 0xcc0068007068a00441c9937501c6002c232803904550046001800f000e0d1400680550066011c2e8838b071e00e400580e30fe60c8c262868d05e60722007c015001e00e40198011001a11ac0018bc71792002c0b7401589b6003e019846b001d00461c780110072000c006805506c6038c03781c48023000c01980470ba20e2c1c78039001a001c1d18083178e0044005849101c6105c6eb401180062f1c5dd800b05e6038c3468417171d003600688870005003e0198469175900360018047001e00dc02880090cd200540068065009a005c05880c500f6499c05380110036056c8cc8c1500790046008820101520cd42c28cee801b000c01b80090cd2014400884e9001a124400c801b02320c2400e813b02290076001808700a2056c01b806106ca46640608831018a1f1c01e401b80060044232813b0099006600180090022087c0fa820106121614895813b01510056001800f006e004e028803b002611ac039806080272cd42348b52801f000c023838b002200cc2e88007071e00e40a8800f06aa0d140b280290922007c0e483930c9614740f184ff0881003e019846b000600e410280a3000e00cc2e88023071600445e38719088213fc5df813b010a2f24071800f0d1605cc49584a4801f000c0198719092202945dd804b171d))) (q (ReplayFast.packedGroup 3 0xc0068007000a003c004830300620462002c003000e0024007800d00a20044002921b067a1364015830f0016034c1db81250c32161418a40118006001c0068055001219a4000800f0022004c00b80190056086c47183cd00f600bc6d78077002a006c17d84650669006e00381ad00190066001800700a2003c004800d001604942328148802f000c0038009001e003418783030056086c1e6802f002b07d4232823480270e1c0294011800e002400686a906c218642dc8011062a161402640118006001c004800f001a0c3c181802b00621a8c11a400f8006001c01b8003110e000c00980078006221c001800f06aa) (q (ReplayFast.packedGroup 1 0x13640ad800b005500060018007001200143348001001e003402a805102b6002c015821b002252ec08a88e3079a01ec1a0802f1b5e046403b801a8023) (ReplayFast.packedGroup 0 0xc00380370006003c003800d00120014000820100a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35500 : (runProg 6 (evenMask 217) (s35500,get4 s35500 0) p35500).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h82 h84 h86 h88 h102 h104 h106 h108 h110 h120
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35500 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R Z6981 u92 92),(R u1 Z3 1)⟩,⟨(R u15 Z761 15),Z4877,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1831 40),(R Z5503 u120 120),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2943 113),Z6132,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3863,(R Z7170 u116 116),(R u65 Z239 65)⟩,⟨(R u88 Z1159 88),Z4983,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2108 u42 42),Z5630,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u108 Z3109 108),Z6445,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z465,Z4452,(R Z7633 u92 92),Z465⟩,⟨Z1397,(R Z5112 u120 120),Z1397,Z1397⟩,⟨(R Z2343 u110 110),Z5763,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3256 127),(R Z6662 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4767,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1551 u86 86),(R Z5348 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z5978 u68 68),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3455,(R (R Z6819 u68 68) u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z7032 u110 110),(R u65 Z32 65)⟩,⟨(R u79 Z793 79),Z4900,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1906 102),Z5531,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2988 u42 42),Z6167,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z300,Z3886,(R (R Z7350 u83 83) u116 116),Z300⟩,⟨Z1260,(R Z5009 u120 120),Z1260,Z1260⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5659,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3164 127),(R Z6486 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z497,Z4573,(R Z7676 u92 92),Z497⟩,⟨Z1470,Z5138,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5785,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),(R Z6702 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z691,Z4803,Z691,Z691⟩,⟨(R u88 Z1646 88),(R (R Z5370 u86 86) u120 120),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2727 113),(R (R Z6019 u68 68) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3527,(R Z6839 u68 68),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3769,Z7097,(R u1 Z91 1)⟩,⟨Z1026,(R Z4937 u86 86),Z1026,Z1026⟩,⟨(R u40 Z1981 40),Z5573,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z3009,(R (R Z6284 u83 83) u116 116),Z3009,Z3009⟩⟩,⟨⟨Z349,(R Z4059 u86 86),(R Z7441 u116 116),Z349⟩,⟨Z1288,Z5043,Z1288,Z1288⟩,⟨Z2241,Z5701,Z2241,Z2241⟩,⟨Z3202,Z6535,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z544 79),(R Z4700 u120 120),Z7703,(R u79 Z544 79)⟩,⟨Z1502,Z5168,Z1502,Z1502⟩,⟨(R u49 Z2524 49),(R Z5836 u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R Z6725 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R Z720 u110 110),Z4824,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5409 u86 86) u120 120),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2778 u38 38),Z6058,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3575,(R (R Z6880 u68 68) u110 110),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3823,(R Z7125 u116 116),(R Z166 u20 20)⟩,⟨Z1085,Z4962,Z1085,Z1085⟩,⟨(R u40 Z2039 40),Z5598,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z3061 127),(R Z6336 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4272 u86 86),Z7582,(R u1 Z421 1)⟩,⟨Z1324,(R Z5078 u86 86),Z1324,Z1324⟩,⟨(R u108 Z2285 108),(R Z5729 u120 120),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3233 63),Z6567,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4747,Z7740,(R Z588 u44 44)⟩,⟨Z1518,(R Z5323 u86 86),Z1518,Z1518⟩,⟨(R u49 Z2546 49),Z5868,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3397,(R (R Z6768 u68 68) u83 83),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z744 79),Z4847,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1809,Z5443,Z1809,Z1809⟩,⟨(R u127 Z2850 127),Z6095,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3620,(R Z6921 u83 83),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3692,Z6990,(R u1 Z8 1)⟩,⟨(R u15 Z765 15),Z4881,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5507 u120 120),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2953 113),Z6146,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z261,Z3873,(R (R Z7320 u83 83) u92 92),Z261⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4989,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u106 Z2115 106),Z5643,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3126 63),(R Z6450 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4532,(R (R Z7639 u92 92) u110 110),(R Z481 u42 42)⟩,⟨Z1404,Z5117,Z1404,Z1404⟩,⟨Z2351,Z5767,Z2351,Z2351⟩,⟨(R u127 Z3260 127),Z6667,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4787 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5352 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2669 u20 20),(R Z5986 u68 68),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3462,(R (R (R Z6825 u68 68) u92 92) u110 110),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3742,Z7036,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4905 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1956 102),Z5540,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2992,(R Z6242 u83 83),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z315 15),Z3980,(R (R Z7393 u83 83) u110 110),(R u15 Z315 15)⟩,⟨Z1267,Z5015,Z1267,Z1267⟩,⟨(R (R u106 Z2187 106) u110 110),Z5667,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3177,(R Z6491 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u106 Z501 106),(R Z4580 u120 120),(R (R Z7684 u92 92) u110 110),(R u106 Z501 106)⟩,⟨Z1480,(R Z5145 u120 120),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5823,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3294 127),(R Z6707 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z695,(R Z4810 u120 120),Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5376 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6024 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3533,(R Z6847 u68 68),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,(R Z7107 u92 92),(R u1 Z103 1)⟩,⟨Z1039,(R Z4941 u86 86),Z1039,Z1039⟩,⟨Z2016,Z5579,Z2016,Z2016⟩,⟨(R u63 Z3023 63),(R Z6291 u83 83),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u40 Z360 40),Z4084,(R Z7450 u116 116),(R u40 Z360 40)⟩,⟨Z1294,Z5049,Z1294,Z1294⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5705 u120 120),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3212,Z6546,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z555 79),(R Z4724 u120 120),(R Z7719 u110 110),(R u79 Z555 79)⟩,⟨Z1506,(R Z5180 u120 120),Z1506,Z1506⟩,⟨(R u113 Z2528 113),Z5855,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3328,(R Z6730 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z726 15),Z4828,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5414 u86 86),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2806,Z6064,Z2806,Z2806⟩,⟨Z3591,(R Z6885 u83 83),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3830,(R Z7133 u110 110),(R u1 Z201 1)⟩,⟨(R (R Z1098 u18 18) u24 24),Z4967,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u40 Z2049 40),Z5604,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3071,Z6343,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),Z4352,Z7588,(R u65 Z437 65)⟩,⟨(R Z1337 u92 92),(R Z5084 u86 86),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u108 Z2293 108),(R Z5740 u120 120),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u63 Z3241 63),(R Z6592 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4752 u86 86),(R Z7767 u116 116),(R (R Z612 u68 68) u92 92)⟩,⟨Z1529,(R Z5328 u86 86),Z1529,Z1529⟩,⟨(R u113 Z2573 113),(R Z5872 u120 120),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3417,(R Z6783 u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z748 79),Z4853,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1813,Z5462,Z1813,Z1813⟩,⟨(R u40 Z2862 40),Z6100,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3637,(R Z6934 u92 92),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R Z6998 u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z785 79),(R Z4891 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1893 u38 38),Z5517,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2961,(R Z6155 u110 110),Z2961,Z2961⟩⟩,⟨⟨(R Z272 u38 38),Z3877,(R (R Z7334 u83 83) u92 92),(R Z272 u38 38)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),Z4998,(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨Z2125,(R Z5647 u120 120),Z2125,Z2125⟩,⟨(R u63 Z3139 63),(R Z6464 u92 92),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4541 u120 120),(R Z7643 u92 92),(R Z485 u42 42)⟩,⟨Z1413,Z5126,Z1413,Z1413⟩,⟨(R (R Z2369 u38 38) u42 42),Z5777,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3265 63),Z6672,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,(R Z4793 u86 86),Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5360 u86 86) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2673 u20 20),(R Z5992 u68 68),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3467,(R Z6829 u68 68),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R (R Z7065 u83 83) u116 116),(R u1 Z44 1)⟩,⟨(R u84 (R u82 Z906 82) 84),Z4910,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5546,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨Z2998,(R Z6250 u83 83),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z331 79),Z4028,(R Z7397 u83 83),(R u79 Z331 79)⟩,⟨Z1274,Z5019,Z1274,Z1274⟩,⟨(R Z2212 u44 44),Z5671,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3194,Z6510,Z3194,Z3194⟩⟩,⟨⟨Z506,Z4628,Z7688,Z506⟩,⟨Z1491,Z5151,Z1491,Z1491⟩,⟨(R u108 Z2499 108),Z5827,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R Z3316 u120 120),Z6712,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z703,Z4814,Z703,Z703⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5380 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),Z6030,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3540,(R Z6855 u68 68),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3799,(R (R Z7114 u92 92) u110 110),(R (R Z139 u68 68) u83 83)⟩,⟨Z1064,(R Z4948 u86 86),Z1064,Z1064⟩,⟨(R Z2025 u104 104),Z5583,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3036 63),Z6308,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4112 u120 120),(R Z7567 u92 92),(R u88 Z382 88)⟩,⟨Z1301,Z5053,Z1301,Z1301⟩,⟨(R u108 Z2277 108),Z5711,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3221,(R Z6556 u110 110),Z3221,Z3221⟩⟩,⟨⟨Z565,Z4737,(R Z7728 u110 110),Z565⟩,⟨Z1510,Z5186,Z1510,Z1510⟩,⟨(R u113 Z2534 113),Z5859,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3355,(R Z6738 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z731 15),(R Z4835 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1788,Z5427,Z1788,Z1788⟩,⟨(R u63 Z2815 63),Z6080,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3596,Z6891,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3845,(R Z7142 u116 116),(R u65 Z221 65)⟩,⟨Z1141,Z4974,Z1141,Z1141⟩,⟨(R u40 (R Z2053 u38 38) 40),Z5609,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨Z3086,Z6408,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z447 65),Z4380,Z7611,(R u65 Z447 65)⟩,⟨Z1349,Z5088,Z1349,Z1349⟩,⟨Z2302,Z5746,Z2302,Z2302⟩,⟨(R u127 Z3248 127),(R Z6615 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4757,(R Z7795 u116 116),(R u15 Z621 15)⟩,⟨Z1536,(R (R Z5337 u86 86) u120 120),Z1536,Z1536⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z5954 u68 68),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3433,(R (R Z6806 u68 68) u92 92),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z752 79),Z4857,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1818,Z5471,Z1818,Z1818⟩,⟨(R Z2881 u24 24),Z6112,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3644,Z6969,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R Z7013 u116 116),(R u65 Z24 65)⟩,⟨(R u79 Z789 79),Z4896,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1899 102),Z5521,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2978,Z6162,Z2978,Z2978⟩⟩,⟨⟨(R u102 Z286 102),Z3881,(R (R Z7342 u83 83) u92 92),(R u102 Z286 102)⟩,⟨Z1254,Z5002,Z1254,Z1254⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5651 u120 120),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3153 127),(R (R Z6479 u92 92) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z491,Z4552,(R Z7651 u92 92),Z491⟩,⟨Z1465,Z5134,Z1465,Z1465⟩,⟨Z2401,Z5781,Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R Z6695 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z686,(R Z4797 u86 86),Z686,Z686⟩,⟨(R Z1628 u24 24),(R Z5365 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2707 49),(R Z6008 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3505,(R (R Z6835 u68 68) u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3763,(R Z7070 u92 92),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z941 u20 20),Z4917,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5550,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z3004,(R Z6264 u83 83),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z341 79),Z4044,(R Z7424 u92 92),(R u79 Z341 79)⟩,⟨(R Z1283 u81 81),(R Z5033 u120 120),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u108 Z2223 108),Z5685,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3198,(R Z6524 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z524 15),Z4644,(R Z7694 u116 116),(R u15 Z524 15)⟩,⟨Z1497,Z5155,Z1497,Z1497⟩,⟨(R u49 Z2514 49),(R Z5832 u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,(R (R Z6719 u68 68) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z711,Z4820,Z711,Z711⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5395 u86 86),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2768,Z6043,Z2768,Z2768⟩,⟨Z3559,(R Z6872 u68 68),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3814,Z7118,(R Z162 u20 20)⟩,⟨(R (R Z1072 u81 81) u86 86),Z4953,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u40 Z2035 40),Z5587,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u127 Z3050 127),Z6316,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4169,(R (R Z7575 u92 92) u116 116),(R u1 Z408 1)⟩,⟨Z1320,(R Z5074 u86 86),Z1320,Z1320⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5715,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R Z3227 u110 110),Z6562,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z576,Z4741,Z7732,Z576⟩,⟨Z1514,(R Z5190 u120 120),Z1514,Z1514⟩,⟨Z2541,Z5864,Z2541,Z2541⟩,⟨Z3375,(R (R Z6745 u68 68) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z738 15),Z4841,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1799,Z5432,Z1799,Z1799⟩,⟨Z2829,(R Z6090 u116 116),Z2829,Z2829⟩,⟨Z3616,(R Z6898 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3858,Z7162,(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),Z4978,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2096,Z5615,Z2096,Z2096⟩,⟨(R Z3095 u44 44),(R Z6436 u110 110),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z455,(R Z4412 u120 120),(R Z7629 u110 110),Z455⟩,⟨(R (R Z1389 u83 83) u92 92),Z5104,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2318,(R Z5750 u120 120),Z2318,Z2318⟩,⟨(R u127 Z3252 127),Z6627,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4763,(R Z7852 u116 116),(R u15 Z634 15)⟩,⟨Z1545,(R Z5341 u86 86),Z1545,Z1545⟩,⟨(R u49 Z2598 49),(R (R Z5966 u68 68) u83 83),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3445,(R (R Z6815 u68 68) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z757 79),Z4864,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1824 40),Z5495,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2929 49),Z6126,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3651,(R Z6973 u92 92),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,Z6982,(R u1 Z4 1)⟩,⟨(R u15 Z762 15),Z4878,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1834,Z5504,Z1834,Z1834⟩,⟨(R u113 Z2946 113),Z6136,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z244,Z3864,(R Z7171 u116 116),Z244⟩,⟨(R u88 Z1165 88),Z4986,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2110 106),Z5631,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6446,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z471,Z4496,(R Z7634 u92 92),Z471⟩,⟨Z1398,Z5113,Z1398,Z1398⟩,⟨(R Z2344 u110 110),Z5764,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3257 127),(R Z6663 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4784 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1552 u86 86),(R (R Z5349 u86 86) u120 120),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2659,(R Z5980 u68 68),Z2659,Z2659⟩,⟨Z3456,(R (R Z6820 u68 68) u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3737,(R Z7033 u110 110),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z794 79),(R Z4901 u120 120),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1911,Z5532,Z1911,Z1911⟩,⟨(R Z2989 u42 42),Z6168,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),Z3973,(R Z7351 u83 83),(R u15 Z308 15)⟩,⟨Z1262,Z5010,Z1262,Z1262⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5660 u120 120),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3165 127),(R Z6488 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4576,(R Z7677 u92 92),(R u106 Z498 106)⟩,⟨Z1471,Z5140,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5786 u120 120),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),(R Z6703 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z692,Z4805,Z692,Z692⟩,⟨(R u88 Z1647 88),(R Z5371 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2731 113),(R (R Z6020 u68 68) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3528,(R (R Z6844 u68 68) u110 110),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3771,(R Z7104 u116 116),(R u1 Z92 1)⟩,⟨Z1027,(R Z4938 u86 86),Z1027,Z1027⟩,⟨(R u40 Z1983 40),(R Z5574 u120 120),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u106 Z3010 106),(R Z6286 u83 83),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z353,(R Z4060 u86 86),Z7442,Z353⟩,⟨Z1289,(R Z5044 u120 120),Z1289,Z1289⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5702 u120 120),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3203,Z6538,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z545 79),(R Z4712 u120 120),(R Z7709 u116 116),(R u79 Z545 79)⟩,⟨Z1503,(R Z5169 u120 120),Z1503,Z1503⟩,⟨(R u113 Z2525 113),Z5837,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,(R (R Z6727 u68 68) u110 110),Z3325,Z3325⟩⟩,⟨⟨(R Z721 u110 110),Z4825,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5411 u86 86),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u102 Z2787 102),Z6060,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3578,(R (R Z6881 u68 68) u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3826,Z7126,(R Z167 u20 20)⟩,⟨Z1086,(R Z4963 u120 120),Z1086,Z1086⟩,⟨(R u40 Z2040 40),Z5600,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3062 127),(R Z6338 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4300 u86 86),(R Z7584 u110 110),(R u1 Z424 1)⟩,⟨(R u82 Z1331 82),(R Z5080 u86 86),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u108 Z2286 108),Z5730,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u63 Z3235 63),Z6568,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4748 u120 120),(R (R Z7763 u110 110) u116 116),(R Z590 u44 44)⟩,⟨Z1519,(R (R Z5324 u86 86) u120 120),Z1519,Z1519⟩,⟨(R u49 Z2547 49),(R Z5869 u120 120),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,(R (R (R Z6776 u68 68) u83 83) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z745 79),Z4848,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1810,(R Z5451 u120 120),Z1810,Z1810⟩,⟨(R u127 Z2852 127),Z6096,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3632,(R (R Z6929 u83 83) u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3697,Z6991,(R u1 Z9 1)⟩,⟨(R u15 Z766 15),Z4882,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,Z5510,Z1871,Z1871⟩,⟨(R u113 Z2955 113),Z6147,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z268,Z3874,(R Z7331 u83 83),Z268⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4990,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u106 Z2116 106),(R Z5644 u120 120),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3127 63),(R Z6452 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z482 u42 42),Z4536,(R (R Z7640 u92 92) u116 116),(R Z482 u42 42)⟩,⟨Z1406,Z5123,Z1406,Z1406⟩,⟨Z2352,Z5774,Z2352,Z2352⟩,⟨(R u127 Z3261 127),Z6668,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4788 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5353 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2670 u20 20),(R Z5988 u68 68),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3463,(R (R (R Z6826 u68 68) u92 92) u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3745,(R Z7055 u83 83),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4906,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1957 102),Z5541,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u106 Z2994 106),(R Z6244 u83 83),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z318 15),Z3996,(R (R Z7394 u83 83) u110 110),(R u15 Z318 15)⟩,⟨Z1268,Z5016,Z1268,Z1268⟩,⟨Z2189,Z5668,Z2189,Z2189⟩,⟨Z3182,(R Z6492 u92 92),Z3182,Z3182⟩⟩,⟨⟨Z502,Z4584,(R (R Z7685 u92 92) u116 116),Z502⟩,⟨Z1481,Z5146,Z1481,Z1481⟩,⟨Z2454,Z5824,Z2454,Z2454⟩,⟨(R u127 Z3296 127),(R Z6708 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z696,Z4811,Z696,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5377 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6026 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,(R (R Z6852 u68 68) u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R Z7108 u92 92),(R u1 Z104 1)⟩,⟨Z1046,(R Z4942 u86 86),Z1046,Z1046⟩,⟨Z2019,Z5580,Z2019,Z2019⟩,⟨(R u63 Z3024 63),(R Z6292 u83 83),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z364,Z4092,(R Z7458 u116 116),Z364⟩,⟨Z1295,Z5050,Z1295,Z1295⟩,⟨(R u108 Z2274 108),(R Z5706 u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3214,Z6547,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z556 79),Z4733,(R Z7720 u116 116),(R u79 Z556 79)⟩,⟨Z1507,Z5183,Z1507,Z1507⟩,⟨(R u113 Z2530 113),Z5856,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,(R Z6735 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z728 15),Z4830,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,(R (R Z5415 u86 86) u120 120),Z1765,Z1765⟩,⟨(R u63 Z2808 63),Z6071,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3593,Z6888,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3832,(R Z7134 u116 116),(R u1 Z206 1)⟩,⟨(R Z1100 u24 24),Z4968,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u40 Z2050 40),(R Z5605 u120 120),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3073,Z6348,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z440 65),Z4356,(R Z7594 u116 116),(R u65 Z440 65)⟩,⟨Z1341,(R (R Z5085 u86 86) u120 120),Z1341,Z1341⟩,⟨Z2295,Z5743,Z2295,Z2295⟩,⟨(R u63 Z3242 63),Z6595,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z618,Z4753,Z7768,Z618⟩,⟨Z1530,(R Z5329 u86 86),Z1530,Z1530⟩,⟨(R u113 (R u82 Z2574 82) 113),Z5882,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3418,(R Z6784 u68 68),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z749 79),Z4854,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1814,Z5463,Z1814,Z1814⟩,⟨(R u40 Z2865 40),(R Z6106 u83 83),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3639,Z6945,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,Z6999,(R u65 Z20 65)⟩,⟨(R u79 Z786 79),Z4893,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1894 u38 38),(R Z5518 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2965,(R Z6156 u110 110),Z2965,Z2965⟩⟩,⟨⟨Z275,Z3878,(R (R (R Z7339 u83 83) u92 92) u110 110),Z275⟩,⟨Z1235,(R Z4999 u120 120),Z1235,Z1235⟩,⟨Z2135,Z5648,Z2135,Z2135⟩,⟨(R u63 Z3140 63),(R Z6470 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z486,(R Z4543 u120 120),(R (R Z7648 u92 92) u110 110),Z486⟩,⟨Z1447,Z5127,Z1447,Z1447⟩,⟨(R (R Z2370 u38 38) u42 42),Z5778,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3266 63),(R (R Z6691 u110 110) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z678,(R Z4794 u86 86),Z678,Z678⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5361 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,(R Z5996 u68 68),Z2700,Z2700⟩,⟨Z3498,(R Z6830 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R Z7066 u83 83),(R u65 Z66 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z4911,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5547,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u106 Z3001 106),(R Z6252 u83 83),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z334 79),Z4032,(R Z7411 u92 92),(R u79 Z334 79)⟩,⟨Z1277,Z5020,Z1277,Z1277⟩,⟨(R Z2214 u44 44),Z5681,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3195,Z6512,Z3195,Z3195⟩⟩,⟨⟨Z512,Z4632,Z7689,Z512⟩,⟨Z1494,Z5152,Z1494,Z1494⟩,⟨(R (R Z2504 u104 104) u110 110),Z5828,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3317,(R Z6713 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z705,Z4815,Z705,Z705⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5381 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2750,Z6032,Z2750,Z2750⟩,⟨Z3542,(R Z6857 u68 68),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z146,Z3800,(R (R Z7115 u92 92) u116 116),Z146⟩,⟨Z1065,(R (R Z4949 u86 86) u120 120),Z1065,Z1065⟩,⟨(R Z2027 u104 104),(R Z5584 u120 120),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3037 63),Z6310,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4116,(R Z7568 u92 92),(R u88 Z393 88)⟩,⟨Z1304,(R Z5054 u120 120),Z1304,Z1304⟩,⟨(R u108 Z2278 108),Z5712,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3224 u110 110),(R Z6558 u116 116),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z567,Z4738,(R Z7729 u110 110),Z567⟩,⟨Z1511,(R Z5187 u120 120),Z1511,Z1511⟩,⟨(R u113 Z2535 113),(R Z5860 u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3357,(R Z6739 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z732 15),Z4836,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1796,(R Z5428 u120 120),Z1796,Z1796⟩,⟨(R u63 Z2820 63),(R Z6085 u110 110),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3613,Z6893,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3847,Z7143,(R u65 Z225 65)⟩,⟨Z1145,Z4975,Z1145,Z1145⟩,⟨(R u40 (R Z2056 u38 38) 40),Z5611,(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,⟨(R Z3092 u44 44),Z6410,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),Z4384,(R Z7620 u116 116),(R u65 Z449 65)⟩,⟨Z1364,Z5098,Z1364,Z1364⟩,⟨Z2303,(R Z5747 u120 120),Z2303,Z2303⟩,⟨(R u127 Z3249 127),(R Z6616 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4758,(R (R Z7837 u110 110) u116 116),(R u15 Z622 15)⟩,⟨Z1538,(R Z5338 u86 86),Z1538,Z1538⟩,⟨Z2594,(R Z5956 u68 68),Z2594,Z2594⟩,⟨Z3434,(R Z6807 u68 68),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z753 79),Z4858,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1819 40),Z5472,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2912,Z6120,Z2912,Z2912⟩,⟨Z3645,Z6970,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R Z7023 u110 110),(R u65 Z25 65)⟩,⟨(R u79 Z790 79),Z4897,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1900 102),Z5528,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2983,Z6163,Z2983,Z2983⟩⟩,⟨⟨(R u102 Z288 102),Z3882,(R Z7343 u83 83),(R u102 Z288 102)⟩,⟨Z1256,Z5004,Z1256,Z1256⟩,⟨(R u106 Z2170 106),Z5652,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3154 127),(R (R Z6480 u92 92) u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4560,(R (R Z7657 u92 92) u116 116),(R u106 Z492 106)⟩,⟨Z1467,(R Z5135 u120 120),Z1467,Z1467⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5782,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),(R Z6696 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z688,(R Z4798 u86 86),Z688,Z688⟩,⟨Z1629,(R Z5367 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2712 49),(R (R Z6015 u68 68) u110 110),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3506,(R (R Z6836 u68 68) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3764,Z7072,(R u82 (R u65 Z71 65) 82)⟩,⟨Z943,(R Z4918 u120 120),Z943,Z943⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5562,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨Z3006,(R Z6272 u83 83),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z343 79),Z4045,(R (R Z7431 u92 92) u116 116),(R u79 Z343 79)⟩,⟨(R Z1285 u81 81),Z5034,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u108 Z2224 108),Z5694,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3199,Z6526,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z531 15),Z4680,Z7695,(R u15 Z531 15)⟩,⟨Z1499,Z5156,Z1499,Z1499⟩,⟨(R u49 Z2515 49),Z5833,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3321,(R Z6720 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z714,Z4821,Z714,Z714⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5404 u86 86),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2771,Z6052,Z2771,Z2771⟩,⟨Z3560,(R Z6873 u68 68),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z163,Z3816,Z7119,Z163⟩,⟨(R (R Z1074 u81 81) u86 86),Z4954,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u40 Z2036 40),Z5594,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u127 Z3051 127),Z6326,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4172,(R Z7576 u92 92),(R u1 Z411 1)⟩,⟨Z1321,(R Z5075 u86 86),Z1321,Z1321⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5716,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R Z3228 u110 110),Z6563,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z577,Z4743,(R Z7737 u110 110),Z577⟩,⟨Z1515,(R Z5191 u120 120),Z1515,Z1515⟩,⟨(R u49 Z2542 49),Z5865,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3376,(R Z6746 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z741 15),Z4844,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1800,(R Z5440 u120 120),Z1800,Z1800⟩,⟨(R u127 Z2846 127),(R Z6091 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3617,Z6899,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3860,(R (R Z7167 u110 110) u116 116),(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),Z4979,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2104 u42 42),Z5616,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3096 u44 44),(R Z6438 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z459,Z4416,(R Z7630 u116 116),Z459⟩,⟨(R Z1390 u92 92),Z5105,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2319,(R Z5751 u120 120),Z2319,Z2319⟩,⟨(R u127 Z3253 127),Z6628,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z643,Z4764,Z643,Z643⟩,⟨(R Z1547 u86 86),(R Z5342 u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2610 49),(R (R Z5968 u68 68) u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,(R Z6816 u68 68),Z3451,Z3451⟩⟩,⟨⟨Z758,(R Z4865 u120 120),Z758,Z758⟩,⟨(R u40 Z1825 40),(R Z5496 u120 120),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2930 49),Z6128,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3661,(R (R Z6978 u92 92) u110 110),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R Z6988 u110 110),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),Z4879,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1837 40),Z5505,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2947 113),Z6139,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z247,Z3866,Z7172,Z247⟩,⟨Z1171,Z4987,Z1171,Z1171⟩,⟨(R u106 Z2112 106),Z5639,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3124,Z6447,Z3124,Z3124⟩⟩,⟨⟨Z473,Z4500,(R Z7635 u92 92),Z473⟩,⟨Z1400,Z5114,Z1400,Z1400⟩,⟨(R Z2345 u110 110),(R Z5765 u120 120),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3258 127),(R Z6664 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4785 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5350 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2664,(R (R Z5982 u68 68) u92 92),Z2664,Z2664⟩,⟨Z3458,(R (R Z6821 u68 68) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3739,(R Z7034 u116 116),Z35⟩,⟨Z810,(R Z4902 u120 120),Z810,Z810⟩,⟨Z1913,Z5538,Z1913,Z1913⟩,⟨(R Z2990 u42 42),(R Z6234 u83 83),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),Z3975,(R Z7352 u83 83),(R u15 Z309 15)⟩,⟨Z1264,Z5011,Z1264,Z1264⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5661,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3166 127),(R Z6489 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z499,(R Z4577 u120 120),(R (R (R Z7682 u92 92) u110 110) u116 116),Z499⟩,⟨Z1478,Z5143,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5787 u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R Z6704 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z693,Z4808,Z693,Z693⟩,⟨(R Z1655 u92 92),(R Z5372 u86 86),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2732 113),(R Z6022 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3530,(R (R Z6845 u68 68) u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,Z7105,(R u1 Z100 1)⟩,⟨Z1032,(R Z4939 u86 86),Z1032,Z1032⟩,⟨(R u40 Z1984 40),Z5577,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z3013,(R Z6288 u83 83),Z3013,Z3013⟩⟩,⟨⟨Z354,Z4068,Z7443,Z354⟩,⟨Z1291,Z5047,Z1291,Z1291⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5703,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3208,Z6539,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z550 79),Z4716,Z7710,(R u79 Z550 79)⟩,⟨Z1504,Z5178,Z1504,Z1504⟩,⟨(R u113 Z2526 113),Z5853,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,(R (R Z6728 u68 68) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z722 u110 110),Z4826,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u102 Z1751 102),(R (R Z5412 u86 86) u120 120),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u102 Z2796 102),Z6062,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3579,(R (R Z6882 u68 68) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z194,Z3828,Z7127,Z194⟩,⟨Z1096,Z4964,Z1096,Z1096⟩,⟨(R u40 Z2047 40),Z5602,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u127 Z3063 127),(R Z6339 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4301 u86 86) u120 120),(R Z7585 u116 116),(R u1 Z426 1)⟩,⟨(R u82 Z1332 82),(R Z5082 u86 86),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u108 Z2287 108),Z5731,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3237 63),Z6571,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4749,(R Z7764 u110 110),(R u108 Z595 108)⟩,⟨Z1520,(R Z5326 u86 86),Z1520,Z1520⟩,⟨(R u49 Z2549 49),(R Z5870 u120 120),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3413,(R (R Z6777 u68 68) u83 83),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z746 79),Z4849,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1811,Z5454,Z1811,Z1811⟩,⟨(R Z2855 u120 120),Z6098,(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3633,(R Z6930 u83 83),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3701,Z6992,(R u1 Z12 1)⟩,⟨(R u15 Z767 15),Z4889,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1885,Z5511,Z1885,Z1885⟩,⟨(R u113 Z2956 113),Z6148,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3875,(R (R Z7332 u83 83) u92 92),(R Z269 u38 38)⟩,⟨(R u88 Z1216 88),Z4991,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2119 106),Z5645,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3128 63),(R Z6454 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4539,(R Z7641 u92 92),(R Z483 u42 42)⟩,⟨Z1407,(R Z5124 u120 120),Z1407,Z1407⟩,⟨Z2358,Z5775,Z2358,Z2358⟩,⟨(R u127 Z3263 127),Z6670,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4789 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5355 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2671 u20 20),(R Z5990 u68 68),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3464,(R (R Z6827 u68 68) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3746,(R (R Z7056 u83 83) u92 92),(R u1 Z40 1)⟩,⟨(R u84 (R u82 Z904 82) 84),Z4907,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R u102 Z1960 102),Z5543,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2995,(R (R Z6246 u83 83) u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z320 15),Z4008,(R (R Z7395 u83 83) u116 116),(R u15 Z320 15)⟩,⟨Z1271,Z5017,Z1271,Z1271⟩,⟨(R Z2210 u44 44),(R Z5669 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3183,Z6494,Z3183,Z3183⟩⟩,⟨⟨(R u106 Z503 106),Z4585,(R (R Z7686 u92 92) u116 116),(R u106 Z503 106)⟩,⟨Z1482,Z5147,Z1482,Z1482⟩,⟨(R u40 Z2469 40),(R Z5825 u120 120),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3297 127),Z6710,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z697,Z4812,Z697,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5378 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),(R Z6027 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3538,(R (R Z6853 u68 68) u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,(R Z7110 u92 92),(R u65 Z127 65)⟩,⟨Z1048,(R Z4944 u86 86),Z1048,Z1048⟩,⟨Z2022,(R Z5581 u120 120),Z2022,Z2022⟩,⟨(R u63 Z3025 63),(R Z6302 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u40 Z366 40),Z4104,(R Z7486 u116 116),(R u40 Z366 40)⟩,⟨Z1298,(R Z5051 u120 120),Z1298,Z1298⟩,⟨(R u108 Z2275 108),Z5707,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3216,Z6548,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z557 79),(R Z4735 u86 86),Z7722,(R u79 Z557 79)⟩,⟨Z1508,(R Z5184 u120 120),Z1508,Z1508⟩,⟨(R u113 Z2531 113),(R Z5857 u120 120),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,(R (R Z6736 u68 68) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z729 15),Z4832,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1770,(R (R Z5416 u86 86) u120 120),Z1770,Z1770⟩,⟨(R u63 Z2811 63),Z6078,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3594,(R Z6889 u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3842,Z7135,(R u1 Z211 1)⟩,⟨(R (R Z1102 u18 18) u24 24),Z4969,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u40 (R Z2051 u38 38) 40),Z5606,(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨Z3080,(R Z6402 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z441 65),(R Z4357 u120 120),Z7596,(R u65 Z441 65)⟩,⟨Z1343,(R Z5086 u86 86),Z1343,Z1343⟩,⟨Z2300,(R Z5744 u120 120),Z2300,Z2300⟩,⟨(R u63 Z3244 63),Z6596,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4754,(R (R Z7791 u110 110) u116 116),(R u15 Z619 15)⟩,⟨Z1532,(R Z5330 u86 86),Z1532,Z1532⟩,⟨(R u113 Z2575 113),(R Z5890 u83 83),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3420,(R (R Z6790 u68 68) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z750 79),Z4855,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1815,Z5469,Z1815,Z1815⟩,⟨(R u40 Z2871 40),(R Z6108 u83 83),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3641,(R Z6959 u92 92),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,Z7000,(R u65 Z21 65)⟩,⟨(R u79 Z787 79),Z4894,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1896 u38 38),Z5519,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2966,(R Z6158 u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u102 Z277 102),Z3879,(R (R (R Z7340 u83 83) u92 92) u116 116),(R u102 Z277 102)⟩,⟨Z1236,Z5000,Z1236,Z1236⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5649,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3151 127),(R Z6472 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z488,(R Z4544 u120 120),(R (R Z7649 u92 92) u116 116),Z488⟩,⟨Z1452,Z5128,Z1452,Z1452⟩,⟨(R (R Z2373 u38 38) u42 42),Z5779,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3267 63),(R (R Z6692 u110 110) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z682,(R Z4795 u86 86),Z682,Z682⟩,⟨Z1606,(R Z5362 u86 86),Z1606,Z1606⟩,⟨(R u49 Z2701 49),(R Z6006 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3500,(R Z6831 u68 68),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3760,(R Z7067 u83 83),(R u82 (R u65 Z67 65) 82)⟩,⟨Z935,Z4913,Z935,Z935⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5548 u120 120),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z3002,(R Z6256 u83 83),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z335 79),Z4036,Z7422,(R u79 Z335 79)⟩,⟨Z1280,Z5030,Z1280,Z1280⟩,⟨(R u108 Z2217 108),Z5683,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3196,(R Z6520 u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z518 15),Z4636,Z7691,(R u15 Z518 15)⟩,⟨Z1495,Z5153,Z1495,Z1495⟩,⟨(R u49 Z2509 49),(R Z5829 u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,(R (R Z6715 u68 68) u83 83),Z3318,Z3318⟩⟩,⟨⟨Z708,Z4816,Z708,Z708⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5393 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2753,(R Z6038 u83 83),Z2753,Z2753⟩,⟨Z3543,(R Z6861 u68 68),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z152,Z3810,(R Z7116 u92 92),Z152⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z4950 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2028 u104 104),(R Z5585 u120 120),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3045 127),Z6311,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4136,(R Z7572 u92 92),(R (R Z401 u68 68) u104 104)⟩,⟨Z1307,(R Z5055 u120 120),Z1307,Z1307⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5713,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3225,(R Z6559 u116 116),Z3225,Z3225⟩⟩,⟨⟨Z568,Z4739,(R Z7730 u116 116),Z568⟩,⟨Z1512,Z5188,Z1512,Z1512⟩,⟨(R u113 Z2537 113),(R Z5861 u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,(R Z6742 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z735 15),Z4837,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1797,Z5429,Z1797,Z1797⟩,⟨(R u63 Z2824 63),(R Z6087 u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3614,Z6895,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3848,Z7151,(R u65 Z226 65)⟩,⟨Z1148,(R Z4976 u120 120),Z1148,Z1148⟩,⟨Z2083,Z5613,Z2083,Z2083⟩,⟨Z3093,Z6412,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z450 65),Z4392,Z7622,(R u65 Z450 65)⟩,⟨Z1366,(R Z5099 u120 120),Z1366,Z1366⟩,⟨Z2314,Z5748,Z2314,Z2314⟩,⟨(R u127 Z3250 127),(R Z6620 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4760,(R (R Z7849 u110 110) u116 116),(R u15 Z631 15)⟩,⟨Z1539,(R Z5339 u86 86),Z1539,Z1539⟩,⟨(R u49 Z2595 49),(R Z5958 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3437,(R Z6808 u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z754 79),Z4860,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1821,Z5484,Z1821,Z1821⟩,⟨(R u49 Z2920 49),(R Z6122 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3647,(R Z6971 u92 92),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3724,(R Z7024 u116 116),(R u65 Z28 65)⟩,⟨(R u79 Z791 79),(R Z4898 u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1901 102),(R Z5529 u120 120),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2986 u42 42),Z6164,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u102 Z291 102),Z3883,(R Z7347 u83 83),(R u102 Z291 102)⟩,⟨Z1257,Z5007,Z1257,Z1257⟩,⟨(R u106 Z2171 106),Z5653,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3162 127),(R (R Z6482 u92 92) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4568,(R Z7666 u92 92),(R u106 Z495 106)⟩,⟨Z1468,Z5136,Z1468,Z1468⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5783 u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),(R Z6699 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z689,Z4799,Z689,Z689⟩,⟨(R Z1630 u24 24),(R Z5368 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2717 49),(R (R Z6016 u68 68) u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3517,(R Z6837 u68 68),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3765,(R Z7095 u92 92),Z88⟩,⟨Z1023,Z4919,Z1023,Z1023⟩,⟨Z1977,(R Z5563 u120 120),Z1977,Z1977⟩,⟨(R u106 Z3007 106),(R (R Z6280 u83 83) u110 110),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4047,(R Z7432 u92 92),(R u79 Z344 79)⟩,⟨(R Z1286 u81 81),Z5035,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u108 Z2225 108),Z5698,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3200,Z6528,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z539 79),(R Z4684 u120 120),Z7696,(R u79 Z539 79)⟩,⟨Z1500,Z5166,Z1500,Z1500⟩,⟨(R u49 Z2518 49),Z5834,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3322,(R Z6721 u68 68),Z3322,Z3322⟩⟩,⟨⟨Z718,Z4822,Z718,Z718⟩,⟨(R Z1735 u38 38),(R (R Z5405 u86 86) u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2774 u38 38),(R Z6054 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3561,(R (R (R Z6878 u68 68) u110 110) u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3817,Z7120,(R Z164 u20 20)⟩,⟨(R Z1075 u81 81),Z4955,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u40 Z2037 40),(R Z5595 u120 120),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z3056 127),Z6328,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4176,(R Z7577 u92 92),(R u1 Z414 1)⟩,⟨(R u82 Z1322 82),(R Z5076 u86 86),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5726,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R Z3229 u110 110),Z6564,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z579,Z4745,(R Z7738 u116 116),Z579⟩,⟨Z1516,Z5192,Z1516,Z1516⟩,⟨(R u49 Z2543 49),(R Z5866 u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,(R Z6747 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),Z4845,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1801,Z5441,Z1801,Z1801⟩,⟨(R u127 Z2847 127),(R Z6092 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3618,Z6900,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3861,(R Z7168 u110 110),(R u65 Z237 65)⟩,⟨Z1155,Z4980,Z1155,Z1155⟩,⟨(R Z2105 u42 42),Z5628,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3097 u44 44),(R Z6440 u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z460,Z4423,(R Z7631 u116 116),Z460⟩,⟨(R (R Z1392 u83 83) u92 92),Z5110,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2339,Z5752,Z2339,Z2339⟩,⟨(R u127 Z3254 127),(R Z6659 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4765 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1548 u86 86),(R Z5346 u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2632 113),(R Z5970 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,(R Z6817 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z759 15),Z4866,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1828,Z5499,Z1828,Z1828⟩,⟨(R u49 Z2932 49),Z6130,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3663,(R (R Z6979 u92 92) u116 116),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R Z6989 u116 116),(R u1 Z6 1)⟩,⟨(R u15 Z764 15),(R Z4880 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 Z1846 108),(R Z5506 u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2952 113),Z6140,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z255,Z3868,(R (R Z7295 u83 83) u92 92),Z255⟩,⟨(R Z1181 u83 83),(R Z4988 u120 120),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u106 Z2113 106),(R Z5640 u120 120),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3125 63),Z6448,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z480,Z4524,(R Z7637 u92 92),Z480⟩,⟨Z1401,Z5116,Z1401,Z1401⟩,⟨Z2347,Z5766,Z2347,Z2347⟩,⟨(R u127 Z3259 127),Z6666,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4786 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5351 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2668,(R (R Z5984 u68 68) u92 92),Z2668,Z2668⟩,⟨Z3460,(R (R Z6823 u68 68) u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,(R Z7035 u116 116),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4903,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,(R Z5539 u120 120),Z1923,Z1923⟩,⟨(R Z2991 u42 42),(R Z6236 u83 83),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z314 15),Z3976,(R (R (R Z7392 u83 83) u110 110) u116 116),(R u15 Z314 15)⟩,⟨Z1265,Z5013,Z1265,Z1265⟩,⟨(R u106 Z2182 106),Z5662,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3175,(R Z6490 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u106 Z500 106),(R Z4579 u120 120),(R (R Z7683 u92 92) u110 110),(R u106 Z500 106)⟩,⟨Z1479,Z5144,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5788,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6706 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z694,Z4809,Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5374 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6023 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3531,(R Z6846 u68 68),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,Z7106,(R u1 Z101 1)⟩,⟨Z1038,(R Z4940 u86 86),Z1038,Z1038⟩,⟨Z2015,(R Z5578 u120 120),Z2015,Z2015⟩,⟨Z3018,(R Z6290 u83 83),Z3018,Z3018⟩⟩,⟨⟨(R u40 Z357 40),Z4080,Z7444,(R u40 Z357 40)⟩,⟨Z1292,(R Z5048 u120 120),Z1292,Z1292⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5704,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3210,Z6540,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z551 79),Z4719,Z7711,(R u79 Z551 79)⟩,⟨Z1505,Z5179,Z1505,Z1505⟩,⟨(R u113 Z2527 113),(R Z5854 u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,(R Z6729 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R Z723 u110 110),Z4827,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5413 u86 86),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6063,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3589,(R Z6883 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3829,Z7128,(R u1 Z200 1)⟩,⟨(R (R Z1097 u18 18) u24 24),Z4966,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u40 Z2048 40),Z5603,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3068,(R Z6340 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4303 u86 86) u120 120),Z7587,(R u65 Z434 65)⟩,⟨(R u82 Z1334 82),(R Z5083 u86 86),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u108 Z2288 108),Z5738,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u63 Z3238 63),(R Z6591 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4750,(R Z7766 u116 116),(R u108 Z604 108)⟩,⟨Z1527,(R Z5327 u86 86),Z1527,Z1527⟩,⟨(R u113 Z2572 113),Z5871,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3415,(R (R Z6781 u68 68) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z747 79),Z4851,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1812,(R Z5461 u120 120),Z1812,Z1812⟩,⟨Z2860,Z6099,Z2860,Z2860⟩,⟨Z3635,(R Z6931 u83 83),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,(R Z6997 u110 110),(R u1 Z18 1)⟩,⟨(R u15 Z768 15),Z4890,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1892 u38 38),Z5513,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2958 113),(R Z6153 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3876,(R (R Z7333 u83 83) u92 92),(R Z270 u38 38)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4992,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2121,Z5646,Z2121,Z2121⟩,⟨(R u63 Z3137 63),(R Z6456 u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4540,(R Z7642 u92 92),(R Z484 u42 42)⟩,⟨Z1410,Z5125,Z1410,Z1410⟩,⟨Z2364,(R Z5776 u120 120),Z2364,Z2364⟩,⟨Z3264,Z6671,Z3264,Z3264⟩⟩,⟨⟨Z669,(R Z4791 u86 86),Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5359 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2672 u20 20),(R Z5991 u68 68),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3465,(R (R Z6828 u68 68) u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R Z7057 u83 83),(R u1 Z42 1)⟩,⟨(R u84 (R u82 Z905 82) 84),Z4908,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R u102 Z1969 102),Z5545,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u106 Z2997 106),(R (R Z6248 u83 83) u92 92),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z328 79),Z4012,(R (R Z7396 u83 83) u116 116),(R u79 Z328 79)⟩,⟨Z1273,(R Z5018 u120 120),Z1273,Z1273⟩,⟨(R Z2211 u44 44),Z5670,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3188,Z6496,Z3188,Z3188⟩⟩,⟨⟨(R u106 Z504 106),Z4587,(R Z7687 u92 92),(R u106 Z504 106)⟩,⟨Z1490,Z5149,Z1490,Z1490⟩,⟨(R Z2477 u44 44),Z5826,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3300 127),Z6711,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z702,Z4813,Z702,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5379 u86 86) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2744 113),(R Z6028 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3539,(R Z6854 u68 68),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3797,(R Z7112 u92 92),(R u65 Z129 65)⟩,⟨Z1063,(R Z4947 u86 86),Z1063,Z1063⟩,⟨(R Z2024 u104 104),Z5582,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3030 63),(R Z6304 u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4108,Z7488,(R Z374 u24 24)⟩,⟨Z1300,Z5052,Z1300,Z1300⟩,⟨(R u108 Z2276 108),Z5709,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3218,(R Z6555 u110 110),Z3218,Z3218⟩⟩,⟨⟨Z562,Z4736,(R (R Z7727 u110 110) u116 116),Z562⟩,⟨Z1509,Z5185,Z1509,Z1509⟩,⟨(R u113 Z2532 113),Z5858,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3353,(R Z6737 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z730 15),Z4834,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1786,(R Z5417 u86 86),Z1786,Z1786⟩,⟨(R u63 Z2814 63),Z6079,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3595,Z6890,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3843,Z7136,(R u1 Z213 1)⟩,⟨Z1129,Z4971,Z1129,Z1129⟩,⟨(R u40 (R Z2052 u38 38) 40),Z5607,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨Z3082,(R Z6404 u92 92),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z446 65),(R Z4359 u120 120),(R Z7602 u116 116),(R u65 Z446 65)⟩,⟨Z1345,(R Z5087 u86 86),Z1345,Z1345⟩,⟨Z2301,Z5745,Z2301,Z2301⟩,⟨(R u63 Z3247 63),Z6607,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4756,(R Z7794 u116 116),(R u15 Z620 15)⟩,⟨Z1533,(R Z5336 u86 86),Z1533,Z1533⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z5942 u116 116),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3432,(R Z6791 u68 68),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z751 79),(R Z4856 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,(R Z5470 u120 120),Z1817,Z1817⟩,⟨(R u40 Z2873 40),Z6110,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3642,(R Z6968 u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R Z7006 u116 116),(R u65 Z23 65)⟩,⟨(R u79 Z788 79),(R Z4895 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1897,Z5520,Z1897,Z1897⟩,⟨Z2976,(R Z6160 u116 116),Z2976,Z2976⟩⟩,⟨⟨(R u102 Z282 102),Z3880,(R (R Z7341 u83 83) u92 92),(R u102 Z282 102)⟩,⟨Z1241,Z5001,Z1241,Z1241⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5650 u120 120),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3152 127),(R (R Z6478 u92 92) u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4548,(R Z7650 u92 92),(R u106 Z489 106)⟩,⟨Z1464,Z5130,Z1464,Z1464⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5780 u120 120),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3268 63),(R Z6693 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z684,(R (R Z4796 u86 86) u120 120),Z684,Z684⟩,⟨(R Z1627 u24 24),(R Z5363 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2706 49),(R Z6007 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3503,(R Z6833 u68 68),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,Z7069,(R u65 Z68 65)⟩,⟨(R Z940 u20 20),Z4916,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z5549,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u106 Z3003 106),(R Z6260 u83 83),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4040 u120 120),(R Z7423 u92 92),(R u79 Z340 79)⟩,⟨(R Z1282 u81 81),Z5032,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u108 Z2219 108),(R Z5684 u120 120),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3197,(R Z6522 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z519 15),(R Z4640 u120 120),(R Z7693 u110 110),(R u15 Z519 15)⟩,⟨Z1496,(R Z5154 u120 120),Z1496,Z1496⟩,⟨(R u49 Z2511 49),Z5830,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3319,(R Z6718 u68 68),Z3319,Z3319⟩⟩,⟨⟨Z709,Z4818,Z709,Z709⟩,⟨Z1712,(R (R Z5394 u86 86) u120 120),Z1712,Z1712⟩,⟨Z2757,(R Z6040 u83 83),Z2757,Z2757⟩,⟨Z3553,(R (R Z6871 u68 68) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z159,Z3813,(R Z7117 u92 92),Z159⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z4951 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2029,Z5586,Z2029,Z2029⟩,⟨(R u127 Z3049 127),Z6312,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z406,Z4148,(R (R Z7574 u92 92) u110 110),Z406⟩,⟨(R u82 Z1319 82),Z5056,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5714 u120 120),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R Z3226 u110 110),(R Z6560 u116 116),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z573,Z4740,(R Z7731 u116 116),Z573⟩,⟨Z1513,Z5189,Z1513,Z1513⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z5863 u120 120),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3372,(R (R Z6744 u68 68) u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z737 15),Z4839,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1798,Z5431,Z1798,Z1798⟩,⟨(R u63 Z2826 63),(R Z6088 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3615,(R Z6897 u110 110),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3854,(R Z7160 u116 116),(R u65 Z227 65)⟩,⟨(R Z1151 u24 24),Z4977,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2095,(R Z5614 u120 120),Z2095,Z2095⟩,⟨(R Z3094 u44 44),Z6428,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),Z4408,(R (R Z7627 u110 110) u116 116),(R u65 Z452 65)⟩,⟨(R (R Z1388 u83 83) u92 92),Z5103,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2316,Z5749,Z2316,Z2316⟩,⟨(R u127 Z3251 127),Z6623,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4762,(R (R Z7850 u110 110) u116 116),(R u15 Z633 15)⟩,⟨Z1542,(R Z5340 u86 86),Z1542,Z1542⟩,⟨(R u49 Z2597 49),(R Z5960 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3439,(R Z6809 u68 68),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z755 79),Z4863,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1822,Z5486,Z1822,Z1822⟩,⟨(R u49 Z2921 49),(R Z6124 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3649,(R Z6972 u92 92),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3733,(R (R Z7031 u110 110) u116 116),(R u65 Z30 65)⟩,⟨(R u79 Z792 79),Z4899,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1905 102),Z5530,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2987,Z6166,Z2987,Z2987⟩⟩,⟨⟨(R Z294 u86 86),Z3885,(R (R Z7349 u83 83) u110 110),(R Z294 u86 86)⟩,⟨Z1259,Z5008,Z1259,Z1259⟩,⟨(R u106 Z2172 106),Z5655,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3163 127),(R (R Z6484 u92 92) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z496,Z4572,(R (R Z7674 u92 92) u110 110),Z496⟩,⟨Z1469,Z5137,Z1469,Z1469⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5784,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),(R Z6700 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z690,Z4801,Z690,Z690⟩,⟨(R Z1631 u24 24),(R Z5369 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2719 49),(R (R Z6018 u68 68) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3524,(R Z6838 u68 68),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,Z7096,(R u1 Z89 1)⟩,⟨Z1025,Z4920,Z1025,Z1025⟩,⟨(R u40 Z1978 40),Z5564,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u106 Z3008 106),(R (R Z6282 u83 83) u116 116),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z346 79),Z4052,Z7434,(R u79 Z346 79)⟩,⟨(R Z1287 u81 81),Z5042,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2235,(R Z5699 u120 120),Z2235,Z2235⟩,⟨Z3201,Z6532,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z543 79),Z4696,(R Z7702 u116 116),(R u79 Z543 79)⟩,⟨Z1501,Z5167,Z1501,Z1501⟩,⟨(R u49 Z2520 49),(R Z5835 u120 120),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3323,(R Z6722 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R Z719 u110 110),(R Z4823 u120 120),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1736 u42 42),(R Z5408 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2776 u38 38),(R Z6056 u92 92),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3572,(R (R Z6879 u68 68) u110 110),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3820,(R Z7124 u110 110),(R Z165 u20 20)⟩,⟨Z1084,Z4956,Z1084,Z1084⟩,⟨(R u40 Z2038 40),Z5596,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z3057 127),(R Z6335 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4263 u86 86),Z7580,(R u1 Z415 1)⟩,⟨(R u82 Z1323 82),(R Z5077 u86 86),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5728,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3232 63),Z6566,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4746,Z7739,(R Z587 u44 44)⟩,⟨Z1517,(R Z5314 u86 86),Z1517,Z1517⟩,⟨(R u49 Z2544 49),(R Z5867 u120 120),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,(R (R (R Z6767 u68 68) u83 83) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z743 79),(R Z4846 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,Z5442,Z1808,Z1808⟩,⟨(R u127 Z2849 127),Z6094,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3619,(R (R Z6920 u83 83) u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3862,(R Z7169 u110 110),(R u65 Z238 65)⟩,⟨(R u88 Z1158 88),Z4981,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2107 u42 42),(R Z5629 u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u108 Z3100 108),Z6442,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z462,Z4428,Z7632,Z462⟩,⟨Z1395,Z5111,Z1395,Z1395⟩,⟨(R Z2342 u110 110),Z5762,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3255 127),(R Z6660 u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4766,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1550 u86 86),(R Z5347 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2634 113),(R Z5972 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3454,(R (R Z6818 u68 68) u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z760 15),Z4867,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1830 40),(R Z5500 u120 120),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2940 113),Z6131,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3665,(R Z6980 u92 92),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35500 ok35500)
