import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s39487 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1056887) (lf 8117233999950018412552) (lf 57349)) (node (lf 121508719763613) (lf 981891931620196380) (lf 121508719763613) (lf 121508719763613)) (node (lf 869299194305118368) (lf 1134992876326256668) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 876645) (lf 1004384089891045384) (lf 876645) (lf 876645))) (node (node (lf 92918464454789) (lf 3440913) (lf 103364025614356) (lf 92918464454789)) (node (lf 88859811120685952419553314) (lf 981897981551394894) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14027366541) (lf 105564391079976) (lf 14027366541) (lf 14027366541)) (node (lf 1080992019110461608) (lf 1004417076045676564) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10035389081661512728584) (lf 3547567) (lf 107763548586026) (lf 10035389081661512728584)) (node (lf 1071961176664260750) (lf 837748701165731856) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089988771729391762) (lf 13825065012) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 132507192074449) (lf 14496235583) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159239) (lf 3309929) (lf 127557308317776) (lf 12282159239)) (node (lf 106115288719529) (lf 105557411659800) (lf 106115288719529) (lf 106115288719529)) (node (lf 121510733439131) (lf 927847081992372288) (lf 121510733439131) (lf 121510733439131)) (node (lf 16443580633) (lf 1004423676336767044) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 873778601320824964) (lf 2056383) (lf 129751499767816) (lf 873778601320824964)) (node (lf 188431) (lf 1080959575597105187) (lf 188431) (lf 188431)) (node (lf 1459212463387459588) (lf 8043645193033766928412) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1089999768121016514) (lf 972852292678778888) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 13624270987) (lf 3391773) (lf 7231952420594004721684) (lf 13624270987)) (node (lf 1384489) (lf 79168327057424) (lf 1384489) (lf 1384489)) (node (lf 43435743043599) (lf 11677368366) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 1004411579695415334) (lf 1941613) (lf 1941613))) (node (node (lf 3422724115) (lf 3260747) (lf 129754318340146) (lf 3422724115)) (node (lf 133053390700723) (lf 131951059927056) (lf 133053390700723) (lf 133053390700723)) (node (lf 64327403610181) (lf 138546787287092) (lf 64327403610181) (lf 64327403610181)) (node (lf 7718199347) (lf 16376127604) (lf 7718199347) (lf 7718199347))) (node (node (lf 84628054144109948558278664) (lf 3309941) (lf 134155988795496) (lf 84628054144109948558278664)) (node (lf 138001394393267) (lf 1135009369000722456) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605853) (lf 131955220676686) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 936859779543466058) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13221666949) (lf 17249050865) (lf 9003001974662858768392) (lf 13221666949)) (node (lf 1826959) (lf 13087719478) (lf 1826959) (lf 1826959)) (node (lf 1035945575865442498) (lf 963856087936303132) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2007269) (lf 846753702135431180) (lf 2007269) (lf 2007269))) (node (node (lf 1155211) (lf 3162411) (lf 7969939277134040809492) (lf 1155211)) (node (lf 1044936279962468488) (lf 8855139796094808195088) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8781650092016033906830) (lf 11677630510) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484325) (lf 1004411579963850794) (lf 16980484325) (lf 16980484325))) (node (node (lf 1220629) (lf 3391829) (lf 114361826410556) (lf 1220629)) (node (lf 11363716799950966136852) (lf 9298239956233342550032) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 103367511432038939215151126) (lf 117659958689846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936101522781798484) (lf 936849883938816056) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12550643867) (lf 878287698908119056) (lf 7748542339243313807416) (lf 12550643867)) (node (lf 68723570860085) (lf 1080977167783411736) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101304989) (lf 138554572243056) (lf 15101304989) (lf 15101304989)) (node (lf 68727732019293) (lf 1062963868517261392) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 118756651761676) (lf 13355901063)) (node (lf 12953329809) (lf 105558753935395) (lf 12953329809) (lf 12953329809)) (node (lf 14698504331) (lf 837761893560385576) (lf 14698504331) (lf 14698504331)) (node (lf 16577781927) (lf 1004393986301149204) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956871) (lf 3506487) (lf 111061815083046) (lf 9731956871)) (node (lf 15906349227) (lf 9664102416) (lf 15906349227) (lf 15906349227)) (node (lf 132506252353681) (lf 1135007169977434164) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911055) (lf 14966816828) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980840616371656237060) (lf 3342685) (lf 111063962566726) (lf 83418980840616371656237060)) (node (lf 9076653869361651925142) (lf 11274616856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 138550948364346) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023639) (lf 1004421476776607804) (lf 2023639) (lf 2023639))) (node (node (lf 51129237020685) (lf 113254932701208) (lf 8117513256112264724548) (lf 51129237020685)) (node (lf 1135012671898730652) (lf 783712100559470620) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 106389051217826615441096736) (lf 1080987063388209236) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 139105067245757) (lf 1062977068226936936) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 155655) (lf 1007727) (lf 93467615510536) (lf 155655)) (node (lf 6936696433977169445004) (lf 92362466721827) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1153027620231119008) (lf 819740899725983772) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942187) (lf 9127583752) (lf 942187) (lf 942187))) (node (node (lf 92368641532038) (lf 3178773) (lf 114359142055956) (lf 92368641532038)) (node (lf 100617059377319) (lf 119859854393428) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906611397) (lf 119858042454056) (lf 15906611397) (lf 15906611397)) (node (lf 7315742763) (lf 1004421474092253204) (lf 7315742763) (lf 7315742763))) (node (node (lf 114908697043081) (lf 3260741) (lf 129753781469226) (lf 114908697043081)) (node (lf 32439150206995) (lf 7600923328666862616592) (lf 32439150206995) (lf 32439150206995)) (node (lf 48933972369477) (lf 15033172020) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153054011731837160) (lf 14765514844) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13745439023113) (lf 3244397) (lf 120960372670546) (lf 13745439023113)) (node (lf 105565532897448) (lf 117653515960344) (lf 105565532897448) (lf 105565532897448)) (node (lf 138003407790235) (lf 1008911876090396736) (lf 138003407790235) (lf 138003407790235)) (node (lf 17248886969) (lf 1062957271447494724) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 4630585349) (lf 1958111) (lf 8707691939896383438856) (lf 4630585349)) (node (lf 1319063) (lf 426019) (lf 1319063) (lf 1319063)) (node (lf 125357547602052) (lf 113260167282716) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047258181) (lf 1062924286098661384) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3359007) (lf 7231970434992514236436) (lf 7453250302387237781643)) (node (lf 57728185999369) (lf 79170474541072) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967755) (lf 1080959575597154350) (lf 131405666967755) (lf 131405666967755)) (node (lf 1639378441600868458) (lf 1044957720237375526) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 5570256915) (lf 3457359) (lf 108863999754296) (lf 5570256915)) (node (lf 33538930286643) (lf 8855364976076177129488) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995510293) (lf 1135026961187029044) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662547) (lf 882810542271004722) (lf 16443662547) (lf 16443662547))) (node (node (lf 84628054252200188107194376) (lf 3187075) (lf 7969840214434912895026) (lf 84628054252200188107194376)) (node (lf 138001260109979) (lf 1080969471201902616) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718556701) (lf 15033172052) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599027) (lf 1004421477716131914) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1543577607) (lf 2105569) (lf 7305577262904345001996) (lf 1543577607)) (node (lf 2214830097) (lf 1008913531129298998) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 1134992876326518812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986815079) (lf 1004411577950584844) (lf 7986815079) (lf 7986815079))) (node (node (lf 10537279629) (lf 3326251) (lf 8560262109091584475156) (lf 10537279629)) (node (lf 12550791339) (lf 6862945479326081286160) (lf 12550791339) (lf 12550791339)) (node (lf 62127843434513) (lf 8265069182209072152622) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211051) (lf 1004418177033715754) (lf 7584211051) (lf 7584211051))) (node (node (lf 46731190509587) (lf 3424599) (lf 127555966140476) (lf 46731190509587)) (node (lf 31339772698647) (lf 819740897712504856) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 7896134305132256542774) (lf 135804250415303) (lf 135804250415303)) (node (lf 112434676543674628493180980) (lf 1004421476508172344) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12550627467) (lf 85766403489816) (lf 9002956965054864048184) (lf 12550627467)) (node (lf 68723839311901) (lf 138546787287064) (lf 68723839311901) (lf 68723839311901)) (node (lf 1826911) (lf 1135020364117213262) (lf 1826911) (lf 1826911)) (node (lf 68727329366109) (lf 990907373118521426) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13745036271623) (lf 3211529) (lf 134149814779916) (lf 13745036271623)) (node (lf 319523) (lf 688195) (lf 319523) (lf 319523)) (node (lf 14027415749) (lf 963862685005807656) (lf 14027415749) (lf 14027415749)) (node (lf 62129454243881) (lf 14966489108) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13892706443) (lf 3359035) (lf 120957419880486) (lf 13892706443)) (node (lf 1941645) (lf 981863889644191760) (lf 1941645) (lf 1941645)) (node (lf 50033618214931) (lf 963872580610506804) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974385) (lf 13289119814) (lf 1974385) (lf 1974385))) (node (node (lf 10000416900) (lf 3440993) (lf 127556637229126) (lf 10000416900)) (node (lf 35737953558581) (lf 1134999473395925016) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549287205854937112) (lf 1008908577555513402) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 16577781975) (lf 1099000917242314812) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127537679366701088780) (lf 123158389325848) (lf 9002983993249698086980) (lf 85837127537679366701088780)) (node (lf 516151) (lf 8264925057125391384604) (lf 516151) (lf 516151)) (node (lf 123709890961617) (lf 8855446079352376918102) (lf 123709890961617) (lf 123709890961617)) (node (lf 141304224719037) (lf 6124949611188743929864) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1138821) (lf 2105595) (lf 103363220307976) (lf 1138821)) (node (lf 8117414155484147122316) (lf 13087604776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 7896044218846057807900) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 1004406080123928584) (lf 1990885) (lf 1990885))) (node (node (lf 1812045835) (lf 3326229) (lf 127553281785876) (lf 1812045835)) (node (lf 127005875314855) (lf 1008923977362178134) (lf 127005875314855) (lf 127005875314855)) (node (lf 1062970472298791108) (lf 963862685006069800) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16846266603) (lf 1062930883168428052) (lf 16846266603) (lf 16846266603))) (node (node (lf 7674566190327676371080) (lf 3211591) (lf 101167015591986) (lf 7674566190327676371080)) (node (lf 92484965266054652776169490) (lf 8265006115321614434320) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327672045651) (lf 963883575726948404) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153054011597586640) (lf 15570821224) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 18143619751945) (lf 3375473) (lf 120960775323736) (lf 18143619751945)) (node (lf 33539064422427) (lf 138546787024920) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956933029609626) (lf 8265123235300205346880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153056760913526968) (lf 936857580520210502) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 9463472261) (lf 2105473) (lf 8707745983091911983112) (lf 9463472261)) (node (lf 1269911) (lf 5637693492) (lf 1269911) (lf 1269911)) (node (lf 56630687883271) (lf 123155772080156) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906709733) (lf 1004393985764278284) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887580933094851559428) (lf 3490079) (lf 8117414150532183326740) (lf 9887580933094851559428)) (node (lf 15637749927) (lf 702640710196887568) (lf 15637749927) (lf 15637749927)) (node (lf 131405666967695) (lf 102266258800686) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484331) (lf 11409285162) (lf 16980484331) (lf 16980484331))) (node (node (lf 12013707411) (lf 3211601) (lf 118759604551736) (lf 12013707411)) (node (lf 64325524299827) (lf 1080943082922999824) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726248130400632852) (lf 7084387493895012302902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315731) (lf 1044940128856637490) (lf 16846315731) (lf 16846315731))) (node (node (lf 3959660571) (lf 3416479) (lf 8117414170323392626744) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 14362001432) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492372788973043740) (lf 123159664394326) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16846315739) (lf 1062960569982378058) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 4765048839) (lf 17248821441) (lf 8560036924712169029644) (lf 4765048839)) (node (lf 4362346521) (lf 107214866645050) (lf 4362346521) (lf 4362346521)) (node (lf 12175256455500754599946) (lf 8855446047466539712540) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 6912794663) (lf 972854491702034444) (lf 6912794663) (lf 6912794663))) (node (node (lf 1286285) (lf 3522863) (lf 8707908119275567382548) (lf 1286285)) (node (lf 15772115115) (lf 783705503489703952) (lf 15772115115) (lf 15772115115)) (node (lf 1513271053890756624) (lf 837769590141796404) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7449927727) (lf 1099000916034355242) (lf 7449927727) (lf 7449927727))) (node (node (lf 46732801155093) (lf 3277145) (lf 111063828348996) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 927827290380009496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 105565599039546) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138554908754148) (lf 882810542942093372) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1286173) (lf 107214597963800) (lf 7969876248729490063420) (lf 1286173)) (node (lf 139101174472891) (lf 1080987063388209176) (lf 139101174472891) (lf 139101174472891)) (node (lf 778319) (lf 8265123242996786741326) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419804) (lf 990910671653404760) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 22541129293829) (lf 3326217) (lf 8560117989505461846028) (lf 22541129293829)) (node (lf 1876137) (lf 15033983072) (lf 1876137) (lf 1876137)) (node (lf 14832722117) (lf 6863008542915004121128) (lf 14832722117) (lf 14832722117)) (node (lf 1621353597059760168) (lf 1004406080929234964) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 7600842263877932630150) (lf 3522875) (lf 6936804525309719674918) (lf 7600842263877932630150)) (node (lf 61026049810471) (lf 6863008529720864587792) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020455122562727954) (lf 1135009369000722484) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926084186193) (lf 13556768842) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1677910035) (lf 3539297) (lf 115462277578826) (lf 1677910035)) (node (lf 35737953558553) (lf 11677319192) (lf 35737953558553) (lf 35737953558553)) (node (lf 1794139) (lf 9298167921729048674362) (lf 1794139) (lf 1794139)) (node (lf 16577896665) (lf 1004413780731969604) (lf 16577896665) (lf 16577896665))) (node (node (lf 85837127663781805736230924) (lf 85766403686428) (lf 9003074065242245660740) (lf 85837127663781805736230924)) (node (lf 1564855) (lf 837755296490618908) (lf 1564855) (lf 1564855)) (node (lf 141302345441489) (lf 9298240000213807661152) (lf 141302345441489) (lf 141302345441489)) (node (lf 139104664395965) (lf 8117197971152999383048) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1204359) (lf 2105535) (lf 115457848393736) (lf 1204359)) (node (lf 778273) (lf 878304193596047406) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 105563585773596) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 909801897895477256) (lf 1892547) (lf 1892547))) (node (node (lf 5033517067) (lf 3473689) (lf 6936777493816350752788) (lf 5033517067)) (node (lf 1035927981531660455) (lf 1135030264486920288) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1062970472298741900) (lf 8265105207707556298792) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16846250187) (lf 1004400584578973734) (lf 16846250187) (lf 16846250187))) (node (node (lf 936836693155217544) (lf 3342663) (lf 114361155321906) (lf 936836693155217544)) (node (lf 133603213631667) (lf 9664364560) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158293) (lf 117653516222516) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896979) (lf 15839256684) (lf 7986896979) (lf 7986896979))) (node (node (lf 48932092846101) (lf 3539313) (lf 127558113624156) (lf 48932092846101)) (node (lf 94905178124558541550665754) (lf 864793387331960856) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057755) (lf 13825114190) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153055660596461752) (lf 990900776048754758) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 10000375941) (lf 8657969249) (lf 8117513223126915891208) (lf 10000375941)) (node (lf 1237135) (lf 138546787024931) (lf 1237135) (lf 1237135)) (node (lf 12027736550504384708614) (lf 7896134290838605381660) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443613413) (lf 9396019212) (lf 16443613413) (lf 16443613413))) (node (node (lf 1206980094170578948) (lf 3227943) (lf 8117450179329202356244) (lf 1206980094170578948)) (node (lf 12416524425) (lf 85771570872336) (lf 12416524425) (lf 12416524425)) (node (lf 8781650092566125297862) (lf 7896071250339426730030) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980517101) (lf 1004406082405629994) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013756563) (lf 3227987) (lf 134152767569976) (lf 12013756563)) (node (lf 64325255864341) (lf 8855419019271705673744) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 864791189650931766) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007157) (lf 1004406083345154104) (lf 2007157) (lf 2007157))) (node (node (lf 6107127819) (lf 3383707) (lf 7748515317645549535288) (lf 6107127819)) (node (lf 35738222026805) (lf 16912449560) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980353243) (lf 131956025983066) (lf 16980353243) (lf 16980353243)) (node (lf 16846119099) (lf 972891875097378896) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 107761535320076) (lf 13355786375)) (node (lf 6510092321) (lf 1135014320964337722) (lf 6510092321) (lf 6510092321)) (node (lf 14698537163) (lf 95668786282536) (lf 14698537163) (lf 14698537163)) (node (lf 15638257831) (lf 1044912086343999500) (lf 15638257831) (lf 15638257831))) (node (node (lf 3154255887) (lf 3375413) (lf 101166210285606) (lf 3154255887)) (node (lf 1548459) (lf 8855220860888101011472) (lf 1548459) (lf 1548459)) (node (lf 123709085573265) (lf 963870381587218484) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194319) (lf 12819300408) (lf 16175194319) (lf 16175194319))) (node (node (lf 83418980732527781374738436) (lf 3539291) (lf 120959433146436) (lf 83418980732527781374738436)) (node (lf 135802102669479) (lf 1134992876326060056) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 8855301948771138011194) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 909830485197799484) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537051025421) (lf 286744) (lf 8117540273311982485564) (lf 33537051025421)) (node (lf 12953559197) (lf 7600815248872875294748) (lf 12953559197) (lf 12953559197)) (node (lf 1827023) (lf 1008923970718318676) (lf 1827023) (lf 1827023)) (node (lf 114852565098911132447113276) (lf 1099000919121363032) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9740061028098481635332) (lf 3293453) (lf 7969741118750436147220) (lf 9740061028098481635332)) (node (lf 30239724216359) (lf 16912449603) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832722061) (lf 9297978760649094119464) (lf 14832722061) (lf 14832722061)) (node (lf 15638257833) (lf 1004411578487455764) (lf 15638257833) (lf 15638257833))) (node (node (lf 18143082815497) (lf 3440961) (lf 8707908129171172032550) (lf 18143082815497)) (node (lf 131403384971431) (lf 8264961079325340647440) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092909203) (lf 981890277923356724) (lf 133605092909203) (lf 133605092909203)) (node (lf 13577380161132323242064) (lf 14966980688) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3691175955) (lf 3309923) (lf 134153975529546) (lf 3691175955)) (node (lf 31339638497305) (lf 1080959575597105176) (lf 31339638497305) (lf 31339638497305)) (node (lf 104576584825608357357961242) (lf 119859653066816) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577667257) (lf 1004418178778546244) (lf 16577667257) (lf 16577667257))) (node (node (lf 121508719730843) (lf 10469531676) (lf 9003056058540317540434) (lf 121508719730843)) (node (lf 11806492703664705601592) (lf 85767544537116) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9445746397716005191840) (lf 860264503768612872) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9445872513899808129212) (lf 7305577260705321746440) (lf 9445872513899808129212) (lf 9445872513899808129212)))))) (node (node (node (node (node (lf 90117) (lf 1056879) (lf 6272640657369000624136) (lf 90117)) (node (lf 103914386137229) (lf 1008913529384468508) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151800) (lf 6863008536317934354460) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942181) (lf 1004393985495842824) (lf 942181) (lf 942181))) (node (node (lf 756683911430455428) (lf 3457297) (lf 107762072190996) (lf 756683911430455428)) (node (lf 88859811084653856798556166) (lf 1008919579315667022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906611409) (lf 864783493069537320) (lf 15906611409) (lf 15906611409)) (node (lf 1925227) (lf 945837291984273428) (lf 1925227) (lf 1925227))) (node (node (lf 10035389081661512712200) (lf 3178821) (lf 114360618450986) (lf 10035389081661512712200)) (node (lf 1071961176664227982) (lf 8264979093723850162192) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089990970752647314) (lf 688180) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 132507057856721) (lf 14497079384) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429642887) (lf 3342697) (lf 129756331606096) (lf 14429642887)) (node (lf 12953526455) (lf 426008) (lf 12953526455) (lf 12953526455)) (node (lf 138003407855819) (lf 7896134310629814681664) (lf 138003407855819) (lf 138003407855819)) (node (lf 16443580601) (lf 1044942878508122180) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1089541) (lf 2023663) (lf 134149546344456) (lf 1089541)) (node (lf 778263) (lf 1080959575597277230) (lf 778263) (lf 778263)) (node (lf 1459221259480481796) (lf 8265006121918684200988) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1876069) (lf 1004421473286946824) (lf 1876069) (lf 1876069))) (node (node (lf 11476885643) (lf 3473693) (lf 7748461254658811691028) (lf 11476885643)) (node (lf 31338833174537) (lf 864770297587499024) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465358) (lf 95663149187118) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930667) (lf 1004418176765280294) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5570207763) (lf 3293515) (lf 134152364916786) (lf 5570207763)) (node (lf 133053122240658) (lf 138548129792016) (lf 133053122240658) (lf 133053122240658)) (node (lf 48933972254741) (lf 1008923970718318644) (lf 48933972254741) (lf 48933972254741)) (node (lf 111830139851395719213236274) (lf 16375513183) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 84628054252200188107210772) (lf 3342709) (lf 134156257230956) (lf 84628054252200188107210772)) (node (lf 138001394393259) (lf 12885426200) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057749) (lf 138552290541646) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615675) (lf 945866978798223434) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1613957) (lf 17249050849) (lf 8707908112678497615880) (lf 1613957)) (node (lf 8191210140627507527822) (lf 927848737836482614) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 963883583311200390) (lf 981870486714220572) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876165) (lf 882810539720867852) (lf 1876165) (lf 1876165))) (node (node (lf 86321394720901) (lf 3195179) (lf 8117513229723985657876) (lf 86321394720901)) (node (lf 1400875) (lf 9297861653864642740240) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 119858445107246) (lf 1712209) (lf 1712209)) (node (lf 1941733) (lf 1004413778987139114) (lf 1941733) (lf 1941733))) (node (node (lf 15944596496403) (lf 3424597) (lf 115461338054716) (lf 15944596496403)) (node (lf 1499191) (lf 756690501989793816) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 123157516910646) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936101522781798452) (lf 1004417078461595704) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14698127515) (lf 79168327147536) (lf 8117477220718175928376) (lf 14698127515)) (node (lf 68723570860061) (lf 119852807913496) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218653) (lf 963883575726997582) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732019261) (lf 1099000918584492112) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 13356032135) (lf 3326211) (lf 120955675049996) (lf 13356032135)) (node (lf 15100813457) (lf 105558753960000) (lf 15100813457) (lf 15100813457)) (node (lf 15772246155) (lf 864783491727261736) (lf 15772246155) (lf 15772246155)) (node (lf 15503777959) (lf 1004396185324437524) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745239183) (lf 3178809) (lf 114360350015526) (lf 11745239183)) (node (lf 15906201741) (lf 927820693310439440) (lf 15906201741) (lf 15906201741)) (node (lf 1080987069898670224) (lf 864793387331960884) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040911023) (lf 13154902084) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771907383428) (lf 3318163) (lf 114362497499206) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 92364614205464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054346977364) (lf 927843783457488954) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2023607) (lf 990895278490615868) (lf 2023607) (lf 2023607))) (node (node (lf 51131384569877) (lf 113262784528408) (lf 8560235113882099269700) (lf 51131384569877)) (node (lf 1564735) (lf 7084333436405832597532) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095537184) (lf 1135030259721961556) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139105067049149) (lf 1062977062656868447) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 155659) (lf 1007711) (lf 8560054936911655288840) (lf 155659)) (node (lf 8117288054694580748428) (lf 92363473453096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1597507) (lf 7084387479601361141788) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 14966390792) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92368641532036) (lf 3195157) (lf 115458653700116) (lf 92368641532036)) (node (lf 96218610196615) (lf 123158389325908) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832672909) (lf 123156577386536) (lf 14832672909) (lf 14832672909)) (node (lf 8255266891) (lf 990873288258060308) (lf 8255266891) (lf 8255266891))) (node (node (lf 114909770817677) (lf 3293509) (lf 134151828045866) (lf 114909770817677)) (node (lf 63225878454323) (lf 864770298930003984) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327403610195) (lf 16107044916) (lf 64327403610195) (lf 64327403610195)) (node (lf 1085498367919587536) (lf 14764728412) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 48929945346069) (lf 3309933) (lf 127557442535506) (lf 48929945346069)) (node (lf 1531963) (lf 119852807651352) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 1080969471202066496) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248755897) (lf 1098986074036666436) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 1409392645) (lf 1958079) (lf 7748515291257270468616) (lf 1409392645)) (node (lf 1319055) (lf 548916) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 10469670940) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 1099000913752653832) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 3408159) (lf 7453331363877431509012) (lf 1155085)) (node (lf 1333122668064743462) (lf 1008885487810838544) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 114912858300559) (lf 1135002771930906670) (lf 114912858300559) (lf 114912858300559)) (node (lf 1639378441399517284) (lf 1062940778773078054) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5570453523) (lf 3490127) (lf 111063023042616) (lf 5570453523)) (node (lf 31339638579221) (lf 9298086833846011674640) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672045589) (lf 1080987063388209204) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662515) (lf 1004411580500721714) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 3219847) (lf 9002857882564526833714) (lf 1269787)) (node (lf 138001260044443) (lf 1135012667535654936) (lf 138001260044443) (lf 138001260044443)) (node (lf 12839492374438441861204) (lf 16107044948) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599019) (lf 990902975072010314) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2617319431) (lf 2105537) (lf 91268860657676) (lf 2617319431)) (node (lf 4362346525) (lf 1135014320695902262) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 8265105201110486532124) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 909804096918732812) (lf 7047274567) (lf 7047274567))) (node (node (lf 1187981) (lf 3359023) (lf 8707836061681529323540) (lf 1187981)) (node (lf 11745452171) (lf 92368640737296) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192721) (lf 1008901980485746734) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211047) (lf 1004423674591936554) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944596496389) (lf 3178841) (lf 129754989428796) (lf 15944596496389)) (node (lf 65424767508519) (lf 837755296490422296) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441649815) (lf 963870381587464246) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724936101521842143284) (lf 1044940129259290680) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 14698111115) (lf 3489947672) (lf 9003002001051137835064) (lf 14698111115)) (node (lf 68723570810909) (lf 1008923970718318616) (lf 68723570810909) (lf 68723570810909)) (node (lf 794719) (lf 8043744299713359953998) (lf 794719) (lf 794719)) (node (lf 68727329366077) (lf 1004423677276291154) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 22541129293831) (lf 3227913) (lf 6936804511016068513804) (lf 22541129293831)) (node (lf 352291) (lf 1597524) (lf 352291) (lf 352291)) (node (lf 14832771275) (lf 981877083783725096) (lf 14832771275) (lf 14832771275)) (node (lf 62129454227497) (lf 828743701672427540) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11745222791) (lf 3391803) (lf 127554489745446) (lf 11745222791)) (node (lf 15906349197) (lf 1008885487811067920) (lf 15906349197) (lf 15906349197)) (node (lf 102158438020456222141603906) (lf 981886979388424244) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129856946281) (lf 13288333382) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 85771907383428) (lf 3473761) (lf 129755660517446) (lf 85771907383428)) (node (lf 31339772813353) (lf 95661001654296) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549291054346960920) (lf 1135009369000935482) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 16577781943) (lf 891820484734795844) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280084) (lf 131954482479128) (lf 9003002007648207601732) (lf 85837127663781805736280084)) (node (lf 516143) (lf 8855220867485170778140) (lf 516143) (lf 516143)) (node (lf 123709890961569) (lf 9298167937122211463254) (lf 123709890961569) (lf 123709890961569)) (node (lf 141304224522429) (lf 76974940848136) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 1204357) (lf 2105591) (lf 107761266884616) (lf 1204357)) (node (lf 8117414157133615890572) (lf 92364614205475) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 680003) (lf 8264979100320919928860) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 882780300131205128) (lf 1876163) (lf 1876163))) (node (node (lf 2885787659) (lf 3375385) (lf 129752305074196) (lf 2885787659)) (node (lf 100617059360903) (lf 1008926176385433690) (lf 100617059360903) (lf 100617059360903)) (node (lf 990906280788394124) (lf 981877083783987240) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 15906726091) (lf 1099000914557960212) (lf 15906726091) (lf 15906726091))) (node (node (lf 936828446616682632) (lf 3227975) (lf 103366038880306) (lf 936828446616682632)) (node (lf 92487031301390908245950482) (lf 8855301925681393827856) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995624981) (lf 981897974504865844) (lf 51132995624981) (lf 51132995624981)) (node (lf 1990771) (lf 15570108511) (lf 1990771) (lf 1990771))) (node (node (lf 31338296188949) (lf 3457393) (lf 127557845188696) (lf 31338296188949)) (node (lf 67624059232299) (lf 12214255640) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224371956382669815962) (lf 9298140903429819285568) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153056760913395896) (lf 945864779774967878) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 10000343173) (lf 8658067569) (lf 9002893888271801679880) (lf 10000343173)) (node (lf 1269903) (lf 13086916660) (lf 1269903) (lf 1269903)) (node (lf 12027736550504854511682) (lf 131951865233436) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443580645) (lf 860280996711710732) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887580933094851559428) (lf 3522847) (lf 9002857866071852417044) (lf 9887580933094851559428)) (node (lf 101716168335497) (lf 6715317483540607893520) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532717255) (lf 105564793733166) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484331) (lf 14966669354) (lf 16980484331) (lf 16980484331))) (node (node (lf 14161191059) (lf 3244369) (lf 120958627840056) (lf 14161191059)) (node (lf 64324987412501) (lf 1134986279256752144) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726246480931749908) (lf 837769591886659638) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16846315699) (lf 1062972119552196658) (lf 16846315699) (lf 16846315699))) (node (node (lf 6107144219) (lf 3506557) (lf 8560136028093227171896) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 14630469656) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305051) (lf 131955757547606) (lf 15101305051) (lf 15101305051)) (node (lf 16846315707) (lf 1062972121162809418) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9597689991) (lf 3162371) (lf 97865930522636) (lf 9597689991)) (node (lf 6509830169) (lf 981891933633462330) (lf 6509830169) (lf 6509830169)) (node (lf 12175328513094792527882) (lf 9298167905236374257692) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040927463) (lf 1004421473555382284) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 3162419) (lf 93469628776486) (lf 1171471)) (node (lf 15771984011) (lf 7084333429808762830864) (lf 15771984011) (lf 15771984011)) (node (lf 15101206735) (lf 864791188308672564) (lf 15101206735) (lf 15101206735)) (node (lf 7449731119) (lf 11945893938) (lf 7449731119) (lf 7449731119))) (node (node (lf 46731190509573) (lf 3359067) (lf 114362363281476) (lf 46731190509573)) (node (lf 101717107957927) (lf 85767544340504) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 864793388674187322) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 882808887433527356) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 107214866432024) (lf 8117450201319434911804) (lf 15944730714125)) (node (lf 12685107357) (lf 1135030259721961496) (lf 12685107357) (lf 12685107357)) (node (lf 1843423) (lf 9298140911126400680014) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672658419772) (lf 1004423677678944344) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 22541666230281) (lf 3178765) (lf 8707691942095406694412) (lf 22541666230281)) (node (lf 1876101) (lf 16107044899) (lf 1876101) (lf 1876101)) (node (lf 15906463941) (lf 100066832859176) (lf 15906463941) (lf 15906463941)) (node (lf 1621357445551800360) (lf 882786897200971796) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 1187857) (lf 3350935) (lf 7305739406784581795878) (lf 1187857)) (node (lf 11142328850567594852366) (lf 7084369458605781860368) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020456222074355730) (lf 12885426228) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111225898279995991999184976) (lf 14966931530) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1677910023) (lf 3162467) (lf 118760812511306) (lf 1677910023)) (node (lf 31339772715033) (lf 927837185984806936) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398278219) (lf 113262583201856) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577896633) (lf 936856481008582724) (lf 16577896633) (lf 16577896633))) (node (node (lf 86322065875085) (lf 107212853116956) (lf 8117540285406610391122) (lf 86322065875085)) (node (lf 1564847) (lf 864776894657495068) (lf 1564847) (lf 1564847)) (node (lf 123709622460577) (lf 105013293342740) (lf 123709622460577) (lf 123709622460577)) (node (lf 9445872513900345131228) (lf 8559919828922833928200) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1597575) (lf 2056439) (lf 118756383326216) (lf 1597575)) (node (lf 221207) (lf 11677319203) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 7600923335263932383260) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1004413776705437704) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3490073) (lf 7231925398996240449556) (lf 11476770955)) (node (lf 1035923583082487942) (lf 1135039060579942512) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1695823) (lf 819750793317351470) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 1004403883113906214) (lf 16846250155) (lf 16846250155))) (node (node (lf 1204243) (lf 3162443) (lf 115460666966066) (lf 1204243)) (node (lf 133602945163411) (lf 117657408552976) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133264076869) (lf 119852807913524) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986896947) (lf 15838576735) (lf 7986896947) (lf 7986896947))) (node (node (lf 31338296188937) (lf 3539315) (lf 129757136912476) (lf 31338296188937)) (node (lf 94905178124558541550600218) (lf 12482723864) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555816989) (lf 117661569302606) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056315) (lf 1004423676470984774) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1155205) (lf 8657969217) (lf 9002956938666584981512) (lf 1155205)) (node (lf 1564823) (lf 138546787147828) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768159698950) (lf 8043708243428550230044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 14966423564) (lf 15906676933) (lf 15906676933))) (node (node (lf 1206980094371930116) (lf 3309863) (lf 9002893894868871446548) (lf 1206980094371930116)) (node (lf 15637881001) (lf 7600761199080276983824) (lf 15637881001) (lf 15637881001)) (node (lf 8191291231262545068174) (lf 8043645202929371578414) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980517101) (lf 882810541734133802) (lf 16980517101) (lf 16980517101))) (node (node (lf 14161240211) (lf 3277139) (lf 107764756545596) (lf 14161240211)) (node (lf 64325524299797) (lf 9298140877041540218896) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426781003847) (lf 7896071254737473241142) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329415221) (lf 882810542673657912) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 6107389979) (lf 3506559) (lf 8117450199120411656248) (lf 6107389979)) (node (lf 35738222026781) (lf 113255335444504) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832853149) (lf 138553095848026) (lf 14832853149) (lf 14832853149)) (node (lf 9298289549712696230074) (lf 1004421478118785104) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 11208351879) (lf 3227907) (lf 108861046964236) (lf 11208351879)) (node (lf 10805813393) (lf 12885426211) (lf 10805813393) (lf 10805813393)) (node (lf 15772278987) (lf 7600842277067709333544) (lf 15772278987) (lf 15772278987)) (node (lf 16040911047) (lf 1062926485121916940) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301739535) (lf 3424565) (lf 103365233573926) (lf 5301739535)) (node (lf 1400973) (lf 819734300642934800) (lf 1400973) (lf 1400973)) (node (lf 16175079633) (lf 981884780365135924) (lf 16175079633) (lf 16175079633)) (node (lf 16175194287) (lf 14966784056) (lf 16175194287) (lf 16175194287))) (node (node (lf 83418980840616371656237074) (lf 3178845) (lf 127556503011396) (lf 83418980840616371656237074)) (node (lf 100617327796375) (lf 783718697226534936) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 12482936890) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 936852082962071612) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888187405) (lf 548888) (lf 9002983988851651575868) (lf 18143888187405)) (node (lf 16980123837) (lf 756690504942682140) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 1135024762163740756) (lf 1843297) (lf 1843297)) (node (lf 114852675792886373586534460) (lf 1044956066809110620) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 9740061028098951421958) (lf 3326221) (lf 93468420816916) (lf 9740061028098951421958)) (node (lf 56628003282983) (lf 16913031292) (lf 56628003282983) (lf 56628003282983)) (node (lf 15906463885) (lf 102265856147496) (lf 15906463885) (lf 15906463885)) (node (lf 16175145189) (lf 909808494965243924) (lf 16175145189) (lf 16175145189))) (node (node (lf 44531361882121) (lf 3473729) (lf 97867943788586) (lf 44531361882121)) (node (lf 131403384938639) (lf 7084387473004291375120) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361344659) (lf 1008911876090232884) (lf 133605361344659) (lf 133605361344659)) (node (lf 13577380161132323209296) (lf 14094426194) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5838921751) (lf 3342691) (lf 115462680232016) (lf 5838921751)) (node (lf 35737953443865) (lf 1135002771930857496) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608357357895706) (lf 123158187999296) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17248985321) (lf 972885278027612228) (lf 17248985321) (lf 17248985321))) (node (node (lf 88521223348365) (lf 13087506460) (lf 9003002018643323879512) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 963856087936040988) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9445746397716005126304) (lf 630578720997998600) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 9335178535360133824700) (lf 7674512142180183867400) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 155653) (lf 1056863) (lf 91268592222216) (lf 155653)) (node (lf 121506572181645) (lf 1080971123422527516) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445602264933595545760) (lf 7084369465202851627036) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 876647) (lf 9127321608) (lf 876647) (lf 876647))) (node (node (lf 79174032212100) (lf 3490065) (lf 108861583835156) (lf 79174032212100)) (node (lf 88859811120682653817520134) (lf 1080977173353726030) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832771213) (lf 113260972589096) (lf 14832771213) (lf 14832771213)) (node (lf 7449976939) (lf 1004418175557320724) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059469) (lf 3195205) (lf 118758665027626) (lf 114908697059469)) (node (lf 1466419) (lf 8855274904083629555728) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 14362001460) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303419314385) (lf 14496292952) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14429905047) (lf 3178861) (lf 134154378182736) (lf 14429905047)) (node (lf 12416639145) (lf 113254932578328) (lf 12416639145) (lf 12416639145)) (node (lf 120410684874907) (lf 8265069192104676802624) (lf 120410684874907) (lf 120410684874907)) (node (lf 16443449529) (lf 1044942872669577284) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 872488965) (lf 2023647) (lf 7969795155348894924808) (lf 872488965)) (node (lf 86441664369572614215221262) (lf 107214597963828) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940565910645915652) (lf 8855301932278463594524) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315726437) (lf 990866690986729480) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624369291) (lf 3490077) (lf 8117396136133673811988) (lf 13624369291)) (node (lf 57728185999399) (lf 9663873040) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929432590) (lf 981880382318608430) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930661) (lf 1004421475300212774) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5570224147) (lf 3342667) (lf 103366441533496) (lf 5570224147)) (node (lf 133053390676114) (lf 927820693713305616) (lf 133053390676114) (lf 133053390676114)) (node (lf 64327403610133) (lf 1008926169741606964) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896691) (lf 16376389748) (lf 16577896691) (lf 16577896691))) (node (node (lf 84628054252196339615170568) (lf 3252619) (lf 6936804531906789441586) (lf 84628054252196339615170568)) (node (lf 102816351084699) (lf 105558753935384) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767837) (lf 14362001492) (lf 53332555767837) (lf 53332555767837)) (node (lf 8255332411) (lf 1004418179181199434) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1105927) (lf 17249050817) (lf 81373255860236) (lf 1105927)) (node (lf 1318945) (lf 107214598209590) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 1008892084881096732) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892455) (lf 882782499154460684) (lf 1892455) (lf 1892455))) (node (node (lf 9731940485) (lf 3244331) (lf 9002956945263654748180) (lf 9731940485)) (node (lf 10994736874783047434250) (lf 6420223621556246741008) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62128917192783) (lf 123156980039726) (lf 62128917192783) (lf 62128917192783)) (node (lf 2072813) (lf 936842187357421610) (lf 2072813) (lf 2072813))) (node (node (lf 29138736029715) (lf 3359063) (lf 118759872987196) (lf 29138736029715)) (node (lf 31339772796967) (lf 783712100156669976) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415315) (lf 131953610063926) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724936101522781667380) (lf 1004418177973239864) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 12550627475) (lf 13087408144) (lf 8707773031077955321912) (lf 12550627475)) (node (lf 35738221977629) (lf 123151745450008) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980353181) (lf 981897974504915022) (lf 16980353181) (lf 16980353181)) (node (lf 70926889558125) (lf 972892974609006674) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 127552744914956) (lf 7305658333200028598407)) (node (lf 15101075617) (lf 13826023502) (lf 15101075617) (lf 15101075617)) (node (lf 129207314800843) (lf 11274715176) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266164902) (lf 12819005460) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892722831) (lf 3277113) (lf 115459861659686) (lf 13892722831)) (node (lf 1548429) (lf 79170474770448) (lf 1548429) (lf 1548429)) (node (lf 1728595) (lf 12482723892) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 13154115652) (lf 16040714415) (lf 16040714415))) (node (node (lf 85771907383428) (lf 3375457) (lf 118760544075846) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 963862685005709336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438565912) (lf 8265069188806141919290) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16577880279) (lf 1044940129527726140) (lf 16577880279) (lf 16577880279))) (node (node (lf 51131384569869) (lf 117660831105048) (lf 9002956971651933814852) (lf 51131384569869)) (node (lf 532543) (lf 95667980976156) (lf 532543) (lf 532543)) (node (lf 106390194929471084095471648) (lf 8265123247394833252438) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 141304224719085) (lf 1099008064269221996) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 77978150488493595035746308) (lf 909407) (lf 97865662087176) (lf 77978150488493595035746308)) (node (lf 8117414157133615939732) (lf 11274616867) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 565315) (lf 102265050841116) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1004403881100640264) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3277077) (lf 118757188632596) (lf 1138699)) (node (lf 127005338443943) (lf 131954482479188) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906414733) (lf 131952670539816) (lf 15906414733) (lf 15906414733)) (node (lf 7181262891) (lf 1004423673115541524) (lf 7181262891) (lf 7181262891))) (node (node (lf 114909770817673) (lf 3342661) (lf 8707691958588081111082) (lf 114909770817673)) (node (lf 32439284424723) (lf 7896071233846752313360) (lf 32439284424723) (lf 32439284424723)) (node (lf 48933972369429) (lf 16912449588) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153054011731837136) (lf 14967079004) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 31337759301641) (lf 3342701) (lf 129756465823826) (lf 31337759301641)) (node (lf 33539064487979) (lf 123151745187864) (lf 33539064487979) (lf 33539064487979)) (node (lf 8191345281055680184474) (lf 1135012667535818816) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 15638143161) (lf 1099000917779185732) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 4630618117) (lf 1827007) (lf 7969876220142187741192) (lf 4630618117)) (node (lf 1564833) (lf 1597492) (lf 1564833) (lf 1564833)) (node (lf 56630687948871) (lf 117658213859356) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693637) (lf 666609717040283660) (lf 7315693637) (lf 7315693637))) (node (node (lf 15944059559947) (lf 3440927) (lf 7748479269057321205780) (lf 15944059559947)) (node (lf 12416524455) (lf 1080943082922508304) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967751) (lf 7084369475098456277038) (lf 131405666967751) (lf 131405666967751)) (node (lf 1639378441600868452) (lf 1099000915765919782) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10134659219) (lf 3539279) (lf 114361557975096) (lf 10134659219)) (node (lf 64325255864371) (lf 981863889644453904) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 1135030259721961524) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 1004413779524010034) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946378259) (lf 3375485) (lf 9002983983354093436978) (lf 1946378259)) (node (lf 7010609527555859234970) (lf 13825064984) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839366271999406669852) (lf 16912449620) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599003) (lf 1004423676739420234) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4764803079) (lf 17248952545) (lf 6789149493632830849036) (lf 4764803079)) (node (lf 6509830173) (lf 13087752250) (lf 6509830173) (lf 6509830173)) (node (lf 50033081278475) (lf 8265123215508996046876) (lf 50033081278475) (lf 50033081278475)) (node (lf 7047274535) (lf 945832893937762316) (lf 7047274535) (lf 7047274535))) (node (node (lf 10537246853) (lf 3440943) (lf 9002983966861419020308) (lf 10537246853)) (node (lf 15772016811) (lf 7600815242275805528080) (lf 15772016811) (lf 15772016811)) (node (lf 1513271053890756686) (lf 8855446057362144362542) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584211023) (lf 1044940128319766570) (lf 7584211023) (lf 7584211023))) (node (node (lf 29139004497941) (lf 3211609) (lf 134153036005436) (lf 29139004497941)) (node (lf 65424767508503) (lf 864776894657298456) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 1008906378532257846) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549875) (lf 1062972119954849848) (lf 16980549875) (lf 16980549875))) (node (node (lf 14698373275) (lf 4496719896) (lf 8707908139066776682552) (lf 14698373275)) (node (lf 12953559227) (lf 1008926169741606936) (lf 12953559227) (lf 12953559227)) (node (lf 778331) (lf 8265105228598277226574) (lf 778331) (lf 778331)) (node (lf 68727329235005) (lf 1062964968028889170) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 22541666164743) (lf 3260681) (lf 7969822179145682452492) (lf 22541666164743)) (node (lf 417827) (lf 14362894422) (lf 417827) (lf 417827)) (node (lf 15906513099) (lf 1008898681950601256) (lf 15906513099) (lf 15906513099)) (node (lf 1621357445551800420) (lf 1004403881905946644) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13892706439) (lf 3440955) (lf 129753513033766) (lf 13892706439)) (node (lf 129754989936780) (lf 1080943082922737680) (lf 129754989936780) (lf 129754989936780)) (node (lf 102157552558725185994768402) (lf 1008908577555300404) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926084186217) (lf 14966898758) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10470203524) (lf 3490145) (lf 134153707094086) (lf 10470203524)) (node (lf 31339772813337) (lf 837765192095219736) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272279) (lf 8265105217603160948794) (lf 15101272279) (lf 15101272279)) (node (lf 16577650871) (lf 1004411581708681284) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280076) (lf 138551552344088) (lf 8707908145663846449220) (lf 85837127663781805736280076)) (node (lf 1581247) (lf 9297942725255005323292) (lf 1581247) (lf 1581247)) (node (lf 141302345474257) (lf 8855446081551400173658) (lf 141302345474257) (lf 141302345474257)) (node (lf 139104664527069) (lf 6789032397843495747592) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1597573) (lf 2105583) (lf 111059801817096) (lf 1597573)) (node (lf 270363) (lf 92364614426664) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 8855274910680699322396) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 1004410478170505224) (lf 1925351) (lf 1925351))) (node (node (lf 5033271307) (lf 3408153) (lf 134150351650836) (lf 5033271307)) (node (lf 127005875364007) (lf 1135026965952036954) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062963874826322060) (lf 1008898681950863400) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040943819) (lf 12819152934) (lf 16040943819) (lf 16040943819))) (node (node (lf 936836693155233932) (lf 3260743) (lf 107764085456946) (lf 936836693155233932)) (node (lf 92487031319405306755432466) (lf 9298023783451228373008) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135158341) (lf 1008919572671742004) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 15571083368) (lf 7852679251) (lf 7852679251))) (node (node (lf 31337759285257) (lf 3482023) (lf 129756868477016) (lf 31337759285257)) (node (lf 67623924949035) (lf 100061195714584) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810525) (lf 9298167925027583557696) (lf 1810525) (lf 1810525)) (node (lf 1108019664322756792) (lf 1004418178912763974) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1122437) (lf 8658067553) (lf 7969885227341442498568) (lf 1122437)) (node (lf 1564827) (lf 123158389325876) (lf 1564827) (lf 1564827)) (node (lf 12027664488512300269574) (lf 138548935098396) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638241477) (lf 9395757068) (lf 15638241477) (lf 15638241477))) (node (node (lf 1206973497100812292) (lf 3162407) (lf 7748515297854340235284) (lf 1206973497100812292)) (node (lf 128105521160359) (lf 6862891436130552741904) (lf 128105521160359) (lf 128105521160359)) (node (lf 113813078204559) (lf 7600923345159537033262) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941739) (lf 1004403883382341674) (lf 1941739) (lf 1941739))) (node (node (lf 12013723795) (lf 3162451) (lf 127555697705016) (lf 12013723795)) (node (lf 33538930286613) (lf 8855401004873196158992) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726248130400518164) (lf 8264979114614571089974) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16309182643) (lf 1099000916571226162) (lf 16309182643) (lf 16309182643))) (node (node (lf 3959644179) (lf 3539325) (lf 8707709980683172020280) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 15033171992) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218715) (lf 138552827412566) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250203) (lf 945870277333106768) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 101164465455116) (lf 10134560903)) (node (lf 4362346513) (lf 1008913531397734458) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519691862294538) (lf 783718697629237288) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577798375) (lf 990868890211549196) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140973579) (lf 3227955) (lf 8560054953404329705510) (lf 1140973579)) (node (lf 102816082649227) (lf 95667175669776) (lf 102816082649227) (lf 102816082649227)) (node (lf 16174948559) (lf 12214255668) (lf 16174948559) (lf 16174948559)) (node (lf 16175194347) (lf 12819251250) (lf 16175194347) (lf 16175194347))) (node (node (lf 46732801187861) (lf 3391835) (lf 115461874925636) (lf 46732801187861)) (node (lf 101717107957911) (lf 1008892084880637976) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 7896071256936496496698) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986896983) (lf 1004410481660166204) (lf 7986896983) (lf 7986896983))) (node (node (lf 33537051025429) (lf 105557411520536) (lf 9002893916859104002108) (lf 33537051025429)) (node (lf 16980091067) (lf 756690502795198492) (lf 16980091067) (lf 16980091067)) (node (lf 1827035) (lf 9298167932724164952142) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658288700) (lf 1044953867785855064) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9739988966106397196292) (lf 3195149) (lf 9002956940865608237068) (lf 9739988966106397196292)) (node (lf 15302197380) (lf 16107724912) (lf 15302197380) (lf 15302197380)) (node (lf 13624713357) (lf 819747496795750440) (lf 13624713357) (lf 13624713357)) (node (lf 1621357445551783976) (lf 1004410478975811604) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 9346855575561) (lf 3375425) (lf 7969840207837843128358) (lf 9346855575561)) (node (lf 11142328850567594819598) (lf 100065222246416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605361377491) (lf 105558753935412) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132323242088) (lf 13959299135) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3691192343) (lf 3195235) (lf 127556905664586) (lf 3691192343)) (node (lf 35737953542185) (lf 95663149137944) (lf 35737953542185) (lf 35737953542185)) (node (lf 51133398212635) (lf 12885590080) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577798361) (lf 1004417079266902084) (lf 16577798361) (lf 16577798361))) (node (node (lf 103914386186389) (lf 878304192388087836) (lf 9002984000946279481426) (lf 103914386186389)) (node (lf 1581121) (lf 10469408796) (lf 1581121) (lf 1581121)) (node (lf 9445746397716005191888) (lf 1564767) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445872513900345131196) (lf 81372987424776) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1204363) (lf 2056431) (lf 120955406614536) (lf 1204363)) (node (lf 221199) (lf 11677491246) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 864776895999770652) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1004417075240370184) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3522841) (lf 7969795161945964691476) (lf 13624254603)) (node (lf 1035927981128999046) (lf 702640708586242064) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 44535523139655) (lf 837765192095268910) (lf 44535523139655) (lf 44535523139655)) (node (lf 15772246187) (lf 882796792805621798) (lf 15772246187) (lf 15772246187))) (node (node (lf 1543675923) (lf 3195211) (lf 118759201898546) (lf 1543675923)) (node (lf 133603213598867) (lf 119856431841296) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672078421) (lf 123151745450036) (lf 64327672078421) (lf 64327672078421)) (node (lf 8255332435) (lf 15839518828) (lf 8255332435) (lf 8255332435))) (node (node (lf 48932092846089) (lf 3178869) (lf 134155183489116) (lf 48932092846089)) (node (lf 103916399648939) (lf 927843783054671896) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605909) (lf 119860592590926) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615731) (lf 1062958370959122502) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 13221601413) (lf 8657838145) (lf 8707836055084459556872) (lf 13221601413)) (node (lf 1826967) (lf 138551552344116) (lf 1826967) (lf 1826967)) (node (lf 127008023109831) (lf 8265069172313467502620) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941733) (lf 860288693293219852) (lf 1941733) (lf 1941733))) (node (node (lf 9731940491) (lf 3326247) (lf 7969885233938512265236) (lf 9731940491)) (node (lf 15637749897) (lf 702640712344371216) (lf 15637749897) (lf 15637749897)) (node (lf 8781650092566125297806) (lf 8855301942174068244526) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974509) (lf 882798991828877354) (lf 1974509) (lf 1974509))) (node (node (lf 14161436819) (lf 3342675) (lf 108864268189756) (lf 14161436819)) (node (lf 11363716799950966136882) (lf 8855446040869469945872) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 47834326425623) (lf 113261912113206) (lf 47834326425623) (lf 47834326425623)) (node (lf 64329148440629) (lf 1004410481391730744) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10537361555) (lf 3539327) (lf 8707746009480191049784) (lf 10537361555)) (node (lf 68723839311931) (lf 963883575726948376) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766813) (lf 131956428636256) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 990906273606893648) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 114358605185036) (lf 13355835527)) (node (lf 12953329821) (lf 12885450816) (lf 12953329821) (lf 12953329821)) (node (lf 13893197963) (lf 8264925063722461151272) (lf 13893197963) (lf 13893197963)) (node (lf 16040911015) (lf 1098983321835044876) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301985295) (lf 3359031) (lf 107763280150566) (lf 5301985295)) (node (lf 1941675) (lf 837748699420852240) (lf 1941675) (lf 1941675)) (node (lf 15101206673) (lf 1008906378532012084) (lf 15101206673) (lf 15101206673)) (node (lf 16040943823) (lf 12616982588) (lf 16040943823) (lf 16040943823))) (node (node (lf 83418980840614172431630340) (lf 3244381) (lf 129755526299716) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 92362466721816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603545) (lf 123157785346106) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023667) (lf 1004418178241675324) (lf 2023667) (lf 2023667))) (node (node (lf 33537319477269) (lf 1597464) (lf 9003002003250161090620) (lf 33537319477269)) (node (lf 139101174472861) (lf 8264898035527627112476) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332555800657) (lf 1008926169741606996) (lf 53332555800657) (lf 53332555800657)) (node (lf 139105067245805) (lf 1062970465587028060) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9740061028098951421956) (lf 3375377) (lf 97866467393556) (lf 9740061028098951421956)) (node (lf 56628540203047) (lf 113262784577614) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832771269) (lf 837761895305265192) (lf 14832771269) (lf 14832771269)) (node (lf 15638241449) (lf 1004413777510744084) (lf 15638241449) (lf 15638241449))) (node (node (lf 10035172900632860393480) (lf 3506497) (lf 101166478721066) (lf 10035172900632860393480)) (node (lf 855780147877691534) (lf 102264245534736) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1089990970954113218) (lf 1080969471201902644) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13577380161132188991568) (lf 14093639762) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 12282159251) (lf 3178857) (lf 118761215164496) (lf 12282159251)) (node (lf 11511056563710617616408) (lf 100059182432280) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 121510733439179) (lf 131954281152576) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248985305) (lf 1004421477313478724) (lf 17248985305) (lf 17248985305))) (node (node (lf 103914654638229) (lf 85767544397852) (lf 8707908156658962727000) (lf 103914654638229)) (node (lf 11806492703664705601568) (lf 1008892084880834588) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9445746397715736690848) (lf 1004379691844468744) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 9445872510601273245884) (lf 7748299118475156291592) (lf 9445872510601273245884) (lf 9445872510601273245884)))))) (node (node (node (node (node (lf 90119) (lf 1007735) (lf 8707610875103090622472) (lf 90119)) (node (lf 121508719730837) (lf 1135014318951071772) (lf 121508719730837) (lf 121508719730837)) (node (lf 1153027620231151776) (lf 100066027552796) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942183) (lf 12818907144) (lf 942183) (lf 942183))) (node (node (lf 92368171745412) (lf 3522833) (lf 111060607123476) (lf 92368171745412)) (node (lf 88859811120685952352403462) (lf 117660831105108) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906513037) (lf 11274977320) (lf 15906513037) (lf 15906513037)) (node (lf 7315742795) (lf 972858889748545556) (lf 7315742795) (lf 7315742795))) (node (node (lf 114908697059465) (lf 3227973) (lf 127554758180906) (lf 114908697059465)) (node (lf 32439284441139) (lf 105562780467216) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076883) (lf 14630469684) (lf 51133264076883) (lf 51133264076883)) (node (lf 9445818464107210014928) (lf 14967046232) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 963870385950048390) (lf 3195245) (lf 118761349382226) (lf 963870385950048390)) (node (lf 12953526441) (lf 5637570584) (lf 12953526441) (lf 12953526441)) (node (lf 138003407855771) (lf 981890277923520576) (lf 138003407855771) (lf 138003407855771)) (node (lf 17248887001) (lf 1062957277017636932) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1409359877) (lf 2023615) (lf 6936804508817045258248) (lf 1409359877)) (node (lf 1319067) (lf 107214866432052) (lf 1319067) (lf 1319067)) (node (lf 11953940565910645915652) (lf 9298023790048298139676) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852597349) (lf 990866691188293640) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3522845) (lf 9002839851673342902292) (lf 13624500363)) (node (lf 57727112241161) (lf 927820693310210064) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858300615) (lf 1008901980485484590) (lf 114912858300615) (lf 114912858300615)) (node (lf 1639371844329750628) (lf 1004423674323501094) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 3422773267) (lf 3359055) (lf 107764488110136) (lf 3422773267)) (node (lf 1089973376620322962) (lf 8265069165716397735952) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 64327672045637) (lf 1080983764853276724) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846332147) (lf 1004406082942500914) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054252200188107210760) (lf 3449251) (lf 9002839868166017318962) (lf 84628054252200188107210760)) (node (lf 138001260109995) (lf 1008911876090232856) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057693) (lf 14630469716) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255135803) (lf 972888576562495562) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1006706695) (lf 2105585) (lf 6789068428839538032652) (lf 1006706695)) (node (lf 2214830105) (lf 963877534855512118) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575395639430) (lf 1080949679992766492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 891789698409218060) (lf 7449944167) (lf 7449944167))) (node (node (lf 10537279629) (lf 3309867) (lf 8117540251321749930004) (lf 10537279629)) (node (lf 10994736881380117200906) (lf 756683905725431824) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750412305) (lf 138550143057966) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 945860936517435434) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465171) (lf 3408215) (lf 120958896275516) (lf 29139004465171)) (node (lf 65424767508531) (lf 85765396856856) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311441748119) (lf 138550679928886) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724904574675183108148) (lf 972882535221231672) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14698111123) (lf 85764256006168) (lf 8117513249515194957880) (lf 14698111123)) (node (lf 68723839311925) (lf 131948912214040) (lf 68723839311925) (lf 68723839311925)) (node (lf 1135030266232520860) (lf 1008919572671791182) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926889492573) (lf 1004421478253002834) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1122313) (lf 3178761) (lf 129751768203276) (lf 1122313)) (node (lf 1008911880453062800) (lf 688163) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8634058124478159274122) (lf 92364614303784) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908841) (lf 9932890132) (lf 1908841) (lf 1908841))) (node (node (lf 11745222795) (lf 3326265) (lf 118758396592166) (lf 11745222795)) (node (lf 1941693) (lf 963849490866274320) (lf 1941693) (lf 1941693)) (node (lf 50033618231379) (lf 102260219002932) (lf 50033618231379) (lf 50033618231379)) (node (lf 8855513644349823500462) (lf 14966882372) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10470203538) (lf 3408225) (lf 120959567364166) (lf 10470203538)) (node (lf 1515577) (lf 1008898681950502936) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565912) (lf 8855364999165921312826) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16577880247) (lf 1062952873400983612) (lf 16577880247) (lf 16577880247))) (node (node (lf 85835946946058649289785356) (lf 119859854393368) (lf 8117540277710028996676) (lf 85835946946058649289785356)) (node (lf 516155) (lf 783712102706954268) (lf 516155) (lf 516155)) (node (lf 106390194929471083827036192) (lf 9298140915524447191126) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 141304224719069) (lf 1099008066416705644) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1106053) (lf 115457138689183988937637950) (lf 101164197019656) (lf 1106053)) (node (lf 8117414157133615939724) (lf 11274838056) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581699) (lf 837755298235498524) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 860290892048072712) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3293461) (lf 120956211920916) (lf 1006739467)) (node (lf 100616656707719) (lf 138551552344148) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906611341) (lf 138549740404776) (lf 15906611341) (lf 15906611341)) (node (lf 16040960235) (lf 1044916484390510612) (lf 16040960235) (lf 16040960235))) (node (node (lf 720655664502898824) (lf 3162439) (lf 7453331375972059414570) (lf 720655664502898824)) (node (lf 63225878437907) (lf 8043645186436697161744) (lf 63225878437907) (lf 63225878437907)) (node (lf 51132995625029) (lf 113255335444532) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011731804368) (lf 15570108479) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 48929945346057) (lf 3285391) (lf 134154512400466) (lf 48929945346057)) (node (lf 67624059232307) (lf 131948911951896) (lf 67624059232307) (lf 67624059232307)) (node (lf 9224371956933029675162) (lf 8265105220901695832128) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153056760913527000) (lf 909835982755938374) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 4630683653) (lf 9445859000902036996286) (lf 8117450172732132589576) (lf 4630683653)) (node (lf 1826977) (lf 113262784528436) (lf 1826977) (lf 1826977)) (node (lf 47834057990151) (lf 119857237147676) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564549) (lf 747674510333100044) (lf 7852564549) (lf 7852564549))) (node (node (lf 15944059559941) (lf 3473695) (lf 7969840197942238478356) (lf 15944059559941)) (node (lf 11342766217) (lf 6198808649475800924176) (lf 11342766217) (lf 11342766217)) (node (lf 114912858267791) (lf 7084387489496965791790) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177963) (lf 12819185706) (lf 16175177963) (lf 16175177963))) (node (node (lf 10403094675) (lf 3178833) (lf 115461069619256) (lf 10403094675)) (node (lf 33538661834773) (lf 1008885487811330064) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762089264516544363790356) (lf 1135039055815114804) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 936846585403932722) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946378251) (lf 3391869) (lf 7231970454783723536440) (lf 1946378251)) (node (lf 9224227824150620029098) (lf 688152) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839492374438441861148) (lf 119861129461846) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980598971) (lf 1044946171204460618) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4764917767) (lf 17248952513) (lf 7969741114352389636108) (lf 4764917767)) (node (lf 2214797329) (lf 927848738104918074) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519692063694914) (lf 9298140883638609985564) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986798631) (lf 1004418175020449804) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155205) (lf 3506479) (lf 9003001981259928535060) (lf 1155205)) (node (lf 12550758539) (lf 8264898028930557345808) (lf 12550758539) (lf 12550758539)) (node (lf 1513262256791076880) (lf 9298167915131978907694) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7584210991) (lf 1062942977796333610) (lf 7584210991) (lf 7584210991))) (node (node (lf 46731190542357) (lf 3227993) (lf 108864805060676) (lf 46731190542357)) (node (lf 65424633258023) (lf 10469212184) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571270) (lf 8265105215404137693238) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549861) (lf 1099000916973879352) (lf 16980549861) (lf 16980549861))) (node (node (lf 8043618171440365453450) (lf 13086654488) (lf 9003074058645175894072) (lf 8043618171440365453450)) (node (lf 106115557187741) (lf 1135026961187029016) (lf 106115557187741) (lf 106115557187741)) (node (lf 778327) (lf 9298122896727891165262) (lf 778327) (lf 778327)) (node (lf 68726792364093) (lf 1099000918718709842) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13745036271621) (lf 3293449) (lf 8117396131735627300876) (lf 13745036271621)) (node (lf 1384581) (lf 14631329882) (lf 1384581) (lf 1384581)) (node (lf 14027415693) (lf 1134999473396023336) (lf 14027415693) (lf 14027415693)) (node (lf 13282160193960349040680) (lf 846758100181942292) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13892968591) (lf 3506491) (lf 134151559610406) (lf 13892968591)) (node (lf 1433647) (lf 1134986279256490000) (lf 1433647) (lf 1433647)) (node (lf 102158438002440724053245970) (lf 1080966172666970164) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722695761) (lf 13557555274) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1237015) (lf 3514795) (lf 114362765934666) (lf 1237015)) (node (lf 35737953558569) (lf 864786790262095896) (lf 35737953558569) (lf 35737953558569)) (node (lf 15034163414) (lf 8855446063959214129210) (lf 15034163414) (lf 15034163414)) (node (lf 16577896681) (lf 909834883244310596) (lf 16577896681) (lf 16577896681))) (node (node (lf 85837127663780156267462668) (lf 85765396914204) (lf 9003056050843736145988) (lf 85837127663780156267462668)) (node (lf 1564859) (lf 819740897712701468) (lf 1564859) (lf 1564859)) (node (lf 123709890896033) (lf 9298167939321234718810) (lf 123709890896033) (lf 123709890896033)) (node (lf 139104664527037) (lf 7305541231908302716936) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1138823) (lf 2105567) (lf 114358336749576) (lf 1138823)) (node (lf 270359) (lf 1135014319756378152) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 9297996768450533867548) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 1004411577682149384) (lf 1990887) (lf 1990887))) (node (node (lf 2885902347) (lf 3424537) (lf 6789203541226405904404) (lf 2885902347)) (node (lf 819750800968704134) (lf 1080987068958376032) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1062970471896088716) (lf 1134999473396285480) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040943787) (lf 14966636582) (lf 16040943787) (lf 16040943787))) (node (node (lf 936836693155233928) (lf 3293511) (lf 111062620389426) (lf 936836693155233928)) (node (lf 102816619585683) (lf 113259361976336) (lf 102816619585683) (lf 102816619585683)) (node (lf 46734814781461) (lf 1080977167783411764) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679219) (lf 15838576703) (lf 7852679219) (lf 7852679219))) (node (node (lf 48929945329673) (lf 3506545) (lf 134154915053656) (lf 48929945329673)) (node (lf 94905178124558541550665770) (lf 1008906378532012056) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555817045) (lf 9298239982621621616704) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153056760108089528) (lf 1004421477447696454) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 13221568645) (lf 8658067521) (lf 7969939270536971042824) (lf 13221568645)) (node (lf 1826971) (lf 131954482479156) (lf 1826971) (lf 1826971)) (node (lf 12027736546106338197510) (lf 927827290783072284) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908965) (lf 12818939916) (lf 1908965) (lf 1908965))) (node (node (lf 1206980094371930122) (lf 3211559) (lf 7969876226739257507860) (lf 1206980094371930122)) (node (lf 128104447402121) (lf 7084252365015470014480) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405532684431) (lf 864786791604420654) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177957) (lf 860290894329774122) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161207443) (lf 3195219) (lf 129754720993336) (lf 14161207443)) (node (lf 64325524332597) (lf 9298122862643030704144) (lf 64325524332597) (lf 64325524332597)) (node (lf 1761367) (lf 105565330604086) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 860290895269298232) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6107127827) (lf 3359103) (lf 9002857885863061717048) (lf 6107127827)) (node (lf 1548349) (lf 16107044888) (lf 1548349) (lf 1548349)) (node (lf 123709890977949) (lf 123159932829786) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846250171) (lf 1004418179583852624) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11208302727) (lf 3195139) (lf 103363488743436) (lf 11208302727)) (node (lf 6509830161) (lf 1080971125435793466) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385788735498) (lf 6715398561528040243240) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638257863) (lf 1044940126306500620) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140973575) (lf 3326259) (lf 97867675353126) (lf 1140973575)) (node (lf 1053944579064422538) (lf 7600842263873569800208) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14027448465) (lf 100061195714612) (lf 14027448465) (lf 14027448465)) (node (lf 16175194343) (lf 14966734898) (lf 16175194343) (lf 16175194343))) (node (node (lf 83417800140907063963435012) (lf 3490139) (lf 118760409858116) (lf 83417800140907063963435012)) (node (lf 101717107859607) (lf 1080949679992307736) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 8265006138411358617658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896951) (lf 1004411581171810364) (lf 7986896951) (lf 7986896951))) (node (node (lf 51129237069845) (lf 105557613084696) (lf 7969930291925018607676) (lf 51129237069845)) (node (lf 139100906021021) (lf 92369446043676) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827031) (lf 9298239990318203011150) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672121417788) (lf 1062968266563772504) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9740061023700435124228) (lf 3244301) (lf 91269397528596) (lf 9740061023700435124228)) (node (lf 1368103) (lf 16912449571) (lf 1368103) (lf 1368103)) (node (lf 15906611403) (lf 8264961092519480180776) (lf 15906611403) (lf 15906611403)) (node (lf 16175145191) (lf 891794096455729172) (lf 16175145191) (lf 16175145191))) (node (node (lf 44531361898509) (lf 3408193) (lf 7305793449980110340134) (lf 44531361898509)) (node (lf 96218744414351) (lf 819734302656217104) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953375891) (lf 963875879145439284) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577312605488510992464) (lf 13959422032) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5838675991) (lf 3228003) (lf 129755928952906) (lf 5838675991)) (node (lf 35737953542169) (lf 1008901980485435416) (lf 35737953542169) (lf 35737953542169)) (node (lf 67626072694811) (lf 117660629778496) (lf 67626072694811) (lf 67626072694811)) (node (lf 16577798329) (lf 945863680263340100) (lf 16577798329) (lf 16577798329))) (node (node (lf 121506572230805) (lf 10469269532) (lf 9003002015344788996178) (lf 121506572230805)) (node (lf 11806208975238779568160) (lf 927827290380206108) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8302034753247350751392) (lf 122607492390962) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 9445872513900345000124) (lf 7231790284410349322248) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1597587) (lf 2056415) (lf 127552476479496) (lf 1597587)) (node (lf 778267) (lf 13087653934) (lf 778267) (lf 778267)) (node (lf 1459221260487139394) (lf 7896071240443822080028) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1990851) (lf 1004418174752014344) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3375389) (lf 6936804515414115024916) (lf 11476787339)) (node (lf 1035927981531652230) (lf 783705503086870544) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 61028197556295) (lf 864786790262145070) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224444023324234301610) (lf 1004410480183771174) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1812111379) (lf 3244363) (lf 127555295051826) (lf 1812111379)) (node (lf 102266796662930) (lf 123154966773776) (lf 102266796662930) (lf 102266796662930)) (node (lf 51133264076821) (lf 131948912214068) (lf 51133264076821) (lf 51133264076821)) (node (lf 8255332403) (lf 16375513151) (lf 8255332403) (lf 8255332403))) (node (node (lf 84626873552489231146975240) (lf 3277173) (lf 129757942218856) (lf 84626873552489231146975240)) (node (lf 103916399648923) (lf 102260219002904) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398294557) (lf 123159127523406) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615723) (lf 1099000917913403462) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1220741) (lf 2105597) (lf 9002983960264349253640) (lf 1220741)) (node (lf 1564815) (lf 878304194132918326) (lf 1564815) (lf 1564815)) (node (lf 118211393151111) (lf 8855364982673246896156) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547845) (lf 1004403881369075724) (lf 16443547845) (lf 16443547845))) (node (node (lf 10537246859) (lf 3375401) (lf 7969903248337021779988) (lf 10537246859)) (node (lf 128105521160329) (lf 8264843985735028801552) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092566125265038) (lf 113261375242286) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484325) (lf 1004410480452206634) (lf 16980484325) (lf 16980484325))) (node (node (lf 7748434236364146507923) (lf 3375445) (lf 111063291478076) (lf 7748434236364146507923)) (node (lf 11363716799950764785684) (lf 9298167898639304491024) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 65426780905495) (lf 12214501430) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329169461) (lf 1004411580903374904) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10537361547) (lf 1597475) (lf 9002893914660080746552) (lf 10537361547)) (node (lf 33539064504349) (lf 1008919572671741976) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980386013) (lf 138553498501216) (lf 16980386013) (lf 16980386013)) (node (lf 68727732084845) (lf 1044949469739343952) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 11208417415) (lf 3293443) (lf 115458116829196) (lf 11208417415)) (node (lf 15100813469) (lf 13087801408) (lf 15100813469) (lf 15100813469)) (node (lf 15772377291) (lf 819747494782468136) (lf 15772377291) (lf 15772377291)) (node (lf 16577781959) (lf 1099000914021089292) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956875) (lf 3424567) (lf 108862791794726) (lf 9731956875)) (node (lf 12684976269) (lf 864770297587728400) (lf 12684976269) (lf 12684976269)) (node (lf 16174948497) (lf 1080963973643681844) (lf 16174948497) (lf 16174948497)) (node (lf 16040943791) (lf 12819333180) (lf 16040943791) (lf 16040943791))) (node (node (lf 83418980840616371454885892) (lf 3277149) (lf 134153572876356) (lf 83418980840616371454885892)) (node (lf 9076653869361651925158) (lf 837761893560287256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348761) (lf 131953878499386) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023655) (lf 972880879981101116) (lf 2023655) (lf 2023655))) (node (node (lf 33537050976269) (lf 113254932439064) (lf 7969939303522319876164) (lf 33537050976269)) (node (lf 16980091037) (lf 8855193845887406506012) (lf 16980091037) (lf 16980091037)) (node (lf 106390194929471084095537232) (lf 1135026961187029076) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 139105067245789) (lf 1099000919389798492) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 92918464454791) (lf 3408145) (lf 101165002326036) (lf 92918464454791)) (node (lf 88858040197222780681601030) (lf 963883583041880142) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15906513093) (lf 8264979106917989695528) (lf 15906513093) (lf 15906513093)) (node (lf 16175145129) (lf 936830092729516052) (lf 16175145129) (lf 16175145129))) (node (node (lf 10035389081661512728588) (lf 3522881) (lf 103365502009386) (lf 10035389081661512728588)) (node (lf 1071961176664260774) (lf 7600896307069098344464) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 981902380672499858) (lf 1135012667535654964) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507192107241) (lf 14966997074) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429642899) (lf 3211625) (lf 120960238452816) (lf 14429642899)) (node (lf 11511025036863824265240) (lf 102258474123288) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 138003542139091) (lf 138551351017536) (lf 138003542139091) (lf 138003542139091)) (node (lf 17248985273) (lf 990899676537126980) (lf 17248985273) (lf 17248985273))) (node (node (lf 121506840682645) (lf 85767544659996) (lf 9003074085033454960744) (lf 121506840682645)) (node (lf 11806492703664705568800) (lf 1080949679992504348) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 843877) (lf 666607518017028104) (lf 843877) (lf 843877)) (node (lf 1056891) (lf 7969660047360073564168) (lf 1056891) (lf 1056891)))))))
set_option maxRecDepth 524288 in
private def p39487 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15e22f3c7af075d10a62e585e6806f00dc214504fa0f243d40ef904ea6db1b5c36a8620a6d7172c12685a50bc54da685d91e90a1a47929b3d0cf23d6145c8fb53659026206c3f95363881a00bc0ae90410849140639a8500a6c3210435d87f4a6bf3a4c7e785171f194d768af90950a2e463a280c13d0a014d6e2e5883d0bc64adc1fe53598c32006c14e43b187de0ec24bdc03500ae020a464c6890126182c162897b11e623229abc1330a054d5600a801b01054d4e2ea85d709f94d46330865d105d0c4e1368312a69f143428b902ca69b106c0998500a6971ebc1d852ad90824ab29a4c84508094d1e20d8500a68b2e4c1b78ba2a687192c02693418ce201e499fc98110df258c437533d882e195c222533b8cb20a6299cc0d905e90d3e327871b069e182c142886512f50ece1f783b2a66f0fbc3d783b2a66b0704107533384b6031c08a430387e60c0a998c3ed04ba1002997d31d26494cb63148670a6570bfc994c6e30dbe1882993c5390ad110862068420a64b09ac04982c68813214420453238c521092990c2ad06c20a7a98fc4670952126298ed24d10e54c6e80780fb20a94c6683f900f032e44c298bc81b10221e5a98ac8330fa94c4e86e82a722b54c461f787270e560ed2922c4110d1a4914985530f805a109a986c3ef0e4e1cac1d7530b84d6026416344278c5a109a984c62d0d1210341358093005a0b1c46084269217258c48553078c86010c13a488f92c6223a982c40d03c249f49529041921a22464798890a07340e48208515205d4c0e981852b0a2640ea981d0390a324102980c6150c2e1eea90fc60f0c221eea465c663243d23160aa81ea91730fb442882650809220e42287f882f3132c12b88390b961b3c1f580d9071625944b589b9132a22a446589b71106264c97e82f501fe040437c86fb058619340258093004a1a2431282c7118e23144b189a510be25dc45c800d0c160a140bc8757044a203c0d5879b07654bfe4288265080d4bf636783eb01b20bca97dc845080d4be641b83faa5ef172c41c84cb0bc94bd61308406a5e710343168422a5e3024c94c493b8c5624ea977d2c9107e20ba976c4170bb2175c22445fd90a217f2975c7770f1220ba974c1970a4a0572469c099058904664d488d2822704641158112a5cf420c0cb9156a5cb00fc13a45fd8ba609942fe52e381ca0442970c13d0a090d461f48350a5bf00a4211807525bb21a448252b587ca4ad296dc02908454b6620b805d01de112296bc353243d0c6e010922506360d8296ac4f71b894b4e2eb9227004206f412152d191ea4b3e4dc88caa59b259c965c9b11141494e37d9253124d4b263d587a90c414b1e34a86e6a58b0fb4425838308114b0e1f68408a583098408c52bf836615ea95ec6cf0df512f62ec80ef09794aee0718112a573172c12c92b50bca4ade47e896d92de25b295ac25907fd4ace01c925f00414ac63d381bb07314abe1f787b7255b1b5441752ab8baa0fbc3dc882ea5531cd409e8322a54f038c109c261021d0846108822704254a4e30592930d554a96199852d0242057a951c65100a210e2950c0a30c32185416b81c5004121a64d58868a53f1b6c38647998f5e20ba3cac79910261e5294ec03f02d54a6e3e486aaa533009407d80b4a52f215448152958c164a4e4c289a912e54a460798084a51f1a1c353528d8d121a9a300c7cb0c014a2e01a8084a513108c3559287920e26264d28988a50b1f2c3a4528183a20592460d28111814a0e3b6818506c1246e48d92819352240a93fc0170022021293ec62f005e14b4213527b8a32048c0af52798eda06142a95277849a08942f188a91372259243fc101135e26c443f488d931e223293ac91b135221ca939c76f0ef620ba938c4d524df1b64386526d845608a4181882306c505b636d830282cf1eb42c7408b82da004c0b340898116003c044526b8ba617f2934c7750f0e20ba933c659056a1ab61ab86a980be0a72300c6ad0c021aa2388d25f02c51c2e38588150e21499634386aaa4c7496c82c52618c421b9c393882ea4bf04bc0968242a4bb234c4d4899ca49f19c445ad24f1169496e174915c897b1b9425e430187e60c023fec5d90dca13023fdc7fb10221ff292cc97d0ce122f62ec84bc90cb219445e491792c6245a92bc643082a008c214523da47a230292ac80f0df626dc929c9b91321243e4d4891a90ab21544875251921e493e4d4897ca49b26a4460524b92222472923c689248d24ee3e586aa91cf2194473485d90ba24ea924c64b086d25fe338885990b225fa488c8591221491e4c286aaa48b114c921c861118d4906355923f923648f64d48984a47720cc37d4923a0ae0b9c83342fd87e60bf2430c861124522de45b89ab118548e64d488b491c722d44d488e2a46f1054214523591aa48ce4d288c4a4631934338522f826605aa081c103245b25ac915c995110548a612d80c30415489e0bf8183004148960c0817d0041101e1f68406a4471eb40e1858ea4430364080521f80c60a7290ec8e9137226b21fec3e507f9486e03f80810041486609892178e560c8a90ac2290462083a909c22b0466083a908c819102207041d8520fa4160ca4906d14b0dde4522905d1210dde447a904c817102207342c75207807205aa902c5090a36430a901c40d0a461082900c25907f5) (q (ReplayFast.packedGroup 6 0x16843d0857aa80f11642c853f3849a4fcaa02c459280707343dc8590913b053c0f548039046155237ec1a1113a256237bc6fd10061bdaa00c24d0bc94ffe12593fd90760ff29fdc88511f94fe60718300a7ef20f41fe53f5806a09d29f9d2f7259a07b29f8c96d119d4fbe41e83fd27db4adc2f253eb81b6128a9f4c0db27714f9e4c986faa7cb4e343a553e391fe26629f0c85312054f7e13184dd0bf54f7601a93aea7b74b2c44a53d986f60fda9ebd3d10851226e44d88fca7ab139c2bc53d38bca4f464b68996a79f249c43e53cd8db60c029e5c6e506014f2636982f4a78f406c809852120454f1642e8908a7871e842bc53c18bc64efe3eb93bd931e259a9ddd2f7277348b4080440987da10229dbc0c904154ed62e085faa767242c45853b1807e4ebe31b8274a75b05dc0d153aba26e43f4893930920a94ea64318964a7070974961536980a60154121533990be22c2081c4cb02064bda995c22512ed4c8e4438998a64318bc9c7531f81b60402982c8350b4e178a97cc51521054ba635e929ea5bf1b6c17f48f191e225c296dc13d0e6a0c9295fd0210c5a404a95cc00f255b00640b552a58faa18ac3eb417987de05e294dc3f32705232613588c8a513106498f5277a6420a6a18dc3f1063549b62e59276a4931034944434f84d20d3a922c3f32655488620692dea4074ddc9b45201804e4ba283cc62b253526f61f292b89377173483c49b980524c8a4dbc7ab255926c604c9244935f0fac99c49ab87ca4be2213c40d084d26a620692da934f00bc98248d38d1a234a4d2c84f0e19267e2e692be933708b49364995881e49224b7c02f25490c46136831087ff0f941ff42f387d60bca163c26b058d0b1613582c488af104422b496384aa48822f2c5cb0bc910ce20784328873103c21c428584d20a12140c26905010a0e134828284ff09a413f428784d20a1a17ac3eb05e9114e2088452872f0f9c1cb431584da0c524abc3e524010fee1f283fa87f30f941fc43f787ca0fda211c40d084524060179202883f103420f44ef882613ba21ac40f086910de20784368877103c21d44eb882613aa279c41309e513b620984ec8af717342bd44a38ba2128a456c901115923fe48088fe91e3240447848d19202234244ec9011139221e4808886844b25bc11248a592de2292495c96f125523ce4b78956910b25bc442489b92de226a006c8f3001921ee479887a90e323cc43848d791e6235a42fc96310bd21e64b18878932726544c94929932a24a24a1c9a71285236e4d388da9293269c4a4498f936226ba4aac9b112a925064d8894091d726c44754975937225d2431c9b910c5254e4dc8952928b26e44a249279372249a474c9b911d123764dc88dc92f3263c4cf495f931e257a4a8c98f12a123964c788e492bb26944ae4933934a24ca48fc9a5123d21de4d28876929b26ac4a64931935624c2459c9a91165214e4d48852926b26a449a480f937a203a4bbc9bb101d25d64db880e8e47266c391460b92ee182a4b9c9750c1522ce4b9860a916325e4305422591620892457c8af044922b64598224915322b4112486391520892006c8630019217e42f800c90b7216c006485790ae0032429c8530019228612685cb0bca259c4d888a1036207ac4d787a30faa25944dc88e906660e629d3c467094e12621ccc3e707310e6e1f3839a8af317342bc45418b9e1502252c5d109491146208845088ab104422a444f8822113a278c41309e1178e2e585e28bbf172c2ef45e18b961782902c52324094dee12c937a8bcf0fbc2f34037882a00da0b3c5d502cd25ee157897aa6930fb49a4440984ca10229a5c3ef26954d5e20d9356a5af198c96b52f784ae4bda95ac83d25694c2e346930aa5c31cd4970527d881a49f2958c3e725614a8e20792a282db0fcc0b653a58c6a48da911c5bd24450bfe1f982fe89831764260458b8baa162a233c41908cd12ee2ec84ba8973176425c44bf8bb212fa1afc3f106bd0d8e1f8836286cb0fc41b244fd883613f21dac3ef07690ebe1f783ae875b0fbc1d645058836141227fc41b09fd111e20b84468aaf175c2ab45558bae15522a9c5d70aa50d761f8835c86c30fc41b04449882e1122222c4170889110620b84408887105c22145038836140a2a7c5d70a9d15462eb855088070fb4201440587da1012200c3ed080117e62e985f88b2717542c9458f8baa163a2c6c5d50b1916462ea85908bef174c2fb45f58ba617d22fdc5d30bf54e0620b9380a6a7106c9a953a38c824b9293cc5d724f14a0e1f89282a743068c9cfc969112f269c44b408385fa03ac0718082915722ac112539d805e10929cdc15f2733410421248df934e237a9cbc6db0e114e56039900ea72707041045391852e0a64007860d04e94e3e3a38425271b242c4d0538b82424d8a9c4c25d080d4e1e44789a0a70b198432c8790a70720bc17d8242a703018c3318448a6ff03ac0738020884b1034212537d8c32006c14d537b8b9620f42f15379a11e451c0ef9062a6ef4ddc28585250a4242d29bac3bb26e94dde9bb85190a2a42da9bbd0c10a5a477a9a2d377268a2d841b88c72a68b0dec9a25377974634dc1b98c808a03106c28053758b4a43d29b9c24b07764dc60d881eaa6df14648f0535b849a25c40f588a79202229a87ac25926b541e60dd87a709ce) (ReplayFast.packedGroup 6 0x3ec55055a38f7a56860e883e0ab3f010491b559d8c7e00daacdc7170e8d56663949356ab2f0fc41f68388ab2b00d4ac9c64104e956461f783f106420c7cac7c6112b1b004c13a558b87e20fcc02b8296ab131b3c37c5587878e26aaac2c3e70f4625d2a85c22b0466542aac1d58319e60ef4672558387820f1c6a8542991ba23d26d0c83b04aa50a258bcda1162e367c2648b1e962f132c2628b169b432c846d084c71b7956065fa8d0d0786339227cc617088a13e42ab557f908e19fc384472f8e661cba3ebc7a30fad5386010937f29c155f6426826309c217eaabdc30106060b341468620aaf308ac45e55778462164aa3fc0dd28fd55d640988230e11543e12b80db2a1e10a2ab9c0c904b6083aab8c04b005201e496e8420aadf07343dc858eaadb21243c9556b81be038401055699092556aa08c84328214fee9fd83feaacf06c4ab2c7a30731558e1ea9336aac316fcab054f184ca53c2ab0c8430d8a0f543fc555f8ed60d92aaec8350b321792aadc25f0bf155661ec8406aaaf095c26394a8aaab0984aa9c3872a9955462d381ecaa9f237c47653bda77a1f6aaa6c84b2585552e4c988a2a567026c9595549898a30caaa3c4d7088955160c28556a887094ca2155438f424efa0dec1bd0411550609d8137048554fe0088017010d54f612883c7106e0ddc1fd553b87de070412155398b6e17eaa9bc1c1076554d60e1845f0b2154ce2d1856121e954c637280ef097d54be3178423271a1d02a7bc17b29ed54b60fe925eaa570e6ca94c8eb11ed549ea638422a7ef09649fb55258b8a1fe2a91c1c12695548612a92fd10764b3c47a83fe918b06cc2cf88c4a92325d4a4852bd8d9e036444f88a3259e48ac4c992bca90b092426588390b4a5212a8fc467092d547606d8249098e518ca8dd22d01fd23860bd875b044a23841a8520990224822457c8af01fd4ea62e5855f02ee4ea42145513aa26071c18f551980960a12a7cc6e529f1545e11c8364aa274aa4a898320aa2b053412381eaa9d353a40f555138e66163aa88c0330109543e2518929925225aaa86c0d107a64cd2a85c0d10411542618392b0aa0f0c1c1cc550591b60d02a81c131063d54060c28554a9ff4ef43ea54fd87b24bfa9dfc835277d53ee20d84190b1953e60778302a9ef1d6c1a852ada55a0212a77c45929dd53d639f8155219d53ce456892ca9e321442fd53cfa79e0402a77c811102a1644a76c2331179535e1c092c310262054a6b54eb879a4bfaa74c8a511dd22a644b88a8a9cf18a421154e585360d8a99cc04b0c9a4ce2a1fc6cd287d538e45387d49143169c45054e185960c02a6fc30506c153760d98578a9b708cc2c8497390b225caa29c28905fe0bf4411945290c31294251864b10c21152a6cc46b0b25535e144830328a708e41b15209839a514c90454d58cc6018c22354d3836a0e62a2fc3cd28bd534616493cb81de4f2aa67c0b5299b21ec48654cb858e012ca64c85f118d50b60a3942ca98f19c4a62c8591209530e03382770cce0b02a60c8210ff14b8e06492e2a97f1edc16883b2a8fb0fbca3e54bd80664da401051d1a3b642bc29691d0a9774ef42f154b9912e23e41ff54078f5a501aa46c24d0ac2053ca46936aa96f070c2db820ea7df09649f754b5826205a2a4fc2cf293d529e35e94a727ba1c2aa59c14f03d152c64aa8966a95f01cc08054ad87fa07b4a55c8a511f952a606d80fea94f0af438554139086504aa52c5c126694ba642692e8a947210435d929ea94318dc15d92e4a8bf517c1648407044e08aca2b549f862e0082a4ec1bd037e486aa2ac1b128a9526e0de81bf0041526613b82c0a8ab0f0ca2a549782ea069a97dc26125f552560e1820e915f48ac457549384ee0d8aa48c9910df1523e214948da73e06a2a45c81310361fe2a44c6ab290f21ec4c65485a8ba4bdaa41c2b1274552063b2882ea8ff1b4c251547d8f660ec4397c72f105d51ee12e9479909e101aa3bc6d305e551d640a8302a8e723f44b68428a8b30704a2c486190c222c2a38c02d017151be02c8084a8db1a6c16b546b8d420bb2a34c3c9106e0ff2a33c24928c61b461e186d0a8cb036407f54638b4e518641a85e4a8bf0b244088815076608cca11545d92d6264c9158965259e036436792bda57a26bc1538100a8b70b0c97e54598592515ea11881d076551563d1839aa8a74aa41d854518c7e48daa27c84d276951361fe944b8fae51264c788f690eb02e4338885910e9511e0e19406a7af4f5c37c54458d42125aa21c429273e069aa20c859130d50fe22584a2a84320eca10543d912e2202a1dd22d085150e697e9437a59e21f2a1ac3fb2867226c0d35431a44a0d8aa17c7b90b2550b60d681ea8d6f0bac08940c58d6e188205ec0c5017a00823acc6bd0e151b463d181b107ce169c41a824d0b9625944b388e92596263c1cd839903d607b43eb87d5254a024c344871702421a9c4c2924d023222cc16283130eb21b444ba542b89964fba9f5c6cd27d550a61fe93fb01fd509e3679420a84b038ca11c2c9060150869ff93e30df1507e96588aa936b119c24a48a7914e26d2a0ec0e32665506e02b829aa83311642c653bfa77e1792a0bc659053550560bb81a6a827097c2e185faa82316fc2fd53b584be4ed2a07c1c30b21503636684a2a8171a8424c54098366))) (q (ReplayFast.packedGroup 6 0x166c3628c4905ce083aa22c0ab2889377e2e985d52d4e37742d386c51bbd5a9e2e985d50b4a16a43628dee9cfb590c055822f046e17547468e7d04163a142b996a92d4e310ab54ce7d1d1a590c74285730156174c2ea81e51ce25aa46ee85a71bbe1fbc24b863f2b8d5aa6b218e852d4f141cb388e88ad4b15cc79b56a38e565a860988324ad3f0ae49fa569d8842243443d95d6ad37243443d80b8ad335704a668426ad2f36c42628db2ad2b2424210569380a2194421b5691923e588ab47c1312d1b00fc0b4568b840e022ab44c1d101155a1e9d085e2ad0b246c213568380b24bb2b40c4ff26a6004c3089236acff175c2ec963eacfb02ac11782370baa05040f0820b0ae6144c621567b8c361412b08d611121959e62e985d51892377c2cd8de2acef17542ec9675814e1a7423356738fe2171a29dc72b0649128601581230826145cb2e930e893f14f429d84a1093e4caab38c5d30bae15bab37c88d2cdb2424480566b8ba617645e28bbb098a2f1ab34c22f046e03441074b538ba617545a956678bae175497056658bae17542ec84410886185400b846697871b143fc4b5397862f142cd8b52acc71cac3a85661845e08dc10582e5041951de06e9476acbf594c2f2565da0820562b2dc94d1209596641d86cd04aa1324b2bd3e707fd595641c84cb25ee594e9e886fa90b721dc42d565190760fe2b27c6bd0e114f9e9f388faac9b51243ea564b80ae021ab24c63d25c9591e2eb85d52c815916098929cac871ca49a95641826613faa56c71702421094481890d1212046444894aca5c3106c9704e498c7a4fd2718ce49270238c2b1fc059088558f641a87daac77210c2e1955aac73166462156378f7207341d9563587920f0c5cc544d906e1e84a2656138c5a584aa27c4db289d5526aa48c28ac67211c3cb479990821e62337d4c50cdd58c6314962f854a19c29efc84927bd58b632c961cabbf18242785295a52a577ab15c7ad0b1502c603480b0ac5303ec05d56278386164ab12c7610add588e04a961eac43192c0268436ac3f1a1c229524b8c96492ab0ec3530539586e3d787f4ac331934a8c56178c9619c2b0ac35306455846448815caa8b1db4aa25241812a1a1c92084529ecb0fbc1f682071ec957c62be9356a95b25e418a896f250b0f0c3a44fe5849652b279bc12b1e6d3d963f883e09e6f1c842784ec78fda3aee31c87509d6f065c03c4e5d80160c5272bc6890d55390e99689811216107a71ec909084938ce1f783f107da334466983bb17dd2196432890c9c1f181c189488990a622226fcd61113161aaa13ed60f1e4209f43a1c2e51c6d09f6a81960f1cba0fc41f783210c360fcc18f801d05ae37e4732871302361a8472195d1104220643fa827d1d763b1c7f28eb684fb0ce4344827d0f963b7a13ece9504d20fc41f98cab19c228ec13e88b3133a1d0a6fcd5031cca0fbc1f8831f0642186c1f9801d05ae1c4c08d95911cba583c72195d11dc614b46fc82e51c1e3bea6fcc40d1d2a09a471e8e3305720aec3448df9250a395a707c52d081a1a8474a8269104220643fa8fe51e6e3adc15c82bb0d12383c7b29285937219349d94fe58a5a00bc1f783ed06761f2c9428cf119fe26841dd95f09e7758444d04f29832a4d8a72ecf1905d238da721ce5d0c5e18ac79d8e429cbb0fbc1f88f290c5a571472e82e91fc9584e21292870d4d5846485927cac1f0fbc1f895c4a50b146438a92849e530c14794550387de0fc4a81560d8a2a1d1a83cc68920f1582e04a857308a9492e026924aac13192c377866eab1701dc99f866ea497127421b4f8783320572774c6891dd13cee1748f869d2b3a54ae58ee29dd319bca2086a69d9b492c22948c7918e21e4ae04e959d2a562c7038e9507e20fccb05960d1d2a1074b048ecd1352579479d8ee8ac1b5824788560b85424e42b04ce9507e20fcc158933aac031ca49a34fe18c360b5a7c5d2dd08493e0e014842525ba01da7a8c91711613d2e1548f30918323042114f3b8c963cc6482885926593b3679d8f830c5a3f847a58f3105ba3b327a5c3f107e60ab49c84f319e763e0c3168fe11e963e2c798960105ce3d9279dc3f107e6189431486271f0e4e441568f3b05ce0b747a88ebb1e5258061949600ab170abcac55607840e0592b02c57d09f94e2e296938aac07013403c560187de0e3467255ff8e524d32afec00f003205a2afdc04d032a01e27c5c3ef07e20fcc190831f0c2e006414f4f2987de0fc47c595c51e51026e04d82d6abf3024c05a55f78d3a029c16b55f592e619c2af9c689116557c6447815eabdf1a3422955ed855a4b929c3c1210666574c9c39200aba7189c19995d2abd710e430384ee922b217448a55e987764fbaaf3c5d101ba0892488c91110ad574e38b95d2abcb0fc41f995e38cc6018c14f55e1833a01e2219c64b0865577e37786a6abbb150caedc059088d576604c868d08a9575e04a80b8abab17a42b755d38a4a1d1aae8c3ef07e2573e09e8735064d573602093a4ab97010cae4c643246d571e0219236ab8b1cac19055c3877633c2ae0c093017156fe00e8168ab7b1ef43a855bb8d124c92adcc04128a156de5f98bf1077a3002adac64b2b67013421c55b18c964cb2ad7c543269956b632b8446ab571c8409584eeab5304cc0b455a799aa2e0c1b88cf2ab4b) (q (ReplayFast.packedGroup 6 0x38c474c8f951f023a9c3338ec1055a065c5b04f958252199c1958ec09c633a9c2ac8817104a199c71887969eaf00641914e319d4e156440b88250cce1e3c75390790c9a192c0cb86450e563d5c3208e31007609d41568e969c630edc0a0822f046e38c410481df252a2d0a7abc64d0c9619147d98f2d905209047508f5706a60c8c1908019073a0c0414f4e998bae176474c4ea78c961934b388ea682531934325928102523cb43228fb31d420ab498341298c96193483c81290a5a145c7ca8df682534a04325864d02523a9c9c787851bed539e15c80352c954e3e83c802f0bfe181c9c74f95ac863e5294ac2ad25273ecc750488b90d2222a795c1411d8104a6681864b0c9a3cac6fb964302523e542848f2c9e57199c2928ec08253192c32686672c863e542868507024a04a42458e309d333cac9c08e98a50359c44128667102e1e5a7cac5d70bb23a8c9c08f94a0f3199c7604e038bae176470b93811c053f6640b88250f213ece2eb85d908813e062eb85d91e7e4e0474d4e318bae17647184f7590e22462765cdc50b46374a764c3530641040e12b81029d8709ac31295f29d8339a40928e3b1d7303440454e8d86460ed2740c3771cc7068c305c89b07f50496092860b08e63b0c2ea85d90d26119c046847308ee3c5477394e7121a21ec17380b91dc207947864e6183ca02e2305c1251e2a3c7475c860b2cee398c31284711cea00b476484228c173ae409296771cc63c74746860b1d265a9c83c8e751316190c234803710f23a049788e008c173c5478e8eb9024a59dc7318e8d015620a41208817045e590c742860b1cea11a4ace87071d0238040888b318dde03ec598460b8c821a247308625005a182c92487132b793afe351866c9d733c5478e8125288a3b0475c85592cee205c4128ecb0f1d3ae6b238eb929e659dc38a8ecb2ce23f6275cd6470c4a59dc75c8ebf1e5a3de4135868908264a542358f749d7359dc75c840d2c8e1894b3b826b0d1259c47e38ecb1fb214549878903116619343258ea69d9702acb394ec98d12024c0168fb29d7318940558eb92ce63b4275cd6471d9210342e985d50a2a4c3c48489790e821ef43e585c7040e3ae2760d4451e2a1894b3b8f811d963afc20696471d92143c9878909120a25e442c8ec10e2a3f7a760d6771e2a3b449d182a12b6259947604fdf8f921d027e5c38b26113e06a228ee71e2a5114b238f811fbe1a24312840d005a3f2c305871325023f3c287872126123cd41c596a0a5031904b4087509fbf59dc78a882d1052090411e88250baa1764322864d0c9637dc32096810ea2186c3958467002e4bb4750830124ed182e016840d0d1209ac30588b3252621dc48195c10b524c3a7e5c26b007e3c542ea85d902523f7c32096810ea21c4c30d860b08ce21dc00e92809f031a2413586251f021034b5381291f96145438a93b3261d3e06344826b0c4a3de47968f8108261f2438a9292ad5b02e4b55c1d125395a9e206852720f24a1c98756a5804a4d0ab40c81f102e1fe41ef808aace73eb417655c985424c1a942c01d02d54a0694095c0a4af243443d95f89fa704c40b14125824a495c761c02d1dcd2cc62eb85d5166104967e98f1d024a39a42448ec31dce591c78a8627250953ceb388fc6a8771274b4952859de63bfc04a87150a2a0b9c2128ee112062434484924d10f625e405c82dd1d664c2c1df92849d873f4c0928f151e3a12247928ee70c523e6c7614fd3824a39a47798f150c4a3f4ca1d944580825722a1dcf150c4a108c7734fd38d0e02547d9c5d30baa2434483887b131202e435581d116731ef42e34b358c9a012c153828296632cc459c84e716693eb610385d30baa59ca761c5d30baa1fb42e381d10172570404a82dd1d853b1e3958ec69f4b096441e83ff256e4dea7cdd4cd084539e62ea8da69cc3175c2ec864d0c9639849c08e789f2f175c2ea968089d353cc251442f89d210bc4294f71898e036c12b8f6da87604027aac07301653cb62eb85d90c9a192c74f93811ed93a9e2eb85d91d4a4e047cb4e7d80660accb254df78bae176475693811f3d04960928817104a59c43c74ddf808218ee31d92368253175c2ec864d0c963a9c9c08f9a824b3c54b218e7d2b7204947e58f81025214247aa412981563c5473e95b91e5a04947c08497005a18a404a84251206243c6ef84550d1a04a26efcddf2c863f2c2088df70bae36926fbc4e910a637dc7cd85391eab59c47e94df7808a175c2ec84429bbf09ac094c2dd1d95049609281290fa7143c283868bace23df2094d6430ba6175c7bc851b0ade3f1a092c0ab092e3cb404a9643024a15cc7bc8629005a1094486887b017207440f285a11eba1fbcb3c41258156125c79680952c8604947bc8629005a1094481890f08aa1a3416e8ec8824b02ac24b822f046e175409282e7041e3d540f28c42824b17642ea8dc50ba6377405584970c721a8479680950e7208bc11b85c90c5200b42128903121a2424487893510f6257cb0596a50c121a2c27881250252377c62185b10166083c3de883501b6095c1db87d30ea226cc3958df70449377e0558ddf092d3cb6b218fa51f5a3dc4314802d0a1e10944818935288a3ecc31c96a71e6e3cb439586c50ea15a9e7d696431f4a143c7d996a72d53174c6d456a79f5a02ac11782370b32) (ReplayFast.packedGroup 6 0x155abcbc15117b55e560a8814f17c15e4e12981752f05229e3ea88a703d523ae0bb9434915723ac4555791889651fa1cbc7a3072d5e3e46f8350af1b20d4a21578b829e06a2bc4c1c30b7616422dec5bd281d216e42d80b8af0f136c3855785803a00640785783a7421782b1ec18506c952eea5d963c8a8305ec2a053bd8b4e518c1e593bcaf035e0cbc08bfeaf0705340a78d1eaf030544623535ba6b61792bbfc3830f215df6129824f159d5dee5f7814f19ad5de64c7963caeef20e443457758b6617d2bb9c4e70a815dc612d96bea6f7169c1e4937aaedf05fc28156c9803a06fcb64486982ea510a42bc86910ad4fb641e93ed12ad5db644d96bcaed720e4214576982ea068abb3c8390bbd5d962da8590aec7497c0c348a99152068a305c251029a0f1430581a4aec304e4121575f8f7e25d2baec65108755d6e0e681c50a055d660c28362aeaf15b43cb439f82720e7abaac24b042f0f244d5421592aa23da0f8c26309ba04520f7c14d033d06a60f7821503e106960d4821703495d4eb6e8496aea3086c0f548a1906a2282ba7d38125b20bf2ba6c44501d60bf268bcd1715da131c695574b9afa35141b88bb6ae93071490d57478b2a1262a1ac25128695d1602a8556ae8731945b0814d17ad5d062dc87f2ae7f07341da573d80c60a6a6f0c04b2e3d362e6c594731bc15cee030854b088d0e7e1cf8324ae57207440a972a80af015c02a8364ae7321949ce573780524922a39c25928e55cd60a69733a74210a2b98c15103455cbe1e88324ae5b068c10d81e6ae5716fc3f957298472043a9bdd37b256e255aa39c83d28e6255ab93c26125855c9601697238c9a549a05dc559085102de05d8003016d5c7e014971eae43016499e571f80ee5c7696e89a8ae37096c064810eae33038c17e46f392d6264c379571785f21b9ab8ac2270466043ab89c25b04115c4638b9320ae1f0164222466f8cde108ab86c4ad2dad5c2e3439248ae13096c0875707824241e27abc3531eae5872b82c6110c1a0d4cb0e8019064d549e31495269e5318a4794557ba65255ea470c5cf11c1523e129948ea753094c9d452898d2a4a2218dc61f063549263169248ae07189c3a352d184aa4b429c7c597271d39860498e609fbf18ac7ef567d8b2a59f2b80c02d084558a60129628aa871664aa1550f898e543aaa8c24d2aa1509e41d9426a9eb16a4a7a48a187822282b7fc5212de55b6e32996daad8704e4b61566584ae5992976c59b25d94e76314939c8f330fbc3cc56318c9a58c2b7ec02d084958263129608a4cb18b493255e787d6579aa2cc3d328b1519612a9464a857095ca1553d9849e4f62b69c84f25855a060c096d2a5c7135c9715619854e5862ab3c3c32acd55863d79560aa73097ca9c55358b7654d2a34c24b28d152de12f94b6a8c70934a3154078b72501aa23c5bb288d4c3e206930e937310344dc48d384d6234a4abc83d12ad488e26996809d5317549114ea39d463aa2b7dc22704660452b7cc62913515bde049868905895bd62918424ade718bc21240b1882202540588852ac0f00fcb0356f188ba03a425d56ef806605a2a80c76d2a015bb63298655105d556612e9558add70b24b1b56e98bca24a42524b1d9b6e2c742638d9cadcf070c2c756e584be17dab6fc7b12dbd5b8e0308442adc308c4114820aadbf070c27a85bb0b1d13e600c817f09f15b7634a8466adb71a3c3188620adb316ec28156d78cb61112b6ac05d04855b4e1478362ada32a942b08b18ad9f36fcb66cdad0ac22ee2b65d01b01f64182968c3f725a226bab64c16904155b1e12d80e104855b1615c8088a7bb0af49ee56c3846e08d4b60c72f06495afe2ec80e504855af612881a293cb279431056bb849609541288a9cad73257449c56b58ac216948634ba5ad6a5adc67a814d17495ade0aa814f17015ad65a68bf302a23072b59c4e70b3e430ab58c3b907762ff25fdc3b907762feab57c3db25f55a0e36e8620ad0316cc22c94ef0bf6089c11585912ce7207445e566581b2132ca8d92f6937b20f44de560b81b6132436684a4abf7099442885f8abe7205440e87f2abbf20fc3c755bd84c6138408a52e384b64b8aa79c25d08094bb60d992eca71f156c4dd94b10bc14d4e12681eaa5db09340f6529592e223fc95a50798e2e0c4a7ecc6671d821a2c2e985d71fb241e4949cda52503157c6d45079ace23c1a7ecc68b175d3e563208f949f67190401d8f95855a09d2752c5732bbe582a751cea32ce23a92751c6671d821a2c74c85d70cce36942ac8817104a14e475196430f1d3e1e0a68d089d3f0ae4043468bab96199c3458f870282175c2ea8fd91d3e14b49af8f951d593a7e2eb85d51d3e3de47cac2ad09fe563c9a94f878d16572c74c96431ef23a8c314802f1f2a3a9c7a28f871c3d3e56b2185230f0a3f1a345d5cb0a2e14343454f87855206549a14f818a3e144c7e34f2d804e57ea776c01d08cd3a6674c8eec9d43065c5d74e998bb2175c9c08e969c63003c91b4e03824614347c34df78a321d1a094c6670c8a19343258e311c065a0c760864d0c9638c470181290c8a3a8415793f51d4e18446fb833906760ccc7c08f2d1d313a9e15795949c63192c32286671d4e156471882a11f2a4bb47764f95902e209400782750c821e3a718c6450c9a192c949864d0c96)))) (q (q (ReplayFast.packedGroup 6 0x79484058b1882e62c26cbc839106a365a610c5a50b2e3082c59cdbf1af60f2461856f5804e5bd2c42c6292e0160ae3169700a1f31a5c87c4205840a6212bd3c24f30555d963d69764aeb31d8cbd344f98eca13e2b7fc0292dfd16f63d685bcae7b1db4bac55358cc65cf2a91c7b52a690f5e1eb952281630094058449f8ba2127a274c5d109d110be207842eae8b0164ba258798dfe61e2c58c65b0c4162be13185faa4af00b492b8422b15b004c00c8086b157621cc54c5210a464252c53c0592dad629632986e6b147480c9bb85230a1243126c3cd89183a166c6c341a7834e620644d83f6ae23257448353e58c5e00bc29693e4a6bb00b4b8852f9b1024be49ae58a1b14242542939082b14314ac294915eb13f038c08757178cba0a629e9c83927a61be29f1d3e330a932662ae8c988de720e437985e4a1f31974b8b5043a01e44d415390d8a017194c801c6370d013fce80582a520053fa67f982a51fd1401e87c9043054a401a87cc2a9054643e2c4ed6f722155f46126814f2fa1626e6428c8b098a3232c4cd3e327f95f26be48bb6a7c74f8cc2955ef813257bac4bc50d0a3e47dac4ac5250a3a142c861503b8a4e143c81d53e5a7ca108ac49d0a1214e145485158918246145c9b1588f8cba0a6ac46d1a30a5a424a8e4d88d0a5a145c8e4588da37e14648dc588b8dde4082c44d1970a5a4232c43d15f22ae14948415885807248bac41c903121e1152c40d35d0a3214b48aa587f8e2a1d22c3ecdab1b3213146d4587ba036464c15390e6b0f3194cc3bc6310d0161d65d198738ac235d2c38cdb10aba2ed2c2fc3bb30bd61be41c965eb0db12cc963586b8a12148481d5869adae616c00c8502b0cf522483d5865805e14b49905863809a012c86f581f8e6a607aa44c6890126522405a58458a8615babf6d8452fd94f9e41d93e727fd6186494947eb0bf06c47f257edaff65fb2c2ed54109fd616e411865b2f4a5fc2c2cc25104962d3ac2bd0c30a2a42e29a9c1b30b364d4ac27cd7b309e35f2c2ac83b07fd614e41d86f8b0a335142628d3ca5f34be484553d1aece4f4437b584f898a35ca9ebc83927ad5ad60a796b4b09b091ca59584b84b220f421492b727ed612622c84ba8deb20ec37a9847a7c64ff2c22d7fb04a2092c5aa584381961252c20c2c903820f4c1d945798f4206cc2d0857883e3032c0f8583f82661cda478d46311e251520e7c019039d600e41588290d2e0b5cc01809f048560f64959790b077131c6b958398b7e136c24c4b15962a0f2c56f5837a5b65512c1ac05105095416a8288f897870f7c40e88150b8a2f0aa52c25f294922762d4889cb0670efc1e08c26930722444c14cc981b603646645831879635c2c17c4db163d60b617292feb05709441238ab6b0170534c0558298b323082c13c259085160960e083d30761608e2658bb6af070f6cbc147d1931e1f42bc1c6c5110507a612985e103d25e0ac10c2e50ff1607e09e8502b03b16d43f9581bafb6155abaec0512eb960660188084b02f092418397ac95872b0c1e383c915612b0e56183c515dd605611385fab02710fc032572d848e0534b96581184be49aac07c3c118195dee604977ab01b4b0c1148362af3320744119798b0170c1ca7457c9af922ed2c04c3bf1aa15d260e4974889b3098c07284d90229601e41d83fab00b0ae4157836285670d841598364b007028cbfc4d598cb6112260acc1519fa35641df8c24b003038403257ffac8a0f4cb5057fd80be5f5abfdc259049a094c5a657f98d2e0b5abfbc59b0b4a369abfac59f1b215fce41c97aeafe3196c220572984525ca2bf3c0e1030201928dbc60d2fcd469e19791a6a34b46dc84f833323495fbe613859b1b2535060bb81751a810c6eb40831aaf3b535cbce4c1787720f141e38c16af6f08a4bdb57ed974e091c61157eb8196044abf4c2ed07620b5abf0c1312fc15ece06597b2afcf183c37357e1afc255aabf2c3c518695f8e316971eafc3187c1914cef9b12365467d94f51845305660a8bff077633ba60ac3c507723052befc6c50fe92fb61e283c717d95f5e415881d10522054beb57dd876a0f82944d289092d5f6e02e8444afb30c1ca7b57d7a6a20a7abeac6530cba0b02be9c14f0b5220d42b097aeaf6b08a4bda572b8d725caabe8c5610b4a5e0abe7c1b304495f362cd81b324d95f2e90e950883d3259c10d92cb03d130260a6815118115f262628bacaf8f1694bd748c5878a2312b43c8352d0d5f163f78750af87194c34057c1891e1c2aba8c6170c361b9a4d5c14f04a20f242d489ab11f223f444b88a52ea15efe1148552af7b0d841af818105355eee1a983aeaf7320d40a685a72f5d5ede11c8116af6b08e408a57b389be044a453c5a9114d5ec635c870aad0f094c2b081510b465a1abd7c2470bc625a44b3889725965d46ba881a2935b56143d183c3135a1f52bd6c5a929d3559c1e181b129d15a0e3709682af5715bc3c9539f8b4a053c2f0939f0341398e1bb8e62af530994aa94e6384a2398ab9ac17504a60db4b9a57a785120e14bac4e63829a0f1473157a58aa6153c0c18444a9af106c20b854e9337106c39a862087030e04a6b828913355e8e2d985faa7431584129814f27424daabd0c42b2a015e7e0308364af3b489c2aa579b8b721642bb7c5552ede153abccc5930462) (q (ReplayFast.packedGroup 6 0x2476cac8fa68c4711443118933091a12242398dff1ca23e9cca0891d1262658401b8e209bff11447918e191bfe24bc487996b328239542959968b2d73eac295959f1cf537fe2288e19006e3c8c7c7852b32d265846ff5969ab3e38b27c7ce5532c2389a70cc4511e4600dc7c784eb126e24e4498891f1c726584ca08e189f1f38e401b85cf32d665047d18e1932c224bc42a95b532d23e3acb5c037124224744af893132c2389c01b85cd0b9616b40f08dffab3e37facb0c5d10b9665824a7c95f0b5924ce4a78e5b1266188c7eb84511e4617442e785cb006e38a407d84cf125e215449a95b509d63e747e699698a8636924a7c451007924ce22889331cb600f601e92369267114401b8e291e4617442e580fb099e24bc48799411f6211c491b8fdd008214ac74846239e361234244847308a23c8c2e885cb0c46147472a8fab3282247449884cf01f600dc713462388a217442e586231296253c4878933099e38e4ca080fb006e3862cb3c2310aa5659642485f4b2c71a4c310596181f6133aca6c44b3299657e17486271c72656601699411236108aca9ce4d32a6391c6fd861732b108167258fab1f46081473d44578ba2173404c868d08ad3a7e01a8e9eae070ce4b815959abba3942c9cd94332726522266c5d10b96650c2668931123965462e885cf0b96373436c95af908e1c1a75ec8470c871d843c746238b9e172c2b146018b9a172c2dd85c11b6d1146321863d08a23e2479185d10b9618dc7c286ef099a24c44c386230c023d4a311cf850ba2172c7c486ef099a24c44c38623251a0b6475e44519e46188cca884510c7a656401795af0a4e656c20f890332be24d427555af8c22188c7ee8e8b326e656c49789311fa221544828433083e3e6428a95af1f91656631e8623278a6564211995f8986240c4828855126210ccc9b8fcd1f3a3f5c2a18daf32af124422c9956b26f17442e59936b2b3173c2e5852132aa10926d7c5cd0b9e36bacabc5d10b9e366a228d9511e46184431185d10b961144016995b278a108c481890510aa243c498843332821334377863d1f9a3e747d88fd70afa150c27e44519e46188c228851509d62174ca7c909083d1146791995132ae123cca740039226215448f890308a2000c211594f9e466544cab85950c22188c2e885cf0b966564219995b329e14b493e8905126213343778fcd1fae3e742a184fd32bb16cc6ec595b8b9e172c290841f32ab596c2b1594f8c22188c2e885cb329e107c482893132a9656631185d10b9a172c48988551266247c48184cd08461bbc00184513299653e30885d10b96653ccaac4cd0dde3f347488fd72b5e3e72ca7c6110c4617442e6892f1262243c482842300061144caa994f08f23e8cad78f8eb2af184431185d10b9618f472d86ef099a24bc4988855120a10cc93e841f0a421454ca959418ba21734ca0595588f239eaca9ce4d1c5a391cad78e50b2a318dc789594f8a42149c7e88fc52be23e9aca4c5cd0b9665229e2c515084a4f14275594d9fba396c23c8fb089d717342e7871509d5641e2e885cb099e641c20f56b98b9a173c38a8511329a5ae4275594d8b9a172c3e485110b55652e1318084b28b17342e785150e2a651421359498f9216aaca3c5270a5a3e641028e76b28b4f1427559438ba21734343844e886717442e78432b2830254228593f83c216b2c9ec5cd0b9e048c276593b88a264e6487895ab26f1bbc266593582660082c99c5d13263172c6cf4435909a17d20dac04d0869025e9268097058e06d442943138e420c4ac63c5c5318d64be4228402b25b1a1c22a4077804a01da7a5c64d1e9564ae2d383c9285564a641c85e4b24f4fd4306941ab24b132c2648d14a7db09649f659238e9a1d3cb4146af87e21d8c41740c58d5e0312c8dc0633235648633d86770c41647e3b08790b23b2e0c0398ae0b237198c2225919964601cc5dc59178ed21552c8ac4db0bf9644e3978320b2232f5c0398b4eb21f1cc4396882eb21b1d9441787310aad642e36d884f09b6642635e870c89a31344c83c933120d64163938725105d53fe3208750a7931ebc1da529f908e4a7a2efc8350b461cfc3d194ff0bbd3d2606e93c89e8f3d247a38242b2071d7c3ae8620b2031aecabf58ff8d9a132437c53fb84aa4feac7ec25500e64fee9fd8100b1f7212cb93489b91366152c7bc83931ed63e641f87f2b1ef095c2658428b1eb1d842aa407d89f6164a03dc07d000201ea305c3770c1563ce01e93a4b1df185430d98eeb1e3183430897a52ede63be2818019088963b68cb919d0a36457ac75c4412fe263a632f882eb1cf0ae498358d5ab066352c72d13331c744dc3e49138b1c3535418186e52fe147e6287852723f1637e6858ae131bb132468058db8832105424b58d987820f1c6a958d784aa0ff2c6acd7f07723582c69d3fb01fd634626984bcb1571ca427e5889a2a645fc2949088b10f62acc449886afb7185cbed58a1b14245648ce852d211d633e2949154b19b13246d058cba316456c28b9090b19345648c48517211d631e1ef86c50ff559361e388372c9a54f2c62c81d10221c22c61c0d1042163069069140b17f2074408870cb17b19ec33b92c8b1773f6478a4161909249aa0adc161000a056ac5ccd1f19ea2b94b2c8d0eb16f195c340565f90720934b2f58b583c2) (ReplayFast.packedGroup 6 0x15346c783ed029e074439c880b043e0864402808b0b9237ac1e585f48b93173c2e58a910b9a37942e487ad32461abc4178d4f0ee60db4735454d829e07442e785cb152217346f2880b0b92087c10c880507ea15346f587ad3246348c04583771be639ac3b9882e8a9b1ce42fa83cb079233da25bd2231b5e08162618205045612dc311856d24d512de25b84c308b212e421e8417040a08cca03823f0b92000cc8282391016087c10c88050b961d84955882f0f6a17ac2a685530afe124431c86208a9b488c22c87390a86373c2dd880c896f081411c823300061ce4405821f043220142e58823103a12dc2aa856d176a511ca038c311b7e17d41e58d08840b153426193c50a9a20741028dc31c32150c2598eeb0986373cb1380030e72202c10f8219100a172c2dc880d9b7e2ed4618880d1ab9386626198489b87488c2a645f58b5217d2406c5a9078617d6a71889c8bd718fc310454d9c32081600185cd0b96130c102854d104617ac3948553045249ac6db45eb9046535c00186412d05153610280030b9a17242e584c3117a12fc2a6843d101a17d435085eb0c661c1c6db9811098617345d98c2f1b72053c3778e8f26ae3e4a2f5c4190bd5203620c863f0bd517d626186230bea11dc7c48fd70a46142474893571f9917de20c863932c50816261820527891536c8287290e4a08ec2a9420588a2000c26182050e52208ca6b968288a31904001420590464a442a984b32895000e26182051b861534bba8dc30a9a16cc00184c3040a370c2a68fd510223c8c2e885f7044e16444068d988007130c1028dc30a9a50bc4098fd50006114479185d1246e16cc00780410bee08a42aa933d1e0a3662a17c5d10b9e366c7eac54d2446370a782cfd50a4a3a3a6ecc1c70041203640685210a3a142c7bf857d1eed20367bd85150a4e3f142be8fd08a9b17442e5854d1b3d1bd627a87652f4915366e182050006114440685c9043220142e584c31bb2106c78284f52d0650bc2a6843d1dfa188423284bd117a3314119823f01ca16444178b1f108e36f43009407109635ecc5986f531ae1a8447a869f259e516aa17d683097212fc2328239322e1882782c5cf0b9636c26eccdc308b2173c2e5942f1b863c8c7828dd90e7e348aa25c231047259cc2c9542f9b8608142619291285e208c40e84b32aee154aa17c4c31b8650bc11c93c4a85f130c10292911b86154c40d84b5278b116445e44b5846612d42c952918aa2153c11c8823097d3e4e0b087612f7d3e3ea2583fa9c43210c2df85f49b87188c10284c332ca188c2df8f230b9a369c2e68dbb0e7e341a2f5c45b0c4108162f585cd0b9608146db4931897212ec41182390aad081610285eb1c4211442e785cb1b863e3c20d92911f2624c46f54f93840a388426193c50b723e4a9e2c5eb308a3e3a948c5cf0b96130c45e84b90466150ca038deaa50b1eb42c94f8f840a38842f58dc30986373c2e585b91b7d3c162618dcf0b9e172c2dc8dea9b87370c2f58f230b9e172c39f8d231c424a142618451040a3c1420b8f8f0986388410292851e0a152420b8eeb1b8617ac22882190b962074b138c311aba5a0c39b8bb5060a053cbd6528589863c8c2288e210bd6370c102873f08364a142a184f52d0612e2942c5cf0b96348a7c9c4b909762074a6d4dcf8b16163440e94ec840b17442e585eb1e46370c6e782049dd70734a174dcf8bd6388400184511e4616e43d6858b0b2208d42e785cb0ba2373427a85450f5a2a0c2e48eeb0f0e1fccb6d882e9b8717ac6a4c5cb1b5124c627a96828bd738842e885cf0ada4a1449885eb2446370a498c4c31f2617442e792231b9d17ae42484c3250a54e42b68e210ab2000c2288f230ba2173c9488227045208ac2f582650b221634498881b103a14043c688bd06c22ef461c8d831a920dc44d55291a50a130c42497a2a50b15b46d74f93908616d4c0a97649f1f12e445e8543087a08cc77e85929e0b5e6425c4efd8f621ed43104e218b9e174471084591b3615b42e885cb1c4211646cf4eeb8ba2172c4988dc69ca3039425f4e219b5e38662e685cb0ada36da498cfdb0a4e14ac7c2959f1d1d24be31793c48c4717342e58db6899f17442e68dc4899b039499942059baa1cfc68a409d80224a12001c2051e46000c04e8ee4840b1144ae3409d8dde189cc9b84cd32b624bc4988855120a10cc93e841f25e626a42938515004600b4ca98205083e145429384cf013a11e47e4409d813a106420f8527135249f423c8e8b1c4e04cc02c8020899f1454ca38f9280073c8c3138623099e3e24cad8fd71c32149c29685151fba3a447e68e210a863e7421988550006240c7d88423005a6532710c1330b9e172c27f85b31b6138663138f8932b63f5c2e785cb0986107c4818855126a10cc2758f9d1f9a150c6d7995d32ad133e17484ce9267246c22b40038ba2173400144cf8c46133c7728f2332be3bc2267c9330c463c8c31384cf1c42107c481885508663bac7918e390c4e641c07d8e090c4e107c481893509d63bf46fa8e189c43188c7724e1980b217342e485cf0b96150caee963f0c2e116425a8de50a0a5504009994a899f11dc77286270ba2172c293852d1caa3a2c01684231206241442a893108663e3c2678f99006601649484dff8a4e3f42499cf050c463c8c313995b1dc9))) (q (ReplayFast.packedGroup 6 0x544f68163029a41f23ebc4150832106c24b84930d42130cbd499d30fae53ec2c582270466204440e840705c20c023ebd45f10660e044f9824913ea2a4c52a8a49146a0f0cbe587d693eb17944b3898f0fae294c51383cb2a8527ce50189f313ea280412b9992b3ab67542d085a71525675650185991401674ecea8a030b32674c50059d58b42169c54999d3a9f6089caa959d185920bb2a6bc76129ad229e0aa873f114d673e2db99beb39b1d842b694d68faf0f0c3eb59cb8dca105c20c80ef0981672600d80150109671e30f86130ea1671620b84190db21302ce1d1f323ce14548fd59c18db212e2cdfc1c329f52a1e2af99bf0ec22a1a522c417083605d40bb8a44b37f15642af94d7150d1ff607787fca71348449c44a45948a551454350aba15642c42b990acb37b14ec96d813902cd66ee1c18402b3730e0c3b1836104524b12cdbc60d0c2e19dc94859b58e6213f2ae1c8cb29f1302e1e48c0a982f302c60b95c2b36754a4baa59b18d7a4e5acd7c4e3092566b63d68502b35720bc2c199a4b35311dc45e59a784c24b12cd2d90f0a05668eafb8496a7270f4c9c959a18cbe1db4aed599f97ae228463d599d849a166c9ad53bf8b4e09349df599b907e66662b78796b32f029423359958cbe1d84aed43a38d360e8c16b58a78db2629abbcc26302c1085e2d3821707925de447b46918d1e1a444174d8f8e7e15846c759938782550acc8c639331f1ca43a8598d8d861ad43104d8f8b46363acc5d78116ae05545c7598990221cdacc3c83f0f2d66162dc8166b30705fccb85981904620543cb597f8e9a1d3c310597d87b24cc2cbdc4cb114153b642594ecb2f32eac1e08b98b2ef116c34f51d1a3a265dc8548521216565de291852523a9586e422961ab2eb42ec28e90b8b2e70ae4aca59718ec2154aca6c61b329965be0178422b2db00b4cb5c6290c9a19ba387c8410e1d59be01781210a460664b37815c9cbb0e3472e82c6a48757bc92188d2b2d300bc294939ab2c7131c5e05961a5b64a0acafd18522fa14848a9595d81c60c0a9ccd39902b558f63b6963cb2b73cc4b7c59578afa607a463c8c72b75654616887b7076965361669244aa9f0f0418395092a9e53dab17c64d2c5d652e0ce9602b28f012caf0c2a32bc164de25396e2b26b4cfc3385907894e646ac66c67b320562d614e933b00b60c02c49c8552c414776394857d0a05474e8ee852d23a55f3e06d824b07ca1744c2a965911fa5f3cc4940fd81b6174447c88fd112e2214112819f03a603f2c49c8fb132623f4495888510760954c7f86cd01b6189425180ff0d0e02b4355923f325961262d289bcb06f0dc49f1523d8d5648f4985583383620f0c0f65815b06e4a0aadbc60f0c361d42a4bc371292d302eadb8c173066302abdfc5272df95eb62be95989c670d141948e32ab7b1fc4a7f557d85763d1aa40c5d72901138607195bd109a55f4270848f0e195e8e04598a0aeeb1324c4c576581c607c25e5c25d17955d8e92f8168aec30f5c1d887b30ea15b9687e9111071a4492b61c033326959ce1f48175115925062f185351282259ab29c837036616847f254b181b663329e7c0db279e582a2bdc5e5296215eaa95c3bb27fe06c4a9556278db2135438755dd900e0e62abbc84f0805220e3d78882aa730f6cc9754f3b23654027c1c6291f0553be30694378c2e1d423dac84b0f6909e613c80d90d9e26bca1b8100a9db0e0ca71c7630f2d5376367883931ee132cb2951c9a392624aa6dc6150c360c94bde54bbb03e5512a5cc1a528f30944a5c431382560c4aa2dc6790cfa1882a25d76304855126a6680b2a3ff18b4314862f23fd3e6e0168f9b016d50be2e096e4a80f5404a9a973ca78b0fc40be9761256f1d8c1b052aba9360822948d36d0e113f561948cd09f0f129cb904f058056077c05c4e6fa4be5bba735c25104aa2aaa1d4c3a92d8538661b7827921b137cec5a904503c6415a6f4c26b1bb3024c4294dcf8a724a8a6e5c5d70bb2353a6e1d4cf135136be29c95b49b1f20d4a5d4d838246146438a84f09adb49341624d49b1ee4adcc2a49bb8b3a26ea688c59f29b92ef61e8934a92ab1d842a7494792aa251a102c3f30dc620ba001c5cf0b9a174400182051a922ef461cc56d1b952ef61028d490ada130c10285b329e235242ac80030ba2088c40285cf1b0621249da8bbd1872398c6884d4f8cae11026a4c0030ba217346ce84c3040a65942d982048397072c6ec4bcb87b251e22fbd7110b5912d67b18f530a5239ba228cefd0bee1642102d933000711442618205179612d400194ef0fce1d42625c26108012f2e3118849040912d610288490c46000c3948205102a20442618459096920366188f8717691726a2483fc896b12e425a88bc840b17241028d488f6b0e0ca7944659dfa188423285908b9308142e692231b4d153639387292dcd12de0e687b90761081625b82050b9e172c5e58205096e17342e585cf1bca000c2a68c4b1a4605443da8deb1d5257fc6f985c88f6b173c25b85cb040a000c691854d189617346f287b5078235b43dc94468f6b1ef42e784b70b9608140018d2302a2153462585cd1bca1ed43a88727288d1ed600185cf0b96130c31f86390c6665446f487b51f123a447b395ff040e3f342878fdc8f6b1bbc789454d8b9e172c69185cf0b96) (q (ReplayFast.packedGroup 6 0x305e314939d0c964eca605c61d14e928661f383eb14312a6612d80c7313d2706123824f13812a5e0bb96bc952b095c9dc4a3d87ca0fac51e4a9387864dc2548ca7f08a51f463e88966951f21242fc4a8dae5e4d22476d78f11d92a2e28691e095131b34bba4a878a0e42d224fc721093d2a16b2d8420950720dc9fd4a8190761bea53fca7f13ba15745354a7f94da1564a6b4a7d87925454a55953c94b301cc13c4a558ec61e4a529c24b036607aa528c7a1106e1f52527d5292acd292e8208420937f08dc41749a38c5e1c5c18988d713465832309c76306bd114e20a915708a610648b944538c26114c4df8095005a007c17391452e022434525887b2d59292e04a890d10f63c148464613881618a452b82bd2325127e095838d062a48d498544538816114c316862927ba47f2229d1950d0e26fc04a802d0c2600542119249120624344838855121e21ec4c48453325a02d405c928f0f4206cc124883304ea102c20b841b055e45948c38f0121ce127c9514a4783820eb24dfc613002a09d4523840b057228b45258c4b0196297c4df906c94970b948304a498b9e17342794a47b392102a522c84b25e9290e6058c16947f05e4265945c947b059450f4a379096100a51ac2b1053928ce325995a937f0ddc4ee440b8c3e007c2058415082e106420d901b22ae461c8b29173009a00a44df8a57054228cc5208a2d064644740958307146a219c4be960306da44c415d95b1232528d692688532616025488282db20c128ce5168a5714660e1489889dd003e0ddc94e997d14bd28ce20a841b230e455c846851714d528be31686a7250e26a2513d71d00f1289640d88110f25285e3289834940b433428b91f493e71e444f6c81b0fe927ae20c841b250927a62ac98a28c3b135420b8419338105960b2861d14bd138636d84e08c3b098430e801504c2006c30c9553258a0a74b8c82df010e4a9a4f3c5b5140d27962b796250aad059652f8165108a27ea4f1c3cf2711274612794ae908b0f6442249cf86b20a72422c25d0c3b212c203449384ba554a0b2ca5f092627142ca99cb082e106c124816528be18744e889e3139e290c5128a3f0ba2036c1e0814d07ce06c40f5889f10c605bc0bb8845148d278e309801514960e0413a49d18c3a517c4e299cb003e187c1a1832703a227444f98a5893a309242ca89d1149e289c2e880db07960db44e981b314a616cc52a97d314a1274e0ba83e9283e54524e8c17507d209242ca81b10786602c51785d101b6218c44f889d146518764e299cb0c3a036c4f1461d938a18744e889cf8702295a30ed9cb139e517c30e81b113a5273e2e889e28c3b517c1f4824913da274c30e822511de559c18389ce8c3b187c309861d0c32105c20d816f02f62794422c7610aad1e9e2af944283d3106420d8a4d1dd629ba0b2ca5f108a0f6ca9c84070456059435d816d272e0ad41c1935882cb297c42283db080e08a4a9c836728be124c2df89c504921654ce5861f0c26187430c84170836059405585b913d2172c5428a0501b607a44f389eb175e274c9c787a710721b3497b83e7146907a60f48a89151a29445228a87036620e41f3926c83d3053c2b081e893d309245418a5513d22a2c2e880db07ce06c450b941f2965059652f884507b6101c114953906ce517c24985bf138a09242ca99cb082a105c20c841b0b721b1424a84c3140a174406d816514aa27a454583e70362053c50b88a90ab215742a88a90942f105c20d817502ee2924aa28a9082cb007c0e8801502ca28dc4e98a1714a128de06d83e7036228dc5468baf148a20e4543926c946f0f9c2e8801f03a200540b282490c3e184c30e8619082e106c50b89e713d64e3c3d388390d9a4bdc51ac9e512ca155c3a98974942f105420d814f0ac24be43c2908c940b105c20d8a4f15062a044f18a7d271e053c2b08a7f2f26551452148a387b64bfa249c9c514be228c24949f5a4260c0a451cbcb33960f6497f841508320344cd743dd84ba0f749a4449394be672c24980ab28be27ec4fa8a05152e28d450b99d51145285e51e99c7146e2a3c50b841508364d544f68073207128f600d8619108a5e0ca9c83db080e2074115830307060a7251bca37153128d651e82df1529228e12488a330662954a8e8a4e9147092445192cb2456259ca3194a915052816c16849293eb5ea41c0824928be02acce58a97146a27d45278a3f01b6281454d8a58940b172ca31896712e24b2c50283b7147a274c52981b32ce52816aa892ed140927d6ce58a9728be007c30f8381064e2a4c4fa50ab8db61af4abf49f593ea2a6e1c39538952706c420599d30786518c47888a127e609ac3684a3587020924a2f80ab14aa29245498a9933a660cc44f88e92ace0c1c51a4a93803e106420d8a0707b6481c51a8a9313d205341df90aa952f105420c84c309221af45428a9709922a0a542c4c709962a12249c49314ad2a5620c841b29f6162c119881d0601295e309801504e928f620c841b29f6162c1138811080d28de2cd8a94940f106420d962a940b294c0d594fa94031b349eb47d784564f32249c7d7082a1064a2f8a0131b6124c35e84c3140a295c54d8a3711425ea454b4a03a8c622843684a018d8a636a3ebc381082a10643eb945f092e007c30f83270d8a29644faca4b13e728f41838a07003e) (ReplayFast.packedGroup 6 0x4fee00a945a8bd700542f54451802a1142232c01508c93bf600a8efca523005494841cb802a072a955c01525554fce00a949aa7e30054c5e53bd802a640a9dcc01528614e7e00a9922a71f0054c9040c5802a03129c4c015293d4dfe00a9748a6fb0054a4e5379802a5a0a9bbc0152db54db600a94e0a6b70054ab55359802a55ea959c01525654ca600a9328a6ab0054a5e40bd802a02f2985c01526d9491600a9244a5df005497752d3802a4b4a964c0152591498600a9260a44b00549125227802a489a90dc0152435008600a80208c43005431052c58ac25cc2502c8f911ea237c4748a04a52b05dc41e87a6a4071034b80802d27c1059e0b383e0834f09440d34a7f94fe12524dfc235137d3afe2b08ebe945b20dc51644198a3a1062540c6cf1501290e1fa8a42884300b421051e18792594a37ac6170de9352612c8d48a38f20f4c1350c3909666ea855c7ad2f35428e31797be9cd709647354f9384aa615273fc2af324d071e2b68f9280fb071c03e4d97907a365a001c0031cfd3bde0018ef69ee7000c7b94fbf80063efa7dec0031f793cbe0018f2e9e83000c7a04ec580063b127e0c0031f813e860018fa09f6b000c7da4f9180063e427dcc0031f7141b600a937e9eb709349ad4ebf848e4e7a44ec24711390c6e3b3831a9be70f2cbdc4c0b906a4ef2470c3e911c12a5e292989695231ae4c1c48c584962312544d3cb2e9d29fe24c85bb08cd22f607288bc94f71684a8a4a7580063d6a538d51b0bc929be01695c094db0e1c51b4a6b84ba5252532c2fd102a08ac9614a5fa2320e348814a5781b64fea526c5a727dd290612c84c527a528f612a8a88945b0ef4c6b4a1f86f663f24a3c75b128d28460a680730349281e96588f707ed067e1278073033d2816aee83508fb71d8c1c447d98fb61ffc3ec48ef848e559c2d388ef29d225b40cc920693f70e1c04449eb8a8653524f4c55f152d279e3b8877d105d277694b8422938b36fc61885a11b6d27062948517238d24c6134864d1d7e22ca30fc02f0c3d22ae68e84cb15c922a641188150f1d226e3af8664912b00bc091861facba109230ccda71ab636b46d2954f1a7d12469bb920313d22812229cd09137a33ca20dc0150f661edcc9044198a42142c8f044178a3a146c28391e4882b167c2d485a51bdd07a66f993788347093412582491621066e0cd83c7078a31220cdcd2107922fe20b2c1950332406a043d6bb07ed007e41d96568037094444d96bc802b28b453f8453010e059400a85b30add0056043801b14fe114c0cd801f002a106c0d18a6d14de29ac0b489dd02a2139c8518785218a1cfc2488a7a8347021c53f856f08a5059604381e90345021e00d8a7f010e066c20b841908365514ce68931148229ac5328a7113ba05d441c84c502c907a600d8a7f0336106420d85710b1653eccdf8a071022089c2fd81e913f629ec53889dd077e5ee20d1ca7f082a114a00dca7f08a6006c2f499cd0346673c20ac015003e05a40cd8415083629b44ee8a6b14de054427390a3216a430c3c285272189068e2f484dd13f6005400f8169339a066c53f841b14da2774535817713820534b5981a314de07a444a89e726b20efc965889d14f5006e00d8a7082cb0544780401b8036019c0438839098629fc30c8a91138a059452f98f704ae287c4b2945d0d9e537406c92cf1422199c17a83872931006e30c8a570986066c00d80151522297c1c38085201d186630c8a5f2aaa295a30cc4c31521021e4ee8a752156021c00d8619053e295c33f80150c3e297c1c3955520d9187e0438a4102ea28b453f82510c3e28f453d461f84a2302c53285d1010e29040ba8a752156287c4f58a2d0c3e007c19188a913f60f5c45583b9149928f61e388371d02054453549eb81a60374ce28a64915328f40cd8a7f029a22a40d581b313d629ba455ca2d010e290451e861f003e0c8c20d83d71d52293453781bb11565422855ca752156295a947c84733614a164239396a0db02141604a91833629fc2704a33a7e21782043c087070a295a270c83d20d9021e53a8a33010e4d540cd900f138a284403989dc810f28cc548841708365514043923526fa13842b74087802a006c043928e946729d400d80151466021426f91fd8cfe1d62519c19b082a449c33f82a10336105c8079135146644a22a0c75b0a8145ce2f4849694331304271419b833627724d1c4dd2fd5066e0cd836731f64a1452f440b8ec660120cdca5722e60d9c30f801f033605941b88a4105124a520cdca7f00360054042840b22e6105c20d8a1923fa55140cd8a4d138a287c5369359049e03642e7817710c6224c0d08a6b02a228b230ec32d1345066e50f92c504ee06340cd8417083647f4aa29173143229fc00d8015010a102c52689c514da03642e7930b14ea4d6411288cf1e9218745325359837606c453789fb339e15ba985c0d914fe1b3c17a88cf12da0894c7b81bb036229c453799cf13f54b168fe917306ce187c00f9295864a184a8fed1fd14814a3e26f97b6a2e745cc942c377145948d63b18362a40f20d42f151fd86da28b28b9c36714be212c1e68402944f00a451349bb86ce10224a3c541128e26ea42bc85700f1124620a84190b7e12422a0c4e70a814476b1092512c2d44160a69352a0db4a54c134f0184a65cca248c6c50921))))) (q (q (q (ReplayFast.packedGroup 6 0xc04007829a9cf362ec73c882506ce205c3c84e799d820cac13b83671dae39d60928f0d0c82209411e83631052207c11b872b29fe0c8c19087f100260ecc13a82d1002a0b04b3f889a9c2f110c70b4e5386664e2a70ec90f126a3a926fec63705624b926f7c073016d37b638b8f3a9bcf379c01780291c01379e73a80271c2937961a283129bbb175c2ec8ddc946b196451a4de383324d8a6eec6570891245629c8dcf122a56aa6edc4e3162e3d0a6c9cd9306f20dd45d14d9396c20ddc6404d918066058a694c6590d01313ea508f2a988359ec2334bd3805e4e625e7c90b2739292e0178a4b02bd2d4e07d8dc29677174c2ec8d16965b1d24304893a822f09042e9822f0bb2045c58b8e1c93d338440cb8f608fa749f401796108427032c1094125ace227a459d8817104a1e5ccb98b3b31763c540928415854e382a092c7d3165a2cec78a8129082a04942e985d716a63b040a68c451882157c7be995b1c452cee4f48781024a2f4c59d89e9179e022c5a982bd0bb92f3e3e98b2d0baa174c0928817045e2f3c9618d87048208f411b8f4706ee2d4a5e9c2a113d218cc9fa87d313d20494120823d045e08dc5e78781165a022c5a985dd06f23d1a5e7c78313d11056ae48b3b179e105478a4bcf847a59c41178bcf17a62d4c4f48241046e17747118e89032a55f22eec7830bba39b40ce8e008bbb065c0cc8e0c882b59c45e98b5313d2590c3338ec1082a11a424085dd032e387c70d967d1bf917764f496431f8e3ea4b3e8e52882b3b04b388b530fa6105409288290e1e17747dd8c4f165917765e98b530fa6065c70e85dd16592d4e3e9812516a5313e2e985d9029a5e0462284c5186d31360258eb68bbb1f4c09285d30bba59ac0a68c4497a756744f44b3b8fa604942e985d516752f3eadc89e896772f6c64a859b19251f4e4f48b3b0a26141c3e98bcf0f0218fcacf8e88979f2cec2898ec08fa71f4c59dc9e92c86049459d8f790a52022c7424bcd9e965be259dc9e92c8618fc59d959f1d092cee4f496432ce23e024f4c817103e165420a89e90fe510560928415167659e220ac5d30baa10545e685970b3a314a5e6c5d50ba6105462785a3189927a609285d30baa2f344f48bcf17a610542d286b91bd92f4e2ea8c2e979f165c2ce859f18a61ae462849e9979a174c2ea89e90b3e16946db49e9979a27a409285d3179e13146184bcf8ba617542ec8c3d0b2e30ea4f4cd29179e591c5e9852b13d12f4e7498fc30a522f4a694c5110a1e3f0c5e9c47f1f192f3e7e78fb70a4e11fc7bc4bcd824a2cec3629678967704942e985d5167658e46224b3b8ba617542d385a11bb92cb609285d30baa347468d859b17f127a674985110a4e3a147cb8e74824b04942ca9660824b3b2c1ef96471d96080c0a089e9179a167459685d3167634b41ec8e4f024a2f3c7a28bd30f1a3f1a5e9c51d0f063f3a5e7c5d31b2a0ddc5e94bcd965a27a476583b70b2a174c11782370baa03441ec83df041634946c88bcf06ee2f325e7c5d50ba634946f7873f106e591c0a08bcf0a0e3d147278fcf0f0604925e7c1410baa174c69285d71bca2f341289652965b27a476585d50b46165c5e78d29165a0f7c1ec8d929a53175c2ea83df1bcd2f3e1ef8d28965b3b2c1ef89e90ab6165c2d18ecb076e1754596947306ee2f3a596c24109864ccc59649e99cf23b2c1db85950ba608bc11b96691bc65aa406883d9041634846c689e906ee2f224f4cd8d0bae376c0a0895711f2225c4f48bc8ad530f7c7654de387be378ab34c5992d513b2e2ca96689bd716746df4b3b8ba6175c2ea8deb1bde139c6f14b2d8bb22cb42cb85991b92131c5994b2d8baa176459684c71d952cb659685a316755b560bb8f009d33012c0268e98ad871d7c3ae8823018a55fab59c5c12ad158d639f85a90fa957aeb1a8b4b077a2d3235fc6b10d7e4ef24a5d5352a01159629c8197024615944a58855126a57aa72ec7170c561f2c3448749133a493408c8e5cad5b048c28b84ee8ecb1d940bf855090eb23ec4c988330d9e132cc95958910ea1beab41c7ad2e81597643995c0acaf1d843c9565382ee3a0253dc1b314f542e686392052171583612b80feabbb20e437d557b8ac25e4a9e1c0d9277524b62d093c2910f095c06c88390b961b3c496892711a2221c4c892fd05ea040407f95890df6012c01286890c4a0a9c35589851316493491c886f10f256ecb0c80792b8206c4b39523f9cae48fcaec48758d4a1b3c12b80d911fa23d444292cf020203fc97e82f5004a0a9c049864d10e913ee3d884fb2dcd55ae31c97c4a76f16ec0e193b6aaa318cc3a84d059a0a34242ad8d0280c30184b6a540190725002aa7d3f304154ede12d93b6a6a309dc9a886593175550e07680208187030cb89552981925c4aa8dc7f10e525d6c9a553c383664f0c10a97548af706cc126857aa777132c12b93ba8ecb153ca80876506450576000800902b93d467a88436a9f7535c38454e1b02a646cb9e4f3b8c5e3cec3a354d7904620543c854bd855a5c1413a54b382a20ddc2ae81772eda0fdaa54c3df0421527e32c86330ef649ccc82869b0c41527639586410a760c84009828904e919ce33a85ff0ce53ade0138eb6a937196cc744015802a65faa4cc0153319525600a99b6a8b70054c665431802a6532a0fc0152d85) (q (ReplayFast.packedGroup 6 0x4444db498382224baa489c11125dd23160889272905f0444957482d82224982388c1110e2120a6088925e904b044441742438222090a40fc24b078a281c4624817902e207c64a855f1921207e2b08c98902f2d8c5b2855b16cd1c1e9de87928c8704440f987108bbb04440308444800b002c00280b48bb321242b6864282bf047c0e9815e8567185c39683650566506a2ebc6ef251904462eb811132e659c40888817104a4f743cb45d7ace2044440b88250bab4f743c745d387924fb2286c6170c221a0220ad43b093a5a44489424181f6488211ec721062908de0d9999c845f61c42ad8561176104a66bb855f174504963178e52822f1c5c1a2970724ba5c0a088c5d30bae15bc20a8111102e20943c94111822e10544168241047a174c2eb822f046e04446828f46822304443c08f14822f044478a87811e0e045c0ce882d0ba6175c5c38b8d0ab62e2208bc5d302223c5412085d9024a4e8c045867f022e5c6c2714125ac86387c0888f15105a1774700850d170d044620a86671d82207c0928f0d2c8620a41208817045e260c0948f451e7a122c23e84891c7e3d0c088870716623d32094c22f082a199c760881f130604947869643105a09040ca81291ef2122c23e8e4f022256947db41299fb20a9c3338ec1032a3a64013807910ce48e4b0c834510da223413b882d024a3c342e985d50246055c09481d10c4a171c3f68e751e6504a60ca8fd9054e3a6401381292681260e20a86671d82207cae58e14903f3f64b2185d30bae260c2b7881e930700bc0948e99054e4cb44c0886f121601e44dc81950a2e3d1240fc02f105a383470f8e232c62260c7014415882a0a8415d8ec1055a3a8c40f8f150c5200bc20e81291d121e14792852d298e5bca40fcee7082a0aec78a89e91e3a205c4148709105a04947868241045e122c087847d1df21bbc59d4415ace21052345c7151d851056983881f1d82105478a882d1efa38540cb8b5d054e62ea20ac81f1e2a18a462793071bce108ca62881f1d823c5441684150d16340a20ac81f1e2a04a420a932c93d304942448f0c903f18dc13a803b00264c1c6278a6f103e08bc11e88250f061e3468783d927260e244f483650e260c92687c22f0482043c1b385d70baa13fc1db882d024a3c342e985d50bb212442e38ae51a3a343c1ed84c727da33d240fc63704ea00ec62781251e1a207c40b85d3045e08dc2ea82090f065f7c2e34a6f848218dc13a800f260e313c4148659282e0c0416686210e261e0c4f4c82d1e4a39a4c328ee6905b59c44168a6f189e39a46ec89e90bae17547928f071dae14949708eff08261c5470b8e0b05724f7416c930705ce3c547088f1c9c2f59c4783882d189e39a46ec8f250a4a3a82708ce1102523b0c7594e1192064e7477348e1837223826eed739142d376653781251e1a1fc46ec8ddb8e5653fa6e5d9351d6d0ad615a962c94df27a46e58a6f2c86599c79a4a6f93d229bc76b4dd993d23b5a537cdcb105a313c40f82371dc2376c1d98dd927ba0aec31b930704ea379c00780130076377429d8f9f1d263f3c72f8ed11c563e34207804d0246077c6f4887314dd376640f82371bb60ecc7708dcb024a3c3470880ab1c2e3b0401581df1c363c544168c4f1bb23f3c7688e2b1f1a4d7c209812304d6024c74c93e11371386e4168c4f057265cc9838e491da23e349af96991fcd38466e5882d1d0a207c11b8ddb0766372c0928f0d1c22122c70bc48905d9384678a8129105a313c6ec8fcf1cbe3b447158f8d26be104c01d82e9137252f47f389031d5a48e476182a72a321c4c1a183209bb320b439586411bb1376e7708dcb05b6376c7928e3b317620b4cb982691d8259dc2eb85d90056384470f8e1b0826048c04a8f0510e6214c02280511c2d3846c5d8ec12cee3a647798095082200ac1348eff0246214c4398f049bb7372c79287831059376629d832100260e1413a4dcb9ce20cec770482d905a3b6a4f4c82d0482174c2ec89e906620cbc6ec8dcb1cda4e8c76093dd011619fcb8d8dda9bb33a4c6ec8f2a9b971e0c76049e9860a20b440f82371ce20ccc6e58f3907623da4b2199731eba384401387831e2a62ec09482a700961e147b089e90a1a01e443392392a320c1c5cf4dcb9ce20ccc182882d048208f41178237104a39e41b08f4f2c8619047a28ea51e2a1e047a3850d1b963a6c1588a35001e09d26e5c82d2c863d146e589151e7d3a9641683331e9e3f6441682e51c7e00ac0928f0d2c863d143f885d30baa171c0e88ea52b3a0b9c79e82d91e9a145cb4c8eb49d4b09dc0948667105a3834153995b1e7a3a5e16093069cf339c41998e791d0b65cc7924e799ce239e478a8e850f0a62ec74b93071c160a9c7444e979ce262ec15095cb1d133c547058ee71e0e012c31496f525ba3ada742c3331e4939e619987831e4939c6734882d189e3b6a6ecd4a11e9d20b674496431cf218dc9ee882d1052207c12088171c163bfc2098ea51dae1cacb478e69066a009c0918e711dc238ec3c08f071bb24d441588e849bb30d9c11e882506c63a5c1908269009657841ce88671bb23aca752ce89024a3c3419583291cd23eb47704e719d1239e431b8367103e08f411b882500760b9416d82751ce20ecc158832b06c657147934e8986ce209440b85d30bae5eaa742c2d904ea) (ReplayFast.packedGroup 6 0x2eb46cc96b518514a6e3b09986936f210494d9575292a48844db8014b12f04340838242aa8355044125871a7e2260ac32c84729296186394813eb0bb1b6cb8b5857a77a5b043ee8824b0773a9414d43a187423832c1cc81d0ff10acec0f82b30a0560d6395930ab05b09dc14c93519d2a4d42bcfd5350cae5e7c2235829ac7a54d4aa2494b929658f2a59c2512965609e4e291469df30c641c449c5938a3be461a859b1b7560666478c8b0b4e2f5ac05c1cb0b195fce6108d86afc308c40549224a89300b4a248420afbf59fc2e357cb8a021242be3c3b3038a3cd41d757c58b4e30aabdfcbd716c2323c6328df319155ee65b08c8f18e631946458c8702ea5a1a9e0c83527815ede641837118e93f665038fd89c233844c8b8620834f05dc0d3579b87de090abcac0150fe913462689700af1f56743c84fa9854e3ea2bc1c0a50396119aa1dc68d01321274766943aaeff38c499e5775824237a2bb6cc8109c2322abb1cc6519020da4639574f908e1e3c413974e9f7701847dd8242aeab42d4c8f8e00ae9f211c3c78ebd10363802a79d4f32c795d266ba84e11b515d068a49011054e436a5acd5eb16b1019603293f2ae7f21043fa48b5916a285ab9cc6290c4a4572b99cbb917462d3c8f08bb2ae63093c55f55178ece0d82933c23924ce0c0a0b6d51702d926d62d989b4ae5f125424c85b32ce95c763b38364ae0f14b43e9570584ba5b4a5f3d70517ce2ebab82d795168a05545b55457876a1ecca2b56f589222eba867d399219d5bb63948f3cadb7208c40a87928f6f1ecc3db93faaafb57cc489482f905e55f211dc82704761552b63c7b307695a4640d9690ad834ef43c756a98b4e60a29c2d3850f221d8c14f56918d3e1d9ab3fc7b92e7d59f603f8e9eacf7210438450f38c9a192c8795679838a090c09a83b4830f005c0c35677a5065352b38ce0b268d53ee42394fa847f08b411f810eacd7658493c5669870e497a737c84b1cdd2f9e651814d17cd599e12d820aacc300fcbf047eb8fc61faa085c10b020a090ab29c05b0539591e64094731915590e1c49980ac7320fc357562d8bfa120cafd56118db60fcc42393bd104957869a8829c8ecb4aa43b255ab8a5239e2ad2ce790a5a4d9aac5c13f004155f63d98620aa8352043b48620aa7734345dc836d1a8d54b600c928aa97b2b7c550837115b5527ec8f856e9b1f094c6c7549b84a62a8aa3ed3f9102a5c9aa3ac01529ad515e3db8620a89720fcb4154338afa59d2a0dcb3b268d1fae3f58824a397472c294852b237d472e8dd852d23954f8629390a4a78b14b429591e6a733148c292851f23d54e2e7298444a6d35fcc60e535faf2634da3b3c76b0ece18829aac69910494d063b9877f1049061e00e8186a65f04fc8364d0f9a1e07f40fa8fd8825304a46bd52efaf02662c5d752eb8ef21e2c41252dd832a2e0a959cd3706da2e8a731c1751cc54a86221970f0a964a8412152afa4364d6c054529b903220ac3845273a44e5b8a934d37f076549866d497f71855497e9de8790a4bb1004201822b28e948f633292c8a4635c54b895221a9ae55fa4e7c661139d431641f87f4a17708cc115820ca16b206c4088790a083148c0cb96f50c3e243400488711d6d3f9e4558d1e9fb3061c1214fcf829a319218ec31d0c413f1e9de89129f87192c3374fbb8a96110a337c6290cdd3ede0098f349f5b098408a4fa980961934ac54f9f80b260627cbc13100413e363e487cf22993e0631f998e9efb3df47c08aa102aa2a727c0c14f02a22ac27becaa915ca053455e4f79a65e57e27b4d2270aad3d860e5858e9ebb08b411f81149e9f48d49a24f4daade163cafb881d32b93d1e77e858a9e8b204c411870c9e87103c79c4cd9a266078482a44f18c121a0c278857108cd2e2667b8b8906e2336279fd2270aa13cf63b097a49e7735cc2648d7c9e7357e46f488729e6b1cbc19145898b123cce34c84668b0f161c4df4f2b8d1248f2793cacb098e3212792d83b160d3c765918da3098e36fa78acefd0b213c361d582d688370fbc20d88249e0f4b6ca0192e088c3072c23080a89dff342c68084c51a113be62d38599185d3bce0e481c500413b9ec3094629dc3211c33f93969db70e14a294ed7ac6e607a768c073049e0deca198f929d9715840a88377107a0f14be34ec184363afa16ac2d50392515a75ac631316d3ace1ce92da9d5b210c2da85f89bcb0cb46f24ea580be016c1214ea3898a2aaa750c13d0e6a585274dc7152d592d4e0148b529d33189c9184e93ae7a14024b7c52d12de4104b7941f383e6090a744c55302fe05a2742c0330e2139e673c8e85218a149c85a4e858a1e144485d4e79b0ae433a73ad5352bc60e149414e718146090a737c7632efd39b6125837703dd39a612e81c1079e0822088c3872aed018608880609cbf0444a4f4e538222526a4f3c11113cd393e08899128d2304443484e3f822266aa71dc111334938ae088944a9c470444bb14e1f822249a2102c1110409386e0888e6e9c2f04449e24e1582226172708c1113219383608896c09c170444c874e0382226412700c11131d51abe08886ae9bcf0444b634dd982225bb23ccc1110f311cbe088872e9a1f0444a964c99822254ea627c11125652cee0889540966304449aa4a6f822251f2503c11126d127a6088929a936f))) (q (ReplayFast.packedGroup 6 0x175294acda5175e36a494a8d748b0f161cc5159fd86f62e1acfdc3f1030a49e4a799961312d4d76cfb935cb3f3485c395979b827204d4bcd8320b3ef41fc89c833322214c8e99198feb3eb575c8435843ad3243f2af8d6e707c139f629185092115069e98380891cfa069a92ec2d924b9069e4f4808901e6069c8a9905d308644b401a93af1c924fd4cb9918123065ce4308918533ea14b42938515211245fcaf8917ab3eb65cc8c2802d084a2434484890710f625e44c495f922060b648a099eb92761f2c268c6090e81069e98393dd09a202240d398fab38f33d45c3837b18cd5de65d78d03029a30aa268c08901e65de40d399b11c9227a42ac84d0b15f00542e35779834e54fe01a953eadf747742be801d2b6e119aa9fd3af27ea19043ca4fada262449c291907e834f3eb40d353558ea24a4eba88e02a5031a549aa4c47988e2af42658c4494d70f645354e51867646820d3d3dd034d22f69498bae85672e9484641a7a60e610c1c483f1011254fc1599973034d136679996dd0d5d0acebbc84d910924bacc578466834f0e243b180892a7e62b4b7d97b5117a0fc41b398433362019c0d3855925d6394422c856f33d654c415985569ca3613c77f8467276e5fb4aa483c507ee23e444b97c9029a069245ec3f11179069e45480891ca266c41c487632bbe621c1b380671d3e0164a808da5034e4a04be44e51b3d63942a44d05922ba522488052eb8d2a1a649755925b38e576e017802d20893eb60448e7db15a00d47d64d179a2e649457184c515d52cc612d939293d365fc6c9999319e522f673e8b3106c9069e6d68d751b4a340c5d783c7034d1b86b1f95db0dc222f2356c2050d5a27a2af0d63907113f4e35795e0966300cc5988fd2b3e71d3c48958438112392498398429d472ab47518aa6b00712ec25c9531045608e4c0159f190961d8cc0659ef912e067acdbc69b0d2e4d02708c379175d200e4018e1097c7306ca3f8be2b0af20fc92f55c38d82615a7f0d5c32a6137b62968dec864f0e947f08326ae8f0b34cdb44d1a26e4154893912d226a18b43778d7d09a25d1c7d259aba2ae66ac84659e5b3b60bb2bccc4dd105611ac2e399e52f3167b62d285a318690eae16b83ef104a0eacc4b536f83824dbacf5c0591d3d67a6c5092f90bd215bccf285c6b3cf42242959184b3cb151c2c09896b3c70164b8659e1903620443c759dbb3b657da7d6d35b1f59677e411881d0e6e4de2ceed14d210214b489d58af8b6662bacedc4b72ce95ede34e8496a8671254a198498936b26d424c4d398a1e47d21b7d7b706de34e41b98bae9c33386464359d9a27241fc2969126b3af62cc2708c189663096c5985549aa9230c2cead9d3054a632ace9d07721ba145c87259cfa24e41fc28b912eb1db63b4ce791570a4e46429aed0552272449c9ae9110b0af20fcc2b59cf8a4214748ac59cd981e31241de8c1c9acb08b41044c3f899613246b24ac1987e2b042638c50b3974de425f59c9a6520c0ace3d0590056420acddd05d2112077ccdd59c59036670640e8664b37f4c049a859bba2a644648c2896f211166de14a8620b3671d9c9dc494ba4f2607c4a54a89aa6a198c54459b189be0222cd7d145232e0cec846580d87066032cd6c2290411106e423841aa44319fc91045d78c4a175a08bc339022d37b61998decadab157cb6a457b8b3615ea72ec3311cb958d61e59634912b145c44a52c584a64b12c89c7a9335960de1289836a78b14949e2496f805e25ba0afc02b02bd221e2658886a863183ca185699805a5a62982d9131db10b56126930481cf039c16a52e989b64ba29f5c4c927d501f63d8807ca6a309dc9a849318c4a24c207ec24f01f9274e12389d2af9f1324be745f5848e17d26e1c0291b85229e1e588a6b2eb1a24517576183825d82c1bc6cf306d025e13580969d0309447404a418d9a290210bc24d042d3e6e3148f9a8ceb0aa433a45df8782177a9ccd283052a266a18ec1c50639433e28d90cea3cf479c9cc9974a3cf479c8f4852b216d373e876916b1b9e4632867c521219d66ae28b91869c3333046ba8e191a7d61863959860b34b1e341b1599d83625452cc9c37b1705663ea0b800f275d662e521998ab31b48941b0598bab0635faad5cba3029a30628f2c5132b564792cbfcd9318c9658639a975b25b55f7616c97dcb29b0b3c1da49b78cfe1aec4db4b97b26a2e341b48b96b26b0dc41bb8cdcb24f569c1b483771725648e6a18bb506e235eaa3ac6d50dae51d218ec31d0765648609c8242b2273a541518e06af67606464593ed1901137e26f97b2af6f5edc5b1590f82563ce21b7c37b06de2e5226fd3dd09bd3ede7db8274b21b2f5c64783c919013a3600e81c91d1964164238790ad636414b588cfb077e355ab58d6b1078a33b2c82cc232d62304ac75cd7b316663aac81cef9075d63f61c383e09f1f092c7c758eb9b7e27147c758e9863e13e419058db9b7e2ed46d48d7b135630c27c7c8371f1d35766df8c311af666cc6ae58cda6fe4dbac5ed31129fd357661894551ab90c76168831d076162ee9138552ab4b020490d92271676155a9b0d3f10f064d82a4ac841292a1c2436a801511514dbe05182d6a6cf4d9cad2936f1cf1137e26f8758b16f2fd467983c91a19186630c8d02b1472cec71d47d1906a1f442f256b58ab2) (q (ReplayFast.packedGroup 6 0x211c20d8e0c85d719fc17583ed268a3b62175c67f30264d143a58847263644c43ba98bf0e061bfc348938f05c20bac89758bf8cfe604c9a298beb02719fc1b5981285ab31bc6308c6d1412282c16a8bd4b027604cc5fc74b2e7f449c89b86e927c30b649f0474b8d7a19fc3a587752aee4d14062867b0cee211c8928f270e02106c48995829e4f44dc89c91250f96403c26f912d317e49bcb9f99191e4d031633b867f108e1e043a586ff1c060312d05d14d22961f248a34b1583062c52c87c34516f962de7ff852d207d60d682280fb2111604e1739576a7c3403ccba90fc962b03b4c094ac395862c5455b51cba40a62da850d1cb21424f848535613805a584abf0c02d250f1a24b094f259e4a35ea3b3d28708450d761af835d0ece08e434997e0a1ab08e4bf04ff39fe60aa415190d4a12f0cc419d9096addb206c33255c7805265aaa6dc2491555516e12b824d15394c6e35e945aa25f449c76c900f21b244b482a90fd081a382c397802900964c6c897990f2221516e2ac874b0cfe0b023a5c74b2aea58ca62dc5e1245a5834aab80d918b53d1606680bf2771386630993448e971d2c20489e91c323c0e33d95c69c333864a6d84db0e9538663a584db0e961024426929f24d660447a2822906c638640458fac934b382c27e474bb0ca516c3a58847134a2894b6d9834934b1d2c33d89a526161cac309836a934b2694781867b30ca68024d2c74b108e269438096ed144a60d6357836aaddb1d2cb7688172e7a0daab76c9a50e0219ecc3293053401527680982a321b9269633d88471e8a1e4c4d2822e8e9761943a5945ba9b61c04a4e945aa9b719ecc328847253e3d14386933b2f7a60d43c9545b908e28943c986af28b6682c14c549d8e0209dc74a88470ede397c701841b316a4e3ca6d93cd0472527495b474b8e9644c24d2d865108e1c3493796ed26151d2ed02867b30ca211c97293af260e003c89389a534261c04d088a250f261d2c357945b28623862d09c8471e8a1c34937879326165b5c3948955045d2696c328847134a1c04d0887930ec208bad08d3050cf668024d2d6d30452211c4d2926f2dae683ec7a822eb41b00ec9d75a0b859a62d245ecb191b52131c6cc422f845e22f2af5c4590b8d2d66af58b5917560eec5d053198bfa11f4afd504db39a23120b2d319209a0592d04cacb1902321451e8c8c8f771a6c3dd583ba6a260ea7f4d91b1fd1681e94a83229e4f3c9c64556e3944a63e2368c8251bb21b9a16ac6d105a905968988165211946fe98d912ca0a31d2c8508525237d3fa6b9e84412dc6197c1b147458e8a3fa415482a320a162d632c98b4b40b2d846458561190d47361149348950b2a142b450718c6e34a2826c19d03323fd27f6c02900e9222e314862d23991d2e2908523214d1d168388fed054e4132301c74b0c061d120adc88b02b5680e326995aa9b7505c00c94da8d53232c35498f4b4031dec3b789131c065542ce6c7270fbe5542cd3c54f29a90daecd3836b339967fe26f8ae08a9f49e4465854f0aa2198435459fba80e0a5ca9a82990306645acf4c6cf27ad67365b0836d18e50dae1bc836b172566b609c83b2b34f33545c1837318c962b694a8324afcb0c8c9549982a6d333b41de8d2ca40b5f946bf83cb183142e65d78ba526d12a2ec568da8950f4814545851f150d2a2e9028a8b21715d163bf8e032e89658e85b90c10a1e431aaf8d56f2be1433e86791e6967f2cfcce68d8d0786354abf2c3c72fc965866bf8d7b0b3235e2496cc311b6e24b46df5921991e0f245eb58a39b5236ac6ba98a31b3162b67d28d74842f085c6154d95b09e0f14aa44d579aae0f046ca5583ab0663546864b418b2e168c6dd419b833635d259fd9cd07920eec6b54b2b96822cac59f84c91ba92cae26284cb165548f6af9923cafbf5f7c1f058a3898a26f2500c4c514015d163dd93409f1f33d46738d211a3a2fe452187a30b4e3e3aae1c6b32b8542b62918509215935663728d58840308c4cd641f9840207e412151e5a3ca44d2724ce491a055b6641d8dbc80af02240658056ad23072c2c9564b9d46132ccb1553f9dfa163aa71c6ef21254fd641196909baf078c0814b41968237c42638dd6a73742048a6833322254d9e844833b23094d76017939aa52b04d4c9051e58dde44da74fd081227645344b791129cf34d9c73c852b23c9392641d860a96d32124a7147a7871221243b1878e8bab318ca398c6c87530ea45b34587904e20643c843a996862d745af88a116d1015e02b8033315a05a202bd30700ad0dbe63184e118d9069e68484e119e5015eaca80568107420c287908a80af392404481a7315a137426b8057075258942b7808331f60dbc97c98a1006a4ebc9fa87910c22206441f96d933d10dbe29b992506de44dc83f9139224e109c48189351d3644bc954935c810702240d384dd09ae0ea42b7962500ae04343c5838907da101c0d3810d020e66c401a93f51d3e0b64b259745140e020c8db8586875354fcc438057034e130ccd8806706ce0e244258baf0baa36ac6d48da51a8220e43d34057834e0fc494a856f030a625c02b973d2506646ccb0954480af0fc40d392950ade0614c4b87630f160ea402b8e9e87530fc4cb097452a8a5c341d4938aa52b069ccfd953f310e669c0d384c300ce0d9c94a45d58ec2) (ReplayFast.packedGroup 6 0x4e065b08c81191a5e6c62c537bb192144cc67536782d204bc1074f8f800e370a043c2dd010d0336bad8dac817f02fc0668020810f0ba40434d8f903a4fe244acce519e60eec5fa40879f1e044c2619715010e1564350836705ce1b1444a92312396363cc6d50b9a8e642e26a9ccf51aa60efc60e4d8fa8e6363c6ba535f9a1a33cc684937b17e94cbe6bd935f17453e3e7c78785010d03b625d84b901da623a7c7c2e71f1d363e6bf8cf31b1e2e8a78ad34d2c82185c78a52d799ea51cc68e51d78a864e027c7c0870ab20d9c7c795c72d1e4be4c0951d5a796646c92297db05f93f9e01f95ed307d3e3e04385590d420d9c7f38f9b23aa3e3c3628a472b0547563508fe71f3618f404592e5007e57b4523983f070a603436298d49fcf18f424186c51fce022c97295ed148e0a84ac18ca2a1670ab496b50b18336662c3988e78a153149c85450ada16614a48ea4fe7842207a4c50819b1d3d3e3e17386c50d423e3c7cd998b316665e4cdd963709962714cdf4f9b9ce2085a7c7c4c3090607a4ceb8e9e99474524808913b3406436a5e3d36722812196432961896eb591494e812d06c915de14f83850535021e0438113047e328c36285771d76135c3bf92928aef021c17386c52e2a044c44a923109861a841b399e10766662c8e88f8f090611b42c88576912b0b9c04584832ae515de4e290b10aee56aa10bc9232292404487f913b012618a46e1408785ce18f436286a106ce021c39c8ebb33224c3444a821703a2084424195831246452489d8e711f35085e350998b042e4514856913a912b4b94af682a11fcd021e65182e70d8a1a841b391d733c2021c0e89537112929f67fa9013201a25bc8114895b10e29f469c99af273642048a69149202244ecae38627032e22548a1408786ce021a43ac7313315021ec43819b210245148088f7d174a065c0438bc717922f1443a8b74a3af0b9c31e86c50d424b9401f95ed054205a40458131148e3f9eac190db12464524808913b0c9a0094a934ca385ce18f43628ca32e2a5c640898a9927f20ab440e93290906640c236998b0b22609a651d3cb05ce18f43628fe7265e475c18082fd28b24ca415688a90e52560c651532f85ce3f9c9e598eb1d766644395930d3316328c13782ad05fa08cc11c932e99470e2493c8ca2b1d70b9c7f386a106ce678445482ff06020ab4119838907660d4cd0e51d7846608ac1044fe7a79618f401f95ed05fe491417e983f104608e4cc8930d0aa6560c651c22f09c62c5c8eb45078a0e455253ecfe7194524b6a398d748aef5fb49f68dbf125a30c46db8bb531d615dc53e5a1db31647449cd8f8eb07f0bfc92282fd104620748368131307d603eadf8169244a04c41b25581ab026874c078c34b43b0f2c1df8d60b2f335f46e083c918652e86cbc83b9078e2e82d0dc0951b856866a9a82972e2e016c2605a17959632342658c8a9d473a8c5df84c917a168563678976a3d718bc8f55919b2322092aa1c0e92a85684e02d84beb4230ee46064665902a1992d03c38924f208ba10bcda91aea085c6d659d5898a2aea52cc24f14b1670ea4e8552b37f3e94583580d9a166034cdacae109963422cccc1ff03ee090aadfc0112b7d64669a886e6b1b32c2c59983c9157962fe054922699472b9467a8ca31a3e0954bab58139b5235d46d58d49163160365c18ca11a1633ccc1b8cd48fef1b0496487f6afe31ccca9b57c199f633746538b8d306e34aabd9c7ad336947e65918dc10992368a8f5c09316a547a6cdf829a98e731cc5b08c8d190260dc62c51e39b5a30ac2d08da6a077382c9a64419a3f240ea20bc417083140ee8f1851123dd3b5e81d902b0a2240ca69cd8d91b1a0ee46b54417882e34e42938ed69a73105c69c91e89aaf47ac6ab83c7077235c2badc5991b4d4da65d78c8700e62c628fbcb7f17220ef45c051eba6d233ea398d637303e1cc220cd9c3083247ac28491f68e630ebc1d687312eb5474e8e990b0af370944babc6cf27c55cfe0e1858c943311b450c55eb992a138464155c7b03e58dc96d4c139826314e19097511c9d304e1d997c704665d44d0343c198a60f0460955a795822afc2648c3ca93b206c41188272a81477ebcd83229daf14448ef47679dae573a1d3c0a7074e0b5a353c7670d4d4f86684984b19e54c6e77e8592a56730c42638c28a3576434bd9510f8d121a1c887512f890a5f0284cd12f06720cb484c512fa1660cac8d55007ab9e1ee4c0f4ff3a1ba285c8a74f27a5921fd2738d057228238fe07d90109c1b16947d2409f813e39c263cc4992bd612523ccc7612ead031635e80c48cff5fc438440c58cfe5e1c062467f8d7a031426d80c50cfe1e64638c67f34192d9e7be907e8f33213438686d524de26d400893ae8e8b151471f45dfabee0bb216ac56f2716155a062c0c505aa5cf4423876333310b5635e80c505821ba416a9345226a449c80790d92086571a16ac0c5108e55d43c8870928ea1c2c26182c126361ba4abb83cd2ab2022c5b382d5293a401c16c82e529fe3fcc3a287290d126754b0942d58dd20ea43cc82d506da31d463885df18f12d9e89393e1226d1eeec258b968f3331dc636836d16cd1d2ead3992725651bfea3a879885d70e9c3dd40c585d60fc43098763246a05f43a587010dfe0314423980d0cfe27a4b9f8f268e97)))) (q (q (ReplayFast.packedGroup 6 0xccc829549b84ae526a79ad5811e696756293850f231d4f369e6965305fd671680980fb20b166fe15390e4b3773fac153904aad775aec5a659b58a4642228dcc513237137362e585cf0ba23732cd7c47f010d66b698883e0af731af40434205802a4ef41025795807205a2b72d111224a0cbc83f558ba25643f4b7289b09fab0d147ea4915a1b6245489e4d6f803a0c7416b4c3f987e35ba332c8130cc943c68d991af20d665b487853f3a7e6562a4e9c1b113a55c060b495a9335d3b5e8c485152339106676b945932b610628d2c8392da935568d297008d671acc7e34b4397ba15845a14c6398c231bc1de8c62983f307c1df8d54aeab355c2b08ba0ac37435491a4643846a190a867c559219d2a1e2ac8a86864f028c19343a190220e821d3c69d074d1e6642487989663031c598559187a2586a2c4c0a50b114a8602c92a0947f20e451f436b86d65ee2957c081255d3d462078f509f6f56447db45878b0e5d52b34c84b2cd1190e11386429bc7148c6f14c17881e305a228c63908a14e669cc973c874320741d046cb907e5e5220cc41923311b2636486cb11650c6e18d8291293134eebc98d3a9e2b3c54308934cb17f450482e81e522fd55e62018401102a55e2ad3c231047262fa560cac12b4e132ccd65047a13e07940f19046b35b2b04cea95a6a63b024cae0931d058946c619199ad0641427e84f91b103c241aacd7c12d0aad47ae893905521fa403c89c91eb2259645e86a8360a8b7094ca2d590386460c8409c933680cb484c90a8065041d624e994830094bf297c8a0569bb126240aa4ec81329394696016969aa073645cc814ed79dae40e284cd099234966a6191831d06411c4601f8710b33f449489c8331222165e61488362b22f645c84a83352299645e19b83392101640e8929139067641fac1bd295063d3c1e25c84bb102a3c1a67cc83b07fe287c47c822133dd06fe0df80a8994b66d46854b8b9a4e33e466d8b8b306e3292c75d5cb010d63866188c2d0abe2d3a674cce920c1636e1539076b1ab232c3fe9a18b19f679c8bf40ed897a54d4076439f873e082a67bcab9186613246144ce9832e3faa5fdcce917f633da831d01d01f6418ac59d189211e14648ce51f3a18e47ec28c91f29e2b59040e18f14b063408c80e851120315f6e14597daa6db4db414f449fa246463c885849f22f13cfe0998f3e857f0afc02b58139152226ac06c0132c3b585430b961cb007671431057bf8c96390abbdc1fd03ea281a854c52b21515dde3268e438c52390aba6c64b2a4d5d26aa184beab030fbc18f5559859641b2922c09d245e62ea043c08723d30ae402b4e1b9c3608228eac2452bc538fe42493b4848b4f2c12240ebb1c203ac0778442848b4754c8d860d2e99021e043878d048a5acc12289a305ce1b1412280870c621a8497f87832b021434694924529420ba4c43819b163247a471f8922a48b0b7492251dba5ce404a783c22b0bf509161748f07048a46b61738a44848b3c1c36280870c621a841b382bb05ce3ad4340878d0f120e0caac84072eee09141149917045e46b48ed56d1abee600a783c0870f1a021c3c195810c620d9c1c496d102265ca4261848308da3ad43408d292a02557c78398ed340e5d22b68c0872b020e243c183672942621c75a9501045e604aac0c2bb010d302e81f8515206d056e0ad8078810f021c605950b85ce4bfa605c2e718154bd6647999f1915302e36280871816084c11980cb2582120cab992f5102211b42c889c5228e560416e83b2a91f542ccd498c298171ad436186c5010e1a841b390c310960e1caac8407048a5ddc6059a17235a5b4426596cf176e30cca478d0aa35b46b42658dc1176e30cc6f98d0a98175ddc8ed855918165b02bbbcb1f2eee322a605c7392d9e5dec2b08d03181630aabbdcb4f18162e0a8edd7bf23b62c7cbbbcc31176a36fc684948f80e60f2c80851dba35a476c0399777106a21a4bbd948eaeef3704bbb8d46a3b72edc5dc8b4f1706169c1e593d710124f028d6cab916462a946f98ae09acf132c2638d66a19b14b48a950afa15e476c866832f235941b683682fcafb70be49b643c187820efcc1851a9a3aa54d2857d0af06760ccc8d450afa13a0cc4857579b89fa124296cc73f191d085e96c8302810f0b9c10b86c5010e5434bbad0112292436c1538ca2ab570a84651550da396560ca66c25f0b8254329b3d36731854e06a6696f8a3d330ac6ba8cc1284e36aa10bc08723d2085c24784870f0a659210bc2ad23d218e404382170b824b94c6142178d8a085c15695350712472c1a99057222644f489d90112292103c026802d2df2240c16e964921fe5dd484051e9810e268c15695ab042e1b140438367071221241a982e90d424e04a5b82dd0c7a09d4523800f23d14e0604591cb27024e6c7388ae0a94b17041085381898617a49c081e9169e2ae40398a7c9f37022c8e84ed190925b022b2d1cb294a560a10bc6c5010e176c35082ad1da218e416e82e92c924f2cbad83890f0a5acc14a9499239647543949a092276404489e82172102450c8a2806b0a461592768c2ad0d8a021c35095ab0ab20b7417496492eb615b47cd8da5190e35d46d58baf163205dc7684f9bb1424be42f485c10e623e6abadc263313d3e6ecc58f9aab570ab43d38086a8b345548af851122b1) (q (ReplayFast.packedGroup 6 0x59eab80c83f0cf219f479356d9adb2631ab76c0ff2c1a5fbab6cc6330d8a5b041ef883f0cf24b24a9249ed902627b28ffc3df23fd359611a8d64ad830f7c06898c7274647fab5fd76f2f353a4e15d8e92ad2f022406255138e9a4a422e1d3f131890e7e1cf8210841f0f7c2e1820f3185504e3f995ab0f561ea49fd420fa826544c236820eac77332c121458988de0bb2107d513282611bca8994132c7617cc42185c307be083c3fc84d30b115166b8884249daf5164cea8ed6acc344dc82a9843224d544e1ef85c30d8a0344a8955aba16a1fcaabecfe92a8938f64af80231c79544e3fd95b9092d53deae094871cad213e4279396a9834bd40668da89eaf18443068f56a9131bbc3535429a55255bca89468b88261a2a9eac1b327a9444613b8e9533e5269e899907f20aa449c88889a722713cee79d8b06a58b05d41b692c4a80f0e1c4db540386f60ffa9adc05720354d2e1c194069f4b36f47d28d7ca583015c089464380ae4b02082c1050c86042a1b5c38306d54cbe1af872b0c411b4694086d0a5c71a241634a4f949e51a2540d84715014b5e26f97c9309e0dc4c2884df326a5f227b4c7611ed148f640a9838a41316dcaad4e9385620af406247679d261d9a8ffc5c5042147b6af19a13053d477e6cc84c9163142e635d8086a15710f42aa415b804e056a20cc419203d3ea61f483e51a6d3e6e6198ab9185228f460c4ea59d4a273a4b7cd9f01ba331220cc197212104febf5813f09be66ba09fc13f2942032c0898f9b04b610640658fa92e2a083c2ca813f2e120e14b3084dd098655540a08367215625bc2ac81a7265e0f1c2708dbe92df25bcac150ab9f36096c20c80cb2e2a083c23e82ad2b553ea62e287fa883304fca50813f1f36081c9ef92e3076e555415083672fd65c6c26180df01c200fcae580212b523ea43b099832e0215642228645083224b27d4c56f082e274a7cdc08b027d3e3640999889b0f361c5c6825119f53d36b4b8d9a9e872d3c1e48ba2827f0aec09f4f33a85253da731c65b2805308661094c08cb7196cc364d8b8dde3ea26c3c25304b22e026b4c35323bd084e07182129a9b621c2f498a09a8339e42f48490827f032c09f4ccb8a8e506a5e2c7cd1f1a468a53ed19b0f964672175c72f05d620924b7d9e10761164e012802b1fe913de315862523410a163f99365247905ee6a08bb102f62e4a0b3c64d050904feb8a811302ce599c241971502ce5c4c1ec971502ce5c4c12d989f2e12044cae582ad05420d9c598826f05b24d6c1c2813f09ba5c54b3385950226130cc4392f4827f046cb8a96672e52096cb5f81d10226137c07985e90f16314c09f856f0a8629f44b78f4330c65f8a0b3d5cb09be021caaa84f702ce0ab41b383851152657408995cb04e20bb426e99e1218a044cb8a859309ae125cafb96750d3a4824b604593898616542e3846b0b264aa425b998b1f3636a49f68d7489ef059cae5836709be0e140439555022609c426e82d933c20edc08995cb09865ca4b8a84f72fba4aa4cb8849113a708bc49644f79152678441f98f92db25b02267d6831e661fca0b3d5cb09be021c3c58779070a044cae582ad02ce137426b856f099e125cb94971504de0bb4053967509ee150c7a644f7b002155c27b8020899f044c26e856f2aaa572cb8a82a104e2133c2a18bc50b8e49844e94bc5ae2a43143d487af06424d2c65144cfae52155c95484cf0b8e12dc4e9d98b1945133e3fa96ec82cf1de41c282ad06ce044c26e856f076e55542ac95cb09865ca4b8a84df04e20b64b8c84cf13a6150c0b38e7925ae362c5e28ba51b0e423a5e2d473107635345e28e631889274e16c85572552274c1f097dd3382515a4e9d5f3113655f2267c11309ba15bc2ac97150b2a11ac6658543099e68941f044cf8226137426b83b70ab2130cb8a83d521564be426789d299970edcb9485572552332c3de97de9997044c26180f3125a069cc928ccb31b656048ff98673119332e8f6948893a7137c96b8d8b2172332c6e38d69178a31146a680dd13a568c62e2820e8feb205440e87f4b4231e54cc38750a697472c9a58894aabf394c22352f59aea26f46d44449ac7a557c2244895912a4bd41e29a109883012c6205a2f81964b02d16c2ad05b60bf27a1d013324a41648a7910130c63d0a30ec3450c3968ae1549126b4535e0c24b59dbb3b6125ad13c7af2189636eb4d815512593c3684898db1fe926fe05189bf0d363c32d12d2610b8d688e3e59a218d1237e2496c92d1b51602640f8db6a97752ec94151bba376270485257f59b7e612c6bf56d988d61a7a930c7b924c15a6e618984b183153662d28f5aa4c35364ab74a8ba4c22a2aa60d7f5184547c6a4e8556a3df47fc8f6d1f123de18ac8f651f18c4a189c8f852f5b012306240cc819298137e63158df89f1720f4b6c4c419fda00a47c54585ad3626e209dd2f518c9029609d80a50b0a31020b3d56f02cd687e3138740b43b33f44de8d2ab00702f4b94575f87626544c01549b8dd65d7a735ce6b29355fbe73597ef049e2c424b7d15d234644844b79092a9b7091ca6d5a19807609d2d03c2a723415fbe735949b174d03f603980fcad535aa4bf756ed8fea5bb47934c5b84ae316acf7c64d265966d68a999b522f91d96a808764b3cf0a24a7c59d78c52107aac0d04520d2) (ReplayFast.packedGroup 6 0x53c68156798436259c965984cabbf1b3c17a54df829a0f141a0433f86820cfc1b394dea9b74be46a69844a807015c7fa53d5a6ca577a964c62125921a443fc48b7812618b45a9840d0d12076c0e9802524921a9c4d48dc31066240c07a924d2dee1b3c37d8997044a04740248de884ff22dc13f52d78052651a826c2512805167e2cf93d49d4b0fbcb3c4827904e3a927b2cf65209943c631a977e989f09f462750ab90864b5a735c5a321e1220e1c2805687a30f4444147698ed242aa410c1c932990e86bf785db1cd50c9e12694da827304e419341fb90420e820f9c1fb04fa07ca16ad62505a942c61db90b0af33678cbcc4a3f84ae28fa3a2c7452ce1200e1f797c688c3005c230423b8476200a508c3791421302ec358c0a8fef1fdc3fd4a87950e658ab6cc63334011f4e19c87d294d716ec0688a6aa9270054c7c541592ca4b3c4b883eb115a0bd40b79492a66716a46ba52d78f5a6072903c25b018e46c41ef9a30a3634df4b8a51ab86d22bd25e1d6d910822f0c38450f59a12340477f84c733fd43c61298561240d4296cb881830ec22554bd2933d31e253bc768509f854e66ec86997e121b941be9118c88a08f091c124824b15453e2e2888ffc9ebb04fc1c44f4d9a1243d46794df1a08e427c83781df21493656ab795f7301529fe4f491aa9063038cce4476d8d1e1b9a2c3d5cb0b0d182e07193588b0f015c15c98fb00ae137c9ee92d71e9a032c26197b500ce01fc2a896250aae3bfc7c584450c2e18542ac876d05423d742c38205266653fc06f90b514fe0b7417391b1333d161e26f984f1dfe646cbe495491b2a182c418883b106e20f49c5858721e21f846f845518aa6154432f8444a5af1db402b80810572555496b84df2f9261f477f95a902a241fa3b6c0570196130cbda8f4d0eda60127a6cf4d00ae137c77f8f8b89be5f241bb9555309d3d3626f97c900ce3d34c40984f045e0944a0a889711f23e2c12883feb103555402b488984a20f14c408e6c82bf407c07d9180823f047c444815eb0472ed4c118aa4b3e70794c7059d59af6132c6be528ba5160b02ce0ca9723e505660158423121a22440ac8d54b35f00ac78281df02b3002c0ac59a1854e680aa92c6372a495c3e253970e9f1f18a47c7599b800e5c7acc4c2a9033a4d0a7c7cf8f2e3d65a61578056a3ef15b4c7a4911809a2444ada4ba1974247dac9ac0fb1bc1649ea9696eea7831e842cc93c0abcb08cc115820aa903572c7494e758c72018c33184470a921114af2877d0d221884393872b29021b9473a58eb8e52332ab29c23906c2594ac6dd22723e1627e40e96e72db92f16a0b80c494fb682c5e28a7ca6630ae49985187a226453419691248a0f461c2839156a30f143c28d91869e5718b4795588d8c5a289ac36c7110759619eccf8329066e448ac13c8470f25534e8e598269cbb206c41189e684fb02aca6995cb1dc609f416d82e51cba11e41748edf1e423b547578f191dde18bc1c687cb1e55397605595cb05ca534c16d827d1dc60ba476f8f211daa3c247578f190a4e3972c28cf210a2a3beaa69d3a329a60aecc23c3f107da1d2c76c54d39d2a4e8c15082e905b60fc490c826900723c4476a8eaf1e32193431286892b523bec20987212be904a6c9381289137226c310524f854e493cb0c430f8f4a0c3ca69584385960be4411826f277160e669584df15d51c461f7822704660704388580183c665a2bfcc7650a015f8e87690d320965a6486e57dfafbe14a42919190afbf423428d908eaf374454841833322bd5e5e0688a7ea7c30f4c18e4d059a0a4f82597cb2f27de2c2ab88c0eb2a613bce0e5850294df3bcc5374fcf9f9e5e5c5ea4a5590960e0c52a4df78e2a37da37ec177048e167c9ea814f0df95c1e98b99811fa559be31f803cab43120c1765525856234a2a43c18523a951c6195966ea77f0ce4b83435fb3420d7a917c033245d0ade15b8056a74f0e2cad051c38562663a6c5c0fb1b15470635e98eaa34f4c1cbdc4ee985764eba754c1970a462f4a353c62d0d4d1b86370808490ef024c9198877131256ec05c83c31cad38f63128ee891170ae409f4819a5b65514c7446838f460f0c9df4585a33240742c29166840b081436291370d060814b8891268d07034436283df05da08143de81d10d06425c82a46838d061714c6382050d8a5c44b6c83df041e522c91e8819242a0844adf8e3d2b321d3c48986152386469c445850f238138f63de8ea92b52008c92446838d0e1a0c10296d90d8a631cb8883df041e4e9c2e2948b242a08448e195bf0a1e38f42de959923814e9e3438683111617148e1d8c7040a1b14b8896d907be083ca4592150422470c0538e3da34e429c754488b840a5b64362888b318e5c441ef820f0b2a522c90a82112b7e38f48d384969c7b1ef40e885711d5216c471e95a8a34f56649d385573335429e01f95a8a12f0254932948728e13d1684c85dfa12e469c85343ddae7a54d4c0a42058d8a5b641ef883f13e61b141ee8f45268a08141ef97112a4a1ebc3ef80d10bbe125a102c74d0e9e20fc1ef935901a2484c17687df059a08127a2d6d907be20fc3b187910e9e54943ef92c91e8a0a449d1979a9e8b1d8c7a2921524695e6ed0c94a8aa4b20fc36283df2a495c46068971123fd5c4e99497f8ae2356e4c6357098fea))) (q (ReplayFast.packedGroup 6 0x62cbdc90208317407c1509005054a410c31390232b2600eccdd802327463c3498390130c524c3c481890d120e493443d898903165d0416c90092d324c2494396f72bf2395c2eb824903c21e8c98a80d910fd062e150930720264c3c486887b1122240c91c89072b2600ec01180130c5219347048e0503be21dccd78f05016e093c003800b011e02449ae832f201a485c1a18287165a1a1417988cf110a0894080818b0f0a5b2a596c6292c265224a1c89d08c4f0a8480f930720261ce45ac8f0d0a5a189c009803b3376304c810930f165a241c30487130e2e1c544c4900d20320c941c5930920123acc49d97409827407c1509005054a469c8214b2da03e1ce45ac8f0d0c4e00eccdd82a1200a4c1c809852d081a193498789031212241c761897913122cb2313c2a1260e404c13a863d2042189c7f582db05ca4024d1197408c4f0a84802901f04ea18f48109307202614b4206864d261e240c484890712f226243138ec3165b402416c974106762cb2313c2a104ea18f4810930720264c3c481890912f2241c4c486272032182438b893b201a5d0496d82d907164c248044b598542407c983901315f600fcb248c1320423ae4cdd930f120624244bc8b590c4f407c31390050c9a1c54345900905b25d043e587409827404c28a8b59ab52406257dd023340e43ba4c6c2cf00410fbe1568f5704e90a3e9c4828f07dd230631688c111a5235631082d70f6635ba439c527212920ae054846d05d91f1e5c883c9168d039e1648301103a039a3a1c6bb2e111c3642684c30d721d0cb95870c8e87130c71087812f6112866cc83f3899236aa1f8c3e507d632da1f7c2d1059e66ca1f6c2c904890f8e1f59a14872b1214ad041c58c9a493a073c2c901ce0ecc0e2826f07c600820e4d98b076e0e5413781c8872b0fb4cc583b7072a194cc3b82ec87db662c1db9a0d019e072605c881d072a0ecc0e481c5044e0ebc40a882300420f8c60982bb2d010f8e145906c872b0b2416898a4869f619c8c34313a302192c8b1427fa01e44d486c97c7224d09f605c888b058108fe06c960c846b02543439338845b51e4b5e420988d213020edd0472f4e5aea05cd5cb308e47a474a80b90c9a3b8c70382a732b5064e1df8afa8173076c0c98f111d5e0fcc1f795f71dde3b7c7718e95041209f471b802d012a08b40e880b910e621ec08c890f131a540c1a782dd1daa3b6478c834506521a1cc96893b062615c479095991df508b610494a11dbe082474a8ed92a0638cc76a420984124f741a78ed91cca381c98281951d2a381c0258edf1dc60fbc1f68b590d8a623478c420981a235920edc19307de08b411a83ed03b608fc76f8f1905d20824362998a847f064ca818e9507de0fc47888edf1daa0d3c1c68fd51db1076e16181930d42076c13e82ec83b7076c1a78f1083b71a840c983ef07e20fb47888e651dbe3b649ee833503b6381c76a8195268a5714b808ba083b70b0c3508edf1dc618b474a838d068a0484188980105da2354784923308f25fbc777419384fe399478883b71d2a09dc1f88743015608fc0c981db1daa0d3c76c93dd06560d1470380c519be03ec56d41db9dc60fbc1f695d12c1e3becc288f21024618bc93e890912f2076c9ae95a330fd076e19c834f1db1064e3a180ab047e399477183ed05ce3c640ed81932ba2583c77d9851094209441278b0a83273b547328e9507e20d3c76c832b0326643a1a7c2bb2b2d09fe13e8f111c6e540c76a823f076e3b8c74a83f107da18dc17394a125ca3c649ee8ed905b23a4c3168e07068a3abc0498b5304fe334c3e38ada84ff3a5413e8f111c6e0b9c78c863725ca0a84a818ed529423b641a282d91d5e4f74703804b04fe3b8c316840d0d120d3c0498b531d2600b46fa83b710560cb479c8f2101f23d941f183951e1109fe13f96f69e733de41848f38847f4f7411f56978a5a045a923c4df2d2d1f1e12a8cde87c70fc41f6974a872b3a54178826907de0f8c1f883ed150234c41ca830924aa214c3e3924699bf0fc41f983ed1936334c5408cdeb29b1f7c3f39350b22337643cb5881865a566a3e9c1950fa561aec5893408977550c25d533fa0ce03ec8c141478096051c75b5031ab26004c29d4a89968e2f540398ab08a9f68641764147a67e3a6208ec11d05764c1c8ae411da7ba40843c681471512153c08e852d0c5e46540cb815895130aecd0690668a9f5284849411da942424c3c682bb260e4f748ca811d028e153c6f690308a9f0ccc0909201111a2424b7f915c83a7153c544411d823a051e3c191a2823b0aecd06811d03be419a08ed14b224246549ee90211dd2003c00982bb2c3a0b640119a0d260e248cc3581d306ce092407a8f1b22ba3c5c88490ed24fa103402589031bd204740a38123044a463447e92db07ee0f34679586b832e14948ae90ed0c5e3102a56c52d0c5e52b2c0ec62d34353a661538e98b01714b4987890912f2566ac02c2ad11955fbe1c6809925c5359e153996a801b02b4034800c987f359c61f53c58932125c26a9674a3eb40440cb9144952f670454b852b0a2647d28fdd1e7278a433c29491fa965b1f2c3158b2cafc35a442e347498e9218246fc538db2222ae294cc46b31411d263158749271a4c3a03ac0fb004a21c443d8075000e4a62be3c04b054e5c7abbfcbf51706) (q (ReplayFast.packedGroup 6 0x2e49504e0581723a122eec0b90bb9018605c80609c0702e472f4e018172394a4f3c0b913cd37d605c8e4e8d2302e43484def817238ea6f3c0b91c55377e05c8e229bb302e470f4d6f817238526b2c0b91c15337e05c8e02996f02e47004c138172379a5e9c0b91bb11cbe05c872e967702e459d4a078172281a5e2c0b924ed260e05c8982922702e44894bc381724b4a462c0b9118920b605c882c905302e4414482581722092121c0b904852d6605c963a965b01cc5d14afba75e4c1c0078bc49497472c4e285c7045e476217cc0b905f2397a4cfc5a7049a518c966983292b3013451348738a5221ca48bc0b92ea2382a458c3bf210121fe11c981a905f02e404f82d68bcf640c2f347cf88b21ff23a4c251292d1b4605c87870da11c3699493f88d0b02e4afe80f11c4518ee19783312129189e40d882e8baf091cbb445d389c617e42e0808a883f004420f45b18e9e1d3430540e781c6039a29fd4530512610ccae441f803a55621f9c5a70ba507b60098317331903de05c9354819302e46ec93510581013e0279021019207b2027c6bd009e405c6d582e902262c648ef84cb1b52488c07b901508ee407471f86c523c503de027901705d2044c58c83f31fd603dc80984211206243caf782dd201103de225804f202e36ac17481131632477c2658da92446369c7f5863b1bbe12240098ff5203a3c1c0f0857318564064a17854309fd032602780c9202e408420f8dab0a7e36a44d180d101ee477c80e922323c5107e810804f0dd21c2cc799013257e107c48382db13124a34804453f8996032c58c41ed809e044c58c86a1202e07b46d488bd099636ac423926e83db013c0f68e3f185507b607b901d0c4e3faa07bc04f202e2ebc3508a670b2a16fc2d985c11b5a369c61587a103da3fac0898b1901ee02b4ae58feb0366091c7048e0520264afc24a844b133e2564456817102e6480a0f6c5c1185616cc6d381b3009e2ebc12385bf1b5a165435080ab0916478480992bf1aea107c97f85fd081224241db968b0f0a25e40f68ff52046227c0a689531bee15e2027c6851b5a16c42eb81d12042013c6d485a7203a11f4242846b0b8e404c7f590150ae2108404a86873105013e2eb90210b621a146d684c314d2299c7048e0509ba136c2698b191b563664124931f10661a8c35286cd01b621f4915888511d2249c47d89972c1651a437d8d750c964bfc1e68d031ab606c4ab3958510c60c2c29f804f1162245c21c46858bae40843de86851fd612042379013257e405420f890713124992342c5d720421ef4342901d08fa11ac8099015005a5c2a35cc14d1a05032680b870d1856083c06486b88e1b405c3a4941104ca35d47108559175e405c3868e491b551d2606586b99b522c6445e84cb1b561ae4420926e8d0b16c4313c1e12d123fd22ebc5b103a2120c243901d1fd607842e2c08b1fe916c62d8847f0c4e404a2d8cc2b098640842d884dd09b6134c2e0820f163236ac6cc901d1b5a2ebc06d88330f9e093c08094fd245635d447d83fc8b63408461584c31b5216c480e847d090a11ac2dd85c520264afc7f590151b4e36b420f80951206512448782572c464fa4aae45b19b5230ac2ca85b10ae216646d68bc31b5a572c95f9013083e241c4c485d72042499406898c72d820f7ca549207202a522c90a959909c6129c2ab45b19856369c34285b12b96257c80992bf329d1a162eb96df20421ef43e494ff2045189e243846d1fd64054016969c8baf15bc117901a8b130b043c2827c85e30e2c99242a5abee1622143c459098109ee1a192a883170a8402b800481670cec3e58748800b0a840c5930726260014059906505d20b9416d803b233e5d0488395930d122bec3e58eb91bf23c32059c00503160a841529043260e02ccbdc919e816702ccba0818b05424c1c98985d70c5a4c3c4868909120e224443d8979131209ec78693a333d62bea13dd9af03be37ba059c00521d6062c15093072626175c173919f261e241c4c4890d10f6240c926862d009609a47878f130052103416c910725e24c2434496f7250e395c6f4838b0f460bc413d883302364954459871b0e260c9488f400583160a8498393130bae0a9c31489b9120624344848907249a21ec4bc898901663c34b2493a321da2bec14399bb33d65d0416c868521a65f8c84f80052d4e4bc498496f71cae1bb407c92bd15250a1e0598eb91e1902ce0c582a1260e4c4c153862715f602cc82582e905ca43b4ba087cb06764f92059c62715f6062c15093072626175c4dc890d10f621c448182a710fe5d0417390ed016601cc09290d70d0a048c1438eb325b63f2c86940b38d0a00a400580090166050c7f6487f9372243443d862900520cec0ef8a4b17a6002c7aa462783160a8498393130bae26e4486887b120618a41538641343266ec31390e502461a14ba081df1bde187a342c029081a0b648698de900d657e2313c18b054a410c1508641343266ec98393130bae26e4486887b112218a415387290f0a61ec0cb815921d256f4cd7974082b307840ac45d783160a9482185d71e1a14b42918afb0f0a61ea2ebc18b054200fc9d18afb0a2a56a414342a585520a8c8754287b37e462a0c5c2a1200a407c1529043260e404c313902327463c340c585230f0a406a0c5d01f054240141529043260e) (ReplayFast.packedGroup 6 0x15f248ec0a505c6396c79185150afb393409996071276390228ec57d1b4d02960528ef68a1704ccb0344b1ab963dca052c0a5087717442e58da909a636620dac4d31b890296791843b036a02946ff95cb1efd02960da80a51e4612c4285851d08fa04cc48e846b1edd24762e886872c46243c4c2960712763d4a28ec50b0a3a149423e8e728a3b11f47bd450b8c561484235891c896311f4258802d0a4265147e244b19ef6142c7bb41b59e46029431595cb0a3a06d425885d108d649047b744b18a3a06d479180a50c56174401699450a5a373423584b1248239ea6e6c5d108d649047d149dd9dc6022a499c5d10b9e5d72258c51d036a57542a3808b0bd2172c77189330962410c41f8dbe926717442e685cb0b7637420dad5cb08763c8c052862b1efe386c01699451f9204cc81d802d32b2108c7d5890300c221540da8f988a3b572c21d8f23014a18ac05582e30f9614747bf8e1b1ec600b4ca28fc91efe125c0308f990e0a13744998e2713ba06d2499d22f24fe3c44a0f47058b9a172cc9985af88b236da28ecf230bd21cfc2e58d0888773c8c29385110a56147421d95cb1eed147628e85272b963dea21dc0a51e461654055843b2b960b8c7b58061092d10ee3e485d10b9a172cae58e7302665aac2d7895b10aa243c21d96231edd10ee0998ec5009a17442e7962108763e143288e9d2a4a1c043828744814b0b8c05295cb1f1124be04a85d10b9a64ec7ec40a585c600b40528fd712663c8a052cf230c5e0b8c4978f9d20da3f342a180611f62246c29395d51fb901862a184a70886373405285f300c141b61718f230c5e145448d84eb1f622174235890921463f72497c2e321163f8c0168f230c5e65644978fb11f9a41b47ee90a3120621540da93dd1c5141b62e685cb20d9422e0168f230c5e0b8c2e685cb2012656449785271f623f347ee906d8bd215f46db504788664bca2c0c58116b124ce2908932a087359477d93570a8a15fc412503badde389a80cc5cf0b96158cb2d99d69bff14846ff49338b9e172c4994fd98b9a172cc9f4567833225442b3494f921207844a7491bb282246cb7e497f8c5e5bcc99089050c0e25fa762d6ef1c253ac616e8ec4891f5a2c00142e385c63c8c16e8e391dee3ac423f8ee5091e149c2418f0a891f18bc77b848f1fb14026b798433a52e10ca7ecc46d1de124cecaa96f2891f24ccb7e448d8ada2124b2b42e39e460b8c2e685cb090e11ec247848d1d8a3e847b98fbd08ae149c490895f0b561f347ddc2e714e9386e293852d1d1534e64ad85ac836b17442e781b499eb16eca5d856e970f2ee41bd8d7e93a74e44953838890571bb4a748a930e2e227c4598649293508360e083cf04191b8e69c8cf519ce0ef469046cb84aa634a2c4c0610885064e55b819315bd13d626993b48427018499e41f183e233020bfc667031502f60bf80bc83e307c402b85890426137cbb280cb25765ca426184d709ea1b2ccae900b00091b2e6d4991b09c21564d07458983e2321a27ac37533f9107e7ec8b9506d22e1a145c25b26fa042470d41f19982084c0f883f5076e0a2c146c0e711290a2e071825b1532031c8d88e1a83e333040f8828b055e2a62145c1f1055e33040f8828b051228d40458cc103e20a2c144828d01c6084c1fa827104de0ab49ac841f0b62032c071827126b21cac393826f05164aecb94971530c25f74bed882b0041107e3ae87910f2a535c424856f27f24db416d8fbb09f107c6660821307ea402420f81f12eca13d413e85b10b1113d6bb280e305fa0b74cae86e3103a205441194310cfa4fec80c82d905b61b2c95d97150b8e11ac27a931a83e3038c0f8841f01c60bf416e995d103a50c43719493102a208ca7c858913a64fea80cc3850f0602e24e9c2dd0576572c16d9715092e59d42c784f58e5213d4bd54589a9f2038c26f827d05821624d1694ff06ce5ca4394987d32e2274a20fc0e303e2657480c94f9083e486c071856f09f209c49ac5019a7ba205441182b90f2d402666080e305fa096c54c80c723620b6470d4fed85b20bf27ecc3711a7d3f562619a2e8427084c6604fd39bbe00cc01c810e842735d41098d7523d251f416c8c4a9f970efccce4fbb89ae4aea5edcbdb192a320c1f98c969ecb62cc7b2908b0a2242527a8c68d1ea12a5e7dd8a97312a4252387c4db2e561c3a1ccc1b107313f1e95883990362310a7c5d303212a3e2c8004fbb952e47cc84a851121813de6107808a9ecb62cc289852b231d3d760a69080817302e47ae4f55817261aa79cc0b932213c8605c92c89e3302e4c754e5d81723972789c0b92ee13c4605c977a813f02e404f488b8172222a082c0b902093c3605c9706827f02e409f4f098172557a665c0b919950bae05c82ea9e0f02e4c1b4c538172314a359c0b90d65386e05c8e1a9df702e481d4eef81726462771c0b933311d1605c87449dbf02e4ae149a58172269216ac0b905a93b6605c983a9dab02e4ba24eaf817259c274ac0b931593a4e05c96d89d0b02e494a41f9817207e2732c0b925d5397e05c99b69ca702e4a0d4e4f81724a02724c0b9252538ee05c8fd29c6f02e4c384e3381725692715c0b9312d388e05c95409c4302e47ec4e1f81723eea3f5c0b90fd5343e05c8d0e821702e40854e1581724e2a705c0b92681382605c8fc69c0f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x86440282230fe2134c6e988a71a25088e00181e50bd201f422b8e39044639ecca0890f0906240cc158e908447115c71c81df0a463d7a0f2c5cd0b9636dc11184eb0b9636a40f285b91016087c10c88050b9636fc4538d0883cb07942e8800309aa64c20f2c1e5000617442e584d71b3d079622b841d0006138c22c8497280a088c2e586c5071a0c540f283c117f90e3622b841d08b20b9c24b431580fa115c20e8e391eb2420425a892f1ec5079603e8e3903be07947454223800638e422b802d03a2088c23685271de1088e300822308ae10742e685cb0b5e125a111c5cb0ba217346e881c300fa0c54001846b041609746c28bbf04220edc22b8223100a371c1c68e8b0a363a0468a438d8b9617446e38bbf02a2345218ac5cd0b9617446e881c308ae107401885bd0b7613b42c642e38a463e9a03ec38d00fa0b8c22b841d00621ca49a6831501161ca42dd81c3092e18e42b38451242a484c21e8464862b123c018807d062a0b8c22b841d0ba2172c6ea84b109db664424b44b18b960c542e88dc7071a202c10f8219100a16ec61e88a71a29123e018807d0e524d341c6831505c6115c20e85d10b961eb42dc84970c721f943588e2326f2367a03ec2e3071a115c20e803100fa58ac2c584970e4e3aea03ec38d05c63bac2dd84eb071a16e42ca831505c6050400180310e72202c10f8219100a172c24781eb113e229447489b30faa35c41cd82c30b720e54a7f807d2c0d123e1c685bb0b720c542e583c119da0c541c685bb0b9616e41e083c31a590e3631183158006134c26e84db062a17a42f785ed0ba50c5600184d305c6115c20e80310ba217342e78497062a159c424808b2e7e30e4aad43158006134c2e885cd1b3a52dc04542e380061c14269808b05c61c1442485d10b9e556c2b68d9a85c711ac0014137ad461cac90c8641274600fca7f8711070a0a3cab1400388ae0c547e0862d0a3a04dc0018e39005a00c4979995912063e8449a848f1e5e0b8c1c6448f826e5a3c001438daf5a3ed218ac5cf09623ed42e6838d006204dc28e8ec71e5e04ac2768937129a24f446b8721091e29d42e583150ac63ee2258c1370a3a00c400187292b3215342bf84b11f7d0e3609b851d091e29d40188ec71e5e115c2e685cf02561c8428484f31f7224f446b831580621e147a08329062a0e34758451d8a3a3f047dd852b0a3a3f047de84571c7200b42e685cb03ca16b44b0887b1cc23ac22b3c7292ad514ae7de84570a1e3ed401887290a3a3f0436294fe8a3b115c20e940a826f38e422b802d0b9a172c2b38fc1026e3ef4294894f084d04de22b85671f8218b42958fb51c72173409b8fb90a46246c28e8fa0826f159c7e081371f7e16ac7c880310a563ed422b8729083a150cb0284948b5738e422b802d208d04de0188457026e148c3c08fb8826f00c4319852b1f6a38e422b85671f8218b439485d10b9a246c7d091dd2c0a04dc96a845b293a18843c086570aa9159e01884571c72173c2e585ab1f7e17dc23b8fa10f021e0cca08fb91e82248429185668bef38e422b802d0b9a172c7de852903c216b44af96948b57115c71c85cd0b9618a42a68fbd0a5207842fb96fc8a9b115c3148e3908ee65647d0452b9c72115c28b993d1272217448f895d12124c3c7e085cd0b9665047d08477327e3ef2258d3771189115e25885d10b9e172c22b8db109a6366a288c5b70386097c105445788ae572c7398e390a5615342888f7e8a9b12c42e885cd0a9a134c2d98d9c8a9b14ac2e595cb08ae2034739452b8c02572c25880310ba217342e5852b0b5636dc6cf854d0386129c21e8451092d16ae25884570b5514ae25884570ba217343b4825f0416070c295476988ae5b8401885d10b9a172c6db8d9f0a9a070c105822b0c82119623293790c2a1da426091f10b06279a2d5c25f0416070c2e885cd0a57134c6ce4527b28249d4aeb451183c213ae2e885cd0b9630a46189223185d115e77295b900610b8e390812b14910ade39494fe814b18a42124031ab96029479184eb00620adc7228f7f0a563ae473942b7806213ac0528dff1e4500c627582b7006200a44c28ef705c611bc22b8fdd0afa3eaa22bcf230c5e1094484895f1206243c17185cd0b9624742d58fb10f9a115c7b382df1d9d0ade2758ef7014a0b8c7918e451f1214447bf403189d63bdc05282e31e4600c47228f891efe0adc288d93908de3dba15bc0311c2613ac7bf80a51c8a38b4791852b0a2239cc15b8f76806338b42758f2312b600c429385151c36389c7e482b7aa2248bc02a805303e500c64ad84eb00620adc75c8e8a856f0b8c2758fdd1dee00bc2be8dcc8063256c1718f2312f600bc48e8e2905c63c8c017891d1c5a37ec7f182b71d5600c47178f9d1b8a24ca717ce2d28dd37ee0188f23005e2474171900928de3e724bdc95b05c625ec75c8e9092f73c8c317994912be653a4adcf231c5a13ac77b80a505c6396c72a8dfb0a4e5ae4ca4898512b600bc42a890f3286392c4bd8e2f1266654c72390191f0e3962716c0cb014a38e26ffc5270a2a386c72a8fc9007256a26e6c46f1f552476317891c9b8b4a5c93e49859e4618bc05282e31cb6395448ed459329115f6b42994289d73bdc05282e31e4612142358e5b1c8a392c34399431242243c42e8903130a49f4716891d09d6) (q (ReplayFast.packedGroup 6 0x137c07991bd239e41cc3178395011a025404991c5221a11ac26786d105922a641f0998b23690e5681490731b8646f2175c4d709be194c16e876d2a4a5c62170c4df27ba05b4b6d813f201505b60b695cb0d1e1a5440a881d2b6e0b84c10849685c356dc34b81838fe20e520b6d3dd102a18cc26e865310461884394818305c205b423584852e365c5498d98ae85c3022c12d8fd28307137c07280e3105905b69ee86530c661374ae587830f02032c31087290e56005440a9727103a5c54b9496670b1e670c52583e110424c441709288817b5ca40c180bc822323fc29340cf92aa1ca4bb740c1a8da0bac0b6400598e2030406780d109b6121400284c30fd20ba44238709115253ec088855930ca631436a9493250a201416d82e5101639bcb8b92a903160ebc09d480b8712202cc86998b2f76062a405ca7d2fe920167b4856e82230ba4423870911521564c3298c50daa524c08891cb2fea0b9453e47e985d2619424298c5108e1c2436a94932aea030406780d109b600143f487852f3a0b8c11791908fd30ba4c3288470e121b5424298c5292655d406080cf09b60014b19856f0fab0adc7b4411185ca04423b4c0cf2b251d963c890b50ec660b2358d7df2106147c8ab467f855a54d2002c4d50faa0064bca87690d621e143c68481090a135426d876509be3e7cc8d867f0a8639e400282e50fd100161b384c3070a0e0c00295ea8fd30ba424287fb090239e426d84c3000a1fa406887fb0336328a3f4c367070e51ec5d78c75192a60647e797928cff1da4358878d09aa0ba4423867e8d631ac43b447d585d2211cb6b933d0e111da626a991b0902137c7cf80c48ecb1354c8d84810ab21d9406297210fd11d962ac86b189aa646c24082e9108e1da435887d50ec91da626a88470ed11fa6b19999501891f563c1972101891da6ba786770cf61c0499e8d4f13061ddcbd28efd003237ba3b2c64125211c1640d87611e111ac666f87290db2616a31fc63f0db638c4beb46238cee19ec42386af1dfa1d8c48994810d360bac9c78d6524f25e7ca6a821688cb520426f846525151806a1899b2874b11f48cd43558aae12bc43f410b8c82042a11dce2b020e04349bf8e94821713643958355044e08a4362823b0f5e0c94764801d106251b41d2810b05d908ee11d83a5ad3e5faa131c14d078a420211dc4d90d8a0e9441f87f909be0f5cb2287850b2a0d54114826325f60d9c3958e5f1c16572c7aa937904765fe431143a586aa089c114810b0d8a136417643558d8a1cac26c860133f23a541aa87af04860e9435880cb2e291ac693480568c03032c07295cb0e56136497d83d709be0d9c176969f2c8a044c30087af05a2188441f87850ff238043b285952ff21374311c22f3356628a300c4d905da08e439586011cbe20ba300c83101c635a22f7c13d25b65fe4731850289b31fc43f087ef2b961d3c172872b0fd217bc357937907aa136424b45f7916a5822133c5f304cd13663f887e90e560c94cde84d88bdf0f54ae245ed83c242222e9d2b3157117469a8829a8b9f020c2e6c165175d136600e84d88b9748b4c7b45bd80225b22001c00310550f8e00183e28b5f000ca0a45ad800622da2d5c00329351636001932a8b17000ca48457f800649522bec0032ce5159e00189ac8ac7000cac24551800622ba112c0030449153600188628a57000c45645278006203a28ec00312ed146e001897489db1fa43f0882489d744b48448313202e458cad98f751e5912d6963849687bf484c75c90ba87af631c10284b50e9e57b425a98c7040a56fc3a6874f0d8a0f7c09b8eb907ae0bb4b898e5f1c160b5c3ef89f4896b03448ff44b186520cd488c968f2111123e7cb998c88cb01641604457907e504a228cec320f510ee32694c68867170c3574421a6d2013a041d37b0106632208ac113022a03942c343c1a15242b21c6d0cf23ce47ec43990c6862b192c86f42e385c636fc61885a91b510b8ecf697c51b59088e2a88442843f0ba4423874f2a25086614c80c483cb14248a141b5ab06291c8e54031917a5302001c003006101f6160803dacee4752001c03d05d2000a01ec0031dee3c6c01e846f1cce3bc4017857d090a14a4785406182ba3ada018c0311dc900f675c8002806300c431f803d000706d4001846b00c210ec001406188ae079403e85290a2e3f447e480611f3208641118fda8433115c03e852903ca087c7e8407d83ca01f422b8e8b1d0e143c74180611cee088c10c8e8e80c306d403080028447115c3148e39005a10cc2114219806201f40f287811d0d079603e822308ad06d603e8457036a079410c82238a46146c74542199c720864ca0890f1206108422b421983ca15640da807d08ae38e42e685cb1f5639ec11181e10b5a257cb3641e5836a01f471c8457006217342e581e51f5639ec7d381e10a5216b44af8909273a1e047d741e5836a38e401899411242257c0f282190f02115c71c891b0c5201f47ed8fd91d1d086671c9941121e240c03e84570432087c747862932b1087e3c08030843306d422b80310a5208643c08fda8433115c314996e83cb01f422b8e391fa23a1c2948fd8836b07942d9821903ca000c2e885cd0369086610c821e844701f422b82e31cf5087e0f280030ba2173426985c1187508660f280030062202c2e885cd043e) (ReplayFast.packedGroup 6 0x305c046844d09e245ba289c66725523a841a190e30316377225ed089202e144c2f68197097a45f22f6c51321124464090826d22a6405c4dc89071312240c314840d26c6187c197914105ca41742f682e723060b64881997526120c2c72b86ed1d861b242b3c6490acd1b86ab890e28a27422488c8ded22a50c864dc890d10e2240c49a923906ce00a4333840d060a42cc28990e3031645ec134832100962cd40918d831d363e0c429807901b2093c4704513a55242cc1a1961921c512f63c2918482af055c1a290e2896304d484481312ddd04d609a8056806f00dc871435f8e72454ccaf8f3101490c8643289b8822f145c08b4311a7ba46143c6915322f6145c09190170fa644b2140d60322c50756150803721c60ac4ae581d483bb14dca6a41d5a302405c0ca9119065604840a09153116a18a479481250a2e45f4c44918522f61ca40ab834303aa25648b141d5a3ae150caf196050979055e88c832b0242454c79481413112065409291850a2e45ec39495bd2282009c77a81d502ae223448496f883ab0654013832b03ba07540ef828110da23941bf428180f201ec02380490aa100de88c832b02420a841a28037202e009c0ca804b11ae219c03c4037857a460488c8037230a5a5c08bd5cb22a500de333836704ee0b0401b9119068a0cac150959d22a637748b1835f19ad00de3208117055e438c15c912d057a0a8401a80372b3a454c28b917b0e5256f48a991810c5244641a281210656193492c91190c9a48e408c8a1702ce0a041889163008a0bbc1c58a5f0a8657dc3704037828200dccda4117a2320abc87182bd23020ae48968141022e0c84ace988886430ae489682af21c644641a2832b0c26335a08bc141230a633c08b4135857244b409a82b9096244b20f1c02f2a4d04d615782b9155e45fc0a0872b03c60cd48a082e505ce0b6482e85ed2306440c01588c707160c9419081352469078e395917f29fe0f5c26c9141100a078c8bd851317f112c6ae5915305720abc402917b0a2e2abc39595bd228212c46814aaf857a4604ae591530c520abc87182b9230a0ce4b4b852d223220148bd8df7179e268254bc4d91bb529d6c5093571dad1f9650c84be8fbb1f743f24a4dac5e53140524a4b9a3e22ac5728a5919ad29261718b191b5235d4a158daa93eb022c4e9d07f13831a3cbbc49b381162e9483f49adaff6068c611428b820e0a2a4c2ca3f31ed25ee19b8335212925de06391b12ae525d601286251b152586060941692bf592c751495da37627048dc405f80be1964a929481282e0a74060818525d215ba4add48729a91f3e3e784e2929f16b4b4c494d83ea07f4121493d8ada5aca2f6c5ed20b924e6bc0893781164202499cadf19fa327ca6e8cfa925f4c045e94223895e088a48fc31f2fe20c8a48ec25b2a9d246ebf3817d82fa600a48ad5312da1235e91c81191c1e5462311c06b1bd10fa63c680c085ef0fa41f283e71a61030636d8847251e137c46b89830cee520406093cd0d364e3c6b28e370cf63bf43c1805705ee642c42285c701162a5c21042f7a51e235ca4083890183235c94786770cf61b6c4c18efd0eee106c3c18e3724ce1af494f80052902211c48d82cb0c46030435482f7134a245404595cd1dc64f1248ad48109be572c48a491ba51e520446b86770cf6137c36d89831dfa1e0c42392df23521aa498393b1134a245624880570841235e947867b0d7a211c36d88d70ec610cc35798270e4e1d4246bd28f0cf619dca4086db279a3a4c51282cd2c211aa6a8086a8916f0f2452648b58c52378a001c249000522be76696208aeb15d4af347e58fca2092456c99b2a2d227ebf58b2090ff0a9ccf7420d84ba0832439c73f2129195e3b984ed0e9a1d3c99442878cae2f4c1439300905f1af493842998532062a34ad2c3080608ac7f6468f8d1e1a545a747098706291417289d28c7f5c9c20484e2873f450c889891522890b5635e887f10c60d9caba863f2d020b54adf826f091d0b561b388632aea21fc31f968129f6211c38496330db21c2c00298c52e1a0b542f48cf485ab0844b7083d3256e4b6c395839f04be0b5231fc86306ce53ec26f88470e121b54aba963310fe0f5c13894ff04de1ca431f82c1314e49fcc6d88728c7f218c1b394fb07ae211c384939729fe1ca4aba96332bc65ff42ab863f04be15ba31fc86306ce53ec42387090daa4e5cbeb805b2ffa1b6438580050486326441781c3332e0bb40fc863f092d21fe1b3970510c60f5c42386bd2aea6194a7d9397268a376cbde4873a89e15ba431c367108e4e0ca4089e8905705dcbb947e78fbe1f9c412480fa9021c2a405d3f11bb12016280973d25511fa65ef8bd9155e2f7412b8a008da30b749fc4695829e05545c144cf899e4d3c8158523206d1a3e0a7815117e9133e7fb8fff0a123ff20a3c2a7028d0e568c082a9202d0baeca694ee82d700fca7f83d702d50b863c680c482db032c9ee9729102a137c170878d2e4e05b4a9281c9a46a1d2a0b6c2eb09ba135c40a82e10f1a5c9c2ac816d2b96130c40e882327ba137c1ca9055201e0094267846b0da257cc89980e331c65c6c0e497f4899f449c82a913901e6125c89584cf2d16022c89281d10f96425a267d055012a44e483f94cf24f90e5617584d7102a0b843c6972702da572c40e882327ba))) (q (ReplayFast.packedGroup 6 0x130cb4d98e10ab2135ca7940e79832039c16c82ad2e31039e18884df18666164c0388f911b6038c0738c0d111609c41569a2d02ce1ce4ce48bf528625ca419e872b060e5c74603428d876e0a32188cb4f06ce0dc429f8c068613246c91a42eb8ec64ee215ac17700350a0648b8502846b5e1459d42098822055a0eac14731f5005672f801482d720fca6a87052222647a087c829189e486c087415d906e172452841478196057426e8a45070e0f641e6816702ba130cb578709028e1e340b541478986059c38483d9079a4c1cb5783670276062c9d88783310e36a46818baf1b5a051c615416b831604ea0b3d67d00ad057632182b90225051e52283cd076e5f4c6ad8fd5114104de0d89506826b54d4b8b84be824b161c58b4117a7ea645a01bc4e308ba1302019d54304110006ae5800080071cac26c8750800300049ee8036800300dc000908922a600bc01999b5000646148c086290c825a7c8968a4d1d4e438a01bc001006666d4184803322fa00048449017032e66d48a981370006461401b91190f0644b49d78013242e14ec4f483cd218500de0019185006e1e0c8964037a2a600cc000908928e245f2001c73900024224019917d0006010c9838037202e045c77482ad2302051c8714117806645f400090890e72000c01b9017032e44b419c8b82806f00cc9ee98e70f29000e000908922a6000c6f681352231000e8a9862f00024224019917d0a4a1ce477a90170006065cb7f81252302240c4869119249a21c401b90e325ae31048968ee90076417408b8bc705b20b9c881894f2305045e019917d000242240cb8ea93122077c056917b22824b6c75982e70716440c9719182806f00cc8be90172dfe24244a88979121a239c31b80012112065c09291190c5e14941589a19275e663c089800f056a28d489680c106860ce45508b8f06fa180c2b5992b1d510006a228037230a000480b803322fa454ccaf96ff000624348c08871294244b496b8280806f000480b8037230600cc8be93a30542045c8c094a1290644b4871819d009656e4c469152822f045c1904157804a189411a4117800200cc8be841d000614240ae917a80034f748c091e9225a045c9d182a1055e438c0ab91532c6225f491c816b0002059c1a18345243244620b5d1e9225a045c9d182af21c64f748c0815722a658c44c0890b006e4bcc8c14157ab72045e8f4912d00664f741b38794806f045c9ee803322fa045ca50912d202e06741739141006e461419b8b82822f00cc01b91810f2a18f416e910305d24174b2482a1006600dc8c282e72bda5a7c87190170c9a009474c835f1302122443c98bf2b8100de173803322fa0b74adc9153006e460408b99732172000ccc8850922f5045e0199141225a5a3c88c8a5f0652339498b83ae806f0ba416e93a305ce450431e803f29420ac4896968f21c60d7488c834506523352019c117214e045c8448157006605ac89681d50a02150c8b18537202e065401382a1006e219c275885505624a8c871416ba112055c01982bb0f0a46048c295cb22a614b4001415d82661ca40b54157ab9605740ab8781230a454c2969089007e05748a9811702ae1e048c2852d2b5242220abc1170622150c280911905d642248c08033202e0c4cae58785225a27ac1ca815686230bac8c08033202e0c4c3c28311055244b2189d08902ba4614ae590cc86230bac01981170f0a190427585372b1a5802175d0a7022d0576019901702ba18dcd0c811326d105760199181260e000a09bc2a105621b8208bc117230a45ec0198137211200fcae591530a2a000c8c0815d1d724174987890302320baca5a911885d752848968de5050337f4871415da306045c8c28137211200ccae5917b22a614540019181294244b41739141066e340a09bc117026e572c1884137822e46148bd851902b9045e8bd82810f0a04dc08b9088826f56e401993a30f020b0472e813722a6143c8bf82eb0626018cc8d973b178a03bc4ee4313a302454c019901706264e8c150995a864356e48a9430980064602140c78102bb00cc8c095cb000500de1409016806747a4ae5912d006642248a993dd2302057488c8037230a5a5ccb490e2806f44b4019908902ba190401a82751d4e00da0aec033026a4222019d92702ba4614ae58057057244b48a9996921c600cc25895a9223218748bd415d89be19040458e5d07ae507426695b729de1df4416400382ba4224001968f2231000e0ae9089007e454c80b89b9120a2164184912d1a06000c8c28f9510fe438a001c26d22a626e44848979121a21ec48186290052103477a8717066245041739183343e3f7c17282d920ba440cb4c997526121a2400195f88613405c33383951a06454c4dc8f4b04da240c9268029081a3bd4194914105ce0b641729183220641747c7969932ea4c24b7b80ad01f203d4aef83090362214c46780490449057680b91530282057488c84bd024244b41958f2882bb454c80b89b9121a21c4448866700520c848968395032a01e4004815d0fa60cd48c28a9722810c868a989b9121a21c433383210f0a45f421791632166438c0c58c4c885f26e448188550a2636bc8bd4321828226e4481893510aa199c01491850642458c189804d2b662654289917b1b061c54217826b1452440c16c8bc6885f048c24d8935085e) (q (ReplayFast.packedGroup 6 0x1b9466080d90b5d08de6d58baf076e052c11b83db1ad508de1db8dab099620e45d781b11a0605347ad82370b2a34fc5d7814d06da0c1c83f838714e241f4a148c928297132c41c85a728c625a44b2896712e2225c47492cb131e2f1c5e781b10f4665ec54988f1133e559c95293151462335c0a581432b3615f44ce80d71bd12f3e6738d33029a0db40ba819f20fe0e1c63e4bc7a8c62594474838325060c14ab38d5a96cf4c8c14b4adf908a30ac5d786b915bd2cd6624814d1a412b7e204808b070e4da4a014aaf87060e1c57b8a7118e92a5eb6d8793144a0c4c9b24a7180e6500a520c56f226128ce12b8a70940b28cca3b48ed81164bbc83f480183620ddc12583c502ea0c1c50283fb0ffe2004476813693e71ffc40486fa8ae708542bc85732899268e2de868491971d142c18eec83e30e340f847fd87963d72383c32728b65cc235bc83f2e0227ca2e7c08b16cd142609f84df2e3603943bf8e4929fd0a5e264931e826b321456584c91919016e7f0829700b604d2184d7b90a12121c24182870d6a1b0c35b85cf03164f74c3b98790caa0b9c38389a32e2a5ca418495730aaa1ff2383c2e7090e120c46596b32ada4e8c38348cb890e120c1438a190472484c2aa92350ffb4d14898913320aa67cc89245cf8a121ad436186b708da120c69493bd0f2a4c5ccc087971092232c2718a190ffa6354119823933f60d842c892e100ae4e8c2e748cb890e120c02b971505ce4e8cab9870782ca07a45a746b79d6a1adc0c54509af7211b42438483050e1a8436286c30a121c1cb5993df321a6822383cc8d09861a8426680572e2a5ca438393170b2232046458c8f190a32242cc8a408e0f1a84c3c8d290da21c1a284d7b90d861b14646846d0906130c14386a109a6135c2848eb530f234a450c87fd04721c1e91a8c728a131e5498b873919022b2c6458c8f04aa64ac5eb940f191216642844287a3821b1438382870d6a1b0c35e987705011adea9a88cb29aa4e6493c42878c1a185430b86b726f228dc425954d05020f34115828695234de450c99ca8d6f58b435e86b7235a138a35bc7072c5a1af435b84cc8e0f1ad436182810d221c1a140c84b05011c1e425870694f75f7c35891588d230b9c3484a5f994a0002348c6c50ef619e43b7869127f61e0c3198a6d05620b74997930d14a3560c4fd4a4db31627ee3a5912486d731bc6308c5f18d231ac4a38c6684bb0dac12e89fb0f0a5d0c04590951146319496c8c8693f7645464646bb87b61aec9b094948e870f6c3a1425d97963232106c25d041a3ae499a49dd86ee1cfc0a895052a791b660d985428c4f622c80f44898eba1cda149c00f002e0a4c9dc441b8d9a20e4a8744078c7203da1f4cee90022003ca409a0d07d2470c31b930729424d841b384df0f1a1e0c3bb88470cee1af4176848905ae4e3c20d86270e021b64b6b84071df227749b783b0880f101ccf8822704525fa42aa87352f9605ec6d4822f26d236b4b7a88bd2f1927768e58ef900024e6c87a441b8eee106a091c1230ae6387469c41e5a28a079489d4995a6fe3a947104601a8a60b2c300424384862cec77946b79896015c35b497ba68a44c24b0c94d2571253e367989887df0fbc007980c8af7346c5fc8d1d1a421e8441a857a8bbf177c84c4281a77a1e5a11ac2350501246e3d086be842b51a410a9408922f26bca6582f29057132c75f82212775201e1108ebe8b3f167c403882a92271f7c2e349119c56151caea420384064bfa473c2e9000a1c2a472c01d1e7d238619d907c91af18ec9cd48b59e2a5cfa44ed3b10315222601294f690ff129c24b482782420d1446b442580521092370c37b0dc11ab641386ac90cb38fc0454137877e04da416c3cb14f520ae2ae882a822b130c08a423f899608fa313c8110c4d1fd60148d668fa71d7c79c45df92f6177a230c01108c107b600e81ec8fa320ec826461d84721872399c14713f51c26ae58a90838354dc0e087330759047e048811e8e0b103c48845218a424c8237ec629291107360e692608dc3094467c46ad8d5a3b62360c37711111afe2ae86fc8d670d9c70c4643907e56aa30fc6c10d65041611c8f18807300e4082461d8452332a200c2e7080117b62d297d12cf217822e4c4d3000116aec8e8c648a8751a41e494ab113914fe39c88330cce16ac3a9878e8a773be4b634513a652623a284c7a10fa1141e2839189232214248ac450f9a7e35d41b48d0289e346ac583417982f24bda266c4e3099913ae2c29158899b2c5c00044c1acee184a25ec961018912c666f8eba89131a5c34d8982889b1a1cb9b442f87d24a121cac4d72ce90df62b6956886bf0f5c045435d8ec619f44894357a0a244c219ad3dd0f290c8622d84c0862720fc35f882486232894146931685fb022c1eb95b685bf183430b875f34210a3633c8e9281cf022c12d8dde806700cc2714087828e021c14680e6810f137c0a38bd705be1e0c0c58f95010e003c009803b071258741884087876e19049839a19112a021cce842df828e137c16f83b7260e472c44a80870fea509216fc2df00ae2d3c17e878d276247d484042fd89be4c1c043814700ae02e416f8c3317ae062cc60835306ae3a7c01f810506210b7e0a3838917ae038c189818b05fa657416f816d25810c4e0a3835301960c4602b92c12eb6) (ReplayFast.packedGroup 6 0x41c08680211d0a043c40d8811103a1a6c1d1946d137e0eac1578a6f24e65d7a087c10d020e015c040807f00422cec0df84d7037a204c0878e07317658fa087c10d00ae06f44098107010201fc0108e85021e4f741388109057265a416c998d0cca2914955831d112a27ea0dec05700fe043408381090102061c235802116765a4411d8615021a041c02b808100fe027c16e82710212061c26e81bd0b8e0b6479341bd80ae0204086810700fe0084087810905b206f211dc4dd021a041c0848057010201fc0c382dd037e00840878e85167611acb4898cd05ae5fa459883d50b8d06fe02b809f04e201fc0408107021a0b34165860b00423a1459d8f8d037e4ef439b41bf813e041c9ee881b103a0c0ca738790830f135c16e8497030e59d43d885831b2a09c4305418789ae125c053967500422cec7b0410587c24dfcbee409f830e015c04f877d020a57540df828b2f3228520dfc09f020a17a4aea81872b6e015c083810d29de1dc408484011c660b640df41058476572c084849700ae0204083810d1bbe042404f807f123a061ca7787712aaa08ecb878a6507c24dfc71581052ade135cb3a98bc94cb015c0848107021a0bb405384dd1c6615ba50accdf29fd027e02b82b900ae061ca77807f2a8e015caaa809f0e960204083810d1bbe572c02b82a127ba11867d69127226a5efc894409f80ae0204083810d1bbe061ca7784612b9601fc150810927ba0e1470b8b692436027c0c29925088e08bc8b291572e9a464a230ca15030e56dc02b8081020e04346ef94ef2aaa572c08493dd14f629941b3874b1c2e2da490d81bf88d611840df98ae94cb572c02b82b91f59285602b8081020e04346ef9555030e130c6818baf1aea0ddc26e94c125ea4edc1714a138e965982395c3e1149908ee0c38ebb0476015caaa91c1030e01fc0408109020e0434394872709063d846ef84dd2a9e27143a59132847711b402b91c105ba0204084876321aa645c395823a830f1b1402b808128a21d343a7883f2d5e041c08683d700fe04249ee82b932d220c45098a15076e1fc426c82d90c26061c532874d0486394c082929a94cb0424083810d1c0a015c03f80810986137426b849708c638547b4822f1495061ecb480570572285426c86130e9e0b643f883b702120f5c04094510e9a20c450996af00fe4f749de84ed330e4e7cd148559020e0434702805700fe020408484c327ba38ac5ac8f612ea6061c3cc8a4b8106292c3a5907e94972e943dd865e942b0424083810d00ae0204a2899690e9e1d344188a1300fe0bb450a898d059e4dfc1688e852fd12856cb4805705721d34083810d1d2a184c08483d71c0a0204a28874f1062284c41f87f90b2a5abc26e8a15146322548404a1589862e9444a93ef32464492509c7df0f5e1f8415284968cbf415489981e12cc1100626b805700fe041c08684451c3e567432f84dd09ae08c402b81092362016404081cb0b8e18549bf97830cc6043424b91c106c60b9c2008a4c863f573ccc1831e90e70544439495fb38e38445b183771905257641f8a968d77209432d8590851f0d84ae3828f25b50fa61f48a368923314c0728f0687d3051c15f8383070e1e34509895f12ba0fa4954849108410fa60a3878d1426257c4ae92ff0d7628541f480028d770afc3c68a1312be25741c381470b564bfc8e098872042408c808901b00061f2c35d96ce942b4744857863b3152448c19d909a9427528451b495f8f0628da4aeca6d260d0bfe53282fe9187230c5f98b4706e22fba461c8c3169a0da45a448c386ee0db460248b18242215a405c225119e577a3fec22f22611c0e24280008d73345c5608b2b0ffa257a33ec95d20fd157e5a68b81077e2e62219c0db0d9a494ca06440589ae119a1e8c0cb09c50b1e3c98763267508de9f888c483cf5204923414b8e061c0442094810b8610cc40580c11c6e4f7446287f3267611f406240bba73e13b2001c84518562b7c4228baf0e0e2c6405d8da901161ae46d584cb10722ebc0018367070e5b545388c9080072ebc83f80030296157c40b8e111a31000e83f8baf000633041c082370abe052a0d7c0f503cd052e2b7908c80070a8483f84cb10722ebc1f586cf01b2052c4678997135e4bf400186f92bba1a24312864d046e4ea40d781b1058e0e663388859118508de6a5836d1a31052e06c84cb12da2214c7b819d0201000e11b86cf109626bc13b92350c2608a4202814b000508de2b78a54829719f42b794ec81772b7c6d48845185608dc422808b16322b7c5d787071b56052c1cc8cc115361b1405d814d142642041c183bf11620364265807304f24eec699859507a102ee0a58a9b0732330458c8dab099620e456f8baf108a1c1c6338a4b28ba02ec9a54a13975e0534840907f077e3844458cc7d142a284c1e8859502f10e660a58237163221140458baf1536517c1cc974318ce22c463e439980ae36ac0398a712022077c6eb414b846e21140458b1915be2ebc3838dab14da0e64660945f02962cd45388c968297052c3fe83c319cd0e665d7808b14da132c41c839928c61ff4a2e8c668733022c5d78b351a42325c0398e1104f22abc83f423796322b7c5d788450e0e0f340458c2b076e36ac3b0884b046e0e0cb359815250615647f4830531ee25944748d5b03620e643cd8809104a)))) (q (q (ReplayFast.packedGroup 6 0x165435885cc81370814094874d0e9e20fc05e81d50486572c26e84c309da20942a787ab0f5a1ebc489809b32ba06fc701934502d71e5c1d683b30ab2138204dc09b334502f609484dd030220fc14687970ade01fc05e81290b621d3c41f8181040a090cae584dd09be1e5c160826f02d6155c26b83d1051e5f5496390f90306125a147c4ed13ce0bb414787ad1226401cced416bb23612b421f843d02d50ace2aa80bd80fe02f20c0c1811036204c150812903aa572c26b87630ee21dbc3b08cb70e9611820c0c205011504a60c0836703aa090c09482b30d6e4d12159c243025227b40c0836709ba20fc1f98793075615ba094c2b90fc60edc0c083d701160d9c0ea84dd09860c64b1c87eb2c4a1d8409487bb05650ae641f818106ce075412184dd09be4d943c9856f0572115c9a242b98c865cf422b90708303135c20083b7318e06040ea81f11aea13740ea8181318e090c03f84c308020edc205883f2d0607c4bf984df1afa20e45d280b90ec6022c06595cb08c61fac15c855918325ebc5d14463907e57cc24b98f91cf20e3472788ca83e3022c06582432b96130c9f6947312ae16542ac96b511fa125cc1e81f0881726cc9f694730b2a1564b71440184861fec2ca98c70302130c1f989bd03aa022c5d28a308303075426e83d7048620fcb418d091b5235ecc048c3082fb06040be43f387aa689a1d9c08b101a41fa146c16d05190eb61eb89b2874707546bf435b9fd2578a18dc32f295909168e0831a84870b9c03f824309ba0d6c36284872e2a120c2b7878102da1b448e098fb05ba572cab9808b238642c4b9e90810e960e8a121c6c5238209141218811096242d2122c35b05ba470426e807f09be535ca77999109ae121c3b69729048a2792121c2430da213741ad856f238263ec16e807f05d25924173971524620ecccc583dd21024d141d1424386b61b4426e856f23820b7403f83f305d20b9cb8a83b304860eae26b94e084874704121435ba38263ec16e807f06b618f4200840b0f2a0b7c17497292e2a187c17395b71bb60eb424183ab2a2e2932205c4df09ba470403f835b080219e430f846d05ba032cb8a86910cce0c44c7d86a12b96130c24185910756271404597ed216207c41c68dab15021b3c3798cee880347040b6998087e7120c8e083ab01160e8c83f43ab85ce25da1d1d1c131f61a8426e84c309be5fb447689b32eae2f9a1add5cb09be0c221a3cdbd0ac23e9219ad1b3204e41ac8d7831da70202da18cc16d29ad0b4e1698ff9004a4122169c02700563fba165cbb9169e2e8c1f98bb4857305b4454428b8cf21e52121d8fb0e9508f6cf48a01196908ee12d971b018e08cc10542318ec2033a0e5c5810a0506feba3995c837b04ac11e41878e220ec20c2c6891ad9043691d954b15250426a6b991f1df5041e04994c92ded0416060868081cf00fc7cb40b38a5a02ca054c3333015028e9f5892925ed027e81c8186810367dc19c832d20f901fe03f8559037901fe02b809f1116015c0408107021a377c073809f00ae01fc0408109021a02a423f847d2a9e115c234810d020e015caaa809f27ba42d40828e85014604240df92af1e0e08c420540a981ce137404f93dd216a1e5402b9555014601fc0408109020e0434a4f883f030a02a42e3846b020a072c74292ae815315bc051805700fe02040848107021a4df45e1846b0151061607384dd013e4f743ca949f107e15bc85a80572aaa01fc0408109020e0434aa78105030a151c39a8242820b015c04f81050bbd0616073809f27ba42d40518057020e04340c285df24d208ec783418580ae0204084807f27ba0434aa784dd013e1e54a4f883f2aaa028c85884c307c206141738a4a81cf137426f80e7171e015caaa8b81020e028c04f93dd29ae0c045b581090986361c5c6984b33d20edca3540e789ba027c9ee879501ce20fca4f40e780ae55546c382b901ce041c051809f27ba535c180807f0102042408684c300ce137c165828b039638ac0b78319288610a4ba5896912da225c169831d19c6327c66987a307c61d6c1a38b8911de569c9138bf308d616f218ec37119a20ef4c25431999f6355c18e42cb89be03cc6cb8cfb107660e2145c0572aaa361c15c80e7020e028c04f93dd29ae0c0408484c300ce0a2c71591b107c2662c16582ed02ea1a8466e8ce12782336a145c2b901ce041c051809f27ba535c18080572aaa0424261806702de0b2c14583b7063233ec18ed92328690c6602b816f2aaa0ae426180670e96510a169cce10e9233fa165cd8709be0f84cc582ed0d422e2cbe093c1288633841b88cfe81cf041c051809f27ba535c85a879500ae0204084810d09864dfc1da8ea5132a06fc79a92a90ada112c41f95cb01ce4e4c0e6846b1cf215ea15cc2b9030b015c9ee810d020e385c90d809f216a535c051937f076a06fc715831906b6118c0c2993704e2226a15cc23b00ae555404f93dd216a535c35788492c721e541f0937d1c5606142b7423b80ae028c040810905da65a4236961a837f028c02b8109020e04349bf8ea5255d028eae580a2830f29f40f48c00821f4244ad8908481470b649ee810d020e042402b808100fe027c0c3846b021e028c169827109ba0ae40de828b1222615c85a97e0837b015c15c809f0669043e0df805727ba09c426b807f0102) (q (ReplayFast.packedGroup 6 0x7543c48129007e3e5c103848f24222942094c4dd03aa042c3c4877b013e096c03f80cb2e2a5ca478982130566130ca9483b702520d843a599f71a0904a603f80cb2e2a027c12d952902161e243bd97291e26084c1598a992b965f2c09491c306c504a60ea810b0f12027c065824303a2572c16c8a128217027c00885bb021604a4c0f809f0196096c03f97152e52304c789809b03aa04f4c8d85dd089253bc05c82de827b04a403f809f002216ec15984fd09fe62ac30880130f2a04fc13a4129813e032c26e807f2e520744ae580f30aa608bc8c9906122ae0c7480d410b813e0044065807f0b765c54b948c131e262a6404d81d509be57540858825010e2cc490f930101ee11143c880b9103215dc1b24087813e0044065807f2e36037cb8a972918263c4c54c8243007e3e5c10390a702d20bb427c869b010d042e04f8011019601fcaea971b01be5c54b948c131532090c408810b007e3e5c10390a72fd218541aa410b8022027c06584dd00fe1df43c595d50ab25c54b948f1303aa130c59894e131d21d2ccfb81a6813f0044235809e819f0b2476d40bd87c2662c840409f8196090cae5808b00fe03cc05e809f210502f626184dd03aa026c0088595239620349f78ba4813f3fd48229093303a421a008c0cb0486572c24b80bd019601fcb8a972901360754008825b2e362a64789820b2ae6304c06f8467007e3e5c01090a709f657c4043c09b29fe075426e807f010e678485a856f017204fcc144087a7f64ec2008c07f01965c5404d81d50486572c00880cf04e218dc04382ed07c20e2c04f90b5076a59144f490a12755027e03f80cb017a004430680cf04e218dc043824305da075404d83e10172135c04f801702160d4c14d8d8f1041042e04d81d509ba130c0be409f83aa026c12182ed07c2137426184672cfe3d5c0be4087872a0b0c0088637019e026c0ea84dd0986027c3dc90b533c257dccc583670ab20b2c6ae808726be51cc6f983a2813f0b641ca8011019e09c404d81d5013e5baccc589e90251027e1ca807f01965c542c782d9014e004431b80cf04e202f404d81d50486137426197e9255205f4b22809b04860d4c04f40cf8c820046067818300220e5405380cf0c2e02f403f80cb2e2a5ca404d81d50216182c0b582d728520732085c011072a029c06780bd019601fcb8a809b03aa042c05c813d06a60a540f8413d80fe07540678011014e0e5408580b90c2e02f406597290136572c26e84c309be20c45ba836505ae0e9cab781bf0f1a05f2085c617017a01fc0659715013607540859429027a20c40f8c2d7039b1ee4bee84b6827b572c0ea9345013601fc07986590cba4e44a1283e133164b946f88334821702f403f80cb2e52026c121951706c6591414a82d7073a027a008c0cf0c2e01fc06597290136075412195cb05da1c341f0838b00221ee4ab7967f28525ffc085816b027a27a494c93aa827b5ffc09e83b700fe032cb94809b03aa572c26e84c309be0d9cb0a81bf0ab266940c59646837f04f4b0a83670bde0e345ed89830315060e30b809b0ea105f60c58a7e82d704fccbc4011819e032c05e8405002209d4085807f027e075404d824305da0f8430b84dd2e52135c0b5801d002e140c2b789e52afa4cf485a8e8c82d701fc09f828a8217026ca1b80cf817a090c065807f2e2a026c0ea8621019e1ca4a9f8395335a0bb2067c0bd0196022c1218621089601fcb8a809b03aa572c26e84c3021605ac17683e128ae266c0e68e79138a15ec067913282d7090c310810b0116026c16c809e821701fcb8a809b03aa090c1b3813f02160b64094998b0f663be41d841298116075426e9081101a2e9426b81f082170bb429d83e0817b01fc065971501360754ae584dd09861854307861b017a0d9c0858e4f0d3a1dfc3c587890e1a04fc13a92e5001e48a41c6857703162f6a085c2432b96125a05ec0cb0486572c24b80cb0c3602f41c582d100fe5c54ca894bf07a65ffc225861b0136090cae584dd0986117cadb8a75275627142bd80cfa33a0ce484740bd8c36183c05e860b0c2a090c065807f2e2a5ca404d81d52b96033c17683e104de074412d971b1e26082c60980df2d4253fc2478bc5214e09f424b989f0d32376420b8a12819f032c12195cb2f6d02f630792e50c1e032c04d81d50486572c03f823b04ea02f41f084970d3a0bb205ec013001e186c307861500fe032cb8a972905a2654438694e50645026e04d812903aa1d3c3a680bd0252090cae580cf0fe205ac06783d50252026c3b984ed0fe21f841db83d701161e1441f810b06ce0754ae584dd0986137c72784a91dde29ec6ba8c2b1a062ebc4968d5b045e2004b1e8d3e819f20fc12180cf08d61fe43d782a4819f04a404d87730e9a1d3c0be87e726f204a41eb808b098613740ea809b06ce16540c087730fce1e143a687bd0486572c03f85b930d2033c1178fff216e432c22690be830320344de8ba482fb090cae5816b8196125a05ec5b10e1a4ca40df83888137075426e82052fda130c26f809b10461b1c05e88ed1366007c333816a817b04a43a6874f01364ca405e81d5048601fc26f9345030213649cf817d0a9e43e47a74181a68a208cbde865d0d6505ae41f816a81370814094808b017a0754ae584dd00fe130c04d87630ee24d141d989b3137a) (ReplayFast.packedGroup 6 0x36f45db87850116158484642439b56342c0aa81d1126d08ee1eb8dc08073004401c42098b525e2a0b6c141031205b20e4d0ed21de1f24874416786f241fa08ac1750eae146c38f835081e71c6438e851a819709a410440118196021c9ee80f302ce572c02b82a104760044bda8167010e0454cb481c88477449c89a9055005a18a492b996921fa436416e91370dde65aa08ac26108120452066cb4101990896049862d0b5a3552109d17309c5082e0ca93be83f34d1498b86ae83e31af4a7d41cd8d7a137c04494812aea1d6493f81cd2c6655fc4db94fb33c615bc01a87d483ab4284b00867c839b136ca5341bfaaea1e5a0c1c03b1dd105f6a408afa82e71e0c3c080c12902565457d4171855a0fba030c1970a4a0ce430189a1111e21bc030416d815603d410581ab044905aea7c84cc82c752040a2c6bd2f0d04fe2648bac827b02bc352934282730364293858d11a20d244d7412fab7e1a12089c2d520aa449c01681128253192c32690f6824b5354331895b23aa22b42a94113a25244d47e19126821f4704160410b82162154481897d25e645acad8919e8217042c979890510b2043c87595b121bd043eb49972322d1042e8b5969321d9029e0879085021641da03bc18b05820314d0b40518002456c8a7864b025204bc03b8057055e0a8486e805102264164092973922ba19c437785f71c7a10544be8343068a44048a8885524724454053869d086e0a0c24d82ef2cea50ccafb81392e5e6614bcb839d0b0e022c35c4125822601dc02b82af025e0d9c09298fb2f6a0722092c63d00ee015c01a812f06ce04948a88693277a0b9c0428a372d021d2a092c07700ae0abc86e914f000250ec16e91008227456c00081130dde496a089d14f00ee015c15790dd00a20a84097812922b6192c000867312fa215491c84371fe6126c1a181252f525d2a03bc12f0252453c8ad8001202601dc5db819521063ae408999c5164101de80982a9009a1bbc8ae813d123221c41749263338a01da09ec6ef22ba404c925962122a2126c264847b02262c5c552819510ca420a097d15b224e4704000915d0dde04a48f49013025e2edc09e8c8d00e6227a09ed1c122ba0ab486e89751d724162097d08322b6449c8e09739229e192c000915d0dde19b44be88550252103c8098bb714e6342c026802724965884973814d028a454424d8e651866214c046979682531c2c8e0912705aa022c4e0908282174944b49410982e205cc42f40e581ca55dcb6982d90fad03968e0842e81c737041eb8c3281c30e1406fc26f04e20a2430040c983620892061d55304520e1cbd49481280e1af438584d50186646c23240c3a9025b0cb19990500ff01fca7f40b98fd607e42e3409f90261514757409b813640cc7fb85252059026ec5498b6810f0044000407f8e52279201cc0cb0226004600880390eee1dd43b0876303aa13743a587fc80730324043809f0022208c40d88130136075403f876301724d1401c818b305a50941f080e2807303240ea807f00221d8c05c87950ab2027c9a280c3010e208c04d84dd098664342ea8039284a0f841a7403981be09cc30780110ec6030c043881b0136075412180e1013a058c097812d2fba00e4bf440e1813e07549a2807f019202e406199f681bf03240ea807f00221d8c05c87950ab2027c9a280c3010e208c40d881301361374261827534324b9400797151c765f740c58f4506dd032604f80111046206c40981d509ba19043b987630ec2279c13a897b001e38ec063c18b102d030e04f80111046204c06186410ec63eda061c09f0022208c40981d50486572c03f80f323de1d8c05c93451bea50943b2827e810f0044409807f09be096cb8d8a9901be0384061808701ce2cc43b18490810f027c00881d50fb6021a061c01101361c94a7f408784b6027c03f8a990022204c40d80c72e2a3b640ea86b32e36039407080df2e52074404382432b96032401f80c323920b64b3040c984ea4fcc30797e9040e5b9ca8f409f8022204c03f809f027e09f4064971b153203849c240e3b3164492064c1d500221d8c3a580111026208c3b1807f013e09f4138875d0c16206c09f80c9053e006479a92b90f2a156404d81d509ba67dc9af409f84e20044411881b0136075426e807f09861c943b9860b0ec61d7c4f382c1053e0384b8d874b05964ae40b240878196004439688230136075403f808701c62a64a12830132ba0f84cc582cd0cc2188432082710ec602e49a29124810f027c043807f00221cb440981d50ec61d8405c810905824e1400c93468213021c04f81d500fe00443b180b90f2a204c08492a90ec24d14aea95cb134d027e00884df0caa400c008876325521ddc3b0807f2e2a1cb404d81d527f6654439580111046204ca9189a4810f026c008872d29fd004603f80cb2e2a5ca404f8c131e262a6412d80110136075426e84df0b76021c40a881d02da5d448db96d70ea2042c09f86ad01720d943c7981f13c9042ea4f8796810f027c00880cb04b6137403f85bb2e2a5ca4789859503aa042c10981290ab21e043c68dd92baa279467a8087303e54a41db874b33ee3d32094c10b013e004403f85bb1532026c26f8129104a04f4598892f243e1a042848310827b0044ce694a1144904a604f807f01965c54b94810b00225c6c06f8c130136))) (q (ReplayFast.packedGroup 6 0x2e6a061c16306ce00c43b1814b0d7a021c6408b071af6030c5d183a110c6081403992852c6635fc6598559106a03647b6416382c62f2c0a58ba30296058c5e58087160e044c6bd8031190201cc1eb8d7f106a067c080922b12d639ac6ba419f810e2c1c0188c8100e6088406c9443042232ca0b1c0c3070600c437480870112058ca9c95773372403c2d59645079a4e3483f814d13b2276c5dc8a031735058e018808919162c7c9ca8bb48187021c0a589ad160e00c46408001174601cc0b1931f0185058e0a58ba3183235ec0438b0700623204440889719e661cc508414b8062021c1fa814b033e0d9c10f81db02c6322c58f8bb5186201cc0d3922b11f60fdc1e28d08843f067c1b3814b00620004043816319162c7c5da807309aa367c06d8a8307ae36fa108c5590181069e98f800109aa367a0cfc14b0002021cc17814b006207340b18c8b176a06061bd93948297052c2708559033e0604000414b833e0fd4000836707ae052c3b196330dfe156444a984a833f0fd401889e9010e000441e8147137a168c01886e909aa08ec6cc936914ad051e0a38b2283031af40a59494828f060400088470d7a137c0a392711e39051e12a83f50062323c5c383ff11f2225c5dc80730302513c61a8dad029e52e40cf81470ab205d46da99651a8e16cc974894a8303130c0188c8f09aa368c06d8a1f1771058e26d80008227093c5d140c389aa35ca018c163034e060406186bd101e130c08983670062114c4de92f5176a36fc1e389dc82271ba435e957f0d8e203c261948111ce058c0d38181108e589c10f80c31dc20a8410899810e72156412981cd0582646cae5811284a7137c37482e323965a6cc258f4d2fea51a40d18b1f12de367c6d488f911fa23d447b815512862214967898f0a6a4c7c17999750fb103360668db71bd636a2121c08b13824202108c6bd244100c60c082e309be030c1b381812902211cb1382430422000458e8f1d0b3a00c2108c24309be030c1d0838506ce16540d381812902211cb13821f09860014108958307ee23f4066825284231af41e982ed04224f14138959e84a724ac6cf8db71a862ed4a3f81750ae9090e8fe80052a46137c06183a106ce16540d381812902211cb13821f0d7a130c12192b509c223f42ac822f2d9e24ac75e86f50b4653bc2f58d992f22125a121cdbf1b5234245da873f078e561c0a89504834f0604a4088472c4e030c26f8f251af635fc0d385a31ae9069e26f80c3160e095ca4088472c4e35cc6bf946112d648ac98f8067043e2594493947f08964b3ca3b82c301b21b4c17a827711d2069c60c8001000a33cc06194810d7a631416082ed2f120e141db83d31af234dca848d50834f137c37480c3160e095c10f86d301b235fc52e8a5b03a23b9ca31951d0b4e280c04a896512ce25ac05792cf259648aca3b931f0d1a245c67991cb28590606a4088472c4e030c26f83d70486069c6ba8f25184235ec4db8367070a060469b957b1745069e26f83d7048652044239627034e30c42e98c2b185e165c12941a789be090ca4088472c4e1af40d38b1d098622f4ad7947521ea0d9c40f41a78486096c1eb80c329021af44db949506ce1564545881f034d096e6db97f704a726f41b389b684871af442396830e9a1d3c9859900843f1ba406186bd1dc2211ca4084df15aa32cc1298cc707ae2f94b138cbf043e331426382430b4a330210fc709043e1c3a129c6bd1dc2030c659883709be2b5412a94810eb232841e383fd11fa25b45b884db198a39ac660424381c61af477089bd27de0d9c1e283c9136e32aa11dc0e309be2c620a3c55d2759038e5db80e3028e342c11d8d7d32fa5ea44768379191908ee11d8dc11a162edc071814706ee0f1c476825b224908ee11d8d7d01c6083c5db81471a160ddc476423b9146038e11d814701c623b40a3997c81c708ec6d58dbd176e15846be83471c1a168c071423b9b7a36ac5db823b1866090c6be8ecb1a15090e6de8bb704863704685837915363232121cbb71b5608ec619814f0b4a094c735896725962a4c6af8d0b18662edc1e583cd127108ee0a3997d176e35f41bb8d0a828f090c619836704c236f40a38d7d256a23f44b68dab176e39ac11d424386ce09846de81471b5616941a38bb6828f090c61981471a15090e1ec8242828f36ac0e88155028e2c841c38bb7011629c46464261848636ac12d8c3304c235f40a383db079a0e0c5908d0b138237046af98171a8909865db8243076e36ac6858261296615b46d9426184860edc1b3825b1866092c1fb88f911b621248e08dab1a16207ca598db91b661d841308dc1215616d43d68ead0cae089c11486bb31e909866198dab0e7e537a12dc3b71b56083c1ec83d3176e37046be8d5f1a161e8ca59873f2c9a36cc2ca837c8487096c5db878504e635f41218c331a1609846d5427384b615641218c331a160d9c6d5814716422edc0a883d71b821e144398eb90f6a0fa41c38d45191a05d4b43819f1b7a224ca5b85d9128a36e42a08db284c309cc6e088731d720982139d1c106ce36ac10787fb0b2a0d1a130c2511b561cfc1e395331b7a36aca5b820f1b7237042ce815c84b736ac6858bb7048630cc1eb8dc1108a35f41e395332d6636f2121cd0b238236ac0e8815504860f141e583bf1afa37046af959125fe) (q (ReplayFast.packedGroup 6 0x1af48e08d2900ae049400086150a8a22740b241258d7a0b7a074c6bd23821e54074812500020b7e23f8308824b015c35e91c10c2a4e8c0b240e981d2470413782dd0cda1e5431c86bd0d6a4ef409284cd2de209149e591c133020b7c8f640e9a3820b9c51b826f05ba0ba433699811dbe1e5431c86bd096e120c35a93bd024a16c40749213239609144fd437d8dca5f5a01bc037050e0d7627884e2806f00dc31886bd23823ad4694850d099a48d411c85ee806f1d8c31891c10cf25a0401b84c10cfa111a01bd1c10d225b6c33c835d14aa1d8cb40837d0d7a540401b84cd23825b6c35e8487097212fc23b847b08e657941c685410ba5121e35e84c3090611fc243860b071a5794117854130960d4a01bc6bd238200fc247801d099a03a401b97488cfb49e435a899a8cdb004416046618d7a213a32fc72721690b4e330909083ab207407b87f909b20b9424b92c72faa0b9413a86b300260b6483f81d50cbd04a64c5898712162164338864b02520b4c21144198316476c20c91932eee439a20cc18b0832390c3269005032e41da1e5cccf17d240441e58ca682fb4f740be414b82961c22332d329312662d43b1965285331af4c3292850531094e12984f08a570fac06c852a8cc72ee4647807307551986a7180008caf472c1214655974a354c840427d912a090a01cc03904f9185e01c8f3a828f00e40a342138072084a30ac0393045183e01c98de82d700e40b54077807201da306c039134504be01c812e8c1700e43f245ab807216aa301c039324d180601c8ade8bef00e438345ef80722a4209ac039026917ae01c8a5e8b9f00e42e740038072000a11ac039046913c601c84f0899b00e42664037807200da2eec0392f09175601c89328ba700e452445bd80721f3a133c03904cd108601c84208b6b00e43f445b1807228620c9c0390325165e01c936883b700e40ed458f80722a222c6c0392719161e01c8b2e8b0700e47cd458180725bb22bdc03923bd0e8601c83a0864f00e41934575807232922aac03919ed154e01c98b88a8f00e48fc45458072685a2a0c03931b114ee01c88bc8a4f00e456145098072682227cc039188d138e01c94bc89bf00e47be41a38072068a26ec0391155135e01c977c89ab00e458b40f1807203c2263c039138512de01c84e2896300e4554449180722ab2232c03915c9118e01c8adc88c300e4577445f80722b8222ac03915b5114e01c8ae6889b00e4575444980722a82222c039158910fe01c8ac6887b00e4582443780722bc2217c0391605105601c8afc881700e4564440580722b42200c03915a50ffe01c8afe87ef00e456643ef80722c9a1eac03915ad0f4601c8b28876b00e455343b380722c221d8c03916310eb601c8b06875700e459143a780722b2a1d1c03915490e7601c8af4872b00e456a437d80722c7a1b7c03916350d8e01c8b2486c300e455e435780722cca1aac03915ed0d4e01c8b0a86a300e4580434980722cf21a3c03916250d0e01c8ae2866b00e4576432180722b3a18cc03915f10bd601c8a9e85d700e455842d580722aaa165c03915e50ae601c8ab6856700e455a42af80722a72152c03915650a7e01c8abe853700e455c429580722b62147c03915450a3601c8b0c851700e4588428380722aea0f1c039166d072e01c8ae8837f00e4587410b8ec6603a064c6c50d6d029e1178a408113323c5eb85a9190d02164f489f480b30d5c85091c91676072a02ac3e70191014e35e81be806b211c94840339c9e134c233401180225b140e68035010a016404482bd054249fccb482eb00a6133424d80550e96212c249828d00662704053403382160044b6281cd006a021402c8089057a54b401988232f1d015600896c5039a0a2c029c1e300225b1401a927f32d20bac042805300b2015420491f70e960a0c12f95cb2bfa281c64c81c30c3235bcce74283b2d20044b62803524fe0bac204874b0505078e008952d07ae3644b62803524fe65a4175808500b2022415e82a1051e1d2c89a95cb20fe43cc0f19126851f0044b629538851b00d4008808500a6015404492ad12c24cc2145c4cd093600d4042805901120af4cb4913521b244a4b4988551206572c893862932de57f483f428380225b144fa427f836a449213ecaf5099234f2085c01101120af401a808500b2572c10280012d8a0734150952d24fe65a4175805104fa1d2c2048493146e13346c882e505ce126caed810a84fb44d487986ef265a44dc4c082e91216621482a4273b3b25982053c0a721050986cc8808284bb0b9417487fb05ca40e453e8d2084b71854223832084a7038ccea84cb06d2350a11dc0112a21087e04a95d703a208463438903120e243c4c4845524ca15c459c42058062038a0f3c6ef01c5069e20693b33055067e38d851a802b1ba400a825c82c754e400ac16302961af43c183db2cf60bb436b801482c7067c3a1414b82c6052c0cfc3db26c254e20a5c14b0b7e058c1eb814b1082137c35e8485091616e493880012946470c0f3836721ea3c9445e85d3103e2c720b1d12f029700c435e82e5247a6834b3d413b806266c2061c4c3010f000426d816306ce00c437480c3179655dca9c83cd0276052c0438d0d06f22ee2043c08706f227644ed8bb514062d3a043c08715c22fd46848a291456519a0a5cce506f2) (ReplayFast.packedGroup 6 0x8de1db984b0ab2166c9ff93e7284e23f447a86670c4a24ac9679a11046e0d8ca3f923f28ed08de1b393ff11f2236c06c8da103c20d020d5c4471ae9055e223874d0e9e4ca49858dab19824de436383d70f7a08dc1e081572fda61f46d493ef0b0e221c41c965528024f4c6c093eb2c161894a2e86872c2e51043554157888e35d41e082370e9a1d3c994930b1b5633049bc83d704964ffc47e88f5114a4b3c0ab836328ee0b0c04584df210207ac9b984d903564f241a84157878208dc3a6874f261636ac223932927fe23f44528cc107e24de43638d030e72055cab08d631f962eea0abd3ff11ea4b3c97e826b135e036412588fd114a50b4495888511fe20ec2648a3d29624c7c9f5960b27ce1a2405780ad0822055c38289170eaa1e9418580f30e450f061eb8c2a846f1d343a7930b1b564ca466093791a06111c1eb83b7046e0d844fe89ff183a30dc12a83c11076132420395611889101e51f85e4846f0edc223874d0e9e4ca49858dab19824de468183d7078a29846a98a6306a636042649561046e36a2168c6af104a200c16893bc846f28fca0040358e9a1d3c9858237006904de68187af088e0f5c09b83c11aa504de1eb87e1126e111c1eb8407026e23a447a87af0fc220349fb843a880f04dc47488f50f5e1f8422383d70296076c21d8dab07824ff209bc7ad0f5e1f843cd844707ae022c21d83c12102101c09b8fc7065611b489283851106165c808446d98122e52223c163000510ee0458654880f2e7c0a68c0e87830ee41e28c0e826f04dca848c42869b0f5c1e08561069a101c9f785a5169d101e1dc83c516950f061eb984b09c20f041dc83c506ee2d2a1e7d3750b4a471c4b489430a62139c2dc8cea87830d34c2583d707ea22521a6c3d70ac20d2e5a38b7f0b4a57a2146c56105190cde02b8420806b1af401a420d879e083218dd1c105d9017611c805c862300bc18d411384aa044a04fc823013d0c263c1900e85c7004c47242df8d7a170a08ed1c102390b7635e9864857b0a9c21d4291806e31e20abc26902ad0036037800c815318ac054428d849a17b20dac3b7036905662948158803b007446a411f8056047a111c81d062107be12381ee80bb017411142878b2a1ac213fd68f30d909861d88da91a9235d2129c3eb06960d3440542458996172cb06412380ca048c26980368247000405ed1c104a602f2067c4e7051902f606780bd1a0635d48e08baf06ee27d2067c0650d7a1a84067845f1a1a15d467982552446341c2ce950d2899033e05e920505ce090a05ec4c31c7e00da032c0650d7a183c26a86c50986470471f884910ca048c203950b138227d405e874b019e364a091c60f1382038c2a390950e7e15ea032c06500025a3c16e91c105ce09143b386c508da00dc241847f0bb622e4174863d0d425294b318d41216207a44919081228e450c091913e848b1af436280370906470417388b905d21a8412294a503d2472c2c1424585ba0b9c31e8131007e4b9494e95bf048a247a129c409006d01968e08037081200dc0008065038217c435e863d23820b9c16e86c50d6a094c92f84070e963b6c4f44253a38209fa032c1c10be217cc23f84832382102435e952503821e0400882e90ada184c6a7826100ca4ec44d3406585ce07043c0866705d21af48e0867904de094c03285530116177a130c1c10d7a54943c08011268a143c33c825385d20b9c16e87f704de019404590b1045d08ce3a589f4845f0f048e941c1806e03b48e0956d0eba1d7ca4c4125aa1600da076c6c50d7a03b434894ef30ed03b68e09317330200dc42487d319be5262074c76b0026007413a8291277103362658a9531ed01de10381e480a30d4c2658d88807b67541d64037806e1af48e086c5007a015c26686c309360b9c16e964904ea4c1c9e5800f019a00042f590390f0201dc0769535311e11dc028948f04c20b8c2c240cd807a47041738a372c920ba401b86c50ab2130c24180e8807b1af48e082e7007a17ac09286910199049601e80012b9647041738a370d7a13342f5826f00220ba415080370cda033473a96f100a209141299135201e46fc7c79054819b40e4b47834e807b1af426682dd279647041738a37006e156435084c3090611fc0668125038219b44f5803d1dae36acb478cc11b52630cbfd99e883831af42668125095a033423684c305ba4f2c8e082e7146e09bc174849b0d6a1b1401b85590d42199c3c393fb2a4a1cbc6b2961b069e562c2ea8b970f765d2c9e8822f093d049606686bd08fe11b424184cd05ba47041738a3709361ad4362812527f654940e0422f8f9a0cdc6968d2f1956537423041c18e26004411791cb0382560a117d01121b644ec87f913d229a44fcc3182690ca218bc7a84125a3820b9c51b82e90d7a133436290b529ae182c11992130b22534a066c46d0906130c8e082e7146e09bc17482dd0d861b1401b855901d252d4cc894ef036a3d1c066914681d307a4c6191cb2d3500de35e91c101d2199c31881250cf21a44b6d8a250c3e00dc26184b7090611fc35a8287277a63b415e826f05be0e8435e86a11b5236ac37b899712da5dacc94822f2d9e49142cc94471b4d0b7ec7691c10b9900de01b80e9057a049201bc0012b961af430a828701d2049434891c105ba0ba48f58575006e0ddccea41258c62))))) (q (q (q (ReplayFast.packedGroup 6 0x1d343a7813726164de43f8859503b6059c1df821082cf10bc159843d10721314b9a843715360e0c0b3840a83b705bc1eb85f702ae04a40a880c701161d343a7813726164ca49bc87f10b2a05e487c821103f22a6c0ed989b059e16e41bc96dd20fe1e1485f42118bee552414f85e112d2225c96290c3054907e63a781370e9a1a5cc5887f126164de487c816f07ae17dc0ab812902a2031c04593290b2a2a6c0ed989b093a0de485e878520fd076e16181db0692281414a41db85860fa40ed9477031611120edc8cd119e225c4b6976706420de483f85d707060c620bcc7df0fe21d342f383af266e0c5c1c18227151905be0ab80c70e9a1d3c09b930b26524de4363859502520f5c39c87bd02de137c15782f5076a12441df80dd0b7e5f2416a83270bc220e49eb896512824b3c49394771e56128a0b7c5bf018e1d343a7813726164ca49bc86c70b2a0f5cbe4816f16aa2d5c5a28b5104ae178441c93c32cca537406c96e928ba00949a1862527ad05be0ab80c70e9a1d3c09b930b26524de43f883bf02de2efc4ef89e116e62e744c28bc082df09240ab83bf025205541e2874d0e9e04dc98593792f92031c1eb808b26521b1c3f687f10b2a1ce43de80db02de2ea45bc8bd107d217844b4896512d6250c9678927245614d4a3b8f490946040479587f521a105be06d824902ae0efc0948155078a1d343a7813726164de4be480c707ae022c99486c70fe216540bc816f16ee2a6c41c8b5b1ee228ccb2a80ab03b505be0948595026e1b1c063874d0e9e4c2c9bc97c902de2ed20edc2a7055241fc3c283832e2e413a0b7c0db049205ba0abc0c70e9a1d3c09b930b26524de4363859502520f5c0ab8b4708922e3c5b58b850492036426485bf171a05be41c965527865994a4293d72dd21894b524157818e1d343a7813726164ca49bc83d702ae0bac5ff8be117ee13240b785bf17f905be1eb82eb13e227bc3f8859502524f0c4c2858f069a2a6c5f94157818e1d343a7813726164ca49bc86c7104616540948739029e091c0ab8335068610141f580dd0b7e3bfc22685e1107225a44b296e91292250c4a9842b0a6213942dc81cb2f9a167c0b7855708a5055e2df8247018e1d343a7813726164ca49bc85951dfe055c6958ca90bc20fac06c896b245606ac54d8cfd0b020404d0e883d03b2063493641aba95e32320abc74f0e9a04dc9bc930b0252031c1eb93290d8e1fc439c815705422a6c77f8247029e16543de81ab1072597c9e9882b12825cdc302995a8357091c0a785951a2a329c6648cfb2d620fac0d5887d11ea24fc4c894650202615429a985303b202b4c15818d042213a20d5d2cf124e25144a992fd2c160b0c21596370e62179c69295450b3e348a0abc74f0e9a4de49858eff0252053c99486c70fe2165439c81ab18da055c3708cfa8357091c0a785e11072597c4158965128201bc03992cf18aa5c8c4d74157994e33246368a5913a2337443e8383259e4d244d7822904ee48d2063c129018e16fc0ab85611a11055e063874f0e9a04dc9bc930b0b7e3bfc99487f10b2a04a41eb8b470892272c4e68b8f171a2dac97b9485147e2d741a68a9b0abd031e2df8157077e0f141eb80c703b61d343a7813726164ca49bc87f10b2a613c0d58179175106ae0ab83c5018e04a42b08d7a82f32e9c1478b6f13aa275c5cc8839080d055e063855907ae1d343a7813726164ca49bc87df0fe21654094883f02ae16fcaa481ab03f22d344e389c9055e2d545a28179069907e62b08c3083572d5c2b08c5082af4c2c15097c326520a844119a11031617440078f94818f15643a6874f026e208c3f8812907ae0fa4d088387018e055c5a1874d0e9e04dc3f883e90ab253b4994882334220e1cb8b818a82af1fc497f40c78fe24bfc1df81370fe20fa42ac94ed0e9a1d3c994882334220e1cb8b8129018e5f940d5818b02ad06aea8d99671779055e5af856118fd031e09b87f107d21564a76874d0e9e4ca44119a11070e5c5c06341378fe21f7c705992f0fbe20fc3f881370e9e0b4209bc35f026e1f7c41f88250ec21d4c46289e71c161abc3f6812907ae1ce417b95c517f616fcb58855b2262230c0fc835d2d86305441c84cb31ee25940ab90cb219242741e786eb19c60e3c28d4157829e0d2cb5b41378e9e1f7c41f88250ec2279c70586af0fe204a41eb813707720f141688c1118060da40ab41378fbe20fc41287610ebe279c70586af0fe204a43a6874f07ae0b44cd48137183d055e898855b0b7e5ac209bc08b13662e9419488c3213a0efc2ae8b98825304dc094883f1c161abc1eb81ab0116107c4e941298356111c1eb81570b2a08dc0ed874f0e9a4de40328137107e1fe426c83b726524c2c6d58cc11046340c41d83fd11ea4b3c094836106c612c47a4947706ee09dc16185cf0f0a17e4113822927920d941a8880106a904a622383d702ae16540ed808b0e9e1d349bc8065026e20fc3fc83b726164ca46608dab10760ff447a92cf0d8e26bc13b92fd01b223f444285950f7a572c250894f150236844b186250156019c1538e57092e196c09442378e9e1d349bc8065026e20fc0ab85950ff20edc2239329261636ac66086c71046340c1eb87390f7a5fb4c3e8da9107206ac11b83fd129e2a041b088fd11ea189406c8da1110a4b3c080888905e5) (q (ReplayFast.packedGroup 6 0x16002816700be4f7406080c480bf00c41c480c3031100169ee878d000a3c0c0624005800a0514042805f13c900169ee867b0cee211c0188d65271e059c002878d1bb2031477e869b303e62d430e92b6800b059c4238d65271e051400293dd0cf619dc04286bd020a03141b387770f06260c7278efd092a125c261859526ae5afc97a4105908e359433d867700621aa406089831dfa141400c81050aed03064238031018205cc16341458cf619dc07e8847267a353c00c8761104a3bf46f7991b1a9e4f7433b8f3d21e20b8207ec847105d0216426882f01fa05143c6944f0062102404240fd89b610d42d999150062015c0ea8001289e052c0ec8145038e353c07e8147169e0e8c5d68ba317722eccb99821501f6127481a414789b610d42d99915289e052c0a383ad1afe35dc60c8d7900e6246a0a3c4db086a16cc0188057289e052c35e837b22621e0c0a3858d186a30b481e903f106e1f2c4754147806226ac33181471b6a36ec3ff86be83ab136ca27814b00621564c8a84350b6607540eccc8116c22f5c6438c8f0db232220eac4db109a0754c8440fd975e35d40cd837b1b4a2ebc6ba8c2b076236640bb93d907ca03f20eac559028a00c402b86d5066e572426d944f000a00c435e89b5002e027425e8783310d071e26d884d24d608a421a85b3000a1af48fb81c7267a63bc0078017274a26d20dfccdf035b02cca7f40d781ae0402002c0050306239a0c4c8473211001600288473212239c0bcc6db02f905be043985c82cf00c49834157972211840398c6e81e3193418a40a1814203c209bc197116104be0fe812e82530b8cb46403981c6185c1b88038823f0044807410f8dba1a7a084c0350f2901be36780d907d6095cbb580cd33d25374122896512e201a403792cf25fa26bc34480930212025e04b80e92cb904262be854d2c32042445d40e981b203a2076c14f0312053408f854c81d306c40d68916819f1a24049802500f2215c433886b249a22cc43b830f25c5032601a8643216a535c18940c7806a512a05dc14f26e102ce05980bb006a47041eb90c50f5e0e1c13e40bb816600d406440b3ab9602cc97f80350176015c1eb87fb2f4647044af8597201d02ee2df80b387ae00d401b90c50ff61ebc16f8065ab96022c03282430116015c31d80a30b2e4be496d89c120f9028e811833b1fe9019602b80370aea16ac00090132022408c8108ff5090a02cc7f54035806a1e04051812907ae572c0458a7a806b572c051812906be29ec01a874f00ca09d400880a30e9a20fc3b88f2101761fe49a8810e817700d441f80a30e9e1d343b88f210f0a0d7c0328275153604a41eb87ad01da03a4119403587ae022c3a7806505ca1fbc13a80350022028c094874d018e13b405d932914f61e14bea84b4818f1dc453d4065814604a41eb8013008600fc03287610ee258040634065807e010c051812914f61d343a7806509da4ca405d87e10fde00ec01f8043006a0044051883f0f0a126424b92c726a2033c0ea88a3096d033e2b684b680cb00fc02180130e9a1d3c0678771026e1f749bc8064826f028c021803f0252004c3a6883f0ff21eb4076c5030105033e051812907ae20fc07687f93226031e4e08a868147028c3f883d70485028e2df815702de031c1eb808b026e033c05181670e9a1d3c985937907ae55242fb812902a24ca42ca87390f7a2a6c0bc8bdd17b2323462d85b5083620e484b894082f304a40a88a7082cf1fc405183e9019e055c3a6874f026e4c2c9bc83bf02ce30fc54d8179313643e40c5416782ae04dc05180cf02de0f5c2fb812902a2031c3a6874f26161b1c3f885950e7206fc0b385e112d2225c4a18a1103b614d20b3c0cf026e031c0ab816f01460efc0df80d9025205443a6874f26164de43f881f903b20844113816721f205e454d8c7e844f2a6c63b421186da175a0ecc0d907d60f5c2fb81370d8e1fc44498899259e48ac17989af01fe0b0c13b81d902f2059c2a681751a6906fe1eb85f70e9a1d3c9949379037e332454d8c5d03f32744a1e8a10837f04a43a6874f26521fc42ca85e112d2225c50892c521862a6c62b41678706473491a40a3819e05bc1eb85f702ae04a40a880c70e9a1d3c09b930b26524de436387f10b2a1ce43de8167078a0efcc2781bf0bc225a44b288971292250c493895314224b1429a853109ca076c65e8caf195a32d4051960b089610ac77595451976167c65c41db81b20fac2f0896b2456259496789af05e6583408082c3015602bc0ec97230a9a61bc0c6831b11d906fe0ab87bd0e720f5c0948595026e1b1c3a7874d26f24ca498580c702de033c0b383c51af5059e2fb81512a92059c6118be9199231441dc8377107652e4a9093e30d96064e03788c682cf05442f0896912ca25ac4a18927245614d406e8c1b184a08f45f190972aad033e0b78157018e1d343a7813726164ca49bc86c70b2a04a41eb873902ce033c15c9549053e03761bb89bc819f17dc0a883c505160d1cc27819308020ecc41c85e12e6a03744b4896505965ba44a18927085614c425184e508963bacaa280cf037d059e0b78157018e1d343a7813726164ca49bc86c702520f5c0b383d107de0f541418839077e4dac1ff8965153605e496783f705860de417982212741059e0b783d702ae04a40a880c70116) (ReplayFast.packedGroup 6 0x98c6904051800a165417482e505b600c40598dab001200ec75c80ab090a11e400086ef00a24bfc2d980531dd2066c8a440538002066c00290391b561bc489f90812276453487f809924fa00bc6f68903121a444c926890f1122607c97195ef2bb2450c0dd84c924f63f941a94051800a36ac00480010de216542e3987d2c6e0144abc80051b563ba402984dc80a30014c3e849b09f236ac0288b3f30be44fc4d890fe80630b9405995cb000a3ae417299dd314200c416d805f33164bfc032405f8e624be42458f6480630b6c1728eb914da00c424599dd10ea4be2029c00909861bbc9068e5105a500c600282e905ca1fec75c80ab0062572cc50825d14fa36ac1b38d8d06ae20ec36580d301b268b46604031ab96001417482e50ff60b6c01d8eb9006236ac06890b1241a3ba412e403185d20b9475c822f05ca1fec16d8eb9318642c200cc4ab0bb9005e00680171d720bb43c08005007e4ebc0008ee92d1e00641a7860f0aea245424695fd2b590066b4787b7030d005e00295250c6e00fc00695cd0f020b649d7983f0f0e1dd433c8eb909321254432850b040e005c727968f0522677c7044017ad1e3ae4b4599e4801b1b14091400980120044810400980120034b479120801b00648d195cb001a467c8ae96f9120a216400b9137055256c48b580091d72419c01295270c0e2f34876890912f25ce419698810a4214548ca89eb23190066006919f2b96457400b9137179a43b4b7c890510b20aa4ad8916b00c6002475c9067004a549c32386490c0a19cc4818119249a00fc78b90a7231a3e3c99f80fb00320b648a58031224204c44c696a280630ca40de8a37071e33cc41d858a803300243208eb920ce00fc8848093058a4c94177838b2bc60d6cb5184a7022d005eae5915d00123ae48338025007e00348cf801923464e8c7ca82a1002d0066ae5800d233e4574b7c890510b224244bc890d10f6240c49a973900123ae483380251d3243b40b891210e2e429c8c685151e6e1d1c3a0833122960b64b45910923361684ae0400d80125a3c002811d226e549487691210c260d1466a832d23461e048ca819d17250026004800d023a467a006d5cb0022199c8ae800921264084013800d224205c4876818b2e450036ae5915d212600346f691a2801b572cb9c801122ba424ccb78903003210340049021004e0034150817f00e601ac3b4817120ce4cfc890815904da04848cd8853012a11ac8bb400dab9600448ae90932042009c0068017ae4643b2006c0092b965ce4008915d212665bc486887b10e2240c92680192042009c0b882ad1f664484833933f04da0484006960300f205648b58007233619fc78282ef22960b643c287f122124f2c0e988d32df645da006c90d10f6240c42a80192b9645742069093002240840138069001a214c0589177320e005a00cd5cb22ba0024849801902e20ab4890803120ce1da417291a30622452a018c0112042572cb9c915d212665bc486887b0062024c88482d9063a077c8a54031a1260044810802701690066ae597390022199c8ae902121da062c6f04009800a0044810913700120a8415482a3233e41c48764009803246548498011204244dc0ca80272b96457402f8903121a241449a887110b2580c03c916b0012012c10590ed23461e048cf89eb29aa463429b96ad0c0e4cb200cc0112042424c89b8027003243b4ca38871121a014c74b80112042424c89b8027003243b4ca38871121a014c0ca8030803300648b591372b96424c8ae8523002240840ca802703ba2a12021c0052a4900c61d180112042424c5d798f30a3e0e9499f4019885600442ac9093204244dc0ca8091233e00648ae80530a4600c4a38890905420a8c890895121da196435493270a02463200cc0050122467c0089021009a103c2159093226e0654013801908d212048bb89d92a4a419c87680950546651c09b88672242215491c808480335724048919f00224084026842b0ab2424c89b81951d6e219c42a80192b664a8c32290ed05621aa45b24019800a0044810804d21263adc4368951111a219c00080430122467c2159137032a14dc29c918d0032468c292833900c215ac900815b0b4e176c08d919b2f9211c425d40198c6e44dc008902121261ca4b00850100324484195882721da0ac432c941705f21992048d0930022408489b80273312572cb9c4085a1da45ac6e7827b142d017e8ae9093005e49f48d18781233e5ce4211405392024572018d15d005200c48d1862f08462434438804d144e065cca59093294244da018c04d00521e0c3c09137232a0674ca58a2710ce21c42ff8855121a56cc48085390061005e04a917708d245ac8ae80912e7256d4b10846b2336005c0bb853d02b200c68c690a72125005e00280f501f203ec78b84e90d9a038a00ac017039d0016002805f00a60e0c01882990029017e02980310cf61e343c1930725ca621c19b4053800a014c072817c80a704ec02f800502c6211c04280310cc25b4cabb82dd00a607c411483cd0ade27941ee8f810431017e0e6805f02ce031202fc847105e646a002c847000a017cb274087806a4f5202fc0050eb2130c018808500be021c6408c8b2ec613842ac964280bf00143ac84c3006205bc0c5400581fa00c404280050e0200040bc87830f1a4c1ca5098870a75))) (q (ReplayFast.packedGroup 6 0xbf4a7795fd1d721e148e0803f1f2a19048538ddb037e01240b4976105da00743718d59073d011e3b98785008e012601f90a71d11011e9d1800505fa57f4adf8eb90f0a47041b383850092081c0ff81f71bce011c03d84d501de0b5c176407b840e1654aff83d70282000403d847d03c9011e1eb8641008d01ee0028d571742365c4de85612daa34ea024d5ff0f0a56e42834047acc65d82013d06120ca3fac0248027016221c448689b9008d01262918047ab964162013c0a920be3fac83280b52b961ca432090611fd633a471a90590c52009c82a8f95055a05c400789cf0a26414c0909363065e415c27694fe804f009c052890510b224244a8890d10e218a415486750ad63adc03d9041107209340238049099615440eb8a32816b4184832802720d24e1c829817120aa572c19c82a912fe4162054d5cb20b210348329061028264940528903121225e44828859015241a44a8890d10e2215405a90552c62066482593270ad2077482d40b589ca418483299731fd636bc82d80b1055a669a058c18b189a412a054d0610e2a574cb819a1f20a641540e08009126205c482540a3800a079a04ec0050a8d026637780088123408c3e4901c810b45b43e49166804700241db802f207200ec31587cb067605c4822802320ee42440428011014602442c9897500020264355898b08d221e4cfa40998d0e11a48434085805e0cec1db90390046424401d817120ee19340c5992501090246004802f007607a4051833b02e2411483b85930046424432689750002062c23e8085aa4e420a011c2bb260e008a040c09d253a099c23384ab1051016633393dd01020c14042903905ca0b6402c82b101620264c92802f0d4202441f380a90672020e8418ff5208a020c83d4003800a000c6ba8377175d02c640292f880b30014040808520720b64172802f275e0b9c00980992a4a14341918325246a67c41c582290472364c02c80908153403c83f912720aa43f42d6827281234eac19c9083208a4c2483d4085810218dc8e08ee90576004c042854f03f6001415d900b13050216002802f00460cec0408171023a0b6489d90db33ba103493e8903121a02146d5802f0e7604743df87c504d20cec0c1905727ba404476e862b0cce1a8c36488b30c9e1e342bf91f500e90216017927d121225e431584d11bf1008e017811d0c563ba4011808103060c149ee90831fea4114c15890d1212241c43d89791312020c83d82d9210224ec3e586090d0e421c04280b703d254bccab92f8810b421c017983525321d02041d82b120e2624486887b1206493431596a724ae56ecae08e5701f253a2040d3dd0cce00bc01d979b01020b9416c840d0c5e0474c9295813056240c4868907249a21ec4c480831fea41f483d997504da1c5cb5392572b76570472b92f10d9203e4086408386664034769822521f5019632692390d16586413d9154805f572c0418065010a40e401d817121de468484a915f005e5c8a042c08501520c1416c83b72b96457c04191a10c524254018910b0d12457c01790690122024c92486a71aaa1e8c0f09567243a4c52054c2d9221609acae5915f010646843149095005e448c195913923820024344803120d2024404992490d4e0c2c6aa88330dd6069c0f085668123457c0179069261205544634065ab96457c04191a10c524254017818b012200ec89182e505ce0cac0909069001244e4c158903249a019481182d9001241a4c158903081a442c31192568123020c0c591a12b96457c0b8903922720b9417382a920d20024811982b1cfe240c16c82ef249a6272041c6672b96457c78f90950c6e4f748118083343241a404c982b044a0244486910b232e621c448887b05b2065ccd7914c8133002408e82e720710246ae5863727ba020cd0c90692046199c8af8f1f212a089488582d90f1a40e2041d3dd2046572c84a82a105760ac481c9139032a4f7481190ef0096020c042c2e70011020e811988d22bd01e6326804b1b9501960b88e7f05b20bbcb7b910b015243ea02fc005096d014e002861480a30014266403ba736235c470912280630b94059805100620b6c01d82e500ca014c06885c72c6e017ccc5405380620194245807900a60ba400482db05ca3ae4840913b221e148c01791450f02452437e870280cb00c40298eb92b96019203cc03100a63ae423a847900cb0adc0414061a22a446c28b907c80a7014c01882db00760b94030805f94da564a029d5cb000a0ba400482e505b643fc3448eb92102014489d862d005e109c0688903120e243c4c486ab0f7a014c8a389c50ae2576489f846f08b261f400040538b8e11e42b895d9227d014601880530f02014417292ff05d20b6c05580112cde017c030cd7500c2356c0598ddb148e066a030c3bd07760f046d6405f800a36ac00490ff202244ec9069149076235d46d089b901b203540c2890280a70b94059805105ca4bfc01882db1bb6014c02f8a470dc5017e97f819a80a7004402882e51d7242048fa8bae80a3014417280311d7259bc041872903590146008800500a217a4018848b05ca0b6c1748eb901c61e04000800905a6189c37798cb0f0a571c8f2920f25b90146018848b05ca4bfc16d85bf29fe376c0da872903c900c606895cb000a00c4001803105d20b94059805114fa2f246248eb91b1a) (q (ReplayFast.packedGroup 6 0x486afd87852c8260c2047c20d0b560dacc1889a5024235bc17d818a802753c402b80150116023c2d58f8b09fe13f40098611246e3532047c08b011e3e2c27f958f09f9023e331887329ea2d3a02ac38706ce015c02a84c30bfa1e340474055802a16cc2e0808b0c0221440c281870bfa4c6426980551a9a1d84c7880152b6e1d4439490a4830f0e1c02b83670ada1e34aea808e830b00041c380150b66170402b808b0c0217a423e81850b56007c39f808b13824254118908d210662ac73e4185899e026c11898aa802b16fc00a408780620bb200ac6c5041e021c04580152b9629ec19b4015802a0ab40c74087841e063c04580150f1a210c01a85d92b9606141568336802b063c7bc803531f21eac3d48015010e572c9fd82bf071a108200ac0351086083c0c78f79215663e43d781870be615b43c697b32b96134c73c818b190e064c22180150b11064e1388284831f083c045818f2b96210c01a895d0ada06120c7c8a3031e00d422b895e831f083c4fa418985b243f20c3c0b32b9616fc36282e5093106163f997b31cf1060e0aa94d882731b3c06c83eb04a604e20bec6cf0b4e59520bcc18b226a4364b92905482eb497417f416b800202648ad415b8c3613ec23340cb870e0b0203ad01300ea437423580cb22a1053615682bd20ed047e3949550813b536cc434055888232dc6a794ef33c1007e5dc801f00aa05f46bf405580de36fc4dd801f829a0eac071811f1afe3e4c47d899311fa221441d8055070a351c0ba8179198e548400f815b013a368c4b194652b125f3c0c9401f829a01541c28d4702ea0eac071811f1afe3e4c47a824f07ca05e466380d90a9a34340378dbf1092007c2ac8801037630d49048dba82b701bc6df816b01c60eac08f8d7f02f2331c0a68055070a351c0ba8f9311ea093c1f280d90a9a01bc0ad8dbe82f3053402a83851a8e05d4686811f1afe01bc6df83ab01c603b461a97cf1002368ca688d60829b198c647811f1afe0eac0718d0d029a130c0c186e0829b34340378dbf10920eac071811f1afe3e4c47e88a5003e1564c089965186a472c2ca86c10436545208fc055003e15640378dbf0756038cafd85fd0b2a130c1c38c8f0cc60e0c6868d4702ea296466394fd28be30d46b081ef27b63f2a02ac06f1b7e10241d580e31afe3e4c47a83e5003e093c0378dbf023e403c0cb818f00aa053461a97cf1b46534466380d90a9a056e0d992231b75053603780ed1b7d01561d580e31afe3e4c47e806f1b7e3584ac1805502d5047e033811e803f007c6b0815b00de53ac6df401f829a056c3998dad1a1a05340ad801f02a2069444988dd070634341c5801f00de36fc6a383072fb236d42b6831f2049056e00f806f1b7e038c6bf883b030a52e20a6c11f003f198c00f814d1afd007e071815b0d9e0eac7c988f5259e26bc47c88df2a4220ec1f58073049e29e453b8179003e4f8c312864d0d12071408a95f482f334341d580e31f2623f445288f9112e01bc6df84c301f605e41db972d1c7e30d20bcc4c307ea01bc6df8e3f0cad056e0ad8d7f198e198c0bc8d0c830b36b40a7816a82f3038c41d81791a8e05d4116818382a236b20bcc0e32eb236d405e8dac82d703b461a415b8cc6053603797a91b7d01be0ad8bb90756038c2658a7914ee060c663814d033a01ba0a6c14d0756060c66380d901c61b3c0bc815b0cc60e1c5dc84cb04ae176c0b581850ec2086c0ba818f1a8e16bcbb5414d9a1a05e40ad8663070e2ee40a6997d186906165dc80e310720eac26596cd1e01060e0bc815b0cc60e1c1c084932a7627d20adcbb901c60eac26582572d9a5dac06689690442225c0d0815b1b5905fe9e5805082f335fc5dc817902fb0ddc68641799afe0eac07184cb2d9a138202ac8a5036206bc02a417388b2017a0b7d9e700a105ae6da8dbf234a038a0b3c595050e0074c76416386ce65f41eb8d7f06ee0f5c686415b82a23432076c3d7177253f46bf8dad01c6343405e893d1b6902f60a883770aba0ad2051c7852d6501d60c58074811f023c00086c50179023e014800123ca038a03ac029058204c4000803100ea1bbc004803705ce04941d38e7119021b1471f992080eb41940af83a6805300048e08009014600a401cd5cb22b500a601c91c1001218b4000803100da04c4156807500524014cb68fea805300a451786050cdd01d680f9065326a43aa036c0090c5a0004377862720ca057cccd8b5280734704004862d081a0d9c000818b04ee05c401c92f3121a21ec07186ef0c4e482c78782ab04da22fc018906500ea58a45a9806d03a2091c04780ed01160b4a01cc02d005200c47f54005800a00e20acc005035500f6002803c8297001430b40e3800a038a0a3c00504250516002860e827700140b54137800a36aa09ac005026904c60028c8c8243001411a411d800a16f208dc0050c7d03de00280f6821b00142ba410b800a1552082c0050a8903f6002850881f3001428640f5800a365a072c00520150356002868081a7001437340c5800a2ffa061c00516f103060028b8e816f001414a40b5800a34ba058c005199902a60028bea814b0014511407b800a2882023c0051a4d007604587852d66211400e81f5040e0f5c023877329de1e141b3803f1f2a19048538049021654fc1e98618803b011c1eb87730efe) (ReplayFast.packedGroup 6 0x6c0bb81e2815f21fc02f40698896011a02ac8a70065014e45080328097014c9f740478a2216dc45a40338066011c0098cf2808f011c0258d00808f00cc00a80e31076117c02a825507ea1b3406d80470df6265c4cc888511fe03fcc6b80ab076e1592023cb83145228ac0238033002a3434071883b08be01541fa80672a1a635a033c0db0d9a20ec12a83e511fa23d447d88851256264c14b84a531fe01a432586a50d4657d4338879d12fa146c42a87550871012e07180550b9200ca023d993008e038c0a2845f054220ec68085ab14ad011e01988490542488c26984f50b56015c432804700aa5dfc7fd40478066005405a80c1018a011c36c8136808b1c6c46440338066340a015c6a30d4a4bdc4b3898f259625944a9892726a64bb43d08579281200ac0a180ad262a37dc38a899d121e24d445988532c3e13bc218960a806700cc0338cf30096011407180551a120f5c05d840508c202fc4de93ef076e0ef40578462817f012c68480e300aa019c6798259325225c447f818f008a02ec202803307ae11840258d0901c601540338cf3006e021c1648463077a4fb41b380df06b902ee01983d700963424071805500ce33cc12c992912e223fc022942b1f2602ec65583bd193a2dac3e8837118aa326c01b83b70ec60d9c0f696810242021a05dc04b1a12038c02a806719e60964c94897111fe3e4ca1583b700660f5c01b80bb02de021c1648ba102c60dc41de8cd08177012c68480e300aa019c6798259325225c447f8f9328560edc01983d7015e318c1bd8ba0815f0d9cc2082c9268a206c408881d03da0a4c05f81bf04fe42d410080432469019e422803380662fd2022c045009734242d1803300de0f5c5fa404581c600cc02a8d09008a33cc12c89bd27de117cc948965259e25c436793d330de20e4b3293c328ba4bf44d78025118e0e441c9852b027206341bf88e32c31011607180331a1220e402a804505d60f64cbe844914da1ed41b3856108aa16ac434404581c61b3c1f58d091072015412b92f7278651744b489652caa4f4c03388df259e199c31292fd135e1a2413b864d008a032c5ea404587b265f453687b506ce2d74086811518bd00ce68485a5006601140208d090b4a00cc02280e30d9e093402a992912d6264c4b292cf03a220e406b80e9278626bca2e95dd00ce09dc333804b18de29b4c7e82c0809700cc68485a501c603a49e1824d10720154c94945d0d9e25ac4c995dd12ca4b3c4d7864d32b65624915823f25fa035c022884b07d625a44a1804b015e0edc1e18a6d18c1012e326995b0c4a012c13588e90ab2158403c853f019e104c29940af8b4a4f0c126992912d648ac11f80af132620e4ac48965259e4bf4344809304d6517436789691286074405d814f075229b4c7e818481d3035c68485a5049a038c02a992912ce4b2c0e8819708c1035e68485a50066011407186cf049a0154c94896b1326259c9658969128625b40e8883901ae131c23083cd14da022c22484df087e577437c8561210219ac33486a30f861f2c1f1853112821c640d3828d309a0aa476040d7871634242d2803301c61b3c1268055325225ac4c9922b12ca4b3c41c92fd047e26bca2e95892bba56ec3268625073102ee2d28f5b0a5e104c07440459a12093407180553252074467993ef116e0edc0598527147628e451f8a428067342412680e300aa1694c94897111fe061c01992b519e500ce06b81871a12093407180550b4a64a44b5922b12ca23a441c80370082517c0198383070e00240228561029e5234bc997af02ae0f0c66840459a120934071805517222dfc22489cd13962df45ae81b107865594a2a899f00d60c3405781068067074406b808b28be010442581871a12093407180550b4a64a44b3898f259625944748a37258641fc1db822b029e05240a98033017627344e581b10f465594a2a899f0d064c5418282c3020e1a5439c99b90602011451a94d681af342412680e300aa1694c9489672596101402080d71955061e0c38193032a33cc684824d01c601542d2992912e223fc0e88199285651a43e3882b06e2055c0708ce0833333cca348460832b0d9c0c98d09049a038c02a85a53252259c965945f146e0edc0ca80ba832f118c26f8a92817733c405d8b90832b0144a2f8d0901c601549e582c311e233920c9c04101660edc684824d01c601542d2992912e223fc9fb8cf2830f342412680e300aa1694c94897111fe061c02080b319e6063e1db93f6830f1014684824d01c601542d2992912ce4b2c655992b19e6035e0c38c5501ae01cc5b540d781c634242d2840510562daa035c06b01ad061e0e88a6d079a2f9c5498c9c830b1b3c9e194dd298626ba090c26f131904363388a09141625ca04bc0352d05023e4d7804b0126009404b4055821a023c009805519e5023e2618145021a112400a8849002611849da8cf324460bac23286d903950156047801517062fd400f80551a061b64683408f898638fa02ad22331b901061ed80b280672dfc0a78bf08027099442892c307060e1c300805529e257ec3c2856d0ef21e340098033260e3532019ca6b0115004ea7884d3002a57ec3c2855900ae470413288510026023c09086630e7e00bc10195bf0066051c02083d926cd0486afd878500ae09940908f8b1ade13f4af286113431)))) (q (q (ReplayFast.packedGroup 6 0x24316802d12065a3c88f800b006645a4194832d2292468416c807d2745002e026840d000a3ae48328025000a3ae4832803f006656a4194918b229204ac16c8de9220d001e002800b0bd2180c0148017226a003400480011d725a3cae59065223e456c0af8006802f002c2f480210001002e00b80010016008602f80e2801700dc75c80170002004400280292d1e0024832911f226a057c01c80079d724194008901f0c5a2d4c01680070016240c120971f02320de4150837320f24e8c8d0401788fa3ae4008803700120014010915b20ca18b4016801708d645d2010c47d1d72004401b80092e720144235849b00861034016890310aa011c0108068808f00dc00480111d7211f4b9c846b008600b44838989121225e4481840d00a2126cb4784ad095e6114035856f0a92152c05c80470b8e1ef43f3926522f2445c8b8913f0a2a0cc4c3f406b926a243c07185710b72007c351844f222e45c41368721025622cc279864d0a6e5354870404380a2126c01b97392d1e3ae40088009000a45448099059222a010cb119241004a249449087bd10f62174aeb81d10b8e15c403590a722a901ae0088721025601d40ee84f280d34054b109160808745448099059229e1a1c04a88ae805b60ac4d48fea804300dc00486872d1e3ae40088903120e21544c492650f7a005c7f5905320b609b432595b5116614dc38987170e4253fc9a69074802f243443d802d043d0016002968f0f1a1e04b45834f006500160068011008600fc31b95cd1d72005c00280af00a2125c22d845d004215ba002c01709a6005c75c95cd028e112c00285f30f1a102400a84c30c6e00fc02187810cce01a453e82d91bbe57f4c1f80a080d304dc6c683571b9220ec21940058022005c2f887812b9a3b5c099809f0e8a393c0728653000a034a010cb1531b604cc01040558f1a1de43c291c106ce212400981410066022cafe95bf01da08ec034800500aa0e241e38837001200a41fc85e9007e23e4048922511b6165c39f833e80d3022c75c825f005217a401f84f50c19011e0f98ee30079006e0718015003e20cc009856d070a35d46d28d3f078e3ccc1fd400581c215b400980050ab200042f985e909a6005400f820501d60a84034801b14ce36641d88a691a7e35d41b8806b1f25006e15080eb040a01a400a801f0036011c0388c190b52053c045908e80e30814150874b13563e4c4fc89f7185201ae0339658808f0eb41ce829b06e202d200dc015003e08144198fa9299a034402386cd00360eb41ce841506de09441b887a30eb60444c2a40479b3635cc05e80328037005400f820510663ea40bd80db0d9a006c6bb8d371aa21d6c3d189470a3a35e4495943f008d006e089820510663ea43a580db1f26295c365801b02da23f2034c015003e20cc7d483a3175e2e8c5d68b9317621b343ad8069299a2e6c3d18111145901a63668ba307462d3c7a185a928424f9ca589167027a4072002c0150ab2130c102801f002615b4b88857b1c7e03840858005027e0e8a002c14b000a26aa02fc00d013100f601b80af093100ae0159875013500ae02a803d00aa00ac05983d72fda026c02f8c190b3617840d983b712ce4b2c5d281ea80bf00ac02a8037018e35e2015c3ad00d6026c07a805500be5fb403496a90bc625ac9158c810056309c6c68071175500ae0348d7900be306404d80f500aa017cbf680692d52178c4b28953281210441d6806b12d648ac4b392cb12d2225c64080bb026e2ebc5308073105a274408182210342077c01593c08177026c07a805500be5fb403496a90bc60eb4035896b245632045d1807180e620ac403815880d7015401e405f80aa00f40e88069013603d464083ad01c6296c52e811300de65846bc98f70f4225944b5945d11d248ac659806b0002017c37280ef017601c40bf942305863544ac1839a81770eb40718b2d020501c610e81b9036e0334038885a80d3320403480bb1832015401e80bf038604ec02880010b760474a0c89eb26b502fe04d83ad04ae03d402a803d085225ac915810101b232ca05dc3ad00aa00f402a81a3013603d4214896b2456040410e8d7503a203d401991cb0305026e6bd805580aa3204034cb2d0759015605d884901c600541d6801f14b6044c419805518321704b59893d1c7e0344a6684f500ae01a46bb84c31fe235446b98e250f461b3414b93cf16ce21f4216862d0d46146c3aa81a680ab005400f933301c635d402a81d1002a007c41980bb00ae2e8c0a780c10b6602fc6bc8d770f4206cc2b6809b0e7208c42fa83ed3315026e2b6841d0136176460580f926ad0306045900080ab038c02a86a11aea03146bb805701822e8a062cd7519660eb408980bb083a038c640856d018a052c6b98279279e5e8469b40c58ada134c91180570002252c31393c7268a0c2202ac015003e20cc1d6811316ce35cc9118d791aea1e840d980548177015c05d80c504be2e947fa40bb8176032c31a92e4817702ec06595b90f4e1e52065c0572025031602b80bb02c22a3c23e90128177015c07180bb00d30eb40898015003e35d42ce85a91af230649118d73052e21f4493856d27d6034403440c1a03a02fe00a801f0b6617046bc891b183102ee00a801f017616cc2e08d791aea30643d0856d17461afc6bb40bbab9640ba05ac14f1356) (q (ReplayFast.packedGroup 6 0xab4047977505b2000c0788064800700140178333070e156404e8003175e013c0c8801a812b038c0088033001a002400280310046021402f8001010609c481c90b529ae023416c884b2cd265dc08d4093874605f45da4073812660ac6aa890303a2493417883e080e34814121400381c6000c130406bacc201ac2358cd880d7002489390fd118244aa033c3870706002cc02818a808b10ac26180110116001400e99e1007e52d4c12968d214e660c1af88a906ce01c4035806f00ce01cc16c8ed107be19142ca83a12eea0114baa93c722ae656c8c94089b39e0224b7240658ce2549c4be901321ba4404032979a80f3404c03c90dc810700c41b395cb005e40e4c928339065a0b6404140919fea420c4ac9084811b449c83f8009227240e4cec82d9011a43f43de9a20810b00c40088f0f22920b64042408f80223fd4848904521060534c15408980620222046c0312b9640e4044c2d92cc24e9c9d54085a2b64194848901f044a441a021c2ef008500960ba8024810305fc012401985de006203ec2ef025d01ee08e802480eb0bbc07b4073842e0092038cfe7004901bea18802480d753e4012406985de4e42033c3030049015e166802480ab0b24012405385de0b5a026c2890049012e00294a4808f0f1c5d14045826e36a4c9489bd12ca249c1a9960b1b01010632c80408087212c3b240418c66035201bcba300962ed2010c0f12a4d00563c195cb29420164019400b8016004c010800b002a04140988c8b074e007c5eb8a0d141e518c029804318f50086422800b96c204c40158251006e21241d3800b008201149fe88fb132613d409a8020808b00ac02083bd006e002ca668c7a808300dc076800b802a64345eb8b61002a00ac01b83a7191e04c412893fd0082011409a8c872446002c64440458056011491198d108960854644404591f6264c01581310043283450780211909010600a990d00ae0e9c01b8b61002a007c0128131005609449fe88f5259e4bf447e8bd711e60104344813101b209449fe88fd110a283c47a92cf25fa09ac45286cf0112321c2a1800b04123224055808f0b66418c080404180560f2407e857320dd00de082997f340a5db200acb61006601041eb802b06ee04c400a84d701660114c2a83b711fa22945eb883f002a00dc04b91051911011600a8c8a8087517c1e68a3f004900e6150804110960f34961818b045208ac16c80390602197436f94d70c82564c0078ddb2a2e0a7201cc84b27221d9481899b8805b464c80d9157055a109415e90e6804b00946598043079a00b462c8a6d1966009601285db006e00e41fa8395008a2f94c95806f006a0fcc44a942b0b36031c6614045804a0f5c00f80450b463302022c02516e200e41ca84cb01ba00ca012c0450072011c66294cd004901165f28cc1198a00e41ca8255008a00cc5f693fd11f6264c47b898f11fa24ac45288f9112e011c41d81550e7e58d42d4800b0fb21e7c3ce81a903d61a94056821d0436013407d8e6d16e1013640489f314362874661886100a9011e00f8045802a3312010c06700410096658802500020e542648cbf2446330c0228e3f17c901163d1952b24860852012c395098632c41de87a3106e095451688fd11ea23ec442892b11d2264c02386cd147a52c49f58021263e582c2b18a1b143a1a8c04a8025009a192c022931d10b60e5c093839a808b1a943d18a4f008a54aa023c4d3197d010e0168c5900862a6c6634043805a31642498be51962004c0238cc50086014a023c02d18b202dc03d80a501620e1ccbe80a9008e280a02ad223197d011e0168c590996081201cc02d040a3162016c2a1005a2dc462c8073072900b60168c590072011c1ed83cd07b200cc034837901860e8c5bd8b4500aa2db2034c02d00ae00cc62c900f07064e440c583092762005a02ac4cb00a5011e023802d024a021c0e880d100ae4c1c7f592bf202635540688feb011a025480a95f71cd2278cafe80e6807300e401683d9008f015c5f385c4807300b497f884500ae01041e5402d872a3164016807316e100b60168cc5002a331c015825501c600e45f2946911fa221414b8cbf2446330c0058cc0807300b46628015198e00ac62c85c116e2015c0c091c10012028c048402d81c600ac62c8cc1007200b4c24804389960e5201cc02b19822f941eb8039256a23f41ca8cc712da168c97b403980563164016c375006500a6898800520fd0086366923a802f572c02c400ba8d223f447988a5079216a43d0815d14a61464688400786fa337a002ceb90022002c00380050282572c00b91c1003a429c0148ed7005a014401e8497093605cc22d80e309d6008400f83d70ff60f6c0404021a382002437586ed0d460082016c055002d00868e08a7d076e0044004809100665ce41b387c90f82457c8348f1f231e0d04cd088d90392146c07981710c92069c1369122802f005c20480152b963ae401f8007109205a4045968f003e56fc091812d04be4adc2fd874b09a6125cc72815b29fd005eae58eb90022002c0038005006e014401e84972e72126424d84a90192007c00b94ff0cbe279a00bc00901220214c7282a92239002e0088005203e001c8cc8eb92b9641948ad80250016470400e90a7001246848c58ed7084e1c5448489791fbd002e0068005226a572c8ad8eb9203e) (ReplayFast.packedGroup 5 0x232488040198f3a067a002c0010006190413a800f260e002c0c58011000a3c344258014802f000cae5877d0f0a0044000800b000a00cc00a8039080500560718003006a007c006800100121a8c35280310056364c1e39055224a01cc0c44005a2b668ac80940038006000401992e50c2200149d888a933c21e54983800b031600541c4802b2bc20d6400f833700924d3404583c700ee3b5a00ac00300024ec4005818b000a22a4cf0884b108a4ae471d4003806600340008009260e000c00a80310046021401780e30016062c33481712f36560401d840d30560b6448183370e7a14b42284003806600040068009002e40e4ae58795002200c416c8559010664948f58029224e67640bc808d008601aa000c00100321e0c15880032d1e184c3b780050092088c01a803f011665f4c1280370e96560cab4968b22490066001800129420ac4b47861300660d3c002800d2b960d7c04590a72d16007ccbe84170a1e6392001c0330002572c0018011002a0ac402c8165006a047c6ed8baf0c263eb4ce98061068a2e4a003c093169d000e3c080168003572c006826f04e200c4008800101c60a840038385070e0ab4023803d00060074cf0981306be05a4afe90a7296a04a404593e10912560c310977500de0b64687807d0032043a001c03d000e0e1c019800d001200c400080e3003600d400f86a5011e008453d81670d1e05442e08002804300cc00680090062038c352808f324a0ab400882a1083200b45d183c7010a008403c403d8542038c0088031006600340238007055a0e1c1378271000200f400e99e1115201140b495fd214e52d4adf808b025a660c221805d304a253412d8053010d011e036816a807b001c00680310002006c01a877f29fe337c394985b096612b424a401b800e0ab40088001310e10645d7400784de09c40198031000219b408487953302006c00390a712aa56dca7f8281277a337c4248037abfa56fc247874b014d001e0008031006619b400d800d0012038c084801f0d4a09c400882a102ca02440b28109003e1e54adb89c1175e0a04b598287000d006e084801f002253543b087990f2e00f442585950092001e0b28003808e00da000d5cb0066000c3c2866d000e00d40188005000228dca7f80710e52080402589e48003000c3c2866d000e00d400097a92aa608a403f400181c600cc0068009000a0edc042805f00020b6400187850cda1df401a826f04e200c46ed94ff142a1ca4044874b009a045c2548074800f1df401a878529aa018cc8d8ddb29fe4a0c003400380620014c928033001a002400880e3054213dc01780230106021402f8001012a))) (q (ReplayFast.packedGroup 2 0x4005818b006609d40078005001200ac00994ed00ce0144034837d00b6020402b805500f63b52004c017006600141b380e3000600d400f800d0002002435186a5260e002c0c5827700620044419873907ca0f1c04296510dd619a447c88f511b60d0419e802704da00640d391db2276276c1d182d925a2) (q (ReplayFast.packedGroup 1 0xc01a801f01c6000400286670f0601043c0801102ca0024009997d000e0092004c033000600143c195cb0002364c00a9126800b005c0018641006a) (ReplayFast.packedGroup 0 0x80032746)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39487 : (runProg 6 (evenMask 217) (s39487,get4 s39487 0) p39487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h86 h88 h90 h100 h102 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s39487 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3233 63),Z6744,(R u1 Z3 1)⟩,⟨Z713,Z4172,Z713,Z713⟩,⟨(R Z1653 u88 88),(R Z5114 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2510 49),Z5960,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z179,Z3394,(R (R Z7084 u24 24) u88 88),Z179⟩,⟨Z939,Z4632,Z939,Z939⟩,⟨(R u102 Z1963 102),(R (R Z5258 u36 36) u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2696 u100 100),Z6144,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z378 u24 24),Z3620,(R (R Z7401 u24 24) u88 88),(R Z378 u24 24)⟩,⟨(R Z1179 u88 88),(R Z4842 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2133 u106 106),(R (R (R Z5543 u36 36) u90 90) u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2891,(R (R Z6381 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z555 79),Z3799,(R (R Z7549 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1425,(R (R Z4968 u76 76) u90 90),Z1425,Z1425⟩,⟨Z2328,(R Z5725 u106 106),Z2328,Z2328⟩,⟨(R u124 Z3111 124),Z6556,(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u127 Z3256 127),(R (R Z6804 u24 24) u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z735 15),Z4357,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5143,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6011,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3452,Z7108,(R u65 Z233 65)⟩,⟨Z970,(R (R Z4737 u76 76) u90 90),Z970,Z970⟩,⟨Z1990,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1990,Z1990⟩,⟨Z2753,Z6260,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z414 1),Z3666,(R (R Z7499 u24 24) u88 88),(R u1 Z414 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z4865 u36 36) u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2150,(R (R Z5571 u90 90) u106 106),Z2150,Z2150⟩,⟨(R u49 Z2932 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z587,Z3848,(R (R Z7565 u24 24) u88 88),Z587⟩,⟨Z1480,(R Z5001 u76 76),Z1480,Z1480⟩,⟨Z2358,(R (R Z5765 u36 36) u100 100),Z2358,Z2358⟩,⟨(R u63 Z3127 63),Z6603,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 Z3292 127),Z6880,(R u65 Z70 65)⟩,⟨(R u79 Z755 79),(R (R Z4432 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1812 u100 100),(R Z5172 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6059,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3517,Z7158,(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1021 u88 88),Z4765,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2029,(R (R (R Z5466 u36 36) u100 100) u106 106),Z2029,Z2029⟩,⟨(R u86 Z2797 86),Z6316,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z459,Z3708,(R (R Z7515 u24 24) u88 88),Z459⟩,⟨(R Z1314 u18 18),Z4902,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2212,(R (R Z5611 u36 36) u100 100),Z2212,Z2212⟩,⟨(R Z2986 u60 60),Z6467,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u79 Z647 79),Z3980,Z7661,(R u79 Z647 79)⟩,⟨Z1507,(R Z5033 u76 76),Z1507,Z1507⟩,⟨(R u102 Z2389 102),(R (R Z5787 u36 36) u100 100),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3185,Z6647,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3326,(R (R Z6954 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R u79 Z792 79),(R Z4525 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1906 102),(R Z5223 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2635 113),Z6108,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3578,(R (R Z7312 u24 24) u88 88),(R u79 Z331 79)⟩,⟨(R u86 Z1111 86),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2076,(R Z5520 u90 90),Z2076,Z2076⟩,⟨(R u127 Z2849 127),(R (R Z6360 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z485,Z3749,(R (R Z7531 u24 24) u88 88),Z485⟩,⟨Z1390,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1390,Z1390⟩,⟨Z2255,(R (R Z5671 u36 36) u100 100),Z2255,Z2255⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6516,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z689,(R Z4091 u76 76),Z7755,Z689⟩,⟨(R Z1549 u90 90),(R Z5088 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2476,(R Z5847 u106 106),Z2476,Z2476⟩,⟨Z3210,Z6702,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3238 63),(R (R Z6779 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z718,(R Z4197 u90 90),Z718,Z718⟩,⟨(R Z1657 u88 88),(R Z5120 u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2518 49),(R (R Z5975 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3412,(R (R Z7088 u24 24) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z948,(R Z4656 u106 106),Z948,Z948⟩,⟨(R u102 Z1967 102),(R (R Z5272 u36 36) u100 100),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2707 49),Z6152,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z392,Z3637,(R (R Z7409 u24 24) u88 88),Z392⟩,⟨Z1241,Z4851,Z1241,Z1241⟩,⟨Z2138,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2138,Z2138⟩,⟨(R Z2907 u88 88),(R (R Z6386 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z567,Z3813,(R (R Z7553 u24 24) u88 88),Z567⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z4973 u76 76) u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2341,(R Z5734 u106 106),Z2341,Z2341⟩,⟨(R u124 Z3115 124),Z6563,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3260 127),Z6827,(R u1 Z39 1)⟩,⟨(R u79 Z743 79),(R (R (R Z4381 u36 36) u90 90) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5149 u36 36) u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2544 49),Z6023,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z244,Z3460,Z7118,Z244⟩,⟨Z990,(R (R Z4744 u76 76) u106 106),Z990,Z990⟩,⟨Z2006,(R Z5428 u90 90),Z2006,Z2006⟩,⟨(R (R Z2777 u22 22) u38 38),Z6284,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z424 1),Z3684,(R (R Z7503 u24 24) u88 88),(R u1 Z424 1)⟩,⟨Z1289,Z4880,Z1289,Z1289⟩,⟨Z2154,(R Z5580 u90 90),Z2154,Z2154⟩,⟨(R u113 Z2946 113),Z6410,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z591,Z3866,Z7583,Z591⟩,⟨Z1492,(R Z5009 u76 76),Z1492,Z1492⟩,⟨Z2367,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2367,Z2367⟩,⟨(R u127 Z3151 127),Z6612,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 (R u124 Z3296 124) 127),Z6892,(R u1 Z90 1)⟩,⟨(R u15 Z760 15),Z4456,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,(R Z5177 u106 106),Z1817,Z1817⟩,⟨(R u49 Z2596 49),Z6068,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3525,Z7164,(R u102 Z288 102)⟩,⟨(R u86 Z1051 86),Z4772,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2040,Z5484,Z2040,Z2040⟩,⟨(R u63 Z2808 63),Z6328,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z466,Z3719,(R (R Z7519 u24 24) u88 88),Z466⟩,⟨Z1349,(R Z4908 u76 76),Z1349,Z1349⟩,⟨Z2223,Z5626,Z2223,Z2223⟩,⟨Z2990,Z6476,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z658 79),(R Z4051 u76 76),Z7677,(R u79 Z658 79)⟩,⟨Z1516,(R (R Z5041 u76 76) u106 106),Z1516,Z1516⟩,⟨Z2401,(R Z5822 u106 106),Z2401,Z2401⟩,⟨Z3194,Z6659,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z146,Z3352,(R (R Z6958 u24 24) u88 88),Z146⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4563 u36 36) u100 100) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1951 102),(R Z5229 u90 90),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2654,(R (R Z6116 u24 24) u88 88),Z2654,Z2654⟩⟩,⟨⟨(R u79 Z341 79),Z3589,(R (R Z7316 u24 24) u88 88),(R u79 Z341 79)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z4821 u90 90),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2096,(R Z5526 u90 90),Z2096,Z2096⟩,⟨Z2859,(R (R Z6366 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z3760,(R (R Z7536 u24 24) u88 88),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1395,(R Z4936 u76 76),Z1395,Z1395⟩,⟨(R (R Z2266 u36 36) u60 60),(R Z5689 u106 106),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R u127 Z3061 127),Z6532,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z693,(R Z4108 u76 76),Z7762,Z693⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5098,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2491,Z5857,Z2491,Z2491⟩,⟨Z3216,Z6715,Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3248 127),(R (R Z6795 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z722,(R (R Z4216 u36 36) u100 100),Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5132,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),Z5988,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3420,(R (R Z7092 u24 24) u88 88),(R u1 Z199 1)⟩,⟨Z952,Z4680,Z952,Z952⟩,⟨(R u102 Z1971 102),(R Z5292 u106 106),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u113 Z2731 113),Z6163,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z401,Z3644,(R (R Z7489 u24 24) u88 88),Z401⟩,⟨Z1256,Z4855,Z1256,Z1256⟩,⟨Z2142,(R Z5560 u90 90),Z2142,Z2142⟩,⟨(R Z2911 u88 88),(R (R Z6390 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z576,Z3826,(R (R Z7557 u24 24) u88 88),Z576⟩,⟨Z1455,(R (R Z4978 u76 76) u90 90),Z1455,Z1455⟩,⟨Z2345,Z5743,Z2345,Z2345⟩,⟨(R u124 Z3119 124),Z6575,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3264,Z6846,(R u65 Z62 65)⟩,⟨(R u79 Z747 79),(R (R Z4395 u90 90) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1785,(R (R Z5153 u36 36) u100 100),Z1785,Z1785⟩,⟨(R u113 Z2568 113),Z6040,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3465,Z7124,(R Z268 u22 22)⟩,⟨(R u82 Z1000 82),(R Z4754 u90 90),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2013,(R (R Z5444 u36 36) u100 100),Z2013,Z2013⟩,⟨(R u102 Z2787 102),(R (R Z6295 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z440 65),Z3690,(R (R Z7507 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1295,(R Z4886 u106 106),Z1295,Z1295⟩,⟨Z2159,Z5587,Z2159,Z2159⟩,⟨(R u113 Z2955 113),Z6438,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3875,Z7639,(R u15 Z621 15)⟩,⟨Z1496,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1496,Z1496⟩,⟨(R Z2373 u38 38),(R (R Z5775 u36 36) u100 100),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3162 127),Z6623,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3300 127),Z6929,(R u1 Z104 1)⟩,⟨(R u15 Z764 15),(R Z4488 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1893 u38 38),Z5187,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2610 49),Z6083,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3543,Z7170,(R u102 (R u86 Z293 86) 102)⟩,⟨(R u86 Z1058 86),(R Z4799 u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5509 u90 90),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z2824 63),Z6348,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z475,Z3729,(R (R Z7523 u24 24) u88 88),Z475⟩,⟨Z1364,(R Z4913 u76 76),Z1364,Z1364⟩,⟨Z2237,(R (R Z5653 u36 36) u100 100),Z2237,Z2237⟩,⟨(R (R Z3016 u90 90) u106 106),Z6494,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z671,(R Z4072 u76 76),Z7692,Z671⟩,⟨Z1530,(R Z5051 u76 76),Z1530,Z1530⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5828,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3198,Z6675,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z153,Z3359,Z6979,Z153⟩,⟨(R u86 (R u82 Z903 82) 86),(R (R Z4576 u36 36) u100 100),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u102 Z1955 102),Z5235,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2671 u36 36) u60 60),Z6128,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩⟩,⟨⟨Z349,Z3596,Z7332,Z349⟩,⟨Z1142,Z4826,Z1142,Z1142⟩,⟨Z2108,(R Z5531 u90 90),Z2108,Z2108⟩,⟨Z2873,(R (R Z6371 u24 24) u88 88),Z2873,Z2873⟩⟩,⟨⟨(R u15 Z513 15),Z3764,(R (R Z7540 u24 24) u88 88),(R u15 Z513 15)⟩,⟨Z1400,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1400,Z1400⟩,⟨Z2295,Z5704,Z2295,Z2295⟩,⟨(R u124 Z3100 124),Z6540,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z697,(R Z4135 u90 90),Z7768,Z697⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5103 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2497,Z5870,Z2497,Z2497⟩,⟨Z3222,Z6727,Z3222,Z3222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3252 127),(R (R Z6800 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z730 15),Z4324,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5138 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2532 113),Z5999,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3436,Z7096,(R u1 Z213 1)⟩,⟨(R Z965 u81 81),Z4720,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1976 102),Z5299,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2743 113),Z6244,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3651,(R (R Z7494 u24 24) u88 88),(R Z405 u88 88)⟩,⟨Z1274,(R (R (R Z4861 u36 36) u100 100) u106 106),Z1274,Z1274⟩,⟨Z2146,(R (R Z5566 u90 90) u106 106),Z2146,Z2146⟩,⟨(R u49 Z2926 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z581,Z3832,(R (R Z7561 u24 24) u88 88),Z581⟩,⟨Z1470,(R Z4991 u76 76),Z1470,Z1470⟩,⟨Z2351,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2351,Z2351⟩,⟨(R u124 Z3123 124),Z6587,(R u124 Z3123 124),(R u124 Z3123 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u63 Z3272 63),Z6870,(R u65 Z66 65)⟩,⟨(R u79 Z751 79),(R Z4417 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1789 u36 36),Z5166,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2572 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3501,Z7133,(R (R Z272 u22 22) u38 38)⟩,⟨(R u82 Z1010 82),(R (R Z4758 u36 36) u100 100),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2024,Z5458,Z2024,Z2024⟩,⟨(R u102 Z2793 102),Z6308,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z449 65),Z3701,(R (R Z7511 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1304,Z4895,Z1304,Z1304⟩,⟨Z2191,(R Z5601 u106 106),Z2191,Z2191⟩,⟨Z2965,Z6452,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z633 15),Z3881,Z7646,(R u15 Z633 15)⟩,⟨Z1501,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1501,Z1501⟩,⟨(R u102 Z2382 102),(R (R Z5780 u36 36) u100 100),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3166 127),Z6635,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3320,(R (R Z6949 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R u15 Z768 15),Z4512,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1899 102),(R (R Z5212 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2624 113),Z6091,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3563,(R (R Z7308 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z4810,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2065,(R Z5515 u90 90),Z2065,Z2065⟩,⟨(R u127 Z2840 127),(R (R Z6354 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z481,Z3741,(R (R Z7527 u24 24) u88 88),Z481⟩,⟨Z1376,(R Z4920 u76 76),Z1376,Z1376⟩,⟨Z2242,Z5660,Z2242,Z2242⟩,⟨(R u63 Z3036 63),Z6503,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z679,(R (R (R Z4081 u36 36) u76 76) u100 100),Z7723,Z679⟩,⟨(R u86 Z1540 86),Z5065,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5839 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3202,Z6688,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3378,Z7063,(R Z165 u36 36)⟩,⟨Z922,(R (R Z4587 u36 36) u100 100),Z922,Z922⟩,⟨(R u102 Z1959 102),Z5246,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u124 Z2682 124),Z6136,(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨Z364,Z3616,Z7395,Z364⟩,⟨Z1168,Z4834,Z1168,Z1168⟩,⟨Z2125,(R Z5537 u90 90),Z2125,Z2125⟩,⟨(R Z2883 u24 24),(R (R Z6376 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z524 15),Z3773,(R (R Z7545 u24 24) u88 88),(R u15 Z524 15)⟩,⟨Z1408,(R Z4963 u76 76),Z1408,Z1408⟩,⟨Z2318,(R (R Z5712 u36 36) u100 100),Z2318,Z2318⟩,⟨(R u124 Z3107 124),Z6548,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨Z707,(R (R Z4151 u36 36) u100 100),Z7841,Z707⟩,⟨(R Z1628 u24 24),(R (R Z5108 u90 90) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2503,Z5954,Z2503,Z2503⟩,⟨Z3227,Z6739,Z3227,Z3227⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3234 63),Z6764,(R u1 Z4 1)⟩,⟨Z714,Z4176,Z714,Z714⟩,⟨(R Z1654 u88 88),Z5115,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2511 49),Z5968,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3395,(R (R Z7085 u24 24) u88 88),(R Z188 u76 76)⟩,⟨Z940,Z4636,Z940,Z940⟩,⟨(R u102 Z1964 102),(R Z5261 u106 106),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2700,Z6147,Z2700,Z2700⟩⟩,⟨⟨(R Z379 u24 24),Z3632,(R (R Z7404 u24 24) u88 88),(R Z379 u24 24)⟩,⟨(R Z1180 u88 88),Z4845,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2134 u106 106),(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2897,(R (R Z6382 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z556 79),Z3800,(R (R Z7550 u24 24) u88 88),(R u79 Z556 79)⟩,⟨(R u124 Z1427 124),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2338,Z5726,Z2338,Z2338⟩,⟨(R u124 Z3112 124),Z6558,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3257 127),(R (R Z6805 u24 24) u88 88),Z35⟩,⟨(R u15 Z737 15),Z4359,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5144,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2541,Z6012,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z237 65),Z3455,Z7112,(R u65 Z237 65)⟩,⟨Z978,(R Z4740 u76 76),Z978,Z978⟩,⟨Z2001,(R (R Z5424 u90 90) u106 106),Z2001,Z2001⟩,⟨Z2755,Z6272,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z415 1),Z3668,(R (R Z7500 u24 24) u88 88),(R u1 Z415 1)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z4867 u36 36) u100 100),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2151,(R Z5573 u90 90),Z2151,Z2151⟩,⟨Z2935,(R (R Z6399 u24 24) u88 88),Z2935,Z2935⟩⟩,⟨⟨Z588,Z3849,(R (R Z7566 u24 24) u88 88),Z588⟩,⟨Z1482,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1482,Z1482⟩,⟨Z2360,(R (R Z5767 u36 36) u100 100),Z2360,Z2360⟩,⟨(R u63 Z3128 63),Z6607,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R u127 Z3293 127),Z6881,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u79 Z757 79),Z4440,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1813 u100 100),(R Z5173 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6062,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨Z284,Z3519,Z7159,Z284⟩,⟨Z1023,Z4767,Z1023,Z1023⟩,⟨Z2030,(R (R Z5468 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6320,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨Z460,Z3710,(R (R Z7516 u24 24) u88 88),Z460⟩,⟨Z1341,(R Z4904 u76 76),Z1341,Z1341⟩,⟨Z2217,(R (R Z5613 u36 36) u100 100),Z2217,Z2217⟩,⟨(R Z2987 u60 60),Z6468,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u79 Z648 79),(R Z3993 u90 90),Z7663,(R u79 Z648 79)⟩,⟨Z1510,(R (R Z5037 u76 76) u106 106),Z1510,Z1510⟩,⟨Z2390,(R Z5817 u106 106),Z2390,Z2390⟩,⟨Z3186,Z6652,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3327,(R (R Z6955 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R u79 Z793 79),(R Z4527 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1907 102),(R Z5224 u90 90),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2636 113),Z6112,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3581,(R (R Z7313 u24 24) u88 88),(R u79 Z334 79)⟩,⟨(R u86 Z1112 86),(R Z4818 u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2081 u100 100),(R Z5521 u90 90),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2850 127),(R (R Z6362 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3756,(R (R Z7532 u24 24) u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1392,(R (R Z4930 u76 76) u106 106),Z1392,Z1392⟩,⟨(R (R Z2263 u36 36) u60 60),(R Z5680 u106 106),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6519,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z690,(R Z4092 u76 76),Z7756,Z690⟩,⟨Z1553,Z5091,Z1553,Z1553⟩,⟨Z2477,(R Z5849 u106 106),Z2477,Z2477⟩,⟨Z3213,Z6703,Z3213,Z3213⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3239 63),Z6790,(R u1 Z12 1)⟩,⟨Z719,(R Z4199 u90 90),Z719,Z719⟩,⟨Z1659,Z5127,Z1659,Z1659⟩,⟨(R u49 Z2524 49),(R (R Z5976 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3413,(R (R Z7089 u24 24) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z949,(R Z4660 u106 106),Z949,Z949⟩,⟨(R u102 Z1968 102),(R (R Z5273 u36 36) u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2717 49),Z6155,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z394,Z3639,(R (R Z7410 u24 24) u88 88),Z394⟩,⟨Z1242,(R Z4852 u106 106),Z1242,Z1242⟩,⟨Z2139,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2139,Z2139⟩,⟨(R Z2908 u88 88),(R (R Z6387 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z569,Z3816,(R (R Z7554 u24 24) u88 88),Z569⟩,⟨Z1447,(R (R Z4974 u76 76) u90 90),Z1447,Z1447⟩,⟨Z2342,(R Z5735 u106 106),Z2342,Z2342⟩,⟨(R u124 Z3116 124),Z6566,(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3261 127),Z6842,(R u1 Z40 1)⟩,⟨(R u79 Z744 79),(R (R (R Z4383 u36 36) u90 90) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1765,Z1765⟩,⟨(R u49 Z2546 49),Z6028,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z247,Z3462,Z7120,Z247⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4747 u76 76),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2007,(R Z5430 u90 90),Z2007,Z2007⟩,⟨(R (R Z2778 u22 22) u38 38),Z6287,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z426 1),Z3686,(R (R Z7504 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1291,Z4882,Z1291,Z1291⟩,⟨Z2155,(R Z5581 u90 90),Z2155,Z2155⟩,⟨(R u113 Z2947 113),Z6416,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z618,Z3868,Z7587,Z618⟩,⟨Z1493,(R Z5011 u76 76),Z1493,Z1493⟩,⟨(R Z2369 u38 38),(R (R (R Z5771 u36 36) u100 100) u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3152 127),Z6615,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 (R u124 Z3297 124) 127),(R (R Z6918 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u15 Z761 15),Z4468,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,Z5179,Z1871,Z1871⟩,⟨(R u49 Z2597 49),Z6071,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3536,Z7165,(R u102 (R u86 Z289 86) 102)⟩,⟨(R u86 Z1052 86),(R (R Z4774 u36 36) u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2050,(R Z5490 u106 106),Z2050,Z2050⟩,⟨(R u63 Z2811 63),Z6336,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z470,Z3725,(R (R Z7520 u24 24) u88 88),Z470⟩,⟨Z1350,(R Z4909 u76 76),Z1350,Z1350⟩,⟨Z2224,(R Z5632 u106 106),Z2224,Z2224⟩,⟨(R Z2991 u60 60),Z6482,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4065 u76 76) u90 90),Z7684,(R u79 Z659 79)⟩,⟨Z1519,(R Z5043 u76 76),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5823,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3195,Z6660,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z147,Z3353,Z6971,Z147⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1952 102),(R Z5230 u90 90),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2660,Z6123,Z2660,Z2660⟩⟩,⟨⟨(R u79 Z343 79),Z3591,(R (R Z7317 u24 24) u88 88),(R u79 Z343 79)⟩,⟨(R u86 Z1122 86),(R Z4822 u90 90),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2104,(R Z5527 u90 90),Z2104,Z2104⟩,⟨Z2860,(R (R Z6367 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3761,(R (R Z7537 u24 24) u88 88),(R (R Z510 u90 90) u106 106)⟩,⟨Z1396,(R (R Z4952 u76 76) u90 90),Z1396,Z1396⟩,⟨(R (R Z2268 u36 36) u60 60),(R Z5692 u106 106),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨(R u127 Z3062 127),Z6535,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z694,(R Z4112 u76 76),Z7765,Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5099,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2493,Z5859,Z2493,Z2493⟩,⟨Z3219,(R (R Z6717 u24 24) u88 88),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3249 127),(R (R Z6796 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z723,(R Z4225 u106 106),Z723,Z723⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5134,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),Z5991,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3432,(R (R Z7093 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z960,Z4696,Z960,Z960⟩,⟨(R u102 Z1972 102),(R Z5293 u106 106),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2732 113),Z6168,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3645,(R (R Z7490 u24 24) u88 88),(R Z402 u88 88)⟩,⟨Z1259,Z4856,Z1259,Z1259⟩,⟨Z2143,(R Z5561 u90 90),Z2143,Z2143⟩,⟨Z2912,(R (R Z6391 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨Z577,Z3829,(R (R Z7558 u24 24) u88 88),Z577⟩,⟨Z1456,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1456,Z1456⟩,⟨Z2347,Z5746,Z2347,Z2347⟩,⟨(R u124 Z3120 124),Z6579,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 Z3266 63),Z6847,(R u65 Z63 65)⟩,⟨(R u79 Z748 79),(R (R Z4396 u90 90) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1786 u36 36),(R (R Z5154 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2569 113),Z6042,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3467,Z7127,(R Z269 u38 38)⟩,⟨Z1004,Z4755,Z1004,Z1004⟩,⟨Z2015,(R (R Z5454 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u86 Z2788 86),(R (R Z6296 u24 24) u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z441 65),Z3691,(R (R Z7508 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1298,(R Z4888 u106 106),Z1298,Z1298⟩,⟨Z2161,(R Z5591 u106 106),Z2161,Z2161⟩,⟨(R u113 Z2956 113),Z6444,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3878,Z7640,(R u15 Z622 15)⟩,⟨Z1497,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1497,Z1497⟩,⟨(R u102 Z2376 102),(R (R Z5776 u36 36) u100 100),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3163 127),Z6624,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3317,(R (R Z6946 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u15 Z765 15),Z4496,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1894 u38 38),Z5189,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2621 113),Z6084,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z300,Z3553,(R (R Z7293 u24 24) u88 88),Z300⟩,⟨(R u86 Z1059 86),Z4802,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u102 Z2058 102),(R Z5510 u90 90),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u63 Z2826 63),(R (R Z6349 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z477,Z3733,(R (R Z7524 u24 24) u88 88),Z477⟩,⟨Z1369,(R (R Z4914 u76 76) u106 106),Z1369,Z1369⟩,⟨Z2238,(R Z5656 u106 106),Z2238,Z2238⟩,⟨Z3018,Z6495,Z3018,Z3018⟩⟩,⟨⟨Z676,(R Z4076 u76 76),Z7693,Z676⟩,⟨(R u86 Z1534 86),(R Z5053 u76 76),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5831,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3199,Z6676,Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z158,Z3372,Z6980,Z158⟩,⟨(R u86 (R u82 Z909 82) 86),(R (R Z4577 u36 36) u100 100),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R u102 Z1956 102),(R (R Z5237 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2672 u36 36) u60 60),Z6131,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩⟩,⟨⟨Z353,Z3613,Z7334,Z353⟩,⟨(R Z1153 u24 24),Z4827,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2109,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2109,Z2109⟩,⟨Z2880,(R (R Z6372 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z517 15),Z3765,(R (R Z7541 u24 24) u88 88),(R u15 Z517 15)⟩,⟨Z1402,(R Z4958 u76 76),Z1402,Z1402⟩,⟨Z2300,(R (R Z5709 u36 36) u100 100),Z2300,Z2300⟩,⟨(R u124 Z3101 124),Z6543,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z702,(R Z4136 u90 90),Z7833,Z702⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5104 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2498,Z5883,Z2498,Z2498⟩,⟨Z3224,Z6728,Z3224,Z3224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3253 127),(R (R Z6801 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z731 15),(R (R Z4329 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5140,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),Z6000,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3437,Z7097,(R u65 Z226 65)⟩,⟨(R Z966 u81 81),Z4728,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1977,(R Z5418 u90 90),Z1977,Z1977⟩,⟨(R u113 Z2744 113),Z6248,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z406,Z3661,(R (R Z7495 u24 24) u88 88),Z406⟩,⟨Z1277,(R (R Z4862 u36 36) u100 100),Z1277,Z1277⟩,⟨Z2147,(R (R Z5567 u90 90) u106 106),Z2147,Z2147⟩,⟨(R u49 Z2927 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z582,Z3841,(R (R Z7562 u24 24) u88 88),Z582⟩,⟨Z1471,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1471,Z1471⟩,⟨Z2352,(R (R Z5762 u36 36) u100 100),Z2352,Z2352⟩,⟨Z3124,Z6588,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R u63 Z3273 63),Z6873,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z752 79),(R Z4419 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1791,Z5167,Z1791,Z1791⟩,⟨(R u113 Z2573 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3505,Z7136,(R (R Z273 u22 22) u38 38)⟩,⟨(R u82 Z1011 82),Z4760,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2025,Z5459,Z2025,Z2025⟩,⟨(R u86 Z2794 86),Z6310,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u65 Z450 65),Z3703,(R (R Z7512 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1307,Z4897,Z1307,Z1307⟩,⟨Z2203,Z5602,Z2203,Z2203⟩,⟨Z2972,Z6454,Z2972,Z2972⟩⟩,⟨⟨(R u15 Z634 15),Z3885,Z7648,(R u15 Z634 15)⟩,⟨Z1503,(R (R Z5029 u76 76) u106 106),Z1503,Z1503⟩,⟨(R u102 Z2383 102),(R (R Z5782 u36 36) u100 100),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3175,Z6636,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3321,(R (R Z6950 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R u79 Z786 79),(R (R Z4513 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1900 102),Z5214,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2632 113),Z6095,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3566,(R (R Z7309 u24 24) u88 88),(R u15 Z309 15)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z4813 u90 90),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u102 Z2070 102),(R Z5516 u90 90),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z2841 127),(R (R Z6356 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z482,Z3742,(R (R Z7528 u24 24) u88 88),Z482⟩,⟨Z1381,(R Z4922 u76 76),Z1381,Z1381⟩,⟨Z2243,(R (R (R Z5665 u36 36) u100 100) u106 106),Z2243,Z2243⟩,⟨(R u63 Z3037 63),Z6507,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z682,(R (R (R Z4083 u36 36) u76 76) u100 100),Z7726,Z682⟩,⟨(R u86 Z1541 86),(R Z5066 u106 106),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2454,(R Z5842 u106 106),Z2454,Z2454⟩,⟨Z3203,Z6691,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3380,(R (R Z7068 u24 24) u88 88),(R Z166 u36 36)⟩,⟨Z924,(R (R Z4588 u36 36) u100 100),Z924,Z924⟩,⟨(R u102 Z1960 102),(R (R Z5248 u36 36) u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u124 Z2684 124),Z6139,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨Z366,Z3617,(R (R Z7398 u24 24) u88 88),Z366⟩,⟨Z1174,Z4838,Z1174,Z1174⟩,⟨Z2128,(R Z5538 u90 90),Z2128,Z2128⟩,⟨(R Z2884 u24 24),(R (R Z6378 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z531 15),Z3774,(R (R Z7546 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1411,(R Z4965 u76 76),Z1411,Z1411⟩,⟨Z2319,(R (R Z5713 u36 36) u100 100),Z2319,Z2319⟩,⟨(R u124 Z3108 124),Z6551,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z708,(R (R Z4152 u36 36) u100 100),Z7845,Z708⟩,⟨Z1629,(R Z5109 u90 90),Z1629,Z1629⟩,⟨Z2504,Z5955,Z2504,Z2504⟩,⟨Z3228,Z6741,Z3228,Z3228⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3235 63),(R (R Z6765 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z715,Z4180,Z715,Z715⟩,⟨Z1655,Z5116,Z1655,Z1655⟩,⟨(R u49 Z2514 49),(R (R Z5973 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3397,(R (R Z7086 u24 24) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z941,Z4640,Z941,Z941⟩,⟨(R u102 Z1965 102),(R (R Z5269 u36 36) u100 100),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u49 Z2701 49),Z6148,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z383,Z3633,(R (R Z7406 u24 24) u88 88),Z383⟩,⟨Z1235,Z4846,Z1235,Z1235⟩,⟨Z2135,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2135,Z2135⟩,⟨Z2902,(R (R Z6383 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u79 Z557 79),Z3810,(R (R Z7551 u24 24) u88 88),(R u79 Z557 79)⟩,⟨(R u124 Z1429 124),(R (R Z4971 u76 76) u90 90),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2339,Z5728,Z2339,Z2339⟩,⟨(R u124 Z3113 124),Z6559,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3258 127),Z6813,(R u1 Z36 1)⟩,⟨(R u15 Z741 15),(R Z4372 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1736 u36 36),Z5145,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2542 49),Z6013,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3456,Z7114,(R u65 Z238 65)⟩,⟨Z979,(R (R (R Z4741 u36 36) u76 76) u100 100),Z979,Z979⟩,⟨Z2002,(R Z5426 u90 90),Z2002,Z2002⟩,⟨Z2764,Z6276,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z421 1),Z3670,(R (R Z7501 u24 24) u88 88),(R u1 Z421 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z4876 u106 106),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2152,(R Z5577 u90 90),Z2152,Z2152⟩,⟨(R u113 Z2940 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z589,Z3854,Z7567,Z589⟩,⟨Z1490,(R (R Z5005 u76 76) u106 106),Z1490,Z1490⟩,⟨Z2361,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2361,Z2361⟩,⟨(R u63 Z3137 63),Z6608,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3294 127),(R (R Z6887 u24 24) u88 88),Z88⟩,⟨Z758,(R Z4444 u106 106),Z758,Z758⟩,⟨(R Z1814 u100 100),(R Z5174 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2594,Z6063,Z2594,Z2594⟩⟩,⟨⟨(R u86 Z285 86),Z3521,Z7162,(R u86 Z285 86)⟩,⟨(R Z1046 u22 22),Z4769,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2038,(R (R Z5469 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6323,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨Z462,Z3716,(R (R Z7517 u24 24) u88 88),Z462⟩,⟨Z1343,(R Z4906 u76 76),Z1343,Z1343⟩,⟨Z2218,(R (R Z5614 u36 36) u100 100),Z2218,Z2218⟩,⟨(R Z2988 u60 60),Z6472,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4012 u36 36) u100 100),Z7665,(R u79 Z656 79)⟩,⟨Z1512,(R (R Z5038 u76 76) u106 106),Z1512,Z1512⟩,⟨(R u102 Z2394 102),(R Z5818 u106 106),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3188,Z6655,Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z139,Z3328,(R (R Z6956 u24 24) u88 88),Z139⟩,⟨(R u79 Z794 79),(R (R Z4560 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1911,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1911,Z1911⟩,⟨Z2645,(R (R Z6114 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u79 Z335 79),Z3585,(R (R Z7314 u24 24) u88 88),(R u79 Z335 79)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z4819 u90 90) u106 106),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2083,(R (R (R Z5522 u36 36) u90 90) u100 100),Z2083,Z2083⟩,⟨(R u127 Z2852 127),(R (R Z6363 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3758,(R (R Z7534 u24 24) u88 88),(R (R Z507 u76 76) u106 106)⟩,⟨Z1393,(R Z4931 u76 76),Z1393,Z1393⟩,⟨(R Z2264 u36 36),Z5683,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u127 Z3056 127),Z6522,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z691,(R Z4100 u76 76),Z7758,Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5092 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2478,Z5853,Z2478,Z2478⟩,⟨Z3214,Z6710,Z3214,Z3214⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3244 63),(R (R Z6793 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z720,(R (R Z4213 u36 36) u100 100),Z720,Z720⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5128 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),Z5984,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z194,Z3417,(R (R Z7090 u24 24) u88 88),Z194⟩,⟨Z950,(R Z4664 u106 106),Z950,Z950⟩,⟨(R u102 Z1969 102),(R (R Z5274 u36 36) u100 100),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2719 49),Z6156,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z397,Z3641,Z7432,Z397⟩,⟨Z1247,Z4853,Z1247,Z1247⟩,⟨Z2140,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2140,Z2140⟩,⟨(R Z2909 u88 88),(R (R Z6388 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z573,Z3817,(R (R Z7555 u24 24) u88 88),Z573⟩,⟨Z1452,(R (R Z4975 u76 76) u90 90),Z1452,Z1452⟩,⟨Z2343,(R Z5737 u106 106),Z2343,Z2343⟩,⟨(R u124 Z3117 124),Z6568,(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3262 127),Z6843,(R u1 Z42 1)⟩,⟨(R u79 Z745 79),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1782,(R (R Z5151 u36 36) u100 100),Z1782,Z1782⟩,⟨(R u49 Z2547 49),Z6031,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z249,Z3463,Z7122,Z249⟩,⟨(R u82 Z998 82),(R Z4748 u76 76),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2009,Z5432,Z2009,Z2009⟩,⟨(R (R Z2779 u22 22) u38 38),Z6292,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3688,(R (R Z7505 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1292,(R Z4884 u106 106),Z1292,Z1292⟩,⟨Z2156,(R Z5583 u90 90),Z2156,Z2156⟩,⟨(R u113 Z2952 113),Z6420,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z619 15),Z3873,Z7626,(R u15 Z619 15)⟩,⟨Z1494,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1494,Z1494⟩,⟨(R Z2370 u38 38),(R (R (R Z5773 u36 36) u100 100) u106 106),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3153 127),Z6616,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3298 127),Z6920,(R u1 Z92 1)⟩,⟨(R u15 Z762 15),(R (R Z4476 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1886,Z5183,Z1886,Z1886⟩,⟨(R u49 Z2598 49),Z6079,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3539,Z7166,(R u86 Z290 86)⟩,⟨(R u86 Z1053 86),Z4776,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5503,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),Z6338,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z471,Z3726,(R (R Z7521 u24 24) u88 88),Z471⟩,⟨Z1351,(R Z4910 u76 76),Z1351,Z1351⟩,⟨Z2229,(R Z5634 u106 106),Z2229,Z2229⟩,⟨(R u124 Z2992 124),Z6488,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4067 u76 76) u90 90),Z7685,(R u79 Z660 79)⟩,⟨(R u86 Z1528 86),(R Z5047 u76 76),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5824,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3196,Z6667,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z149,Z3355,Z6977,Z149⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4568 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1953 102),(R Z5231 u90 90),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R (R Z2668 u36 36) u60 60),Z6124,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩⟩,⟨⟨(R u79 Z344 79),Z3593,(R (R Z7318 u24 24) u88 88),(R u79 Z344 79)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z4823 u90 90),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2105,(R Z5528 u90 90),Z2105,Z2105⟩,⟨Z2870,(R (R Z6368 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z3762,(R (R Z7538 u24 24) u88 88),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1397,(R Z4954 u76 76),Z1397,Z1397⟩,⟨(R u124 Z2274 124),Z5694,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3063 127),Z6536,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z695,(R Z4120 u76 76),Z7766,Z695⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5101,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2494,Z5863,Z2494,Z2494⟩,⟨Z3220,Z6719,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3250 127),(R (R Z6798 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z726 15),(R Z4227 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5135,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2530 113),Z5992,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3433,(R (R Z7094 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z961,Z4708,Z961,Z961⟩,⟨(R u102 Z1973 102),(R Z5294 u106 106),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2738 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3647,(R (R Z7491 u24 24) u88 88),(R Z403 u88 88)⟩,⟨Z1260,Z4858,Z1260,Z1260⟩,⟨Z2144,(R Z5562 u90 90),Z2144,Z2144⟩,⟨(R u49 Z2920 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z579,Z3830,(R (R Z7559 u24 24) u88 88),Z579⟩,⟨Z1465,(R (R Z4984 u76 76) u106 106),Z1465,Z1465⟩,⟨Z2348,Z5749,Z2348,Z2348⟩,⟨(R u124 Z3121 124),Z6580,(R u124 Z3121 124),(R u124 Z3121 124)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R u63 Z3267 63),Z6851,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z749 79),(R Z4408 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1787 u36 36),(R (R Z5156 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2570 113),(R (R Z6045 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3498,Z7131,(R (R Z270 u22 22) u38 38)⟩,⟨Z1005,Z4756,Z1005,Z1005⟩,⟨Z2016,Z5456,Z2016,Z2016⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6304,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u65 Z446 65),Z3697,(R (R Z7509 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1300,Z4891,Z1300,Z1300⟩,⟨Z2162,Z5594,Z2162,Z2162⟩,⟨(R u113 Z2958 113),Z6448,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z630 15),Z3879,Z7641,(R u15 Z630 15)⟩,⟨Z1499,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1499,Z1499⟩,⟨Z2377,(R (R Z5778 u36 36) u100 100),Z2377,Z2377⟩,⟨(R u127 Z3164 127),Z6631,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3318,(R (R Z6947 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u15 Z766 15),Z4500,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1896 u38 38),(R Z5208 u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2622 113),Z6087,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3557,Z7304,(R u15 Z302 15)⟩,⟨Z1063,(R (R Z4803 u36 36) u100 100),Z1063,Z1063⟩,⟨(R u102 Z2059 102),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2834 127),(R (R Z6350 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z478,Z3735,(R (R Z7525 u24 24) u88 88),Z478⟩,⟨Z1370,(R Z4917 u76 76),Z1370,Z1370⟩,⟨Z2240,Z5657,Z2240,Z2240⟩,⟨(R u63 Z3030 63),Z6496,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z677,(R Z4077 u76 76),Z7696,Z677⟩,⟨(R u86 Z1535 86),(R Z5059 u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5834,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3200,Z6679,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3373,Z7026,(R Z163 u36 36)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z4580 u36 36) u100 100),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1957 102),(R Z5240 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2673 u36 36) u60 60),Z6132,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩⟩,⟨⟨Z354,Z3614,Z7348,Z354⟩,⟨(R Z1154 u24 24),(R (R Z4828 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2121,(R (R Z5535 u90 90) u106 106),Z2121,Z2121⟩,⟨(R Z2881 u24 24),(R (R Z6373 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z518 15),Z3767,(R (R Z7543 u24 24) u88 88),(R u15 Z518 15)⟩,⟨Z1405,(R (R Z4959 u76 76) u106 106),Z1405,Z1405⟩,⟨Z2304,(R (R (R Z5710 u36 36) u100 100) u106 106),Z2304,Z2304⟩,⟨(R u124 Z3105 124),Z6544,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z703,Z4144,Z7836,Z703⟩,⟨Z1606,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1606,Z1606⟩,⟨Z2501,(R (R Z5899 u24 24) u88 88),Z2501,Z2501⟩,⟨Z3225,(R (R Z6734 u24 24) u88 88),Z3225,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3254 127),(R (R Z6802 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z732 15),(R (R Z4331 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,(R Z5141 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2535 113),Z6004,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3439,Z7102,(R u65 Z227 65)⟩,⟨(R Z967 u81 81),(R Z4733 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1978,(R Z5419 u90 90),Z1978,Z1978⟩,⟨(R u113 Z2745 113),Z6255,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3663,(R (R Z7496 u24 24) u88 88),(R u1 Z408 1)⟩,⟨Z1280,(R (R Z4863 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2148,(R (R Z5568 u90 90) u106 106),Z2148,Z2148⟩,⟨(R u49 Z2929 49),(R (R Z6396 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z585,Z3842,(R (R Z7563 u24 24) u88 88),Z585⟩,⟨Z1478,(R Z4994 u76 76),Z1478,Z1478⟩,⟨Z2354,(R (R Z5763 u36 36) u100 100),Z2354,Z2354⟩,⟨(R u63 Z3125 63),Z6595,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 Z3274 63),Z6876,(R u65 Z68 65)⟩,⟨(R u79 Z753 79),(R Z4420 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1808,Z5168,Z1808,Z1808⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6054,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3506,Z7140,(R u86 Z276 86)⟩,⟨(R u82 Z1012 82),(R Z4761 u106 106),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2027,Z5461,Z2027,Z2027⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6311,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u65 Z452 65),Z3706,(R (R Z7513 u24 24) u88 88),(R u65 Z452 65)⟩,⟨(R Z1310 u18 18),Z4898,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2204,(R (R Z5609 u36 36) u100 100),Z2204,Z2204⟩,⟨Z2975,Z6456,Z2975,Z2975⟩⟩,⟨⟨(R u79 Z645 79),Z3886,Z7650,(R u79 Z645 79)⟩,⟨Z1504,(R Z5030 u76 76),Z1504,Z1504⟩,⟨Z2384,(R (R Z5783 u36 36) u100 100),Z2384,Z2384⟩,⟨Z3177,Z6639,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3324,(R (R Z6952 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R u79 Z787 79),(R (R Z4515 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1901 102),Z5218,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2633 113),Z6098,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3572,(R (R Z7310 u24 24) u88 88),(R u15 Z320 15)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z4814 u90 90),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u102 Z2071 102),(R Z5517 u90 90),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z2846 127),(R (R Z6357 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z483,Z3745,(R (R Z7529 u24 24) u88 88),Z483⟩,⟨Z1388,(R (R Z4923 u76 76) u90 90),Z1388,Z1388⟩,⟨Z2246,(R (R Z5668 u36 36) u100 100),Z2246,Z2246⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6512,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z683,(R (R (R Z4084 u36 36) u76 76) u100 100),Z7729,Z683⟩,⟨Z1542,Z5069,Z1542,Z1542⟩,⟨Z2465,(R Z5843 u106 106),Z2465,Z2465⟩,⟨Z3208,Z6695,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3392,(R (R Z7082 u24 24) u88 88),(R Z167 u36 36)⟩,⟨Z935,(R Z4624 u106 106),Z935,Z935⟩,⟨(R u102 Z1961 102),(R Z5251 u106 106),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u124 Z2688 124),Z6140,(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R Z374 u24 24),Z3618,(R (R Z7399 u24 24) u88 88),(R Z374 u24 24)⟩,⟨(R Z1176 u88 88),(R (R Z4839 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2130 u106 106),(R Z5539 u90 90),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2885 u24 24),(R (R Z6379 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z550 79),Z3793,(R (R Z7547 u24 24) u88 88),(R u79 Z550 79)⟩,⟨(R Z1417 u60 60),(R (R Z4966 u76 76) u90 90),(R Z1417 u60 60),(R Z1417 u60 60)⟩,⟨Z2326,(R (R Z5714 u36 36) u100 100),Z2326,Z2326⟩,⟨(R u124 Z3109 124),Z6552,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z709,(R Z4161 u106 106),Z7846,Z709⟩,⟨(R Z1630 u24 24),(R Z5111 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2505,Z5956,Z2505,Z2505⟩,⟨Z3229,Z6742,Z3229,Z3229⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3237 63),Z6777,(R u1 Z8 1)⟩,⟨Z716,Z4188,Z716,Z716⟩,⟨(R Z1656 u88 88),(R (R Z5117 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2515 49),(R (R Z5974 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3399,(R (R Z7087 u24 24) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z943,(R Z4652 u106 106),Z943,Z943⟩,⟨(R u102 Z1966 102),(R (R (R Z5270 u36 36) u100 100) u106 106),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u49 Z2706 49),Z6151,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z386,Z3635,(R (R Z7408 u24 24) u88 88),Z386⟩,⟨Z1236,(R (R Z4849 u36 36) u100 100),Z1236,Z1236⟩,⟨Z2137,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2137,Z2137⟩,⟨Z2906,(R (R Z6384 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R Z562 u76 76),Z3811,(R (R Z7552 u24 24) u88 88),(R Z562 u76 76)⟩,⟨(R u124 Z1438 124),(R (R (R Z4972 u76 76) u90 90) u106 106),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2340,(R Z5733 u106 106),Z2340,Z2340⟩,⟨(R u124 Z3114 124),Z6562,(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3259 127),Z6818,(R u1 Z37 1)⟩,⟨(R u79 Z742 79),(R Z4376 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1737 u38 38),Z5147,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2543 49),Z6015,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3458,Z7117,(R u65 Z239 65)⟩,⟨Z980,(R Z4743 u76 76),Z980,Z980⟩,⟨Z2004,(R Z5427 u90 90),Z2004,Z2004⟩,⟨(R (R Z2776 u22 22) u38 38),Z6280,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z423 1),Z3680,(R (R Z7502 u24 24) u88 88),(R u1 Z423 1)⟩,⟨(R Z1287 u81 81),Z4879,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2153,(R Z5578 u90 90),Z2153,Z2153⟩,⟨(R u113 Z2943 113),Z6408,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z590,Z3861,Z7577,Z590⟩,⟨Z1491,(R Z5008 u76 76),Z1491,Z1491⟩,⟨Z2364,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2364,Z2364⟩,⟨(R u63 Z3140 63),Z6611,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 (R u124 Z3295 124) 127),Z6889,(R u1 Z89 1)⟩,⟨(R u15 Z759 15),Z4448,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1815 u100 100),(R Z5175 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2595 49),Z6067,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3524,Z7163,(R u86 Z287 86)⟩,⟨(R Z1048 u22 22),(R Z4770 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2039,(R (R Z5472 u36 36) u100 100),Z2039,Z2039⟩,⟨Z2806,Z6326,Z2806,Z2806⟩⟩,⟨⟨Z465,Z3718,(R (R Z7518 u24 24) u88 88),Z465⟩,⟨Z1345,(R (R Z4907 u76 76) u90 90),Z1345,Z1345⟩,⟨Z2219,(R (R Z5616 u36 36) u100 100),Z2219,Z2219⟩,⟨(R Z2989 u60 60),Z6474,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4049 u76 76),Z7674,(R u79 Z657 79)⟩,⟨Z1513,(R (R Z5039 u76 76) u106 106),Z1513,Z1513⟩,⟨(R Z2397 u106 106),(R Z5819 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3191,Z6656,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z141,Z3351,(R (R Z6957 u24 24) u88 88),Z141⟩,⟨(R Z810 u76 76),(R (R (R Z4561 u36 36) u100 100) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1923,(R (R Z5228 u90 90) u106 106),Z1923,Z1923⟩,⟨Z2647,(R (R Z6115 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z340 79),Z3587,(R (R Z7315 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z4820 u90 90),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2084,(R (R Z5525 u90 90) u106 106),Z2084,Z2084⟩,⟨Z2855,(R (R Z6364 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z3759,(R (R Z7535 u24 24) u88 88),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1394,(R Z4933 u76 76),Z1394,Z1394⟩,⟨(R Z2265 u60 60),Z5684,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u127 Z3057 127),Z6527,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z692,(R Z4104 u76 76),Z7759,Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5095 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2479,Z5856,Z2479,Z2479⟩,⟨Z3215,Z6712,Z3215,Z3215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3247 63),(R (R Z6794 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z721,(R (R Z4215 u36 36) u100 100),Z721,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5131 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),Z5986,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3418,(R (R Z7091 u24 24) u88 88),(R u1 Z195 1)⟩,⟨Z951,(R Z4672 u106 106),Z951,Z951⟩,⟨(R u102 Z1970 102),(R (R Z5276 u36 36) u100 100),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2727 113),Z6159,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3642,Z7436,(R Z400 u88 88)⟩,⟨Z1254,Z4854,Z1254,Z1254⟩,⟨Z2141,(R (R Z5559 u90 90) u106 106),Z2141,Z2141⟩,⟨(R Z2910 u88 88),(R (R Z6389 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z574,Z3823,(R (R Z7556 u24 24) u88 88),Z574⟩,⟨Z1454,(R (R Z4976 u76 76) u90 90),Z1454,Z1454⟩,⟨Z2344,Z5739,Z2344,Z2344⟩,⟨(R u124 Z3118 124),Z6571,(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3263 127),Z6844,(R u1 Z44 1)⟩,⟨(R u79 Z746 79),(R Z4392 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1783,(R (R Z5152 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u49 Z2549 49),Z6039,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z258,Z3464,Z7123,Z258⟩,⟨(R u82 Z999 82),Z4751,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2010,Z5443,Z2010,Z2010⟩,⟨(R u86 Z2783 86),(R (R Z6294 u24 24) u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z437 65),Z3689,(R (R Z7506 u24 24) u88 88),(R u65 Z437 65)⟩,⟨Z1294,(R Z4885 u106 106),Z1294,Z1294⟩,⟨Z2158,(R Z5585 u90 90),Z2158,Z2158⟩,⟨(R u113 Z2953 113),Z6423,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z620 15),Z3874,Z7633,(R u15 Z620 15)⟩,⟨Z1495,(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106),Z1495,Z1495⟩,⟨(R Z2372 u38 38),(R (R Z5774 u36 36) u100 100),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3154 127),Z6619,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 Z3299 127),Z6927,(R u1 Z103 1)⟩,⟨(R u15 Z763 15),Z4484,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1892 u38 38),Z5186,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2609 49),Z6080,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3542,Z7169,(R u102 (R u86 Z292 86) 102)⟩,⟨(R u86 Z1057 86),Z4780,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5505,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),Z6343,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z472,Z3727,(R (R Z7522 u24 24) u88 88),Z472⟩,⟨Z1356,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1356,Z1356⟩,⟨Z2236,Z5639,Z2236,Z2236⟩,⟨(R u124 Z3002 124),Z6492,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z669,(R (R Z4068 u76 76) u90 90),Z7687,Z669⟩,⟨Z1529,(R Z5050 u76 76),Z1529,Z1529⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5827,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3197,Z6672,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z152,Z3357,Z6978,Z152⟩,⟨(R u86 (R u82 Z902 82) 86),(R (R Z4572 u36 36) u100 100),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u102 Z1954 102),(R Z5234 u90 90),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2670 u36 36),Z6127,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u79 Z346 79),Z3595,(R (R Z7319 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1129,(R Z4825 u90 90),Z1129,Z1129⟩,⟨Z2107,(R Z5529 u90 90),Z2107,Z2107⟩,⟨Z2871,(R (R Z6370 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z512,Z3763,(R (R Z7539 u24 24) u88 88),Z512⟩,⟨Z1399,(R Z4955 u76 76),Z1399,Z1399⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z5702,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R u124 Z3099 124),Z6539,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z696,(R Z4133 u90 90),Z7767,Z696⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5102 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2495,Z5865,Z2495,Z2495⟩,⟨Z3221,Z6722,Z3221,Z3221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3251 127),(R (R Z6799 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z727 15),Z4252,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5137,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2531 113),Z5996,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3434,Z7095,(R u1 Z211 1)⟩,⟨(R Z964 u81 81),Z4712,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1975 102),(R Z5297 u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2739 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3649,(R (R Z7493 u24 24) u88 88),(R Z404 u88 88)⟩,⟨Z1273,(R (R Z4860 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2145,(R Z5563 u90 90),Z2145,Z2145⟩,⟨(R u49 Z2921 49),(R (R Z6393 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z580,Z3831,(R (R Z7560 u24 24) u88 88),Z580⟩,⟨Z1469,(R Z4987 u76 76),Z1469,Z1469⟩,⟨Z2349,Z5751,Z2349,Z2349⟩,⟨(R u124 Z3122 124),Z6584,(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u63 Z3268 63),Z6869,(R u65 Z65 65)⟩,⟨(R u79 Z750 79),(R Z4412 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1788 u36 36),(R Z5165 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z6046 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3500,Z7132,(R (R Z271 u22 22) u38 38)⟩,⟨Z1006,Z4757,Z1006,Z1006⟩,⟨Z2022,(R Z5457 u106 106),Z2022,Z2022⟩,⟨(R u86 Z2792 86),Z6306,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u65 Z447 65),Z3699,(R (R Z7510 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1301,Z4893,Z1301,Z1301⟩,⟨Z2189,(R (R Z5598 u36 36) u100 100),Z2189,Z2189⟩,⟨Z2961,Z6450,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z631 15),Z3880,Z7642,(R u15 Z631 15)⟩,⟨Z1500,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1500,Z1500⟩,⟨Z2378,(R (R Z5779 u36 36) u100 100),Z2378,Z2378⟩,⟨(R u127 Z3165 127),Z6632,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3319,(R (R Z6948 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R u15 Z767 15),Z4504,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1897,Z5209,Z1897,Z1897⟩,⟨(R u113 Z2623 113),Z6090,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3561,(R (R Z7307 u24 24) u88 88),(R u15 Z305 15)⟩,⟨(R Z1075 u81 81),Z4805,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u102 Z2060 102),(R (R Z5514 u90 90) u106 106),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z2837 127),(R (R Z6352 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z480,Z3739,(R (R Z7526 u24 24) u88 88),Z480⟩,⟨Z1375,(R Z4918 u76 76),Z1375,Z1375⟩,⟨Z2241,Z5659,Z2241,Z2241⟩,⟨(R u63 Z3031 63),Z6500,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z678,(R Z4079 u76 76),Z7713,Z678⟩,⟨Z1536,(R (R Z5063 u36 36) u100 100),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5836,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3201,Z6683,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3375,(R (R Z7054 u24 24) u88 88),(R Z164 u36 36)⟩,⟨Z917,(R (R Z4585 u36 36) u100 100),Z917,Z917⟩,⟨(R u102 Z1958 102),Z5243,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u124 Z2678 124),Z6135,(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨Z357,Z3615,Z7353,Z357⟩,⟨Z1167,(R Z4831 u106 106),Z1167,Z1167⟩,⟨Z2122,(R Z5536 u90 90),Z2122,Z2122⟩,⟨(R Z2882 u24 24),(R (R Z6375 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u15 Z519 15),Z3769,(R (R Z7544 u24 24) u88 88),(R u15 Z519 15)⟩,⟨Z1406,(R Z4962 u76 76),Z1406,Z1406⟩,⟨Z2314,(R (R Z5711 u36 36) u100 100),Z2314,Z2314⟩,⟨(R u124 Z3106 124),Z6547,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z704,(R (R Z4149 u36 36) u100 100),Z7839,Z704⟩,⟨(R Z1627 u24 24),(R Z5107 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2502,Z5902,Z2502,Z2502⟩,⟨Z3226,Z6738,Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u127 Z3255 127),(R (R Z6803 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z734 15),(R (R Z4332 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5142,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2537 113),Z6008,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3451,Z7107,(R u65 Z232 65)⟩,⟨(R Z969 u81 81),(R Z4736 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1989,(R Z5420 u90 90),Z1989,Z1989⟩,⟨Z2750,Z6256,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z411 1),Z3665,(R (R Z7498 u24 24) u88 88),(R u1 Z411 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z4864 u36 36) u100 100),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2149,(R (R Z5569 u90 90) u106 106),Z2149,Z2149⟩,⟨(R u49 Z2930 49),(R (R Z6397 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z586,Z3847,(R (R Z7564 u24 24) u88 88),Z586⟩,⟨Z1479,(R (R Z4995 u76 76) u106 106),Z1479,Z1479⟩,⟨Z2355,(R (R Z5764 u36 36) u100 100),Z2355,Z2355⟩,⟨(R u63 Z3126 63),Z6600,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R u127 (R u124 Z3291 124) 127),Z6877,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z754 79),Z4424,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1809,Z5169,Z1809,Z1809⟩,⟨(R u113 Z2575 113),Z6056,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3508,Z7147,(R u86 Z281 86)⟩,⟨Z1016,Z4764,Z1016,Z1016⟩,⟨Z2028,(R (R Z5465 u36 36) u100 100),Z2028,Z2028⟩,⟨(R u102 Z2796 102),Z6312,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z455,Z3707,(R (R Z7514 u24 24) u88 88),Z455⟩,⟨(R Z1313 u18 18),Z4900,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2209,(R (R (R Z5610 u36 36) u100 100) u106 106),Z2209,Z2209⟩,⟨Z2984,Z6460,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z3934 u36 36) u100 100),Z7651,(R u79 Z646 79)⟩,⟨Z1506,(R Z5032 u76 76),Z1506,Z1506⟩,⟨(R u102 Z2388 102),(R (R Z5785 u36 36) u100 100),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3182,Z6643,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3325,(R (R Z6953 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R u79 Z788 79),(R (R Z4516 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1905 102),(R Z5222 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2634 113),Z6100,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3575,(R (R Z7311 u24 24) u88 88),(R u79 Z328 79)⟩,⟨(R u86 Z1110 86),(R Z4815 u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u102 Z2072 102),(R Z5518 u90 90),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z2847 127),(R (R Z6358 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z484,Z3746,(R (R Z7530 u24 24) u88 88),Z484⟩,⟨Z1389,(R Z4925 u76 76),Z1389,Z1389⟩,⟨Z2249,(R (R Z5669 u36 36) u100 100),Z2249,Z2249⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6515,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z688,(R Z4089 u76 76),Z7754,Z688⟩,⟨(R u86 Z1546 86),Z5070,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2475,(R Z5846 u106 106),Z2475,Z2475⟩,⟨Z3209,Z6700,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z173,Z3393,(R (R Z7083 u24 24) u88 88),Z173⟩,⟨Z938,Z4628,Z938,Z938⟩,⟨(R u102 Z1962 102),Z5254,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u124 Z2691 124),Z6143,(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨(R Z377 u24 24),Z3619,(R (R Z7400 u24 24) u88 88),(R Z377 u24 24)⟩,⟨(R Z1177 u88 88),Z4841,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2131 u106 106),(R Z5541 u90 90),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2886,(R (R Z6380 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z551 79),Z3794,(R (R Z7548 u24 24) u88 88),(R u79 Z551 79)⟩,⟨(R Z1418 u60 60),(R (R Z4967 u76 76) u90 90),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2327,(R (R Z5716 u36 36) u100 100),Z2327,Z2327⟩,⟨(R u124 Z3110 124),Z6555,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z710,(R Z4163 u106 106),Z7852,Z710⟩,⟨(R Z1631 u24 24),(R Z5112 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2509 49),Z5959,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3232 63),Z6743,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39487 ok39487)
