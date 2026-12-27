import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s30512 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3260747) (lf 108857557303332) (lf 90119)) (node (lf 855771900466610318) (lf 7526974222785304559632) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 581701) (lf 9150548929844295155764) (lf 581701) (lf 581701)) (node (lf 16175194343) (lf 891787497707765768) (lf 16175194343) (lf 16175194343))) (node (node (lf 684626317392527492) (lf 3441021) (lf 9002920932959310135346) (lf 684626317392527492)) (node (lf 11745419407) (lf 864774695634141208) (lf 11745419407) (lf 11745419407)) (node (lf 131955221430416) (lf 9150566957436944203852) (lf 131955221430416) (lf 131955221430416)) (node (lf 16712130775) (lf 8117450172732132589576) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 107212853379100) (lf 990907372917162066) (lf 12013756563)) (node (lf 101717107957927) (lf 7527091322972686172188) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900403601495457816) (lf 111063492804620) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 974943) (lf 891820483057057804) (lf 974943) (lf 974943))) (node (node (lf 101715631349909) (lf 927843788759089210) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550840477) (lf 1116998268757737512) (lf 12550840477) (lf 12550840477)) (node (lf 1892547) (lf 12818677802) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 7453367392674450538516) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3293523) (lf 7231925408891845099558) (lf 1335435)) (node (lf 303139) (lf 1134986279256391696) (lf 303139) (lf 303139)) (node (lf 99740291233317385788735498) (lf 9150548930943806783542) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986913395) (lf 8117233999950018412552) (lf 7986913395) (lf 7986913395))) (node (node (lf 15944059559941) (lf 89619861667856) (lf 891813887195267128) (lf 15944059559941)) (node (lf 63225878454323) (lf 7084369463003828371480) (lf 63225878454323) (lf 63225878454323)) (node (lf 8929206034056095482002) (lf 9298239990318203011150) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140754200477940) (lf 74774039166984) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 83418980840614172431630340) (lf 112161125400616) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 8855355975473992138780) (lf 31339772813337) (lf 31339772813337)) (node (lf 990912328639266970) (lf 882786897200971796) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8658067521) (lf 111057922768908) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361547) (lf 1116999922857476160) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 138546787287080) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 909834883244310596) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 8117513229723985657876) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3342685) (lf 9002902911963730853926) (lf 10000343173)) (node (lf 56628540153895) (lf 7527136352371890192400) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132458688525) (lf 9298077853035035983936) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727597867123) (lf 6789149491433807593480) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892722831) (lf 1134996725959720976) (lf 7453376426261984362564) (lf 13892722831)) (node (lf 31339638579221) (lf 9298077831044803428376) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610133) (lf 666607518017028104) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980598971) (lf 81371108376588) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691192343) (lf 918829992434565166) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023577) (lf 864786790262095912) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839352759550854397980) (lf 108864469516324) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3252619) (lf 909808493555646484) (lf 3252619) (lf 3252619))) (node (node (lf 10478164980977407000588) (lf 1135020366734786638) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 581699) (lf 8855355985369596788782) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 108858899685446) (lf 16577781927) (lf 16577781927)) (node (lf 3424565) (lf 91265370996772) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3539313) (lf 7305739413381651562546) (lf 13355835527)) (node (lf 3825541159) (lf 8043744265628499492880) (lf 3825541159) (lf 3825541159)) (node (lf 12322920488879339913230) (lf 927853679062138956) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136905641320629) (lf 7748434226463977652232) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1187977) (lf 1080953530968047640) (lf 1098986069003272260) (lf 1187977)) (node (lf 12148170901) (lf 85767544438812) (lf 12148170901) (lf 12148170901)) (node (lf 135804116066455) (lf 105012488142856) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067245789) (lf 1098969576328445964) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 13745439023113) (lf 981883685752750132) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116998273120780440) (lf 918834384642424872) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1810593) (lf 860288695038050342) (lf 1810593) (lf 1810593)) (node (lf 3440913) (lf 6789203541226405904404) (lf 3440913) (lf 3440913))) (node (node (lf 778267) (lf 1135039058432458864) (lf 778267) (lf 778267)) (node (lf 1630279) (lf 864790090139303988) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 120959097602136) (lf 16846250187) (lf 16846250187)) (node (lf 3375425) (lf 882806686598234148) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3391821) (lf 111057922768932) (lf 548883)) (node (lf 2214797329) (lf 9297861653864642740240) (lf 2214797329) (lf 2214797329)) (node (lf 581641) (lf 9298276004821570879540) (lf 581641) (lf 581641)) (node (lf 16040943791) (lf 74774038544392) (lf 16040943791) (lf 16040943791))) (node (node (lf 83572548509828) (lf 3383707) (lf 97863783350322) (lf 83572548509828)) (node (lf 1071961176664227982) (lf 963853888912687128) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033483997203) (lf 9298276018015710412876) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577781975) (lf 891787498916200456) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 1116982328255512604) (lf 1098993765584830546) (lf 1220629)) (node (lf 135802102669479) (lf 7527136358968959959068) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 6376062988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 990899676335603724) (lf 2105583) (lf 2105583))) (node (node (lf 720660063086346376) (lf 918841539252813888) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16980074653) (lf 963882476215304232) (lf 16980074653) (lf 16980074653)) (node (lf 1925283) (lf 909832140035276850) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 882786898073387028) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 7231952430489609371686) (lf 7158066364012550996100)) (node (lf 1368227) (lf 783705505637187600) (lf 1368227) (lf 1368227)) (node (lf 120410416439435) (lf 9150449853951027707962) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986896947) (lf 74769609555976) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887797105876965343236) (lf 837759150552727568) (lf 909828287046959160) (lf 9887797105876965343236)) (node (lf 92487031319406406334308386) (lf 9150404799263056248856) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48933972369429) (lf 1135024762163740756) (lf 48933972369429) (lf 48933972369429)) (node (lf 140754200477880) (lf 1098953083654602760) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 99516339626131) (lf 117658683621416) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023607) (lf 8043708243428550230044) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 105013293285396) (lf 1810525) (lf 1810525)) (node (lf 17249050865) (lf 1098993765584617484) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698111123) (lf 112161125466188) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 1117012562409111592) (lf 1564847) (lf 1564847)) (node (lf 16376438980) (lf 990899682979577924) (lf 16376438980) (lf 16376438980)) (node (lf 3162411) (lf 81371108933652) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3228003) (lf 1098969576329019430) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 9150449830861283524624) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551661581) (lf 1080969471202066496) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727597867061) (lf 8117315064743311228936) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706439) (lf 810737553325326360) (lf 9002902928456405270596) (lf 13892706439)) (node (lf 64324987412501) (lf 963853888913047576) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 105012487602184) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250171) (lf 97859890610188) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838921751) (lf 1080959579020197934) (lf 5838921751) (lf 5838921751)) (node (lf 94300641436780481642561560) (lf 1116988373152940072) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 16980353243) (lf 115455096930340) (lf 16980353243) (lf 16980353243)) (node (lf 3318163) (lf 1098959680723779604) (lf 3318163) (lf 3318163))) (node (node (lf 14832345243) (lf 131954482479188) (lf 14832345243) (lf 14832345243)) (node (lf 1630403) (lf 1080959575597416494) (lf 1630403) (lf 1630403)) (node (lf 8121016361) (lf 945866978798223434) (lf 8121016361) (lf 8121016361)) (node (lf 3473719) (lf 101158828195876) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1122313) (lf 3342709) (lf 7305793456577180106802) (lf 1122313)) (node (lf 2751766537) (lf 9298275985030361579536) (lf 2751766537) (lf 2751766537)) (node (lf 16040714439) (lf 9150512914241415659596) (lf 16040714439) (lf 16040714439)) (node (lf 1135043461982863588) (lf 7231952413996934955016) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1812111379) (lf 89620666974236) (lf 909835983628353606) (lf 1812111379)) (node (lf 16443187381) (lf 1116978477548240924) (lf 16443187381) (lf 16443187381)) (node (lf 135254360244374) (lf 105013292728332) (lf 135254360244374) (lf 135254360244374)) (node (lf 17249050869) (lf 891810587452260364) (lf 17249050869) (lf 17249050869))) (node (node (lf 48929945329673) (lf 837769597188259894) (lf 48929945329673) (lf 48929945329673)) (node (lf 67623924949035) (lf 1135007169977434152) (lf 67623924949035) (lf 67623924949035)) (node (lf 843843) (lf 105014501244966) (lf 843843) (lf 843843)) (node (lf 3178773) (lf 7748434233061047418900) (lf 3178773) (lf 3178773))) (node (node (lf 778255) (lf 684626310882066448) (lf 778255) (lf 778255)) (node (lf 5839052807) (lf 9150449850652492824628) (lf 5839052807) (lf 5839052807)) (node (lf 68727060930661) (lf 134153237332056) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506497) (lf 101160975794212) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 1098993765584617508) (lf 1204357)) (node (lf 10805813393) (lf 837748699420753936) (lf 10805813393) (lf 10805813393)) (node (lf 729097) (lf 9150449851752004452406) (lf 729097) (lf 729097)) (node (lf 8855513644349823500462) (lf 666607514460258312) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033271307) (lf 89619861889040) (lf 1098976173398786098) (lf 5033271307)) (node (lf 16174817455) (lf 783709903683698712) (lf 16174817455) (lf 16174817455)) (node (lf 102158438002440724053245970) (lf 1117005965339295822) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147509) (lf 909801897425715208) (lf 8121147509) (lf 8121147509))) (node (node (lf 46731190542357) (lf 98966985670696) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 8043645193033766928412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439131) (lf 7248535564) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056383) (lf 945864778902454284) (lf 2056383) (lf 2056383))) (node (node (lf 828750302635262088) (lf 107215269298240) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1482909) (lf 1135019264605519912) (lf 1482909) (lf 1482909)) (node (lf 1876069) (lf 105015306715186) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 891794095985967124) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 8117396146029278461990) (lf 2483101701)) (node (lf 10773348927599102173218) (lf 7527082309176361648144) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8634004080183119200394) (lf 1135009369000935482) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443662547) (lf 891787497707962376) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973575) (lf 927831143100301328) (lf 945857084065988664) (lf 1140973575)) (node (lf 133602945179827) (lf 8855301930079440338968) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327135158341) (lf 1135039055815114836) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615723) (lf 801722100888010764) (lf 8389615723) (lf 8389615723))) (node (node (lf 99516339626117) (lf 136350381572136) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542185) (lf 1080949679992766492) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718605901) (lf 105013293449236) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249018049) (lf 120953527566348) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043618171440365453450) (lf 1080976071694614604) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705568800) (lf 1135043453861691432) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 843815) (lf 1098986074036666436) (lf 843815) (lf 843815)) (node (lf 3359023) (lf 1098959680724369428) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617434119) (lf 3211625) (lf 101160975794218) (lf 2617434119)) (node (lf 819750800901554310) (lf 9150503874056812068880) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758980293) (lf 8855401031261475225664) (lf 13758980293) (lf 13758980293)) (node (lf 68727329169461) (lf 828737101985300488) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9346855575561) (lf 878307490654584856) (lf 909834884116725828) (lf 9346855575561)) (node (lf 64324987297813) (lf 9150548914451132366872) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 882780300131205128) (lf 1761367) (lf 1761367)) (node (lf 68727732084845) (lf 111055640756236) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429659287) (lf 819754092724666420) (lf 14429659287) (lf 14429659287)) (node (lf 136902151184567) (lf 927840484519739432) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353229) (lf 120952655151140) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 7231871355800711905300) (lf 3211529) (lf 3211529))) (node (node (lf 14832345237) (lf 138551552344148) (lf 14832345237) (lf 14832345237)) (node (lf 5704884293) (lf 7084369478396991160372) (lf 5704884293) (lf 5704884293)) (node (lf 991273) (lf 111063493083210) (lf 991273) (lf 991273)) (node (lf 3277113) (lf 828760191729549348) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1677795335) (lf 3449251) (lf 8117450195821876772914) (lf 1677795335)) (node (lf 58827831894059) (lf 7526974227183351070744) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695949) (lf 1080976068271833164) (lf 1695949) (lf 1695949)) (node (lf 1135041812513980596) (lf 828737104132898824) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3422773267) (lf 819744752848519196) (lf 1098987168515063878) (lf 3422773267)) (node (lf 1499191) (lf 7600842270470639566876) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 105014500835340) (lf 48934106603545) (lf 48934106603545)) (node (lf 1056891) (lf 882806686598234124) (lf 1056891) (lf 1056891))) (node (node (lf 84628054252200188107210772) (lf 100066497560630) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16845856947) (lf 1080966172666970152) (lf 16845856947) (lf 16845856947)) (node (lf 106994141370981130044981282) (lf 1098969576328912934) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375385) (lf 7305739396888977145876) (lf 3375385) (lf 3375385))) (node (node (lf 1319055) (lf 684626313834856464) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 9150503893848021368884) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429734148749317144652) (lf 134153237332076) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3227973) (lf 891820483057057828) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 1098999263142838308) (lf 1204359)) (node (lf 1319065) (lf 79170474672144) (lf 1319065) (lf 1319065)) (node (lf 99740291233317385855918146) (lf 9150503894947532996662) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1657395039200723052) (lf 7305577260705321746440) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624369291) (lf 10939433027) (lf 882806687940509752) (lf 13624369291)) (node (lf 131954281660560) (lf 7527082313574408159256) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970954113218) (lf 9150548944137946316878) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8120901689) (lf 945830694444744712) (lf 8120901689) (lf 8120901689))) (node (node (lf 46732801187861) (lf 105564055535656) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 7600977378459460927516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 81370236092436) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058960071049406) (lf 1098987168514752524) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 6107144219) (lf 981891934036115520) (lf 6107144219) (lf 6107144219)) (node (lf 1564735) (lf 117653516222504) (lf 1564735) (lf 1564735)) (node (lf 827429) (lf 990893079265796152) (lf 827429) (lf 827429)) (node (lf 3227941) (lf 909808494495481876) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3178845) (lf 7453367402570055188518) (lf 4630618117)) (node (lf 1368103) (lf 9297969740255699828752) (lf 1368103) (lf 1368103)) (node (lf 51132458688581) (lf 918839882737614912) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846315731) (lf 990866690986508296) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 963877532305375248) (lf 1098979471933505592) (lf 5301985295)) (node (lf 8929061900174174208146) (lf 918817892505059352) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327672078421) (lf 12818571352) (lf 64327672078421) (lf 64327672078421)) (node (lf 8255135803) (lf 909808493555515404) (lf 8255135803) (lf 8255135803))) (node (node (lf 810731505810817156) (lf 819750800632234030) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279119913) (lf 9150548916650155622428) (lf 66524279119913) (lf 66524279119913)) (node (lf 51132995575837) (lf 105015306240036) (lf 51132995575837) (lf 51132995575837)) (node (lf 3187075) (lf 801722100888141844) (lf 3187075) (lf 3187075))) (node (node (lf 51129237020685) (lf 963883583041880142) (lf 51129237020685) (lf 51129237020685)) (node (lf 2105537) (lf 7527136368864564609070) (lf 2105537) (lf 2105537)) (node (lf 6912794663) (lf 945864779774967878) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 882796790993436708) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3309933) (lf 1098987168514752554) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 963849490866536464) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120960038027460) (lf 9150566950839874437184) (lf 120960038027460) (lf 120960038027460)) (node (lf 112434528969722038816768052) (lf 6789203534629336137736) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1224996691971784716) (lf 89620398899224) (lf 945863681135755332) (lf 1224996691971784716)) (node (lf 11363716797751741415444) (lf 819740897712603164) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 103367511432038939215052822) (lf 105012487979016) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020102025499227619420) (lf 134148203511820) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429642887) (lf 98961684070435) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184537) (lf 1080962874132037672) (lf 136902151184537) (lf 136902151184537)) (node (lf 778331) (lf 134153237332004) (lf 778331) (lf 778331)) (node (lf 3293453) (lf 747678909252026388) (lf 3293453) (lf 3293453))) (node (node (lf 270351) (lf 1135024766928781398) (lf 270351) (lf 270351)) (node (lf 112163408068740) (lf 7084387492795500675124) (lf 112163408068740) (lf 112163408068740)) (node (lf 7315742795) (lf 115461539430482) (lf 7315742795) (lf 7315742795)) (node (lf 3473723) (lf 945853783786012708) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2751668233) (lf 3219847) (lf 7748524321546269409330) (lf 2751668233)) (node (lf 25841409253391) (lf 9150287705672744402968) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695889) (lf 8855401037858544992332) (lf 1695889) (lf 1695889)) (node (lf 8121147447) (lf 7305793433487435923464) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 878307490923020316) (lf 111057922883658) (lf 12013707411)) (node (lf 65424633159703) (lf 810733700471226396) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901717) (lf 107764957872140) (lf 8120901717) (lf 8120901717)) (node (lf 1007735) (lf 101160975794188) (lf 1007735) (lf 1007735))) (node (node (lf 84122774184073) (lf 1116992774085738550) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953542837) (lf 105558753935400) (lf 12953542837) (lf 12953542837)) (node (lf 1876163) (lf 108864469516330) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 8117396136133673811988) (lf 3490073) (lf 3490073))) (node (node (lf 1564827) (lf 702640709391581200) (lf 1564827) (lf 1564827)) (node (lf 1035941177349128326) (lf 9150512901047276126260) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584210991) (lf 747672307484426248) (lf 7584210991) (lf 7584210991)) (node (lf 3162439) (lf 990899676335603748) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155655) (lf 3293515) (lf 108858899480612) (lf 155655)) (node (lf 2214830105) (lf 7600761199080276983824) (lf 2214830105) (lf 2214830105)) (node (lf 4765294601) (lf 9150566944242804670516) (lf 4765294601) (lf 4765294601)) (node (lf 16175194319) (lf 909801896485683208) (lf 16175194319) (lf 16175194319))) (node (node (lf 79174032212100) (lf 3506557) (lf 945853784188928050) (lf 79174032212100)) (node (lf 16040452263) (lf 918817891967893528) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 9298140910026889052236) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 882780301003620360) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 963877533110681628) (lf 115455969394770) (lf 14161240211)) (node (lf 101717107957911) (lf 819740899725983772) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 111057050353676) (lf 1794139) (lf 1794139)) (node (lf 115457138689183988937637950) (lf 909834881834975244) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101715094446217) (lf 102265520816186) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980074677) (lf 1135012667535654952) (lf 16980074677) (lf 16980074677)) (node (lf 1892515) (lf 860288695843356722) (lf 1892515) (lf 1892515)) (node (lf 3473693) (lf 7748515297854340235284) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3342675) (lf 801731999043043366) (lf 1597579)) (node (lf 319523) (lf 6715398548333900709904) (lf 319523) (lf 319523)) (node (lf 113813212455051) (lf 9150666024534118629430) (lf 113813212455051) (lf 113813212455051)) (node (lf 7852679251) (lf 666607518889443336) (lf 7852679251) (lf 7852679251))) (node (node (lf 42333143965709) (lf 783715955024183312) (lf 9002902921859335503928) (lf 42333143965709)) (node (lf 32439284424723) (lf 7527091320773662916632) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133264076883) (lf 9298276019115222040654) (lf 51133264076883) (lf 51133264076883)) (node (lf 1153058410315284664) (lf 1098953083654438920) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 83418980840616371454885892) (lf 112155286855720) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279136309) (lf 9150503880653881835548) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126020867820241050) (lf 909832138022010900) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8658034753) (lf 1098989367538040844) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550643867) (lf 1135012670153392192) (lf 12550643867) (lf 12550643867)) (node (lf 1581247) (lf 1080981565829988392) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 945863686705791044) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 945837292856688660) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 7748542329347709157414) (lf 13221568645)) (node (lf 30239724199943) (lf 7600923328666862616592) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928551710733) (lf 8855365002464456196160) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727329415253) (lf 7231871349203642138632) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11745222795) (lf 734172511369134104) (lf 891820484265033796) (lf 11745222795)) (node (lf 64325255864371) (lf 927825091759816728) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045637) (lf 105012487553032) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315739) (lf 1098959680723648524) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 95668451049518) (lf 5838675991) (lf 5838675991)) (node (lf 66524279021593) (lf 918829986595848232) (lf 66524279021593) (lf 66524279021593)) (node (lf 12839492372788972978204) (lf 111063492804644) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3260675) (lf 945837291111481364) (lf 3260675) (lf 3260675))) (node (node (lf 10478164982626875768844) (lf 117660831105108) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 614467) (lf 927837186387722286) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 1098987173548294214) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 990883183660941348) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3178869) (lf 828760193877082162) (lf 11208417415)) (node (lf 2751782921) (lf 9150548910053085855760) (lf 2751782921) (lf 2751782921)) (node (lf 13893198023) (lf 7896134317226884448332) (lf 13893198023) (lf 13893198023)) (node (lf 139104933028069) (lf 8117369107938839773192) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1319057) (lf 1116999920173121560) (lf 990899677409542212) (lf 1319057)) (node (lf 16443154611) (lf 963856087935942684) (lf 16443154611) (lf 16443154611)) (node (lf 135254360342726) (lf 74774039224328) (lf 135254360342726) (lf 135254360342726)) (node (lf 16980599029) (lf 101158828195852) (lf 16980599029) (lf 16980599029))) (node (node (lf 31337759301641) (lf 1080962877555081268) (lf 31337759301641) (lf 31337759301641)) (node (lf 1116998273120764056) (lf 100061195714600) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 17181671584) (lf 882810541465698342) (lf 17181671584) (lf 17181671584)) (node (lf 3457297) (lf 7231925398996240449556) (lf 3457297) (lf 3457297))) (node (node (lf 188431) (lf 1135043456478969976) (lf 188431) (lf 188431)) (node (lf 5839118407) (lf 7896071253637961613364) (lf 5839118407) (lf 5839118407)) (node (lf 137454927306954) (lf 120952655151192) (lf 137454927306954) (lf 137454927306954)) (node (lf 3408193) (lf 891813885987192868) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440973) (lf 1098989367538040868) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 783705503087001616) (lf 4362346521) (lf 4362346521)) (node (lf 729157) (lf 7527136373262611120182) (lf 729157) (lf 729157)) (node (lf 16040911055) (lf 1098953083653816328) (lf 16040911055) (lf 16040911055))) (node (node (lf 1138699) (lf 3408255) (lf 1098976173398622258) (lf 1138699)) (node (lf 1581231) (lf 1080947480969150488) (lf 1581231) (lf 1581231)) (node (lf 63228026183699) (lf 963883575726997582) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781943) (lf 891787500258377736) (lf 16577781943) (lf 16577781943))) (node (node (lf 46730922074131) (lf 1134996726765027356) (lf 120953527566424) (lf 46730922074131)) (node (lf 135802102669463) (lf 7600923335263932383260) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357895706) (lf 120959097602060) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105535) (lf 107759387836428) (lf 2105535) (lf 2105535))) (node (node (lf 828750302635278484) (lf 927847087293972544) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1581237) (lf 981896874993221672) (lf 1581237) (lf 1581237)) (node (lf 1990851) (lf 105015306551346) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 9002893894868871446548) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3424599) (lf 7453313359374526644262) (lf 1089541)) (node (lf 1466531) (lf 7895990169053459496976) (lf 1466531) (lf 1466531)) (node (lf 129206509461643) (lf 918836584202731578) (lf 129206509461643) (lf 129206509461643)) (node (lf 7718199347) (lf 801715503818375176) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887797112474035109892) (lf 864780748316999696) (lf 9002920936257845018680) (lf 9887797112474035109892)) (node (lf 92487031301390908245950482) (lf 7527136356769936703512) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995625029) (lf 1080983764853276756) (lf 51132995625029) (lf 51132995625029)) (node (lf 140754200461496) (lf 81366276538380) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 86321931657349) (lf 117660831105064) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772715033) (lf 9150512887853136592924) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398294605) (lf 81370236518420) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105597) (lf 120952453791756) (lf 2105597) (lf 2105597))) (node (node (lf 12550627467) (lf 112163272949836) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 1135026961187029032) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 990899676537126980) (lf 1892455) (lf 1892455)) (node (lf 3260715) (lf 1098959680724205588) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 828760191729549354) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 7600977371862391160848) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59929625468941) (lf 1116998268757901376) (lf 59929625468941) (lf 59929625468941)) (node (lf 66528306044981) (lf 747672312182259720) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13892968591) (lf 819744752580083736) (lf 7748542345840383574084) (lf 13892968591)) (node (lf 31339638464533) (lf 981868287690965016) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 860285394489851912) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846119099) (lf 101158828146700) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893331) (lf 1116988376039227438) (lf 10268893331) (lf 10268893331)) (node (lf 101717107974297) (lf 819754091852234792) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853149) (lf 12818513956) (lf 14832853149) (lf 14832853149)) (node (lf 3326211) (lf 747678904822841364) (lf 3326211) (lf 3326211))) (node (node (lf 10805813397) (lf 136350381572180) (lf 10805813397) (lf 10805813397)) (node (lf 1663171) (lf 1116988373153251374) (lf 1663171) (lf 1663171)) (node (lf 991345) (lf 111057050468426) (lf 991345) (lf 991345)) (node (lf 3506487) (lf 108856349114404) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13745036271623) (lf 3252619) (lf 7453367409167124955186) (lf 13745036271623)) (node (lf 3825541129) (lf 702645107438092312) (lf 3825541129) (lf 3825541129)) (node (lf 13893165199) (lf 9298086866831360507980) (lf 13893165199) (lf 13893165199)) (node (lf 9298276040563618513076) (lf 7305739390291907379208) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3422724115) (lf 85766403588124) (lf 945864779305205830) (lf 3422724115)) (node (lf 134702591025301) (lf 1134992876326158364) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108003719927611542) (lf 81370235961356) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249050845) (lf 97862440861708) (lf 17249050845) (lf 17249050845))) (node (node (lf 48932092846101) (lf 864791194952532022) (lf 48932092846101) (lf 48932092846101)) (node (lf 11585104751532957909018) (lf 864793387331960872) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942187) (lf 990896932522786854) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 801722103438393364) (lf 3277077) (lf 3277077))) (node (node (lf 86441664369572614215221262) (lf 6641512492847125954576) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687948871) (lf 9298023803242437673012) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129722662989) (lf 134148203995224) (lf 62129722662989) (lf 62129722662989)) (node (lf 3522881) (lf 990893079265738788) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 7248478244) (lf 1335429)) (node (lf 1319069) (lf 864770297587630096) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 9298023804341949300790) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 6567707497755597504520) (lf 1974385) (lf 1974385))) (node (node (lf 2885804043) (lf 107215269134371) (lf 7305793459875714990136) (lf 2885804043)) (node (lf 1581201) (lf 7895990173451506008088) (lf 1581201) (lf 1581201)) (node (lf 102158438020455122562727954) (lf 1135020364117213262) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121131097) (lf 8117477194329896861704) (lf 8121131097) (lf 8121131097))) (node (node (lf 46730922074117) (lf 98960543219752) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653869361651925158) (lf 8855301932278463594524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139083) (lf 134153237331980) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023663) (lf 108857557303308) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 963875884313002048) (lf 1269787) (lf 1269787)) (node (lf 2072757) (lf 113255335444520) (lf 2072757) (lf 2072757)) (node (lf 893029) (lf 882810542673657912) (lf 893029) (lf 893029)) (node (lf 3522847) (lf 8117459186528457113620) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 828753598149492774) (lf 4630585349)) (node (lf 10773348921001831055364) (lf 810727103401459728) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058123378647646346) (lf 9150566947541339553850) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443662515) (lf 909801896485879816) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 89619862028304) (lf 9002956965054864048184) (lf 3154255887)) (node (lf 6863008549520194945170) (lf 9150449835259330035736) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 46734814781461) (lf 9150666044325327929434) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 828743699054886924) (lf 8389615707) (lf 8389615707))) (node (node (lf 6641530511650192507012) (lf 138549404860456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542169) (lf 1116978477548601372) (lf 35737953542169) (lf 35737953542169)) (node (lf 51133398229021) (lf 81371108990996) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105585) (lf 1098999263142838284) (lf 2105585) (lf 2105585))) (node (node (lf 1286173) (lf 1117004868713644108) (lf 1286173) (lf 1286173)) (node (lf 1441222253865320480) (lf 6715425586424339398702) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7449927719) (lf 1098986069003329604) (lf 7449927719) (lf 7449927719)) (node (lf 3408175) (lf 91262283989028) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4765048839) (lf 3178861) (lf 990893079265738794) (lf 4765048839)) (node (lf 1035927981531652258) (lf 9298077826646756917264) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14832738507) (lf 9150548936441364922432) (lf 14832738507) (lf 14832738507)) (node (lf 112434676557187077582389332) (lf 891787497708011528) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10035172900632860393480) (lf 918823944382414872) (lf 9002920942854914785348) (lf 10035172900632860393480)) (node (lf 11363446580124630417428) (lf 9150666008041444212760) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 48934106587207) (lf 891817738707189768) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926889558125) (lf 5905874956) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282159251) (lf 837768497676632116) (lf 12282159251) (lf 12282159251)) (node (lf 136901614297241) (lf 98961684070440) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832738461) (lf 7248273444) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 7453232284685629177876) (lf 3293449) (lf 3293449))) (node (node (lf 990879889489084564) (lf 981902379597906006) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 97926681115943859833552900) (lf 819754093865517108) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196226605658701864) (lf 111057922941002) (lf 13282196226605658701864) (lf 13282196226605658701864)) (node (lf 3359035) (lf 882803388063301668) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 882803390747803698) (lf 22541666230281)) (node (lf 10994736874783047434250) (lf 702645110390882328) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16174932173) (lf 1117004865827668044) (lf 16174932173) (lf 16174932173)) (node (lf 1135043461982748852) (lf 8117396129536604045320) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5570453523) (lf 837759151358033948) (lf 945866978328461386) (lf 5570453523)) (node (lf 31339772796967) (lf 783712102706954268) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901719) (lf 12818137100) (lf 8120901719) (lf 8120901719)) (node (lf 1056887) (lf 891813885987192844) (lf 1056887) (lf 1056887))) (node (node (lf 84628054252196339615170568) (lf 107214598209590) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16845856923) (lf 1116994970222805032) (lf 16845856923) (lf 16845856923)) (node (lf 1892581) (lf 105015306240042) (lf 1892581) (lf 1892581)) (node (lf 3408153) (lf 7453313349478921994260) (lf 3408153) (lf 3408153))) (node (node (lf 1564833) (lf 7895891089861657165840) (lf 1564833) (lf 1564833)) (node (lf 118211393151111) (lf 9298077846437966217268) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788191944845590604) (lf 134148204101727) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3260741) (lf 909834881834975268) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3195219) (lf 134148204101668) (lf 1335431)) (node (lf 1319057) (lf 963849490866176016) (lf 1319057) (lf 1319057)) (node (lf 99739700883462732043010058) (lf 1080963973643927606) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974511) (lf 7453151213295266594824) (lf 1974511) (lf 1974511))) (node (node (lf 111061010333835) (lf 131952334995523) (lf 8117450199120411656248) (lf 111061010333835)) (node (lf 1466419) (lf 810731501447970840) (lf 1466419) (lf 1466419)) (node (lf 981902380672499858) (lf 9298122896727891165262) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955258445950812216) (lf 8117513223126915891208) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46732801122309) (lf 105557613084712) (lf 46732801122309) (lf 46732801122309)) (node (lf 1515577) (lf 918820091528314908) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 860278798225293332) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105473) (lf 945866977925742604) (lf 2105473) (lf 2105473))) (node (node (lf 3959644179) (lf 1080969474624847936) (lf 3959644179) (lf 3959644179)) (node (lf 532543) (lf 119852807913512) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 1098983324787834936) (lf 7852630117) (lf 7852630117)) (node (lf 3260709) (lf 909808495837659156) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3244381) (lf 882796792335859750) (lf 2483200005)) (node (lf 30239724216359) (lf 7084369458605781860368) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710789) (lf 7896125303430559924288) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846315699) (lf 74774038741000) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 981874338628845584) (lf 990893080339775544) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 8043699234030272217112) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133264076821) (lf 105012487356424) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980599027) (lf 945837291111350284) (lf 16980599027) (lf 16980599027))) (node (node (lf 810733704834072708) (lf 837765199141748782) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279119897) (lf 9298140883638609985564) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718556701) (lf 105015708942372) (lf 68725718556701) (lf 68725718556701)) (node (lf 3195139) (lf 828743699055018004) (lf 3195139) (lf 3195139))) (node (node (lf 10477894764999764770828) (lf 981897979403911246) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953526433) (lf 864786791604420654) (lf 12953526433) (lf 12953526433)) (node (lf 16040911047) (lf 108858027212870) (lf 16040911047) (lf 16040911047)) (node (lf 3309875) (lf 891803990382395428) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208302727) (lf 3342701) (lf 990902974870536234) (lf 11208302727)) (node (lf 31338833174565) (lf 1080943082922999824) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 9150666030031676768320) (lf 1695823) (lf 1695823)) (node (lf 112434676543674628493180980) (lf 7231925392399170682888) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1224996691971784712) (lf 107212584943640) (lf 9002956971651933814852) (lf 1224996691971784712)) (node (lf 12416622771) (lf 864776894657396764) (lf 12416622771) (lf 12416622771)) (node (lf 135804116164807) (lf 74773166751752) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227553884) (lf 801731996492808204) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14429905047) (lf 98966985932852) (lf 14429905047) (lf 14429905047)) (node (lf 864792845495992472) (lf 1116991671687872552) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778327) (lf 134148203995172) (lf 778327) (lf 778327)) (node (lf 3326221) (lf 9002758786880050085908) (lf 3326221) (lf 3326221))) (node (node (lf 778273) (lf 1080983768276009050) (lf 778273) (lf 778273)) (node (lf 1026932878448541828) (lf 9150422829054728552500) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742763) (lf 115455096979538) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 97862440861732) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79790579942186610048679940) (lf 3375485) (lf 9002902918560800620594) (lf 79790579942186610048679940)) (node (lf 61026049810471) (lf 810731499300388888) (lf 61026049810471) (lf 61026049810471)) (node (lf 1974477) (lf 9150548943038434689100) (lf 1974477) (lf 1974477)) (node (lf 7986667575) (lf 7453367386077380771848) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 918823944650850332) (lf 1098989367538155594) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 8855247889082935050268) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385241) (lf 107758515421196) (lf 5973385241) (lf 5973385241)) (node (lf 1007727) (lf 990893079265738764) (lf 1007727) (lf 1007727))) (node (node (lf 101715094462613) (lf 1135007172595253302) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581243) (lf 963875879145439272) (lf 1581243) (lf 1581243)) (node (lf 1876131) (lf 111063492804650) (lf 1876131) (lf 1876131)) (node (lf 3522841) (lf 828743702544842772) (lf 3522841) (lf 3522841))) (node (node (lf 1237135) (lf 6420169578360718196752) (lf 1237135) (lf 1237135)) (node (lf 1035945575395639430) (lf 1080962874132299828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927727) (lf 801715503818178568) (lf 7449927727) (lf 7449927727)) (node (lf 3293511) (lf 107759387836452) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548871) (lf 3342667) (lf 1098987168514752548) (lf 548871)) (node (lf 2214830097) (lf 702640712344371216) (lf 2214830097) (lf 2214830097)) (node (lf 729159) (lf 9150666023434607001652) (lf 729159) (lf 729159)) (node (lf 16175194287) (lf 74772696367112) (lf 16175194287) (lf 16175194287))) (node (node (lf 83572078723204) (lf 3539325) (lf 9002956961756329164850) (lf 83572078723204)) (node (lf 16040452239) (lf 927825091356852248) (lf 16040452239) (lf 16040452239)) (node (lf 50033618231379) (lf 9150666036628746534988) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 9002893888271801679880) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 981874339434151964) (lf 1098993765584666706) (lf 14161436819)) (node (lf 135802102669491) (lf 9150404801462079504412) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278219) (lf 115461539381260) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105595) (lf 945863679390810124) (lf 2105595) (lf 2105595))) (node (node (lf 101715631349897) (lf 1080966176089964602) (lf 101715631349897) (lf 101715631349897)) (node (lf 1532061) (lf 927853678659469352) (lf 1532061) (lf 1532061)) (node (lf 1990891) (lf 882810542271004722) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 882786896731209748) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3424597) (lf 801732000385220646) (lf 1335443)) (node (lf 352291) (lf 7084333429808762830864) (lf 352291) (lf 352291)) (node (lf 120410282221707) (lf 864793388674187322) (lf 120410282221707) (lf 120410282221707)) (node (lf 7852679219) (lf 9002677715489687502856) (lf 7852679219) (lf 7852679219))) (node (node (lf 42333143932933) (lf 810737552788455440) (lf 909828285704781880) (lf 42333143932933)) (node (lf 63225878470707) (lf 819738700702728216) (lf 63225878470707) (lf 63225878470707)) (node (lf 48933972369477) (lf 1080981565829988436) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058410315284664) (lf 990866692060708872) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86321931657363) (lf 113260637044776) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558569) (lf 9298077833243826683932) (lf 35737953558569) (lf 35737953558569)) (node (lf 1126020867820175514) (lf 909808494965243924) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8657969217) (lf 115454627168268) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698127515) (lf 1135014321366990912) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 1117010363385823272) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 945863680263340100) (lf 6778560549) (lf 6778560549)) (node (lf 3326247) (lf 9002956945263654748180) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 9002920926362240368678) (lf 13221666949)) (node (lf 56628540203047) (lf 7896071233846752313360) (lf 56628540203047) (lf 56628540203047)) (node (lf 59929625468997) (lf 963875879145603136) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727597867109) (lf 7748380183268449107976) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892706443) (lf 89620398538776) (lf 8117459212916736180292) (lf 13892706443)) (node (lf 29140480991253) (lf 7896134288639582126104) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995510293) (lf 74773166325768) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315707) (lf 91262015537164) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691175943) (lf 963865988708352046) (lf 3691175943) (lf 3691175943)) (node (lf 94298575369917379513745432) (lf 95663149137960) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 105181121517887267174711324) (lf 111057050353700) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3285391) (lf 81369766330388) (lf 3285391) (lf 3285391))) (node (node (lf 10537361557) (lf 119859854393428) (lf 10537361557) (lf 10537361557)) (node (lf 680003) (lf 963865983540953134) (lf 680003) (lf 680003)) (node (lf 1108016365720617126) (lf 1098987168514957382) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408183) (lf 91266713174052) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355901063) (lf 3277173) (lf 828760195219259442) (lf 13355901063)) (node (lf 31338833158153) (lf 9150566924451595370512) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040714443) (lf 8043708269816829296716) (lf 16040714443) (lf 16040714443)) (node (lf 139104933028021) (lf 801715507710803976) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1204243) (lf 1134996726496591896) (lf 9003002007648207601732) (lf 1204243)) (node (lf 134702322573461) (lf 981870486713860124) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211594469526) (lf 1098983321566609416) (lf 118211594469526) (lf 118211594469526)) (node (lf 16980599005) (lf 828760191729549324) (lf 16980599005) (lf 16980599005))) (node (node (lf 31338296188949) (lf 1135006073083625524) (lf 31338296188949) (lf 31338296188949)) (node (lf 1531963) (lf 1080963973643681832) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 909832139229970470) (lf 942181) (lf 942181)) (node (lf 3490065) (lf 7305712375291212873748) (lf 3490065) (lf 3490065))) (node (node (lf 778263) (lf 1135043458626453624) (lf 778263) (lf 778263)) (node (lf 6912860231) (lf 8043645206227906461748) (lf 6912860231) (lf 6912860231)) (node (lf 68727060930667) (lf 12818677848) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440961) (lf 909828284765110308) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3539277) (lf 115454627168292) (lf 1106053)) (node (lf 4362346513) (lf 810727101253877776) (lf 4362346513) (lf 4362346513)) (node (lf 5973254153) (lf 864791189650931766) (lf 5973254153) (lf 5973254153)) (node (lf 16040911023) (lf 666607514057605128) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812045835) (lf 3506559) (lf 990889781804892210) (lf 1812045835)) (node (lf 1433745) (lf 1116976278524985368) (lf 1433745) (lf 1433745)) (node (lf 102158438020456222141603906) (lf 981897974504915022) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 9002902895471056437256) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004465171) (lf 1134992876326379548) (lf 1098999263142838360) (lf 29139004465171)) (node (lf 100617327796375) (lf 864776895999770652) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 120952655151116) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 1098986069003108364) (lf 2056439) (lf 2056439))) (node (node (lf 828746454143238280) (lf 927848738507571264) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581213) (lf 1080976068271767592) (lf 1581213) (lf 1581213)) (node (lf 1990819) (lf 990896933328093234) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 7453376399873705295892) (lf 3440927) (lf 3440927)))) (node (node (node (lf 872488965) (lf 3539287) (lf 7748461264554416341030) (lf 872488965)) (node (lf 29139809902597) (lf 9150368766067990708240) (lf 29139809902597) (lf 29139809902597)) (node (lf 8634058124478226456770) (lf 9150503897146556252218) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577896691) (lf 828737101985251336) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 878307490117713936) (lf 945857082723811384) (lf 1171471)) (node (lf 92487031319405306755432466) (lf 864774696976515096) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045651) (lf 1135026961187029076) (lf 64327672045651) (lf 64327672045651)) (node (lf 2056315) (lf 747678904554258444) (lf 2056315) (lf 2056315))) (node (node (lf 99516339658901) (lf 119852807774248) (lf 99516339658901) (lf 99516339658901)) (node (lf 66524279136297) (lf 963856087936303132) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605909) (lf 990896931314827284) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249018097) (lf 7248478220) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698111115) (lf 963882481382768716) (lf 14698111115) (lf 14698111115)) (node (lf 1441187619047669792) (lf 1117024657037197352) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 909415) (lf 107764958199876) (lf 909415) (lf 909415)) (node (lf 3309867) (lf 990873289130475540) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 1098976173398310954) (lf 4764803079)) (node (lf 100617059360903) (lf 918813494458548240) (lf 100617059360903) (lf 100617059360903)) (node (lf 12249052438445024641036) (lf 1135012667535818816) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 66528305913909) (lf 9002758780282980319240) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7600842263877932630150) (lf 837759151089598488) (lf 909834882774548548) (lf 7600842263877932630150)) (node (lf 64325255864357) (lf 1080947480969510936) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762089264516544363790356) (lf 860288693024784392) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298289549712696230074) (lf 107756703219724) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268893319) (lf 1135002774548742190) (lf 10268893319) (lf 10268893319)) (node (lf 136901614297269) (lf 864790088797028392) (lf 136901614297269) (lf 136901614297269)) (node (lf 139103053766861) (lf 6376063012) (lf 139103053766861) (lf 139103053766861)) (node (lf 3350935) (lf 6567788569145960087572) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682645) (lf 136352529055828) (lf 121506840682645) (lf 121506840682645)) (node (lf 1728707) (lf 1135002771931168814) (lf 1728707) (lf 1728707)) (node (lf 8121098281) (lf 990902981514461258) (lf 8121098281) (lf 8121098281)) (node (lf 3522871) (lf 5905924132) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1140924423) (lf 3375481) (lf 7748515314347014651954) (lf 1140924423)) (node (lf 10920724715757726105608) (lf 6641530511643681980440) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 16040714383) (lf 963882476215369804) (lf 16040714383) (lf 16040714383)) (node (lf 1135043461982863540) (lf 7453313342881852227592) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5570207763) (lf 783715955829489692) (lf 108858899628102) (lf 5570207763)) (node (lf 16443154581) (lf 7084333436405832597532) (lf 16443154581) (lf 16443154581)) (node (lf 5973401685) (lf 12818087948) (lf 5973401685) (lf 5973401685)) (node (lf 16980549853) (lf 990889780730806284) (lf 16980549853) (lf 16980549853))) (node (node (lf 84626873552489231146975240) (lf 878307492667850806) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11585104751532957843482) (lf 918836583665713192) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 942147) (lf 105014501408806) (lf 942147) (lf 942147)) (node (lf 3293461) (lf 9002812830075578630164) (lf 3293461) (lf 3293461))) (node (node (lf 1319067) (lf 7084234350616960499728) (lf 1319067) (lf 1319067)) (node (lf 56630687883271) (lf 918833285667848244) (lf 56630687883271) (lf 56630687883271)) (node (lf 68727060930637) (lf 120953527591004) (lf 68727060930637) (lf 68727060930637)) (node (lf 3547567) (lf 101162317971492) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 134148203937828) (lf 1597573)) (node (lf 10805780625) (lf 918813493921382416) (lf 10805780625) (lf 10805780625)) (node (lf 50033081294923) (lf 918834385179476022) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211053) (lf 6789068426640514777096) (lf 7584211053) (lf 7584211053))) (node (node (lf 5033517067) (lf 105564055560256) (lf 7453367412465659838520) (lf 5033517067)) (node (lf 1974465) (lf 6715425574329711493144) (lf 1974465) (lf 1974465)) (node (lf 133605361377491) (lf 8043744299713359953998) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121131065) (lf 909801898767892488) (lf 8121131065) (lf 8121131065))) (node (node (lf 46732801155093) (lf 100066497314856) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 9150449837458353291292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 134148203995148) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023615) (lf 990900775847247884) (lf 2023615) (lf 2023615))) (node (node (lf 1946378259) (lf 963877535526600768) (lf 1946378259) (lf 1946378259)) (node (lf 2072733) (lf 1080977167783411752) (lf 2072733) (lf 2072733)) (node (lf 958565) (lf 882806688410271800) (lf 958565) (lf 958565)) (node (lf 3178789) (lf 9002902902068126203924) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 9002839861568947552294) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 8855247882485865283600) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8634058124478159274122) (lf 9150666026733141884986) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880275) (lf 945830694041714696) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 107212048072720) (lf 990893079266000952) (lf 5301739535)) (node (lf 8929061901273753084066) (lf 9298023787849274884120) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135158293) (lf 9298276037806919712880) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615675) (lf 882786895388639244) (lf 8389615675) (lf 8389615675))) (node (node (lf 702645114753925252) (lf 138546787147816) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524816023605) (lf 1134992876326518812) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605853) (lf 105014500835364) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105537) (lf 134148204101644) (lf 2105537) (lf 2105537))) (node (node (lf 15944730714125) (lf 113260637093966) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581241) (lf 9150395804158429397038) (lf 1581241) (lf 1581241)) (node (lf 7986798663) (lf 909835989198389318) (lf 7986798663) (lf 7986798663)) (node (lf 3457327) (lf 801731996492808228) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79187223900077411688054791) (lf 3244397) (lf 1098979471933243434) (lf 79187223900077411688054791)) (node (lf 1035923583015338118) (lf 8043708236831480463376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849541) (lf 9298122889031309770816) (lf 121509793849541) (lf 121509793849541)) (node (lf 112434676557187077582389300) (lf 74772696612872) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10035172900632860393480) (lf 918841536568459288) (lf 945863679793578052) (lf 10035172900632860393480)) (node (lf 11363716797751741530148) (lf 783712100156768284) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 65426915254355) (lf 909801897895477256) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727329366109) (lf 120952453365772) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642899) (lf 864790095440904244) (lf 14429642899) (lf 14429642899)) (node (lf 106115288703129) (lf 963869282075574312) (lf 106115288703129) (lf 106115288703129)) (node (lf 16980353181) (lf 12818677796) (lf 16980353181) (lf 16980353181)) (node (lf 3178765) (lf 747678907909849108) (lf 3178765) (lf 3178765))) (node (node (lf 270363) (lf 1080981571400237142) (lf 270363) (lf 270363)) (node (lf 125907840311429) (lf 8855256909476329340980) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925227) (lf 1098989372571549770) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 891810587452260388) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1677860873) (lf 3539321) (lf 9002893911361545863218) (lf 1677860873)) (node (lf 10994736881380117200906) (lf 7895909108658213191704) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893214353) (lf 1135019264605585484) (lf 13893214353) (lf 13893214353)) (node (lf 2023543) (lf 828737105475076104) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 864780749122306076) (lf 945866979670638666) (lf 10134659219)) (node (lf 30239992635415) (lf 7084360458003596869660) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401625) (lf 105015306240012) (lf 5973401625) (lf 5973401625)) (node (lf 1056879) (lf 909828284765110284) (lf 1056879) (lf 1056879))) (node (node (lf 84628054252200188107210760) (lf 981884785264377910) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260109979) (lf 918839882200645672) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 107764957872170) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 7748461254658811691028) (lf 3424537) (lf 3424537))) (node (node (lf 1269911) (lf 8855121781696298680336) (lf 1269911) (lf 1269911)) (node (lf 1035945575865442498) (lf 927840484922605620) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1957999) (lf 666607512983797768) (lf 1957999) (lf 1957999)) (node (lf 3293509) (lf 945863679390810148) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3227987) (lf 801731996492840998) (lf 1597575)) (node (lf 1581217) (lf 1080943082922639376) (lf 1581217) (lf 1581217)) (node (lf 99740291179273090748661770) (lf 1116992771199762486) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105585) (lf 7748299118475156291592) (lf 2105585) (lf 2105585))) (node (node (lf 15944059559947) (lf 734170311808974864) (lf 882806689282687032) (lf 15944059559947)) (node (lf 32439284441139) (lf 8855247886883911794712) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089988771729391762) (lf 9150566958536455831630) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554745) (lf 9002956938666584981512) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 83417800140907063963435012) (lf 107215269134376) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953558581) (lf 7896125283639350624284) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407790235) (lf 81370236141588) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067577) (lf 111056580591628) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107389979) (lf 1080971125838446656) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 131948912214056) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 891820491177246788) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 9002920916466635718676) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3277149) (lf 9002893904764476096550) (lf 4630683653)) (node (lf 25841275035655) (lf 7527091316375616405520) (lf 25841275035655) (lf 25841275035655)) (node (lf 42336231399437) (lf 8855355995265201438784) (lf 42336231399437) (lf 42336231399437)) (node (lf 16309182643) (lf 1098953083654012936) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 1080953530431176720) (lf 9003002001051137835064) (lf 9731956871)) (node (lf 1482805) (lf 8855355973274968883224) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 74773166129160) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980599019) (lf 81369766199308) (lf 16980599019) (lf 16980599019))) (node (node (lf 810733705035423876) (lf 864786796906020910) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 35737953443865) (lf 9150666010240467468316) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718491165) (lf 107764957872164) (lf 68725718491165) (lf 68725718491165)) (node (lf 3219847) (lf 882786895388770324) (lf 3219847) (lf 3219847))) (node (node (lf 10478164982626875818004) (lf 1080977171206242382) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1597507) (lf 7600977388355065577518) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 990900776048754758) (lf 16040911015) (lf 16040911015)) (node (lf 3326259) (lf 909818389160312868) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 134148204101674) (lf 13355786375)) (node (lf 22542605918217) (lf 1116971880478834704) (lf 22542605918217) (lf 22542605918217)) (node (lf 12322848423038629232654) (lf 9298239982621621616704) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 112434676557187076642734132) (lf 7305712368694143107080) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1224996691971768328) (lf 963859940656201752) (lf 990899676335767620) (lf 1224996691971768328)) (node (lf 101716973740181) (lf 918820090991149084) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 990896930509520904) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347548) (lf 828753594659684364) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7896026202252887867526) (lf 107214463991860) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1116998273120780468) (lf 1135006070465789992) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778319) (lf 105014500868134) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 828743699055067156) (lf 3375377) (lf 3375377))) (node (node (lf 221207) (lf 1135026963804553306) (lf 221207) (lf 221207)) (node (lf 125357547602052) (lf 7527136372163099492404) (lf 125357547602052) (lf 125357547602052)) (node (lf 7181262891) (lf 990907373118521426) (lf 7181262891) (lf 7181262891)) (node (lf 3522875) (lf 97863783039012) (lf 3522875) (lf 3522875)))) (node (node (node (lf 84122371432583) (lf 3391869) (lf 7748542335944778924082) (lf 84122371432583)) (node (lf 11142328850567594852366) (lf 819738698689347608) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1679505) (lf 9298122895628379537484) (lf 1679505) (lf 1679505)) (node (lf 16712130803) (lf 7748515291257270468616) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013723795) (lf 927831143905607708) (lf 990902975944425546) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 9150395794262824747036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426865689) (lf 108864469516300) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007711) (lf 101162317971468) (lf 1007711) (lf 1007711))) (node (node (lf 101715094462601) (lf 864793393975787578) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980123835) (lf 981890277923356712) (lf 16980123835) (lf 16980123835)) (node (lf 1925351) (lf 12818513962) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 9002839851673342902292) (lf 3375389) (lf 3375389))) (node (node (lf 1564823) (lf 6641530507245635469328) (lf 1564823) (lf 1564823)) (node (lf 8486466157489704943750) (lf 1116991671688134708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 828737101985054728) (lf 7449731119) (lf 7449731119)) (node (lf 3162443) (lf 1098986069003108388) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155659) (lf 3375437) (lf 111056580591652) (lf 155659)) (node (lf 4362346525) (lf 8855139796094808195088) (lf 4362346525) (lf 4362346525)) (node (lf 5973270537) (lf 9298239976024551850036) (lf 5973270537) (lf 5973270537)) (node (lf 16040943823) (lf 990866690986311688) (lf 16040943823) (lf 16040943823))) (node (node (lf 83572548509830) (lf 3359103) (lf 990889780731117618) (lf 83572548509830)) (node (lf 131403384938639) (lf 83568521183256) (lf 131403384938639) (lf 131403384938639)) (node (lf 63228026200147) (lf 9298239989218691383372) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880247) (lf 7748524298456525225992) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 1080953531236483100) (lf 9003002015344788996178) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 837755298235498524) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961290) (lf 12818513932) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105591) (lf 107758045659148) (lf 2105591) (lf 2105591))) (node (node (lf 6789122479188201341064) (lf 918839888039215168) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2072763) (lf 112155823800360) (lf 2072763) (lf 2072763)) (node (lf 1925315) (lf 882803389875388466) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 8117450179329202356244) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3359063) (lf 9002812839971183280166) (lf 1597587)) (node (lf 417827) (lf 7527055287578597376016) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 7896071256936496496698) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986896979) (lf 747672307484622856) (lf 7986896979) (lf 7986896979))) (node (node (lf 9887580933094851559428) (lf 819744752043212816) (lf 8117477220718175928376) (lf 9887580933094851559428)) (node (lf 63225878437907) (lf 7896026202248525037592) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327403610195) (lf 1117010363385823316) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905708437688) (lf 9003001974662858768392) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 99516071190675) (lf 10939433000) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558553) (lf 7896134290838605381660) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126020317460381850) (lf 945837291984273428) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249050873) (lf 990907372917112844) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550627475) (lf 112155823800355) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 1080983764853276712) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 107758515585092) (lf 16443547845) (lf 16443547845)) (node (lf 3424553) (lf 990873288056700948) (lf 3424553) (lf 3424553)))) (node (node (node (lf 107762072748165) (lf 3162467) (lf 1098969576328855590) (lf 107762072748165)) (node (lf 56628003266567) (lf 8855301925681393827856) (lf 56628003266567) (lf 56628003266567)) (node (lf 51132458639373) (lf 981890277923520576) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727597867093) (lf 747672310840082440) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222791) (lf 783715955561054232) (lf 891820485607211076) (lf 11745222791)) (node (lf 64324987412517) (lf 8043708241229526974488) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045589) (lf 860278797419986952) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250203) (lf 2818867212) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838659591) (lf 981880387217866798) (lf 5838659591) (lf 5838659591)) (node (lf 94300641436780481776877608) (lf 1080959575597105192) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 14832853197) (lf 115461539381284) (lf 14832853197) (lf 14832853197)) (node (lf 3293443) (lf 990873288056274964) (lf 3293443) (lf 3293443))) (node (node (lf 121506572230805) (lf 131948912214083) (lf 121506572230805) (lf 121506572230805)) (node (lf 1614019) (lf 981880382318870574) (lf 1614019) (lf 1614019)) (node (lf 925799) (lf 945866985240674378) (lf 925799) (lf 925799)) (node (lf 3424567) (lf 1098969576328445988) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3309941) (lf 9002839868166017318962) (lf 13356032135)) (node (lf 3825541157) (lf 9150666003643397701648) (lf 3825541157) (lf 3825541157)) (node (lf 13893197967) (lf 8855365009061525962828) (lf 13893197967) (lf 13893197967)) (node (lf 136905641205941) (lf 9002812823478508863496) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1543675923) (lf 85764591607836) (lf 1098986069003436100) (lf 1543675923)) (node (lf 12416622741) (lf 1080949679992406044) (lf 12416622741) (lf 12416622741)) (node (lf 135254360342678) (lf 1098953083654496264) (lf 135254360342678) (lf 135254360342678)) (node (lf 141304224719069) (lf 882803388063301644) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 31337759285257) (lf 1135014320561684532) (lf 31337759285257) (lf 31337759285257)) (node (lf 32439015923739) (lf 1116992771199516712) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 945860936248999974) (lf 942183) (lf 942183)) (node (lf 3522833) (lf 7453286327881157722132) (lf 3522833) (lf 3522833))) (node (node (lf 516111) (lf 5756068777307456864272) (lf 516111) (lf 516111)) (node (lf 5302181895) (lf 8855301945472603127860) (lf 5302181895) (lf 5302181895)) (node (lf 62129722712141) (lf 7248535640) (lf 62129722712141) (lf 62129722712141)) (node (lf 3473729) (lf 945857082320945188) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 990907372917112868) (lf 1138821)) (node (lf 10805813401) (lf 819734300642836496) (lf 10805813401) (lf 10805813401)) (node (lf 565257) (lf 7896071254737473241142) (lf 565257) (lf 565257)) (node (lf 16040714415) (lf 6124985639985762959368) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885787659) (lf 3539327) (lf 9003001997752602951730) (lf 2885787659)) (node (lf 1974447) (lf 1134990677302902808) (lf 1974447) (lf 1974447)) (node (lf 102157552558725185994768402) (lf 1080977167783460942) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2039929) (lf 7748542312855034740744) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 95668450738216) (lf 134148204101720) (lf 29139004497941)) (node (lf 135801968418983) (lf 7896071240443822080028) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 12818677772) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056431) (lf 909835981346619404) (lf 2056431) (lf 2056431))) (node (node (lf 828750302635278472) (lf 105564055699520) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2072769) (lf 1117004865827602472) (lf 2072769) (lf 2072769)) (node (lf 8929278100447367282850) (lf 990889780932476978) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 7748524305053594992660) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 828753596807315494) (lf 1409359877)) (node (lf 10773132748219717271556) (lf 7084360451406527102992) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8043708269824413548682) (lf 1080966172667183162) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846332147) (lf 882780298319003656) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973579) (lf 918823943845543952) (lf 8117513249515194957880) (lf 1140973579)) (node (lf 102816619602099) (lf 7896071238244798824472) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995624981) (lf 1117024657037197396) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615731) (lf 81366679191564) (lf 8389615731) (lf 8389615731))) (node (node (lf 99516071190661) (lf 131952334995496) (lf 99516071190661) (lf 99516071190661)) (node (lf 66524279136281) (lf 981870486714220572) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398294557) (lf 990873288258060308) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105593) (lf 134148203937804) (lf 2105593) (lf 2105593))) (node (node (lf 14698373275) (lf 963882483530252364) (lf 14698373275) (lf 14698373275)) (node (lf 1441222253865320504) (lf 1135039055815114792) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 843847) (lf 107759388057668) (lf 843847) (lf 843847)) (node (lf 3326251) (lf 9003001981259928535060) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 882806686598234154) (lf 2617368583)) (node (lf 127005875364007) (lf 8043699229632225706000) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124504285601153036) (lf 8043744292016778559552) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727329300565) (lf 801715503818424328) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1187857) (lf 864780748853870616) (lf 8117477227315245695044) (lf 1187857)) (node (lf 64325255864341) (lf 1116976278525345816) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400518164) (lf 882810539452432392) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2072701) (lf 108856349065228) (lf 2072701) (lf 2072701))) (node (node (lf 12282175639) (lf 819754099167117364) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719513) (lf 918833285130780712) (lf 106115288719513) (lf 106115288719513)) (node (lf 121510733389981) (lf 120959097602084) (lf 121510733389981) (lf 121510733389981)) (node (lf 3408135) (lf 6789149498030877360148) (lf 3408135) (lf 3408135))) (node (node (lf 14832378013) (lf 138549404860500) (lf 14832378013) (lf 14832378013)) (node (lf 1613893) (lf 6863008549512073887796) (lf 1613893) (lf 1613893)) (node (lf 925737) (lf 990902975072010314) (lf 925737) (lf 925737)) (node (lf 3211577) (lf 134148203560996) (lf 3211577) (lf 3211577)))) (node (node (node (lf 22541666164743) (lf 3424633) (lf 882803389405626418) (lf 22541666164743)) (node (lf 32438747488267) (lf 7084252369413516525592) (lf 32438747488267) (lf 32438747488267)) (node (lf 1071970524325265550) (lf 981896874993287244) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1117027414004498612) (lf 7748461248061741924360) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3422740499) (lf 810737553593761820) (lf 1098987168514900038) (lf 3422740499)) (node (lf 1098979476296319124) (lf 7527055294175667142684) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426882133) (lf 6375637004) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153060609606975708) (lf 1098976173398310924) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 84628054144109948558278664) (lf 918834390481076278) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12550824091) (lf 102260219002920) (lf 12550824091) (lf 12550824091)) (node (lf 942115) (lf 1098983323579875366) (lf 942115) (lf 942115)) (node (lf 3326229) (lf 7231952420594004721684) (lf 3326229) (lf 3326229))) (node (node (lf 1319063) (lf 7526956208386795044880) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768159698950) (lf 8855355988668131672116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314408036) (lf 1098999268176199772) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178821) (lf 1098979471933243428) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 120953527566372) (lf 1138823)) (node (lf 12953329817) (lf 927820693310341136) (lf 12953329817) (lf 12953329817)) (node (lf 58829979623499) (lf 8855355989767643299894) (lf 58829979623499) (lf 58829979623499)) (node (lf 8657969261) (lf 7231790284410349322248) (lf 8657969261) (lf 8657969261))) (node (node (lf 13624270987) (lf 113260637044803) (lf 7748515317645549535288) (lf 13624270987)) (node (lf 1974417) (lf 7084360455804573614104) (lf 1974417) (lf 1974417)) (node (lf 133605361344659) (lf 8855401038958056620110) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528305946681) (lf 9002920909869565952008) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 29139004465157) (lf 102265520603176) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651826838) (lf 9298023790048298139676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139035) (lf 105013292859412) (lf 138003542139035) (lf 138003542139035)) (node (lf 1958079) (lf 108858899480588) (lf 1958079) (lf 1958079))) (node (node (lf 3959660571) (lf 981890282822516800) (lf 3959660571) (lf 3959660571)) (node (lf 1135012671697354908) (lf 1117005965339246632) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 827461) (lf 105015709204536) (lf 827461) (lf 827461)) (node (lf 3195173) (lf 7748542319452104507412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 7305793449980110340134) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 9150395787665754980368) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1679437) (lf 7600977398250670227520) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 74772696563720) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154239495) (lf 963859940119330832) (lf 101162318233656) (lf 3154239495)) (node (lf 8929043885775664726162) (lf 7600977376260437671960) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133264076869) (lf 107764958093380) (lf 51133264076869) (lf 51133264076869)) (node (lf 8255332411) (lf 891794094777597964) (lf 8255332411) (lf 8255332411))) (node (node (lf 810733705035423890) (lf 810743601377476654) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 31339638497305) (lf 8043744272225569259548) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718556749) (lf 6375686180) (lf 68725718556749) (lf 68725718556749)) (node (lf 3162371) (lf 747678904554389524) (lf 3162371) (lf 3162371))) (node (node (lf 18143888187405) (lf 113262784577614) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581217) (lf 819750795330633774) (lf 1581217) (lf 1581217)) (node (lf 7986798631) (lf 909835982755938374) (lf 7986798631) (lf 7986798631)) (node (lf 3506479) (lf 828753594659684388) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9597689991) (lf 3260781) (lf 1098986069003108394) (lf 9597689991)) (node (lf 1035927981061849222) (lf 9150512881256066826256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832738501) (lf 8855419045659984740416) (lf 14832738501) (lf 14832738501)) (node (lf 112434676557187077582258228) (lf 1098953083654062088) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1224988445433233416) (lf 927831143637172248) (lf 8117513256112264724548) (lf 1224988445433233416)) (node (lf 11363716797751741530132) (lf 810733698323644444) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 103367511432038939215151126) (lf 945830694914506760) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025499227619436) (lf 7248052236) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12282159239) (lf 927840490224205876) (lf 12282159239) (lf 12282159239)) (node (lf 136901614280857) (lf 981883680853491752) (lf 136901614280857) (lf 136901614280857)) (node (lf 1135028616763637916) (lf 7248535588) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3244301) (lf 8117315071340380995604) (lf 3244301) (lf 3244301))) (node (node (lf 270359) (lf 1117010368419266646) (lf 270359) (lf 270359)) (node (lf 125358017388738) (lf 9150404814656219037748) (lf 125358017388738) (lf 125358017388738)) (node (lf 8255283307) (lf 1098989367538212938) (lf 8255283307) (lf 8255283307)) (node (lf 3440955) (lf 909824986230177828) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2751602697) (lf 3187075) (lf 7453376416366379712562) (lf 2751602697)) (node (lf 1433647) (lf 8855139800492854706200) (lf 1433647) (lf 1433647)) (node (lf 1974479) (lf 8043744298613848326220) (lf 1974479) (lf 1974479)) (node (lf 8121147479) (lf 9002839845076273135624) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 864776894858919964) (lf 990902974870650954) (lf 10403094675)) (node (lf 65424633258023) (lf 7527082315773431414812) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882073) (lf 97862910623756) (lf 66526426882073) (lf 66526426882073)) (node (lf 1056863) (lf 945857082320945164) (lf 1056863) (lf 1056863))) (node (node (lf 84628054252200188107194376) (lf 1080963977066709046) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1126004372998078618) (lf 927847081589604392) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990885) (lf 107758515421226) (lf 1990885) (lf 1990885)) (node (lf 3473689) (lf 828743701202665492) (lf 3473689) (lf 3473689))) (node (node (lf 1269903) (lf 9150269686876188377104) (lf 1269903) (lf 1269903)) (node (lf 963883583311200390) (lf 8855364995867386429492) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584211023) (lf 74769206706184) (lf 7584211023) (lf 7584211023)) (node (lf 3342661) (lf 107758045659172) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3277139) (lf 1098969576328478758) (lf 1204363)) (node (lf 1335331) (lf 1116971880478474256) (lf 1335331) (lf 1335331)) (node (lf 99740291233316286277107722) (lf 1135007169977679926) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1990771) (lf 666607517547266056) (lf 1990771) (lf 1990771))) (node (node (lf 42333143932939) (lf 734172510832263184) (lf 9002893914660080746552) (lf 42333143932939)) (node (lf 32439150206995) (lf 9150395792063801491480) (lf 32439150206995) (lf 32439150206995)) (node (lf 1089990970752647314) (lf 9150666037728258162766) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303956283577) (lf 990866690986934280) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 83418980732527781374738436) (lf 112155286634531) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772813353) (lf 8043699236229295472668) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126020867820241098) (lf 882810540257738772) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8658067569) (lf 990902974870536204) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361555) (lf 1116998271643877440) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 136347495596072) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 891820484734795844) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 945837291514511380) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3293533) (lf 891803991590617126) (lf 4630814725)) (node (lf 56628003282983) (lf 9150404794865009737744) (lf 56628003282983) (lf 56628003282983)) (node (lf 59929625469003) (lf 9150503900445091135552) (lf 59929625469003) (lf 59929625469003)) (node (lf 2007157) (lf 747672307753074696) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 1116982327450206224) (lf 1098979471933669432) (lf 11745239183)) (node (lf 31339638579237) (lf 9150503878454858579992) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972254741) (lf 860268901815189512) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980599003) (lf 990873288056143884) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 878307492130979886) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 9298275991627431346204) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839492372788973043788) (lf 107758515421220) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3227907) (lf 891794094777729044) (lf 3227907) (lf 3227907))) (node (node (lf 10478164982626875817996) (lf 1117005968225271886) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 565315) (lf 918829987132964910) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 108864469827654) (lf 16577781959) (lf 16577781959)) (node (lf 3375413) (lf 945847186716147748) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 7231952437086679138354) (lf 11208351879)) (node (lf 2751782949) (lf 1134986279256752144) (lf 2751782949) (lf 2751782949)) (node (lf 12322920488879339945998) (lf 9298276011418640646208) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104933028083) (lf 7453286321284087955464) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187983) (lf 963877532842246168) (lf 107759388000324) (lf 1187983)) (node (lf 134702591025331) (lf 927827290380107804) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116164759) (lf 990866691188293640) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020102025498824900700) (lf 91265370996748) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1253401) (lf 963869287243235380) (lf 1253401) (lf 1253401)) (node (lf 9150449853405433594008) (lf 864791188308672552) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 2105565) (lf 860285396503117862) (lf 2105565) (lf 2105565)) (node (lf 3408145) (lf 882786895388819476) (lf 3408145) (lf 3408145))) (node (node (lf 221199) (lf 1117024659922944112) (lf 221199) (lf 221199)) (node (lf 1026932878448541828) (lf 7600923348458071916596) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943819) (lf 115461539594322) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 1098976173398310948) (lf 3350935) (lf 3350935)))) (node (node (node (lf 684626317392527492) (lf 3416479) (lf 909824987169898546) (lf 684626317392527492)) (node (lf 11142328850567594819598) (lf 837753097467265048) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1974417) (lf 8855419052257054507084) (lf 1974417) (lf 1974417)) (node (lf 16712130791) (lf 882780299661443080) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 89620667334684) (lf 1098989367538319434) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 7084369465202851627036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901657) (lf 108858027065356) (lf 8120901657) (lf 8120901657)) (node (lf 974959) (lf 1098979471933243404) (lf 974959) (lf 974959))) (node (node (lf 88520954912905) (lf 878307492936286266) (lf 88520954912905) (lf 88520954912905)) (node (lf 1532085) (lf 1080969471201902632) (lf 1532085) (lf 1532085)) (node (lf 1990887) (lf 120952655151146) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 7305793440084505690132) (lf 3391773) (lf 3391773))) (node (node (lf 1564815) (lf 7084252365015470014480) (lf 1564815) (lf 1564815)) (node (lf 5973270597) (lf 1135006070466052148) (lf 5973270597) (lf 5973270597)) (node (lf 16175194347) (lf 882780298318807048) (lf 16175194347) (lf 16175194347)) (node (lf 3244363) (lf 909835981346619428) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p30512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x110c20f80ab0a0606cc8c946ab809215be2b78e708d4f1aac38386a68e9300c47f442338466012473885790aea1d2484c84510862118c20490a08f4346243cc47498092103c738456f881e426211bc269223508ce0248e711df200b48288225003e005c8af90b90b2215e42b98fe9216e09a42ed911b0f2a1e6439c8741108e215404590b5046642b41e286230ae216bc8b842338af215dc8ba408b8daa112c2f94049a2be42e42bd85790aee15cc6cb8049002e007c04582330ace15ac2b786230c4a42b4831874921323fa485b90511df200dc8c187950e721e843d48275046e0d9481782bb04be0bc4125805321420fec26e84db062d1d26024881f216a1d248b7481f8466207c852915f2172188c856850d0af215d4229842d08c645da40fcef9009210f48b74749888e3be2119d0b704663fa23a2c5790ae60fe2119c04922be16a48b68232884715c41ecc85310ee211a119d15f0b5242e42c890a51df200dc119902f046e1ea439c8795230646541639062846f012482885db0442022c00b857b0ae609cc13b82548467012477c803720a2176c8af85a90442005c00785910af215cc2d8825f22361e5439c88470ae20f0485083f908460f62024d15f217216442bd85790aea01247f48221231e1d2484c8043216e00a48cb8f770076466c11b902f0b6208cc3ca879b0e721d144238865233242d440f83c30bb215c211bd15f217201242bd85791fd2463c3a49099008600a48cd91971eee00ec85b82210b2215d42b9825520a209dc2ed82370f2a1e6c39c87450f5221941399199012a42d440fd0a508aa207a8cdc6230c4a42b40829062a3331b54263865a903f207c2195197a0a23fa4110915f217201242bd8579231e1d2484c8043005203e4831862501ca164485b91970f2a1ce43dc82ab05e203ec8568847078a15cc2ed85710b62095c81751979df246561108037046d464e22b8556a32317642f8518f8af615e416882c71eee418c02080f900511d263a480490af215cc20090a107f2118c77c843d21491d267f4803f077e08848af90b9231e01047bb85a10fea1d243ce9162a31f3fa401f804922be42e42c8857b0af200a48c787f50e921e7401f8221046e458c1638f7701f2418a8c7c3bf0b420f4c7bb84b101f642b28c6c5db0be1462e107818a809301247f480371df11fc63f8918990d62152024c04900b640bc119c2230b223fa412f823280933fa400c804900ba428485b87950e72211c3d487a100b640bc11185af0782457c85c85910af615dc12f824b05e241442ed85710c4a418c15d836504ea023c77c515f9fd2169c84c803f077e42dc2c885790ae6100420790a11ce201741fc845b08c6429421d85d922be41442ec8095083a446c3fe85cf0e72214c2f8518788923be28afc7950e721ff42d39099077e15e42b9915f214a10ec200840f214239c402e83f908b610740488ef8a2bf169c84c85790ae6100420790a11ce2118c02e83f8903f207c26384b5216a1434856481f903e21948af865b0daa42d28c2c74510ca196a8c1c2210b2215ec2bc85770ae6365c8b1911b046e3ddc134825f057a011407c8e71205e0ae415b805b061a09541b78029018608040e5817f026545f6346815b062945be8be916f214945f68bf917ca3030384041517f80723be28bec3bf0b2215cc0458023002e42dc7f485d9080242841fc845b083a1ff439c879510a6446c8bdc5cf0be145e61108236a2df45bc8bbc401214145d6286849ea2df15cc011801722dd45ce3fe88770fdd45c6850916f88c60fe28b6d0b70bb20f0c2d390b90b2215dc0458023003e003c77c844307b2115c85a86d522ae214c39c87fd083e140c282849f215945ae00b800f010545a63fe88770f29459e0bf8179040116862d0803d09920f4a8b2c4b501da048a8b1c5a305a208da8b0c68d02b6139a8afc5030a1a42b41e2862301da124a8aec87d10fe1d7a8adc12322b31e6c3b5c85d0ed521ce3fe88770ea904f63bc884510e504de35f8522811304f40088136810f02240068086a2af176421f85f281eb03dc07a8200a2ab1ee443b8862a2a7183c237512384560b9489147a5829e0d2c0c3474d8e9a1e923fdc8430ff544fe89f87a8a2a321dc3fe43df878e0f7a3fcc7390ff144f61e3913ca29f21dc3d4514d878e0f628a5c3b506c545260a8820090a31d1440f473d8e7a21428a3c7ff10d620728a2c41d10061eb28a1c5f322831ff489fc87710a51e8e43c87a2a27b169c1ef513b81f204ea401c749100544e61e383dca26f21dc3d0513581f604ea3b1c85f0ec544ce0ab8153005144c60a6814b005144be0d28522a25b02cc06d512b80ce095a0f3c1e703be1ad41b686db0fa6222443d43b387360eca339c2dd01f20ada336c6730aee19b2894d129066a0c741988b66a25344a4608831f170144a6191833916bd449e893912906760c8c5505129a24e30441908ab2a24f0cd418e83331551449689284a3096e425a892d099095642b2891c0f90c660ada890c20f029e063a88fc1a1034a10ca88ed11d2152112484a511d888610f484e4e898802103c2058e88a2370884119511981f200a42c582b8a22f017c0318200a22b129425b8fa0a227444c88a802d00623aaa88ad1131c1a00dc6fa5113805e00d401d8df6a223444479684472215444622484451e55) (ReplayFast.packedGroup 6 0x88c124427f874209fa20ec3c308390bee1cf82fa846b088411a4231844208c2156c22705590aa611382a887630e6c1d843af87360eba1d6c39b07590f4e1df83d289230f1424843ef87820fba246c3c50919123e1e2848e8a171564285445f8aba117a283c5590a0d1e263f687888fd71fb43f547dd8fda1f723e6c7ed0f991dee3f6877a8ecf1fb43b341eb908a07aa3c2c8450f09205642288148fbf211441a4765908a1d923bcc8450ef1002e3ef800a8f3f1f7c3cf475b8fbe1d6a3dec7df0f791d1e4218746907f210c41f475990861d62410c84310411ed642f87b4904b21c441247c190e21f02415c8711055217643f887c906721fc419480990fe20223eac87f0fa9212644488488e9722243a54831911220c2413c889104d203e444880e8fa722243e947c391121f0a427c85d10c920f642e883c8fa321743e8483b90d620ea3ffc86b0ffd1d5e4358756905f21e441747cf90f21f3a3c9c8770f251cde43b8736903321dc40c4703911e1c0a426c88b0e05212e44687029093221c3814571909615c2423c8490ae11e4e42385708f23213c2b8478f909a15c20f5c79103d51e363c781ea8f131e4c0f5474f8f1a07aa3a5c78903d501563a7805480171d2c00547478e8e002a3a1c74300151cfe39f800a8e771cec00547378e6e002a1b5c39d06d50db61ce836c8a13156428444d78ab6135a26cc55b09b111762ae845c88c31574230441b8786106a20fc3c3083d10661e1841889270f142495115897e44521eec3c707b9473e11491cea3ab0f348ea51718b8645c28d9c5dd236516861df85a0a42b167c8ca521380ba1d123a8c39d0ea10f6e1e383daa42301148a6428987520a221ebc3c707ad10d61e58434885f0f2c217442d879610b2339c22b0ce50c4e1d38312862f0e9c18b4319874e0c6224cc3cd09310dde1d2837684af08a412b42538452094a12cc22904b10ace11582b2856f08ac15b44a1879a128224dc3cd09350946114825087f70f241fd4311874e0c4218ac3a706290aee11582ba856b08ac15a42b984560ae21fec3c907f90fe61e483f887eb0f241fa43f787920fda218c3cb086110ce1e58432893f0f3424f511f8796447a8fdc35323f51ce61158738a2fb0e9c8be520f808a44f2906c87f10fa1b62905c1d101111dd6438877484ab170c12a478b8f1607aa823d047097e40f2904c1c5040119ae2bf866a8f4f21c43d347c790e21f1a903c05f0401481632c87f510cd480e3b68866a403170435142878e320a1c10051ff818e030c01451fd8b0200748af51fb874e1a0c0a78314a3f347e425384c1097a3e0a8fcd1f9096a12c47c251f99f3e132486a449d879a127281dd1f9207613247aa51f9898212f47a851f7840e47d60cb81bca3e712d486b51f1835a02ec10047878fda1e1a8f7c19d0d72121428443dd80860f722ffc6010bfe163a8f6c3a7029e0c42437c87110dd47ae8f591ed15020ca453e51ed86820cbc5af51eb86860cb419f8aa0a3d33124628848518ad479e02d91e5808201fa791c43b08923c8a8f1cf8b21c212a486d51e19e523b0c2548f2ea3bf3ebc87284b3220d4766383870d0ddd127631e849ca3af47648eb51dd8d1213a224ec1050939476e0f681f5030d1ebe3ef87aea3b3476419e832716cd47665c0832b1821475e5548a8d064a2aca8eac0fb093d474e8e691cea3a3006403f51cf80b6095a8e6c5c10b7a1c62155c2270555472e25484b31cfd1d261e680fb09391ca63948748a3930f3424e475390861d4a8e3c215031d021618b814f02ae02128e2c0b304fd470e2db862905ee47062b8824b0e9a213a861c71d0c921b62798d1bf1e3d3c8630686090b1d3c7e112808f04e93c2e207840921853c2678f8f0b1e1210ec7984f0b9e3e3c8421c8f0aa28b023c22191449e4310fc78fcf211e3e111478151bfa29e1d52893d127237e47045e8834117ad4706193832f17d146fe8938a9f152a0ca454b51bd8e1a1c1435451bb8e3e1b628dcc15109cd45161e185dd228a46ca871c441087a438a8dbc039236146d60f681f5031146ce112809504e946c62ce83d28feb210c3fa51af83da07d40c751ad81da00ec16884b522c646ae8ac81208edb210c3b651a98dda19b28d3c7f70edf1f7c3b751a5888a111c7044e9b9d36131c2578e9c9d373a6c25a8ea6a34715f42bf86cca257170c89551a1823206f28cfc7110e1e1c34127831903f60a228cec5f9074202cc13e519b8e420ec28cbc59f0bb60894047919504e6464e8a78794a31f1aec3938718a30705a42608120a2ef0a2404b80cb086145d604a82728f7321dc3dc41919ff6166c7fe418d831a07bc0c842fd873e0bf212ac22900ce0a0c12a5171860244aa8b7c7e10f6322243d8477f90fe1dfa8b6c151031d1aee35e86bb0b1d457e1148254a25708a489546c38bc210c421680210d86163a42ac1df01b1207e0cc850a8ffb17e411d827e8f53053c10b834f031d1d4635c819d06d51d262ff87188e830e94365871887b701141ed47398c7a041415b43d98ae20f642f946ab867a0cac60542338f2e21e43a84049809239c47f482690e9208cc8528591216e176488d87990e82215435585f308863be2355c0491ce23fa413487490b221aac85b911b0f321d043ab87950e721ff411990a522be42e477c86d5216a1b3c2ec83c30122)) (q (ReplayFast.packedGroup 6 0x942982c39d0d6a2122981c725180708346015301a4b6446a93ec63b24f94bfe35a86daa5fb08640a885630e0e13a293fc0b924fd4bee2248f84a5f305440c452f780ea39fa97ac1df0a154bce0d786cb0a454bc639786a4817702ec05e8028a5df1cbc90f52ed953e0ec2975c19725d31ad41b552e78d160c62972c67b02920bfa971c7c70fad4b863cf8790a5bf0cbc0a0867905fd4b763498699217d43f62e58bb089d7056c27550cf9e1221e4867844921f94b6e08180ff040143e687c8f2d087a437a888d11121b94b6629a841ea5af1acc29691baa5ab082c390833307614b4e39086b30a6249aa968c07525294ac60a492b0a59f1f543f151a1833214bc8d05277840a1c7c051927690ab08143b2878510a94a4694880d8a51f08140878075251e05da966c04b04954b2e03a8174a593032c24052c7821e080c0de52c58d661b6a961d2af03794b06296908e82a7054c18852bf86221a1c15c52bd83be0daa95dc29d0ea14ae614e836aa56f03e415952b582b613a2959c15109d11f363e687028a430f341e58520a56319ec17e4425884a06b429252938bee1d744079292a4c700640994813a4c6204a8f1d1e301b530ce35a86b318654abe3c287daa55b012c2d8919aa4771d6c3fb410d821a48ea955c04100b200a2954c04322994a9e3ba87e507614a962df83faa547053c0c552a187664a7e0df929d8f0a1fa294dc0b501b14a663098298a4ef17b493b5297833e06840145295828205d2949c40508c14a463b1878c902320cc408528fa4be036a946c5a70cdd4a2e1f08460a51317cc943c75b10b54a1620a880f08bd4a0e3428718a503105493fc5fd08bd49f631b871884fb17f413e527b8e7a1e5a93cc7370f2a45e293bc0b30bf2460a93ac0b301b149ce3898288a4e3065c35a836ca4df169c89c526d8e4249ae1d986db24d321743f152678256049401452658bea1182931c82b09b1498603a80da97f31c945fc525f8eea1d8292ec1df1805496e3cf87f6a4b31ec43ae525783f6061a35cc6b924ab105428552538432158a928c3b1249f1de40ba524da2660c5a925c0b908c149263658526a47706540de52278cf6052426c51eb829e0c52604c0b508121182602c0b318070ecc54f80d8980317e45fcd22d10c218625f8c5ed0e3e14f40cc86b3082a1b6c91d850a97d31dfc3c54bd78f0e22125dac07722e92d6e0f881fb03112bf60a78316946f016c8af4507980a2d6c399850715fa47ac5f4873308f611fc23b8bf1146e2fe403b820d016a036c3ae87630f62203c3f383ad07660c9412d86f517ae21c422f8461074e2ed420a83e30c0a300c60086bf0d1a1c6257ecc09180a2d6c23f8477146e2fe403b80b515fa2fa4390820d244d2f6e54f83b295fb2d6c602847b17e211fc51b847717f202d45ed838d15f92f6e03b853d040a028c06a875f0ec61dfc3f381bf032e2f6c1bd8be9248f1c841d95245834a1492921c5f708bd490603b80daa47f170c1fd522980ee48a291ec1990a6a1acc285523b8fbe220a91cc59f246f485491ac7a10be548ce0d786cb0a4948c608881bca45f05bc3bd8836980b30145ad522d840e48ae39283b2a45302d4913c3b3244b036c54fc7650fd1141e2838395153d47be0a7835c97fb065c0df4a9f95fa2a7c10c8bfd0a52158a5fec2190a0e2d6c5fe8a3723de158a911c6bf0a4948661f18460a3df08142a8854917e2300c8dbc0a3033206fc3c1876300ee03725fed1b716b521863f58860953f2bf42838b5b153e47bc5fe8a3700e6080c90c87630fce485c9134bfd88fa2fc429c8bfca3df2a7c57e850716b601e49128a37010e38e4101855124462fc43c180a323dd48965ad80790a0e48940708e38a44b01e4912833d244f0e3c5f45225840615245fe8c03022213ec0cc8177037a1dce3bf8772a447080c2a88bfd17e2044405181c2a42f0cf41d645078a0e14a490b921f8426158a3bcc7790fd1141e90b921f16b6141c5f4838517b6302435a8721041e46dc51b8077041a0ecc3f487e30eca1f7c42e86db0ac6152c2a98c0317e20674285844301b9488602c80828a0f2d6c54f92171812487c5f483630e420cf410588650fd21f8c3ef885d0a0d487e1c6921795fa30245ad91eb17d21c8410383b30fd21d9490b91b7243228da90ec1990d66486e2428508a433036c06e80b501462fe42388bf0a42f01dc8db8a36a3df1d8c06e51eb96b60a5460251e3901e1d728ebc0e1010d474e2fe827ea38b21443f951c38d6614228dbc47f180b173c60251b183f6063a283cc091fd6152c0e885531d96300c79d866d17fa2fc43598fef0db612d42218506a35b1ebc3c8405980ae0164100519b8e8e1e3a42ac855037d46660f5884aa307036430c876710c145de359881ea2eb02d406d5163820a18f415c512d801a006409d51198db2166c36d428787520a1a042c3a70109438e11191c2911f08a48e9488d879645da445d1f923c522260179182910f166c8cc408b8b36022a43fc22b223121f62ac91ee90f3110c8714877889246da394c6bd0e5121c61d091c490d747ac8eb48658736466a42fc221235921161df91b0908717748ba481f8ab2207a41ac03b22c51b0e1e586c2845f0884117427d874209f213ac22504e909ce112827288430f0c21047ed841a44b217fc39f05fd092e111824a8493) (ReplayFast.packedGroup 6 0x5c218538f807e45e28a1c0910bb2110c8a1841ca71b097c5e7538b8f461e5a9c4c631270f14348ea538590ea1a6a9c1c2ab0f721e529c0c2e90cd94dfe3a587e0a6fb081c95041bf837e4a74432537b81e618ac24953799ace212a43ac7eb10e94dde4278856a6eb1c8c34d88750fd60ec2049c7230761013e1118093009e002a9b9c6ed26e30bb4336536f85da04ea20bc41719d94dae39b8768849344dc12444178536105c2d285a3269e0b8c6d847f187a61fc42f85183874a0e9c31982df056916862f69182882f0e941d3841705c24ada20bcce919f200fc1df8bcf0b62097c9a0936b045e1e543ce87f526de13242d0840f080220645e782231a0a32ec67e80ed0c4601743c984910926134420b83f708c634029b7c03f179e097c117879d0eda4d041d283a71a0a344c07684b30c66103c09082bb1976057c9b6c011003202029b5c3a5074e0af416882b50c66344a9b3c3a907460a626cec5db0115333e282841e8f431e842f84bcf979e333c1d383a926cd346e0068cd38ae644e2667cbcf19a6333c5e78d1b1b394da60b581209b3b10246ce536784a615cc128800d22714d963d687592659334e6698bcea6c700ec9018cbea6c318c48e4535f81d603b469c93411a8d4d760478d74a6b717748d691b2827b04f40b85359864a30729abc50d09314c5e98b8b4aa6ab1a3c893835f1b254d4e006801902714c9e1d383a3264d4d46118927ba4f6174a669c40f19a54d3e1d283a71b624cc46c2534d82760e54338534b811e02a2667d309199d334e68d84012612334a9a3cd5d09214cee0188d6aa673176c3c9530d801a0f7a96cc3a7074621aa901c031005e345a6b7c57d086135b66b09203111135862ca82c91ac135ae2d182c7046908ce119911a9acf157405c81ea9acb03ac162930c9ac7116c06786130901358631293329abf1e543ce87370eda027c0914d5d90421e7269ac7470f39346e1d383a90b86019c12c4cf199e21a6434a8de899e3365c3498d9a998f00ec165816726192f3e6638d63269635ac69a8cf1006e2f3c3ca879d0f3245443ac91891abe10dc2288d6d1aca167c99c915701224b640554bcf9a6a33c45e782bd242a35b2663d34b1ad64d1c9a58d6b198e346c5e78d5d0986359a6aecd35007e16946638d1b1aba2f3c15e83d30fee1fcc3cf884f046a0b9c1768d611ade0cfc99d8658a69714a46638d5d1a6a2f3c15e8d5f086e115c2298d631ada33c46b285a5007e4ce490a80910f2a1e743cc91510eb2462420f80ab0be606641039343a48e4c4694e81bc9ad302443ce87590155359e1768d6e810303840404d5f998e346c6b4840b2422358a663cd5f198e35bc2608d68998f357c6b38d3500762f3c15e9311268635ac2628d630b4e0f74663879d0eda04740dc8cf0a69301741fd4095812a177420f53439abe35a425f8d63262b169c9a25311a6862f3a96fc0910155357e6b38d3500762f3c15e93110f2a1e743cd87b90eda213c0918121262a357c9a18d6e9abf35741038bcf057a4cec32d86590e420d041d88d610fca0b6c3e38d5f25be0aaa988cd3500762f3c15e931122f1331e6638d3500764c4469a8bcf057a08d413282e91ac14d1e2228d6ca2bb0f042d787929abb35746b1915d1ade2f3c15e8d350b324d1c01d91790f36213c99d8d6926671a4c2608658a2bb2f3c9a382e90b4e0f749994d5d99e234d42cc8bcf057a4d1c01d91790f3246243ce87f50eb21e548a78d6704420efc6ae808f0e8e35b499c919710ee112478f80b7099213142f9932d0be202a435a81b7081e036c8ae91baa68f2f3c68d82e7179e0bb469a8d6104ce1c2c38a83a31ade1a8c34a8b80a66734d46638269021207f40f983a31ac2061c999534588ae0f5a9a1c2e91ac205ac6b4533b8c4a4cec6af4d6781da03ac6b38d5f26830e941d3933f820a18f415d533d80860f7a99dc3a5074e187c31182bb020a359a99cc5db1ab94cde99580a8a66b1ed43c6533382ce2a02998c63305694cbe94380aaa65b023c055532b8eae1e62994c6930a0d4c360909159045d4c2e07d8138979f0e941d383a3261a34d45e78d5f056a1ce495b930b0c66359c68d8bd1169635bc42f815f067a4ca25e7cd35261a1c2c1d3871507462f3c6b782c717a22d2c9958d61067e1a94283532b874e0e8c5e79326a61f213c3cd4bcf9a6a4c3c69a930d074e0e8c5a58bcf0b4e358c13382691ac2331c1ad81831ad2346c25f8bd2979f0e9c98683a917660e945e78d35262a33c46b68d5d006e4854138826f0f3a1e643ac9189265610dc22483d71ac54cae1d283a30be602ac36781b3072d4ca61ad8d60a64f4c4c1ae53159a6a4c462cf8d6ca61b0e9c1d18d35262a0d6c6b4930d0306346c993859926214c9e25f84c11ac635bc992c5a707b94c461d383a3262a0d6c98681831a364c9469a803b02be4c44090876b0f3645e2992c3a5074e039407582b31abd4c8e32c886926431e7c8bc531f88ae0f6a94cc0cf25314c765a9832517c14c5698a931b8e161c5435453198c62475298bd317064a0cac54b531794f60c9c5a65315a6220e9c1d1850706ba3584194832d16994c4e38587150d414c4669a930fa616357c1d383a3057e0b146b08d1b06b6060c986cd690822331a985c3a5074e0ad495b86331a3635bc1688d34a6130e9c1d4930780b6))) (q (q (ReplayFast.packedGroup 6 0x1a547108e15009e384c9bd85030866155c70d81b30122110c055404f85b60ae41b280711c21002e11085770b220af416382cd1c26385415b82b906020d947078e110b62176c8d68070800315dc2ba85910ae600ac008800f001a03b400086230016013c71d8df703ce208c40c87af10c60ab415e82c91c560ae41b280711c510ab631193331c6d079e1e284910926134428183fb086638c471985af0122176422189a707d2466a027c62301da0f1411082d1009e38240b484910926134428183fb0866380470185af0bb214142b88e07109e1dac32d91650d9e06cc2ab416984423572027c2d10c46013c41188190f3e218c11785d10cb1013e027862301da124426883fb1d16134c750404f85a2188c07692150f2a1e743cd88190eda213c24991650cb64ccc443850303661b3c2ab8e9e8017188c07685770aea16442b983c502d2002c027822105a209a411a87950f3a1e6c40c876d0eb2213c249888922ca196c28181b303721b3c219855722163f3c87b404f8c4603b42c88573009e0ab416481e70eda20844448d5e855b15d42b985ad103a1ffc34884431fae10c423182ac8d2315cc2048fd507f24e4c22d8fd70122176420e45ad892213441fd82ad88123f520f3c8670c464ccc0f38769103235920f3c8670c4619643488695009e196c368933301da0f148b28121036a05846af88511fb61eec11382ab055a079c2d885710bb63f320f3c7ad05fe1f143e487d50f6a0db42ed808f0ae209cc3a185ad016e09fa027c62301da0f146ab8d531fba0b2439d82ab055a1d34433865b2666196438e86b50d223594411876f22ca04840db81b50372058436d888111061f1c0f581e7009e1a5417f474d81da1db444490128e7703b43dd876d104222246b2400b8b2215cc39d800b04d6098c3a68fed1d8e3f123a6c26304d6188c07685770aea16442b9895908121d3415c88690602457c7f1827707f64e4c7e484d11fca0894421849110421eb24acc5770ae60adc12b886985b63eda3a6c26304d610241e2874d0f5a2084248849309a2140c1fd843312b11d361b2807110d20c047e4400b8ae6164439d862301da15dc2ba83c500160af416782b705721d3441184910926134428183fb086610244acc3651fc6400c7ff830108863eec7e589a70b624d6a3a6c36505e21ebc3a68cc710d20c047f680711f9121a61b28fc51f6601c62ed8f1e801715cc2c8873b0c4603b41e2895910c6219c43488190eda12448b2812109a2059c1fd840900e23f8c16d800a92b315cc2c8873b0c4603b41e293330cb21a546b288230ede4594090807100160b6c024400b97da256404f800a9acb188c0768d5f892213441fd87a38812400239dc0ed078a088416882691ac9172620490ec82d3188c07683c502d217243d18269046a1e543ce879b10321db442784931112459432d850303661b3c29a873a8f471e8c6af826b04c63b2c7628ec78602095a3d1c62301da208c3d184909abf0f1431185c901da1dbc3a6812102ce3b2c9ca82f106023b14663c5b12599172615e82d1059e0adc76b8ecb05e20c047628ec7044616c4131804b0bb647020b4c16905920b4476441698c4603b41e2816904c609a47628ec91dae095c11382f105563b1c3dc87bd0bb6218c3c885c90cb105a631180ed02d204843b4876b10321e6c248822f0f4713441fd84091d9d05a631180ed02d23cb47698eeb272e08d49bd879d0f36140c3b6884f22ca196c44381b30d9e1cee2ab8f2a800303b42bb85910ae600ac008800d00023b6470582690e763bbc31582c5046a1e5440c849109a20fec2048f188e7703b476c8269198e3bfc39d82db16a51cee13482bd056e0bc41808ee10b62012c125938b2235000607685770b2200ac00883c50002406c754822104d2331c85f8d5f2122410415e82b705e20c04824905d0b62012c047824b0f461cea820d01b04423aa46b2d3990469357e134802b1aca05a4887400181da15dc2ba85910ae600ac008800f001a000471e9041242a1e543ce879910321db48c48123036606e47538d5f1cce4dec28184330aae3a5c36785d9088617ca6afc0ed1c7a48543ce876d024606e475381b30f2a206411083c5208a0b6c73b82671abe0e4c2ab8503091e13441f483fb1d1941165f6844301463a5c51984790861410615e82c51cce410415c8e4d06ca097c8c98e56a0830af416582b7060239da7e7c09108861cdc03680a8800315dc2ba85910ae600ac008800d00023f3c221900b272610248024fcf81da0f144d38409200a0fe41fd846308b6134480580910bb2107440288010ede002c4288071092204843158fdf057a116c15c83651f9e4514231900a800303b40158011001e00341e2822104d2446c663879522a220649cc82bd058a4164000804b009a41041fc83fb08b61344248848f0ad6140c2199045273b110c20e5041a14641ec9ce9040a08b42ac8409045273b0c0415b5059903244dc0158011001e00341e28737011e02449ce82b705e2102482c83fb09a2124424785670a06092c2199045060242aa9cec00f001a42042198503091e13441fd939b881241ea9ccc79d0eda04840388d5f9abe2e1a9cbc2d110461dbc3cf812100f208d28c9c5db2236464c78f539585b60ada8d5d1ab242935766ae883489d71a3427553938aea15cc23183f92723) (ReplayFast.packedGroup 6 0xfe299dc7170e260564274933980c208028b7c3ad22de21c205ec211017a0802999d333058e0b147ca53339eca0b4483d423384ba08cc03d5207a39a095c0a69206a63b07e4987d27d0571237e105817091bb237446f858ea603081c106820b13cd4a8641d881ca4d729e408a8b32a4bb49749358be1021e2ab2935c11902222a5a92eca6f15ea0454586525b853a0b5a604c5f7016a1fa43b288151812036a91fc6070b1d48ee05a85f708c1479e10e87350ac5478604c85150865333e01f8ccea3831c2438786eea3671c9c35051ad840e2ff28cac62505550b7e16f82b6a3270d3c0c5515b85d2452a8a3d31d17a50fae28283eb016d45161da835ca1df115c8a647fb8ff61e72876c0ed09524da282ec4b50cb141662598d529d8f0c0415b80191d8d41161348234a0834c3c11a5003807604827ffc26926753f76112859326713f5e15b83769f9f19346584fcd876a0a627e5c0f902653eee8a881e69f1b115c95442378b3208da7a0c59922353c660e8813a9db30b342834ecf8ce20ba43544ec9902a117a75bc0e123cd3ac607c82b89d5f16648ca4ea78a0a4dea172c63301f20b9415c4e13a65a48ec4224d6596f20c9c5b14d63a6fe0ec26afc73f0ffe079a6aec5a71aaf011489c4d53887a0f4a667c3d324b64e3a663c6330571222601a80ed078a12cc4448876934f00fc98083d292b303e409c427d817209f2444d1a7023d1d5e3ab873e91031c941d74869a4d21b62431c0fb093520d6168823490430ed41af47f180ba0fda3e4c72b0aaa487a3ddc53d0146081438f925d25411dae33b81430e460d041d887e50eea20ac0ba874d881213623a1c7210d6649aa39dc59d0fe11a46033923e89231cb435443eda5b647220a3c595266502de0488441199d01563c9808f044a453c78f8273078a206439b84930922051c05b824707da1d443ea80548b571f541b544d189a20b1c1648e0c89a3384c1688e2a87d715ac24943e98086120c1fe83eb07d2115c74d43e98086134471e83eb01da0ff421b802b00220fa430f862b1cce1cec74b84551d523a9c0dc86910b5a1d5415e914f05720d942d5473b89a2010c1f583fd0e8606e439d474381221344021802b07d215ac1fe843701561d548a8841f0a0a1cea2d5c0711cad0fa602184d11cae010c26883e91d2e0fac1fe8437005616ac39dc4571d4d16ae07681b90a0a4cb424988190ea90fa602184d11c7a08841f583fd086e00ac00683c508aa3aa4753859f0d221d543ac914f0f3a446c72b85db011e09cc3c98277047e16ac1f4469183724cb472b45ada2b64852268c3eb0086134471d85a305a2188c20e879b109e4ccc75044d187d612d431180ed07fa010c015859b09a20b4490a91ab0f2a1e6c40c884f0922221c32c84f708ae3a7a268c59b07d60ff421b804308a2115c7198e390122176436a8505083e12d43118801109e194c3498e3687d70ff422b8045008638941fe8e21095a388c02180451c1a188c2d18221086e00341e2845108ae386c71080910bb21b54045850507b2214c2d583ea87fb002c1eb43eb878a454440c87930842123422d83eb09a20ff470c448b8d7e147a20ec2211069002e02180450056003c2d383d50002002c25484b5044e3a8a1f4d15f1c99089e007802b0016089c24184b523c1089e007802b001612a425a9015001e00ac0058227096a12a48874227801e00ac00584a9096a164411382690056446c3cc91890f3a1d643ca9151009e43ea0e7c1c9039d013e2ec844303ce013c0794227881212d4254939321dd03ce04884430151002e0058e25094e387a005c5750b22002c07983e90aea089c2538f98855b171c3c941cf839e0802113c4310812129c2318f9081e703cc7d884a71f5103ce0798f49094e3d12079c4430bb20244134911b0f2a1e743cc91510eb246240f380a9009f358c2f8400b9d86129c75e40018aee15d42c8857300560044007800d078a120c000800b009e3b047558ec30442188c1138795229e20641568eb90bb21e4c2d78eb707f613440798eb11d5e46cc8b0836505750ab62198503091a102426883fb1d6d089e13485912235013e027822681e709a431180f3268e4cea113c4111f51013e2bb85750b2215cc027822708223d12113c227055a0fa67ce843108c610247ca42ad84d2446c3cc91890f3a1d643ca915104420f1404885d908863f3c1f4848b083d089e134911b0f3246243ca8221078a188c11383e908120ab21f4c5d908861e4c2e385f0855b188c134911b0f36213c2418f8d07f645847cc82b70d260af432c42278c4609a488d8795103210cc281848d09a20fec20484111f21013e2ba85910ae6013c3ca82371e923ce431180f3044e3d04218846308123cfa113c0910bb2110c2048f3f07f20fec22d84d1083a451c248404f8aea15cc1e28819009e3d2479c8623044e03cc9bd84910a06134421983fb1e823cfc048804d0e6d013e40c85750b220f14110826922361e743ac804f1eda03cc9bd8fcf0a0610cc7ce404f8b2245442ba804f058e0ab42048f64855b15cc1fc939308b63d9c0f3c0910bb24e72027c62304d2446c3cd884f0f3a1d6411086590d263dac40c83c501e64dec7e7850308663e62005c5770aea16441e28e231c1a38946fa8623001648543ca879d0f36453c40c8759109e196c32c86cf0daa)) (q (ReplayFast.packedGroup 6 0x32127d9c26304d23ecaa40d131031d3a7625284bd1d39442688490df21ce129c86c5109a902129425e9108a903443c2589102a8b318f4a2c547f8076385a944c5db011e4a24054547d832e4df238bc71728f74b6c24d54798e2616eca08944aa8ef3e842588f86a8eb16648b446198e4a1862a39c6650d45514e35981990a6a1422957c71328a51d463a892af234151c63e0925aa8df1524a35546d83ea07ec04d9130a8d7177c232842c8b5716ac9c750fba71e433e0ee836a9e133cbc22190fa90f33c2486788790896111c868419da7a20672764cec90fd151a65648e88a8cf13fc9685465a2c613aaa31c053049548c629d9230a8c319dc8cc45ab8b561f12a2fc5ed25fd51760f78562a48b152c92241c3821e070a656c53d0a6614e465649ff8416080c4ff545b8406043c9615459820a127aa2bc5490ddd5156a2a945714920cec4f6545786660cd44fb54558a0e28bc1a089eaa8a711a4959545188123c4a961c29d2585513e2008f3ea81700dca05544da142100484c53e78e4a0ec2308c5830b121842935c43d1f1140fe31982b6994f4f9c935402f805a00bc75e4ad1809a012c81f4ac9959213d427f84fb194d2b265648acf09da2b429e3d3c717cd512e2dd83f4a893086c2b153e7a7ce0464567543b8b6240fa629cc5309e650ea0e1d42b253a070aa23c20728564a740dd529f840e4a7ca1554458bbe10c2a21c00d001e0332a20c10106de0acaa1fc06107f150f614e92b0a75b4e949d653338e121c4c95993330ac550ee2768c4a98a7314c27c8c44a66716ec9994259a39a0962a1cc9a5131a26544c8897f0e3a191c2ae8677283950de2078e04a86b007c09a54338d2a4432a18c22b132e4efc4be474d86821d32a09c1430cee13f419d9412a85f04445a9542d84764b9299dc01b07f14cce999933aa857081c1d842b186960ac243ac20710ca21d434d54298afe1614308538584161c8c27e88650a6e4e143f186f910ba430a802c10f02e11d360a1867709fe082c3918865200a1f94415874c82e3080c0b883b0a84f0444105853b10ca05c63f287e90eea1e140b8413d828219e409e54258666141aa11c1bd0376110493f5421a60a1f820abc3150626055c8af541fa83e0c629c2c34125aa19249c24bd78a762f5aa0fc1f506ed4f36114822b062505c69e68170a83b4c1435a941b90f61b62a0cc55b243a1acc419884ca5874bac0cb92c2a47f1fa43c291f68c17182c91f469b8e3a191c34d54179f4612947c45415a5664e949cf5187a16e461c84c5413822a193409e541189ce138c0ac83f8a81f0f341e484e2a81b053c1a991c685630ac48f54fdb85923f6aa05c59f2235204e05a8812a81318c433752fb9f524bec75e51a985d246a299dd3a507ea0fe497c80192676071c09d5407834a074aa02c6b52807191c36c5401819a08022a6c54d0a494ffe326864917414ff62258f06a7c713a49f184e297e732243268bf28d73067440886b8a7f7045457053f98172204e0a4881297af1b645eb81bca7ef1944283481387c619ec40953f58f8e0bf29f9c11102ed1d5e3ab80aa8ee71dcc0b6413d827a1a6a9f8c01f003203329f7c15b06314fb679f840927754fae0a484d6a7d34fac9f48afaa7d7043c0888bfaa7d3045459853bb89a24eea3e6c39f0cf61f3497253e782be043c93548139026118292ac19924a94f9627f84fb195d4f8e0aa849e9f233e142008f90a7c305049c753df8222237a999c00d07f13cfe9998f3e9e1715242924e899e163a229eec03f07a54f6e0808200a7b310148634ef5a23a3bf4778843b1de91b463688848834f06bc0d3849ea7af056c18b424984921e529eacf4d058e3d6a9dbc101276d4f4e1038864a7a320cc3f153cfa5b6127a8b4c03726964cac88d4e8ba1fe3a8474583ff1d0513462688e25058a399a0e0d169083d05de0e081d5038505ce0bb81d702e54f360ee81bca7970b442648ccea7932dfc1948b64a78f2ac419d8c5aa78b0d0c558406380c6095a9e1cb65063a2d62564c4f309f22b22928c359010d401610592509e7f401479f82c91fa940268b183189daf3fec76b843d20114f062a686eea77f06bc1bb53bd80ce457a9d7c063275d4eee2688e3c9f9f19247e74e899d1239fa9dcce8d08023a129dbc36f05714ed638787090aa21bba9d9c71d0c921a6a9d8c2c91f694ebe18382568807100c9d78e2f07fe38c29d7c407081a3fc29d6c17d09d1100e71b8ff7080640029d5c02f1c5d13661f184d8a75303e415b50ff8812103c8634ff38d2a443a768ced11fe6110c7664ed1889210ec7684f35a1ce43fc21e8f34a74f03f415b53a580ba0fe29d1c123000e02aa9d0c0eb232908ce01882328b5b00dc2d651ab806e46aa9adc3c326b545be106916ea0b300f482c476b89e61daa984c2ed01114b4610492d098031c946004c05841a3012447d309111d22361d4888ca63b040498e4ccf8b4a333a822c59920894a0601b911a9aa700e46a94d678742359a35cc0b9250106760ce86b8a4eb083493a521d8a5e487290bc209242d1ff61d087fc846f00c411b5247840e491a9cfc21922d921de1df887690870894421539d811e4e662ed8272a72f1434219539581ea04ea95ac68d25694e3e33c82fca7170b2c1678e3ca6ff17442e5892ea6f701941fb536983ea07bc0e953478b76) (q (ReplayFast.packedGroup 6 0x2c720e1c333038554ae429918caa5315ec2c68668aa4f169c1eb552586b20a62a91c1a90051545ea8a9516aa43548425e84b9094e36ac2868da4aa43369c25884c31bb614346f1551f86ae0632a08c72706ae1a9224ac4950d0a5042939d2730b1d54760fb8526a49306bc9245435801e50d2a8dc4c31bc5546620d81b9100220f42a04cc199b6130466055179a5e13046f155158972131c695551383a20b8409d5511883220e4950550f8e5a543634086a0aa17006409a5509a286194490a55078bb648d2a82c2d12089106e2ae855908350aa631282c705514a862ac9504891b15642ad8623091914fe2ac855b0c4612b429f92a1091914fe2ac86d5095a14fa8e2c5590ab612c431191c51089541636a853ea38b471424644198aba15642ec84188837024420d550383721502247c5590ab603b42475501883620e68a88838a9ff03ec01451c78a22127c24d8685256501f603e91c6a9fb176420f4d35817234d2305c65f0cc6182aa7dc3a70d061c622e1c0670b8553c6a7882d1058e3d8aa7cd21103a553de78384011e2553d6506807514f5170e2e183f8a9e701e403b89ea9e7f101479f54f19e7a0b247e95323a4fa0ad24f2c5a32645259ea7889d113ca19344b354f1a7ee2734324895ca7ef191c9fb54ef8c7218d438c54ed98ea2fb43248c72a9d731841f18c6ca9d3080c10289eea9cf18bc3168718a9cb1c94a695241841a49028e9c0b923a5365e6cb8200a9c717f411d8870a9c306f4a6fc77f0fc60eb2a6ec67f0cfa163aa6dc3b103c61f943ba92caa5a3083419392a725a14bb610692eca9b342b485c84b12131535e0a782190d0647ec1a9818b05ca4bc26b1c68d2566358c9de834b27ad53561a98afca9a7083403992eda5da036a965c20925951de63bc93e6a9a310a423753ff8d0208741ac815125664e7c0c593ad8082433a960c59f251149ce0108432a01f197c8d94e13874e0d84435938d1a75334e5e7825f1a9532ce26e806507f5327634084e898bf11247094c598ae615dca0893e3093e00641fc4c3387ea512c614c5bf0e3129769ff8a5c94d346d40e94a658e5e158a52ec507173e19445d848898b962d62063c47d018d21fe1148288818f317c14580c68e37004c00d8082884b083430c41a1a4e60c62063cc5f0752154c23d82130ac61f2438387090e5e11c444481250256031ca0792b3267647fc8a481a124ce019c14440c7842611ec2a98c5f0f92158c38d87070e121cbc2388889025604b40928705186607141c280c7031e44840fd82890452018c6698459079652042128a5c818f0ea40bd835d0402030c14080c710fe0c6252ec66d031e44849bd82b31d12314c52e8c2914d1297652e84f9297a141c1988a649867084c23d855318be1f242b187070e121cbc238888902560ea40e292209113057c0d981d326d207dc0d2819f236a062c1c8835d0cda0a2402d824f01064eb4021849b18662224a588a5d94ba172c8074889911247e4a688a5c91133eac797910f220a22248704c3394d217442e58bae985313cc27c8ca8982301841fb4a658ca230cc60883af0fc6217436c852d1966299464e820d181130463288c291822316414e92c098bf11f462f532b841a0eca651d40b26564cb262fc47b071a0a62534ca6918be328c65a8c91841a1c94a694a5d995e312c52e8c910e3e0834a69cc090765534632386490b962feaa62c149298934d62fe927f1a6a09faa67d2ed01b145660a7818697b700ec11a91590239034e1068bdb01a553363188498a99717e4424533b8b064ceaa64c4ed1399531e2fb8618a98b19dc27984d8a9874dec0c454c18bee204a867c05d010516ae5cf85cb1739075e2f0842c83ab075c0ea85aaa0131f943f087c70fa6433c17e4d6382b64ad48b093bd201134d640a87b697d3088412e804b02e334d411741638406058c0b381611ac5058e1018171037a058c5f454bf81da03ac83654bd973e13b45d249ff841227fa785c6bf1e154f8619793e0a49717f4925504580624112158c68705614f5e34693d6a77b170c9de534d85da4d32a50d4a1297e52f461f54bf864a0cfc60c54bd865a302aa5dc25f205d4d1e2349346a96b0cf419f8acea927524ca5d94b5187d52ee19f8343155552e686e8f2b087a43da7e1c26104ce3f0a81ad03504be3fbaa5bd03104be3faaa5ac33d157d52ce2ef842ca963222c8fc84bf094a3e92a57c175295b1de41d654ab80b65232a54cb0304762bcaa53c32916c5403e27c84f3194938e671c8269201d16f62de8252a92309a4a4854a595062dd41938b60a94704440b854a1971e2dd41948b609c8f391c12f8e36a92337e48cb8e3e9cab465c72a4e4ba92238ec12f8e4aa92309a4a4846198c3248aaa4fc6190759527603c8174a937100470054998ba2173c65748618ba2173c569476b84161daa30cc8610c313e8625484bb220d392626084b9094e3e8271cce4904be38e2a4bc053233537e612f8df8a033098c762500f84c63f0a7a3d00f1e8e12d480c5495894a4042a49ca83171e0d045ba4fbd84c63ef2a48c2631f891eae42787aa9c4f523c7208e2704c238b2720c2671c81523e135826904c63edaa46c5bd22bd390612f8e408cb7189432d4e3f84be38faa45c6230cb5522627984f91385521e1758188a90b012c11953c9a7922eb2a41c5d10b9e) (ReplayFast.packedGroup 6 0xaec00884572279000e6a58bcf03e607e40fe81ff00120b9c6cb825b05e60bb46f485a3057a08c43ca91370f72465400182458b62092a004cd071a5203ac6a5803b057a001402a8cb9179e0e641d383a307260e44122804319b209741178795229e44dc6f28d7d011e465c0388be904f615a400482f3259909166838d4b1a5200ec15e83a90746379490a859f0f3a1e643ac91891afa023c1228437231a4a6405442459a960af468392150f2a453c1c883930536001402a8cb9179e0e641d383a3011e465c038827b19a6002418d913d05dd00160028de481e3365c0c586a510d500161e783a5074e03c46f480051b164d0420b82e50c66352c6ec84491a520ad425982bd199d00166be85db0b3a0efc5e78d07089200e40478d4b000a06cc99687550eb2453c3ce8071273a091c8bc40059afa341c6a5808f007211242ed80f11bd216741df8cb9179e07f41d281ff073207cc0fc83a3048a453c038939d06ce0da413d8247242a48dc3ce87990d9e1d648c48397015617c417485cf1b2e0bcc002424784460a8414f8793048e1cda122c3a507461e54429917921f60af411fc6cf072d03c66be8d4b007e34f42588dd92682362c6c286250b3a0efc5e7822319720e642ed91790f2a1e743cc914f0f721e4c3ac91890b6609148ca82a9000e03c41b48273047e341c224932d000a17ca122cbcf048a4e746834d85858e352a69ecd3d0892341a6bac585093d34f66a583a5074e333c15e8d1f85a20b1c69492b71b1533e693e82ba8b431c7c2d041d98502457a06ec04129fd035e06b81d901b932de0f981fd0311322639081990a6a4df2609c0b526052fce05a91e324752ece5d985cf150d2ece14a8acc96d31c7ca2f49518ae615fc33849358196246ea7793ce921b0d4447bc6830d512356287849891a753b49fb8bf28fa326244c380288f23235446980288efb1df4a128abe8efb0cd41a08a988c5305cc2b6c20b254d0d1e390872319110d1638994ab062d0bdea789075058a3e2a17ad483171e172c5c642ab894a12f47944243a13242b42598f76847b0cfc9e2416595a60cf462d40efa56a4ef49eb4009806e08bc3ce8795229e088c9ce836706d209e400480ef05460bdc17a82430e8e23ac2cf8037045e1e648c4879d0eb224d40b280a3040a46340f5871f10950596054844b283a1c8448d40ef95b22da4002844b16be081c432872110d1001601b822f0f2a453c9ce82790bb6167c3cc91890f7244dc3cf822322d24634102871f01de092c002805123321e42077c5670b6e0aac42580ef03d5002601b822f0f2a176c2cf82230c4a00242d88792801300dc1178799231236743ca879d0eb21ee4004919505ee0d1c0b289350da64c143be91f71235059648680a711ee1b4c982820d0fc2219202ac3a3074e0e645e78cb7044634f411e82bd07220e4c6ba8cf91b5a4d7401b85db242a465c3ca879d04f6453c3dc827502ca36c402a83451b260b9c68f80eb232a0bdc121823b0e8e0d1e475891b126a06dc1d686d328410d162ed92150f2a453c13a879923121e6c3e8879d0eb21ee48cb827904f6167c01b825b068901560b28db11a7a33e411e82bd1b5a48543ca859f1aea176c01b935d179e088c1d283a71b0a4cfc170948b1b46347c1e28623096a2fa402a43458bb60d9c1b4862505e60aac004800301de438c1a3856d040e080c1a2456d814e083457f41659aea36b42ed8cf926ba34f411e82bd242a1e548a782750f3246243cd87d10f722f3c8cb827904f6167c01b8393044632dc1cc83a707460b8c17682e91b0a347c6c9836706d203ac12d82f3055615b4314873700a20d1c0db816517b50d1e0f587e910960d1c609922b0bdd0d1e390871d068d08f611e8d3d1aea33e46d68071229e1e54153d38d281508f69a78d3d074a0e8c67c8037047a0b141638d1f1b624e346ba8dad0b3e502c3ce87990eb246244a883970d9e1bb415390fa92a336b46ba8d3d006e06cc0e8932d054f112c6d4423d854e2f3c69e82231aea33e46d6935d242a465c3ca823d048608ec4898736847b34f467c8dad242a1e546ba919726ba2f3c11183a712a21cdc11e8b4a854f0ea41d38bcf1a7a4d3c111800905460a9c5d98d7519f236b4138859f242a1e543c9823f16954d3e69e83a5074e0e8c6c2934f267e105c95b82b51b4600dc68f861f10be12d4168815f26aa2792a45c0e5074a0e9c99f82b305c2368c0768d1ea33318a48cc54178b3e1e84a055411874a0e9c16e82b2a7f303d402093950272071c8b35103a7f23ea486f84b322054fe6a0b84bf095243629c7c5fd27f1496e3329410a1f7176c2f95041844a023c39b47bf8446525a249c5a32082522a17dc0ed096a0b563118492849300fc01e8f3883ab092488d419b86460a7433c86b50e3a192487d87bf10da21ec92d82d527661b6436b84bb0b2607543eb92eb06d6066c2e8803b22361e743b684ff023d075632486b50e3a0a7419190fb10f61b6429486790f7e496c16a81092012075443282bd05e21a3c3e382fb27c24e3c12f813f23ce0d7454095398432062a0eac323053a075287dc7c30fa643eaa38d4710fad54de296887caa4701d40b746f38d02138a26bc6f30de2121426b8509105320cc41441ad835a548aa9ac097086154ce0a89531841e0622a97c6d924d2024aa96c55b08e2))))) (q (q (q (ReplayFast.packedGroup 6 0x11d69668437077a269423b855513190f9626a8508877b0f9447c83bd0aa64b321dec3c707920f2c4c48991077a26742f683d127b243e21dec3e511f226444c490ad133211dc4c6841507790f961f28475040a179a23ac787090e268438e852107ca122448e893f0742497440f884d0faa4bac14d8703032e11d41e583cd0f1204fc2f58995029225b444989990a8e147c38691fd0631224e48e893f0742121c4d0925d0e3a14841f28489103e1c0c3c3819708ea1e2444985eb06ca1b3c29a9438912711c41f2481f8aba11c44c64787903e080c4688787132a220e0a892428f0f121c4d0871d07ca122448e893f074249741e683cb12fe49243c38998903f14841e683cb12fe49244cc8199090e268438e925d123a24fc1d083e50912156438184750f1217ac4ca8787a83226422f5c13f248514861e583cd0d6a454a244c91d127e17e42fe899d08e6263223ac91d127e02cc05c88ad08ea2632243c3e5090e26749008995132214844cc84890bcf11f445645218a8e14840f68a64891314d43598199040a1e1c90e448788f60f964c483e5133a247449f8477131a02e44c4853d078e0f241e583cd08fe22b410280a3254610544cc924912fe264494a83d10f063c047838763080e03521f2c91d127e49dc45683e508f226321f2c91d127e17b429e83c707960f345f88999249225fc5b48883102a492c200840521bd0ef64c4898d078e0f241e583cd07a243041f190cd132a13ec272815111a102962a4881e813f224c1de83c707920f2c1e692cd0a9226444cc83d1082a430486890cb1e060f9c1f285e70bd6121c24480a5013e466a966c3c70796116443c89888f7f17643df52a78612095a921c3c9079a139280cc26920312476145891c903f0f2c1e6848a8f0f0f1c1e6883710621e1c43d81bd237604248fc4811a486204440f52a3878e0f241e58f0f1e060ffc78e491d851e247294cc15109c915564568989078e0f2c2aa854911f226644c880a3082a0f44781529581462ff292ec3c9079a19e433b896d09d626528f1c1190ca22f5a48ed1e3123942b62a590aca46f086453252018d02503a8f1c5cf1339466600e80150105454e4bf86b324922662871d10121ba12c488650ad834a148283ec3c9079a05040a1907ca10f503c4e1507f8196454a83ec97309d6270a0abc683062648040ab50718d66487438e86471062506a837c639093104f632384fd027941ae1a992a29daf3b4476b4ffb841e501a55ac343067e2ad27b3c011001e07240d84e6388ee4e9272fc5bf0d1a4d2272dc34f23d937a62df86812691089e228822685ef53c417b4de586660c845af4de186762d326eccfab1e8a0b1c7b54a77a7d229dc08c8a9c9b631c9c3544dad8cce16a2082ccd3020a45826d4cff7201a12cc7a24da38c62127a6cbc0970bc5364e38987090d51362e2cc85970b263fea6c2c69520292436398890c9afb425c253909e9a973e2c25c8f869a7b0aac79284b11e5d34a6341831897671a4c7f74a0f94260ca45074aad97662ab21fec3fd2299347e0a88d078d02139a66cc32d17a1334e34693ee85ef0bdc7fe4ccf8a1a516265cd36500e12fa610b9158953f0a7495d92e3256116ce28a81b080031124000844b20e21584000844920de16cc2088e5a8b670004224844320d616cc04c8055001e03849104a5d88c64dea2d9c001089216cc72d841120dd16ce0008449088641ac21b85b3086215f483793a5080a41a22d9c4490002110c835846320d2101483745698812396a289d4ef093d105e04b8467085d0aa628981d68003110c2258437055210240008443086e105c11392111ec9105e9088f66844f4e4c23183df001a003c6b783f8800310dc00080112299002e26082d123550006005822700010bce2d386708003105c034843702120f5ca93914d0002104484142278ad2105c221844b08220bca005c5690886112c2d982f3082e10dc0848443044e0f5c21b9393229a002c2049078844f01a483e83d72a4e089c8a642f3a0fe0bcc84345b38ad210dc221844b098212a42d98a5d05e6549c8404a5d886e549c84745b3886e549c8424569886e15dc1eb4417886e110c22582a8873310dc95443678c620bce286849e85530f5c954914d0aea398c72f800f00164e5c73042a7857a297212dc68329a9092e54f80d6848f535c119c2af23f5058ea32917c81e315d42c28670800b0c9c94a40039a0e334c6f28d7d011e352c002803701e21e743ac80ab0896378405380cf0f2e1cf43cc91890b3e058c0018bcf03fa0e940ff81f303f20e9c1d483a30532184c2f786cf0b62174c1cb868f03a20d746cb818b224d03c66a58de519a6502a002cde51a0e352c2cf800500060e8c1d281b3072e058c6f086cf089617cc42d879f054d00161d18003074a06cc1cb86cf0dda37946f4859b1a0e00140b185ef10b61e7c6a580f12429058e2ed8d7c800b000c1d183a503660e5c3768de91bca166c6a580f11a0e35f42ed86cf246e028c1238d29006e45e43ca914f1e3e065c5e7919704f2001402a84570a5232e40fe839903e64aa466c818900964974119872502c5091e00280550463115c90840f180060e941d38d1e8007000c004c1f30e16158a001c0031b1607f40ff870b03e607e41d387150746002417082db01e100260018d8b000a01541d283a70c66) (ReplayFast.packedGroup 6 0x26e64d5821b053126de9188942935726ac1bd893b071e0a541c68293129a252447688a30d6a1c7c0cb820523c6250a0b6c20900e605b24d7c22b1ec20b1c79d49ab871624da3b9c2030ee647d24b6c1af12d9269e29d8942934b14e44a148278af61634a9486f186ae19c2304c60905111b7e39192ec8dbb1b7c37886dc89b30f8c407882708c21bfc26c49a184c609a47e0499d924224bc2f6893291171c4c38486a08b8b19fc2e24023a3f2222ca5880229333010c04148698e4221a41d7499583f611ac64e49918106010c43c498d84c63efa4c4c93300ee23024bfc2c713c925ce25e84a721ad128e25c84b70946436a4b6c22b0d960dda4b3c207040a22aa495c01503f60314064818f01ba062a243d3010759005600a8486920730249f3490187c6386247cc72525a1238e32887c491bb0ed471348db8812424a45cd44f05ed22d60708e26915b08348ba88838ec61f9c1d6484d880239aa2bcc67b0af1212e2a8923690671c9ca3948298fda496443847cf8f9e1e5a3e8c683062d1f1679a8f2321a6110c786458b8af220a4a9b401d8aba00722c3c20b27cd16063918341294515e624293ea8aab028c78344d3866e0d0c28343cd90d2491a013c75d01a900762fe9378802b1f1400e8015246e009a1e3c31f285904d60a4867b25760a7418f93f50fad009e2aa948913ad005600e858b0af2161c2c0884b11ba005497784d2802b212c48185870b0215e42c588dd003a009c1e38015079a270c09a8111222a3e1c2518f828aab13cca6444d393ae13f44e144759afa12f425290b2879707d40c543c98e424bb2124c3e3249500762aa884b003a0f2427682490aa226aa124c29b09da13cc29489ab139a27442a9854723f6220c426897308fa11ec23881990d660e7c0a488b5139226dc102871f016a17dc12443c98aaa0f1c1e488330fa20f2c22188ad09a63c021e5c3c707920f2c1e684748fa3112421d87d090670f2441988b9087a0ffc78b48b9878e0f241e690d909a6431a456c3c707920f3478883ff1e09220e2768900909713d427688da8fa30f241e583cd1e1e134c78d45558aaa1f1644192010f8a273427f88da8f8b13ec441920109f2238a2aac58b0af2161c1e3858107960f344e187c5120642b42a987c913a626bc2aa84771372105427d83d12196237425384a921a6212c7c045558f9227642a989af0b1615e42c383c70b020f344ea85ed220644242aa812d09f623723e2c9c30fa211fc23d88b9135e028c1e887c48fa327542e7892a8f8b0f1c1e687c51e0a1f442548eb491274b1c94e92d4909b13b44e2484b825a1552419c3c907960f3487a84d321d11f161e383cd05570aac78284a71e1911d686584d321810f96988932a849315640f5878b109620cc1f2416b882a45da00ec52907920f2c1e6884d003a0af40b584eb281e139490088830e1a07d4293824912e6273446d89c527c21f2c3c287c912020664963424992e6273446d89c513a2259c9f086b30e3a1b6442e87c482d7007415e884d0b16009c2bc8475138652244e6896d0ce2092446d816b056e0d4c456416b82d6224c16888f884932134124496d909a270c4b684f511b525b637586ed109a52244e689c3003a0af42c5802712da23e415b83530d061a924b6c84d291227344e1801d057a11d42c58027078e0f2c10c855120d626ac15b8ed705a205aa4aec207033206f249fc6b30e421b6213ac0910bba09d247cc3c9079a4214269907a91270f241e68fd909a63f520b5c3c9079a3da42698f64803b21340b5801d03a2224a468c68325e1224e013801512ba04d417088831386224c1e483cb079a13cc1ff90771faa41e4774907b0b4a188c9028d5291270f1c1e483cd20da134c834401d82d621344ae8893003a0bba1aad2cf25d5007618d884d06aa236c83e88f912e623443e187e1123a0ed400e491d84160eb247cc3c9079a13ac1a689c309ee2732468c2fd256219d4843435586360f241e6835506ae0d2c00e89cd12e61c8c33c83af0fca1f1c17e92b1027e13944e14893909a224c46d82db0b16009c456837f057522b60a795389127213444984ff1399224e900824989ea270a0b5c84d0fa2257417482e3078e0f341248fd31dce3d8c82f94bf02d646ac839424991260ffc1e383c9079641dc8348fd51eca3ba483082490b4a41648d390ec91270f1c1e483cd20da0ffc83c484d8b1615e41e6884d094a12fc44986ed0ce20bb41718f689127213425e84a5004e0f1c00a83cd2962544c842484d804e0f1c00a83cd109a52c4a8983c7079a41b42539074909b162c2bc83c7079a1bb433882ed05c63d8c254906c903f34f478347d185da11d232cd1550cb11e2634183128f0f453ca9546b9844200dc04892788bd708842cf85d925c245e22f3c5a5134d121e24380e12332121a26ad0f909aa43342218f06887352e421c90cd08823c1a2aac58b0af219c226ac43b09a91486018859f0f42446a21cc439088e3c7226ac4491e3912262ec843b0be1121e1e383c91d1111d601380151e310ef62d2911a87131c3438286a4814b082c19e93e6813f16e4a3140239f5612cc882401d877a269400e847d131211fc23c899d131a008c04f88f880470ef44d280a51332007423e8989123a24fc1c4897f0d7214ac4c8401d923a0a6400e8015004e008c23a847b0fa1)) (q (ReplayFast.packedGroup 6 0x25dc4b4897b040a1c7c0cb86b523c625c2767c07f015a08ec7208229291e396c056823b11e2253c0128013027625c408c8ec984be3cea72dc0ad114e02cc1c6839512d60f244bd4e41845222d203fc229116a08ac11491ed0026006c03f8e269c7f08ac114834b23d937e61148d7d9f6638fc7144d3d841652ba694c3b506b5322612f8edc982707e438c4c03845608a46944973897225ca0b5c53102d52fc639092fe892b15fc24a4be9816a49024ecc2691c81270e10c89c2877b00fc1de49d785da482a46ac63911a9153635f854c93ab0d3c5f4407d829a01f24e9c67d201d274607c9410939b005413b80ad23fd271610192308387082c0e149c3a55e4cca4e0c33b270926e619990048f9b156c3e649b78e4250124d5c22526b5269e2608fa0934b0cbca334991840e4682494c22b045205040a1891519a624a24c5c20d0eba1d8c3d887e710e21bd41d84981912625e24a6c025002604ea4a5c1191165252613b8298928f25f40cb88f4928b1fa41d649438a6a4b1a4a0d1e3131d24f635686b30d6a50c249dc7e10f621fa41d080b3041a21c449cc2f903d5243e390932b248e227a485c97b12162734478490b91e225a44e2896d12e9241618c8914920711f423d829891db00e49964351845608a41a848dd832e478a1a8c3510f11228e11582291cb521fe40a924a8f0f23148f689148b1708a446e43cd82a232721b6c72126550bbe05a92ec837b40cc12f8fec815b162c23e81bd0b1611ec00d8013015a031c040828b05de22f42e788a085df0f34177892f124a324448c42ef818e0f341148e2706360db446788e105de235a1b6c3cd06da02d42e789bc86db01dc1b685cf13350db610480db0ec61f9c18d850927ce1c841ca89e085df083448140ad837a0a2c2c5847b120a1cbc0de83cd0b1611ec482857b0026006c0419139267616341158229121e21fc29485510a8e1584451870d0e261a0c14480ad03ee07ec1bb836d072e0bbc713818f121623b2177c6830b1a00948e4831b06ae1a7417382ef0f0e008c38f8927131e534c46c48a38b1a15ec76786a090ff158c91b81f1114621fc6c9888b126f0ba41ad490f8d0232749f181ef0a8e158a485c92709da24a2482c8c7125e172c49848f9841a4f9a476c92f1142246446288f91229231e9bf85cf13bd228e115822903de07c40d0487d8a5e21f2177c8b3113a22dc27882ee86db162c23d84371336241c4f0836d1309224e03b86de90cb40646fc8df68f0f23044e089a31266239405a94e48b4307ec144419d8b120084218819d117a26f44cd8907016a083405180d918061d7437a8721101e278422f8787082a276a0cec589004210c40ce87870b4222c4460889f115617dc2f68bf88b43168447e890b11ea17b410694c68b43028c10288650bee02d460985a1134521964e087bb131506760ce8387114621940518205112627044dd8c891315228e45888c111762fc444f419d914622c445d889f115622a42998967033a48aa451c8650146081444989bb13162604299872528f9224e2fb80b5182603644cb92850eb9219647e890511ea17dc05a8415041a3b2491547878af6004c2a483df10f1162e0de828d037a0a3c1e684808a130cf4a6943cd8196183c43f42ef9182229c45488bb116622dc33d858a837b0bbc0de847b12810db635a81970e42081c923947d24da1f843f187d310ba0db488c8787273906f617782970a1226ac49e83cd11da228c0518865129a1c840de837f28fa24ea0dec94d11da26ac0de4865935624f41e688ed040e0e1c1c9893b126e46b44e994de8a130f344d288ec879b15ec00982ef08f60f3429483df0b12008423b843112821424451801b045226444878e4b00ee10fc2228e7a8a130a5c17743cd870a24ec17783950722253449b83cd052e228a1e6c6b5135624f4390820d13861f8c42e89b90db10bbe17783cd072a23b21e6c2ef072624dc1e6811912850f364d5893d126e081c4a4872513a60ec43f087d305de0e1c49d81970a120dac35683cc8a1326ac49e8937040e252439289d307621fa43c282ef045608a48fb829d0a5224e439583cd0e1a517418c43cd935624f449b820712921c944e983b10fd21e148fb852905de0f3439586ee85df26ac4a689d111da0bbc0dec937037a251c4b68396837b26ac49e820713861f8c42e87e90fbe1e143f287c713a608a40cc85350d6627148618893037a14244a588c70592120c12d8d1f12724ac44a242ef929a274447689d5079a25241bf893b05de21944638357121e17344a54865935624f410388650fd21e140cb89b685df26ac49e820710ca1fa43c2822b05de04244d391f693ab2744476894d079a08ac18d82ef06fe24ec0cb8109135624f410389430a764d0a4e8c9d113a60e4449b49d3935624f41148333066a0c74463894b04b624e24e8c9d10fc621744a68391070a24ec4a489370d6a26ac49e8725004a004c10989430ca24b5c36b91bb128e17b429481a51282074c063813893a326ac49e8881129126e63288942879b26e44e483cd072223b21e6c9b9129a18fc4d5893d079a251c4e689c4879b26ac49e89491372253431f872512da24ec35a89a70799273644287eb248d27262c6857b0ce1271629a893e938726ac49e822b0452219496a831b063a231c8f68938937326e437686e90ac5) (ReplayFast.packedGroup 6 0x1e648a7876d231201c408e82a506d206e4138899f10d2278a138c0ad043e19e4138889513461e4c38e85fb283909c605683a10e460ebc43487e1299617ba0a2c47305e209e41da806f06c2057c1ae837f07220e4c15e831b00fe02b410f82290b9a0a5c4c789cb139e260c44c88ff0e460ebc33c86450c821ad43f287e120121f1c3d887d301d60bfc93881e3028a09bc138827f0bf61e3c3b68747200600d4762429784f20ed423982f100de0d74173831b00fe1744056857b0452004c4cf82970fc21ec48e982a3137d173613c83b508e60bc4037835d05ce0e4415e831b00fe08a47ac8f371d5a3d2c2ed92150f2a1e648a7918900e2367432a85cd133e242491f82968b9b0af490a87992312166c32385cd0bdd19564c789cb11fe1c8c0b6d23f075d029e01d879080df11cc13c807f0af608a4009865900de042446380a712b644e481d9046814f0ed418d80ad07260dfc1ab80a702da230c0a0820b075a1f943f087c70f620bfc8e986ff11fa11e48b7889e82db0424056857b0452004c10383ad0fc21ec48e9816d11b2233447288d70d6a14ec43482a388e20f7c81d416d815a081c1d687e10f62474c3f287c70282044417f89b50dfe45bc23c88b2814f233c47a8111131d01be32c868f08e609e41da831b00fe08ac10f8229116a232417383571eb23d6c79b8f4d1d5a3d2c90a859b0c4a00dc13d808f0f2a1e6c3cc914f109e462403886551b3a0a8c36980a7112a233c47a8737028201bc3b940a788e609e418d83af0fca1fa43ba878523ee230c053814102d9232645a80250452004c09d895511de3d647ad8f371d5a3d2c1039215075a1e543cc87e9229e46243c280711b3a47da45ac02500260af409d88b48cb311cc13c807f072a0e4446488c70cb123261788d29041e0ed418d8bcf015a1634012895512ca1c841d787e50fc21f1c3d892e523a6257c4ab8d1f093e06944ca91488cb309e423982f1072234a403f88cb116911ce13c807f004a004c239865906a60d5c4a788c9118e22d409d88cb83a248da464c47304f219641ab8353129e01fc11488c911963cdc4b8882702320e5447848cb88e6196413488cb11c71bb491b48cb88e609e431f83b50cb20d4c1ab831b119625d472d48cb92d60e5c1b2890a91931634012857b00264d323c8c62512fd1966239827900fe1964694879111921a7c2c6857b0ce2300c0f786ed0ac5232603f80250026231c09c88b4918f08ac11488c71f8e0b1481348c7845608a416893b0916b08ac11493d51e6d1e46239827900fe19646948c03027e08a41158cd312be232413c83b512aa0c6c11484f5134234f232cc68f045608a415e88e307220b9c17488cb11e2231c45a87911f6a3cdc32c8fc688e709e41da807f0ba225e44a3847312d20d8c8ad82bd05ce22d24b4c07f045208ac76d8ec50b1a15ec71f8507058e19bc77049478ba201fc13c8229045625e42c6857b1f8a40944a38e3f0a0e0b1c3379048928f0ed41b1915b057a0b9c46344738ba2251c056807f04f20c6c1da899f052e1f843d891d3137e11e4239494784f20c6c2e883b5133e0a5c3f287a700fe08a413684111f810a5e44083ad13be083414b88be8cb303ac312859b022219648ca48b5845608a47628edb1d5a22d477048c7845608a47e290251eb2412445ac0eb083a18949c14893858a3d2a239c47304f20ed40568277120601fc2bd80210b1208a4009843107be224c2218449207111ce13c83b5015a09dc14c807f0af608a400984730e360f7c449844904d2390a449c279076a0c6c05688af0166224a13cc229116a09e23c8c59f006e253c90a839307220e2c1bf879d0f3225ec478896b12d21d648c492470fc21f4c9388791019e0a5c9a585ed12ed1e460568277114e0a64051874d8c26463213dc7550eb2453c3ce827a8b1722941c588aa84f3006c009808304f109ee038829d242909e61148e2680ff09e403f80ad04ee0e2c14c80e1015a08a4713823b12de0d34463427980fe02b411d82290f22389c2c58df9063609ec13c839307220dfc14b874d1c7e0d5c4b58981114d1d3618d80ad074208ac114898719a60d343a68993119e268c4cf8947127a156c0a189ff0e3a51823a6c0ad26020eb43f4876513661d3446089890fd926ce056889d135b01dc3f6474d8e42142445b874d117d261e465896b12f6229c390850891c708ac114834d0f111e4600d8013052e020a03fc01b0b0608a411588e319a601fc1da831b1c8202b413b829913660fec38d80250af600842c4801308f611dc1ef84311c96261c3c889ad09ea3a224d9c71b015a15ec01085890452004c12d8e4b1bf211ec23b827907be10c4449898784be3b42449c8af130e224c4d94e419c82238c114822b029e0c64383821b074e004c2b180e101be06240e893949c83086c14b88e300fe0ed405682770b1a15ec1b186830e5e11e430894fb0ac61a843728670826f04dc1cb48e3815a08ec4718975852e25be2e7897691c7005403f83b5015a08ec4b5894f06ba34a418d82770b1a15ec2c485830026229c14c820d075a1fa43c2876512ea0e544bd847b12de48dc2a589c912e20f7c93988e292eb25ac453820d129e23c4720896f12e246844ba896d10960e5a720c0ad014649d203fc0ad047601fc4a78e41114e3b3c198896b071a0a541bd838f11e2))) (q (q (ReplayFast.packedGroup 6 0x743c48930803b06ec05682770532230c037838f071a24bc499801d0e3e08143c78926837701bc0dd831d12320dec48b421f8d021a920ddc06f12290146037805106360c8c19d822b04521e1a028c0ad04ee3f340378051045606ec10f86490c9609bc765821f0c9619247f6822b1fa20b244d782291f6e01440dd806f0036116c8a18fe5053e214c8a7913700e20a7404f84631fc50a7e2ed857b0be610dc22483db1fc109be16390651dca0004a83940a843f014405682770456419c7f782c51efa0a6403782bd045600941148013071a04cc8f6837b122a0a7448b41bb8456412c7e482c720a906760cc894280a3006c23b8050822f01a40c6410d8bda527a06cc5350ee501460288095815a09dc04a4051857a2722010c2050a7a4a5200dc02100360e3400ec06f11d1006e056801b0bf2007402888b11152157405c80d911821c7c086871f015a17e41d5858b022e21b40ce88a7053a4bac3ec87b50ffa22820cec22b0452334c4518351116e227445f84f70cee0cec9d94117845608a43e9930525d60a744538cd306a222dc33b88be821b065c05680b90aba08ac114896711560ecc3f487e11ace1ec4982813f04fe19d417c8319114d03660cb8891036602b4115821f0d9e0e3c1c98967115622944a6872518020ecc4a585930fd21f843c288150f6206eca11927f249609f42ee85af25120f6401b82a11e710146056801b0c2609dc0288095871e0a62028c01b003a00841c5820500de245c4888933032e1ad438f91e3124d008600d80ad0c26252200ec1b30036008404a837b070e014400e89a30e4a4cac3f487851322273a04ac38711810086010809506fe229204ac0210d9e06cc028c37b06fe22cc4ab402180361c7c4b68365015a17e41d0837b12ce008445888bb1156157405c81990d6614d43a183b3102217a43f487e10fbe20543d888492386492c13e85b500a100864b680210a6a265c64889ba80431c7c4b683650042265c49e81991281014631389aa804302b4059871f0bf2087c21293032656179404e80a10fd21f843c28765102a1ec408687ed233a09fc0258f1f0f5a1d1c1e0923b112d00764b6838713b9006e01080ad04ee006c06688990e3618444de819d003a02b413b838b053100764f088bd120e08142ae80ad0166226c1d0858d004a00842c489630b6e0e8c10e873506f6261435a819700a2028c4d8809513b606c436682010e3204fc33a81eb003a1f6c38e92bb13be53ec4bb40958a8e479a028c197040a157405680b30742087c06c92910eba1d7c3d887d3101e1dfc13e91d325d649fc5fe81bb04de014414f85350a7a045c39f87ff012916de4b189e1117a241c10280ad0bfa157444d83a1072e266c4b68721121e276c60287e90fc21f8c3598535013a02843c287df102a1ec442e88490db21b6c0869119247a492c8e985b70c421efa0cec72b0e3622641c9838f12c6266c45792530aa206744d848af917a02b44708333090e1fa43b280750fd91c6e44c88af00de0e4c4a6838711861c6c4748925122e08142ae8197118a028c23d8920918b02b405983a1252204fc49488c5118f08640c448af915e230e03788a0915f226446188af06fe02b41d0822b045201bc46488c7122e23a4492820d0e42243c0cb86b50aba17f43f487e11ace212409f867512762412461c38b115f22bc0378910916702b42fe855d11de08144b283a1072e25541b2896d0e42491c4b087e90fc21f8c35985350e861f7c40a87b11092217436c859b247a492c13e85b50c4226aa457c58d0af619c4115801b0af6160c009894d08f60f7c1fc88b8913315ec010858900260e541c8838d1392226421888c3115e22941ef88b303a221e2459c22b05ee0f4445948c3871a230c464c06f1231230e1ca88c3118f01bc49948c3815a1c84602932b0fd21f8c40a885d118601bc49248c3870a02b493f806f122e2484221844117e1226605680c708f6238445e89e112c6266c0598721066601d4976454f8a9e069444c48b580ca4ce244fc0a310a9226610881d2912b51c495d40c9819200a23c7c6b511b91dce0cc91c327a24f4a36ec4e3256a1a1415b46d383e2015c8b646bb86e60e5a32cc71f0bda4b1232ac1630b864f5a322c7130e121a8a0b8c22102e1009e05a814300ea13640134641808a4c2a06ec5bb1851005600a80dc835b00540d6460b802a4a5a2ffc01529b917ee00a924c8beb005430545ef802a52022e6c01528d902ee00a80ba8b1f00549334473802a3c821b4c01525550a8e00a85fe852f00548c7427b802a1aea13cc015226509c600a9130805300540144145802a163a08ed3d3023749a436e407f8ad6022a037c07f04f20c6c1da847305e201bc1748d2906ba1a7434f811b104e2f3c056858d045600942bd822900261b3c1c386e30dda4d3438c8f571eb23cdc7a68ead1e9617d422585db04f600dc91c934b053a45bc4be411b85d2046c08e8827070e254c08c8982823b209c1c3839511e5046e114869f0d3a0ba418d8bcf015a08ac08e8145104e1b3c1ca86e311de23fc38c829d023617d476d90251f6a000480e916f2581051647a8395104d04761b281b311c60e5a037c47305e209e41da831b00fe08ac114806f06ba0d8415e839305ce057c0a28fc7204e3b848248d71203e3d6c01d921501d6167c2ed87950f3a) (ReplayFast.packedGroup 6 0x2d3c0988bdc920b12bc48290da93d70d0456d49e7885a10bc2be89e5802e457a31ecb9f16f20d0454341a78c7a069c8b149e39e12443a4f0c71d2a5d17ee9e685fa93bf0cec62549dd866a0ccc56749db973e529c5bc49cf9aca2a1a4e5c0f3250e46424e4caab064a2a8a4dfc33d064a2a920d5c01f03563f5a4decb15065a2bfa4ddce69089239d2093c12703151b6e22086da92b73b4c221900691ff3cfc436416b97ba2fac0b58be48d8b0a8c36245058886141221dc8ff1c0610ec70448ff889210f474a48b9a3be23fc8f9873e84570e441ae40258b1a08ac01288272392008c45c895a936b1a046d849b386e20ad24d8c099085d26be88b915e82630cc419f8506825304a409880289343268472349ab828605d426c877093471c8c1d7499f825e049c014499b8fb24edc8f647bd8f7a216a4cbcfe904d239c24caceff089642f24c9c23904a626465e791cc93174dec4c549158d0646cc4e986e30cc60a8c48a498f81ba24d24c5d3bd25ce0fd22f5c3c30bd5262634195270d4101460288cd28ae312bc2b84987a4f608ba487c23b23a50abe157890e930b1c8ca3e4983a0a606e47ae4981807a3aaa4bdc4d312f60cc419c8ab292f725ec283497fa052097c7f0497d84c2099c7dc497b86860cfc54b497999123b2a4bbc3a504011c6e894871a92eb2ba456c832915b5027e12f809e92e33ef4719496f8ae615fc334415d861605724b6c343067a2c524b5c271005203d40c549698e5a1a8438a872d0d42543c3868c3292cf170c1fa937b25cd259666985c32569258e53d8a81066a2a324b0c26b1c6d17262e48ea092bf094c128857326191c6e38d8507067e33624abc57507ad2556340815c9187230c8f5495380ea27e24a7c10f0a0d23c626d87188d8b178c0a2437786ee1b14478494d919a3eba4a4c70d1291252e2ff86a086e70dcc28b8f669293178c461494781fa1ffa4a1c6cb277d25068be8690927b53bc8e4493ba7d229dc56649398d2a3cba49ac8b507f524ce00f80cc9263445c12846eb8dca1baa494c70d06e20c52493c2af06ed249602f825692433fbc7e882c91e752426484840f293524662bf91c8922f3a8420790de90671a0c1a68832922b1c9ca7d490f869647aa485d1cd04ad242678084091bfd241e1848718803b1ce400e4905898a1cfa47fc73f0992477a14fc533053d0bde17b840b10db37644368fdb202923f620584051e0123d620584051fe123cea288e0491e31b240a248efa5ba3fca474cf89081e388a472d4ef07d91bae375871891c31a4c77c48dda4d63e6a46cceb51d8210ec75c48d79dfe3acc2638efa919f132426390dc919b12fc26084bb21c9232606e83f8918b231420784011c31231670b84091efd230e3458687028923062f08718917f1a7434f8718917b3fdc2009000917738dc2078ff6916f10442028e00916749f433944e183e207ec363818680cb019427046a38bfe1a8a458d4371e0d22be2e092a6915742fc85d84c71ef522a65288a4d0c8e294a453c18502fa0802452c60b0401228e45188a513d604644f348a5822204544fe48a393e228cc0878a0491433cc49a5410783ee07ec083489d8e4e09ee13d86ee913709c48c548998f3a225e01a876d0eb24e8a41ad0af03723bda385c5a3007620d2352c7150e161a920e0c5d90381224604c809722cd211e9a590410ea91ffe93e82b68ed314742f084348c93201c5f4457181da06e401a83eb0ed2048a282c0910c91001e2cd85d90786141431188470ae21ffc428800690db376416882c5211521267658feb03723cea408c2c50596418a270c4e12549201e192823b13151f760f892568fb30e9c0a782008d8f049c09789cc884f109c363951d08dd1f5e39585490ac51efea43818e8f0f136c28785110e3222d49a3477d8e5615442b147038a761c0a3b9c21902a2062a2d2c5a527b91d164e682888e870b249d04139803e04e239fc73f0e863e942618f828e8712ac2568f8a8e7f51dc7d7471ba2522d2c283832916991c0e38e94028e03081ca6f89908dbb083c9b4818a8db73a4c73d84471c051b6699f84512465199e45a83f88cc31cbca86465b806e00d479d41b581d206d409142d581c20b52325c23b1a69192690a8037266d16e62dc87928c4f0ed41b045e98c463f722f2c57f0cdd16de22b83fc8b6b03e478c458b801a498a2c4c04102750fae8a8881907d504ce02081328a170ddc1cb44f7806e279216ac183010d001ea7e800705a910962d182c70cb50f6e2e585cf15d10f1e19f935884b708e412d436b8efa30fc555833b17b90d461e3924b102a1f2a17ec35311ed0be618b831906960ae2150d14d07ae00343a2429f833210542268807101e20c422f86fb0a15009e10480268453154c97741c38c1e0ea449a41558ca214ec36c40ad8e4214f405181c2812b199c330814480a34ef495a401d8dba0554272401b80de228400e891106fe245c1c888e9072624cc1c58919248e1fa43c28021124211c400d401d803a11dc00d401d815a09dc03788c3003a014448a8299012a24bc1bd838d126617e448b88e90e3e1ad414e8197040a08a2137c2d11ec108a605680b307420dac3eb87db0fb21f743e387b510e208a40f2870105f908a649c870283771afc9e0405180a201bc056827712620d4414c401d80a201bc11582290636)) (q (ReplayFast.packedGroup 6 0x43f45d7497392e614ec29c8b9092e72bac29b8adc8947128c4b94b3b8a6e14e42958b3a89573e0414c44a3894612ac2618f668957128c25590e09f67347c8b0835c92e7438c4b990e5094a441a339c673056e052c0c44fa5a752251c0c442639c7a098c7e34fa18146035a7cdc0a304953e161ab91d68203040415b4f81954244ac83f4f67895a4352625c26b1bed307619f8a78918715cc2be857f1d62230a4edd1a51d06112c6ff49bda772103c20490c886530fdc426432386460ca419a831d18390c8e1948c0d0646312a4bac9bd12e90f1e1e389da83ff07dc0ff898e960b2b6c0518a12937b26f419f832516092f4e5c88add0a762e1a194c50717c20ca45e9466784324562014c8b50402199c062802889c313841444c0181f24c3a567c6810d512a6e5678aad066a2a6a55fc3f507ee236e2be9390916322c4208840b1bfd213646d840f10992a566008a9494ff13ec27c8abe930b261453f4b678cfe2d9a7acc46704013c8e33f8f22984301d45404ac58bb61e82554c4491d011cee224873a954f387c2648ea2937726ec6fe48db91b639a239dc0390e7523767ac88dd088e112485d48dd9dfa111477d432f91ba2aa419749bf937e0a3c55393bd02b208e45e79469235e3c8410c87d912612abe73482691fc12a9e3968d93237a53ec4c949bf852a3084396931b237a1aa43408f61137e389c23d8477246e30cc744818d03a21cb435486811b2646f4a7d847f0cae3cc448484ed14362e24549c0a315c526fe7b08c210e5a1aa43408d93237a53ec98d8295051e11fc4df847718663a2427d8a8909da27cc5498aaf154e19245624c21852a3d847b3939f235e3c8410c84770fb2063c9bd8e8918a630844ed8f7d89f252f2610c3c7064a0cfc2768c209ecf0a54147886b01de3d9ca344f619ec215ba7b3c4771c113d8620584111cd13d6684e909b08963bc27abc28f22bd11d623a94d88f43167c3d091788c7b39dc1688e14868718f4a5a8aad0686312a7a6d4ef093130067a6833d18013d364f6833f13ed29f653e82cd058638aa53ece67057e38f246eca7d065d019e03385fa86570cac46e93169e9711f49084f45a422063276cc69321551a5e34b8ed88f9f169c9a291e686930d243e782349e7f26444d744df89be0fb2704c5c31c113cde07e82b69e6b01149ca4f3196c62de418e8b529cf3104473c4f2f801a00649b74f238e1a19f43624f2183e246c2507ca0f143d3c6e6fe82691d9538269eb83f526f616fc18b4aa18c1e2a825b3c68107f5265e1e888cc92c3265c13389608f471e8c71b4aa181960a2254ac9e9143e0d04509465d801a542a32bc2ed0d4d159632e85650cad23864708efe94fb2a54546832314f92a5619d8b6691bb2374704432b95420cac54b832515290cae19e832b17a13c6634891612256138c27285c100c505660778251277a094c0ac91dc9e2f2a342e58a8a9e2339cc36a8e749e1f03f415c4aa989a60ce45544f0981d603b484142978d060a5a366c69f29ce1b32756d2f31d5925364a688cc852f11cc14b4f05a6d20c624a4c94907f53c0e8068f45096a4052304c57d239e182214bcec1052d3ba608c811514e11b3636688be9bf321748dd47ab9ac21eac9ce4b4b9ffa3fdc2538ff49293468c06e4527835a149a0a9c3a701fa054a482c713129119ae2b9866a865f141c6fc850716960cbc53d48b9857250a498740fd81fa4f6a39fc8b90e7e131c48248bd91ea22f2773c72f0e5619b247bc72f11ed2a2627d84ed15113b861b1835b1db71cbc769c6830d41382653e831d150137e61a18e0898b7316c6fc4de59bb2513246ec3371bc9236646c88dd088611247c04ec1849e1712749ce931d813b462ef842c9d9f1b8c3384ec195320cf45ee4977a07e18cc080c10101fa25dc15a48898a0e17444444eb98bbe10ca554c31f15512d9e269832116cd3ab6897839695430cdc198831f15413aae2fa888a9d2b2f8454d833d16a53a4e19b833115552306a1494e68bbf177c4604e5b9b46341a6f0c10f02e525ee286849a92c725ec4b18de11c8f0d04a124de19bc22e02720c6e3139d38fe37089ce9c3353ec4854e1386620cdc5564e09865a2a52701c2d126513766202840b2125352e01f8dd898b717446a58c5a9bf3352c5bf46fb8df649b26b7c4631ade4e926b2c72f0d411a2e8e4802289d71a2c51b423da2fa333c275416582ca2a2c6b28b7e82cb08f40b24981807226026ecc03700763ad24e7c70d0e0a1a82255c4ab220926fe4e789bf181a0cac55646ab8d5652921edc3db167a17445734d6586822eb26a5c5cf0b962e0269ed16119b351640284c898022474262fc72105dd0be60a782f8925707c4495413d8e3a04f2467c4c1119d251e0fe8946836b00d40da46598a6219624d9c03918bd181e31d89b2884f181c21342df8c660b7a22ac50d08aa15d4219801f0aee127a4c8c23913210f9610283e48d730f0c35c413d865e04f22c0c4fd0b0130a629790708207040c8e34c038746384a534c20f14d130061a18a48929b12dc4a648cd980223346a54c01a1ba43842638f84939327247b784a9212d2a967a882c520411b1623f801b0d890f1e1e38c0d065a312a551c34b15f9253625e894c9393129425f8f748d571aac4e44a7792860e5a502ca0514ee0cd40988b8e94ef2dd419c8c3e940b) (q (ReplayFast.packedGroup 6 0x384012807d1aae15ec05d8013004a04ac03e8d570af6484422882150b9a063a05dc0130256049405d865680fb004c012812d042a13ac05f80df0f9201f40c7916d07f6019445c85e4817f13ac0098025024a04ac09680bf0f920a4c4659121114102fe23f80bf01823c8405d857b0b1a1844413866f1c8222fa275c013004a04ac10a899709d6063c8b6906689d7004c2758024932f004c012812d01be1f2489086a70526228638d884c8f93004c32bc215014f05ec90440258026031c32b821503122d6c97c8025051a2282012c21525f2062423c937b16b6004c534854b28f6195c39787c9031a547c01280a70d3a3b440238fd0814f08540c4814b2a3e5034347888b0ffe085497c818926f60a34053465780260e4410a8189031a0ed48f745ab9e122f6a275c17b042a037c904423f847e3ed45a541278296049a121c9c904850d4618884eb23d50ca62cf92352815004e0708013196e3d2c7ac801381c2004c194847d08f208548b6818f26f601f40a7847f051a0944713818d025e453432b85ab1efa3a22194c47d042a004c146829308fe11e48b6818f031a3c8479a814f02960ca4353872f06a248da45ccdb112a1004e07082931172004c17391b48027085400988b901be4524174847d08f245341eb83fd054215dc1f687689183110c74748b98026085445c81f71e6a46d245cc013042a0a3406f914904021f641ae88a18296085423f847d08f21cbca93914d07fa4dec83687699c021aee74c840921d508fe81d8b4a82074bf40819298834f1caca2440fd81ba0fea037d07707b60464444401381c2004c1738013042a011c0c492f908fe037c1ab839305d2419c23e806f08ca03f4a3d850d05ea265c83b40fd88fe008c83b406f80de26747454013852611e423e80fd225a05ec10a828d08fe2284a0680df01ea4e54100800f002600ac0d383f70ed208fc8af88af291a15fc2f287490d7621e425190728d771bac35d423f88f211f46c5847f019e22e411f90068ed31da473d89b120c21f5c75648b990f2157c9b985a9120a0c647eb88b8914311e423e80fd02f60854146847f06ba48dc39780df01ea4e541008351002641841b985a91116178c7f8423f9afa219472585db11424a241b2823e81fb11fc10a8b5b051a4be423c818902960a4c0a7835d0e5e41b407e814d07ee48dc23e868f014e0d4637688c120c6155a053c02306a223142018e8b116226f4053800086a331845c38bed177e305463694eb06a114762538e7c834f45840d3805088cb05ec79b443b887637fa04cc465013214746094329a25a1c6c194507da28e0cc418f8c0c9a370fdc68d83f4a0f30244a7e5077a93216aa5b0cb43170a2d849c78b88a0e731c42e58c72a0e30264218451d8a3a10ca837d0fb227e4e72836c3ed285224f22f2c5730bc93cde02385cc920f0a0c48340fd81fa3cda833c14d14ba0fec2c185cca0cb0b14000499b869e47b457e863713353cde79b94290ffd418e1cb82b712851a5e26a8ef50f8a1a5c76b50618a2a26c2803d0071d1138be2088e2ea0371a441448aa1289504de97981369d0f1a64a1946538b2a194a718c5990b2a164c80d47a38f4610442028e308ca71a4c3294e01880a104474383e91c01401e5c784f317113eb60a781888da3405c7d682c52119185630a86d09cf7146c2174e359c7221942258e4a9bff3a0c73d84431bfd007695a801c8fff401c3ff498d931a38d282dc0a314d941661df83c12181412e9808a6ea09328dc4619306a08f0e341c88362a04312947a140d5841203527a9d0210a0d386e7a9825d1c35410e0f881fb0d8e062a083c289020e1d12760c08f0122416a003c43f000d18363068ec0804f13d40134acf8e5e2b3a3b4c0990ed124be00d847f125d26ae27a89aa800f12b400348ef863623ba799c68523a93c9e75f8f33096a3c9a139c08f265a46fc139503b897a525281cd4590932127c669828125b53f4e30780cb1fa50c4e18983110e0e517278acf150812381a76cced9214940ce85e86932169409619f832d1475408657a834114d9407e07e82b29c8b010c1f48e3504be3912747c04312e23a3c13483e8a033227c3f4499980b626622ded12b20fe16f2641c52f190540567d3910d096a4402807c36f072d165e0e581c500b106462cc85970321402618283710e31401e1d282b2a00b01749a3500381661b7a03dc03100f5400616888c49cbb100472e46bb8ac2157c0e782010d761c624c5ccd313153ff63638b5a89633a8c2588e989fef2b540518b4294ef29dc2ab4ff395d2028c50f4933a25a4e54499813a8a1f53bc2874ff18e5e252a019c033007a38327f1c8c10cdd3f6e88b830728013f6617380889faf07d41b7831894eb13fc2798a7493e713fc27989f29fab0c0c1828fd386ea304c10044f78ace13da13ac795229e09d2721c25f1c853936134825f1c99383e12f8e0e8b7b4ef412885bd00be11ba064c0c501913f462e681888cf319e49ba4fc9a89212027acc0550816000a46ad1e11eb107fe46a81ff131e1444a3d4fc191e206227dad00d09624052787c0a310c923c60e681c7040104e600781388a1f475428788f11f693a3e747825d208507562d881d486eb08041ba8f0e84f309e418c4fbf8d7e41ba7dec2b326460ad407e846d28513ee65c98c9114313ed6a7787489ecf) (ReplayFast.packedGroup 6 0x255c218416982d20bea459c9d1116507062cf81c089131674244499b842e266a1bac71106e93cc600993fe9d5b1cac79841d98e263ab202fc05f03b10fc634483f091830f3c4604f35818a534274ec3c320b10a5e1d3829691ab0e9c81c48c388a62352258ce9d09610dd631d83748b07160c4614f318d7e515a794c045226927b61018205040e27b2793cf271e62107c2578f289e6312b42638eba9e4b12b470e4c879e8e321c7a484af2021321e25684c71e8520ce465949310661aaa0dac4e709ca16fc1fc40e981d24dac0da4c4198821c943908c86988330f438f8c40933f267c8f24ec3934e4052712d1bd1b26178a20fcfab083e102c7c54cf188c64e9220fcec319e2389420f8f9d1e131144954441f9e923ec4784940b0f3246243ce87590f2a454401b8599083d3c266788e2501c23c920e0c4430122502c78481c09e4b33c47128f4904be26647ad4f098bb2110c69d853506513c0e2cc880522a21e7c4298f411ddf173c8c84cf19f623b0c7a48593005a09a411b87950f3a1e648a88759231210246788f949d8f10dc8a64da9857a0d8a678c2271f3a107e22185d9009e024469d8329083e115c29a8fae9857110c7cc4c118d222a84608901a982715cc8af49eb93d62ba25b4c733243d2d5e5ab8beb072a2bd25abc39307220e2c58b4b5589f6509a585c01d09392bfe00980c709012bb66378c2b182a2a7c6364a7b802654924bfcc131b51183e4a891ce8b43183c2d0497d98260b2c15f8f63094a3da2436c41110d9252e294893f174d246e221919101224cba488c01300360da42f7482792fa25fa378ce77058e3962339d27d19e1193e0d6849e8847176c211918c8c97192c9fd8ad68c97043ca1745ab8a6e2da2242caff1616192c576405580aa2d3c5a983d1169e0e545ae8b530a6e083c0d986f10a962d5c24295270cda16ac86a8631093116ae2418826890b2d3c24290e107fa246a242cb5716a6057c488864f27ee1cbc4a58d1f16aa121486a921107ae4aa4781906b1f3e1a9c2bb86730b55252e24c85850aee252a24cc013093e12648ea808325f1246e870910507ae11544f146f1872a4bbc33693f72219015602a8ec70a0d01561ca80550e5a2d4c27d84ed08ee1f2453d86f116a901565a78b5307a213ec276872f0426487c3e48a7b16aa2d2c0098d1f079a270c02a848108d6246a763c4f916a51846386870713221842756c707060a1ffa5edc62320b914be0a182030a5e2f6c088922e9d4746f46c98e189d2707c40fd818a8bcb17941fc4e6780b6210e02191808e9b11f4a9345a581c2433a067cfdf1086409c12f8ead20ea033c733840d2115033e0708ea30f3a1fd47ef8ead20ea033c21b85a5211612fc74993ad1ed9033e7ef90910b3e1d340678eef000245a4826474d9d5a41d43a6907b07fe422a3a6cea30f2a45447778fdf1d5a41d401f879d0eb21e648c490910b3e013c840800108c641343a684809d5b3bbc7638ead2552399a763d09100023f7c2cf8ea30f3246243ca915108a2115c840908f0122455c69d853529f93ab67ef8ea30f2a454401b879d0eb21e648c490910b3e013c840822727353a8e7ef8eef28164242421cfdf1d5a399c751904d04ee08dc3ca914f10864204207840920ea089c83d4ead9d460a348458999081641d2751d3bd20f610148454e93880a41ea747ce8d1d0a102c7514e8d881e10448704a9b9d72007c28948f988fe31c2125c24b11f1277e9eb93bd02c5277654d8e8d13ba277a746c50706822f82740d07d1e6139ee7ed89309cbf01d450a4c778ab6156463b4dff8bfa204a6b4c45124210e261c486ee9a7700dc6b49280903f4cb494390fa85570aac40f45fb819234ec2fd44df89be08026d8cfc3296d2ece34c8bb29b373b4c1ad4d83874e4c4c1af4d3b8e26397c2374cf19faa040265bc5770ae63b1a609cc13097e4082609cff509523cf22f4c3c50bd12f6e0cc921a92ab53ec4aa4b4ba62a198259cc5630e661202597d33d14d11bc633086811a3e2b3c62c86310de1272624290d4937b48dc37686a6933b050c27a949c86db1fac1b6410d8bee04324cbc20900ea13fc39183411317536c97644d9816a45d426c875c930316c400348cb9d262dd45418333169d23066a5898086ab0d5492348b9a132179c7f44445888a4442450d125213642bc25290b4888b11149fe90de904f121468f8b54888b111c2228f2c86cf4b6c1b347c98a96487a36dc2e12275020e008801901051a6e2d7943a87e30fc4274465789ea2ce2308c30904a5172636d8e808b1f10142088e8c8acb1b542b2937722ad02ee23e80ba81c710ec1348ed681770a34009862705b6014405d828d0026189c16d847909d6004ca3440bb851a004c31382db057a038c06f8013019e11e4275914d07ae0ff4006800f0ae615d42bb915f0862334c56483ed017617222c6c8651182392a2bdc5cf196913ae9de898a84b31c64184825887f731cc27f8ab8842b14c46568b2e81831be434d40bfa00226f205dcf25201a14148794025a182110c8634013804a004c05d8d5d1eb1004e01283a5074e004c05d812d256e0e8c05f81830d4a1c6c6788d831b36141c1638d3a817f004c05d812d004a0e9c1d1932726261c6c6cd8595004a2f3c666815f019e521469d40bb804a07f410a80e1031101f62c7818a804b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x348e2a8872b072a0e4c92980889a2f2e747dc8b789a274f8c6704d0b99222d424bccd0b12f1343e1338d0e9a17099c6854d059a0a099c68584491a1f09847e24d0b84c23b12682c1bd089225e254dc8d3083d000e0018a9a9263000c49840bb800602ea453c003114d244600189109123000c44845978006165a26fc00309bd34060018e7a99fb000c75140fd800603f2339c0030ce50d9e001836684b3000c12c4cf980063f8a053c003014d33d60018fc0920f000c4834cf38006407a676c003201126be00189ae99d3000c7e941ff800607fa287c0030a1d23c600188f09267000c4994ce580063ef2461c003118530060018c0099c3000c7a64029800600a266ec0031e7d252600189488d9b000c366493d800624f2666c0031d71073e00181ce87db000c1f645df8006177a665c0031da133260018e18931f000c4c7496b800625aa375c0030dd524d600189349193000c464490b8006242a45fc003117d1e1e00187869987000c88b48b5800622d206ec00301b932fe00193228a27000c2894cbb800633e2619c0032505300e00193f897b7000ca3d4bcf80064c3a55cc00329cd2a8e0018c329533000c91049ff80064e524e8c0032291255e0019206817b000c05e4903800649f2472c00325b50da60018368914b000c8f8405980060162394c0030e5103d600180f48e33000c38c4201800608023d2c28329551de600188e483f313140fc4715800650a4a774711857e0b2c7b184011ec91a96166841e8c570824930461f808244ea2eec35311ed001610580048b7349dc3dd8b408adb524c55194a08a4b2aac0398b7489cf12042b1855301110eee1dd818106c507562cc81d4884308141038aab002629021ecc003041e22921d4c2190f490e960d983a515723ba454c43a5821e04445f643a386ca3c7a15dc0430b49097625e84bf083d08d600186cd0cd907f67dd879483f3130c20f41f3808a3f2a091c2090ef24b2a004cbb31b0a3fa2001cf590006002411a8003024607f40fc81f3030e4b6415d8ccc8247048c7ac4235a62a1a92117c695083d048e09192a883f33d64908812387520e8c48140078f36213c5ed40039eb2000c8c180071a724c946aa8ced1eb2357466192031a2e4d7c2d38bcf04461c440fc8593262a10246a082272272350c2928011078602442ec8da3255a18ac6a34007800e000c8c18f591aba4c94a93938d26c632fc6658cbb086e166416282350f3a1d646648f591aba32fc1d283a3265a06cc0dc8cdd0dda0ba41cb40078006460c7ac93151eb2549c5e7825d1aba001c6af83d91a61001e7ac9527046e1e743ac84370062001c6c68cf503724cb46b94007846e1e5440c8f592a4e001c2288f590b4e342c89c80110e2207e468085251b4634142578ea6800f03ac16282370f3a1db42cc8f590b4e44e4008952700622f3c025871103f21ae46af8dcd0a4a06e46d18123095e371a001c22f000e10842738ce50b4a000c2028dc289cf37c468984e7179e097c11b879923121e743ac879522a200c42cc8f590382013c22b8dee89cf3d646ea82270812370a210c0070b322f3c2d8825f0842475c009932726ce000c15e86130d264d42210cbcf000e097c11782bb1976108465f870b0f3246246708cc91eb236748778cdc884300dc5e7825f13a2332c6b5879923123d641188ce119ba367466443d99a5a33a21d3c56d11bd0aee2088002800f33b46ac8595179e16c41178f590446355415d8d4f08961b541d384511a860f0c2ec80071a8e4d0469c862507b10e9e8a68f58857743bc7ac422f845e35541178f59008a010c015938d1eb22f3c1118d0f19c234c46f8804b0e161e542048dbf044e37441e180910e6e03ac0768d912682377a117c22f0c263d6402280430056004400783a5074e11ec23b84e70b3e4e3488d87950f3a1e648a88759231210842ed918d0b720aec7ad861f0bba3da4674461f92ae3d622eec0eb271a167c88d8799231246343ca8f590bba0a8467e45dd979e0f040298409208232ea2dcc00f001a2f3c111857f0c3e16141fc85b9086233f2273ccc31eb210241508d4088434e342cf911b0f3246243ce87590f2a45447ac8cf31992013c6bd8409044e35e2117c22f08fa4d9a117cd83057a3d2c1d283a700223d641eb85770576011402181fd0e2a000c9898c03159213a427382a12726127c22d8503045e32ec6898ce91ada33d2117cf59008a010c0158bcf044610841178cc31a2e35546a1804b26be27fa210c3a5074e00447ac83d70aee0aec2c8804500561e6c42784211a4636246b08dd488431e648c4879d0eb21e548a88091009e10842ee8d809b073d64022804303fa07cc1d181891b0534b669681c11a45357e2288f5893ff0f0c0488d5e93db27b44ff904a99fb36d46df844319f93da60278d229eb733d40008d909e97004c9b34ec99d923d3a7a4c72528553d1e17093b69d8701dc03c89ee9aeb11fc0098a8a9adb03ac6b645658b3615924d3cec3134e131c2579104919f2334467894d098a443228dc19f0a3635d488f4a9b8a1a114ca358a9a9adf114c070916b1add1ff6041849e8b730f042dc43a187424cd43fe4931860e24c213fc5f904fd3d0e0cb816d0896511a79bd1d92365221e00c80112301115622a93448ff3167c99088228acf1e543cd87f9109e0fbc2b3888692af) (ReplayFast.packedGroup 6 0x2132138c12b0026006c09280c908de083c431851b1e6a09c410040618a960a741c280608457102c2028e7880c307442a58395018e004c0c68061090208ac9c0818d2a3e08d6078861b046908ae10780c70a96139434291b50456195c46280232a622d6c0c6839112123a3c0a7831b09ca057c67983d51d16112400094bf059246ac47a422ba29a0f5ca938573126a3802030c5a100c20eaca98814f045606322d0c4772a62053c8da818d0a960e54107872f14f616849d791a312ad1a160e8820f0a96139406391b50d0a3a2432bd531029a157c2a58395070a2522030c54b018e083c03081d12a6646d427286570d0b0f5c1fe8573126a1aea32bc3950a9601840e895332a6205342af838512923a22030c061076a195a32dc8b507ed195e0e8818c89cb218c5ad8bda853b083c34284e480c3152c030829d02a213a494c8f332a650a7632d831b0722152c1ca820f0026314c1c285dd0d7a07ec5ed8cf30cae1b042768c55148a313c6078b7b184e194403b829d112a12a473046c1988a311c6128a9f18191af60e8953080c3152c1ca820f0d7a314c3978385129201740a6806119e91af61c8865b1f66152c34283911386004c041855f0a251a160a880130036083ca988cf5024a04ac0e38061019200a40da857f23a913960a884e509d21a1424c465b8722196a351cd05104d196e2a5857118a60e141ca872f041e07440c5814d1292052c063818d2552177415986571bb2196638888bc8caf2f8c2768be08b2330e42768c3a8ae3152c009801b041e05448b68773025a04940958c030da603240da91d50afe1a14a0a454d8a9a2a442b8859117760cf45a245f783c618aa2b8c5f71776195c2718a29016a153454882090ae201d431589ab0ec21d745e28775101e196423d8bc9252648ec96583e1027e327232cc4e308b60a542404657978611dc5e485cf168917de2718a290a9a2a441048571075a1fa43f1876510ba1cbc03a917501ae2f0c2388bbf01462bcc1ca87c908ee2f345e38659179115362b884e31452153418d8359177608341d684e3145215c42a68b4506b22eec3f4876517d22f0c2e785f68a9b2d142a68bbb0cae2f3439084e3145208345a285710cb61a0c5db832507620a643f4876517d211dc5e1465b89c615c424882988caf26f42b8c5710b232d142a6c2950a9915c62c88bcb17761c8c2718a29178602d42b892ed00ee2d12303c15109ca24ac237410382a208642318467020608022c8c5910bef11dc5e445918b962f2a2b8c33f1689138e23f84e3051a15362e78bc889c70a345a244ad8bee2fe21fcc47917250f565768bec866f1c6435f8cca852f330c485425997f63f3c65741bb80f20cdc6f040c38dc61c62036c393037601b4061847d00361cac35484511c4a17fa061c0c3070e06ec03691390022331c006865f109611f400d8551071e1cac34e856308e211440f681ef0a9a368c6838d1b06b60a5c18c86e3291a09621afc59f246a446a0ddc0c300da1cac0dd8ab90cdd0be61fb83f50032331c97341d5880a3bca0ddc551018601b4a04847128f21c4c271872b0ac608646ae847b071e4c9467c8ac9222609dc141915b12c640bc4d08e711fd2012c0ea40c3872601b439591390022030c0dd835e81870e5406182f90112154469689a71c92107a1afc72b276a144a17cc551056b1cac92940c38186212c23d907684f740b476e8f4f205615c481840c38726030a137c92104de107c16280ce84df0b1c13741078b3e041a061c06d08fa006c2a8838f0e56030c89c80110dde470413d86c1179e11ec3be81ef25ce093c14c41718cae29e2083c59b1fdd030e2a8872b0dde1af48ec806d08fa0e541c784370d9e030c08382b500361a8c893850705f221240b88eb31dc63bf401d85cb158905c60b890bb03723dea17cca6d16ae265c4fe4171909248e42ed8982820f01b46ab40c38aa21cac377860700da0e5404483dd10da4eea036c551071e1cac2d391d908f60e4c0368107018605c415ac6a106bd05c61c49076820f15442d383930aee1cac37786c100da0ad4691859124a615441c9872b071e11f421b8d310d9e0e2489388ab02e2235c32d881f020e21220b8d05320aa131c7ae41078bb64a24194923900ee021c9dd40c38b4e1cac2a881bb2382348c377847b072601b42bb86c1056a34c41ea847d00360e3c10c877308a233842e681871332041c14c406d8aa2169c1c9872b0dde348c36091d907aa15dc23e8d3905f21544395847b238247640dd85770aea16442b9838f08fa0a640368cb7049a11c41fc80c327da2f845fa8a3319222fea061c3f927da030c0b880770b9e28d20b8cd131a81030e5a88b4d16b23244506406d88fa0e3c2a8872b08f60a6413b9113238206ec1ca84370d9e0a24550874503e2030ca1f843501ca23540b8884b1226345c6438f271a8212b4325806d037229aa489c8651c9641bc6be4171a0ee444c6438f271a8212b403681b907b501b67608e3922361e743ac80ab01520464036891302e112b620f8d43095a10247c94d4388123e3a6a0ce9b083e3c9471042f9a3ae266404182f89a7315442d383931a4647641ea847d1a7226640424d398e5615441c486ef0d8247641c786670efa07bc18a916308e2195456480491a5a2772698c38f1a52212c1ae4d2d934e405420f84ad1f3d)) (q (ReplayFast.packedGroup 6 0x114468681c71a0508ae0cf807f041e08c468684b91a1107f603f819f008a3444107855903fa10dc22884571a06343420c86d5100a20043cf883d1ffe150c67b81b30db507f6908819e838f10fca88419f80fe33ec2058d0882671074168889880ff083c21c859b038e01fc01c8449238a0f4c13887f3107a106c0998dc91bba114c0b48dda8267071c03f820f0872166c22482710266067c0fe8d251b96166c138840d07fe33546db81cd808216920cfc0390b3611241e987f3107a106c3fb879f0fde453c6a89215057a0b1c6c7916306ca01c46bf4133841e10e40e3807f0072166c22483d30fee1e7c20e87f3107a106c2ac81331aa2114c2868c6e826700e42cd844907a61fdc3cf841d04e2351203fc20f0872071c0e68133033e115c2288dcf083620fc433883d10ae1b546e5807f0ca5067e0cf8133039a071c21c820f045648441de8d2f083620f442b8d9d1a390ef61078439039a04cc0cf822b09060ef41f782d109850ef60e38439041e106c420883d0f3e215c20e8d9d1a6d08ae22a92a919aa1044115419f826607340e38439041e067c6e4848d104620743cf883b0836373c22b92111a4a10746a2419f8266114411392a907fa126c66b41698aba156c6368c6108c6040c37983fa826707346d081c70872083c69f819f089636ac0998da50a1a05a4a2c8d8682d3083c69f81c7006e1e4410786931b4d04ce2258dab006e156424681691046206c3fc8d210f3e20bc15e82c72816361c07c81d11b4e1a4c2ad850102be01e40998cd0833f00dc2cd83bd1b4a123429f8823103a36ac3d7875b0f3e46242299215058e0b346ca83b5033e35dc87d807106aa4cb21dec1fd1b564a8441e88571b3a35da0fec55908a614341ec847718fe173c5c541cd838e083c21c859b0aba176422181e7100a45443cf8853039a0ef469f41cd8aba079c8a88853100a1e7c22185d90b3607340fe83bda2f6502a0fec4571a9a4aa42088cc4839b110c2ae81e7100220f49508851091a37746a8855d03ce20143cf875b088600dc20e921525be34bc15e81b31e51071e21c820f0aba11b40e383d52a2e36ac90884511aa20ef46e741c788da10e410781c7039a07f411880fb091236842868453270e25eca3586390abe30ca244c55d1a7e0ef60f388050f3e166ca8441fd839a08ac260855d1a42115c22a8d192552349466081fd046d08ae2ae8da708ae484422a8d4d1a56372c0fe841c839b157425e81cd08a6372c0f3822b100a173c3cf83bd1a99073625e84c91a5603ec1e7859b0aba157c0e691431b961434a358512839b1574367865103a2155c6a69521242a07f46e541c7839a071c01c84bd1bb611248e241cd88ae48441fe84890982376a0e3cda7094e369202cc041039a071c02c808089cb110c2248da0898715746a892150f2a45440f38dcf08a2089c9548dbd0812337a24dc4091b71122669785b71a4d11b610784390972130c36a859b0aba54546d3921108a2450c6e544398872379a191c0910aba15642209501064510e621c84051b8110e621c8daf08220aec67144398816379a20dc44b25410fbe6a28d5108aa35221ecc55d18c10f5625e951a8647156422095028593156466a8cdf08825462138c43d083645cc6a9421f8e5e087a107c20f1be508ae0f391410911083e6ad820f045636cc2068dea84573454107855d046e1e548a8840903ce37141138dd6841f339c0708ce7041e36cc2058dea841f345401b859f041e375c1138dc5045626646b8422b8b5e15742ad825f00a6446c3fd83ee841f34542ae81e7100a1e7c4cc940b04be35c20ead1b9256608643978787246d067e0cf80cd819a30f20d1c0750c56497c0b7419f8aba04ae23b8c36819b173c5ba40c797b6338423684810c0a1c5c9f8849a818b196c1fa8aa30346468a053c2892a49021610694ce80fb07449774061871a0184042817d00fa073c053800d002645ac06380c525920a62062c01308ee0a3c06640a7841e0184009807d03922a62042c061041e02140fd8057031604ac8c0408580c201f404280c5041e062c2b8819f0fe2053c2a58bdb014e031c009838d070a0e446798aff22d610bc11584911e460754121812d12fe099c02a41d59d020f54024911d03a908ae38d8de4833f083c030807d010a03140c5814f018e004c23b819f001e152c1c682991f021824219419f80fa02148c0806082f310147bf412d848625fc4be82bf10223daa042c0130036003400b814d11e2226a03ec0a700c2031c10780130036158c8f38b69246e2ce43838709033e01f4006801700ba016c44d92fd04e20214096871b11422374839407d80c2031c10780131672067c03e86dd018b004c00d812b02f20f6203ec20f0026006c0fd8057018a01f20cfc20f00c2060c0cf81f703a5067e0308183041e031c0098b39246e2da40538395114e067c1158463223e4bf42ba85850cd21a2c83b422b818e48dc5b480a710f20bd2053c061018e4aa2030c0c7041e0184053822b242254cc8da8b2f053b15cc49a422b818e083c00980611672029c2319237072a0e4433688b11d1e234c21c840b08221722053c061014e29a2092c22b1d11029e03092fd018e083c0098b390ac61c2491b91e7072a006c09681250256484433680c904e2128c14e80a7031d0a760639211025a48dc0a7817b0646) (ReplayFast.packedGroup 6 0x2bbc58094e315b90c9e12d8a710e424bb418d83268913096c538847f140201d4104848d23ce11dc58c91750ec21dd45388489161229c423f8a0100ea23ec00289151601123612d8a7108fe280403a82090e5e152458f8b1b09f611dc58c91750ec220ac71f861b29f61c6458086810af22c72244c4fb16350c9e19388f71601096e2458add0026280423b8b1900ee096c577829116122fa43ae8763101e1f9c244832506622c041238af68913004c500820d016a0ec424486f524322c7212dc47716322b7412d82951611096e2fe8013140201dc324882904b62c02245cb210b9e2b72244c20d016a0bbc8ba86df0dea1d74591880f25160f321e5c1ed079509861308fc688db11b48e58e7d097e3a62236ce171c3e129470e4469842e053c8c9444785b61ffa02ec991275d00e622480390b3a1e743cc87590fea462447688450a7643ea00ac013003605448b691b9031601748b5801480cf005c033443f86ae389404a443d8d06264a21cc0c30cd9106e30d87188833102c2088e428803102c2088e8287ff102c71740fd8e1a1a0407e415982b2389a1fdca7f07f50fce7f48521216d0fc64ad901287df27cc4fb84f514c50fae3cd856b230900c6018947e85f700ec17d43d987d61d5496f42fb8e161e743b6879510320b4424982fb0a6a45921dec2cb0d490e8610c87d885db1ec43e992bd04fd0a1e7c38f8908963ad200cc2e307420ef41ec82ed05c61ba437183870c660ae400c8083050d0f6637486ed28910ef61719161070e458a1d0c38726610d9e7f490b5216e3be40e090a4864729e4537833514d90bb631982e3070e0ae4008926e859326448af4257861e170412b801919750b1e23483f4854711fc00d82a2850f03f4092402980520e82138c0290c2908ae014941c83fb00a43a741f980521e2a0f5c0290f1907a601481ea83cb00a43a540c38dd2030a0f0c28719b9076e661825681bb253446688cf03f23e9a03fc1b507ed01361348e14805301fc06e8029009a076c69584b3091e21443f988771bcd013611581fd009a07840f2856103d203741ff8dda845707840f2820f8ac2114c2af846320c20aa41de41fd83b636ea0f4c4530a1a105c1b341e5805203740f2840b1a55079621c80dd00fe07940dc840b1bc507960f280dd00fe21dc3f9883d089215642a089b31afd079606e81e503d213146f141e983ca00a469541e58052037425f84b71a5d07860ed8dcb00fe037421e8de7045635320edc40b01b907562ed827282d30ecc3f487650c5500a603f804d0aba15642ad81e500260864030802902d24c6464a8a551652347c0a880a3253246e463286890efa4e943df866c82d301340f2821902d218c43a481ad0fae4dc20b4c04d02d207940148219021207542a38549064612540a881ad253219a433692130f7d0756030848b0a3e0f6438691b8805307a423881e502d207f40308219009a1f5c0ed92af03c203ec014866d035b1a040ea402982a20fc4009801b05d604bc303802907e606b20f0c0130036347c94c91b90cda0fcc386812f0a4d076e084804d0c7e1bf40f081db0dee156c636952d17ae31f20fec16901ba07f403f41e988e20794030801302d2037403f804d2632083c68f81e903fb10f42248dd283d315646378c8109f20b1a0f2c55d0ab20794238847d08f6006c0f485610abe151c2a984e7158e295464694350cba01d427d899f19b507a60f2816901ba0f3c22c41e582d2037403f804d03ca10f422389d71b9d079608481e5009a275c0b48401248a084c382856283cb15742ac81db03ca07a46328abb03fa11e40d18a4e82d305a4026827104260bb4773856284e305a4164827108c611dc23883ef08034c2402643ef8ab64bf491b8c790b9631ea138c04d05da09c21ecc04d0c7e1bf42ae81e103b61bdc2ad8c8b164e2f5c64d427182d20b24026855d0ab60f5413883d901124bf491b8c63193211ec2e58c9687b301340b48ee7243d0f56896806126a509c677382710cda48dc90f808884e30e5404492370bc905a6026938907aa118c21c816904e236ea0b4c07f01ba11242298169094a09c46dc43d5809a4e241ea845306461bcc9b943d588a60f4e83082a90ac2157c1dec8b511910c8e06e855d0ab6322c1e88c628593037403f8449088e37b20e5c1cb040109c620080dd80fe03741388437009a1144992804d1aba0b246928d3304563462164c04d262a0ef416483d507a635441918d4487ab37b41918dd287a7156411582371b9e1e740dc883f0a810ef61de8dcf1aa208ac6f643bd89760b1e6a68dcb0456379a138c04d2a4e037603f8da7082210146688d9f01ba36bc0268d3f200a0b1c2318cf1242615fc174866f0ce21b8c45f40dd9b4e104466884051b3e01341388cf1077a1b8c37480dc84e301fc1388dae877b01342318cf10fe22b3c4b742c79b42139411542719b42139469f822b8aba079c8a88853100a1e7c2cf8eef2815083e2ac855b166e31dc0518a6083fb31bc27d8aba83a7152c0d281c78426074a0cfc06d2a4d01fe684807f081633ea03fc04d264a104465e404d80fe067c0268d0d08ae4aa465e84111a11013603f81fd19d634440cf820f0aba156c26381c71a06114411392a919fe32f4677804d2a0a0b442b341fd80fe08ac65e81fd19dd08ae115819f00fe344410792a90462))) (q (q (ReplayFast.packedGroup 6 0x141a124cb81009a2eb41ca8ae9245a081c0b4c04d175a11f42388a1f18122e5a026cb81009a2ba41478b4908fe287c059839517621c840308a8d041a05a2026c28f009a2ec423d8b8f08fe06cc7f98b810e42287c6028b48809b15c40d9847f143e3fcc23b8b97016a01342a48b9f17520f4414f404d970211dc5cb847f143e06cc7f9828f169249d43ae880f0492492c5d283e107264bf42b3896306c6022402645878716141a2b8c47b171d15b65d88ae90ae2004c2b68a8c8ae32eb45c08a1f19221eec5cb8471171d15b65748b8117622eb4105856d05ea14f42f686fb17f115b65c08bb10ada11f450f456d975a32443dd856d172d15be03a83c903c6048a2b6c47105e9159e546894f15d1157654580751439156e03c89f4842b2cec10a8b348a03096c2808c8318e91566923929d1389150612d80890a81155654185550b9e2af22aac29508fe11dc55b8555155627bc25788ac8aab11fc4f78aab041a2a0c4198ac10e4211dc9148ab68aa7161c3f4840510fd15169548f44873311fc29f8545142a4aa4908818d052a0e622a2d2a91c4e45341eb800d0ae63d5a2a1c56d140915061d284b28a7f549c353452786c60d7410c8fac81fb03f435043d388c60f4a25fc02d097e12ca290c8fd29ed147673f851d1d09147e9e38e47153a0cd4569451ba3da1a1c75845018a7614d463744e789f64bda272ca7906662c52264c9410f1112963868929062a0b84600418182f6060410040c9a226038406484c911821314889848108ae1292064c8c1098a444c01584e50036020c06482bb09ce3c2423744e7a64a222a272c0e12225132688988c1098a11ec95444c59a963b3401a8f3c89871814300860313ca511225ece1503fb0b140fe8e5889771a9c8de9527024a2b3c3978aa2896f181430193f088d3104426a4441832e4ae21f9cd930b890efe55c82f2800f001c385436786a6475a1afc151002a13a20fec2e30c66006433841cb816a20ac0fe4091842e11a4749897680931f4419540398cda4fdc20f402d805a39c407090511fd2166401c8ef9005a39c402490b7012210dc99e91868123176c7f4802d1ce24634a0b88532976453c02d939d108609dc9de8de480733be482886130396173c85b85db086e3fa401b802d1e8251d43ca879d229e1d64996820501220d7c038939d213222e435a80b3077e00e42e380db1fba1d7c3218df8839701240168e71267a42640e58481009200b4738933d213245fc22d8de508c6429485b8fe91e06079c77c42378e5e33f20e5c3cf230d02ae0418588805b01a4016409188ae11441b3402da16e02440e58613217216542b78e710812428411390a51df200b422185d9139601dc1f940918ade3be473884092142089c8528091005a357498a84b3216a06e422080ab0eb21e7411b8fe8839742dc85c86a70ade3be473884092142089c8528091005a110c2ec82f508ae42d404586d510b21d64054807700da3d9a0e2c6f11c5900f60e281ca806700fc019403b807a00ec9d544b58d8626c421794b31b2e0802257cec31cbe2a0a24ec7230e4232d20b8ca7502e11096a7994f487b30b441de84b680ff11ac03f4399971e2a0c4cb8b7486531c641b88bce85f7492426d874084e3283c812827084f72a3c54585ed1505014695a91610f0e516402881c312c909c650f8a49064a28fa099c1331d963e3413884b3026603844cc89791df63bdc25782fb264a12da138c4b3026603844cc9325096e3bf420e879b109e3bec26386d5084a3b94a2c849d25524f5c36c413381c2266403484b3264a12dc7c681330b464aa421b845104e206f485d90a9037234ea138c4b305a200d420e879d0eb209c444b92df098e429a138c4b3083a1e648c4879522a20b442d18035037206dc6cc90311b62429c2d885d90a0a17ac0f39191065218848ba861704e21d72099cf8d1fda4aa4228813307324c9425b80e109663fac4248fe5098e1b5404883dd0aee09ec644849f0a0653f441c854484f70f742bb8133264a038413d8b3523b246cc59985d115c109ee7fd87fc8267010c76393250265088e2cf8d3a82670f640708999096e4aa422b84510966088c85784c70265088e259803501da188c25a822305a216b413d81b90b6217ac85342239fd63edc7f28223130104ce41a81331fcd0f6602184b3264a12dc8a690b1096a00d422b84511dfa42a485890bb01da06e41ec44b7896e39dc25d84b3217a03844cc90351fde00ec85f8eff132a41540dc8ca2896f3fbc25d90bd0966166413484b7044e42ac77f81b9088234ea25dc45709764aa473b44bb882242e225bc409214512ce7bd8f3b1d66164c02684b31ede115c95480371c2a08dc3ca879d0f3245443ac9189009e3dcc22a83fd1ee901360268f6f0967102c7bb44a5a46e475a026cf7b1e763acc7bc804d03823dcc1138f71094a102470a404d809a12967bd92a908ae3de42288f7301c2266476481c11e750a9e15e866d054e022420f449b8ca2107a24ac3d10aa9124e11d88710dfe0bfa239c69d0186197c3318472891f123c1de863c891f38b49c58e0c891b2ad454783411705122e37086e70e3112260a1820900ea136212dc25b0ba22b72193c31f0f990a4692c917484b72c8c245847f140211dc58c825b14e201d410491750eba1ec405a8489164a0c9c5848291121a) (ReplayFast.packedGroup 6 0x19dc5ce84ef017a287410283b110ea4dd43f48baf0c7e1f7c756887d174d03be0018ba301b2013433b8b9d09de02f450e820501de2d6432681a516fe0cd49ba40ef87062ebc0018ba301b2013433b8b9d09de06945bf8875279230a41578ba70e1a06bc49340d9834a2dfc06c80ef0bba4f0a077c00317462e7427681a516fe0e6c91b80bd143a08141238b65029203bc2a38471174e072c5ca40ef80062e8c06c831b173a13b405e8a1d171a151424a40d980062e8c5ce80d909da00b206cd2370a5206945bf821900062e8c5ce80bd143a0d5c1a98b5916ca052427680d9175e1df43eb8b8d174e028c0cc84d7253d036608c872127a619443f287e90fc604743e088250f0a217416c84cf02ee05541e8803f8d62505a001c219034a2dfc0018baf007e347c340848306be0c6c06c81ad174d00fe0d28b7f04320544497804d021a0c6c19a93c90ee62d6495a82b10d1a03bc8b0803f025e1b1c1a1410d817a287410281a516fe000c5d78b9d0a76191c08689e080072e7400181e909f201320f4c2190fae2e9c0d28b7f173a347c340945924b647ec5ac8b65063a1c02001c0bd143a08643be8b8d01461f5c5d382b50e562e740f48d1f0d020f34001925b1e3a2d6420a8119172a3af4957850e83d308643eb8ba7033202f450e877d171a028c15a8529034a2dfc02681e9054f0e4c5ac41e98e460cd494f41a5817a2874102838f07160dec5d78b5916e20694026871d0f1e2e720d2c1a515160e3c5d7837b16e21ad40cb839d07162d6405e8a1d040a3cc4a6b828b17462d945a38149088202cc0f487da834b0e3c1c581a516b20dec5b88baf043a2994294945b121a2d920d2cb59021e057c0d982a6817b02f41498b7e817b2e746ba82b3009a0f8c1ca8baf017a2d644e0847d171902f61f180bd07022dc205ec45d16ca0acc02683e3072a2ebc3238d7509fa004c1d581650436082c49786b526ea278433b80270a5a2e8c5c68ba702b6153c0d288a501791176159804d07c60e545d786471aea13f400983ab02ca082c33c43e39aea0acc0268ae708fa2e340138580874f065c2ac42b3856611f423c80e109750ace1598ba30d020eac6ba872f08f20f8c23e8fc9069a2d940a08b9d169613ec1c98b8d06362ebc390942709aa0e9c5738ccb0212074a1f1c01306b6086c397859485670c6c6ba814308ba0acc3f2882d0eea0f8c27a88df244e2d941a68b59022a2e721f1c3e308f22e5222ec91d1ae90ace6ba820b0fd61dec1d88721175e0e545ce8ae709f64f7a112c2b3044a33ca055c061002602aa1fcc351260d020602080810b2e162a1a1c20111ca193a15dc343221e101415d90f08687439c205910e842b32b410a42c184ce312a137c3b50965092e35a8868839715e40cc81ca842314f444f41a79386143a086c6f909f24dd2067c26f019e0b34160408593f22b545718ad91bfe2b7a013c027072a009c2948085021a069c29b8061151e28840d28213086e53e404383d109cd069e0d3802700c202142948a8716f2286497789970099069e1c68026821b04345d0852b1755043629b85311735035619d804c810b004c23f8293010a035429b8b9d150e2de41a1820b021a0fe206ac47f1ecd0216294802704222992013c437004e25cc570853d1741009e0d38539004e11fc009847905262de45ce8b93150e1c941c98387095a2d4c3258b6f06663d0a013c38f0a52069c29c8533004e28645bc80a3010a01344cb82b5150d02165bc8b9d246e2a1c03a824b06661682013cb791736286405182b50fae2a1c0f681ef08ee01d49118b93082602d401380d517321d74407845f08ba1bd41f08c9d068602122d0c39316a5069e2948ae10a562b942d092370b6e0224535864b15c210dc1e891d70b5a069c4a945ad8b5a385a2dbc6651d59168629485a1056a29aa2d6d5271d59168657083d1009a10dc0af85a1010e254c1c9815f15c22b5c32580890c9a107ca938e168b4311fc1ed43a1a35e3c841d0459d909a1c44201459b8906347a2cac0510ac506fe29e81be8a3b21ac1b0802c809301244b1412993b6165205ec0bd025109e64828278896312c428e45959c0e2aa47524593a01609a474b423b942608ec5124587a57e2bf228dc51b062d131696e88ef0059088e2218222891313d424442578e0e095a25bc1f51261125e33f86a881ff03fc24b449d91821312163c7250939019e2dd82c6807f00340334031807e00c2210c2030841108e1499250844b11fc25b40e9844a108a046c08d01d111960be84648adb060c824452f92063e92278c9550e3106f668781bc89bf13c429743898e4e0e221ffc8b711e502662ef809886a3053c1a843b387fe22ea167c63509bd0b0616182cf1e71098681a826704c1033e20f80cf058209ba02ac013169a283402a8b5d169e08343908ad7076614f480c44dd851e4c1a24bc4dd123232ca124c773002653349b084970a220fb40088a990fb905a64f480a314d50136026858704922a340b48b9f022a0a9c1c6804c849305a45d8804d0026018414a8a1f15d22eb4102871f0716141c5cf878f06f62dca0b4c38f009b01345c08bad0e4a2e7c1248bb10ada0184546820b076615c40b48b8e8ae317b429b85678df61862124cb81009a2eb4392839515d248b43f48249171e14e444f8a1f00262a3427d89b90726)) (q (ReplayFast.packedGroup 6 0xdec38f83590e621a9c354863f0cea08ac2e78b6e80e7020452d81bb1662000c0398bfb01a604d40838177033a32c491b85dd1e62151c60d8ca5014a0c7c10887cb287a0ac20bbc0d3000601cc5fd81bb02ed041e0398107033a072a083ccaf00e6067465882590cda06ec598807317f6034c0018339026a140c0408a5b03360d3c85f90551dfe041c04785db014617c439d80a510a6427c8a894fd08a242aa0cdc07317f6034c60d819b056104d609a819d871e034a09accab19621acc0dd8b310a6a01cc5fd80d30006020452d820500ee06bc64780b501b61d743af88310efe2174a29819d2186120c5668caf1a3e17741bd8ca5183604d461741af837601cc5fd80d3000641dc074817792760224709826e81d348dc238855681a701cc5fd80030102296c0dd8b31040a312419883ad0fd21d940698be9191e0acc1028f9b0759034e04081af14b501ce1238073194a08cc6578003065a0e4c658838b03762cc462492470fca1f1c0408a5b0fc24b9412092b10fc621743e987e90f0a0abc38e89c706fe30bc35a802124e22fc4152911901d101ce0398acd046632bc0018247065a0e4c658871d03762cc40408a5b04320e2c62482af248e1f943f487e10f8e1e143d880d3014602940bb83e502124be403482ef054d05de19681df03ba064c36f849313a201a47fe854c81a74df40bb81df0212034c03492f880e7000c0408072848f000c04082470716306c1a58233195e0e4c658871d03762cc40408a5b1892491c3f48785055e092c9be817703be042406980690ccd092e1c98cb1055e06ec5988c49000608cc657833f0e3a020452d82050146092c1bf8c2e8497491c3f1885d0fc21f4c3f487850d6a0d54125927123ea4bfc88c87430f7a4632157c1bb1662312492387e90eca000c0408a5b0a7a0abc05242b388e20292158c37b185d08ce00180810466091e566807380e60e2c62442338006020452d807703762cc4102923706ae091c2948c1b073e0e4c6588233014a11c42a38c8f195602d48ba81990eba07940a48acf194908ce0dd8b310102296c0518fa10ebe1d8c3bf87e70102296c0dd8b31040a2ff49238c2f06f231220e5c1bb04b219b4044893b083d06ee0dd8061159906ee1c68c49010201cc00141af80ee000a040d077035e32c404082931892086c0018013159a082c39083b10fca1dd44ce8ca50fc21ec4271872f08f2323ca24890f00a2306a040c013037602045fd41bb83960a4c62441af80262b341498c49035e0e4c1498c49072a2cc45fd81bb0e56004c56693e509ea512465286ed0cc106ee0098acd04160eb43f287750376000a112c089127612ca040ce13000501ce1128b3114b601cc19e820d072a32c439083b10fd21d9404080d6844b08940528a5b014608ca112c43707560892040ca5b05660ac4647833d16620e54658807308e2029404082d719550206052807302be074c2a583910102484409442d7841a1c841d887e90fbe14c435992d308864bd41e442b394b6028c05282a7056301cc1069174855f2fa4153c471191d08ce19e8a5b041a220c52d807301ad089652d8c49014a11c490b8c8f0fd21d945f441bf814606fa0f4c23905361e220e5c3911662000c19e833f064a2b346578c1b046647ec617829b06aa0e4c65841af867a000a0d2c2e901860e5a09ecced116504ee16e8c008247018436d411d8c82018479440398d9e00e2086c089114612ca052cb87014a1534147811c814b04ec05283fb0aaa043461c8b87067a01e44d485cf18e211fc52680b30fda0f244038c75122a3052052c10d187204ec5c38555067a01e4091854d027a02940028c148247043461c8b870276155419e828f051a31c45268725024605560f18508827b043461c813b170e155419e820b00f21534052899d02ea31b40f1813f0d1a173c638847f0e66186c5268719132e0f246398c751a0e1afc66c40a58eee1dd43b187e50fda029447c8a4c82772e1c09d85d118e504ee0098a4d170e04ec08e8b8700ee043461c8477051e31842a682ef0c920c6c47b8c1482771cbc0098a4d021a30e45c3872518e211dc1478c610a9a0bf43248c14823b173c638410d852a31c42e78b8681f703ec03c807713e103ee50c8075150d03be10c92f880ff44b44ff813b01f601fa06cd349235e24d205ec40f1cb902b65378c1d14d502960528f490aaa018412d407d852a000a01fc225197d000e001810d16fd000e06c800315162e740568b6501de2d6419080bd143a082408a813d009a0eac01f835b15ce01f425940ad81b22e740778b590ca2000c5458115017a2874104810d16fe1c8496a83330fca1f0416b829b015a01341b1941322fa2e8a056c0bd143a2e740018a8b01b203bc5ac810d16fe00fc0d28ae6807f0ccc328811525aa1f943e082d90fc621743f487850e4214ec08e93f302aa02b401f41a58e5e000c54580d901de2d640868b7f25aa1f8c42e8b9d0ca24bbc3e4894a821b06941c68ae681df03640018a8b173a0e2c1c8837f16fe2b9c1d38b7081b32ebc1c9800315162e7427d8baf00060e540448a8b173a2b9c08880bd23ae157470f400380060184573400381b206940268b7f01de2dc405e8a1d173a000c5d7853b136e0db44424003834a2dfc06c804d00060cd4153400381b201340d28b7f0e4603bc5b880031746) (q (ReplayFast.packedGroup 6 0xa213cc01b04f1021602880848477014411d454b80a24fc2212c05108490fbe02883ee88e7006c23940c780a2031a2a2c0511a2d03ee02880fa8a6b01444f6453180a22ce2295c01b0bf5145e0288d0088cb006c232450980362272280c01b0ad913f6028893289e3006c7e844ab80a212aa277c01b1fe113960288b0484e3014413844e380a222a21bbc01b06ed12be02884ae89bb014454a44d780a245aa04ac01b0129121e0288486899f006c30544c1803617fa25dc01b0be912b602894e88953014454c44a7803617ba24dc01b0b991246028945489170144a21436980360da2240c05113e111fe02889f488fb0144519447980a228e222fc051145d11760288a1a88b30144505444180a2285221fc051141910f602889f8886b0144509441780a228420a2c01b0289105602889fa87f7014451143e380a2289a1eec05114490f660288a1687a7014452b43a780a2290a1cfc05114310e760288a5e8707014452c438180a2291a1bcc05114950db60288a3c86870144528433f80a228d219dc05113d10ce60288a2a866b0144516432d80a228c2193c05114410c8e0288a3a86430144533431980a2280a17ec05114110b76028848085b3014452042d780a2294a160c8c5058a02f200dc0510035046e08d8880800f0b4400342b39fc20b4484f42b19aba04ca0bccf91081605e2157c5df086a11c466642a78e5a12448de828f08790a5e896858322bd07c603b9002817b02f42b4906882ab05540ba408790c23c5a041d09d1972413a00ac47b255211fc0438219010645ac1578015029e47b457e8687031601047a38910802b0a9c23d847f08ee00541578087026a018410c861b052a1ccc00d81f10d4e125c14b81f720c20f2c144843f008224ca14bc2a708fe005404382af0432020c8b5861b00362a641b4802b1d260a2414a847b00c207c43b9868f117a0a5c133847b08ee2e245b084ed01490a5e45e8d8b0c261a8c88d87970e7a0a5c205869b0ba507c623f81f104e10abe23f80870432016c8c0804107963a4c3ec84dc854f005423d92a91bc9005623f8087043211dc73187f10b7e0052056c0ad12da27aa14cc0a325350a5e2e985af0b6240da101c0a3033507c6a50810192ea028c29040f18b32261a003c5a3000d029e009923680ab0f64259401385320d5c02a8203002607c414b401385320d5c02a83530026006c10c810112ee16142bb8ff080ab115c9088299054e004c00d835701e2029c7c6805508ee25a202ac3cd0026006c14c8357054e03c4053805508ae1bac33e8b5b043211dc1f6872d0189015615382990026006c1ab80f1014e115c39682af24220152157d14d001a03f202ac01300360a641ab82a701e2029c4e7950f1f1a1cb422b8359229a0ff40068011199224f49f6805510ca3914134898c81e31a7434f85a709162ae4078895102890a5e00981f716b6010c54c40a78532273c1a98231054e004c10c872f1f1a46d45ad8297014d0a9e98a888a854b007c007874485331a9c6ae85a707ba0632149c4a9094e107a146c0510531097612e8e851c2e130473f425d84ba2a9a137c69d0d3e51ac2ef86cc84b3080401e900f0631026604c907084370f4c09241db8d2a01320b2c87908b20292070d0171daa11247fc40bb8aaa043c12d409383b615cc1eb405181260a4c009847f00a202ec123816480a3024c028829308f20384009821b10d6382409242478b96173c026421b80a211e4070872f159e037e09291bd1545024e06f821b0126037c0708051082226ea10dc47f0436000c2e580bb0099086e070805108f210442028e6b0b86389a06fc0510059024e028828d052611e423e801308fe1554066820b01be000c5e08c6700f202e44d58c7904361edc3d888150fc2492c04983e1190a14fc6f2421ba3a6243c11c93d7182d037e2e78b851686154c01640bb80a21d3435340518176086c53280df0e5e0a4c009866100a224da06fc47f08f20a3405d872f048e1c5410d80de84970aa4830842f28d6105c1008017003e13c2123c21b01762994397847908fa0384062c0c5024a549c1fe876922990316551865b1c7e145c062855681bf037c1f640bb8526038400980bb06c509062f68566842b0854280423385ce452a115c2e10247048c4ac421185c201142da4203808a018489d41f98e0a142a0f5cc2114250306060870282ff05fc8f241e985823c6a0eec1150935072e74a8e13150e0ccc5bc41bb83823b620bfc17f0082060c009801b1122119c4b541af872602aa0cec55b0005066e7a98323067613920bbce371d42395470241358e66494a083c89f1289034e1068207140d00ee01d8f3c818744ac12a94fa810317d40614029871a0e2c01480730b9e2b82014c073075600a45568081021e034a040c02901120e3c1da84b301022ffc7098ba081030ed401480890966020457c8e1315c10206039808101a7173c5a94081875600a455683b5011212cc7098321075600a4556807314322d8c101837b05162dbc4ef854d073a065c5cc85f90166050c0f581f90f6a1f5443881e925d100a6039802907160dec1c7828b071a2c1c2a68b3515f21ad42fc871f15c2177479894a916060c9c596402980e602041bd838f051630c452f854d032e08140598ba10bba3cc46548c1f029200a2040d2370a5201cc145854d0bf2) (ReplayFast.packedGroup 6 0x86c29884450252118c206840721fe43142258f00817b086438285e124a647844619535040101fe03282e7019601fc469807f019603dc908866d1d1d01fe05e806104b601940bd80f70212086415a85690fae4844294812508d601fc07a8181001e064c0d8831b06fa033421094e0819702f4032817b04320d6416e81410326032c100414180c2096c03283590842033491b852906ae02f418d81090556310498883b0826b48dc3978c9d034e341a05ec06505ce019409a921108ee1ccc0bd80f7024a02f44e1850f07aa06d205ec0f72422049423b83d507ed019e15f80bc80cb050403380f7043201949cf9211031e1cbc06c8124831f19b44698e8e8283019c10c80f700ca4e7c3eb82b52422218c25d9373014a11d411f84b104ca3a341668b4e80cf086407b939f00ce1cbc095c0d9020348dc07fc0130249019e90880f700ce049410c80f7031e4e7c52e887880cf03dc032937304361a5a032c12f242203dc9cf821900c23c840c791af0742129c0329237056a494c29891e70e0a1c24033802d01fe148c10a8e73081a426a07fcbdb01fe3cd2033c3c7024a24d407f896f0945019607b9211137e03dc10c818f24224e7c080812500ce0194375410185ba03dc10c812f094e01849cf85570202019c348821901ee04bc253838b054a0a32080c42920fe0e2c14640f7843201042548183002a010403080f70202494c16e8141035e04aa0bfcaa1051904ae8c0805b09ae04aa0a0c1830202494c1c581f48257155c28a852b095504060fb818300c21c1c38487350e5e04142af81cd08de05fc02d8afd242204042a18de4820323740808270820b005416e40d981b216fc35440cd85b2041461d8b75019a1554030825b084201dc16a85dd181605242c884d9186e11dc14f40cd819a0b640828c3b091204aa082c0cd03b2155416c81410d1a1ccc16a92b507c211dc61b8e090b86259405a834d020a18ac3ae880f24ca0ca20ecc14116ea17740ec42d596ea07662e88c3e82eb13eca91414185b205d4030821902821cbc91b83cd1a3e1e1c0ec4141814a050427c8c3e82eb05040b0c0a509f615520a0cb7518160b640b085550a4a1aac104814102ea1dc43d887c309262ee4147829f8b9e30f20f2c399137d05865ba8c0b05b201840b080d3063e00b41ae9237035a076606e855682c308640b08c3f0d020d5c1af41618ba22dd2046c11102c2043c04681e481a7034c0ec8be682d71d9c3bd862b03c64b2a069c45f01a62a5c104873300ea11dc23d861b17be2f74244917517c61d743af88310efe0a7c06e8661159e1a045f58ab9117e0b5457a80a302d614f45fe86cb17b10b5639987c918b219c214fc45f01a62a5c03a820908ee2f7c8ba875f10ba1d744188761104a1dd42448be308f62f7430d87330a0e13fc4d28bd10d1a1c6414f839517d62f8433683d127ee14dc26583fd21c10a7e3568af5053e2f9435f8beb0e062f8214fc53324a9034e069847717bd034e22f806115ea081410c873301a62fac22d847b0c362f74051853d027a1d743af88310efe20240b58bfd17b22f843a083d1089a104c14789432492152c26d8b0a81a7117c23d806117ba2bd45f080a301a60f44283847709f22f7c24a80b52a4e0a7c7568be483b3173c5a640dd8726034e1ca80d30a6a12ec23983950036022406e806d255245342aa91b3001a00445b381d907fe23fc82d40dd872a022400d8ead06361c9c16a80dd004615442b08661018d0b561ca8a73155a14e42aa847b0af1034e25d831b072a006c39383530432212c91b8ead0a52004c33080c701a608341d687e50f8e0aac01180a5020e2be4596838706390aae00d923700260e54393858281a7031c2c0858700460aac16a80a301a612c22c3c205188e2de48db80a48b070b5489680fd0249160612d8b0d07a22c4458780c709da27222bcc073192211c45614539820e14e42998aca8adb006c1c441a980361c9c011868b26ae33840d48f0a8977006c353449780361982239c15f0726006c3938d9b0d4d067603b819c80370e3c371801a874b01b41eb42a3874a096a00dc473054615b433182dd07ae12ec00d84c10bc6118c0924473854611cc238806d0ada1c9c4da80de88e711cc14642a38cbe198c15185810e4e39042bc88bf092e114436245818cc60f5c2bcc65f0cc60a8c2b68e41117e26fa2b6c8e323ad15a62a882dc83eb07b40fa81f70316300c8d74029852a00a218ecb0716060c74a1e4459829e161a14ccff708b104f610282988133177c04c413b827a04ea252c7050949095e3898256896f07bc25b405980c2016215dc2bb1d510be62e182f8834708240d1408d806a023201fc03f19c9129638784a4838b29f40e245258a4a0b62280c5011d6d0fae2cf921507d648e22a5c7790a9624f2065c0cb0519106e30e841a88d311a421d455d87720ca22adc4910219126e10c849b031d093e127828c8aa7238434c89388a373a1c81941af835e475a14bc7310d510a1e3178ece845f0a5c28d41458c5e1b240a240e1845e12ca069c07716e9020603091d680771b4401d80e100021124162828680773bb475f82c51da900ce141828c806300cc018803a8037006c040405180a2034a0bfc05102fd07ae02881ea833b01440ce416980a205a22a7c01b1d5515360288fcc821b0144086402980a2))))) (q (q (q (ReplayFast.packedGroup 6 0x177c394872d072e01841b14081851e12dc2189071012e080410c828f086212dc0218301012e41c410089e71286184414a84c322961cb419b8213072d015e14c8d3515be028c1ec404384a6236c1284025804a0052015c4bf00110096147802b23ae020402b80430e66494c23b848b114e418426a800d080a102c1b988c9004a1482015d1d70e66494c23b808100ae0a3c245802b20c2229a015c0690636475c1da808100ae11dc24588a70326096c21080cd0e66494c0218041005600341b983ad11921fa43f08e9d0a4205e43b288150f6202e4047837907c6020c42380e71acd02e6058837907c617f405c83e708c102c605880da81e747641c385b280af453407985a9002a460402b91d7114e11dc399925320c2186c07b849d0432362c02d85a502be135c443811d023e0b6c1bf81b10a22008c05284d5004622f40bc810522f21e743b68121081652fa08fc67304f2451208ecf231ac9041615e867311fd03ce00a918100ae475c39992530c36086414a82e90dda19cc53b40e5a046102c55240b792ca259a059cdf7088638ca054cebd18563ea204fc009005b1044016408fa2ea1fb45de408b88f608640a0408387c609f41bc407189f6029202cc0cb043203bca61405384061242027c5c3287e0a22004c009006a42747f0859904420164778803700e212cc0dc81b7209e023c2ed8083009e4e7413b809f20be03ac16292150f2a1e743cc91510eb2462405490951dea03cc0f3919101161ae40298bf28153425c84d8d6f0a1a424c1e085af0e8e1e4c02986252052427c983823d2999027e00480591de201c425981b90106425c84d8ccf00123f842cc909d00b23bc4041909700e212cc82785db0372013c78f836522c60af490a879923121e743ac879522a244dc99f82f1036e00dc84a8ef501e6079c8c8808b013e2fca027d09721361eb48a788030f2a4854162905f28b2333c281804e8107002401a805900e2020a045c08f0f2a1e748a791510eb24e740f380a90bfa0a444384083a3ae12cc0768483213a3f842cc81b31de2413c2ed81b92136057c42f909f0dda090c8d58083057a0b14413905f250202443ca8397229e0e8a041c02d09063c646ec4071801200d401680410b4a1014849405980123bc4004803500b2237484d8fe1006e42742cc904f0bb64cb440f82730eb21b3c36a82770f3a427ca059215104e0af44a88a3680b33f8401b909d00e2413c2ed8059086e114c041932d04e642541b2875904ee088c3ce8827242a0af42804059805a022c77a805904b501c625985291fc200dc84e859900e2201442d80b3086e114c84a85d90446246c0b192df0be6097c35987590f3a485420e82c5237621ec827808305da09ca038c4b31fc200dc3b787af0f3e485415e82b3058a417c827807106ca458c663824301ca4db40af811e81673f8401b904f020a116c059909d212a3bd40f38873265902ce016808b9ade3762027c1632129002601a804f05621a9c0168133046248442288009009a2ecc2a981bb0a3500260998231005a399c15891d72422114421b8061110e09844bc8db10daa12e40458589057a0fac0048564811740ac12f8fe4809f00d40998d5d1cce1a9c26281bd009900d673a8e2d02ae39a409185a71bfa39442ed808f006a09dc9cc91970f5a0af440184bd02ae39a42d3920f263e04742288e731cde02dc73640359ca2048c0ab8e69006a357425940358246055c7348dfd006a39b422880b31d5e1e743cc87592312022c98a8e72806b048c027863f1c4e4ef473585af047237f40598eaf006a09d2059c1571cd2169c0fe40358886176c01b8eaf232e14142f59239158a1e7405986b70c2e1d6413f8035241a1eca091cdfd006e013c2cf81571cd239dc09184b3091e10743ca879d0f3245443ac918913b239448cb8d9d04ee39cc9de84571cd616bc2f4817a8247055c73480451cee37f4027859f0442048c4ec8eaf0f2a08ac72c8e510c4a176c8cb8277277a4574735404f9bfa167c0ab8e69006e502c0c787950f3a1e648a887592312069c89e815b009d022e2ed81571cd2112c04580351cee483c25941a7a8161e743ac8e5102ae39a402284b3034e39cc2258034834f055c734940b0f3246243ce87590f2a45440c780370b3e069c1f4817b82f639ba0d3c157262a39a20c7c1571cd2115c2288e73038239b20adce7702ae39a48778d691ce63c44259848f0896056a0bdc455009f013c7364163888641e20adc4c707d500d60dc80352659048e15e81230389055e1e78e6902a7102c0164141829e032c0c3405f8716017c9eb821d0e6a05040fb81fb06220c5c3868637131e0dec15c8011110e45340924141843a017c0a9899b052a0dec0a08789198e23420a0d1d71c4e000c2e5804c80bf087439a815b0d220e2c0a0830d00be07dc9db836f263a0dd42bb87a505060b24006815680bf08741c58141061a0c3c0ad86910e6a08040f0805f0e1e15cc1948011110e055e1ef81248283050410e828b02c6475c0ad869102ae04920b1c14f07f2061a0abc28b07160a5439a81412a4e033c0ab888882b7087439a838b22fa056c346816306e218ec32a8ce913bd058e8be815b0d1a1c640f0825506de058a0a0c0cb0253479c0e8838b011103d67488e0508863a82065c0f700fe032c9088468819701fc07b92110432) (ReplayFast.packedGroup 6 0xbc30283be809f001c00291d7002a11a40b0402f805e005c00383630e5a0d6c00a804f256a34f430d82fa809f005c00383630e5a0d6c769801b12a2013c8eb847707ea0492027c017000e0d6c1b1872d131100be00b800706c61cb41ad8ed300360e5c3e48234800f001c0128017076a005439992530196149c0098468800f009400b83b50e6611dc03f925300b203fc2934005802a001c26a8004800f00bc0af8017000a00541f882210b32009407a8269000e0af41a582e905b60b9c822840913c601843ca879d0ea6013c147847701de01644af808515a2028c03d404f9e5a3c747758f1307861764312912b0f2616c476f4007802e00941da80070a4e032c017c017076a001c002801506c60d848eb823322b60af416d82f107e203d405489e3208a1e543dc87431dd600048444007802e0ed40128005002a03d41f88269000e009c02b4007802a001401280f5002e13541f88269009e11dc396868f0c2615845a58231262a02a40178ee11da61a844b489e3057a19f433f80f1000e16bc34d90eb124a0fb2027d23700261352002c005009e11dc91b8025002601f2027c477000a018412d804f014a04640418017000a0ed4066806104b6108418d804f0212009404583b10fd21d9404780930ba22e12049c017000a0ed4066806104b6108418d83b10fd21d9401280ef17d22d3c1d4828f16c1023e0268be918d1022e07786f50e460d0c6348c7b0a0e204c1d48c18809f005c00283b5019a013c391804d068611dc0658c69004a03bc045807718f60a84480404f802e00141da80cd063611dc03080cb004a096c077842107621f94412804f014a022c1e7914d07ae549c1fe82a1002215dc75684cd094214a46a18d408117009423b807d80b20492027c0050196005c1da804f019a0c6c030825b08420ec43f1885d0fd21d943f2886f08ee0ba41bf841f014a138c03e853b018205b4616407d98d62fa45c8404fa7022a6a002c04f000a01f4045825b095e0e542aa8017063603341058083068e0ec43f2877502a90016045825b095e0e542aa80170636029404782d7009e03341058721076218a43f281150eea0cb4002834d06d9023e00b808f076a0332047c5550412022c12d8025095e0e5423b8017063605ac40b808f18d61c841e483b103c6493a047c0b505de12241e486f518fa118433083e12a4e049203ec08b04b612bc1ca8477002e0c6c3098b8508822e4405a807d07920332045c555095a013c25780cd002e0c6c0528111295a05ca041c4410ba20d0a027c3b5002d010e00991a8802f009400b81e4805b01940c64017804a00b40478017002a09ac0218027009e4c5402bd0f71e56110c885404f93c61a9c0ed4017802a009421d801704ce03d4021c6990a7e013200bc0b31c75005623b804f0116475c00a82e90e66005c313866100861584125850d0189010e027801505d2022c00b86270cc22afc147804308260c6c14a839100ae475c71a80271e2a0a6427284870fd2205493f809315bd005e209804f06360a5400a8391051e015c399808b23ae0b6c1a684eb024a005c66980831c6a025a00bc6110bbe10c4007801718260f7a04bc027009a3c540b484e5132e1dac22e4083809e022c8eb8015051e0b6c2758125055241842b0841b0616020c100857509160f7a045c04f002a0b9c147839307220a5418d841306960d5c021802501de009402b808b012e02643f48765102a027c20a8af117d22b5204fd27f15be2cac0f883188133268c1d78721167d025e2428ada8117022c04b8099074e3c3c5bb4099a4fe34d440b8767027a08ec191409796823c3c1ee408b840e0eb43f287e910561d9440a808b24fe04f419a8339298a0fea045c08b0127009c44f83d88117219405185d107a5015e066825b040e0eb43f48765102a015c5de8b85135a0de202bd27f16862ed41f1404f804a26fc14a8025002a104c1cc8227012e08e404580990d1e0a3c1c8837f0726024c04f804f0ba2015a04fc68f09ba02b4246807700ea028c29e898503d5024e1cc803509ba02b405183fe8117009404592110432476c0494099812e0e640128015054e0134147839103d225840ac817101460fba04bc399004a389c01383cf052a00541c88097262a08c4353818d009a154c27281690682027a04bd5270d4e146c026401f8432061a00ac01f012e00541e7809e802b007c14a8025002a186c38680990e36029c1954099852a1ccca7d808b12c5025e00f808f804a26fa040c5c1146d013e2048ef2802b005414a861d0836332c04c82a90a3204da00ac01f002a26fc14a8061009e258c195952711a1013e00a802d805a00d200fc081003e1814446857d0aea009402783d70249007e00f8061003e023c8a2814f012e10b42be8575043212d204bc01f011e025c1c39145029e00947568d632a4e0be40924097876a023c8a2839712861b2c182841a811f0ed400f8353011e025c05c839712861cb401282190c3614ba05cc09700363ab204bc3b5011e007c1a9842d03ae10bca5989b10afa15d42c28097035622fc45383970a12004c10d408f80c2007e1da836306b61cb434185df086204e41da83630e5a0d6c34185df0862007c66580810c3653ec19b874106520aa47828396810710c48388017003e025c0ae820081030a5414789e70c22010c18089430102)) (q (ReplayFast.packedGroup 6 0x560098395001e001c04d801523ae11a200ac0070aa2475c10d400f8026001c00a8551003e008c0298ac9001e236410792b51041003e00385490aa20e941fe914d0aea15dc00780110866127c7cb8ebb08863e8a029d2fb01520ff422a8f9e8047007c00385490ac21544395801b0cc2031c01192fb07fa3e7a011c0070aa2158439585490036198406389d302aa153c0098411004606a41498f8d1c39008e01480dd070613d4240401f800e05542a485610aa21cac052801f0036153c33089d3018e06a47c683fd1c3a10447cf401f800e154407a4015802a004c00f84b3000e12ec294839500460e3c2ad819b0272014c39290192655014e009839513ba014c55984fb1d79008e009801f000e1bb4070401f89760e5407d8132802b001c37684bb002615242a883950136096c0528541095a038420f836b0a0e0df405e4013800e154400a8f8d00261bb437285490ac21cac0aa805d0cc2040c619801f014a1264011405d800e154400a8f8d00261bb42a485610e560e546708023014a01740c584bb029e251c067850715f211f4051855280bb001c37680151f1a1524395801319c2008c37281550aa215841ca805d0bba0d64447815880bb05f405281551f1a1bac376801f1186119c2158201110e03ca00ac007002615840c486e50e5606345ad83b500ba0572009c007002a1584009805f031a11940c4405f8026001c00a87130dda15448028d652566017c00f80a480bf001c2a886ed0a92158439580c70045007e46c84d50f8a380c76b4013800e3e34009818d071e149a003c72b003e494c00383932295007e39592530202007c2b6839312c6017c1974063872a018a00fc395003e018e1c98088803f15b41c7810100c60434036801f0e564f5c07b8019062504361c7812b02030e541c98141021a0e3c04484b301ba03ee2e58ca70a0d018e1c99126803f03ec39583952256040400d86e31322242c4478063001a49bc1c78f2f109a007c4354101871e03ec39591d922560e242b181ef043213a4564851c81f71caca2e8101062a006439586ef094a049c7569459071e047407d806d07ae015c8a68573001a003c8af82af1e3241fa07dc31500321cfc07d803502570e4c0e54127862a3ab4a2c8219030e0476756872b09ae399c157873f02c9040639591d90d1a067c92981008233174403741018d22475c092406780ce100a07bc6ef1f7e1cfa05ec64d058632043a88c2c813715441514095823a174409e402f8e5e48dc04a80f7110e02f402b8547005e40143f885131a3d00be0c1806906ae0d6418d80a700c205e4080809b0256046409380b50b9e00ba08cc2fd023211e2095cb170232034a093c20d244a0eb2080c39d00e631346488c92817b05f439785dd08e204040908aa120fe02f4447410186b21774895815881ef02541ab80a701de03dc02b8121024a1a4455040f7812a0d5c077872f08e204041fa8aa312a2273a077c151026a03ba04dcb5d17062eac3808aea812b1cbc10c8095273e04aa04ac09500c2221c2c4872f0432221c0b080d9012a029c6f288bd02f20b2c1338b5c812b086405392370e5e018415e812702c2036404d818b029a33f41f986a7117a148404a82490baa03dc02b84270aad03de21b9239037a440c5d0409b8432026c0b68127246e018407b83690a8e0dfc0d8416d831a04bc253409ba46e135c79091af005a114c04d416989da53020b0c1ad02a205820b1c20b1315058672d821e82bb0a2400b415b8006009c120406f848e000a000c00100dd0566000817e82af00040ce4155800215a2019c0010065051e000824e80a300040284073800201ca0a0c0010449000e0008002827b00042bd40878002021a09cc0010a3d04de00082c68267000449d4123800209ea090c00114f5047e0008544823b00047b34115800241da082c00118b503fe00084aa81eb000417a40f180022222075c00107b5039e00091e8819b000423f40c580022bea060c00117a902e60008c34816700045fb40ad8002310a04fc001193d02660008380812f000419f409380022c4a047c0011539022e0008c3c810b000462b408380020c8203fc001180d01f60008c2280f7000455840718002314202cc0011679015e00082dc809f00045f7403780023172017c001194100960008cb4802f0004146401588a651ba005c0010a99001e00d8f36800b3934131400188f6005c00382e9004a00dc0058e4b1c6200bc00082e722260af400280150c2611dc02c87a30b1e45e43d0879b0ad6176442781471c35002e00b802f000e009417391b516b60d2c00a85bd0136086414785168003013c00b800705ce0b6c1748025006e00bc0af8005002a21947258443000225c470d859301d6002a027c025002a00dc00b800701c600bc1a5828f12bd00de00b8007005e0d5c0268005004a13cc01b8b89019603ba01bc477005e001c0028025002a11a4908801706ae0134279806100b203bc45b8a9308b900be02b8007002e013c23b8f850d1e00bc15e8005002a184c23495272a1e25a4544858f0f4622dc01b84f701e1015e027872d000e005c01780151f0a038ca9386a10cfa543c8a6800d002222bc8e4858c809f475c0278017000a2b2495a8626809f11dc0178015054211a2017c55500e20012003c017076a005c003835b06c61cb4769801b009e) (ReplayFast.packedGroup 6 0x1061ab8000807f00fc000888706ce40fc15b85850aee13ba01fc041007d00ae015825f112501068eb8185030641ac000403f801e01048eb8183007e0bda020c02506ba006c007860f23ae060c01f825f154a039420582c51ea900fe00991d68057097c80e4027875a22040284011804a0044001801d041601bc0208027036600ac0ad922b0452000c052891f124600fa015c0270082007400380110056000c5d0872500ea13ec0b14027804e10dc0208011003a082c00380032456015402488eb11ce00fc57040498022007402080270006082c91584710fd21d943f287750092047a02ac003041648ac3f487650fca1dd457580491741009e0208011003a082c003800324561fa402a8aeb004e2e4202ac01d0022082c020815b04b6248c48f800324561fa43c287e50f821f84392839b00aa016442a809d0142017c03580d1011a0f944ae91f5032a2e2c5b6873706fe250c3ca800f11960a6ca0582d280bf0074008820b0082056c001922b0fd21d9406d81df0ab2029202cc01d0022082c0ad800717a5015600e80110416056c001800717a6159a013c027113d0106003832700de004400e820b000601041cf922b0fc621741c284170b5608a42204041802200740038327087a0154007839f0ab2065c020405586662d541cf404186fe105a015c333005500460038001001a0074020800300220074648805e808300441068a8f0006048c2aa80270acd00fe3f487650fca1dd410684fb007e15bc0b3810b0226036c06b80b1008101361c580168073053c01c89d506a20d14443804d01021572026c37b08b100e63d48351071a187a014c017004b0034000402180ce2132009c0a70003000400e8029002601840268007048e025407581150106491c29d87e90eca227c5f480f508e2027a000c01300c2001c04a838b0042045400080388043004c01482470212008403080070106009402c807d00e60e2c1bd853b040a003c96180b88043004c030838b029e0d3c145837b045d004e02a80210716004a010c029009a004c15e91d7000e005c00e8137010e082c19e803507621f943f487e10fc61e9c3c287650fa62174123809501062fa404f904704660dfc5508059222602e411c86b5032e0d54010927104da156456287910dad017e2388a84802701548eb8013229600d202ac24700a9004e009808680bb01dc03c801080ab055c0014053877a0152027c267155d0126088803e806f03bc1ab939e8047005c0198147120e05140d2401d8046173c00e4023800e007404c803700ee008c045807307a214dc02791d700f613ec2738e9f04624c540ee8048809f0414011808b00e60f440278085013201840d68093014e01c405184ed1e0d008e039805300f6475c02780850a8e11c404c801d00ee001c01b84fb1d3e14ec04980230209014e02780850a8e48dc082404f80e60414027807b09f6475c00380370d66140c04c801d00ee1cbc029807101ce122426f80ad0126084c23880c71d31014e027807b09f6475c00380370a5a026400e80771d3e005c567831b00a6120c3978503000e00dc04c856102d6070c41b802328a6024a029d1d722c22d2c1ad846d05d612c2027c5030132007403b8007006e01840498205020a03a405691750eba20c490e94530b3601c2024c01704ee05da015c391001d007600e868f020900765bc8003000e2e0c00e8b750bda00ac54081eb23ae13ec750401d809a08a400e4041815e1d5a00ec43500562a0400e8b6b000e2e0c56d819716f204444e287810f061dd43b1803f841217dc0ba401d80562a041c28adb003a13ec5bc401d809a1cbc21a802b03d600fc3658a8106fe250c007810f0082068c947813f02860c6c0248b7b01860072020c43500562a0410481e3016a05bc5bb877708e21d8c7d08b74807f00fc1c28ada807f2df40018435000e2e0c0158a8104121c7c3598b790332478c1bf800e805700ac5bd804d0bba2d7c33d8149246e14a40038b83086a018456d8003007e11c45ba80cb014617b42dc8aa101fe08e4209844f101620343e3876705fe3e8418d8116807f10d40018b7702d2047a015c04d0d02054468f82190bba029c1af8357001e1ce40d6813501de221c6d182f680531a3c08c40238452015a00fcde90cb2379200ac401122d004e00784d301a9004606685cf0675003e00780d3001a03c2007c013001e004468584710022001c5ae801116a6004c0078011041a15c45a740138006004600780070022173c03f804f0e4201dc00a8013011e0cf40b184fb00e5004e007820d02be018491b8013018a14a41928106802b003c03b800700fe08342838131132e1b7c04781df00c206fc0624011802204c419e83250b9e004e04785dd0181004600784710b9e01dc007800700fe317c059400f812e173c21f400d8052479c1da821d0e6a2b3c00688f7001e00448eb838b05160dec01f8013025a07fc2ce4013a3ae109423681ff024900461da821d0e6a032447b868f0756057c0c5818d1d260f2c0a580690d521a9c6c582cf005618b44bf826706920af415b812c801f0ed410e8735159e479c094806508e20744006838b051613f402080de801b0ed43e786a6800f003400385510196018c006c3930026001c2a485510e560e5400780151f1a0e941fe914d2a4e15dc0068011093e1da409980fd01f5))) (q (q (ReplayFast.packedGroup 5 0x394a003c00b000e001400080371a5211c405b40379822000c01b4007800604941da800b000a0004003872f04520e5c22b925314ca34a477081ed0c1a169c1bb403180ba0042017c0070aad009e097849a804b001400182bb1c4639946b08ea0803f00140018e0b1bea37ec6b08e048033001400182c08013001c0fc9252800b00143198019003d00160028019001e00241da8053071a0a2c1bd81f300724ada002c019000a18cc00fc00905e6006c9464005803e00640048017004a0c141818301000a011407c8211139a1d148e0825911160eea002c01f003200941808003005e0014013402f8006007c00c80250602003c1688015004f00441a98526804b00241ae80a706b5007e00c800f0012014c022822a80330b6c1c5801705c60dfc00086450032095c9784019800627642708010802b000c1348e0e801300241708015076a005c00c94411a520d740c082850e5e04ea00cc015076a0024170801900c20e141b182e51db5006600482e1002a02241a98000802b00241708003002a0dec145838d1d624adc01c857f0022162c8af89d8802b002417080192246005200cc01700060024170801905020c3401e83a10111006600b8aa11c12000c0924015801e000c74782cd1ec1002600483b5002a0b8c00185270012005431982e30006006469493a7118d0066004800306020d4c00889a100061062004c015000606341718633276e006400483b7002200341458e270cd626ba004c01500060634171800f003a0044198800912c2103401a4015803e009416d800f000600bc8b880151162112420780031d1e4f2c12e8e1f0832179a012c01f004e0b6c00782690049009e00f82db001e000c018819122361e5489b8025005e45c401382d11e1a40f4025824505e21ce486d83c501da410482b402785b6003c0179171000600c40c8911b0f2a0094474841f004e3d42017c003017d009e89b82db009616c412282f10e723e0c2f48f5e804b000c70b82d11d09007e35380008013013c001c055007e00940558001003e221c24e802500120d9c028863f05be006c6c5806122361e54211801d0636009401f80270fc62174004800304420e5c4a1802f246e14a4434811b127e1abc2eb892d0559014600f803f001e0bdc4458367110e1cbc223401f800200fc012801f00a2015a00fc6a7001e024400f829680af00947498d9302b900fe024803f00ab004c012403f871600fc00b80571542016c11b8000807f0094000872f1b5a48dc35484531c4a1302012c011001301a401f802502a60022012d1d7007e009400b801d0662003c00090431b260a24028c05b046d00fe01f8049a3ae) (ReplayFast.packedGroup 4 0x8e0d98013076a0af41ad8003008e005c13b80270502093418384cf039e071a00cc00b22b6006c15e83b5000e0014001839712860854017803b04d202ec71040158012004c005800500062d6c8da8015003647ec03083b5002e0af4002850b0e1e0a248958018802b000c009800b16b60ed400b82bd000a0d740a781a100660c2421c40098026002c1da801704ee0af400280030b4e00248ad835b00361a7c34e8023036600ac7258865002a4194013402b8b4e0a1c4834027845a00140018e4b10ca07540154023876a005c00283970046507c8cf814480130af400583b5000a000c02191b500c2002200ec0070195004e003801301960042009c01100260074010c041001d007615e801100c2001c1da8003008e00448da80050012086410d84f08027004c008400b800a000c13484d0800f002c003800d000600440009237031a114c013400b8016003c00380050006000400e8e2700421324895401d8016001c0088001001e00140018021003a085c1dc8f3101b10076001800f000a00840008017159e3042005c00700150036001826704d200d2005c00f0006000405380110062003401a83310039001e00382e905ce000c88982bd0b3245e43cd884f001609dc0008357069a004402e8177004a00dc8959490806f000c1ff9197080a)) (q (ReplayFast.packedGroup 3 0x19c417b4007876a000c005800707661e8c10992ef16964d140e4829c800f0024003400b8012001415e80890012001415e8003002200c470685cf026500260008003014e0eca003cda9000b003c024800f05b60b9c174804d04ee00140108030800b000c6fb8e3d02ee38ec7158e0d0f5638a2001c0090022001400380030059002600680058012003c1da800b002e09dc173800322260ba42cc91790f36213c0188005000600940bb801f232e395c7278d611c21002e01080098012004c005915b13ae1a7c90f8fd880270af41da8ee100170074004c013000e000c0058009002a456c00c83850046038c00d81d304dd) (q (ReplayFast.packedGroup 1 0x1a004cc110051000e00187a2800f000c45e4005800a001c001800106ce475c05388bd2256108c0908183057a056460893a51a3e125c2b9857f0e72) (ReplayFast.packedGroup 0 0x800723ae001456780090005001e00080050e5e086456780d9014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30512 : (runProg 6 (evenMask 217) (s30512,get4 s30512 0) p30512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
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
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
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
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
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
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h36 h52 h84 h86 h88 h94 h100 h104 h106 h108 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s30512 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3666,(R (R Z7260 u82 82) u108 108),(R u1 Z8 1)⟩,⟨(R (R u79 Z757 79) u111 111),Z4759,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5575,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u127 Z2837 127),(R Z6722 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z189 u100 100),Z3876,Z7611,(R Z189 u100 100)⟩,⟨(R u88 Z1161 88),(R Z4926 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z5809,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u127 Z3050 127),Z6844,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4164 u106 106),(R Z7833 u108 108),(R u65 Z449 65)⟩,⟨Z1369,Z5118,Z1369,Z1369⟩,⟨(R Z2265 u48 48),(R Z6070 u70 70),(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨(R u63 Z3242 63),(R Z6992 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z603,Z4482,Z603,Z603⟩,⟨(R u94 Z1532 94),(R Z5266 u84 84),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2532 113),(R (R Z6342 u85 85) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3454,Z7129,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3704,Z7322,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4783 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,Z5641,Z1897,Z1897⟩,⟨(R u49 Z2914 49),Z6744,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z258,(R Z3982 u84 84),(R Z7655 u108 108),Z258⟩,⟨Z1242,Z4980,Z1242,Z1242⟩,⟨Z2135,Z5836,Z2135,Z2135⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z6876 u108 108) u118 118),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z483,(R Z4218 u84 84),Z483,Z483⟩,⟨Z1397,Z5162,Z1397,Z1397⟩,⟨(R Z2343 u111 111),Z6131,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3268 63),(R (R Z7014 u70 70) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4548,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5297 u84 84) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),Z6539,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3498,Z7159,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3749,Z7369,(R u65 Z63 65)⟩,⟨Z926,Z4850,Z926,Z926⟩,⟨Z1933,Z5724,Z1933,Z1933⟩,⟨Z2966,Z6767,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z335 79),Z4046,Z7733,(R u79 Z335 79)⟩,⟨Z1291,Z5028,Z1291,Z1291⟩,⟨Z2152,Z5959,Z2152,Z2152⟩,⟨(R u127 Z3154 127),(R (R Z6899 u70 70) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4334,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1413,(R Z5211 u84 84),Z1413,Z1413⟩,⟨(R Z2370 u48 48),(R Z6198 u82 82),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3322,(R Z7045 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R Z696 u30 30),Z4646,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5478,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6595 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3566,(R (R Z7183 u82 82) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3832,Z7569,(R u65 Z127 65)⟩,⟨(R u52 Z979 52),Z4889,(R u52 Z979 52),(R u52 Z979 52)⟩,⟨(R Z2002 u40 40),(R Z5789 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2995,Z6812,Z2995,Z2995⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4110,(R Z7762 u108 108),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u94 Z1320 94),(R (R Z5066 u84 84) u106 106),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2235,(R Z6022 u118 118),Z2235,Z2235⟩,⟨Z3209,(R Z6931 u70 70),Z3209,Z3209⟩⟩,⟨⟨Z567,Z4402,Z567,Z567⟩,⟨(R Z1445 u84 84),(R Z5238 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6246,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3394,Z7095,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z734 15),Z4726,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1765,(R Z5535 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2743 113),(R Z6674 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3614,(R Z7228 u82 82),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3672,(R (R Z7270 u82 82) u118 118),(R u1 Z16 1)⟩,⟨(R u15 Z763 15),Z4767,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5586,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u127 Z2847 127),(R (R Z6729 u70 70) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3881,(R (R Z7625 u108 108) u118 118),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1181 u85 85),(R Z4931 u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2090,Z5816,Z2090,Z2090⟩,⟨(R u127 Z3061 127),(R Z6851 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z459,Z4182,(R Z7842 u118 118),Z459⟩,⟨Z1376,Z5139,Z1376,Z1376⟩,⟨Z2318,(R (R Z6083 u70 70) u108 108),Z2318,Z2318⟩,⟨(R u127 Z3250 127),(R Z6997 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4520,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u94 Z1536 94),(R Z5279 u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2536 113),Z6418,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3460,(R Z7135 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,Z7333,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4806 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1912,Z5661,Z1912,Z1912⟩,⟨(R u49 Z2927 49),(R (R Z6749 u82 82) u85 85),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z270 u22 22),Z4002,(R Z7665 u118 118),(R Z270 u22 22)⟩,⟨Z1257,Z4989,Z1257,Z1257⟩,⟨Z2140,(R Z5842 u106 106),Z2140,Z2140⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6883 u118 118),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z491,(R Z4230 u84 84),Z491,Z491⟩,⟨Z1401,Z5167,Z1401,Z1401⟩,⟨Z2348,(R Z6150 u108 108),Z2348,Z2348⟩,⟨(R u127 Z3292 127),(R Z7026 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4594 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5305 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),Z6554,(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3517,(R (R Z7165 u108 108) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3769,(R Z7397 u118 118),Z88⟩,⟨Z940,Z4857,Z940,Z940⟩,⟨Z1943,(R Z5735 u106 106),Z1943,Z1943⟩,⟨Z2978,Z6775,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z344 79),Z4066,Z7740,(R u79 Z344 79)⟩,⟨Z1298,(R Z5036 u106 106),Z1298,Z1298⟩,⟨Z2156,(R Z5970 u85 85),Z2156,Z2156⟩,⟨(R u127 Z3165 127),(R (R Z6904 u70 70) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4358,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1420,(R Z5220 u84 84),Z1420,Z1420⟩,⟨(R u112 Z2377 112),(R Z6211 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3326,(R Z7052 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u94 Z707 94),(R Z4664 u106 106),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5491 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u52 Z2656 52),Z6607,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3577,(R (R Z7190 u82 82) u85 85),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z141,Z3849,Z7588,Z141⟩,⟨(R u52 Z986 52),Z4903,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u104 Z2009 104),Z5794,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3012 u106 106),Z6819,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4122 u84 84),(R Z7774 u118 118),(R u1 Z411 1)⟩,⟨(R u94 Z1327 94),(R Z5071 u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6030 u70 70),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u94 Z3216 94),(R Z6962 u70 70),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z580,Z4422,Z580,Z580⟩,⟨Z1465,(R Z5246 u84 84),Z1465,Z1465⟩,⟨(R u49 Z2516 49),(R Z6274 u108 108),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3412,Z7101,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z739 15),(R Z4734 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u36 Z1774 36),Z5540,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2764,(R Z6686 u108 108),Z2764,Z2764⟩,⟨Z3618,(R (R Z7233 u82 82) u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R Z7282 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),(R Z4772 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5606,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨Z2855,(R Z6733 u85 85),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z201 1),Z3895,(R Z7632 u118 118),(R u1 Z201 1)⟩,⟨(R u88 Z1217 88),(R Z4959 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2107,(R Z5821 u106 106),Z2107,Z2107⟩,⟨(R u52 Z3073 52),(R Z6858 u108 108),(R u52 Z3073 52),(R u52 Z3073 52)⟩⟩,⟨⟨Z472,(R Z4198 u84 84),Z472,Z472⟩,⟨Z1388,Z5143,Z1388,Z1388⟩,⟨Z2328,(R (R Z6095 u70 70) u118 118),Z2328,Z2328⟩,⟨(R u127 Z3256 127),(R Z7003 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4528 u106 106),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5284 u84 84),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨Z2541,(R Z6442 u118 118),Z2541,Z2541⟩,⟨Z3465,(R Z7140 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,Z7339,(R u1 Z38 1)⟩,⟨(R Z886 u22 22),Z4817,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1920,(R Z5692 u106 106),Z1920,Z1920⟩,⟨(R u113 Z2946 113),(R Z6755 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4018,(R Z7676 u118 118),(R u15 Z305 15)⟩,⟨Z1265,Z5009,Z1265,Z1265⟩,⟨Z2144,(R Z5851 u106 106),Z2144,Z2144⟩,⟨(R u63 Z3126 63),(R Z6888 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z502,(R Z4246 u84 84),Z502,Z502⟩,⟨Z1405,(R Z5175 u106 106),Z1405,Z1405⟩,⟨Z2356,(R Z6162 u118 118),Z2356,Z2356⟩,⟨(R u127 Z3297 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z669,Z4610,Z669,Z669⟩,⟨(R Z1629 u30 30),(R Z5312 u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6566,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3536,(R Z7172 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3794,(R (R Z7429 u85 85) u108 108),(R u1 Z102 1)⟩,⟨(R Z964 u84 84),Z4874,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1951 104),Z5740,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2984,(R Z6781 u85 85),Z2984,Z2984⟩⟩,⟨⟨Z354,Z4080,(R Z7746 u118 118),Z354⟩,⟨Z1308,Z5045,Z1308,Z1308⟩,⟨Z2189,Z5991,Z2189,Z2189⟩,⟨Z3182,(R (R Z6909 u70 70) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z545 79),Z4371,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1427,(R Z5227 u84 84),Z1427,Z1427⟩,⟨(R u112 Z2388 112),(R Z6219 u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3352,Z7058,Z3352,Z3352⟩⟩,⟨⟨(R u94 Z716 94),(R Z4672 u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u36 Z1723 36),Z5510,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u52 (R u36 Z2667 36) 52),(R Z6622 u118 118),(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩,⟨Z3585,(R Z7215 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3861,Z7593,(R u36 Z150 36)⟩,⟨Z1038,Z4912,Z1038,Z1038⟩,⟨(R u112 (R u104 Z2058 104) 112),(R Z5799 u106 106),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R Z3016 u106 106),(R Z6824 u108 108),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u1 Z423 1),Z4138,(R Z7796 u118 118),(R u1 Z423 1)⟩,⟨Z1341,Z5094,Z1341,Z1341⟩,⟨Z2246,(R Z6038 u70 70),Z2246,Z2246⟩,⟨(R u63 Z3232 63),(R Z6972 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z588,(R Z4442 u106 106),Z588,Z588⟩,⟨(R u94 Z1480 94),(R Z5255 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2524 49),Z6291,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3432,Z7109,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z744 79),(R Z4744 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,Z5557,Z1808,Z1808⟩,⟨(R Z2776 u22 22),(R Z6710 u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3635,(R Z7248 u82 82),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R Z7289 u82 82),(R u65 Z25 65)⟩,⟨(R u112 (R u79 Z791 79) 112),(R (R Z4777 u84 84) u106 106),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z1892,Z5623,Z1892,Z1892⟩,⟨(R (R Z2883 u24 24) u40 40),Z6739,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3947 u106 106),(R Z7647 u108 108),(R u65 Z238 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4970,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2130 u106 106),Z5826,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u52 Z3091 52),(R Z6869 u108 108),(R u52 Z3091 52),(R u52 Z3091 52)⟩⟩,⟨⟨Z478,(R Z4210 u84 84),Z478,Z478⟩,⟨Z1393,Z5157,Z1393,Z1393⟩,⟨Z2338,(R Z6103 u82 82),Z2338,Z2338⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7008 u70 70),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4536,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1553,(R (R Z5292 u84 84) u106 106),Z1553,Z1553⟩,⟨(R u52 (R u49 Z2545 49) 52),Z6477,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3491,(R Z7147 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3742,Z7354,(R u1 Z42 1)⟩,⟨Z917,Z4825,Z917,Z917⟩,⟨Z1929,(R Z5718 u106 106),Z1929,Z1929⟩,⟨(R u113 Z2955 113),(R Z6760 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4028,(R Z7681 u108 108),(R u15 Z320 15)⟩,⟨Z1286,(R Z5022 u106 106),Z1286,Z1286⟩,⟨Z2148,(R Z5935 u108 108),Z2148,Z2148⟩,⟨(R u63 Z3140 63),(R Z6893 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z509 u106 106),Z4318,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1409,Z5181,Z1409,Z1409⟩,⟨Z2366,(R Z6182 u82 82),Z2366,Z2366⟩,⟨Z3318,(R Z7040 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z689,Z4628,Z689,Z689⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5455,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2610 49),Z6579,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,(R Z7178 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R Z7460 u85 85),(R u65 Z116 65)⟩,⟨Z969,(R Z4883 u106 106),Z969,Z969⟩,⟨(R (R Z1975 u70 70) u118 118),Z5745,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2989,Z6806,Z2989,Z2989⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4094 u106 106),(R Z7757 u118 118),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1314 u30 30),(R Z5060 u84 84),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2214,(R Z6010 u108 108),Z2214,Z2214⟩,⟨(R Z3200 u30 30),(R (R Z6916 u70 70) u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4393 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1439,(R Z5232 u84 84),Z1439,Z1439⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6230 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3378,(R Z7066 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z728 15),Z4692,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5521,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2706 49),(R Z6654 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3594,(R Z7221 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3868,Z7599,(R u36 Z161 36)⟩,⟨Z1141,Z4919,Z1141,Z1141⟩,⟨(R u112 (R u104 Z2065 104) 112),Z5804,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u63 Z3025 63),Z6839,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4148,(R (R Z7810 u108 108) u118 118),(R u65 Z440 65)⟩,⟨Z1361,(R Z5108 u106 106),Z1361,Z1361⟩,⟨(R u36 Z2256 36),(R Z6062 u70 70),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3237 63),(R (R Z6977 u70 70) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z593,Z4462,Z593,Z593⟩,⟨(R u94 Z1527 94),(R (R Z5261 u84 84) u106 106),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2528 113),(R Z6314 u85 85),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3437,Z7114,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z749 79),(R Z4751 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1814 u100 100),Z5564,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2815 63),(R Z6715 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3642,(R Z7253 u82 82),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3668,(R (R Z7263 u82 82) u118 118),(R u1 Z9 1)⟩,⟨(R u15 Z759 15),Z4760,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1822 36),Z5579,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2840 127),(R Z6723 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3878,(R Z7618 u108 108),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1162 88),(R Z4928 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2083,Z5810,Z2083,Z2083⟩,⟨(R u127 Z3051 127),(R Z6846 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4168,(R (R Z7835 u108 108) u118 118),(R u65 Z450 65)⟩,⟨Z1370,(R Z5120 u106 106),Z1370,Z1370⟩,⟨Z2295,(R Z6071 u70 70),Z2295,Z2295⟩,⟨(R u63 Z3247 63),(R Z6993 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z605,(R Z4486 u106 106),Z605,Z605⟩,⟨(R u94 Z1533 94),(R Z5267 u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2533 113),Z6402,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3455,Z7131,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3706,(R Z7327 u108 108),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4800,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1901,Z5650,Z1901,Z1901⟩,⟨(R u49 Z2920 49),(R Z6746 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z262,Z3990,Z7659,Z262⟩,⟨Z1247,Z4982,Z1247,Z1247⟩,⟨Z2137,Z5837,Z2137,Z2137⟩,⟨(R Z3119 u116 116),(R Z6877 u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z484,(R Z4219 u84 84),Z484,Z484⟩,⟨Z1398,Z5163,Z1398,Z1398⟩,⟨(R Z2344 u111 111),Z6138,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3271 63),(R Z7015 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4550,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5300 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),Z6546,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3500,(R Z7161 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,Z7371,(R u65 Z65 65)⟩,⟨Z934,Z4851,Z934,Z934⟩,⟨Z1934,Z5729,Z1934,Z1934⟩,⟨Z2971,Z6769,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z340 79),Z4050,(R Z7736 u108 108),(R u79 Z340 79)⟩,⟨Z1292,(R Z5029 u106 106),Z1292,Z1292⟩,⟨Z2153,(R Z5962 u82 82),Z2153,Z2153⟩,⟨(R u127 Z3162 127),(R Z6900 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4342 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1414,(R Z5213 u84 84),Z1414,Z1414⟩,⟨(R Z2372 u48 48),(R Z6202 u82 82),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3323,(R Z7047 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R Z697 u30 30),(R Z4652 u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5481 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),Z6598,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3572,(R Z7184 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3842,(R Z7573 u108 108),(R u65 Z128 65)⟩,⟨(R u52 Z980 52),Z4892,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u104 Z2004 104),Z5790,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3002,Z6814,Z3002,Z3002⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4116,(R Z7764 u118 118),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u94 Z1321 94),(R Z5067 u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6023 u118 118),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u94 Z3210 94),(R (R Z6934 u70 70) u85 85),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z573,Z4410,Z573,Z573⟩,⟨(R Z1446 u84 84),(R (R Z5240 u84 84) u106 106),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z6254,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3395,Z7097,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z735 15),Z4730,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1770 36),Z5536,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6675 u108 108),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3615,(R Z7229 u82 82),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3674,(R Z7271 u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z764 15),(R Z4769 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5599,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R u127 Z2849 127),(R Z6730 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z194,Z3882,(R Z7626 u108 108),Z194⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4934 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2102,(R Z5817 u106 106),Z2102,Z2102⟩,⟨(R u127 Z3062 127),(R Z6854 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z463,Z4186,(R (R Z7844 u108 108) u118 118),Z463⟩,⟨Z1377,Z5140,Z1377,Z1377⟩,⟨Z2319,(R Z6086 u70 70),Z2319,Z2319⟩,⟨(R u127 Z3252 127),(R (R Z6999 u70 70) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4522,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z5280 u84 84),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 Z2537 113),(R Z6430 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3462,Z7136,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3719,Z7335,Z35⟩,⟨(R u113 (R u65 Z857 65) 113),Z4807,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1913,(R Z5673 u106 106),Z1913,Z1913⟩,⟨(R u49 Z2932 49),(R Z6751 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z272 u22 22),Z4006,Z7666,(R Z272 u22 22)⟩,⟨Z1259,Z5003,Z1259,Z1259⟩,⟨Z2141,(R Z5844 u106 106),Z2141,Z2141⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z6884 u70 70) u82 82),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z496,(R Z4232 u84 84),Z496,Z496⟩,⟨Z1402,Z5170,Z1402,Z1402⟩,⟨Z2353,(R Z6151 u108 108),Z2353,Z2353⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z7027 u70 70) u108 108),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4596 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1606,(R Z5306 u84 84),Z1606,Z1606⟩,⟨Z2594,Z6555,Z2594,Z2594⟩,⟨Z3522,(R Z7166 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,(R Z7411 u85 85),(R u1 Z91 1)⟩,⟨Z941,Z4868,Z941,Z941⟩,⟨Z1944,(R Z5736 u106 106),Z1944,Z1944⟩,⟨Z2980,(R Z6777 u118 118),Z2980,Z2980⟩⟩,⟨⟨(R u79 Z346 79),Z4070,Z7742,(R u79 Z346 79)⟩,⟨Z1302,(R Z5037 u106 106),Z1302,Z1302⟩,⟨Z2157,Z5978,Z2157,Z2157⟩,⟨(R u127 Z3166 127),(R (R Z6905 u70 70) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4362,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1423,(R Z5222 u84 84),Z1423,Z1423⟩,⟨(R u112 Z2378 112),(R (R Z6214 u82 82) u108 108),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3327,(R Z7053 u85 85),Z3327,Z3327⟩⟩,⟨⟨(R u94 Z709 94),(R Z4666 u106 106),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5492 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u52 (R u36 Z2664 36) 52),(R Z6611 u108 108),(R u52 (R u36 Z2664 36) 52),(R u52 (R u36 Z2664 36) 52)⟩,⟨Z3578,(R (R Z7193 u82 82) u85 85),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z146,Z3854,Z7589,Z146⟩,⟨(R u52 Z990 52),(R Z4904 u84 84),(R u52 Z990 52),(R u52 Z990 52)⟩,⟨(R u104 Z2010 104),Z5795,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3013,Z6820,Z3013,Z3013⟩⟩,⟨⟨(R u1 Z414 1),(R Z4123 u84 84),(R Z7782 u108 108),(R u1 Z414 1)⟩,⟨Z1330,(R Z5072 u84 84),Z1330,Z1330⟩,⟨(R Z2241 u111 111),(R Z6031 u70 70),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u94 Z3219 94),(R (R Z6966 u70 70) u108 108),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z581,Z4426,Z581,Z581⟩,⟨(R Z1470 u30 30),(R Z5247 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2518 49),Z6278,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3417,(R Z7102 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z741 15),Z4737,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1782,Z5541,Z1782,Z1782⟩,⟨Z2765,(R Z6687 u108 108),Z2765,Z2765⟩,⟨Z3619,(R Z7234 u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R (R (R Z7285 u82 82) u108 108) u118 118),(R u65 Z22 65)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4773 u84 84),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1871,Z5607,Z1871,Z1871⟩,⟨Z2859,Z6735,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z206 1),Z3930,Z7643,(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4960,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2108,(R Z5822 u106 106),Z2108,Z2108⟩,⟨(R u52 Z3085 52),Z6859,(R u52 Z3085 52),(R u52 Z3085 52)⟩⟩,⟨⟨Z474,(R Z4199 u84 84),Z474,Z474⟩,⟨Z1389,Z5145,Z1389,Z1389⟩,⟨Z2329,(R Z6098 u70 70),Z2329,Z2329⟩,⟨(R u127 Z3257 127),(R (R Z7004 u70 70) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,Z4530,Z618,Z618⟩,⟨(R u94 (R u86 Z1544 86) 94),(R (R Z5285 u84 84) u106 106),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u52 (R u49 Z2542 49) 52),Z6454,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3467,Z7141,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R Z7341 u118 118),(R u1 Z39 1)⟩,⟨(R Z887 u22 22),(R Z4819 u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1922,Z5700,Z1922,Z1922⟩,⟨(R u113 Z2947 113),(R Z6756 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4022 u106 106),Z7677,(R u15 Z308 15)⟩,⟨Z1282,Z5010,Z1282,Z1282⟩,⟨Z2145,Z5866,Z2145,Z2145⟩,⟨(R u63 Z3127 63),(R Z6889 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z506,(R Z4250 u84 84),Z506,Z506⟩,⟨Z1406,(R Z5176 u106 106),Z1406,Z1406⟩,⟨Z2357,(R Z6163 u118 118),Z2357,Z2357⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7033 u70 70),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z671,Z4614,Z671,Z671⟩,⟨(R (R Z1630 u24 24) u30 30),Z5418,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2607 49),Z6567,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3538,(R (R Z7173 u82 82) u85 85),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R Z7430 u85 85),(R u1 Z104 1)⟩,⟨(R Z965 u84 84),Z4875,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z1952 104),Z5741,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2986,(R Z6784 u85 85),Z2986,Z2986⟩⟩,⟨⟨(R Z374 u24 24),Z4086,Z7747,(R Z374 u24 24)⟩,⟨(R Z1309 u30 30),Z5054,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2191,Z5994,Z2191,Z2191⟩,⟨Z3188,(R (R (R Z6912 u70 70) u82 82) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z550 79),Z4374,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1430,(R (R Z5228 u84 84) u106 106),Z1430,Z1430⟩,⟨(R u112 Z2389 112),(R (R Z6225 u82 82) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3357,Z7060,Z3357,Z3357⟩⟩,⟨⟨(R Z719 u70 70),Z4676,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1737,(R Z5514 u106 106),Z1737,Z1737⟩,⟨(R u52 Z2669 52),(R Z6623 u118 118),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3589,(R Z7217 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z158,Z3863,(R Z7595 u118 118),Z158⟩,⟨(R Z1046 u22 22),(R Z4914 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2059 104),(R Z5800 u106 106),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R Z3017 u106 106),Z6825,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4142,(R Z7803 u108 108),(R u1 Z426 1)⟩,⟨Z1343,(R Z5095 u106 106),Z1343,Z1343⟩,⟨(R u36 Z2250 36),(R (R Z6042 u70 70) u85 85),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3233 63),(R Z6973 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z589,(R Z4444 u106 106),Z589,Z589⟩,⟨(R u94 Z1483 94),(R Z5256 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2525 113),(R Z6298 u85 85),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3433,Z7110,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z745 79),Z4745,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1809,Z5558,Z1809,Z1809⟩,⟨(R Z2778 u22 22),(R Z6711 u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3637,(R Z7249 u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3699,(R (R Z7292 u82 82) u118 118),(R u65 Z26 65)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z4778 u84 84),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1893,(R Z5635 u106 106),Z1893,Z1893⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6740,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3963,Z7648,(R (R Z244 u70 70) u85 85)⟩,⟨Z1235,(R Z4972 u106 106),Z1235,Z1235⟩,⟨(R Z2131 u106 106),Z5827,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3094,Z6870,Z3094,Z3094⟩⟩,⟨⟨Z479,(R Z4211 u84 84),Z479,Z479⟩,⟨Z1394,(R Z5158 u106 106),Z1394,Z1394⟩,⟨Z2339,Z6106,Z2339,Z2339⟩,⟨Z3264,(R Z7010 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z630 15),Z4542,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5293 u84 84) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z6490,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3493,(R Z7150 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3745,(R Z7357 u108 108),(R u1 Z43 1)⟩,⟨Z922,Z4827,Z922,Z922⟩,⟨Z1930,Z5719,Z1930,Z1930⟩,⟨(R u113 Z2956 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4030,(R Z7683 u118 118),(R u79 Z328 79)⟩,⟨Z1287,Z5024,Z1287,Z1287⟩,⟨Z2149,(R Z5954 u70 70),Z2149,Z2149⟩,⟨(R u127 Z3151 127),(R Z6895 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4322,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1410,Z5186,Z1410,Z1410⟩,⟨Z2367,(R Z6186 u82 82),Z2367,Z2367⟩,⟨Z3319,(R Z7041 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R Z692 u30 30),Z4630,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u88 Z1649 88),(R Z5457 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2632 113),(R Z6583 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3560,(R Z7179 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R Z7464 u85 85),(R u65 Z117 65)⟩,⟨Z972,(R Z4886 u106 106),Z972,Z972⟩,⟨Z1977,Z5750,Z1977,Z1977⟩,⟨Z2990,Z6808,Z2990,Z2990⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4096 u106 106),Z7758,(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 Z1315 94),(R Z5062 u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2229,(R Z6011 u108 108),Z2229,Z2229⟩,⟨(R Z3201 u30 30),(R Z6919 u70 70),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4394 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1441 u84 84),(R Z5233 u84 84),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6231 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3380,Z7067,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z730 15),Z4698,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1761 u100 100),Z5530,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2707 49),(R Z6655 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3595,(R (R Z7222 u82 82) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z162,Z3873,Z7604,Z162⟩,⟨Z1142,(R Z4923 u84 84),Z1142,Z1142⟩,⟨(R u112 (R u104 Z2070 104) 112),Z5805,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u63 Z3037 63),Z6840,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4154,(R Z7811 u108 108),(R u65 Z441 65)⟩,⟨Z1363,Z5112,Z1363,Z1363⟩,⟨(R u36 Z2257 36),(R Z6063 u70 70),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u63 Z3238 63),(R Z6978 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z594,Z4466,Z594,Z594⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5262 u84 84),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2529 113),(R Z6318 u85 85),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3439,(R Z7116 u118 118),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z751 79),Z4753,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1815 u100 100),(R Z5569 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2824 63),(R Z6718 u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3649,(R (R Z7255 u82 82) u118 118),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3670,(R Z7264 u82 82),(R u1 Z11 1)⟩,⟨(R u15 Z760 15),(R Z4761 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5584,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u127 Z2841 127),(R (R Z6726 u70 70) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3879,Z7622,(R (R Z191 u84 84) u100 100)⟩,⟨(R u88 Z1165 88),(R Z4929 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2084,Z5814,Z2084,Z2084⟩,⟨(R u127 Z3056 127),Z6847,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4170,(R Z7836 u108 108),(R u65 Z452 65)⟩,⟨Z1371,Z5125,Z1371,Z1371⟩,⟨Z2300,(R Z6078 u70 70),Z2300,Z2300⟩,⟨(R u127 Z3248 127),(R Z6995 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z608,Z4502,Z608,Z608⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5277 u84 84),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2534 113),Z6410,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3456,(R Z7132 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R Z7330 u118 118),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4802,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1906,(R Z5656 u106 106),Z1906,Z1906⟩,⟨(R u49 Z2921 49),Z6747,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z265,Z3994,(R Z7662 u108 108),Z265⟩,⟨Z1248,(R Z4984 u106 106),Z1248,Z1248⟩,⟨Z2138,(R Z5840 u106 106),Z2138,Z2138⟩,⟨(R Z3120 u108 108),(R Z6879 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z486,(R Z4222 u84 84),Z486,Z486⟩,⟨Z1399,Z5164,Z1399,Z1399⟩,⟨(R Z2345 u111 111),Z6139,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3273 63),(R (R Z7022 u70 70) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4552,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5301 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),Z6547,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3506,Z7162,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,Z7376,(R u65 Z70 65)⟩,⟨Z935,Z4853,Z935,Z935⟩,⟨Z1941,(R Z5732 u106 106),Z1941,Z1941⟩,⟨Z2976,Z6773,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z341 79),(R Z4054 u84 84),Z7737,(R u79 Z341 79)⟩,⟨Z1296,Z5030,Z1296,Z1296⟩,⟨Z2154,(R Z5963 u82 82),Z2154,Z2154⟩,⟨(R u127 Z3163 127),(R (R Z6901 u70 70) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4346,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1415,(R (R Z5215 u84 84) u106 106),Z1415,Z1415⟩,⟨Z2373,(R Z6203 u82 82),Z2373,Z2373⟩,⟨Z3324,(R (R Z7048 u82 82) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u94 Z703 94),(R Z4656 u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5488 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2645 u116 116),Z6599,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3574,(R (R Z7186 u82 82) u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,(R Z7576 u118 118),(R u65 Z129 65)⟩,⟨Z984,Z4896,Z984,Z984⟩,⟨(R u104 Z2006 104),Z5791,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3004,(R Z6816 u118 118),Z3004,Z3004⟩⟩,⟨⟨Z406,Z4118,Z7765,Z406⟩,⟨Z1324,(R Z5068 u84 84),Z1324,Z1324⟩,⟨(R (R Z2237 u108 108) u111 111),Z6026,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u94 Z3213 94),(R Z6959 u70 70),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z577,Z4418,Z577,Z577⟩,⟨Z1447,(R Z5244 u84 84),Z1447,Z1447⟩,⟨(R u49 Z2511 49),Z6262,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3397,Z7098,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z737 15),Z4732,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1771 36),Z5537,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2755,(R (R Z6682 u108 108) u118 118),Z2755,Z2755⟩,⟨Z3616,(R Z7230 u82 82),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3679,(R (R Z7278 u82 82) u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),(R Z4770 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1833 36),(R Z5601 u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u127 Z2850 127),(R Z6731 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3885,(R Z7628 u118 118),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4935 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2104,(R Z5818 u106 106),Z2104,Z2104⟩,⟨(R u127 Z3063 127),Z6855,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z465,Z4187,(R Z7845 u108 108),Z465⟩,⟨Z1381,(R Z5141 u106 106),Z1381,Z1381⟩,⟨Z2326,(R Z6087 u70 70),Z2326,Z2326⟩,⟨(R u127 Z3253 127),(R Z7000 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4524,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5282 u84 84),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2538 113),Z6434,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3463,Z7137,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3724,Z7337,(R u1 Z36 1)⟩,⟨Z878,Z4811,Z878,Z878⟩,⟨Z1918,Z5678,Z1918,Z1918⟩,⟨(R u113 Z2940 113),(R Z6752 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,Z4008,(R Z7673 u108 108),Z300⟩,⟨Z1260,(R Z5005 u106 106),Z1260,Z1260⟩,⟨Z2142,(R Z5846 u106 106),Z2142,Z2142⟩,⟨Z3124,(R Z6885 u70 70),Z3124,Z3124⟩⟩,⟨⟨Z497,(R Z4235 u84 84),Z497,Z497⟩,⟨Z1403,(R Z5172 u106 106),Z1403,Z1403⟩,⟨Z2354,Z6154,Z2354,Z2354⟩,⟨(R u127 Z3295 127),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4598,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5310 u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u52 (R u49 Z2595 49) 52),(R Z6562 u118 118),(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,⟨Z3524,(R Z7168 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R Z7422 u85 85),(R u1 Z92 1)⟩,⟨Z960,(R Z4869 u106 106),Z960,Z960⟩,⟨(R Z1946 u40 40),(R Z5737 u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2981,Z6778,Z2981,Z2981⟩⟩,⟨⟨Z349,Z4074,(R Z7743 u108 108),Z349⟩,⟨Z1303,(R Z5039 u106 106),Z1303,Z1303⟩,⟨Z2158,Z5982,Z2158,Z2158⟩,⟨Z3175,(R (R Z6907 u70 70) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z543 79),Z4366,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1424,(R Z5224 u84 84),Z1424,Z1424⟩,⟨Z2382,(R (R Z6215 u82 82) u108 108),Z2382,Z2382⟩,⟨Z3328,Z7055,Z3328,Z3328⟩⟩,⟨⟨Z710,(R Z4668 u106 106),Z710,Z710⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5493 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u52 Z2665 52),Z6614,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3579,(R (R (R Z7197 u82 82) u85 85) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3858,Z7591,(R u36 Z148 36)⟩,⟨(R Z991 u24 24),Z4907,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u104 Z2013 104),(R Z5796 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z3014 u106 106),Z6821,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4130,(R (R Z7789 u108 108) u118 118),(R u1 Z415 1)⟩,⟨(R u94 Z1333 94),Z5091,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u36 Z2244 36),(R (R Z6034 u70 70) u82 82),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u94 Z3222 94),(R Z6967 u70 70),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z586,Z4428,Z586,Z586⟩,⟨(R Z1471 u30 30),(R Z5249 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2521 49),(R Z6286 u118 118),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3418,Z7106,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z742 79),Z4740,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1785,(R Z5552 u106 106),Z1785,Z1785⟩,⟨Z2767,(R Z6695 u118 118),Z2767,Z2767⟩,⟨Z3620,(R (R Z7236 u82 82) u118 118),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R (R Z7286 u82 82) u108 108),(R u65 Z23 65)⟩,⟨(R u79 Z789 79),(R Z4775 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1873,(R Z5618 u106 106),Z1873,Z1873⟩,⟨(R u52 Z2860 52),Z6736,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u1 Z213 1),Z3931,Z7644,(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4966,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2121,Z5823,Z2121,Z2121⟩,⟨(R u52 Z3086 52),(R Z6861 u118 118),(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨Z475,(R Z4202 u84 84),Z475,Z475⟩,⟨Z1390,Z5146,Z1390,Z1390⟩,⟨Z2330,(R Z6099 u70 70),Z2330,Z2330⟩,⟨(R u127 Z3259 127),(R Z7005 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4532,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5289 u84 84),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u52 (R u49 Z2543 49) 52),Z6455,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3488,Z7144,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,Z7342,(R u1 Z40 1)⟩,⟨Z888,Z4823,Z888,Z888⟩,⟨Z1923,Z5705,Z1923,Z1923⟩,⟨(R u113 Z2952 113),(R Z6758 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4024 u106 106),(R Z7678 u108 108),(R u15 Z309 15)⟩,⟨Z1283,Z5011,Z1283,Z1283⟩,⟨Z2146,Z5872,Z2146,Z2146⟩,⟨(R u63 Z3128 63),(R Z6891 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4251 u84 84),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1407,(R Z5177 u106 106),Z1407,Z1407⟩,⟨Z2358,(R Z6170 u82 82),Z2358,Z2358⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7036 u70 70) u118 118),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z676,(R Z4622 u106 106),Z676,Z676⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5429,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2608 49),Z6570,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3540,(R Z7175 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z113,Z3813,(R Z7433 u85 85),Z113⟩,⟨(R Z966 u84 84),Z4878,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1955,Z5742,Z1955,Z1955⟩,⟨Z2987,(R (R Z6788 u85 85) u108 108),Z2987,Z2987⟩⟩,⟨⟨(R Z375 u40 40),Z4088,(R Z7754 u108 108),(R Z375 u40 40)⟩,⟨(R Z1310 u30 30),(R Z5058 u84 84),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2192,Z5999,Z2192,Z2192⟩,⟨Z3194,(R (R Z6913 u70 70) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z551 79),Z4378,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1432,(R Z5229 u84 84),Z1432,Z1432⟩,⟨(R u112 Z2390 112),(R (R Z6226 u82 82) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3372,(R Z7063 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z726 15),Z4684,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1757,Z5518,Z1757,Z1757⟩,⟨Z2700,Z6626,Z2700,Z2700⟩,⟨Z3591,(R Z7218 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3864,Z7596,(R u36 Z159 36)⟩,⟨(R Z1048 u22 22),Z4915,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2060 104),(R Z5801 u106 106),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨Z3018,(R Z6827 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),Z4146,(R Z7806 u118 118),(R u65 Z434 65)⟩,⟨Z1355,Z5104,Z1355,Z1355⟩,⟨(R u36 Z2251 36),(R Z6050 u70 70),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u63 Z3234 63),(R Z6974 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z590,Z4450,Z590,Z590⟩,⟨Z1492,(R Z5259 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2526 113),(R Z6310 u85 85),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3434,Z7112,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z747 79),Z4748,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1812 u100 100),(R Z5559 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2806,(R Z6713 u70 70),Z2806,Z2806⟩,⟨Z3639,(R Z7251 u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3701,(R Z7294 u85 85),(R u65 Z27 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R Z4781 u84 84),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1894,(R Z5636 u106 106),Z1894,Z1894⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6742,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z249,Z3974,(R Z7650 u118 118),Z249⟩,⟨Z1236,Z4976,Z1236,Z1236⟩,⟨(R Z2133 u106 106),Z5830,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3101,Z6873,Z3101,Z3101⟩⟩,⟨⟨Z480,(R Z4212 u84 84),Z480,Z480⟩,⟨Z1395,Z5159,Z1395,Z1395⟩,⟨Z2341,(R Z6111 u85 85),Z2341,Z2341⟩,⟨(R u63 Z3265 63),(R (R Z7011 u70 70) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4544,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5295 u84 84) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6534,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3495,Z7151,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3746,Z7361,(R u1 Z44 1)⟩,⟨Z923,Z4829,Z923,Z923⟩,⟨Z1931,Z5722,Z1931,Z1931⟩,⟨(R u113 Z2958 113),(R Z6763 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4038,Z7684,(R u79 Z331 79)⟩,⟨Z1288,Z5026,Z1288,Z1288⟩,⟨Z2150,(R Z5955 u70 70),Z2150,Z2150⟩,⟨(R u127 Z3152 127),(R (R Z6896 u70 70) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z511 u106 106),Z4326,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1411,Z5190,Z1411,Z1411⟩,⟨Z2368,(R Z6194 u82 82),Z2368,Z2368⟩,⟨Z3320,(R Z7043 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R Z694 u30 30),Z4638,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1659,Z5473,Z1659,Z1659⟩,⟨(R u113 Z2633 113),Z6587,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3561,(R Z7180 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R (R Z7488 u85 85) u118 118),(R u65 Z118 65)⟩,⟨Z973,(R Z4887 u106 106),Z973,Z973⟩,⟨(R Z1999 u40 40),Z5751,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2991,Z6809,Z2991,Z2991⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4098,(R Z7759 u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨Z1317,(R Z5064 u84 84),Z1317,Z1317⟩,⟨Z2230,Z6014,Z2230,Z2230⟩,⟨(R Z3202 u30 30),(R Z6920 u70 70),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z562,(R Z4396 u106 106),Z562,Z562⟩,⟨(R Z1442 u84 84),(R Z5234 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6234 u85 85),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3392,(R Z7070 u85 85),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z731 15),Z4706,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5533,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2719 49),Z6659,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3596,(R (R Z7225 u82 82) u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z172,Z3874,Z7606,Z172⟩,⟨(R Z1153 u24 24),(R Z4924 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z5806,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u127 Z3045 127),Z6842,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4158,(R Z7813 u118 118),(R u65 Z446 65)⟩,⟨Z1364,Z5113,Z1364,Z1364⟩,⟨Z2258,(R Z6066 u70 70),Z2258,Z2258⟩,⟨(R u63 Z3239 63),(R (R Z6980 u70 70) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z599,Z4470,Z599,Z599⟩,⟨(R u94 Z1530 94),(R Z5263 u84 84),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2530 113),(R (R Z6330 u85 85) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3451,Z7117,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z752 79),Z4754,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1817,(R Z5570 u106 106),Z1817,Z1817⟩,⟨(R u63 Z2826 63),(R Z6719 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3661,(R Z7256 u82 82),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R (R Z7267 u82 82) u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),Z4765,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1827 36),Z5585,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u127 Z2846 127),(R Z6727 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3880,(R Z7623 u108 108),(R (R Z192 u84 84) u100 100)⟩,⟨Z1174,(R (R Z4930 u84 84) u106 106),Z1174,Z1174⟩,⟨Z2089,Z5815,Z2089,Z2089⟩,⟨(R u127 Z3057 127),Z6850,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z455,Z4178,Z7839,Z455⟩,⟨Z1375,(R Z5131 u106 106),Z1375,Z1375⟩,⟨Z2316,(R (R Z6082 u70 70) u108 108),Z2316,Z2316⟩,⟨(R u127 Z3249 127),(R (R Z6996 u70 70) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z612,Z4518,Z612,Z612⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z5278 u84 84) u106 106),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2535 113),Z6411,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3458,Z7133,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,Z7331,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4804,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,Z5657,Z1911,Z1911⟩,⟨(R u49 Z2926 49),(R Z6748 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3998,Z7663,(R Z268 u22 22)⟩,⟨Z1254,Z4985,Z1254,Z1254⟩,⟨Z2139,(R Z5841 u106 106),Z2139,Z2139⟩,⟨(R (R Z3121 u108 108) u116 116),Z6880,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z488,(R (R Z4226 u84 84) u106 106),Z488,Z488⟩,⟨Z1400,Z5166,Z1400,Z1400⟩,⟨(R Z2347 u111 111),Z6147,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3291 127),(R Z7023 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4593 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5304 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6551 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3510,(R Z7163 u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3765,(R Z7391 u108 108),(R (R Z87 u70 70) u82 82)⟩,⟨Z936,Z4856,Z936,Z936⟩,⟨Z1942,(R Z5733 u106 106),Z1942,Z1942⟩,⟨Z2977,(R Z6774 u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z343 79),Z4062,(R Z7739 u118 118),(R u79 Z343 79)⟩,⟨Z1297,Z5031,Z1297,Z1297⟩,⟨Z2155,Z5966,Z2155,Z2155⟩,⟨(R u127 Z3164 127),(R (R (R Z6902 u70 70) u82 82) u85 85),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4350,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1416,(R Z5219 u84 84),Z1416,Z1416⟩,⟨(R u112 Z2376 112),(R Z6210 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3325,(R Z7049 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z704,(R Z4663 u106 106),Z704,Z704⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5489 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u52 (R u36 Z2653 36) 52),Z6606,(R u52 (R u36 Z2653 36) 52),(R u52 (R u36 Z2653 36) 52)⟩,⟨Z3575,(R Z7187 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,Z7577,(R u65 Z130 65)⟩,⟨(R u52 Z985 52),Z4901,(R u52 Z985 52),(R u52 Z985 52)⟩,⟨(R u104 Z2007 104),Z5793,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3006,Z6817,Z3006,Z3006⟩⟩,⟨⟨(R u1 Z408 1),(R Z4121 u84 84),(R Z7768 u118 118),(R u1 Z408 1)⟩,⟨(R u94 Z1326 94),(R Z5070 u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6027,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3215,(R Z6961 u70 70),Z3215,Z3215⟩⟩,⟨⟨Z579,Z4420,Z579,Z579⟩,⟨Z1464,(R Z5245 u84 84),Z1464,Z1464⟩,⟨(R u49 Z2515 49),Z6270,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3399,Z7099,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z738 15),Z4733,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u36 Z1772 36),Z5539,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2756,(R (R Z6683 u108 108) u118 118),Z2756,Z2756⟩,⟨Z3617,(R Z7232 u82 82),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R Z7279 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z785 79),(R Z4771 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5602,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u127 Z2852 127),Z6732,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3886,Z7629,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4936 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2105,(R Z5820 u106 106),Z2105,Z2105⟩,⟨Z3071,Z6857,Z3071,Z3071⟩⟩,⟨⟨Z471,(R Z4194 u84 84),(R (R Z7848 u108 108) u118 118),Z471⟩,⟨Z1382,Z5142,Z1382,Z1382⟩,⟨Z2327,(R (R Z6094 u70 70) u118 118),Z2327,Z2327⟩,⟨(R u127 Z3254 127),(R Z7001 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4526 u106 106),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5283 u84 84),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2540 113),Z6435,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3464,Z7139,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,(R Z7338 u108 108),(R u1 Z37 1)⟩,⟨(R Z885 u22 22),Z4815,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1919,(R Z5690 u106 106),Z1919,Z1919⟩,⟨(R u113 Z2943 113),(R Z6754 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4014,Z7674,(R u15 Z302 15)⟩,⟨Z1262,Z5006,Z1262,Z1262⟩,⟨Z2143,(R Z5850 u106 106),Z2143,Z2143⟩,⟨(R u63 Z3125 63),(R (R Z6886 u70 70) u85 85),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z499,(R Z4242 u84 84),Z499,Z499⟩,⟨Z1404,(R Z5173 u106 106),Z1404,Z1404⟩,⟨Z2355,Z6155,Z2355,Z2355⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7030 u70 70) u108 108),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4600,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5311 u84 84),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u52 (R u49 Z2597 49) 52),(R Z6563 u118 118),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3525,Z7169,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,(R Z7424 u85 85),(R u1 Z100 1)⟩,⟨Z961,Z4871,Z961,Z961⟩,⟨(R Z1948 u40 40),Z5738,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2982,(R Z6780 u85 85),Z2982,Z2982⟩⟩,⟨⟨Z353,Z4078,Z7744,Z353⟩,⟨Z1304,(R Z5040 u106 106),Z1304,Z1304⟩,⟨Z2162,Z5990,Z2162,Z2162⟩,⟨Z3177,(R (R Z6908 u70 70) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z544 79),Z4370,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1426,(R Z5226 u84 84),Z1426,Z1426⟩,⟨Z2383,(R Z6218 u82 82),Z2383,Z2383⟩,⟨Z3342,Z7056,Z3342,Z3342⟩⟩,⟨⟨(R u94 Z713 94),(R Z4670 u106 106),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1712,Z5509,Z1712,Z1712⟩,⟨(R u52 (R u36 Z2666 36) 52),Z6615,(R u52 (R u36 Z2666 36) 52),(R u52 (R u36 Z2666 36) 52)⟩,⟨Z3582,(R (R Z7201 u82 82) u85 85),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z149,Z3860,(R Z7592 u108 108),Z149⟩,⟨Z1037,Z4910,Z1037,Z1037⟩,⟨(R Z2029 u111 111),(R Z5797 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3015 u106 106),Z6823,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u1 Z420 1),Z4134,(R Z7790 u108 108),(R u1 Z420 1)⟩,⟨(R Z1338 u82 82),Z5093,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2245,(R (R Z6035 u70 70) u82 82),Z2245,Z2245⟩,⟨(R Z3224 u118 118),(R Z6970 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z587,Z4434,Z587,Z587⟩,⟨(R u94 Z1479 94),(R (R Z5251 u84 84) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2522 49),Z6290,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3420,Z7108,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z743 79),Z4742,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1791,Z5556,Z1791,Z1791⟩,⟨(R Z2775 u22 22),Z6698,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3632,(R Z7237 u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R (R Z7288 u82 82) u118 118),(R u65 Z24 65)⟩,⟨(R u79 Z790 79),(R Z4776 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1879,Z5622,Z1879,Z1879⟩,⟨(R u52 Z2870 52),Z6738,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u65 Z233 65),Z3943,Z7646,(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4968,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2128,Z5825,Z2128,Z2128⟩,⟨Z3087,Z6862,Z3087,Z3087⟩⟩,⟨⟨Z476,(R Z4206 u84 84),Z476,Z476⟩,⟨Z1392,Z5147,Z1392,Z1392⟩,⟨Z2331,(R Z6102 u82 82),Z2331,Z2331⟩,⟨(R u127 Z3261 127),(R (R Z7007 u70 70) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4534,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1549 94),(R Z5290 u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u52 (R u49 Z2544 49) 52),(R Z6474 u108 108),(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3489,Z7146,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,Z7353,(R u1 Z41 1)⟩,⟨(R Z889 u22 22),Z4824,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1924,Z5717,Z1924,Z1924⟩,⟨(R u113 Z2953 113),(R (R Z6759 u82 82) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z317 15),Z4026,(R (R Z7680 u108 108) u118 118),(R u15 Z317 15)⟩,⟨Z1285,Z5021,Z1285,Z1285⟩,⟨Z2147,Z5915,Z2147,Z2147⟩,⟨(R u63 Z3137 63),(R Z6892 u70 70),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z508 u106 106),Z4314,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1408,Z5178,Z1408,Z1408⟩,⟨Z2365,(R (R Z6175 u82 82) u85 85),Z2365,Z2365⟩,⟨Z3317,(R Z7037 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z682,(R Z4624 u106 106),Z682,Z682⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5436 u106 106),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2609 49),Z6571,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3542,(R Z7176 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3814,(R Z7452 u85 85),(R u65 Z115 65)⟩,⟨(R Z967 u84 84),Z4881,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1961 104),Z5744,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2988,(R Z6792 u85 85),Z2988,Z2988⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4090,Z7755,(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1311 u30 30),(R Z5059 u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2212,Z6007,Z2212,Z2212⟩,⟨(R Z3199 u30 30),(R (R (R Z6915 u70 70) u82 82) u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z555 79),Z4390,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1436,(R Z5230 u84 84),Z1436,Z1436⟩,⟨(R Z2399 u106 106),(R (R Z6227 u82 82) u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3375,Z7064,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z727 15),Z4688,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5519,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2705 49),Z6627,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3593,(R Z7219 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3866,Z7597,(R u36 Z160 36)⟩,⟨Z1129,Z4918,Z1129,Z1129⟩,⟨(R u112 (R u104 Z2064 104) 112),Z5802,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u63 Z3024 63),Z6828,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4147,(R Z7808 u108 108),(R u65 Z437 65)⟩,⟨Z1356,Z5106,Z1356,Z1356⟩,⟨Z2252,(R Z6051 u70 70),Z2252,Z2252⟩,⟨(R u63 Z3235 63),(R Z6976 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z591,Z4458,Z591,Z591⟩,⟨(R Z1499 u85 85),(R Z5260 u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2527 113),(R Z6311 u85 85),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3436,(R Z7113 u108 108),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z748 79),Z4749,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1813 u100 100),Z5563,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2814 63),(R (R Z6714 u70 70) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3641,(R (R Z7252 u82 82) u108 108),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3703,(R Z7306 u85 85),(R u65 Z28 65)⟩,⟨Z811,(R Z4782 u84 84),Z811,Z811⟩,⟨Z1896,(R Z5637 u106 106),Z1896,Z1896⟩,⟨Z2912,(R Z6743 u108 108),Z2912,Z2912⟩⟩,⟨⟨Z256,Z3978,Z7651,Z256⟩,⟨Z1241,Z4977,Z1241,Z1241⟩,⟨(R Z2134 u106 106),Z5835,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3110,(R Z6874 u108 108),Z3110,Z3110⟩⟩,⟨⟨Z481,(R Z4217 u84 84),Z481,Z481⟩,⟨Z1396,Z5160,Z1396,Z1396⟩,⟨(R Z2342 u111 111),Z6130,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3266 63),(R Z7012 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4546,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5296 u84 84) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6535,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3496,(R Z7158 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3747,(R Z7365 u108 108),(R u1 Z45 1)⟩,⟨Z924,Z4836,Z924,Z924⟩,⟨Z1932,Z5723,Z1932,Z1932⟩,⟨Z2965,(R Z6764 u85 85),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),Z4042,(R Z7687 u118 118),(R u79 Z334 79)⟩,⟨Z1290,Z5027,Z1290,Z1290⟩,⟨Z2151,Z5958,Z2151,Z2151⟩,⟨(R u127 Z3153 127),(R Z6897 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,Z4328,Z512,Z512⟩,⟨Z1412,Z5192,Z1412,Z1412⟩,⟨(R Z2369 u48 48),(R Z6195 u82 82),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3321,(R Z7044 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R Z695 u30 30),Z4642,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5474 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6594 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3563,(R Z7182 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,Z7568,(R u65 Z126 65)⟩,⟨(R u52 Z974 52),(R Z4888 u106 106),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R Z2001 u40 40),Z5752,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2992,Z6810,Z2992,Z2992⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4100,(R (R Z7761 u108 108) u118 118),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1318,(R Z5065 u84 84),Z1318,Z1318⟩,⟨Z2231,Z6015,Z2231,Z2231⟩,⟨(R Z3203 u30 30),(R (R Z6927 u70 70) u108 108),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z565,Z4398,Z565,Z565⟩,⟨Z1443,(R Z5236 u84 84),Z1443,Z1443⟩,⟨(R u112 (R u104 Z2494 104) 112),Z6242,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨Z3393,(R Z7072 u85 85),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z732 15),Z4722,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1763 u106 106),Z5534,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2738 113),(R Z6666 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3613,(R Z7226 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3875,(R Z7607 u108 108),(R Z188 u84 84)⟩,⟨(R Z1154 u24 24),(R Z4925 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u112 (R u104 Z2076 104) 112),Z5808,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u127 Z3049 127),(R Z6843 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4162 u106 106),(R Z7817 u118 118),(R u65 Z447 65)⟩,⟨Z1366,Z5116,Z1366,Z1366⟩,⟨(R u36 Z2262 36),(R Z6067 u70 70),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u63 Z3241 63),(R Z6981 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z602,Z4472,Z602,Z602⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5265 u84 84),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u113 Z2531 113),(R Z6335 u85 85),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,Z7128,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z754 79),Z4757,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1820 36),(R Z5571 u106 106),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u127 Z2834 127),(R Z6721 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3665,(R Z7257 u82 82),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30512 ok30512)
