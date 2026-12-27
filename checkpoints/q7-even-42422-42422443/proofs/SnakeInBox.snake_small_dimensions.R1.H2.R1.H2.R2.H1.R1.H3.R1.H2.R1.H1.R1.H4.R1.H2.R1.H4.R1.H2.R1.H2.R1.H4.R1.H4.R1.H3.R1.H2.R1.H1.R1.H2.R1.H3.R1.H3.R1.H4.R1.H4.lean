import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s22949 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 127554691580040) (lf 1008901980485681198) (lf 127554691580040) (lf 127554691580040)) (node (lf 131956429430990) (lf 105015708942384) (lf 131956429430990) (lf 131956429430990)) (node (lf 17248952529) (lf 1044936275599491120) (lf 17248952529) (lf 17248952529))) (node (node (lf 13624254603) (lf 864791194952532022) (lf 13624254603) (lf 13624254603)) (node (lf 16443220117) (lf 9298276011418640646208) (lf 16443220117) (lf 16443220117)) (node (lf 999917328870719638) (lf 1004413780866187334) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315284664) (lf 8117477227315245695044) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537312389) (lf 1008923977362178134) (lf 10537312389) (lf 10537312389)) (node (lf 139100906021021) (lf 860264503768612872) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135028616763703452) (lf 936825693676011532) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8657969249)) (node (node (lf 1826971) (lf 7084333443002902364200) (lf 1826971) (lf 1826971)) (node (lf 581641) (lf 1044957719029415956) (lf 581641) (lf 581641)) (node (lf 16040911047) (lf 882803388063301668) (lf 16040911047) (lf 16040911047)) (lf 3211577))) (node (node (node (lf 1335435) (lf 878304192388087836) (lf 1335435) (lf 1335435)) (node (lf 8633913991695749628042) (lf 9298276001523035996206) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8043744303020015894674) (lf 1004411580500721714) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224480056519836713138) (lf 936859778536783920) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 1116999922454822970) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 1117012562409111628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104575551798932480008470554) (lf 990907373118521426) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 68727329235005)) (node (node (lf 101165137297544) (lf 1117024659922944112) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564855) (lf 945860934235734024) (lf 1564855) (lf 1564855)) (node (lf 140752589668572) (lf 7748479264659274694668) (lf 140752589668572) (lf 140752589668572)) (lf 3285391)) (node (node (lf 1400995) (lf 8264979106917989695528) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 122609640030244) (lf 129207314800843) (lf 129207314800843)) (node (lf 9150666052579048063144) (lf 990906273405468708) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 819747502097350696) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664227982) (lf 7822284280641524072506) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852499029) (lf 1044940129259290680) (lf 7852499029) (lf 7852499029)) (node (lf 16712114389) (lf 9002902918560800620594) (lf 16712114389) (lf 16712114389))) (node (node (lf 13959807112) (lf 1135012670153392192) (lf 13959807112) (lf 13959807112)) (node (lf 16711688377) (lf 9150566958536455831630) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057755) (lf 882780298319003656) (lf 68725987057755) (lf 68725987057755)) (lf 16980353213)) (node (node (lf 14698111115) (lf 8264925057125391384604) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 860290892316508172) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1098959680723877908) (lf 1925351) (lf 1925351)) (lf 3391773)) (node (node (lf 6715398561535624495238) (lf 1116985074618302504) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132458639373) (lf 882796792805621798) (lf 51132458639373) (lf 51132458639373)) (node (lf 2072811) (lf 7674674288259443916838) (lf 2072811) (lf 2072811)) (lf 3359067))) (node (node (node (lf 7305658333200028598407) (lf 864786796906020910) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550856883) (lf 1135012667535753280) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 909834883244310596) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 8560172059089269456956) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 954876383787122766) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 8855446079352376918102) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 7231970428395444469768) (lf 68725718556701) (lf 68725718556701)) (lf 2056431)) (node (node (lf 121508719730843) (lf 1116978477548535836) (lf 121508719730843) (lf 121508719730843)) (node (lf 5839052807) (lf 860280997248581652) (lf 5839052807) (lf 5839052807)) (node (lf 7852564517) (lf 882796790993436708) (lf 7852564517) (lf 7852564517)) (lf 3195179)) (node (node (lf 31339370061861) (lf 9150666016837537234984) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092566125265038) (lf 1099000915765919782) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911023) (lf 6936777505910978658346) (lf 16040911023) (lf 16040911023)) (lf 3285391)))) (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 9150512897748741242926) (lf 1400875) (lf 1400875)) (node (lf 50033618214931) (lf 122608700391472) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679251) (lf 909830483788398640) (lf 7852679251) (lf 7852679251))) (node (node (lf 7453250302387237781643) (lf 1008906383028650038) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134152768077972) (lf 1080977167783411788) (lf 134152768077972) (lf 134152768077972)) (node (lf 6510272597) (lf 1044943978019749958) (lf 6510272597) (lf 6510272597)) (node (lf 2056315) (lf 9002956971651933814852) (lf 2056315) (lf 2056315))) (node (node (lf 1237139) (lf 1135024766928781398) (lf 1237139) (lf 1237139)) (node (lf 16980123837) (lf 1004393985495842824) (lf 16980123837) (lf 16980123837)) (node (lf 778331) (lf 846753699786522636) (lf 778331) (lf 778331)) (lf 17249050865)) (node (node (lf 1564815) (lf 7895990182247599030312) (lf 1564815) (lf 1564815)) (node (lf 5436383241) (lf 105014769303588) (lf 5436383241) (lf 5436383241)) (node (lf 15503777959) (lf 936849882931986468) (lf 15503777959) (lf 15503777959)) (lf 3506491))) (node (node (node (lf 1089541) (lf 107212853313564) (lf 1089541) (lf 1089541)) (node (lf 1548429) (lf 7822284278442500816950) (lf 1548429) (lf 1548429)) (node (lf 1744981) (lf 990889780932476978) (lf 1744981) (lf 1744981)) (node (lf 13724936103172250681444) (lf 1098992666072973360) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1433743) (lf 927847087293972544) (lf 1433743) (lf 1433743)) (node (lf 1515577) (lf 1135030259721961548) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 1098993770618060882) (lf 138003542139091) (lf 138003542139091)) (lf 14020102025498824769596)) (node (node (lf 12349243528) (lf 6420223628153316507676) (lf 12349243528) (lf 12349243528)) (node (lf 96716463925156082222497824) (lf 1044909887320743944) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 876645) (lf 8117477196528920117260) (lf 876645) (lf 876645)) (lf 3293449)) (node (node (lf 10773348921001831055364) (lf 864783492532666408) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053955576127045770) (lf 127556167467044) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1117024664621449384) (lf 801731996492890150) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3260747))) (node (node (node (lf 1105927) (lf 92369916100648) (lf 1105927) (lf 1105927)) (node (lf 62126769446959) (lf 9150539925943575281722) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852433429) (lf 882808887433527356) (lf 7852433429) (lf 7852433429)) (node (lf 9298276040563618513108) (lf 7453367412465659838520) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5570207763) (lf 116553870311459) (lf 5570207763) (lf 5570207763)) (node (lf 16711688377) (lf 8265105231896812109908) (lf 16711688377) (lf 16711688377)) (node (lf 51133398294557) (lf 747672308155727880) (lf 51133398294557) (lf 51133398294557)) (lf 1056863)) (node (node (lf 33537051025429) (lf 7822257242551085383708) (lf 33537051025429) (lf 33537051025429)) (node (lf 1663171) (lf 1004413776973873164) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 7231970434992514236436) (lf 1990891) (lf 1990891)) (lf 3490079)) (node (node (lf 8486322024707295297670) (lf 7896161319033439420456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465414) (lf 909832139229970470) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 138554573144292) (lf 7674692302657953431590) (lf 138554573144292) (lf 138554573144292)) (lf 3539291))) (node (node (node (lf 11342520455) (lf 927837191689322542) (lf 11342520455) (lf 11342520455)) (node (lf 16308986035) (lf 8855392024062220468288) (lf 16308986035) (lf 16308986035)) (node (lf 990909030104334484) (lf 945863686705791044) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528306077753) (lf 7748524327043827548220) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1243039678052057092) (lf 963886879429279828) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738222026781) (lf 8855446081551400173658) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890977949) (lf 8560172030501967134728) (lf 123709890977949) (lf 123709890977949)) (lf 2023647)) (node (node (lf 990878240020267148) (lf 8265096193911231774748) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 963883583311200390) (lf 860290892853379092) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638241477) (lf 1044926379994693668) (lf 15638241477) (lf 15638241477)) (lf 3326251)) (node (node (lf 57728185999397) (lf 7822239238048180518958) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750412365) (lf 882810541734133802) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 9002857878166480322602) (lf 62129454063665) (lf 62129454063665)) (lf 3506545)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 10994736874783047434250) (lf 9150539919346505515054) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605092925651) (lf 120952655151152) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846332147) (lf 891820483057057840) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887797112474035109892) (lf 878307492936286266) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339772796967) (lf 1008922871206674508) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967255) (lf 1004417079669555274) (lf 8120967255) (lf 8120967255)) (node (lf 16980599003) (lf 9002920943954426413126) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 1117012567442522202) (lf 12282159251) (lf 12282159251)) (node (lf 16980091037) (lf 860288693024784392) (lf 16980091037) (lf 16980091037)) (node (lf 1827035) (lf 990868890009862156) (lf 1827035) (lf 1827035)) (lf 17249018081)) (node (node (lf 6509830173) (lf 7084369471799921393704) (lf 6509830173) (lf 6509830173)) (node (lf 860241) (lf 105015977410596) (lf 860241) (lf 860241)) (node (lf 66528037642281) (lf 936856480001851428) (lf 66528037642281) (lf 66528037642281)) (lf 3408193))) (node (node (node (lf 1409392645) (lf 981874339434151964) (lf 1409392645) (lf 1409392645)) (node (lf 26941189349391) (lf 1116992771199696950) (lf 26941189349391) (lf 26941189349391)) (node (lf 5704933397) (lf 860290895269298232) (lf 5704933397) (lf 5704933397)) (node (lf 139104933028083) (lf 7231952437086679138354) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892968591) (lf 981890282822516800) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023593) (lf 8265096221399022469198) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675210) (lf 1099000919389798492) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139105067049149)) (node (node (lf 6107389979) (lf 7822176177757792567324) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268019740704) (lf 1099000913752653832) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 942183) (lf 1044916484390027284) (lf 942183) (lf 942183)) (lf 3293453)) (node (node (lf 30239724216359) (lf 8043645199630836695080) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132727140427) (lf 105014500917286) (lf 51132727140427) (lf 51132727140427)) (node (lf 1958123) (lf 936839987327270950) (lf 1958123) (lf 1958123)) (lf 3408207))) (node (node (node (lf 4765048839) (lf 1008898686447255592) (lf 4765048839) (lf 4765048839)) (node (lf 1369155862660497448) (lf 8855419042361449857082) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 64327135043605) (lf 990895278490615868) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 8560181064089500958776) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403094675) (lf 119859854393420) (lf 10403094675) (lf 10403094675)) (node (lf 67624059232299) (lf 9150566961834990714964) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555767885) (lf 8560036922513145774088) (lf 53332555767885) (lf 53332555767885)) (lf 974943)) (node (node (lf 51131384569877) (lf 7822284264148849655836) (lf 51131384569877) (lf 51131384569877)) (node (lf 97926681115943859833552900) (lf 1004423672578670604) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 8117450179329202356244) (lf 1990819) (lf 1990819)) (lf 3227941)) (node (node (lf 22542605918217) (lf 9298113868637915480104) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967755) (lf 1004418176765280294) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449731119) (lf 7674755353052736733222) (lf 7449731119) (lf 7449731119)) (lf 3473761))) (node (node (node (lf 1384585) (lf 1008901984982138926) (lf 1384585) (lf 1384585)) (node (lf 12416606357) (lf 9150548936441364922432) (lf 12416606357) (lf 12416606357)) (node (lf 1098999269653250196) (lf 990899676537126980) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775554793) (lf 8117477222917199183932) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1220755) (lf 1008922877850550356) (lf 1220755) (lf 1220755)) (node (lf 1423172670715281436) (lf 9150666047623862812768) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 139103322218709) (lf 8560199052099731406856) (lf 139103322218709) (lf 139103322218709)) (lf 9445859000902036996286)) (node (node (lf 778273) (lf 8265105201110486532124) (lf 778273) (lf 778273)) (node (lf 5436399685) (lf 1004410478975811604) (lf 5436399685) (lf 5436399685)) (node (lf 1892455) (lf 1044928579017981988) (lf 1892455) (lf 1892455)) (lf 3162419)) (node (node (lf 57727649128457) (lf 9150422825756193669166) (lf 57727649128457) (lf 57727649128457)) (node (lf 6510223437) (lf 1004413778987139114) (lf 6510223437) (lf 6510223437)) (node (lf 13577380161132323012656) (lf 882803388063301680) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3309941)))) (node (node (node (node (lf 1204359) (lf 756694358065217564) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 9150566940944269787182) (lf 12550758539) (lf 12550758539)) (node (lf 133605361377491) (lf 860288695843356722) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 1044942872669356080) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246853) (lf 963877535123947578) (lf 10537246853) (lf 10537246853)) (node (lf 65424633258023) (lf 1008923970718318668) (lf 65424633258023) (lf 65424633258023)) (node (lf 991317) (lf 1098989372571549770) (lf 991317) (lf 991317)) (node (lf 16846250203) (lf 9003002015344788996178) (lf 16846250203) (lf 16846250203))) (node (node (lf 10134659209) (lf 1117015863829921888) (lf 10134659209) (lf 10134659209)) (node (lf 516151) (lf 891817738707189768) (lf 516151) (lf 516151)) (node (lf 6510223393) (lf 7231952416195958210572) (lf 6510223393) (lf 6510223393)) (lf 17248821441)) (node (node (lf 319523) (lf 8855256902879259574312) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 122608834625572) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 1044943972181000228) (lf 136905372803303) (lf 136905372803303)) (lf 3522881))) (node (node (node (lf 4630683653) (lf 1116999920441557020) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122137102) (lf 8265123229802647207990) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135158341) (lf 909832140437930040) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662549) (lf 7748515314347014651954) (lf 16443662549) (lf 16443662549))) (node (node (lf 14026907785) (lf 1080969474624847936) (lf 14026907785) (lf 14026907785)) (node (lf 1515703) (lf 9150548944137946316878) (lf 1515703) (lf 1515703)) (node (lf 9224371956382669815962) (lf 8559955857719852957704) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249050813)) (node (node (lf 14698127515) (lf 9297915703657241051164) (lf 14698127515) (lf 14698127515)) (node (lf 140750441922748) (lf 1004393985764278284) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925349) (lf 882786895388868628) (lf 1925349) (lf 1925349)) (lf 3277077)) (node (node (lf 88858040197222780681601030) (lf 9298023796645367906344) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132458688525) (lf 1004403883113906214) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943787) (lf 6936777503711955402790) (lf 16040943787) (lf 16040943787)) (lf 3162451))) (node (node (node (lf 13355835527) (lf 1116999921246863400) (lf 13355835527) (lf 13355835527)) (node (lf 63225878470707) (lf 963875879145537600) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704470319301) (lf 891820491177246788) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880279) (lf 7453367414664683094076) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 131954482479180) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 9150666041026793046100) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555702301) (lf 891787497708060680) (lf 53332555702301) (lf 53332555702301)) (lf 2105583)) (node (node (lf 85837127663781805736280084) (lf 9298023790048298139676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1026937276495052932) (lf 105013292859412) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852597349) (lf 9003001981259928535060) (lf 7852597349) (lf 7852597349)) (lf 3162407)) (node (node (lf 57727649128487) (lf 8265123222106065813544) (lf 57727649128487) (lf 57727649128487)) (node (lf 113813078204559) (lf 1044940128051331110) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 8560226090190170095654) (lf 16175194287) (lf 16175194287)) (lf 3260771))) (node (node (node (lf 5033517067) (lf 1116988376039227438) (lf 5033517067) (lf 5033517067)) (node (lf 16443138197) (lf 9150593972437638709312) (lf 16443138197) (lf 16443138197)) (node (lf 5839052823) (lf 1044957722250641476) (lf 5839052823) (lf 5839052823)) (node (lf 141303956283577) (lf 7453376426261984362564) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14295474325) (lf 1117009268907638868) (lf 14295474325) (lf 14295474325)) (node (lf 1548475) (lf 105015977697340) (lf 1548475) (lf 1548475)) (node (lf 1135030266232520916) (lf 7231790286609372577804) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8658067521)) (node (node (lf 86441664369572614215221262) (lf 9150593952646429409308) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 663623) (lf 945837291984273428) (lf 663623) (lf 663623)) (node (lf 16040927463) (lf 114354578391076) (lf 16040927463) (lf 16040927463)) (lf 3309875)) (node (node (lf 128104447402121) (lf 8265006131814288850990) (lf 128104447402121) (lf 128104447402121)) (node (lf 132506252353743) (lf 1044940128319766570) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194321) (lf 846777889042399280) (lf 16175194321) (lf 16175194321)) (lf 3408249))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 1044936279962468488) (lf 1080959575597350958) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1728595) (lf 105015977410608) (lf 1728595) (lf 1728595)) (node (lf 141303419314385) (lf 1098979471933243440) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11476885643) (lf 100066497495094) (lf 11476885643) (lf 11476885643)) (node (lf 103366442500244) (lf 954876376337989708) (lf 103366442500244) (lf 103366442500244)) (node (lf 1108007568553951382) (lf 1004417079401119814) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1121531563521933496) (lf 8117504248913009967172) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14295474325) (lf 1080981571400237142) (lf 14295474325) (lf 14295474325)) (node (lf 1581245) (lf 860268901815189512) (lf 1581245) (lf 1581245)) (node (lf 1135030266232471708) (lf 1044912086343516172) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8657969217)) (node (node (lf 1237135) (lf 783718699239850024) (lf 1237135) (lf 1237135)) (node (lf 7047012361) (lf 1099000914557960212) (lf 7047012361) (lf 7047012361)) (node (lf 16040911015) (lf 891810587452260388) (lf 16040911015) (lf 16040911015)) (lf 3277113))) (node (node (node (lf 1335443) (lf 864780749122306076) (lf 1335443) (lf 1335443)) (node (lf 12684976269) (lf 7084387493895012302902) (lf 12684976269) (lf 12684976269)) (node (lf 8929188018558074372242) (lf 1004413779524010034) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 990902974870536240) (lf 2007157) (lf 2007157))) (node (node (lf 5301985295) (lf 1135009371618508858) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 1135026961187029068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 1004423677276291154) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 14020102025499227619388)) (node (node (lf 10067542152) (lf 1117024662070427760) (lf 10067542152) (lf 10067542152)) (node (lf 1564847) (lf 1004418174752014344) (lf 1564847) (lf 1564847)) (node (lf 1153045214564942032) (lf 7305793435686459179020) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293443)) (node (node (lf 1466531) (lf 8855274917277769089064) (lf 1466531) (lf 1466531)) (node (lf 120410416439435) (lf 120959097602084) (lf 120410416439435) (lf 120410416439435)) (node (lf 1080992019110461608) (lf 1044949469739221028) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 837761900606865448) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 8265006138411358617658) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241820693) (lf 1044936275599810616) (lf 6241820693) (lf 6241820693)) (node (lf 139104664461525) (lf 9002956961756329164850) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13959790728) (lf 1135014321366990912) (lf 13959790728) (lf 13959790728)) (node (lf 1515689) (lf 9298140911126400680014) (lf 1515689) (lf 1515689)) (node (lf 53332555816989) (lf 891787497707962376) (lf 53332555816989) (lf 53332555816989)) (lf 9445872513900345000124)) (node (node (lf 14698373275) (lf 8855220867485170778140) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 882810539720867852) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 7231925398996240449556) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 8486322024707362447522) (lf 7822347321140702724136) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12249052440094493458500) (lf 1004410480183771174) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1974501) (lf 8560118003799113007142) (lf 1974501) (lf 1974501)) (lf 3391835))) (node (node (node (lf 1122313) (lf 878307492130979886) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 8265069192104676802624) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206549) (lf 1004413780731969604) (lf 134705007206549) (lf 134705007206549)) (node (lf 9150697582724241866934) (lf 9002893916859104002108) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220629) (lf 963883583041880142) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 9150593984532266614870) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718491165) (lf 8560136001704948105224) (lf 68725718491165) (lf 68725718491165)) (lf 2056415)) (node (node (lf 121506572181645) (lf 1134992876326453276) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834057990151) (lf 105013292957716) (lf 47834057990151) (lf 47834057990151)) (node (lf 6778560549) (lf 909818389160312868) (lf 6778560549) (lf 6778560549)) (lf 3244331)) (node (node (lf 26940786647049) (lf 9298239969427482083368) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092016033906830) (lf 860285396771553322) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 6936804527508742930474) (lf 16040714415) (lf 16040714415)) (lf 3375473)))) (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 32438747488267) (lf 7896161322331974303790) (lf 32438747488267) (lf 32438747488267)) (node (lf 102158438002440724053245970) (lf 122608834625584) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 936852081955274800) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 1080963977066709046) (lf 1155085) (lf 1155085)) (node (lf 134153036513428) (lf 1135020364117164108) (lf 134153036513428) (lf 134153036513428)) (node (lf 712789) (lf 1044943972181205062) (lf 712789) (lf 712789)) (node (lf 8389615707) (lf 9003002007648207601732) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237127) (lf 1008926174237950042) (lf 1237127) (lf 1237127)) (node (lf 1548445) (lf 860280996443275272) (lf 1548445) (lf 1548445)) (node (lf 778327) (lf 882782497342357516) (lf 778327) (lf 778327)) (lf 17249050849)) (node (node (lf 1826959) (lf 8264925063722461151272) (lf 1826959) (lf 1826959)) (node (lf 860229) (lf 12818186276) (lf 860229) (lf 860229)) (node (lf 9076870068535266164902) (lf 1044936275599491108) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277117))) (node (node (node (lf 872488965) (lf 954852741669879836) (lf 872488965) (lf 872488965)) (node (lf 12617859212) (lf 9298023804341949300790) (lf 12617859212) (lf 12617859212)) (node (lf 6241820755) (lf 1004423675128807474) (lf 6241820755) (lf 6241820755)) (node (lf 13724918087124272316500) (lf 1044956066809086000) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1695887) (lf 927848738507571264) (lf 1695887) (lf 1695887)) (node (lf 35737953558569) (lf 1117024657037197388) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439131) (lf 1099000918718709842) (lf 121510733439131) (lf 121510733439131)) (lf 16980599029)) (node (node (lf 1269787) (lf 6715371533333206204444) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288241712) (lf 1044957718224109576) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942181) (lf 747678904554389524) (lf 942181) (lf 942181)) (lf 3178765)) (node (node (lf 10773348921001831055364) (lf 7600923341861002149928) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053962173196812426) (lf 127558314950692) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1925227) (lf 828753594659766310) (lf 1925227) (lf 1925227)) (lf 3342667))) (node (node (node (lf 2617319431) (lf 954855490918711336) (lf 2617319431) (lf 2617319431)) (node (lf 62126769446953) (lf 9298113878533520130106) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327672045637) (lf 1004410481660166204) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 7674728341350577111096) (lf 2023543) (lf 2023543))) (node (node (lf 3422773267) (lf 116561319460940) (lf 3422773267) (lf 3422773267)) (node (lf 16711622825) (lf 8855401042256591503444) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605901) (lf 6789149491433807593480) (lf 68725718605901) (lf 68725718605901)) (lf 1007727)) (node (node (lf 33537319477269) (lf 8264979100320919928860) (lf 33537319477269) (lf 33537319477269)) (node (lf 1728707) (lf 1004417075508805644) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 7748479269057321205780) (lf 1925315) (lf 1925315)) (lf 3522847)) (node (node (lf 1384489) (lf 8265096200508301541416) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 1004413778718703654) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211047) (lf 8117414160427787976742) (lf 7584211047) (lf 7584211047)) (lf 3318163))) (node (node (node (lf 11342520455) (lf 954858789453594670) (lf 11342520455) (lf 11342520455)) (node (lf 16308920467) (lf 9150539929242110165056) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364884) (lf 945863680263340100) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121131065) (lf 8560181066288524214332) (lf 8121131065) (lf 8121131065))) (node (node (lf 10182981046450943836164) (lf 963886881576763476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723839311931) (lf 9150593986731289870426) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766869) (lf 7453376393276635529224) (lf 139103053766869) (lf 139103053766869)) (lf 2023615)) (node (node (lf 990895282651873428) (lf 9150539909450900865052) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1035941177349128326) (lf 846758100181942292) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007269) (lf 1098969576328445988) (lf 2007269) (lf 2007269)) (lf 3359023)) (node (node (lf 57727112224777) (lf 7084387489496965791790) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843434573) (lf 882798991828877354) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577380161132323209296) (lf 8117504234619358806058) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3539313)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 10994736881380117200906) (lf 9298113871936450363438) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 118211795902611) (lf 122610311200816) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662547) (lf 909834881834975280) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537246859) (lf 102265520750650) (lf 10537246859) (lf 10537246859)) (node (lf 31339772796951) (lf 1117009263874179148) (lf 31339772796951) (lf 31339772796951)) (node (lf 991319) (lf 1004418179181199434) (lf 991319) (lf 991319)) (node (lf 16980598971) (lf 8560226107782356140102) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 1135026963804553306) (lf 14429642899) (lf 14429642899)) (node (lf 1564735) (lf 882810539452432392) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 1044912086343614476) (lf 1827031) (lf 1827031)) (lf 17249018049)) (node (node (lf 6510092321) (lf 819747496258879528) (lf 6510092321) (lf 6510092321)) (node (lf 663561) (lf 107764957872164) (lf 663561) (lf 663561)) (node (lf 7584161833) (lf 1044942872669356068) (lf 7584161833) (lf 7584161833)) (lf 3440961))) (node (node (node (lf 2483134469) (lf 1008895937198424092) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060971) (lf 9150539923744552026166) (lf 61026184060971) (lf 61026184060971)) (node (lf 51132995625029) (lf 882810542673657912) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114419) (lf 7231970451485188653106) (lf 16712114419) (lf 16712114419))) (node (node (lf 9597722761) (lf 981891934036115520) (lf 9597722761) (lf 9597722761)) (node (lf 11511308769138242404392) (lf 8855392031758801862734) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8191345281055680184474) (lf 1099005865245966440) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17249050869)) (node (node (lf 10537361555) (lf 8264898035527627112476) (lf 10537361555) (lf 10537361555)) (node (lf 106115624304824) (lf 860268902083624972) (lf 106115624304824) (lf 106115624304824)) (node (lf 942187) (lf 747678905225494548) (lf 942187) (lf 942187)) (lf 3326221)) (node (node (lf 56628540153895) (lf 8265006128515753967656) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 860285396503117862) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056427) (lf 990883183661023270) (lf 2056427) (lf 2056427)) (lf 3457359))) (node (node (node (lf 11208302727) (lf 1080956280485314600) (lf 11208302727) (lf 11208302727)) (node (lf 1369155863667154984) (lf 9298167921729048674362) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 121510330785989) (lf 1044940129527726140) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130791) (lf 7674755362948341383224) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 123156241842252) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 9298140914424935563348) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057749) (lf 828737101985349640) (lf 68725987057749) (lf 68725987057749)) (lf 115457138689183988937637950)) (node (node (lf 51131384569869) (lf 8265006121918684200988) (lf 51131384569869) (lf 51131384569869)) (node (lf 125358554259650) (lf 1044940126306500620) (lf 125358554259650) (lf 125358554259650)) (node (lf 1597603) (lf 9002893894868871446548) (lf 1597603) (lf 1597603)) (lf 3260709)) (node (node (lf 57727112241189) (lf 8265105207707556298792) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300559) (lf 990896932522786854) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194347) (lf 8117477210822571278374) (lf 16175194347) (lf 16175194347)) (lf 3490145))) (node (node (node (lf 1138699) (lf 1008913530592428078) (lf 1138699) (lf 1138699)) (node (lf 16443187379) (lf 9298122889031309770816) (lf 16443187379) (lf 16443187379)) (node (lf 1761367) (lf 1004423676336767044) (lf 1761367) (lf 1761367)) (node (lf 136905775554745) (lf 8117504244514963456060) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14295408787) (lf 1080980469741125716) (lf 14295408787) (lf 14295408787)) (node (lf 1423205656265465914) (lf 105012756471820) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 123709890928797) (lf 8560226073697495678984) (lf 123709890928797) (lf 123709890928797)) (lf 2105473)) (node (node (lf 221199) (lf 8265123215508996046876) (lf 221199) (lf 221199)) (node (lf 581701) (lf 1004411578487455764) (lf 581701) (lf 581701)) (node (lf 7047274567) (lf 97859890708516) (lf 7047274567) (lf 7047274567)) (lf 3195187)) (node (node (lf 57728185999369) (lf 9297996778346138517550) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583965261) (lf 1004418177033715754) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279995991730552880) (lf 936846584397054000) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3342709)))) (node (node (node (node (lf 1335431) (lf 783715955829489692) (lf 1335431) (lf 1335431)) (node (lf 15772115115) (lf 8855446057362144362542) (lf 15772115115) (lf 15772115115)) (node (lf 120410953375891) (lf 860290894866645042) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 1098986069003108400) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155205) (lf 1008908582051905594) (lf 1155205) (lf 1155205)) (node (lf 93696104730989123407855638) (lf 1080981565829988428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 991329) (lf 990906280049344592) (lf 991329) (lf 991329)) (lf 16846119099)) (node (node (lf 12416376981) (lf 1117015865977405536) (lf 12416376981) (lf 12416376981)) (node (lf 516143) (lf 891787499385962504) (lf 516143) (lf 516143)) (node (lf 106390194929471084095471648) (lf 7453313345080875483148) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 9482761497348356702400)) (node (node (lf 352291) (lf 9297978760649094119464) (lf 352291) (lf 352291)) (node (lf 50033081294923) (lf 111063492804644) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803301) (lf 936859778536783908) (lf 136905372803301) (lf 136905372803301)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 1134996726765027356) (lf 4630814725) (lf 4630814725)) (node (lf 855780147877691534) (lf 9150566945342316298294) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 46734814781461) (lf 936853738202202168) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028053) (lf 9002893911361545863218) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9530605704) (lf 1080971125838446656) (lf 9530605704) (lf 9530605704)) (node (lf 136901614297257) (lf 9298122896727891165262) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810525) (lf 747672307484622856) (lf 1810525) (lf 1810525)) (lf 16980549853)) (node (node (lf 12550627475) (lf 6862972507520915324956) (lf 12550627475) (lf 12550627475)) (node (lf 140750441922744) (lf 860280996711710732) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990885) (lf 936830091722620948) (lf 1990885) (lf 1990885)) (lf 3293461)) (node (node (lf 88859811120685952419553314) (lf 963862685006004264) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 51132727140421) (lf 860290894061338662) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846250187) (lf 6936804525309719674918) (lf 16846250187) (lf 16846250187)) (lf 3277139))) (node (node (node (lf 11208417415) (lf 1134999476013858856) (lf 11208417415) (lf 11208417415)) (node (lf 11289920815357227327522) (lf 1008911876090331200) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 117112149942421) (lf 891820484734795844) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880247) (lf 7674728343549600366652) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 136352529055820) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 8265123247394833252438) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057693) (lf 990866690986606600) (lf 68725987057693) (lf 68725987057693)) (lf 2105567)) (node (node (lf 85837127663781805736280076) (lf 954848888547278876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026937276495052932) (lf 122605478903828) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 91262686642212) (lf 7047258181) (lf 7047258181)) (lf 3211559)) (node (node (lf 31338833174537) (lf 8855446054063609479208) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125297862) (lf 1044926379995160614) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 9003056034351061729318) (lf 16040943823) (lf 16040943823)) (lf 3309923))) (node (node (node (lf 9597722763) (lf 1116999921649516590) (lf 9597722763) (lf 9597722763)) (node (lf 12685090965) (lf 9298167925027583557696) (lf 12685090965) (lf 12685090965)) (node (lf 135804116164807) (lf 1098986074036666436) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641238713) (lf 7674737355146901635140) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1220741) (lf 1135023667417153620) (lf 1220741) (lf 1220741)) (node (lf 12685107357) (lf 107764958093380) (lf 12685107357) (lf 12685107357)) (node (lf 1008927827197329564) (lf 747674506507878412) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8658034801)) (node (node (lf 1269911) (lf 9298167905236374257692) (lf 1269911) (lf 1269911)) (node (lf 7047094343) (lf 1004418175557320724) (lf 7047094343) (lf 7047094343)) (node (lf 16577798375) (lf 120952453464100) (lf 16577798375) (lf 16577798375)) (lf 3326259)) (node (node (lf 128105521160329) (lf 9150449847353957941294) (lf 128105521160329) (lf 128105521160329)) (node (lf 15101206735) (lf 1044957720505810986) (lf 15101206735) (lf 15101206735)) (node (lf 132507192074449) (lf 882806686598234160) (lf 132507192074449) (lf 132507192074449)) (lf 3424633))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 1044936279962468488) (lf 1116988373153185838) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 50033618231379) (lf 107764957872176) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011731804368) (lf 882808885621522480) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13624369291) (lf 107214598144054) (lf 13624369291) (lf 13624369291)) (node (lf 134153036562610) (lf 981897974504865868) (lf 134153036562610) (lf 134153036562610)) (node (lf 1108007568553853078) (lf 1004418178912763974) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315186360) (lf 8560226106682844512324) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237015) (lf 1117010366271782998) (lf 1237015) (lf 1237015)) (node (lf 16980123837) (lf 105012487553032) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 7674593209172499939340) (lf 1826911) (lf 1826911)) (lf 8657838145)) (node (node (lf 1564823) (lf 7600842277067709333544) (lf 1564823) (lf 1564823)) (node (lf 663621) (lf 105014500835364) (lf 663621) (lf 663621)) (node (lf 16577781959) (lf 882806686598234148) (lf 16577781959) (lf 16577781959)) (lf 3359035))) (node (node (node (lf 1597587) (lf 878307490923020316) (lf 1597587) (lf 1597587)) (node (lf 1548459) (lf 7822257256844736544822) (lf 1548459) (lf 1548459)) (node (lf 8929206032956583854226) (lf 945860937054306354) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867109) (lf 990906273405468720) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1171595) (lf 105564055633984) (lf 1171595) (lf 1171595)) (node (lf 9076653869361651826838) (lf 1080987063388209228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 1044950575089516626) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 114852675792889672658288700)) (node (node (lf 12349259924) (lf 1135039058432458864) (lf 12349259924) (lf 12349259924)) (node (lf 1581121) (lf 1004423672310235144) (lf 1581121) (lf 1581121)) (node (lf 140752589668560) (lf 7453367388276404027404) (lf 140752589668560) (lf 140752589668560)) (lf 3326211)) (node (node (lf 1315073083908046852) (lf 9150422822457658785832) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1053962173398212802) (lf 120952655151140) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117020816129425576) (lf 1099005860212703268) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162443))) (node (node (node (lf 13221601413) (lf 864783498371137576) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622121) (lf 9150449853951027707962) (lf 35737416622121) (lf 35737416622121)) (node (lf 7852433477) (lf 1098983324787834936) (lf 7852433477) (lf 7852433477)) (node (lf 16980549845) (lf 7305757431078695960632) (lf 16980549845) (lf 16980549845))) (node (node (lf 1204243) (lf 113260637044812) (lf 1204243) (lf 1204243)) (node (lf 16711622825) (lf 8855446074954330406990) (lf 16711622825) (lf 16711622825)) (node (lf 51133398294605) (lf 990866690986508296) (lf 51133398294605) (lf 51133398294605)) (lf 1056891)) (node (node (lf 8043618171440365453450) (lf 7822239228152575868956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 1004410478438940684) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 7305712375291212873748) (lf 1892547) (lf 1892547)) (lf 3522845)) (node (node (lf 8486285992611741450374) (lf 8265069178910537269288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249052440094493458444) (lf 891817740720455718) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 2072817) (lf 7305757421183091310630) (lf 2072817) (lf 2072817)) (lf 3473755))) (node (node (node (lf 1188972292462395396) (lf 95668450983982) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16308953267) (lf 7896161332227578953792) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 936856487451033668) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 7453376421863937851452) (lf 2039929) (lf 2039929))) (node (node (lf 1243008891726479364) (lf 1008919579315667022) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9224227823600260169882) (lf 9298167937122211463254) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890978005) (lf 7305793433487435923464) (lf 123709890978005) (lf 123709890978005)) (lf 2056383)) (node (node (lf 121508719730829) (lf 9150512887853136592924) (lf 121508719730829) (lf 121508719730829)) (node (lf 127008023109831) (lf 860285395295158292) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908965) (lf 936839987327189028) (lf 1908965) (lf 1908965)) (lf 3260715)) (node (node (lf 57727649128485) (lf 9298275998224501112872) (lf 57727649128485) (lf 57727649128485)) (node (lf 1712209) (lf 1004400584847409194) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 7231970447087142141994) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3457393)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994520702000933650442) (lf 8265096203806836424750) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 102158438020455122562727954) (lf 115461539381296) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 990895278289027120) (lf 7718199347) (lf 7718199347))) (node (node (lf 1206980094170578948) (lf 1135007172595253302) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 134153036562580) (lf 963886874261880908) (lf 134153036562580) (lf 134153036562580)) (node (lf 8120885333) (lf 1044957722384859206) (lf 8120885333) (lf 8120885333)) (node (lf 8389615675) (lf 9003056050843736145988) (lf 8389615675) (lf 8389615675))) (node (node (lf 1499287) (lf 1008926176385433690) (lf 1499287) (lf 1499287)) (node (lf 2072765) (lf 105012487651336) (lf 2072765) (lf 2072765)) (node (lf 778319) (lf 909804095509233676) (lf 778319) (lf 778319)) (lf 17249050817)) (node (node (lf 999903581216882830) (lf 9150368779262130241576) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 565257) (lf 105015306240036) (lf 565257) (lf 565257)) (node (lf 1908841) (lf 891820483057057828) (lf 1908841) (lf 1908841)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 954870333855924252) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 927841584031563830) (lf 1433647) (lf 1433647)) (node (lf 5704933445) (lf 1044940128856637490) (lf 5704933445) (lf 5704933445)) (node (lf 13724936101522781798484) (lf 1098999263142838320) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11745222795) (lf 954870336271843392) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023607) (lf 7896161339924160348238) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407855819) (lf 1044957723861254236) (lf 138003407855819) (lf 138003407855819)) (lf 16980599005)) (node (node (lf 3959660571) (lf 6862945485923151052828) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 1098983321566609416) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 827459) (lf 81367081975828) (lf 827459) (lf 827459)) (lf 3244301)) (node (node (lf 1315106069256880132) (lf 7822284270745919422504) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8634058124478159274122) (lf 134153237332004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960491) (lf 846767993437683750) (lf 7449960491) (lf 7449960491)) (lf 3391821))) (node (node (node (lf 2617368583) (lf 963862690173468712) (lf 2617368583) (lf 2617368583)) (node (lf 1369129474381430824) (lf 8265105217603160948794) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 51132995510293) (lf 1004411581171810364) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147447) (lf 8560172056890246201400) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 117660831105100) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 9150548947436481200212) (lf 1531963) (lf 1531963)) (node (lf 51133398229021) (lf 6936723444023752441864) (lf 51133398229021) (lf 51133398229021)) (lf 1007711)) (node (node (lf 33537050976269) (lf 9150422815860589019164) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 945860934504169484) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 7453367392674450538516) (lf 1925283) (lf 1925283)) (lf 3178789)) (node (node (lf 26940786663461) (lf 8855392010868080934952) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929432590) (lf 936853736994242598) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 8560172046994641551398) (lf 7584211023) (lf 7584211023)) (lf 3375457))) (node (node (node (lf 1122437) (lf 963877534318641198) (lf 1122437) (lf 1122437)) (node (lf 8929061901273685835922) (lf 9298113881832055013440) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098995421161226388) (lf 1004418178778546244) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121032761) (lf 7674755365147364638780) (lf 8121032761) (lf 8121032761))) (node (node (lf 1243039678521843716) (lf 981901280086278228) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 68723570860061) (lf 9298167939321234718810) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733455517) (lf 7674737322161552801800) (lf 121510733455517) (lf 121510733455517)) (lf 1958111)) (node (node (lf 990895282651873420) (lf 9298113862040845713436) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1035945575395639430) (lf 1004406080929234964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876165) (lf 93461709930532) (lf 1876165) (lf 1876165)) (lf 3457327)) (node (node (lf 31339370061833) (lf 7822257252446690033710) (lf 31339370061833) (lf 31339370061833)) (node (lf 6510223439) (lf 1004410480452206634) (lf 6510223439) (lf 6510223439)) (node (lf 13577380161132323209264) (lf 8560226092389193351210) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3178869)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 12550791339) (lf 8265105211006091182126) (lf 12550791339) (lf 12550791339)) (node (lf 133605361361107) (lf 127556167467056) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662515) (lf 936856480001851440) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155211) (lf 107214866579514) (lf 1155211) (lf 1155211)) (node (lf 65424767508519) (lf 1135023662652096588) (lf 65424767508519) (lf 65424767508519)) (node (lf 794709) (lf 1004423676739420234) (lf 794709) (lf 794709)) (node (lf 16846315739) (lf 9002956974950468698186) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 1080987066810892384) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 882780300131205128) (lf 532543) (lf 532543)) (node (lf 1827023) (lf 7231925394598193938444) (lf 1827023) (lf 1827023)) (lf 17248952545)) (node (node (lf 1335331) (lf 7822239234749645635624) (lf 1335331) (lf 1335331)) (node (lf 7047094281) (lf 122608700391460) (lf 7047094281) (lf 7047094281)) (node (lf 8121032745) (lf 1098986069003108388) (lf 8121032745) (lf 8121032745)) (lf 3473729))) (node (node (node (lf 4630618117) (lf 1008913529384468508) (lf 4630618117) (lf 4630618117)) (node (lf 25841409253391) (lf 9298113876334496874550) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045651) (lf 1004410481391730744) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664576213) (lf 7748479285549995622450) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14026924173) (lf 1008911880586788928) (lf 14026924173) (lf 14026924173)) (node (lf 1405189058732695592) (lf 8265105228598277226574) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 9224371956933029675162) (lf 1099005860212703327) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224719069)) (node (node (lf 10537361547) (lf 8855193845887406506012) (lf 10537361547) (lf 10537361547)) (node (lf 1153027620231151800) (lf 105012755988492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 8560036929110215540756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178773)) (node (node (lf 30239724199943) (lf 8855301938875533361192) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132458688581) (lf 1004400584578973734) (lf 51132458688581) (lf 51132458688581)) (node (lf 1925323) (lf 1044926379994775590) (lf 1925323) (lf 1925323)) (lf 3490127))) (node (node (node (lf 13355786375) (lf 1080971124227833896) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 9298276008120105762874) (lf 1466419) (lf 1466419)) (node (lf 134705007206611) (lf 1044957721713770556) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130775) (lf 8560226100085774745656) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 123158389325900) (lf 14161191059) (lf 14161191059)) (node (lf 67623924949035) (lf 9150593983432754987092) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555767837) (lf 846751500763267080) (lf 53332555767837) (lf 53332555767837)) (lf 2105595)) (node (node (lf 85835946946058649289785356) (lf 8855301932278463594524) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 116561454579844) (lf 1044957718492545036) (lf 116561454579844) (lf 116561454579844)) (node (lf 8929278100447367282850) (lf 8117513229723985657876) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861)) (node (node (lf 31339370061863) (lf 8855401018067335692328) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405666967751) (lf 990883183862710310) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194343) (lf 8560199068592405823526) (lf 16175194343) (lf 16175194343)) (lf 3514795))) (node (node (node (lf 2885787659) (lf 1080959579020197934) (lf 2885787659) (lf 2885787659)) (node (lf 12685041813) (lf 8265123235300205346880) (lf 12685041813) (lf 12685041813)) (node (lf 5839151175) (lf 1044942878508122180) (lf 5839151175) (lf 5839151175)) (node (lf 136905775456441) (lf 8560226102284798001212) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537312389) (lf 1080980471888609364) (lf 10537312389) (lf 10537312389)) (node (lf 1423205656064114716) (lf 12818571300) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 139103322218653) (lf 8560280116893024223240) (lf 139103322218653) (lf 139103322218653)) (lf 8658067569)) (node (node (lf 778267) (lf 9150566931048665137180) (lf 778267) (lf 778267)) (node (lf 7047012421) (lf 1004413777510744084) (lf 7047012421) (lf 7047012421)) (node (lf 7047274535) (lf 101158828245028) (lf 7047274535) (lf 7047274535)) (lf 3227955)) (node (node (lf 101716168335497) (lf 864786791067549742) (lf 101716168335497) (lf 101716168335497)) (node (lf 62128917192781) (lf 990885382885965866) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577380161131920359472) (lf 990889780730806320) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 819744752848519196) (lf 1597575) (lf 1597575)) (node (lf 15771984011) (lf 9150593962542034059310) (lf 15771984011) (lf 15771984011)) (node (lf 133605092909203) (lf 882810542271004722) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315699) (lf 936857579513495600) (lf 16846315699) (lf 16846315699))) (node (node (lf 1286285) (lf 1008913531397734458) (lf 1286285) (lf 1286285)) (node (lf 101717107957927) (lf 1135024762163740748) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 1004423677142073424) (lf 1794139) (lf 1794139)) (lf 9298289549712696230074)) (node (node (lf 12416376969) (lf 1135030262339436640) (lf 12416376969) (lf 12416376969)) (node (lf 1581247) (lf 1004411577682149384) (lf 1581247) (lf 1581247)) (node (lf 141302345474257) (lf 7674674273965792755724) (lf 141302345474257) (lf 141302345474257)) (lf 3162371)) (node (node (lf 417827) (lf 7084387486198430908456) (lf 417827) (lf 417827)) (node (lf 58829979639883) (lf 114362027737124) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803241) (lf 945866977925742628) (lf 136905372803241) (lf 136905372803241)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 783718705078321192) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664260774) (lf 9150593966940080570422) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 945860937456959544) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980582645) (lf 7453376416366379712562) (lf 16980582645) (lf 16980582645))) (node (node (lf 114358739894408) (lf 1116998271643877440) (lf 114358739894408) (lf 114358739894408)) (node (lf 16711622839) (lf 8265123242996786741326) (lf 16711622839) (lf 16711622839)) (node (lf 53332555817045) (lf 74770012209160) (lf 53332555817045) (lf 53332555817045)) (lf 16980549821)) (node (node (lf 14698111123) (lf 7084333436405832597532) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 860285394758287372) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 990873288056373268) (lf 1876163) (lf 1876163)) (lf 3326229)) (node (node (lf 88859811084653856798556166) (lf 1008898681950797864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 1004406082137194534) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 7231952430489609371686) (lf 15772246187) (lf 15772246187)) (lf 3293523))) (node (node (node (lf 13355901063) (lf 819750800632234030) (lf 13355901063) (lf 13355901063)) (node (lf 11289920813158002606098) (lf 1080969471202000960) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704470319253) (lf 1004411581708681284) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781975) (lf 7748515319844572790844) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 138549404860492) (lf 14161240211) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 8855419057754612645974) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718556749) (lf 1044909887320358920) (lf 68725718556749) (lf 68725718556749)) (lf 2105535)) (node (node (lf 121506572230805) (lf 981870486714155036) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 860278798225293332) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 828753594659684388) (lf 7047258149) (lf 7047258149)) (lf 3227943)) (node (node (lf 57728185999399) (lf 9150593959243499175976) (lf 57728185999399) (lf 57728185999399)) (node (lf 8191291231262545068174) (lf 1044957720237375526) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943791) (lf 846770192460939306) (lf 16040943791) (lf 16040943791)) (lf 3342691))) (node (node (node (lf 10403029131) (lf 1135002774548742190) (lf 10403029131) (lf 10403029131)) (node (lf 16443220153) (lf 9150666030031676768320) (lf 16443220153) (lf 16443220153)) (node (lf 118211661586583) (lf 1098986069003329604) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284712) (lf 8560181070686570725444) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14295408773) (lf 981902379597906006) (lf 14295408773) (lf 14295408773)) (node (lf 16980091067) (lf 120959097626716) (lf 16980091067) (lf 16980091067)) (node (lf 9298167940976811344028) (lf 882782497342259212) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8658034785)) (node (node (lf 1269903) (lf 9298275991627431346204) (lf 1269903) (lf 1269903)) (node (lf 5436399625) (lf 990873288258060308) (lf 5436399625) (lf 5436399625)) (node (lf 15638257863) (lf 127550328537124) (lf 15638257863) (lf 15638257863)) (lf 3359031)) (node (node (lf 101166412513416) (lf 9298023799943902789678) (lf 101166412513416) (lf 101166412513416)) (node (lf 16174948559) (lf 1098983323848310826) (lf 16174948559) (lf 16174948559)) (node (lf 17248952553) (lf 891813885987192880) (lf 17248952553) (lf 17248952553)) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 127555698237576) (lf 8265069182209072152622) (lf 127555698237576) (lf 127555698237576)) (node (lf 63228026216531) (lf 107758515421232) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 891816085010481200) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 981884785264377910) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675520901268) (lf 1008919572671742028) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 9076798001593970114710) (lf 1004423676470984774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410180968632) (lf 8117513256112264724548) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5838921751) (lf 1117010368419266646) (lf 5838921751) (lf 5838921751)) (node (lf 12953559197) (lf 860278797419986952) (lf 12953559197) (lf 12953559197)) (node (lf 794719) (lf 8560036924712169029644) (lf 794719) (lf 794719)) (lf 17249050873)) (node (node (lf 1826967) (lf 7822203205952626606120) (lf 1826967) (lf 1826967)) (node (lf 7047094341) (lf 122606686879780) (lf 7047094341) (lf 7047094341)) (node (lf 16577781927) (lf 891813885987192868) (lf 16577781927) (lf 16577781927)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 89620667269148) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400973) (lf 864791189114060854) (lf 1400973) (lf 1400973)) (node (lf 8929206034056095482002) (lf 990896933328093234) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 1044949469739221040) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171591) (lf 107215269232704) (lf 1171591) (lf 1171591)) (node (lf 9076653868811560468630) (lf 1117015860944044108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 1044957723190165586) (lf 121510733439179) (lf 121510733439179)) (lf 14020102025499227422780)) (node (node (lf 12349259912) (lf 1135043458626453624) (lf 12349259912) (lf 12349259912)) (node (lf 35738222010417) (lf 1044940126038065160) (lf 35738222010417) (lf 35738222010417)) (node (lf 843877) (lf 8117450174931155845132) (lf 843877) (lf 843877)) (lf 3211529)) (node (node (lf 1315106069458231330) (lf 9297996775047603634216) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 981897982089117834) (lf 122610311200804) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117024664621465768) (lf 765703199339659302) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3244363))) (node (node (node (lf 13221666949) (lf 878307491728326696) (lf 13221666949) (lf 13221666949)) (node (lf 62125695688745) (lf 8265096210403906191418) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704818709) (lf 882810542942093372) (lf 5704818709) (lf 5704818709)) (node (lf 16443547861) (lf 7305793459875714990136) (lf 16443547861) (lf 16443547861))) (node (node (lf 3422724115) (lf 113262784528460) (lf 3422724115) (lf 3422724115)) (node (lf 2039993) (lf 9150593980134220103758) (lf 2039993) (lf 2039993)) (node (lf 68725718605909) (lf 1044909887320260616) (lf 68725718605909) (lf 68725718605909)) (lf 1056879)) (node (node (lf 1286173) (lf 7084387479601361141788) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 1004411577950584844) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 7748434233061047418900) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 8486322021408760414342) (lf 9150512894450206359592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523139655) (lf 1004411579695415334) (lf 44535523139655) (lf 44535523139655)) (node (lf 2072805) (lf 7453331373773036159014) (lf 2072805) (lf 2072805)) (lf 3490139))) (node (node (node (lf 1122439) (lf 107214061273134) (lf 1122439) (lf 1122439)) (node (lf 12550824083) (lf 8265096213702441074752) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364932) (lf 1004417079266902084) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121131113) (lf 7674737350748855124028) (lf 8121131113) (lf 8121131113))) (node (node (lf 10182981046450943836164) (lf 1135020366734786638) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548349) (lf 9150666042126304673878) (lf 1548349) (lf 1548349)) (node (lf 139103322218715) (lf 7674728314962298044424) (lf 139103322218715) (lf 139103322218715)) (lf 2023663)) (node (node (lf 846763051944411276) (lf 8043735265026314502172) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035945575865442498) (lf 1004400583371014164) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443580645) (lf 990883183660941348) (lf 16443580645) (lf 16443580645)) (lf 3309867)) (node (node (lf 31338833158153) (lf 6863008546213539004462) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436465229) (lf 860288695306485802) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 8117414162626811232298) (lf 1974385) (lf 1974385)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 10994736881380318601250) (lf 8855392014166615818286) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 120410953392339) (lf 122609640030256) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 1044938474622779440) (lf 16577896691) (lf 16577896691))) (node (node (lf 1207006482449645572) (lf 864793393975787578) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1499191) (lf 981901273039798348) (lf 1499191) (lf 1499191)) (node (lf 794711) (lf 1099000917913403462) (lf 794711) (lf 794711)) (node (lf 8255135803) (lf 8117477228414757322822) (lf 8255135803) (lf 8255135803))) (node (node (lf 1761431) (lf 1080983768276009050) (lf 1761431) (lf 1761431)) (node (lf 16980091037) (lf 860285394489851912) (lf 16980091037) (lf 16980091037)) (node (lf 1843423) (lf 936825693676109836) (lf 1843423) (lf 1843423)) (lf 17249018097)) (node (node (lf 4362346525) (lf 9297942731852075089960) (lf 4362346525) (lf 4362346525)) (node (lf 7046995977) (lf 105015708942372) (lf 7046995977) (lf 7046995977)) (node (lf 8121098345) (lf 909834881834975268) (lf 8121098345) (lf 8121098345)) (lf 3375425))) (node (node (node (lf 4630585349) (lf 963877533110681628) (lf 4630585349) (lf 4630585349)) (node (lf 26941189349415) (lf 1008906378532192310) (lf 26941189349415) (lf 26941189349415)) (node (lf 7852433491) (lf 1044957721042681906) (lf 7852433491) (lf 7852433491)) (node (lf 13724936103172250566740) (lf 1099005860212703280) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11745222791) (lf 963877535526600768) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136297) (lf 8043735292514105196622) (lf 66524279136297) (lf 66524279136297)) (node (lf 120410684874907) (lf 1098999268176199772) (lf 120410684874907) (lf 120410684874907)) (lf 16980598973)) (node (node (lf 6107144219) (lf 7084306414808068325404) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288176160) (lf 1098953083654496264) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 876647) (lf 801722100888141844) (lf 876647) (lf 876647)) (lf 3260685)) (node (node (lf 1368103) (lf 7896071247040891846696) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 860280998456541222) (lf 44535388921925) (lf 44535388921925)) (node (lf 7181262891) (lf 909818389160394790) (lf 7181262891) (lf 7181262891)) (lf 3359055))) (node (node (node (lf 2617434119) (lf 981877088682983464) (lf 2617434119) (lf 2617434119)) (node (lf 11216124835161333678120) (lf 8265123232001670463546) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 64327672045589) (lf 945860937725395004) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 7674737348549831868472) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 119857706909772) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 8265123246295321624660) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 8117315064743311228936) (lf 68725718605853) (lf 68725718605853)) (lf 1007679)) (node (node (lf 51129237020685) (lf 9297996768450533867548) (lf 51129237020685) (lf 51129237020685)) (node (lf 5704884293) (lf 990896930777956364) (lf 5704884293) (lf 5704884293)) (node (lf 1990851) (lf 7748515297854340235284) (lf 1990851) (lf 1990851)) (lf 3195173)) (node (node (lf 31338833174565) (lf 9150539916047970631720) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912858300615) (lf 945860936248999974) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584210991) (lf 8560181054193896308774) (lf 7584210991) (lf 7584210991)) (lf 3408225))) (node (node (node (lf 11342520453) (lf 981880387217866798) (lf 11342520453) (lf 11342520453)) (node (lf 12685090995) (lf 8265105220901695832128) (lf 12685090995) (lf 12685090995)) (node (lf 9003002017000365523092) (lf 990899682979577924) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113643749955258445950943288) (lf 7748542341442337062972) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537312403) (lf 1008922875703066708) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311901) (lf 9150666044325327929434) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053766813) (lf 8560181037701221892104) (lf 139103053766813) (lf 139103053766813)) (lf 1958079)) (node (node (lf 990895282651824268) (lf 8043744272225569259548) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8486466157489704943750) (lf 882810540257738772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443547845) (lf 846770192460890148) (lf 16443547845) (lf 16443547845)) (lf 3244337)) (node (node (lf 57728186064937) (lf 8855274920576303972398) (lf 57728186064937) (lf 57728186064937)) (node (lf 7583965263) (lf 1004411579963850794) (lf 7583965263) (lf 7583965263)) (node (lf 13577312605488242360368) (lf 846774590507466800) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3277173)))) (node (node (node (node (lf 1138823) (lf 95668450910254) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 8265123225404600696878) (lf 11745452171) (lf 11745452171)) (node (lf 120410819158163) (lf 134153237332016) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880275) (lf 990899676335603760) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246859) (lf 954870335869190202) (lf 10537246859) (lf 10537246859)) (node (lf 30239992635415) (lf 981902372551442508) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967253) (lf 1044957722653294666) (lf 8120967253) (lf 8120967253)) (node (lf 16846315707) (lf 8560280153176907939914) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 1080987068958376032) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 1004410478170505224) (lf 516155) (lf 516155)) (node (lf 1843297) (lf 7305712370893166362636) (lf 1843297) (lf 1843297)) (lf 17248952513)) (node (node (lf 303139) (lf 8264961092519480180776) (lf 303139) (lf 303139)) (node (lf 860169) (lf 108864469516324) (lf 860169) (lf 860169)) (node (lf 108807751488355205487820840) (lf 909835981346619428) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3506497))) (node (node (node (lf 2483200005) (lf 1080953531236483100) (lf 2483200005) (lf 2483200005)) (node (lf 61026049810471) (lf 8265105215404137693238) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995624981) (lf 1004411580903374904) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549875) (lf 7305793456577180106802) (lf 16980549875) (lf 16980549875))) (node (node (lf 14026924169) (lf 1008913531800387648) (lf 14026924169) (lf 14026924169)) (node (lf 12416639145) (lf 8855401038958056620110) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029609626) (lf 1099005867393450088) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17249050845)) (node (node (lf 12550643867) (lf 9150341751067296202780) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231151800) (lf 860278797688422412) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 846758097833033748) (lf 1892581) (lf 1892581)) (lf 3227925)) (node (node (lf 56628540203047) (lf 9150449844055423057960) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 860288695038050342) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925291) (lf 1098969576328527910) (lf 1925291) (lf 1925291)) (lf 3539279))) (node (node (node (lf 11208351879) (lf 1116985077504344104) (lf 11208351879) (lf 11208351879)) (node (lf 32439284424723) (lf 927847081589702720) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510330785941) (lf 1098983325056270396) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130743) (lf 7305793462074738245692) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 131952334995532) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 9298167936022699835476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057741) (lf 882780298319101960) (lf 68725987057741) (lf 68725987057741)) (lf 2105591)) (node (node (lf 85837127537679366701088780) (lf 9150449837458353291292) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125357547602052) (lf 1098983321835044876) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876069) (lf 9002956945263654748180) (lf 1876069) (lf 1876069)) (lf 3326245)) (node (node (lf 26940786663433) (lf 9150548923247225389096) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405532717255) (lf 1004423674323501094) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 8117504232420335550502) (lf 16175194319) (lf 16175194319)) (lf 3162467))) (node (node (node (lf 5033271307) (lf 1080971124630487086) (lf 5033271307) (lf 5033271307)) (node (lf 16443220147) (lf 8855446067257749012544) (lf 16443220147) (lf 16443220147)) (node (lf 5839151127) (lf 1044942872669577284) (lf 5839151127) (lf 5839151127)) (node (lf 141303956283625) (lf 9002956967253887303740) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286293) (lf 1117009266760155220) (lf 1286293) (lf 1286293)) (node (lf 1423205656265465884) (lf 105014501302310) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 139103053717661) (lf 666609713886167052) (lf 139103053717661) (lf 139103053717661)) (lf 8658067553)) (node (node (lf 778263) (lf 9298140883638609985564) (lf 778263) (lf 778263)) (node (lf 4765294601) (lf 936853735786283028) (lf 4765294601) (lf 4765294601)) (node (lf 6912794663) (lf 103358119936036) (lf 6912794663) (lf 6912794663)) (lf 3277107)) (node (node (lf 128105521160359) (lf 7822284274044454305838) (lf 128105521160359) (lf 128105521160359)) (node (lf 7584096337) (lf 1004423674591936554) (lf 7584096337) (lf 7584096337)) (node (lf 16175194345) (lf 1044932977064558640) (lf 16175194345) (lf 16175194345)) (lf 3375481)))) (node (node (node (node (lf 1204363) (lf 837759151358033948) (lf 1204363) (lf 1204363)) (node (lf 102816082649227) (lf 9150666020136072118318) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056162730178) (lf 1004410480989077554) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16309182643) (lf 1044943972181000240) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537246853) (lf 1080966176089964602) (lf 10537246853) (lf 10537246853)) (node (lf 7010591510958326464662) (lf 1008926169741606988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278219) (lf 1044957723055947856) (lf 51133398278219) (lf 51133398278219)) (lf 2072701)) (node (node (lf 12416360585) (lf 1135030264486920288) (lf 12416360585) (lf 12416360585)) (node (lf 1564859) (lf 1004413776705437704) (lf 1564859) (lf 1564859)) (node (lf 123709958095056) (lf 7305757406889440149516) (lf 123709958095056) (lf 123709958095056)) (lf 3219847)) (node (node (lf 1368227) (lf 7822257249148155150376) (lf 1368227) (lf 1368227)) (node (lf 99740291233316286277107722) (lf 115461539381284) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117024664621465828) (lf 1044946171204288548) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3260741))) (node (node (node (lf 10000343173) (lf 878297596123529256) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664260750) (lf 864793388137316410) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241820741) (lf 990893079467360312) (lf 6241820741) (lf 6241820741)) (node (lf 16712114405) (lf 7748524321546269409330) (lf 16712114405) (lf 16712114405))) (node (node (lf 13959807116) (lf 1116999922857476160) (lf 13959807116) (lf 13959807116)) (node (lf 1581241) (lf 8855419053356566134862) (lf 1581241) (lf 1581241)) (node (lf 53332555817037) (lf 828737101985251336) (lf 53332555817037) (lf 53332555817037)) (lf 139104664395965)) (node (node (lf 12550627467) (lf 7822203199355556839452) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 860288693293219852) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1044916484390125588) (lf 1876131) (lf 1876131)) (lf 3375389)) (node (node (lf 127005875298439) (lf 1080956277062467624) (lf 127005875298439) (lf 127005875298439)) (node (lf 51132727140365) (lf 882810541465698342) (lf 51132727140365) (lf 51132727140365)) (node (lf 1974507) (lf 7305739406784581795878) (lf 1974507) (lf 1974507)) (lf 3342675))) (node (node (node (lf 13356032135) (lf 837765199141748782) (lf 13356032135) (lf 13356032135)) (node (lf 11289920815357025861650) (lf 1116998268757835840) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134705007206597) (lf 909834889686761540) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781943) (lf 8117450201319434911804) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 138551552344140) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 9150566962934502342742) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51132995575837) (lf 8560117987306438590472) (lf 51132995575837) (lf 51132995575837)) (lf 2056439)) (node (node (lf 103914386186381) (lf 1008892084881031196) (lf 103914386186381) (lf 103914386186381)) (node (lf 5839118407) (lf 1004393986301149204) (lf 5839118407) (lf 5839118407)) (node (lf 7852564549) (lf 846767993437601828) (lf 7852564549) (lf 7852564549)) (lf 3162411)) (node (node (lf 57727112241161) (lf 9298167911833444024360) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125297806) (lf 1098983323579875366) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911055) (lf 936842186350526506) (lf 16040911055) (lf 16040911055)) (lf 3211625))) (node (node (node (lf 11476770955) (lf 837769597188259894) (lf 11476770955) (lf 11476770955)) (node (lf 16443187349) (lf 9298239982621621616704) (lf 16443187349) (lf 16443187349)) (node (lf 1108007568553951430) (lf 1099000917779185732) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445854497302812360888) (lf 7748542345840383574084) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1745045) (lf 1008923975214694486) (lf 1745045) (lf 1745045)) (node (lf 16980091067) (lf 127556167467103) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520860) (lf 909804095509135372) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658034753)) (node (node (lf 1564827) (lf 6862972514117985091624) (lf 1564827) (lf 1564827)) (node (lf 860231) (lf 1004423673115541524) (lf 860231) (lf 860231)) (node (lf 15638257831) (lf 134148203610148) (lf 15638257831) (lf 15638257831)) (lf 3506487)) (node (node (lf 127555698237606) (lf 954858784151928878) (lf 127555698237606) (lf 127555698237606)) (node (lf 16175079633) (lf 105015306240048) (lf 16175079633) (lf 16175079633)) (node (lf 16175145169) (lf 936849882931986480) (lf 16175145169) (lf 16175145169)) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p22949 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcae18a832a86530c541944351867a0d42205c3430815128628484a0894b142425243cb8a1a0f2a3a3c79b0e8d1e663cd879882f31f540bc47438faa1d0a3dac7d50f691e363ea87c6801b1e3400647578f1a1d5a399c78d0e651dee3c6877a8e471f2c39147318f961cc23dec7cb0f791f963f387e48f671f9c3d9476d8fce1db23f0c809100d1f0e40487c28f5b20243d6478790121e1a3ecc8110fb11c9640887248f8320443e047af90221eba3c2c8110f091df6408877c8fbb1f843f7478b8fc21e2a3c1c7e10f051e9e3fa87a68edf1fd43b7472d8fea1cb23c0c8030f011f5e40087d68e3b200438e47b990021ee2369c8130da51f6e40a86d28fb3203c36945358fb214d23ebc7d70a691d2e3ee85348e931f6c29a41798e9205e23a3c74b02f11c963a38178801b1c9400647238e46003238ec71d00193cae023846106b50b5e18b82d685b30c5c16c44a38a12128a1e4c50d07910f3628683cc873f0d041cf440d868610326aac4471aa9175618f85d486b30d141ac4337863a0cda793c19f1e4d3a761a28e9c9e2f144c78b4f2983423caa386c31f0e193c561a58f289dcb1c147724ef38b5e3c52778c3491de13bb630f8ef29dd30d247744ecd867a3b3276bc0551dad3b8e18b8ee29d7f0d247764357868a0d5a753c3451d7d13be2778ea6847b0c8c11e42438646090a1f1c51507c512c628884b086ab0d141aa435b868a0d6a1a9c34506a50eb61a483ac874f0d241d343a586920e921eec51507b90f6e28a83da87c314541f042a186420a82152c32105490a9e19082a6883f0d2c20f42e5863e0b9216fc31f05bd0b7618f82dc838f067c0e341c3833e070a0e4c19f0391109e1a5842688430d2c21041c1833e07021b6c34706d9121e2898486890b144c24244838a26120a14fc321053d0a8e19082a284db068c1364221834208821b7c34706dd0dae1a3836a86cf0d1c1b34369868e0da21d4c34907510eae1a483aa884b0d2c212447f8a2611fa240c51309010cd618e833486670c7419945218a1e148225cc511097112d628884b48967144425944b78a2212da751c3491d45147e287851e8a47143c2914f43868e3d12792c2bd1e85154e1a58f24803b154c00e4f51808a3ac27a7c0470fbd3d36060805703893d2e3f6862a847f07040e38583047d3aee75d825c9e9318ac3d087f09e8f1cec3f84f4580be16241b740ad815e02b40134f438642195c08682a29e8313c42904e0d9a7a38340a68d109e7f10bc22484451a9d108e1a584229d7b0c8c0548ebc9e7b063c174812d02b13cee0a08f39814a063279bc5650b491d163cd87448bab1a4c16f435980820d622e9c5d50ba615523fec321021a0a7a3fdc7fd0ff53cd604e816e9e67354c2188e888847187c2114f3186960d142364f2f826a025c0b34f2d8a260cbc793865d0909108e06f84229e570d242de8554803b151400e81c685c30c7c17047698f1a1da2794c0d50849087e1368027043e04fc1714f2780a6071a792c5110a26107a524c5870b061bc212ec19d04b925ae4b58a4905d229aa386c69305c10cde38683369e470d2c21147298f961ca2790c19f0afe070a171c31f05c53c7e18f869305c53c7609b816c9e37027405f42418646090278cc23d0bbb17842ee85549d030efc1de83b31d013c5e08784829e2b066c03c82128f431f2c3d04f1382f6049a788c0c9006e10f47638f0f9d8603a239dc7cb0e753c3619e83c1029e3b3476f8f0b8f461cf63c6873c9e1315042a1869c865f162419743df8a1e0fec05583de9e0f0c7438c83369e0b1c6419c4f038e1a0ce2780c6f906593bfe3058449018e03a412e87710e693bf61a385150a260dba77dc7190a493be603c82108ee320043b84ef7815602f277ac0ff08e13bce06f842685370c6414d4ee5862a3b92778c081074d1dae408876a82af141c28d81570e831f3c40487409ddf043c09341c5833e0712776c08107510cbe0cf832e86770c7419d4eeb825e1292774c08107553b9e3cb87d38faa1f4a772c19306613b8e347813105ad3b86288831f0d361bc21abc04706ad3b7e22880c701d506ae2ae81aa9dbb020c2a385450a82088476dc13b004d1c9e3a7868790061c9a341c6870dae1a0a76cc1e503513b5e29e853706d53b5621480e8835b065c01981ac9da7065c0d64ed1829e0242767c11903193b362af803908a20d42765c5fd0bee1bc2764c43d019203aa763c56103593b160758ec38ea61ce63f087389d8319c433b86f09d7f01141ab4ebd8bb20902292c50f0a49033e06880cf03193aee3b888010fd93ae61a2856d06ad3ade191823e8f4b14541ef400790021e92000c007000215d40de4eb3800e001475b47df868a3aca3afc8010ebd1eee087818c8e431c843dd471f8e3e1f7a75bc2cf0c16097a3bbc7210eed1d6e3ad88030ee53ad6401875a9d6715bc232835a9d630d142b4835684770c8c11d4eaf868a0d5a756c75b10061d823acc8010eb11d8e3fa87629d57044c08a80268b77144405580a7004e105c25a84b30b760ea2754c10b0212009a19cc31d06713a9e348813909693a962b28604865f017c0e3406f862a0cba034c06900de009a751c13502720eaa0d4c19703513a8636e86d5026e0b82543c3f307ee0fbc5434e9f80ae016c0c64e9d808a0d6a6aac42d087e355274dc1930659) (ReplayFast.packedGroup 6 0x200e5c28029006e3b4c3aa873b10062ecc063844920672e14815c03701d1200e5c280292052200c5e75029863e0c847ccc0df0c3e09b2758c5b50b9128fe2b4901885e70c7c19086070c1209b406f8bce80532d7401482f305022f7c5c2856104f62edc76987530f0628fc5d881e1056928fe179828117be09ec3358bb685e72e1418f832105e62ecc138827901a62edc5ef826d0ac2181c51f80291da61d4c3ee8a618cd618aa014cb85005200ec7588bbe947f0c7c19080d304da187c5e78279085e2f7a179cbbb206609545c2831f06460c742b282f3044e16dc59b8bb1044200cc0398087179228fc7cc87550e62047c1428f4f177e0edc048815305da2f4c35d8a609f332e1476981a50ac207845ef827f176d28fe18f831d147e0ee41db902917a50bce5dd8565206600fc5c2831f03120c745d782cf111e2244115902b1d622efc2b1803b1da61d343a9875f0ee21e2c779821305e62f24005869f0b6a3afc12f85c90c0e3e6430e502b859e15945c2831f063a14a429985ab0b5e2f240408a3f075640d4769803b205540d63a687530ee21e2c12f82f105e603342718bcf094e2f4a819cbb1031202ec5c28b07005a078c0d287530f161d343af8bbb0312089c5d782cf0aca3bcc1798bc90d3e16d475f85c920630ff4060502f858607f2816cbbb064e2ec2815ceaf177d40a67958bbea04f01c41658126a04b0b3c12f5023806e3b0e0748ec30351408636e86eb0d09407e2be836ca03b1834066840aa0373b4c31587dd0ea540660208eaea02f07945d8501583c62ec2809c56906b140463098f14a01f0b1c806c0ff0249402e19083231f4b014c0e04ed987f23e9230ec3fd1db10c5e18b868d0fb108f60d0819f0479186630e8618a0131a34353500784d6038430982889f6f009c0568fb6a00b00dc0d25003821e148436b8484a0031b642924fff87fe3e927fec5b70b913fee0bd84b89f27028c7c94ff9821e048a393c72703513fde0a1869b09693fd638886809fe7029405380269fe31c442904135826a04cc78fc06d00ce009a16bc12d0d1a0b5a17fc2ff1e3d0c1e18383389fdf136c0ad4fed89c63d9a7f5c2bf06653fa6311828a9fcf079c6be4fe589b63d9a7f1c2c10e260cea7f0cfe11fc6362c0f18e009fc707c40f58d749fc3334c66f81e5197d3f7e1818f909ecf0bb47b34fdd9d56121216cc19105b10cce18183329fb71a2c77c40d981ba03640c64fd9882e13fa4bbc4d709b212fc4bb4fd79ee2043413a81249fab135c26c84d112d92946346868b14a13e6e1828f029e8304dc17d81669e3b0c7c09b818c8f1303e409147878f0e1e423bfc1931e811a3e27a8f1c85b304b434784c305b21e240ad45a98fb23e6a2d3c5a70a6e16a2083c1070c9e05e43bf829a81fb03cc07e80269fa7103c2414fc38bc63f0a7e8c7190a413f3e34586a69f9b1e240ac411182220a7a7e5c7b30fa13b8e3c28ee29f93045c2424ef98dee3be27e3c6df09693f161a5834909653f0e05882408e8f1d1c3db4fc1827a06327dfc6d50db23ef625b8fbb82fa1e927dcc74502b51e263a187889ecf04b43468f6702b53ede10b8eb69f6b05f425b4f1181623c427d9c17d01813ec602083549e67064c7994faf814a02fa7d6c70b0a493eae3e187ce9f5301bc0ad8fa78e861e5a7aec70b1eb93e9638a85249f4701b4013813301df03bc0b34f458e163d127c5c12d1f153e860998135004d3e7e08784849f170bb47c54f9d8f861ec27cdc7e30be13e662be85549a23344468583b51a193e5e32c86f09f2b0e6c7c9c5d10795186630c86f09f231c5c19c4f8f9f1e0f041dc8e129f1f385c1db8e229f1b0bbc37c806e9f171a3416c47bb8a261eea7c3c6f91f0d3e2638b86049f0f01bc7c2c6a70fc21e4207ac0f501de009a7c1c40f1e2d011602283549ed71c0c7b54f8189ce14827bfc68f073612927bec0a307993dee34d84b89ef308a40614f778b8615527bac09b012a009a7b9c07101753dc608682a29edf029c0604f6d8b9e09247b5cf550fd217c27b4c6f509c604bc345839b0d4e1e342524f678d4e1d163a2880c9ecb02a478d4f638306048a152c10d05493d8602981c49df33be428d4f5f8afe07127aec4f50a453c062eb80ab0c0a3a9478083e09eb717341e54f598b120db27abc17d01791e363c6880a8d8f1af423845f58dce12122f7c5f50d8e17ba7aac18f0e0601ba7a9c0a91d6d3d1627a85209e831c140374f3b829e34fa78cc0a91e313cce382806f1dcf3b9c28d47eb821a04922f9c7e50be51fa63cc87ea8fa7146c3e987e89e5b02a410a8f198bb23ada788c5e31d6d3c362e882389e0315f42d24d91876e364277fc183024d3be635387e10f9d3bae0ef8d7c9dbf05e43ed4ed98bae0f82763c5d70c09087e0d1821e8b7702942dd423f833e08fa74dc3231e3120560ce8efe82af06440ab4813833e3cb2408cf3f1e65203e2878f409013144479d4807862a3c02401c1971e21200601c8f0c8feb16bc77c47ef8a123baa3f3c0371d8d1f562b08ed28357065c0d547cb80723b7a3e3c55d1db106960cb81a486630c54198420f8336083a109c19b042508460cd82108a37141c28d41bb833206ea0dec199037906e60cc81b884730c6c11c41a7832e069a106c19b0419097e0ce825e84b7067412d479b862a3a6a196c3150659)) (q (ReplayFast.packedGroup 6 0x32a2827c0c701922e348148b9ea09b01d403b8be91ffa317a824c32106463c840fb81f92091412e11585b7044141260c28126a08f17fc2cf4b5d8a821722020c02900822d72822c56b0c92410e2a485c8a0830c7c190903d81a609b2519c2ab146540ee2da8ebea07310ec228844d173e2eb45d18613206f15ac35d8648a06b111c5ac50158c26035422e8f2296bb40545ae8c74a06701fc1104b5d96ba40b61b98c88a02f01d4047501596ba0e2c1bf8c589ffb0c7c1918b198b7a021c1104041805201042b48323064214dc0e4805316313cae3a681a696332d7458c8381072e322258ccb1906fe2c9a764c73b01d52f7e009835a97b315041d44bd3893e2572020c0411d5d2f162ac8bc4979f031c0744bcd8e7203a2020c04700822efa5e4c55d018e3b0a5e2c60b05e12efe0c2812297771c8c3aa4bb384da0a225c2c6e502fe116422f84b496bb0c841918b378b12017c0e44b078b6a3ba2083c42906b500a60838b5d00522efc57bc56d06ad00a657b8bd300520ed45e483c1166e16d41dd8bcd1d7e0f3c5e280b906ee2c1a014caf717a6041c5ae8029170a112c5d94b85970a2ede01d856317630d445d7c7a30eae3b4a57bcaf7179a2ebc1c28bbe975f041c4ac8b5c95ef041c5ae8af717b22ebc5df8bb106e62f125d8c10716ba2bdc5ec8baf177e2ec402a838d160d2ec657b8bd9020e2d745d78bbf00522ec42228bb397be09fc140902d176d2ec657b8bd90afa0dac1e78bc9020e2d745c28baf177e00ec2b18ed30eaa1e841a883b7071a2cdc05c8b06975f15a47954af7820e2d741c58bbf12b3011c23083548c531aec14242f7808e0d52083c1070c520bda4a3c4a71dd1200e02a836c8c53041c2148447177e0bce2b78352820f40d45c280371e1e041a118c73b01d1052e303825e820f2e1401b8ed30aae158c5df9019160e2e1480a90048053041c5dd8229170a00a45ec855d0c5200dc76987550e7640d417980eb10060bcc3149035170a00dc0148bd90aba3b4c3aa873b01d6052c5df823105ef11245ef42f382962efc59b8b8500522f642ae8629006e3b4c3a987dd029e2f4c1188bdf05e60bc633384490c5508c60838bbb0c5209f42b7845f06b20bda0a5cb37020e2eec5c2802917b2157431480371da61d543d0831d176207940a58ecd17be09f40ff89a88297041c5dd802917b22e145d881e5061a157431480371da61d443b787530fba0edc5e485b504a6179c2e4856b17be0bcc228858f0c55041e5c2802917b2157431480371da61d54398873b206a038c18f817f06460c74173810717be052c5d98231166e059c0a6894701d60b3c2148baf0b6e08840088073010e02442b58bc906b640e2118c14b176608c41678227175d08c6314814b1766041c5ef8b8500522f642ae80371da61d4c3c5874d0ee240d418f831d04be0bc43068151179e2f4c22a8149207a29020a5d029179e052c5c2802917b2157431480371da61d5439d9035166e0534072414b820e2f7c5c2802917b2157431480371da61d5439d9035029603ac21d8437177e05245e9414b820e2f7c5c2802917b2157431480371da61d540a88bd3206610ec5df81498ade40da083c2e7170a00a45ec855d0c5200dc76987530fba1d5439d874d0f7240d40718af7063e0c4c1908323063a188c179828d05160aa412a9029179e3b2421e840b029a05240a5862d166e0bb451189eb044e041c5d78231176118a60148bd916ba256413f8bdf0cce2e140148bd90aba3ff40e581a70ea61f743aa873116ba2564162827f17be0bcc1388bb304f62eec18f8323063a2914314862b059e0bb42148baf12ae16dc113810106aa088459b8bbf00e6021c0198091076e2f227fecb5d12b209fc5ef82f304e22ecc13d8bbb170a00a45ec855d063e0c8c18e8ffd202e069c4ce87550ea60b3c39887dd175e18a431585b7044e0bb42148221166e0044039808700660d540488bc920730edc5df501780522f6480b8b849ffb09fc3338bde92b300a45ec8bb70cda25645c2802917b22edc0f4831f063a40ec4ce4959a07209e45d98bb7170a00a45ec81e90aba069c1408bbb0e9e1c7c18e82cf175e06844ac863d0c6618fc81d88471ffa26d42cb85bf0ae215527fec5e71ff940ee01481fe92b32e140148bd9176e07a418e8958a0732e140148bd9176e07a436e86eb063a2f7c33f866912b307fc4db42f781c606140904029805240d45c2803701c60c7417b852b0aae158c2b08bbf17be40e481d80eb0e6a1ee4820904312a219144ac504382fe3d440b4495997a61b7418e895112b211642908bcf12a61304206504182fe0c7481b845f12a240fe1858166a0772e1417b856117be158c5df8557005240ec5e9845f06a540ee0a78151166e08a45dd503985ee10a45c28563177e155c1a94e9da032048a401c44317a50bde5c28029006e3b4c3aa87530f16200c5ef8567207240cc81d8e9d05ee0c345dd4e9d88521af45dd814d166e3a7481ec447177d40ce39d9032a0731a7c81c903b90062f7c2b38b85005200dc76987530f061d5439d90350852111c5df80e51d3a2cdc214856700522e140a68bbb04fa2edc2188447179e2efc30986490cca0ad40f39013160d40e65c28029006e3b4c3aa873b206a03a281bc45f1d390bce30582f3176540ce81990358192031c5e790291765) (q (ReplayFast.packedGroup 6 0x2e24167803904be1de43ba877b0e761d8c15980eb1de62e7c0a88b9b1746129c58342b397220c7c18e87bf08160acc322863d092625aa159c029063e0c8c18e8b0117122e2c167822f13e624ec17789ea840708a459a4097818e093a035cb35012e14d42968b8d00520a44154831f06420c745c8828305662e7c1a580d500d6080c5c4406b80860aa401481af06420c740d0807f004e2e2c0ea8327132201ac0fe42b380520a4430680cd04ba1dcc3c08b8b03aa0c9c15945358a6a0a0481a452d8cca10a4296903916b114b65c6852d0a6b11145d6452d96022e240148291063e0c8418e82811722080e5c582cf064e288a04bcb8d012e0e145ac802905222cd45ce82a9005206bc19080b9171607f40ea80ff1329025e071820280d306ec298825c8083010404b8bad04f209cc034409780822cd404b809f96022e2204bc04120522e7c304852d166a2e4c21c809720822d6418f832104da031400c8039013e2c1c24e840d0f7e093e39e80e8813f2e7c21c8609013e18ac332833d005206645cd85af049e1e7c29a8ecd0ae215d41d78ba917fa2e72127c0391799027e21c8609067a00a40cc87ed0fba1d7c3dc840b081a11cc24e809f1dd22e6c3c187f4813f00a40cc85ab0a8214d41b68577172d025e8148b9f087218242a4899f1712093c04b862d0fda1ee4206849d1dd22e6c03c85af1621025e8148b9f087215244cf8b8904d6153c014831f06462e2c114822f17221a845d1809700f22e6c583809f05d60bbc4f684ed1275027e18f8323063a27ac4fb82ed09da24f204bc029045e0cf40d18199063e0c8c18e876713d60bb449e8163012e027c5ac8027007203ac024871d0e691d9e014822f064e0bac1778b8f041a09c43b38b590e7600e4075424fa052413c5ac827104ea2e3c5c88549133e2e245cf8439049e2e2a588c75f133e2e2401482110f0708bc5c547298eb206f2296c0410a5a157c5c9452d808240a418f832117262eb430a826d04f203145cf8b59087600e42ad852b0a5a00a40cc831f06421854136801917522cd45808b8901d21cd43dc840b081a11cc24e8b07173601e438e8051203e2e5a020d029005201042b1856118d231ec139827918662dbc0e7803716ee40143aa873b056b10c40744203855201a60c2812480830ad4020878304062ccc034822905520a32034c029039e00ec13b81a916d21d443b78b6300d217a65808b60840700a43c181cf056a00ec2f481a90eaa1d4c39d87290fba080c5888b21088e2ddc014803b182f073c7614b77818a4142590d02908a22ddc60c8b2097cf0bb45114b7788a240a45f386070c5619945bb8c1919492f9e228831f0642415a5bbc0b908a20c7c37786dd064201c407485a7018a3a9413685430b492c46014803b039e06a43aa873b205241523c1c2b5007601042f4902917ce2c445a68b33167e1e0c1398b56962300ec8148b0316ee2c4460b8783071a2c8260bc273181b0e345964b11871a2c425bbcb0301722ddc1c28c3a96ef00ec814827316ee32943c18cb296ef061436e86eb03f6120c236852516ed1e0e3c181a896ef111c4e4848f13952c0e1c68b0301720e145bb4bfd8aca411a5f3c029039a2d8c01481cd17ce305c1398c0097cf00a40e6803b20523b4c3c18c0c856b01048148029168631a45b78037056a1e0c0d48a61839a30123c1c43d01923c3a15ac037005231ec13982771866311c0e781a90ea21dbc602806916022fa2101c04b00c901062f4802920821524138827500822d0c61981cf034e1d443b7899f17d2311c0148c0500d308bc193824c808309c4014803b00821fcc3ab81a9039a073c600404184e241043038279205201045a68b57167e10e4530404184ea09c4820853b0a92150c0698279205209540d18203056a1e0c332899f008201a43358be680d301a43358c3080d3199401d854f0a76150c01481990faa1d343af8bfd045e093c3fa8c4118721694040806897fb19ac600424f80520c8c18e8327045e03fc4fb4041807600a4659804118ae2ff40e781a90ea21dbc2cf85e7182e0c9c117824e933f0c7c19190328f0740a413c82b5007609d413890410a92181c01486e502fe30f40e781a90eaa1e841a8862b18ae1e0c25a8caf1dd20ed464c478382c603fc18f86dd0dd60c74340896a856b11142168ca8840700ec13a8271208214ec303854304f240a44cf81a904061d4c3c18c3d18a6416c21c8c4f056a0c9c606505b8076267c0d487530f06315c15a8327182d314e36e86eb0c5632cc340905a987b09c4820860704aa010461e862a933f00a40e781d11621080e332827504e2410429d86070a8609e4814905b005206bc18f8ca51966314c10184390c5a417407f82eb133d416e01481af20b5417618e80ff1359416e0fe85a4987b09c48148255008210e461e50598cd218aa2f4c38b0bd1415682a8b4ca0af09b406280e8a0ab032421d80e88bd300a40e981a716861d443b7905516262c045f485e9180a00a40e98c65845e09422f4cc050bd202e463250558e9a1d645a180290aea074c02581bd160241265f48c45845e3012580c31f064616dc819402f893e0e7a015cb01005e00ac5a14b01962600d45804c19819203a2020cc4504f23062014c02920920102829c03b005e2c12343c6870e9e0692828c0c9063e0c84814826d0c2a) (ReplayFast.packedGroup 6 0xe9c64b872d0e6e1e9c5c0839f00662eaa1cfc3b9128a329c24f839e8f4f00c40a7844f01d91cb62d783b900ee1cb43d3802f194e25145c080311da125163c0845b085231e45d580350abe2ec21d3c945194e144c2888515074e0e9400f8549084d093e12787a28b7b143c28884f888c3118427d40878a22145404385bd075925161838475128a32324a7c5130a2a0e341b4805516551dee28985110ef5251628985110a2a0d9c1b48541002e0eb249fc3c106a11fc67a3862c8f7f040c0b543078f7e1bb436d86050fe214442898a970a1e2a6436d818107ca171454e84c1195a13e427f80f9013a059c18382e714b2064c7ed47f18ece325c3f887e718f11fc61db83af16aa327c05c838d16551f9e0c5856d20323a9c05d47bf8fce143c28985150fe22ad454c83eb0f7d1fc63f383f70a1e14543df47e78a1e144c28a8ae1156e2a6c1f487bf8802327a2f9c5f30f291eae06a84268f3f1aec27c47818a2614443c0478b8c26154a3c1c16709f51e0606a84208ef70d2c7764775851e09723b9cb471e862ce23b3c5110a2a1d8e2da83a48ebb143c28886c109f11d6e02a83688d531bdc354473d8d36050c17146e59f1e3442350c19f03fd1a3e02f8f588bd31c3c34245ab8ab20bc229ac57f041d00be03b83b9005d14b62be836a873f16bc03a839f0f561ccc0474301880612ec180433d8d2212c2180c4b1093e0ee454742f5829a3b1476942b38b6a0ea2128c4f90272140a109c7530fba0bc2107c29d038d082e0878480840714e429b83cf06d6005c1d441b586021a3a075c037059e031c10987650ebe1ddc3a6825f0a563b4a04fc1bd04a21dbc3ae407380d6010404f8429040600ec2b181b50516082c59e8b331682031c769874d0eaa1d5c3b8873b01d605440398b4f04be11543068b4c841700ec2b18ed30eaa1cec1058b0308522f3a105c563007610a40c286eb063a2d9460d8ed30eaa1d4c39d87a10f160d4432086450416083c0a882ed05d2309c54084550906124c539420f96ca10a4076420b98362d94214831f0dba05fc10580eb05ea0324612845502d6309c29084d71295082e2148151184e115460c8c24836b080c04f806b008206d42b1803b045210a40148b3d16662cfc0638c16836b01ac101809f085201041148b3d036a2cca101c09f085201ac0208029183a2d0c5b7820b052230cc10782b3006e01041018c1c8567158413e8c7a841f30740148b6f0416031c01b8c4705663b4c294852b16022fa4167900504be06c43ba8763041d0ace60e8b6f018e00dc2148f0e841700a453080c7006e06ec63d820b188e069406384290e9a1d543b8873b04ba03ac306815118d21154637420b806e031c01482b300d1027e04f820b04b506ee2b0860b035209743b8874c80d301a43a681a90a56149c12e875b037501a63ac877100d10ace111904884b708a45a1423184fa0492105c09f00d608a45998041167a082c1128b3a8417031c579856300760cf4223820b167e06d613e81b516ad082e0148199063e0c4c1908323063a0a440e78a2513d228a40d482d3045e08d4105830b061a1d543918945146a013c0c78f8d0e4a1e3a0dbc18f1f5106d601d8029033203943f340cb819a032a0a5c56300763b4a065c60d0819027e0358041013e311c5b4803b0ac6306c063814b01961d520a5c0290352073460140cb888e08c204fc06b0082027c5a18b3d166600ec2b180c71da61d343aa87530eae1dc439d878b05060a2c065825f0c0e052c33d838b16a5052e2b590370c922d3c34f815105e9032e0638073088e03aa039c2cf1676031c19e832106460c740a882ed05d22d3c35d8a2b13fa09640148199063e0c8c0db81b50e961c742d580730441027e0358041013e2dbc60e82830516032c580856b17d20b3c60280c700520c7c19181cd045e40144bf874d058a1dc40a5864881972dbc014831f02fe0c8c58086bb17d231bc0b582cf02a2311449d409f8076158c141828b1da61d5439d809f16ca032c2238b6500520c7c191825b0ad60acc35d86490c2630945ff80c9045e03ac4f682ed14250ace5b2802902fe0c8c613816b02a224fc1178bfe84b719ec1c58c2c81972c045f1409f8076158c769874d0ee21d7c06584470bd20b3c04f820f041a14cc005c00b04bd027e04f80288197158c01d80cb04073b4c072c0c71e1d032e014831f06462c045b082cf13da027e1178b6280d701045c98b3500d6080c5c680e516b2027c5c7827f175a1114305855f17221b9418f86dd059e0acc00280cb019a2e7c29a862d0fda1fc43b887a104b60d44296816302061b0c525452d97220b3c5c7827f15ea1b9418f86dd0a5a115c5d186c30a42253c26c8a528a5b00a418f8323063a27b45208949045e08d40c782c70a5914d618f831d0d422e8c0b1845712920bbc52042b3859e182c12f87790eea1dc43de87630fda18b43508ba31de62e6c583849d094e10345cf40e597222e3c5c6817f01c6031c01c828b0566051c0b582c701ca1cd43b886bb0a6a11545808b9f1712183481245358072031c580856b1712192416786070c26097c5cf877908763b22159c447056514b60148313052e06c40bc879705860c7c18e899d134a1bfc19842b3972200a418f832316022e2416782b30c1a2e7c5c5822f13da24ec22a815117450ace5c880c71602)))) (q (q (ReplayFast.packedGroup 6 0x10e428785110b8a13e221cc9590026157423184390bce11bc0f284670e9e1c7c1c581ad18fe199c2cb446f8716302221cc959071610e2233c0330f8d10e62878515072210d62008c668867143c28a84010116062c05f4409800e02444ac839f1729101e2008c90880715d402581df03790f2e1488bc2860f115c3c0424f8aea15cc5c38f431731024604887e716e20dd400941998a1e144422f824f060d05a60c3812281232dcc0c380e70245001e0458181000e02445bf8b7502d206621d3c5130a2a15d42b98b5f1e862dca0ccc3b91706004c36d850f0dd219f4333840312c2130c5534091800e02440cc83a707960ee422d86db0dd2144433e84070812127c2158ad0881332ac2208a92880f143c2018aa701f2130c4b044038a222a821e5c091000e06641d383b908b6004c333850f0a2232ac24f8a9f0a2614442488a96874f004c1cb837f163e039c640439d8a2614542ba857317963d0c64043638e8e0f2a0d6c5130a2a15d42b98bc31e8631720ccc091000e004c36d86e90cfa0e7c6318c7f0882199c1b183a7178606645e181870a261ba42888ad11222119c7768c1f054e047c51d8291186906662ba81990cce11042ac8341093e31b43c080cb035a181c1ce43a78a2614547a1837f18b90e763eb8f4a86c7004c1cb8b168357074c0d543618a2614545f08f43191d06b62878515073a2b1c26180f912c9032e28985110f5502460098397164a039c1bf8c86805f144c28a85750ae62f5c7a18c86800f001c0488f4f035a032c63983b7006a004c2ad878b194601dc1a085130a2214541808a8d151e2a0c4648351080e10241ce879d0e3a1f5c0248363005d0c063c5842d1945032e0d68301087e032a006c50f0a22132400640cb8772022c065430187721e2c04586e30a1e06042888c6d093e0c0454f84d309aa2a8c4ae831102d906b63c5808b1926325463183c10866032e28781810a222a3c54884c109862a544ad86bd02d902463c5808b030214445bf8b7502d22dec24f80910856259a048cb7516fe1e2c5bd849f07721b8c180850f0a22003626a8a9e800f004c0038b7f16ea01dc1dc8429035a1ee45ad855d0066032c3aa87310f4202441a8815316e22db422c827716f600345b341ad8e9a2d6c065c55d0359003624f80ca800f004c214846508ba0d8420180750336001c6518c9518e60d0c2d7855b006a0edc1a8879d0f461ee413c8c2b019a1834205800d0fae11d4024802f8ae23bf46434007802610a4232845d06c2100c03a819b000e324c631855b006a0f041a8879d0f461ee40178533074e09e461143a788ba324c1a184290a261454066840b001a11d40248369190100be3dc834300ea066c13c8c23019a1834205800d0fae11d402485711dfa3202003c5af000e31b424f83a6800f16bc1dc855b006a0d443ce87a3000e1d5c0178ba10f8e303a201cbed17e22fcc5fb855b006a127c4a2879d0f72032c13c8be4874f00bc3d48721019609e460f439f8716004a1b0c013044a119422e808b0a260604288816d071631b46318c731896127c0a9896f0c821cb21a6c5110a2a3bc2183c1490a1e06042888f4f0f05093e35f84f8833b14e480c40ed80aa3bf2073c5130a2a1d6a009c0e716aa004c2b5819d1d4e31e2009c013195a03b463c819d929e0dcc64640ed92b21cba009c0e716aa004c63c80978ada3a9a009c4bb00260e9c64b834d076a03fc63c8cb70852144c2888b8108de00e4766834b1dda1e8c04b8c2e8027039c5aa85130a2203b4653834b1dda1e0421085530f1630bc5c080130032150c303853b196e3bf4646819d195a113c1d38c97060e14541ad8c79076a0d7c541419d8a1e144402287a709f213ec63c869f028e157c3168f470f9503b60738b550a1e14440ce8cb70c12093c656804509f213ec63c869f028e058c2af8439170200e43f880ec849f067465b83a7192e0c1c24f84350eb906761d38c97060e143c288819d195a127c215848f159d067628785110f3d039e1d38c970a22093c1cf8cad077216f463c80e70f16329c24f8433151d039e2de8c79006a0e9c64b839f195a01dc1a083070a2614442148403194e0d2c776845d185e2e040ce80c7029e039c39a871d129e0d846464403873e16f407f840308d116f618381870a2614542de845908ca329c09184750eb632322dec39f0ad60e9c64b8cad0772022c28981810a220d6c7a78013170205a4210814f17a6329a1cfc50f0a221aec1cf8c7908be13e21cfc6bb060e16f422a8ca708ea253c646424f996e0e7c656824f0e6e1e04653895918f210e41d38c9717561584019893f128b0edc1a8493f806615845d7475d8a1e144456786db0dd219f42488ad08e6f03fc127ccb70a2614445c080310e6e1e9c3ae893f06963bb42298c2f18f2031c1278ecc927f1d74236872f830e1cba3aec08b0a1e060428884fb0eba059a3d3c5130a2210a4228843d18f2329c1aa801308411cde1d38c97030e0edc63c872f8ada3a721cfccb7074e325c03b83b9073e2fec4a287371702053c048872f0e721e9a39bc945074e325c1dc8cb700ee1cdc63c855f089624fc3d187330122054c1128c54928b00c401a8b8118f21cde1d38c9707720c1c22d8ca7093e1b6c28786e90a2219f454f851109222a82396c50f0a2225cc248897488b7116c3c0439f996e) (q (ReplayFast.packedGroup 6 0xf361f483cc92cf07940e68cd092cb395472783751c9525164a28da3039a37624a7cf611e9925160f281d91ac907c60f881d703c635a249fc7e10d5124460898424854f05ec15348c9896e12c409e8f2289fb1c1477384fc8feb0e3c1c18d8c8fe70fec29247f181b606323f6c37319d91ca6394874c8fbf063c3ebc2ef100d1f4620080be8f9704bc7dc8fce8f570f9429240af86d602bc11d47a98f36017c2f183a68f4f26d415689988f3f07bc0ea8d688f3b016c0e3479b80be07123c5ccbb03b2331a3c1c5e308011e0636c86e70d091dd608681268ee734c40ec8d2a837b3ab40de475d823a12123abc3d500be0daa3a7c3731b311d1e0c180ba8e6f0364213472f85ea02a42f2472d80aa14b2393c13705c11c861ea84008e3f02a411d46cf8fa21f942f5466982fa02ea1e8c3d11d7d18b602a836a8b7705f42dd4359805a0d62315c23d1f6d06ee01c81ba8c3b00dc5e445bd83223fba2cbc2b91fad15d63818f6c8ae700d44a2457181463e52098c1311efd06662148198801b137c00642d785da0b5a2a9c18f1f1914c6385880e8337066c3fa44fd8e0a1e6a22ec45d202113be055861c8993144427744a3818a2f7224fc19f034211be6f6822f1bb111860be80be88b7116c23088a305d220ea230c2eb05de207a22dc88f11820bb4411424f8ac6113412744599fc207840f78cc6887b19847e4443b8af215ec378429b8c9a0a6a1e6c51b1f960f3221bc139096910362ca858f10a50e9e2c0836a873b01640c6439583da07cc7f3437d872a0e741d3838306f90e761ca839d19ce0dec6744395881a0e9c1ca837c881b0e746724395874e0e5473d437d86fa3a121d3c389074d0eb62ba81bc874f0e3c1bb8e9286fb0e541be8e7c873b0e74679837519d90e761c3837119dd0d8601481d3039e31021acc1d10e4e01921a8c02903a20734586434d94923a7c0e342f58a2a02ac0c642f18a0e142c57142b58bb6155214ec6e10f49093e01d8bb084271c1c33e420f90123c7c2888fc083eb0ffc05f41ad858e04920ccc4310892111c63f878b18d905a60c88158820f15bc80c8f4f02d103b623a901c81a7128c36787248197184c21340c586fe0012048c0c70c163aec5e2407f80fe0244223844918fd0246218807f08521e2c2238c6c80ff001403f84290a76154c2b780911f62031203fc42906b210a400285130a2201fc0628bdf084103161c18b23087a06645984091812232c421e8ca28123113c21b8caa80ff10a403f878b08861124658407f888610c4651402f82ce13f2002c005072e165a002c0e7000a31345cc8391190600bc2a085370a2214542c680b908de302c003803108ce1d5439883a5203208946408c5d17de0edc80b400581ce2e640178537000a11bc01e838b1d5e3172002c005005e150c2c6855d000e01fc01b82f508521e2c218862c80ff144c28880c50192109c3164005805e15141b0807f01ce001203fc5130a221824305862d1dda06b2002cb99032e0d842ac802f0a861504002858d00fe034c003809108de032c1d6862d19020d0c3eb85af044e2fba069cb9906c200dc2ac8c0b03ca084c0d4407f8ab21fb417887ed0e9a156401785370b1a0244127803f035200ec62e811f099219a4083862a805f03b45cc802f035a07d426481e90aba065c3bd862d068603b4002858d00fe2fbc069846f069a32042d7829d012209e41b086090fae3caa069c02f035a07d426481e90aba1dec316858d000e00cc107407f805e06b40fa84c903d215743bd862d01da2f1c029819f0b1a0a74003809108de00fc069807f004e0d1462e803b03521d543d082b5085a0d4215ac08719020ebc05c8c82853b00bc0d6877b0c5a07d4264803703d21574107c1a90eaa1cec0e4c0c9056906ee21d8944805f03b45e380530dda062c0c386e904aa00bc15181c91d6e06ec0718225050506ee2c68007044e11ba017c0ed178e10e45cc820f018e0a3c5e3855d006e302c0f281a903761d343aa83610ee21cec017860d0c5a3b543c5424f83ca302a107c58d023e02420d6c5130a2a1c7a017c28f053a3084063825c800b15cc2ba81ad06c2199c374858d0db619f40178005041e024412782c301fe047c4e781eb0b2d083e2b98575000a15c4071818702460b0c15c80e71e4e2f1a0fac0e7178e07d4029820e835b15cc2ba81ad0c5a1e2c22c872c835b00bc00285730aea149c298857104fe09cc12783a7006e032407487350e721dc43a981a903d6165c0738bc718421dd421c416382c613ea017c5730aea10a401783610f160e74316842d035900be2b985750b1a10bc22084490c5a00bc1838090873b10a42b985750b1a1e2c31684310856001c017814908dd00162b985750b1a1c84003846f08b618b4002842b085a10bc01781ad02920d82002c5750ae6116c31684c90b1a1c8412781e90122001c23780430a4e14c42878511071606b41a6839d0fbe0d842de87ed0fe61ee43ab81a9000a103424f802f02c6118222dc58d0e42024422d872d871606b2390c18701c6049238fcc211e862ed2316c5130a2a2f447a18c848b7b149c29890588b2f144c28a8b1d1e862c22264c5130a2a30dc7a18bb888df144c28a8772887307d4793424f8a2614541274433833608bc3fa43ad8a22145404083ac881311543c540078ece001c04884090866) (ReplayFast.packedGroup 6 0x3ec01345f1815202ea0b6c775048a092c50d415d82ba05b220ec7010fa617c20f8c1f1083905760b380ef02b917962f289b28abf157c198496b803a1bbc06186690e8e0bd420046cf8e021b3c28d47578eae26d24b3c9c113520ab44c948778e8e049a423c74702451fa64d98997055a27723c5c5950b262b622afc7e917310cde21884431d310c16182833683e307c44b3878a84cb261c4d68249139907ce2af8da483d7091c125886083cf079c66441df8dc21b9c2c181c710aa09942ee41db83b6077c6638cbb03ba32fa0efc1df03d2073c66841df908e337a0edc1df03e6076c0f38d6883bf07ac6ae81df1b1507ae0f581d11b8521562c181c4908f074c665483f9c36112469c441d907e337420e8cbc907f20fc7758d5a907f07ac0e88db48af333740f48cbc883b07ac0e98cc8881b0f4447c848b120d0f46249849911d50d3613f812284d715541b6802704d6107454e401d8b8a0814134830d003909a62bc824f8aca168a00ec5b1040a3e6c37086d9003a09a405a840107a2178c1ea82270b8e026c04a809d1d4e2e741ac834d0d8618dc31e82b5117a067c206837d03da07c413f824e86fb126c428434d9f36178c10283590bbe1aec1be834c8eeb29dc12389f88eaf268c17489348bcb276c124898a86fb03fc145828d03461fc415c8ea903862d321acc35906fa22ec123886286fb092c122887686b3215441f8249108d0d362f184fb0e7a0d343738212869b1b9c5a08f9f142a29e424a896a84d316c410285c7044e3a9c1a6826906f90d3605580c084d316043d48bae803b1b645b3801c849f331c67a8ce919e232e41da824e80c3012c1ac401d8dc21b6436184f509ce16c41029001016a0fec2e38227012a1d5c03089f30e3e007415c8774803b178437786e10dda1b640e3834d003a00642ee82690289018604a809b0dde1b8437686d915362d642f28ea91492048c03080cf1ee91d5e2c08757175f1c7c2f247a78f4e27825d6c84b10a2125c42b43f7975a0fc41fb88d6975b234c1f9891496572cac249849b13a52eae2788522974718f41094ba190a20fdc4294aab8b2a164c5554b73836237323f8c1a30fe104561d381150032109230fc61f16e52e7e5cf8e1f06e638625cfc37f071638425cecb9d19ba0e3470c4b9d872e0e2c66b4a53973a294c70c83711c3d2e7670a8e1d06ea389a2f9c7030be63d525cdc4c3151d2cf64b2838706f6391a581c6ef0dda2bc606c8420822b1b9c2c0811516792a7637086e71605081610285d900e20b0c10386d90dce2a7457843318e060cc25ccc7030be108162e2820494a70dec1c38e10840b1b642d886e700e20b0c10285e5015603041038a9d17f919fe36c86e70c7a19fa05ec183017925ee4bd83bb076239624bdce71075e397a4a5c97b05d60bbc4a5497b94a60ba44bd478d89961e325cbc68d025a1d12134c30d042a09a42ea4b4f811608aa3a2c7450d4d295605c85248c430c3437086e7004e2dec31b826b05160354310497d9fa613fa2bbc13d169d027e2bb809e929b25f417582ef129925f64be82e914a92db65b6828c882b10542814b91876e394a52cc45914b102260bd818301123aa23c6c6f905d604c43c69008971b0684115416f820605ba5c4c63705152b4e27184cd09be2b4a5c3c6e10db213c45ab4b818b6217225bfc2f905c52dee2d88b778b8e15523f8c7f1004d2dd6754812696e7037c2124b6d85f22eca132c2650c4103be18580ee92eb1b84373897496d302cc3f88f7496cf1aec290409f80a2027a5b2c6bb20892d862b585c88fe31bbc37680d70fe12d6e10c80888b731bbc37685b916b63ce25afc0ab07f602fa5adc0830b7122f649088bd049221e25acc5470a9a179253dc6ff0659290e1a38b5492a7254c52182ed14f52d5e32286c2969f2d3c25c4b5586922a6c5a9c0ab07b92d3e25b84170a052d360538060968f104c2414b4196820e2c1cb8ce0968339841c68ce28b7316e41104b3f813a02ea59ec58106cd2cce51a8fdc944b18545124a158936124c5998a1496732cd459c891a966b126c59a42078586081a59dcf7303062c8e1618126941712642498a0b04922b2a532ca6509262c8a59cc48f120d2cd6249890095e315945304a9b8a8a2a6a53ccaf114f2092450e4b3395c20924537407d80fa01ec0c6405980b20daa598c59513692cae4ee848f13ad1d76316875c9647122c5354a6594e212645324ae79f3e126c2478ae695eb3aa457a8026840b15e42c1820494c73bfc0604a25944a11b252bca6307e20fb452b4a6394c60f9c52d4b21916e229c1f488aa962313640ab472785f609a43934b09855207f2581c6370c412c062bc85a28037006c1b54af581e20482579c19f03f9284e15c8a1295a3150c2a485e4958f060c0604ab7830602fa54ec63d0d012a6e2a585e4952704dc17d826105c1057637786ed02ba04047f9818c95170b5c176812d1f9929ce3cb87431e7929862bc859e856b177c15a4a59946a155251dc10f204d0456241847f022a0daa51ac34b068e11fa512c1a30696187c2aa4a2385723dc2509c2651ee127f66cc83771b2527ce0d0819f0e3d11662088f1683db11640f68fe093db124c50a49e99ffe2772488c485122211fa4ccc3f107da2a2a4c8c1311f3a15c24bac4b902f6121a4b7c68b025e1a943a2c74502b1))) (q (ReplayFast.packedGroup 6 0x2f541178c109747322c1b88c769733011c1ad4b898a1a142c2838a99156a0fcc2778ae095ff14142be858515fe1bc25c3ca9f07e62ba2042c0850755121e37383d7090d2b0e2bd86590aa92b06560862715852dfe2208c7096f711245be4b778b6a15525b3c56d16cd2da63358a2688af115c78a4b67870a15941c88c7696b302040134b5580f602043d2460d8c1a0e1463e460d8c1a0e4451f8cb4967b03540134b2f8afa200c2d28b038caa3c5a306c393165d0976306825c95cf12ac21284210cb23e7a56cc067024d2b46380851a89fb064c27e4a9d8b7e3dda2c4c10f041e030202fc05f0b1127f62cd85990aa91fd654e87f513f916262c4836a953b331c6608375198529fe32e848494e3150429c85a494630dcc66c4a278ac2406a30bc61b0c2e1bc250ac6590de2186c2434a0b8afe071a4c1c6110c1e1bc234bcae505d6293220fc2e101c21a6c34b841e92cb028c78647759e32089c3ba49538aca167a4a5c6530ca2155249ac5c116ed0af608686571e4a0af409282791fe924b616382c30b4d24a615e82a492471c5430248bd87460f8a42cc021075518c6318821290ab19542424775815207d20f4c775130607a40ee8d5a907f1614378423d847a009c05680530481203e0e681e11b85032e23880cb08d11fc62a78551200e009a3d3c613083d006e2a3801a88a3122c47c40598a860162225c44b1c2e38b42288d3c8c2b0a34141861504d91dd670087751ae91e0e4e7858f139904060be809d02ce03bc0808ff28e5f06c46d640c5818a004a343c7110a49019634380648d8715f42d1467f832e07440258bbb034918864948935049224ba2f7c0c9018e38e22f2c2eb1259053e0a781531a6d178679d8d128bbb0d1c3614305925e26e4176899c85b7252c4a9426b8e021bdc53f426982da17920efc5930bdd0576754820e803b057410282690cfe007403685c700ce0c1436c86e70b8a3abc13580b9016e0f547cf82db0a42203c35d84e716061cbc0ef8855173e17845328a0b0f05077e2e38eaf061a2e34134867f03be17743108b9e8e5f09a433f872f1462299450587830496091450f4783939e122c4eb472f861a2e34134867f0b8e077c2ee8a310c430f445328923049621620efc5c70a9e2a740ef87f1042e08ea16dc01d04d6019c1ea85c700da3abc2e2815d040a09a433f83050dce10043c185e3054a0b6c5cf87a70bc307540f78dcd06e6373a2dcc0f7026a059a16dcf9f14622cac50a816d091e2b9c1258a7084d717042e2801d00da0c340ae826b156e1cbc5c68545144d09ae36c85250b8e00740368eaf0b8217140ae8205061a09a433f8067060a1bbc37686e70166089c04a862104d63e7c2f08b550b7220fc0678a53004e285445e426b84d219fc37383470b021ea413587f104760a94142864507ee0b6c51e87a68c43171c00e806d1d5e0814134815d15a225922f0c6e71f3e025436c8525003a01b40ae820504d219fc03389f30bc22ce43104ad1812a007436c85250b8e01b475785c10b8a0814134806702ba0d1c2c0826b07ee392c1c58e5492cb259459e8e4d06e239423d3c7a70bca126c54dc98d049226da226c21908992a263858baa94bf17447be4a138cb6284a393c6970e4d116632c84588f3716243cd43638a1a0d8a521c0671f4516e600e806703462da4036830d0b7202fc1338ff2946338046fd83751bf9289e55b80bf024a03c47f9496792ce28c45138a5e94630aac1588a30944f0abc513472f8dde118439780be930736d40e78d7c8f53160c3d447838bf2160c3c18f6087ab0f541d3483f85061af414442698bee09a23bac1d31b551c86125824913051b0e2c085548cdb19ac3368e2e82bb17140ae463787760ec4709437d895605121acc83f088a111c6a0415d803a081436c82691f360c342e3901902ba178c05587f306fa027408f80671e5e3c6c3908b8d173e0d647d1437d840a00740ae86d90fe6171c80c830d0dce09a45d185b1023e04741be80b90e422e347cf8b390c6d0df637782f5003a019c03682050bc61b643f985df01561b9c1348ba306f918de36c87f30bbe02ac00e86ef0dc20ad4107863717121b0c51284fa86fb290c102801d10aa0c347cd8461012a1fc4310828b07ee191416d88bd128a0df216dc7751759057600e830d05b63d1404e84011eca2a6c5ac8135023a057216dc01d061a1bbc37686d91512149429080b701721aec273811f023a0b6c0c64a89803a2b142e39019040a09a42008a0f150f2a1c73d837f1d092a1e1c583731d2528f64a28774941f28f45438a0f07da2a2216dc22b0516020c16d80db02892b1602a83a6954b0dcc1c583851d2520464088f3f088e10b46ab4a79875e381253bce2b1c5a37d40488d3c947b2a1c5078aa4940709145014a1b86e20e1c7354a0f950e0fc41f38ac493b715b480c485580a621524d1c4cd09b22b3a4c9c085095e05122dccab70b7208aa227cd01075e33fa226c13f16fd045608a8e0e889711346a0844b1a711136227844d1c3525ae122824b141d1dd66bc8e2703a636c208acd7703a636b200ec01d022a17e40614115803a1b64186896b170e17c44c98ad116b22a6c3ba8114932b0ab44ca47758b062dea08ac52109ce04543a380bb02462d34052877493270fec77b497985560ac451e47d392d212644bc477581e2) (q (ReplayFast.packedGroup 6 0x142c2838a9907e62b820a4c3e50a4a052433282430852011c284850b0a0e2b6c16482f1119225c426486110c2610da464c50b0a0e2b94214850509c22bf482285d7130613262b5864885e3090c16481490cca10a402390370a06141c28585050e4e41142eb830b13062be418e869714dd0b26121804707ca0bc435d85090a0e142c56d869108520b2454c84c912e2137c6288a971fee232254bcc510a12141c2858adb0d2210a421184af05c2232652682e91f3629ba264c139099240540b542f18d7a011a164c8c90c2612ca10dc2c9066905263d5850b0486141c0a4897105e2011c31e82c715ca138410d8a9705de0cd45374a9784861eac17885070a1605244b880470c7a2b94270821b0852140c628421b8a16141c023863d15ca188c366817502e21b2417382770d4a3c94405880d146e1d0c3cc815b04360c0c537421b811605c4364850b0a0e0cb415589d301563dca0a4c7ab0a0e090c28582f111fe2404023863d0c7e18cc07b8fe3056a29bc10d830b0a12141c2858adb027205ac0b38b6b0292111c62444dd8d4a137454c421b8a16141c47f89010a122b6c17386970e7a086c4a58ee0950715f440142438156090a23ec6df08f611f2488c53f0aa21922253c56f06b600542aa44818bbe0d941f0446b97460e1c1bd8c5a86af0fcc5504243808e090c1ab86e708d6184c78b446b8dce28d42ed8429008e2444235856f06b600542ee446b808e11ac30682b486af090c023850507ca1e941f0841106ca0d5a235c5090a0e0f94292890a86af0d24023856b0b6a10821a9c3490ad62dda121c429008e141428383e508d61e941f0834907420d945b3835306ae10442aa8f29033e090c1a78beb17821204438822f180d12062918687206d10464c18613094d0d5e1f283e106ca1e941d08349008e14142838481082215541ab84a78c1e061424144118a0e1042240c3490c26129c2aa852311a511ae5b3804707ca120430986e7146a176c2ef846b0aa918b62b7860d8ace25d2240c6e708fe120c1eb829c88d7175c1f2846b0a46139c5c0446b8bae0fda208c3e50a4a234a1abc6950de21e9432c83a10aa9011e24083e50a4a0f942088481157e011c38a83910c1a14341ab846b17762b7439684b888d72acc1f98a8286af0f942088481157e2ec2023c047090210445b3862d06ae0d4c272840f08d518b61f28b670822011c36b8a35151a120438a87110c592a362a1854706ca2982316c59f12e9011e2408b670a1a142c023862d0db21c4438a870b15723ac41ef462d8f561202023c48107ca14943068a8d0c4e2a5c240841116ce1434285870b15760f7c023862c951b0f9424084110a1a142c5468aad157f139428f4a8d890210445b383e5151a139454485231f7e1c547584a8d89020f942858a8d0a4a1c541f98aca952f12041f29000808f10a41ad804708822dec2538449085e2de209ec13d004d18b62228441085e31c42538c6a89032d9c2408add20320de41c98b1a890312041c88b670afa25d41c99019165112062408b6706d618b454b4a61856a0f6c1f083a1030629fc2aa44818902104455f840f16ce29841a98add86f20e1462d4a618902104455f8419081e0d2c5b3860d0a0e0d9453083a1094e0d4c2aa88d311de0d3c5bf4a61957e1204208840f16ce0d4c1f28abf090211ec5b3897509722ee436c85d7160229840fd8680957f2d9c557c3e5155d12065b383e509022abe5c48aaf0afa25d475390191ded2abe5b3836d10062a5e0078eaf09730e4c1c28b14853b05ec0c1829d0971120620883e508fe120437386e107ae3fec2414481821e0f9423f8365068e10445b384830dbe196423e87a50742155400a8eaf12ea0f9423f836516ce120c20886df08fa195437585a5090201c47d944818a0a063223ec17d07b212e2208c50d0a12141c23e8abd082202ac240441188fa104454244818a0e11f428483e50822142c56d850d157a11fc1b2890b121a2d9c3d28481090619645bb44818a12141c285810f15b511fe240847f03061b9c1f04a858a12141c2858adb0dce3c5a23ec47d1477142c28487ab0e2a2b741f98a9688fb104423e8f1690b33e14196447d87ca1b5c29244539f4e0cb2210c8590aa91046210841114760f9423e86d90e221c5428f845316ce143428483e512ea167c2be83e1150a0fcc55f497587222aba23ec7ab082110861f2860d082228ec28285250db21b74388870b0a3e03644ba8501084210941ef83e10a9211f4751818c955f0e1463b4a3b87ca149438a8a3a92eb14342848975155d28ee51d850d0a120fcc0558a849477143428480ab157d104628685090a0e2af40558a3b0a12141c2858adb176a11ec2868abd06ca242c1a58b6707ca1e9454f83f315d210445bb4ac1a032030a208c5090a0e2a7c2858adb0a0a104430d8bc5159e0d4c575834f0e1e2b025e2c5090a0e142c56d841109322b3a5ddc44518ed28ee28485070a162b6c5da847b1216143455e834b16ce1b642eb82b508222b3c5dd8b01147629825ddc5090a0e19f424c8aea976b141c284850d157a0f945dd8bb507c12eee28385090a1a02ac55e4bb981561e925dac5d7170d2ece1ed83dd0dc23ed2259c4b109661b847dd4bb196ce0d4a5d7c1431ef52b0657d86f092eb14342848ac08d3325d41ed46958d2a1a642aa4bab97ea) (ReplayFast.packedGroup 6 0x3ad43a68b9300021f1a026d04d011630140148c7503b20c7c0c4831306460c741cc8ffd17d205444bf8981172600cc3e382310e9a1d54028804f009a1d7c3988c59042216b405f808d07ca0f3c0c7812d06c626120decffd01162e4c019904d0052062460281bd00a2316439683cf017d06f65f4802902a207340de419d8aca1b0a0a8c029045e2fa20a7c2ab036236aa063c14f19ee054468440bd92b62a5426d8a9080c7018c5d3407f8a26145405e406380c601fc04b8c7280ff01fc1798b2480ff018c05c82c880c7018c17881cb018e093c031807f05e1031e0c585ff017d01fe2bf8c13039a2f5a031c063164a144428a830118e601fc64a819d074901fe0318b25060231cc03f855d147e004a03fcb5100ee018c592830118e6039c643833f0066065c0d4875506ae031c3918051066a10a403f901300250d5e51f8006866b031c811430196a200cc2b181a90eaa1e8418085730ece3252180c429088a0c04658406380c6062c05d42f38a2614541c78377002602f464342c98a2a32741c583710712004c643872d1649031e06480c705910bc600981e518250b26615877b19450ad61fa8ad0807300ec01c8d2e846301d40dec2310a52149c0de8210846306a4118874d0a5e1d7c10842318e5206a20bac79b0162017a0b8c281046105060808f1a817b15f41b3404782e2011c05e845f05e502f61f2851f017904f60a0813c81cb00f45ac40bd82e22ec428380e50a1a2d9c2858ab50a122af402383e5081e117c80c8ea7017a3d5c7e38fd282e3039425c89750e5a2b720a4cfb90d4903965b380e50dae0ad451a83e502ea05c40a486d9151a0b241fb855507422ee2164c0e50dae0ad40b88149008e3e0c14d42b596ce05d4557429b8e1e1c24324417582e2039438587110292011c0bb84e502e905de1f2851e82eb2d9c32441718292039436b83e502e20aa40ba82b5147505d6283850901ca05c42858adb05521b5c023810f1e2e1174092417182e20b240ba80e5008e188c366850902ee1b242838b870e121c5c576829b14e90b2602386230da21b241c8866e85371b543fb87f90efa1f8435182e705de0bac4b98a4f1d422a4c12a829b147105d651d80e50e161c540b886650292011c1f28b670c9205d456e897506ca167a0bac45f0a3d05c60a480e507ca0b240ba817085930394284850715d61c3c5c34175855205d436b82b5821e147c09284571e2d05d6284850b0a0e2b6c3888ade82e305c407286dd0db21b5402385090a0a141c5758ec10cf20e44621417181ca1424388871506ae2bba0a4c1750a0e052428483e501ca1b6402386130a162b6c2a480ab0f4a3ba436b83e5156e120a0a4c0470c26039436a86d70a16141c0a484b5086e05ec0b88175056a120c564897109be3284218842d16fa3d3c63842b582ea039436a80470c26052425a817b0dae142c2838483153105d61f281490a3d05c631c80468293011c31c80e5008e1ad436681710d92142c283814902ea140c14e8ae51592188c387871715c629bc393869709ba20343cc8a7b055a284c51b429d8a76410a0bac0e5008e1ad429d85490e2a17220a4c0e5008e184c36b8f1681cb011c1f287ab01ca0524309860f02ea0ad414e8482856b011c3098505150a10420bac0470292184c072850507ca10441eb847e82932d9c1f280e505920bc40ba87ab0292011c2828507056a23bc207845f08fe0fdc76384b900e22cba178c34b06920d1c34c42b5856a2a3453086950aaa0e843d2818908fa1bc2164c17501ca1eac0a480470a12141c1f2890d159e242c22a847f06ca2d9c15a8353177105d607287ab008e1424282850702ea242c16482f106ca0f5c208835285e3039402383e505e2184c23f42f187ca14243d5850702ea243448580e505e20ad41f081830592011c53f835285e3011c2b7856708d50b263d581750a1205242838acf008e18e43d5817516ce141c284890b121a0ad41f28bb882eb03943d58149008e141c1f2817509662ecc1a58613081e0d944778bb9008e176c2ee84a70c1905d605583a101ca1eac023850707ca12040ba86110d220b240d0819f11a60fdc48e8f1910e23c6c41984e317550b261a480470c5a15520bac505008e039416483e509021eac0a485070ad60d4c00a88ef1d5e05d2164c613096a05ec0bf8487130505d60728505081e12d40bd817f090e1bc432a80e507ca12044ba84b900e23cda072c7ab0292011c28485050a16141c1f28adb120223fc564817501ca2b9431a86910c860ad47de83a10aaa0b241f0858515fe1bc41c38b8515f50b26283850b0f56240447f81491592011c0728ae50c8618d42848adb07ca05d434882b51f7a0f645c440e582ea05243d585070a162b242848adb01ca25c409c8103061605aa121c6950aaa0e8425b40e5808e05d40a487ab0a0e142c2848adb04860394285850705923142072c277050209f4285850715921904571830314de0394164c4e3153103965be8c3f174a30a41589005006e03920bac1490f56141c2858ac90a122b6c02384eb09da2b944b8817504870b9c17782ed14de29340a1869b05c209cc19a4175808e1eac0a485070a162b242848adb09d613b4121863912e22a64572845f097623fc31186cd02ea05c436483e50d4a202c3a1815b077a0ecc2778ec718c215f41a942438f56))))) (q (q (q (ReplayFast.packedGroup 6 0x179c36b90190906104c1b783a1092a0d3c1bd849908b90e8624a824286df0dbc4e7849b13950dbe19282450742126c506434181661b7436b806d01ce01541a38341064e006c3ad810f00fa0da6013835781b23c5a1a0c0b30dba1b5c1a38081160e05742a388030f7612bc78b415d80da057212dc011068e169c2be872d14e2103c40185a501560c9c1fe853f1d4a1b7412d85891dd1096e05580be8487280412289bc802310dc0ce80108297136c0c88ef880230044163808f086e090c05b80e700aa0d1c0368fe30902052c3ad83e107f6123c134414b9606043c12d8124806b052c67f80351b1d052e019803b1a49023e2c286551005004612180b90f360da40f7814b011e00441bb41ef86821e7c1ab4011886e090c02a879b079e0dbc3ad80111fc604741eb87631fa60eb20a5c0330062047c3b9408f8f36090c21b89db06f602e41b48077076e023c39987310f461d54219814b00aa02e41b4838b07aa039c5d481ef0ae6155c02785b70cf219cc37886ab0b9110ce03b83b7011e1cc43aa872b07161d7c0a58d71086635a2253c37b06ee121e1db8369890e07341b444879a0e079467d443780aa090c1fe872d06de0b1c2f444198f761bc409f8f088487090c7f1843684871c3c20782430c09103e2eb8ac484871a1c07383470afa1cb42cd880301560c9c32a85b5160602fc80c808b160e251c20c84ad081e12bc1218ecb005200041c28c9b090e07340354487909621242688850886f039c02a8437017e02ac396836f06d60e9c29b85410312172438382130d561bc221bc68704d21e6c03483f1094e10dc29f86c3147910de253868704d201a41f8809d012a02cc01e805501ce0d1c7ba8ea90966200c243843709a20eb2259c79b0afa2512253c68704d201a41f885170902039c02a8347007a02cc04a809d1eea3aa431084d9090e123c1f04487960610dc20d80d909f6326a240c853107a0924422447f84da0a0a23ec4db0fae0bbc49f879088d70b8482544678b6216cc37843cd814617441e6445f807a007c010807a88bb27a44f044578a6e2d7214dc56b0c260a6a201c5b10b6e3d4a089c1130a260364201852480f701541a3802701ca01ea21bc655168d1046078812488071b5c24143e193aa262412489ae87bf09244c343d99aa611046a8436f8b0a19541b743d786f607be223844507ae0f640f781e506ae34ac13f8d6a87b30f5c6b48d351bb609fc1a043d783aa07640e683571a6209fc6d243ad92d627dc1238a68874328441228a6a87133f6428143878aee13fa1bdc37b1ac207646c9437b83ca07346e6437786ee07940e68dd486ef367c0ec8d6286d307646814367815602941d4407b80f61e921abc3411aba07646c5434183ca203a19fc6d70dce181219dc6bb16c10cd60548240864f02ac2eb83fd0f490c4e32a848286030fd426c841c85e719343ed42f18b1e2cc2164c59b1295097e23a8e36840710bc71d401184060f3c757800f00222f641b5425d8cae24a212dc6850d061b7422e813d0319093e1748f54849b133c3e542318aca17fc2e4421b845e100a106c5131f2d08262a1853b0b4907fe04585bc83e7186413641e7810240041ef403f807e2cf20dec029160a075c5c541b9897e0e6c28d8fab0949069e389821a834b1c5c19d419b82f6059a0a9c1cf03a2334a0a8c1e71b550336066825c829f053c6c88d9a829f0ecc1de8d8e829b09140a740d59cc2396c1bd8e56811b023468c8d1d075e346a046c08d1c960ecc724408d877a2e42034c069135227d41238a5c80d31c8450189be80cb28d4241818d01aa3fca027c55b03e501362a3853f0b41010604e8f5d1ffe012c015806d017e01047f9404b8a9a14fc2e4404188c203ba015c54b0a7a1722005c36906da0f7c2a083aa80133e840b34001800230140048151044e2d0c0058b93006600a40e681a50eaa1cc4015811f1626012c032402b86460c7c0a88b1918be01dc5b7814d0119002e18f8323180a00240a885b70442007c1138b4300020b9c1908615180a00a45c981cd0066000461981a50eaa1cc4193831f0646054458c8c5f00ee0b9c190831d011a054c637800b183a0a445f3802906420c7412a82910c5228aa005c31f06423e6413c904118d231ec303842f16d10026602802917260734000831f06460c740058be9163216dc1138c5f04422d0c1a08077006600ac0048c33064e27ac02081a4805700cc01481cd05ce0c7c1918b6f1e5e05340d28041127500265a18033180a00a40e68271183a00ac0d280690e9a00243ac81b880572d0c0198c05005207340d2874d0eb21dc4026802b04fe182c63d404d805200cc12b867f023e2c4a020c7510ede1d54398824d05d20232015c029063e0624191897f04be00241d68c7503f602ea005cc0500522e4c0e682e7063e0c8419182090456022c0208073183a0b3c4f38291186609fc63d85610c16069c3a6875f0ee2002c1064001980a00a4623822517d205440008b130096075c1148b43005608c45c94001980a311c000822502a22fa4014822916862e4c0de8033039a317c0cd875f0e9a0692000cc47005206bc63a800103fe08a45a1904d180a08940a88be91726119c13e874d0ea631ec3af87dd042214cc13d85ab16dd0006623825b180a00a463a81d9188e08940a88be9009a317c0cd87610ebe) (q (ReplayFast.packedGroup 6 0x230c19e88b3114e0d1c1a483c506832d4c54488ab068222b21e2c04111860cf445988a706da218c1f283fb115615c41cd87b10f5a0f120b7c4c502de22b2020c04105e10eae07b816680830eac41283391166229c02084f3115a0f341d088ab06830e6c1a043cd8d3e00aa020c69f008200aa1d5c69f00563ffc34f802b068e13bc45b81910dee229c271836d10c60d241a588ab1642146c3e687cf0f5e1f842b888b3175e0bcc44843a1868e0d242eb83f907b50db61b68feb05e21c2c29080b11156229c19e88b3073613c44568341914e22ac1a2834706920d2c1a0433d89ce0cf21b6c02b1fd61dd417843698c961f621b2c3450696040c23442c185823c1a19ec34906960cf21aec68d02950d5e7ad8f9d0fdd0d061a78e7906be082c4574215842a08aa19cc4e902710bc645b82f1093622fa178c48f05e222ba179c2ed201102c62f18347069202c41f142f18caa28d212dc3470696082a121c34b092a1264245891b1606240209cc1391f89079e1248f3282d703dc0b541d9876e232a0dcc3f5083904c609889bc835b05b40bac9dd0932272a0b6c49b092a273a09fc49b092a29aa08bc10f0359044e35b86ad0de1039e4be85028023044c347832f022e0044005805f1e221ea40ba80e7068e120c191806d031a0364041823c8227002c02a8fc3074e0cd203dc61708490196302857d1e6d010638a8520802316143308802801701541a3800b008201940088feb10c2044c4fc401189360042032c01100ca010403d800b048e3fac09f849b02d904fe45c8055068e044a008c011001601ec0328feb03cd01f609f8b5a80cb3fac020806507f601ec0088357093609a2032c041015601ec005825b002201541a380bf00ca0db42c087a508be151c2a080ab017e0eac0ae831d0052267c4c0835705e208bc5fc4065808202ac05f807b068e019436b86e70dd61e9422f80ab017e2c1c114815d06721202032c04100f6002c0738055068e019403e89b507e601a203ec0ab063a043c05f807d1df601b45d0836880cb043c02080ab017e01ec036825b0022039c02a834700ca0c7403e8f1701b2009c4298857107a163c24f4065808202ac05f807b0016096c008879b13020d5c178822708dd010603d800b00da004402a834700361d6c1b58585037202dc7f9804100ca0d5c24c8f17082626b2032c75b00aa0dac2c281b9003606240be80e7021e01b403282bf024901067f581e7093605b428f80411e2e149420d84130e1614020dcc05506d616141d3875b003601ec005825b00221e6c073834703b206e41218feb0936079e53e824713f506e62a0853703ce40640dc42439fd609a20ecc05506d616143ad83a7003601ec005801101ce0d741a381d903ce01b418e810f1e2e0364013807d0fa1079e18e87191e0a148412186b10de107664da898106ae26ac17886fb0b9e0fbc52f87af0fc617aa03dc00b0022039c02a8347081e079c05b83fd07fe006c3ad836b0b0a0bcc0ec807a85e70c7438b83390de21abc12141d980aa079c1fe836b0b0a1d6c00d840f04b6039c1a380b70c0207642e28243821e01b437887bb041e3c2420c8eda83cf103c005825b0f360d1c3028f890dba1c540f380ab064e02fc0408b0702ba22d4452884507e228f20f3c40f04b6181438a8f89001600443cd807b14ae251203dc9b3093626da005c25b00f6002c20783ff1245002e03d832504b61e6c02a81e700160fec76b901906d615040dcc5c90a620f5c1d6400b80f60154005836b0a6e15040dc400b83ce092c122887500f601541a3800a83cf0c9403d8055068e1204121811387f6002e5af81e71eea0d1c0368ea907f602ac02a87f30db21b74089820f0015090e192806900f6039c02a836b074e14dc2a0858520321724298870b0a421ab43788001069e0f7c4e641b98a4a1c2c2e4407b80f600441218131048a126c50241318936270203dc07b062a096c00880e700aa0d741a38341081e18141f280b707fa006c3ad836b021e15042c281b906ca262c4ee89c50b8a1bfc2868a5f0ba2277c3d887b50f8604c44ec8ee1041e2684190868d05e6265a098c39b09961a2c09887ef13423c744994365821e01b41228a1d140e17142ca81d90f76083c7d083a5142e13fc4a0839b099a3a5a0dcc0550682103c03d825b0c0a0ff41b585850eb6006c05b83e50022039c1a381930e0a0d94122849b0371076601481d9039a2ea20dcc705032628242e28a2109ae146c3e787e103720c7c4f8836f85d640220dcc10f0f76083c378812b14321a240dc4365881e096c30283fd00220d7424d898d138e17141e684d713c90d06192801104d20d0424d8357953627821a0c24b048a126c50f407b864a096c3cd86d70db21b741a0826906ca02e404a806907e20d5c03d8a3d090101ee05980b90f4a01b4073834700f6057406c8ee90a823c5c40143578166039c02a834700361d6c1ab8f7486cb0c941a080110e3601541b2836d0a6e40641b786b30d6e3bd21b2c3250682004438d85c707420d0400883250e3610041b286d70d7217045c68a5906df0c941b7826887430d0400886d700da01541a380bf0156029400d875b004e0c9455b82690906104c1b7c49506dd0d061a083a100360f8605583fd017d0e8602a879b0022096c1a08601017e02ac1b585370eb60d1c0368ff3156e) (ReplayFast.packedGroup 6 0x242412882fb1fc6010417582c111310bee1e8890684a323ac0cd89090a9e14f41a2834b04a2241c32486271cee10b47314251919a23ac0dd825106721c4447e839b0fe6238a0ddc34506920d2c0dd4251833609441d5419b89ee066c47541bb9cde10b472c419b81ee3d144808497120e0d141a5863d102102c60378039033602c40dd82fb105213dc46f42fb80de00e40cd80b103760bec41a8179092220e217dc03900de066c05881bb05f61a7c21480f907ba3cc432088da85f706ec41484bb09da03e446a88d11e62059c37b868b0c4604dc35288951dc620120ddc8d50912232a058c03900de066c1a4834b01620edc0dd84290912123427c891b123e2ebc0d383c3113906ee1db803900de066c05881bb07ba0f3447d82fb11f10f3601c806f033602c40dd83b707ba0f7c49380f902ce05ec09b8125079a22821efc03900de066c0dd81038206190479843dd892223c448f80f902ce05ec09b8125113a0f3615f83c385d601021dbc03900de066c0dd84f7048607220ddc8350912124441681791071066e0dd819b1e8a0d06245882c833706ec0cd848b11f5066e249834111b620a416380f7033604921a0c1bb0a9e14f41a2834b068220e447c864901ee20421a0c0b103760d241a583410a02069c5d7804105d620821a0c0b109160bee0d3804105d6225c160c0f71e81076624588ec837713cc0bc8493107105e61a2834b0c820d02037c06f092606ea058c3c302f20edc05841bb80de096c59a81bb121213c41e841bb8d3e034e7ff802a80df096c01c806f0376241c38880d311d613c427288cd121223f40ec87f311c63da47ff890283b30bbc16040d381a6076416040d3868a0d2c06983cd1cba38cc6a4842f04f2398a0ecc53d0a8a0bbc484863d0b8a0b1c1ed41bb80de00e40ec82fb1e0a010417781bb00820bbc29e854508a2122c47d863d0b8a0f6e34185a304bf01c443b41bb87b609fc13882c70376097c22288f887b70d141a582c7124e23e435d881085f70764037803909e20bec13b41d980de00e41e1817901620edc0ec88db0c8213942788345069611b407183db05830b0402043db91a204bc46f868b0976063c37c874483b302c41e681d907850f361a583da80df096c01c834b00de0f5c1e683c302f202c41db88cb07b7034c21684451c6a352c13c8e76879b051c1a4834b07b623e40d3804105d20f3444b43db828e0d241a584891236069c02082e9079a22721ebc24311d50f365d784fa81a70d141a58431088e3972037c25b09760d241a5806f01a6240447e8191175e13ac44c89090d1a0b5c37b82ed15161e1407188051e62188c35240d380de00e424780d2879339fc23a8e78842b0d1c1a4834b1b2e11d46ce40b1868a0d1c1a580b081a70d141a38349069624345d784eb113a235448f82ed078605e41db80b19cba11d472b406f84b600e425d8347069204bc10a83c91236240447280b110e60c6c0d38041031e0f341ed89170e0609241eb806f07ca034c05083dc87b70d1c27743d7816215d443943cd868a0d2c17783c5123d0f2610a825b007212ec0c883c9091e238c058886d03ce0bbc48488cd0b8a240c0dcc5cf049206e20f3c0b110da0d1c1a4832716a6240c1f281e682f30d1c1a58d1f08ea3482069c509068e0d2c3cb878f02f2034c23b8e68879301040d38b38860701040d3890685f70bbc493864101fe0b1c1464215893a051c12d8039097613fc181891b1202235410a81a7008108561cd83c3025e063c174889d0b8a245c1f582fb042a21ca1e1c34706920d2c73284751cdd0c0e1a2834b06060f1446d4303832204bc1f4830300820f0c0d382fb120d0c0e1f4839b032204bc382851b0f9a1f041e487af06050f261a2834b120e0f1631d834087870db402081a710f50c0e25284a10d9611d41e442fb87360c6c2b885d101461ec41b187c308ee128213bcf050081080e1a4834b1e7a056444c8baf11f905660c7812f02b106ee1a3834b1c8611d47204039840600e40dd80ff04ed034e3e0850b08ea11e4069427784ea096c475825f068e0d241a5849306e638f46c18e3f1a2e39042b186091e9215ca12fc345068e0d2c12f8e38837700e410182e71e6206ec14482a906160c3417c8303105a23ec44b8041031e201c3c382d683773cc4186826f0a9e00941a4834b0fd606ea0e4c48f11e106ee1368baf05f6140201cc203050209f413b834506960f0c01c84750376360468a8d431c6200cc2f781c90e6a1ee4205852b204607846f841bb87860dcc01cc345068e0d2471e8e371b06351468b80390ac606ec78581c887870d141a3834b1c720dcc71f42038696080c216844707860a0413b8d468787080c222842d068a0d2c40882751c85080e1a2834b0786204413a83450696080c71c43c3868a0d2c14082771a8610c471c435783021bc2150c65705410d0607f846c85e30d2c1a281ef81fe11a20f4c5cf0b9a219c05888c6836b1b7c36a868082df07bc0f4404185e20104461833d1166229c1a3834906820104461833d1166229c1b68863068e0d241f283ff07f622ec45585cf01460e6c2b887b10f5e1eb43f1816f104a13341ab86c5078617ac1a78375115a13c4747416f878a0104461833d1166229c1b6886309ea06d44488991062205ba1e2c08b013a0104461833d1166229c41284cd0082))) (q (ReplayFast.packedGroup 6 0x55440d818f0006065443e86f905de08ac050808b10de21940378fed10bd02860d0822b01160932001c86505ce3fac43081551036063c00183150346067c0ac81b310e20ffc186887d0df20be442f812d04520bcc0fa8b5f156e201440680a110d21e143cc850d05ae0cb439282a905260a7c42e41b383660c3443e41b385ce0be442f868d02aa206c0a5c3f1029506562e2800282b3055440d800309c6171443e41558616090a001c003049e206a001c00303d2217c0ef8feb10c221d438181a3031e04b4174830d05160a1407182a9065a1e5c3a18154800721f47f58861049e206c177818f03be068c12887d70f2e1d0c001828b01c6065442f806f10de133c0ac41959fd62184177818f025a05560aa808b1719000e43e8feb10c2093c40d818f04a21f5c3ca87e50f1e1e143cb87430f261fec17781df10ea1c0c40b8195033e0be442f812d05ae3e2c0f782c305720b1c41e804d10ba21e40f5859104ae0964326866f0c4e189412a80030b9606cc5ed831680071d243a5873b0ed20844001807501d2055212ac5ad0bd907be7f58861031e1f5c3cb874303460a2407181ef1e790946127881b10fa077c7f5886110ea1c0c0d182a9050a0a2417c885f01c63fac43082ef031e03fc43584e1172d093e0ef81a3061603dc14541df80960c3412a881b10ea09447f58861034606842ea885f04b620f40f5824f0f2a1aec35987e510ca09dc438852307ca077a13bc3f509b23cca12dc19f00e240ba12ac311048509463118feb10c21c0c0d181a105ce175442f82e9103618f443c80f705060aa415c82c310ba20f432681eb0b2219bc3ff87991dca21c427a81c8848702745c64215833e36b2101cf9b1f22012a0f7c4e310c901be0a1806e83d3068c0d082fd0ba9079e422883d10a6210c40c82e90ae9076601281d900ce3c7c7ba8fae83b3009406180c1014e3dd20e4c3111e6905060128140837715fc0fc8f26833702ac818417983a618720b2c6530b15054617b8122829304bc47f848b11dd04be24a848f11d1040e0978103070a1fb209cc1390c6e388c1d78e168273388471283b51c2904be0818ce506f2339a081c38107260e3473d40d3888a10bc74340c7888210fc2158e888163031c706406f8346068434d82e48083136c35340358aca1722015c15302a1009612d803502f2010401280351fe223c4245802a806b00ac01a802505e10106247802b804a0d141a5802b03de23aa015c02b105e00942a7853d06920d2c214849512023f4429080411fe21bcc36a870b031e241c25889090c9223f417784e10c4e0cdc4b7402b804a0d141a58139005601bc7f880b111fa23ac48084bd01ee35546a884311d0d02c607b80251fe204e41a2834b016212246aa890d080a353c2218e86816300ac0128ff1039101be206802b86ca009612d8025091e00ac12d81e880573ffc12d80250056040c01ac49308a100ae08187110056096c0128035011612ec1a383490d0e066c1a080b91fc601040c7806f11ea079c381835f016207641cd80d3071a33aa058c34906962ebc19e88971ece23ea037c25b09160092015c02b04b600942458179119500ae46d825b09260096012804100560c2401280411e0600ae037802b006a022c48089090dee20bc0c884bb06920d2c27f8baf1ece2262015c02500823ffc7cd802a80df01bc01a8165004a01040588b3880df00d40b28277004b00d404584bb00de009407f817909e2139479884f3120e242447e8623105e1bfc097868b031e0bbc0a4402585f601bc01a802503763ffc0cd41bb92121be4466808b06920d2c4178501031e2ebc7f68898804b0af434382c70a9e009431e830d01720a14789826d044e0bfa037cb35120e05e41eb4035837601bc01a847303d32ce4121817911e106ee247806e80730e4473e403580de00e401a848b037613c446541bb84aa124c28584bb037613cc272882911b6234446f87111e4a1a1c345888507ca0c643278fff0fe6236446381e90dea0d7c3ec86d3100a1ecc52f886706da0bbc35341bb8916232a01ac1bb00de3ffc01a802b0e160cf40ec839b0916079e3f988e0806b06ec0378fff0a7a152c1a28347069200d410a80d30b921aec2b1869f067a076476987530fba079c24983730c5e3a420f3c0d306920d2c20284451d2906ee7ff810389e200aa069c345068e0d241a583c880df096c1a28349069601bc47581031202034c417833911fa23340cd83a111c60e6c1a78e7f086203dc6a6419b9e8a00aa069c103120201bc475803904aa126448380d31ffe23344758499120e1c4429e854b0fe6238c0cd81bb0b920e6c19e88fc833723ac24c89070a7a0d142a2834b0336204413d83da83371afc015410380de125447540d385ce069c02082ef121218f4163828480df01bc360817901a62ce2037c06f008200e412a80ff057e0a0a037c8cd00de20bc081890703362424177818f007212ec1a4834b040623f45d784e51132240434681e711c60fa477c420385de063c37f825504061f7c154866b12de038c141420385de1e443f08fce8337040c2788b38820701bc417803909760d141a580b10082040c1e2890882070954177834506961904236828501c60aa41018fa70fbd02c61928665060501be2798103167100e601c825b00de02c4417819b09e62ce4081819b8336) (q (ReplayFast.packedGroup 6 0x454422406f8a8e01bc15b89530d4101e603c81b3103901e60d181a10016175402382e90209011e00581b3008e01e440e82030b8a2204001888b049209dc4414079808e068c0d0800b0baa01e440f81130406223a089c1a30342002c2ea800301d6227c1248277112501e60518003033e01e408982331b59044e0d1819f00f236e405182d3008e044c0ab800b0b8a2e34101808b029a208c09b88b902b61d0415a414d84062292089c1a3033e01e46dc80a305aa0b4c02382150e0a067c5de802902ae141c0058003063609241228b8d01d6022c429883711ae081426c815b1b961cfc1b4811280f3028c023815700f2000c11a82370a0e002c18d82d302d617140a64157832606441018822829b1c1437e87011172069c49040478366028c0d181a100161754001831b033e226c4198889025a01e410180eb116a24542ba818f0e06173c12480471b5a08d40b541379046136445241158006208c45c88a50322173c123830081d7171400540a380163c0c09b800b000608b42e280a31046211445a88b9114a06440f585cf0601028e00581a10b8a2e3404581370146000c0cf814d022a064c1748837104e03ac40c85cf07ea35b46d381cf0abd053609b80a3000608b40d0883304d20ba46ee41378146002c00181a1026e22d441982e91bba17141248914826f028c00580030346067c0d08b8d0116171409b88231172229409681910b9e1c0426c83f50d9e055c2c680e3040202e46f581478d760a2a09bc08b0006067c0c9811505d220dc41385cf04920fd40ca855f01722c2208ac00b000614fc0d080151bba092441b88d705b213644878de70d7613ac6f488f306b611146f240a38346068400585d5103e226c0d181a10016175444780418322068c0d0800b0baa000c2e28893113e13640dc400b8082002a037c1a3033e0aec150404180820b1403740798006068c0cf81a11bc237bc1178db880df14fc2a686a10b3a1722020c1a305860a0c14280ff1221002e101806f008201e45c6800b013a116a005cb8d040621141cc8003045a067c051824711720c9c45481151abe078c666800b017237141e38dc8822b000c0d0822f039a35ba051cb8d040621142a6819f022a22941188f5114f2382a03cc041073201bc10180030a9a067c03c8245171a0274025845b064e36b46bb811503a208c466a8e0b1ea21cb47028e07075e0f1c462407980de216c4218b8d01161be404e88491032063c7f6404180de080c02080790146080c09b80eb0042153470483a91db2012a03cc06f00f2080c09bc24308b501e6020820300f2028e121882280f3010403c8243107501e602080eb0df2028c3c887e100f22e3404e883309ae209a075c003048a2e3404e88188147068c0cf832b0efe0aa40f4885080f31be4020806f00f21a9a050c3f5104d01e60d0868d103e0274115404180de080c001814708b601e4051804102e604b44478843113603ac12284db0f1e1dac05086cb047206c4082c1b310fd028612680028083080c037814708b601e405180a10f2e202c02080eb80061be40c78553048a2e34421885101163f92020c88f116a1a3437b804081431d0c101806f028e116c03c80a30342028445a8b4f0b7902863a181a301d6154c3c887e10142226c26d816901c63fa435440a18e860284075c003048a2e340ff88508143028426d84e311a502862a987910fc21be41b74079840601bc0a3845b114601e409682031182216c00182450342028c050891c81473ffc02540a18e0a2d3c0db4079825a12ec03c888d0142247426c88dc8143080c46080a111ce147c1fc804a8143063c42d8003048a05dc00180a30ba20c6c0d1819f1f260d8c3db81050f3207bc14f40798406230442d8003048a067c397406f8406000c0d181a100de0b7c16e81f50d1204ac09b80a11182216c446891310760914155818f036201e407584a5099a2372075c0030f8a1f243b6879912ca3b9419888e7123a3b6449240798142216c0fa888d059a000c0d88203118209140d1819f0342053403c8dac8143068c0d082dd026e07d416682030006067c050817d042206c41278823048a2e3412a814d00f3356c6d38da91de616bc03c80eb0eca1d7c69987770e9a09fc1288db684ab000c122806f0362067c5838dae84a33acc3ea424f8006080c0d181a105ba04dc050817d03ea08440d8806f05de22c4267822b00de22c4001819f160e093c6e98db3048e22e419388a5073622a2127c53f0a9a17247ff84fe84232204177881c82fb211417788188143080c001821102fa06c405042118346068416e813705be1a240fa806f000622044438841103a09140c784cf1f0d05f6101817d0143068c0d082dd026e01bc422884f10321be40c780a082fb080c03781a303420b7c34482dd026e1b54001817d104620c412286f905560cac3c887e10d4e12ec2608521106505f6012819f0342068c16e813702fa0b7c370868900de080c00185510a7e15342a382111b96093445888a50b9213fc2108dc7073622a41fc87a4849b09140c78f86842301bc27184cf119d07d60d1819f03420b7c16e86df054d07be154832883d30aac3fe8888800727cc00141df8ffa21020d9c2b90346067c3fe4195834606846f982cf1bbd05ae16a829705323b7a0acc30f02d5055641982e91135000e7f588610342) (ReplayFast.packedGroup 6 0x292203cc0051d9501de00280ce80eb00143784063800a063202ec2a9072a07b42bc4051831e0ba42298f3c8093001430b87368063001402e836a805b25dc016400580620e14002403180620dcc0024031800a0e7c03f85150e5a320c28a850f0bfe1002009c05303f23d7a002c7e7000a00c41638215002601fc0028031057206ec5e185150a261d6c62e81fb172900c60c3900c805f150c29d85a2800b001410d8031058e143c2898079005d00c6002821b18fe1b6c28785130dd230d4340866b005f2b54003c48f159900160028063030e143c2888107000e2d14017812508c6058a017c00500c610240838c6d00fe047c5ca8b710192066401b902b0e721d4c024810700fe047c5b88199172a0014031840918da032481587350f7214543968c5d01da09cc60f4007800a018c204810718da001c2318b71019200c421480750686061c09280e90e6a1ce45ca87b90ea6065c38e802f0093004c0d580c4805f0124214800500c610240838c6d00fe14543968c5d01da01440fb4007800a018c204810718da01fc0c3850f0a261ba428a802f16e2001c3968c5d08ea09e408f80cd0546307c61a877903761ef45e180ed0522125451b402f800a018c071808b030e143c0c0851102e200ba03ac07700ea021a017c6bb005d01fe0c58187024601fc002895900c501fe58b837300fd086e00280630332086c63f8b83085a0c1c655421b833200140318445085e2dc41838c6c8317062c1cb8381002601fc7a880ba83ef307c0fb8bc280ff0854009807f163a0e3462e42158716086a0fbc1f70a69033661a81870dd20a8c60f81bb079603320fdc50f0a260e0458b81fb042a2caa10dc37f0a26145462e83970eb62c5a10ac1cd1811021e631808717d905661588a3280f3143c289849b001b124c5644005800a0c341858078800b001425d8181001a1efc03c400d8dc61b6c5ab4005897606040068159000a143c2888215153e2aa42638a90842b085426984bd1545085654a84c1151d01e6002850f0a2200b45548a9f099e257a016c02d12c613044ae402d8986136c551400d800a1444006802d09aa2e6a016c95d097a256a002c767000a143c28a802d07620ed421a8767005a0014287851508020ee41d8821a805b00142878515005a318c1dd8406805b001428785150802324404b83bf1691001601686ed0db6181400285150a2208541d280790fce318a03cc0050a2a144410a83a5005a004c1e08b4901720e3c58f402d800a14542888215074a00b47a88c63077617fc648402d969217fc1df8c90800b0ec41dc83b5000a17fc10f4005876a0ee41d880130fce2d146338b95181202e458b8005044e2fb2002c02d0f8e0e0c3a680790009087e633821b812e2d2a10ac5410a9a15240e940798eb2086a006c50f0a2200344b4895f098a25ca006c50f0a22003403c8a9084230814340413386c204ca107c4d709f9081631f863302a90506185814083bf068c0cf81de840705a4091405d80ba0e720ffc2b90fd507f60bd8167012602640b441f58a8e14fc2d2415d8b0220fa012c02502b907be01282c8807f009401f40e5804a03920f5c025126907a60128ac2827b009409e4009804a00220f3c02504790406012810083bb00944a541db804a27f20e9c0251539072e0128b74837b00942dc4089804a02220dcc02515e906de012820e834f009478f4135804a04d20cac0250c55064e0128ff281eb009407a40fd804a03f20c8c0251ee905f60128a4282ef00942e94173804a087a0b5c0251d3505a60128ea882b700942dd4157804a3aaa013c025004d0556012855482a7186c2548426812302440cf816f0016055413d815282ab067c0b7800b04f634ca048c1550006068c0ab81b1012200dc0e98df7102a38ba048c1a31afa35cc0488d7e82af068c0cf8d5b1b6a36a46db80370cce05320aac19f002a05ba0a9cd2d03a634fa0a6c60b144d045e32a811705021a020a3c1470936123c48241479232124c47f41378052128c0c6413380522ea40ee8b8e825b1b84302411582fe0d5a050c53b0141034e22080d2808f011c2404113839a054a082c3510379013e2b1804e81df042c56c40eb8ca218c2056c70504d5028e012822d000602b2050c543144901e626f89a2808304cc077401584fa002e12180eb00820054005870b01410056020800b00f2067c07588370146206408281db104e000c29f819f002a14c415c882b06b620742c9834f16e5041603c80a31032067c0b7800b00821c2c0d1811f028e148203cc00b00821c2c075807901432e34292806f0a7e067c2a380b90b3e0b2c0fe4079814201e407582030016010438581a303421754001822d171a022c05188430902211442981e7025a1c0c1f281b70976148a051c19f00e20802050c0790082080c005870b034606842ea819f0142080452a8b8c8143210c174884480f32e340e5804101d6002c385819f00de29540f8406f8a7e151c2d140478006091412388b88083080c0758003008222d445c81570b9e045442288a5026e0fd436782c30b1a1a82020c1a30342002c2ea804702aa01bc174804080df068c0d0800b0baa011c0aa870502ae141c075806f0146000c18d819f103e20dc05082cf05a2173c1248da90b520a542af406f801601e42e2806e80f301e410188b480df01e4101888100de)))) (q (q (ReplayFast.packedGroup 6 0x3e4428b82a9024603fc28180bd022a3cb424d813f129a13f208acf21022a05b2040c097058e07d403c8095013605a4016814080f3051c016c2c7012e047408f802d007f07d40338191012a02cc04580810e5a28fc1048a7100e600fc01e81b704161a740dc8078805b025c2ff8097058e07d400381bd00ce020439681bb147e047c08e806d0552076400f84611d7a3e440fa8a710a2e08ac82585fd0aca0acc133818b0356107c14581990d3610a43118171005a2cac0bc8dd705a607346d041798a2e266452b849b0a3208cc23e8960800f025c0bc82c703ea025404d8169000e0a8a0bcc007028f086c04b40078452025c163806701021cb408f811d00da0be413785ff03ea082453881d903ee066400f85fd0aca074c0c580c91e12105c0034141854e076208ac29319b636cc0e88d7a812f0aa404b8115033e002c0f882e71ef2216c42483e5041e3f7c4224115822a03fc0a08095013605a404b81228283025c08a80bb0e8e0294053822c817b145c7ea80bc822b025c1638141012a026c11381691e32045419781c314fe001a0a0c097058e02ec2f880a7038204560f8816c812f0b1c28b811d023e025c1fe80b7022a14fc005801b203205040a38f9f0dd6018c13e8160828304541638495093623da09bc469010e032a08ac097016e02e41fe811f023a145c2df86010bf2276c0a08429041a116440981d30cba162c7e9848300220e9420981a700fa3c247cc811500ea04dc60a8bff16c605e45c5420d823e04743ad820d04621bac805858b0c72074a118c1b700c6012409a84ff08d1083608f811d08e211b402486eb2016162c0e98283061606f20a0c09713b617e430080b7023a0b1c0a080071f3e120c0088149036300041c58c14829306dc03d4007892a001a0a0c09713b6170c2fc86010b7e02dc08f811d058e1b7c375820d019e012440880078936001a09cc22b04623b740e94097858e145c19f80970a8e002c11483e10eba051a04bc9db067e019c0ec8025003e025c04580b3007e3c5c0a440978b7e076400f80250752276c096811f023a01b4033851703ee118411c809702820e1c09c847104fa09cc2354139825a145c2bb802d070e3e944ed833f02923e7c24180110c3e36cc14d838702720af422582c104fe06c44ff41498eb600e204bc12d049e00e2011c5ff012e047c00580230a8e17dc11483e103ee1d7403a814902a7054c23840c583ee1184062407b810e01ea05ec0bd09a613544b14241967e0c2c080423384663a04120402581560c9c2eb819b07c216d43028b551dd21b74012422f8d7a002a0ebc52d0e5a3dba04fc22f013d06361068074805700ac6ba8cbf03ae3572089c1af00523ecc0c6402b8056044c0f181e119950b4636f820c84b3077412c86ab00e90aee04182a0856f30040e68b8e856b28fc168837103db36140e68dbc810307d4055832709de0ff41f08a831e021b5c36e808083d30ad415d41c583da07a415b405780ae0712149c293199e073466242d39c2a35e409c8bb685a328fc3968dfb06e237f2165c087084901fe014807e84673a0c7408d26807b00f411980268593135c165413d88462042042c13d0109053e0a782c919f90b3e1458f4104d90586238846d02c212ac27f405d80ba3f82166ceef1655033e06786488597138c4994039950e2a941bc803882ab03a453f81548593053c22742c186b20e1c09c8471017a29da15ecd0f1c2a38a469d8df31002389215dce1d06e6385215bcd791b62073c6ff42b5870a0de470842ad926e24ac156892e856301dc043846c84f309e40e5418d831a253a153c0f102450a8e13d8122854305a4013807702490a661bc83851a450a5e4de848f13750a564cd89b9055a27920a9c15308d906e62bd8662824306e40904197832e0ef41d78d0c81b30e4470c40c5818a0362149c1e303ae359a148cac702450a0e20a84fe84ff270c1f689ca84f3010c094427783260302135c2511ab106e607d81b881c309bc13d80e084b71b9c36c8680807f00fc0398086846705a4119423d816600f409a8093047909660ee867c84830ebc6944081807a02040728157010e120a0c4c189017504b636a812c802f015c0e0400f802e003a116c0fd0245079e1168003064601d412082430b0e071a007c00f03cd0836106865d02a9095e0b487f084ab09546c6837f1b2509561c5874e81b303640704251888e11242218e8a849f00141b542438cbe196c0aa423d82d2018a11cc32302d2063211bc189018108d611a8e6106fe395a11ac373071639aa06ac0d5143639d41ba8e66844325ec1108e5a846704ec03141e78032079a118c0cf018a0a2a110c97b1ce60ed4736421f823a018a10dc5ff0185085615b8b3683f717a4341856b03b907e60b4812483ef062405f4145828a018a0f9cd871b7e07346fe41ed9b1237fc0e68dc083d307540f08d648357169453880c9063e0882024c1b70091066605f846101c2064a0cbcd0b1c2a0ecc7094097812e15b4560418d8152018a0c5c1e91665061e3858f8083030d3409341519f62054202dc10f0249015e02d805700c505c622a87a682bb2ee41b54005800a05720b1c00508cd01ee002807a820f00140f940ed800a2bc2074c005142903660028616819f00144c140cd800a3b3a064c005087503160028618810f001406c407f800a) (q (ReplayFast.packedGroup 6 0x11b42728426810310a409e40098016002203fc00b037901e600581fc80d71524050405193e605aa012c051004901960d7807e80c303745734031887e00c202ec25107b100fe0ac8a29055e29aa018c44504d5008e236847109da109a00cc9b11302267401189aa800f3ffc2e185bf000e00640d982431445008e1f389908033001c08685c3034616fc12185c50642284c15c826304c2074c0bb82a503b206fc30080750d3a20240d38120801f140c27f84ab08d9001e0078007003202540388af304f10066007800704bd003e2e2800e802f273c4ca89ac801f003c0118ebd141600642bf80171e32088c79685d9064600c4003803f0c0616940838567050900fe0118ebd001e15fc3ce81bb0225008e00b80950046003c2fd86ef0062001c0fa8a63016600fa024c08500c500ae06d80628047003c00b8031004608a400585fd0bfe170c2df809b012a01940c58b2a8047003c2fe85ff1e4200c400381a5038a00ac4b38f01004500ae003800f002e3c84114800b012a00ac059802b004a00fa018c017001e16fc1148007001600c200bc017009100c62cc870f0061008e52b83f112f1005e00785ff0046002c003801680a300a40e781d51715009615b802880470b9c00781bb000e06942df85ff0bfa28fc0fb8023004a3cdc78089670192018402e802d0d120a543f4814b05590096011800f0bfe07dc55b8a3f0bfa17dc0dd8007034a166403583270e5a01740128007034a003c01181bb0bfe28fc035832700ba0be418582e700a2214440c885b10860fc41ae405d838a017452b82ab145e0fb4516406b8bfe16fc030405d829e07840cb4023801e17fc51f85fd0bee16fc003802300ca3c0402e8061011a04c2030c367017d01760dd81c5056a07ca011c00f000e008c2ff8ab70bfa0144428900f022e04ba028c5990bfa16fc018402590920a5c07481d28047003c0dd85ff147e16640038023038a11840fb83e1004900c60f78210804b00c41b881f2804707b46fd400f8046003c0288061000e01741664023804a002c003802280c302e41148227025a002c16f82e301b60762028c049001e0094028822b0432002c18f80b7000e00fe033803e80a31184012800f025a0b84005826703b1009617c800e804716fc0fd400f8046003c04d8095000e08a400581ca8047003c04e8025000e06942f380b90b8608a41138f191f4a05bc010802312ce1fa480c80d507e2004470540239bc636ec6fc809f0022391200bcab7002e0492007c00f0091008601180208093001c43b403d800206da007c007007a0c8c4f98f190bb202a40078217007f01b4150403d805a009400381a51f4a05bc595810f024a038c07f816d13be26844de89b312661fa437c82c900a100b6185800b020206f459f40258b7e001c2f481fb0caa067c0b78851091e2132011c30505de0ba44d34021927217944974015831e003637c8858800f0b0c2e2800d0bfe003400380150436026c00580950406005e07881d8802b001c00682290435001e006811f023a001c163803e800f003400a85ff03b2007c4ed85fd0bee170c2df80171f2206ec75e811f023a01b47ff800707c201ac0fb80c50e5a0ea40ed81d303160324825869b09fe07a4010814f1656073401182991a09008e7408dd70772374200acfff03ea00543878022802f00347ff85fd002e07d400a80238cea008a00bcfdf001a17f411485ff03ee047c08e85f703b203140e980c90b7e076c05f80a50b8601b41f081d703160c2c23089db03763af47ff800705f20384784838902b6005c0f44021937a296c1228a00802f2cac532824513da2872006c00d04523e44005809b012a02740458fff000e179c11380210336080c81d8017016a17e43008eb9004a041403040258016080c16380ff04e2140c0128a9109322a9a012c00b16820b6c5ce873d05be01ec36f8079165607c419787f50fa607940f18ad319e9005e78c8f91001604b47d9823703b20b8c00b80f3070e0b6c0f882f7044226f2010c09b012a002c7c8809d01163ffc05c80b300ce047c4ed81a7004a0cfc0398087007a01e416d875b01a9003600380211ffe00342f882c7010100360038021009201ac08f80b10bf2001c010804900d63ffc08e89db012e047c05880b7036e13fc031860100da019c2e185bf058e003406781370272204c75e400d836e13fc77a8149102200b40068ad481633ffc4ed85bf004202fc09681d906ce0e1c01c801101621b944af406b848205f408f8f2e80430f847ff819f004214fc428801b00d60acc80c8b9f06f60ddc24388d280930f847ff80070b86089478c82c70102019c80c8049074e17e401c4081831219a43a381230176005c05280a703e203f40ba40499fbe001c7ff85c32032025c08f811d061616fc1f0827d05f2012436a8601017e07641b383871dea00e400883590dca2a42024c5c32032089478c85bf1ffe181405b80490101025e000838b06e630540088c8881030b9c03a8063036e1a240b08149102225a453389cb15ae2a445068ad30499012680c86df0dd606340db8049046220445678a6715ae2a44558878d148d01ae0cf81f110a1001e161800680c300a4000806b20a6158c0d480610ea22c34585876f18c901e60ab8482805b0b4478b40078b8a01e4040809707ca0b1c0fa8095013605a4016809d000e) (ReplayFast.packedGroup 6 0x1b400d8531053a115c0258225004e03fc092810901120d4c043402781fe016a00dc01500e2019c0108003000e009c0c180a5016e02ac09280fd0a8e14fc00d85a30071009e00a806d00ce009c0108003000e02fc112802900c603343dd8109022e012c20080cb05420e8c0444029830a4032013c17b201a00860018005800e001200ac0ff108d003e5878b2d029a2c12001c00f0006005407f90190a7607fc092810916d9007607e8124801f003c00181270216042400e8190801f21dc001c003013a003c036800301f2019c004400f8006003c049809901f2080c00ec53f1d4d003e00180f9108d000e07f89db02460424001800b021606443a3400393b6048c08581090852001c16382c3057e000c00e8191009a011c0484003857e0b0c17389db0246042c0848f63000e00740c880c10006011c0078819108a0f942e78f6a803b276c42340198b9e17ca00ac4650ade3a9c80c8846801f001c429400d8aa2095a002c92d1fd6003413e8021003a00145b085b7045602e401c400d8586008415c8027044a014c38f804105f20c2c11482e7023a047c00e80050552012c01c8b9f04aa0f9405b80330ea21dbc0148ef508da017425d8069012e018c0db800f01ba2d7c2538019001a263c2ba89e2801b063c00680150d1a00ea014c069007202dc01b8031069e00f4280402780420b0c15c801d000a115c14e84390016019c03682b9023e0a2c014822b004e11b44088039173e02dc01b8323066a1b84088404181a6013c6ca85591b2500ae04e800986160022014c08b01660644039802a802b294400a8252803b008400e8029007f01541ea401d800a008400e806d023e015422b804b007e0dac29c80ab177202fc042808b00e6087a00ec021000a02e4046802100aa001422b836b07f6010405c811d023e0074073830b00fd0076010807105720b1c02a800508ae0dac1fd829d023e02e400e850300ad010622b8802807f115c758815c80530084161801101b100761858040800b007400280211f3617042e38071007e2e7c02381dd013e00a42c5403f8022023c0d88048800b3e6c2e085c7004200fc3858fad0a4214c40c380b70d761ab408f807100ce079c0028b9f006e01a4408834f00f5001600881b1000900fe7cd8021023e0474038806d00ce014401c8b9f016e100402383e3007e0176000838b205901462e085c7002206c400281c900ae01441fb8a0f1772021417a4057802202e420083cf0dca03ac71585e112be126c4b0405181be3852024c5c10b8e084c11780c4800b1b0400586ad0d6e063400288028043008408180510afa01244a94051973a00860108051017a0b1401080af00a304b4010c92d00410126162819c80430b1c7f5802104521d1c151402180a2002c10380570116089c04e8457012a026c05a816900922d04082806300420ae402e81c2804302745a681f1032204ec010405d9ea61b845a0812304e203fc16f805c8093017c3cd81f107ca04bc5a0812300c60084071827101fe04ac0a182df009202b202bc00b0e8e048c07880fb02610146186820700a22d0400585c10b8e04bc0508057044e027404a809b016a05a4101807703222d3415c827101fe04842ea805914c9015e00585c10b8e1d1c33480bb02460bd405380a5080203f4825870b006e1a4c06d8057091612640f889d68143171c2f8822701410146186805101d204dc054812f001607c41158095013602d4101827101fe175408d81ac8153014411387470cd202ec09180a5027101462e380a900a2089c05d410382060e34518410399ae0e0470840af8aca167c2be810280bf3c44028805f0a6e02ba082c31f020a008209cc2710e1a412a08dc11b00ee3d140c3814481ab147406a40e9842a1e6a056c269012e01a40568b10805306bc01485c10b8e03a404f4137842a080202cc09705d201643ab824513dd0166125803a80a33c4402f805100b208ea051c0a31d6d04c60c980ba825b04b4098838b072e339a098c12d1d0a0e3467940bd833a040a020c041059d017605e849900b904be000838d07162c9a096c393070a0e4467440d3809e15842ae8e8c818f031c0694121835e0cbc01484850dae036a069c0d31d1610b474c40dd81ba264a024c5010daa148201fc5b507a6012200bc03f002d01ee000807a822f1b043634115850a40f414640658ad22e6202ec94d00b9015e03280568227043c21e8a7f038d041e08389d30916272a083c48f092a2722073c46d08e211ec073405d820e29141768a80806300c402e40bd822602f453682ed1481044e05e82ef05d2292a062c09f0b020312088c02b02e5041e4a68956806700cc769410182be018a06bc321022200ae06b802a81e7014c38f40eb955626fc2c789c0819713fc06540e98b060312070c75b1006177c5dc40d981c2036470a40e1870a037e1c58e2681b717d40aa403b933a09244bf4033807600ca01ac0cf006903560b185c8813f03ac0f54097813e025c1258620819f150429c85a2806f0eb41324033806600dc67c409f813e2552064c9ad13a20bbc498404793e6011a062c70704b1009e0d080df1f320864013408d84fa023205ec94912da0bac4a840b18cda38043338e028143100c7a9801d0b91027e31082451285025e31082471279014e80580531f4a02a411f408d96c216dc115408788e2))) (q (ReplayFast.packedGroup 5 0x96c0da8195002609742268115061a00d2006c02b002a043c092801d016e1eec068800d007e01c400880b900da03bc1f28003000e0654199879b01c605bc01b82f905020c3434180b1003227944db8937134a13845398552802b0074015800d00061d6c1fd868f00e205bc083400d803a02dc038802b01de000c006810f10aa1eec01881131f3e082c09280d102de196400a8424801b007405b80b900da00ac077800d0232033403b803704ea008457b8028804301c403680210b2e0a7c04186e70cbe028c7b04029805603bc00e806d017202dc00680cd006e0c341408033005100de00582bb045500ce038806d01de27cc01c402980561a0c00e800d02320ccc0388003000e005c01b801d016e000c0db80ed0a02031a006c01d00da00ac001812503fe0424006835b0a7615bc5b6400d8056049408481ff0666007405b80b900e201b40778007001a00cc3c081951f4a05940148037808e2e7a014c6330542081410e8028806700ac001801d066602dc05c807100da03bc0038033001608ac1508217043200da019c02b003a00340018007061a4112006c125021205ec0ff833300e201b40778003000e1a0c5b68289001a02040198016807300cc1504037973e299402c82348067085c079401d8056049c08481291dfe03bc0038033003a03ec0378036803b00ac0778eff024e042401981290006001c19980fb06aa21dc00e8190806f064409840339ee62bcc0c8402b800600147d88003000a01140154031a0060184105402b8e8e054200cc02b135a261c49889cd0192006200bc5a70056005c01b8e0080571e2c3c14023800606dc165401b800e100200ac07100062eb40db4003803603e4001806700da00aa001c01b01f2005404c809304061e2408480031ff201e4094855104fa008a010c06d00ce0c84150819f00e20a3c06b816f03be069a00dc01b000e0084005803100da01c401985a7012a05a48074033803600c405c80710006009a018c01b012a0084005809b01fe080a010c0ff00420ccc010801b0116000c0038095013601cc094806700e202cc05c81250542042408785470a7e011c01885a314a500c605c880301c2151c072402181fe0082007c00120a60e34007402180360254045800300e6008408e80b300c609f417c8ef505620df4236402781b2004401c4021857e0b0c16380030036026c04a80070406013400ec0471739006e010801b0016009c0c180a5014e0072013c021004e008400d80bb00da002c001800701fe0494084810f02d200c431c86470c8a11fc758807c8063054c143844d00d609b2014c3530111009e086900c803700840018007002a) (q (ReplayFast.packedGroup 4 0x3c037800500ce002405f80010306029407a8124801f002c0018001000e01bc00280b7026a033481f400d86160002005c0711675000e001801d00e2002c05c8fb1004d002e016800080130074000811d001202cc11e81010015002600e811f00da019c0048000800b000407b8846800300340008007000a01c4037800f03b20424208400f801a001c496400d800a000c7d8800500e200040134005800a00045314005801a002c00080c3000a010c0788276801b000413d8290800b0a44000c00d0dba1bac0018007000a000403885a7019e003c33d85670d863e7c012810706761482007c071000e169c36e86eb125a1a02000c005001a06140018007024e2efc1388065000200440c085a70cca003c2228c0c800b00341908323063a000c003801300da01c40029021002e006400a83550001005622280148033408436e8133035a2d942904015871632ca002c01300da000c1aa8004802700340c48003008a04ba008c18516450036003801d00e202dc00685a7005e01bc0098a830021004e08780230625004600e80b7005603bc036800700e2003403782a1019e00bc2d380b90022159c3388677160201d431e80150d3a22f4009801a802b0be410c822a802703547f84011803a01c4003800d0b4e02dc01580ef00da01bc150801f005e) (ReplayFast.packedGroup 1 0x101ee000c0bf8001001a02740b34003800203dc0048001000a024c04c8003000e04a40fc807100dd001600180070016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22949 : (runProg 6 (evenMask 217) (s22949,get4 s22949 0) p22949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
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
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h36 h44 h72 h76 h82 h86 h88 h90 h100 h102 h108 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22949 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5477 u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6354 u88 88),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u118 Z2899 118),(R Z7509 u88 88),(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u65 Z227 65),Z4426,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1333 90),Z5752,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2237 u108 108),Z6572,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3120 u108 108),Z7744,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u90 Z502 90),Z4680,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1536,Z5954,Z1536,Z1536⟩,⟨(R Z2399 u102 102),(R Z6910 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z750 79),Z5211,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6160,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2632 113),(R Z7217 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4144,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1075,Z5508,Z1075,Z1075⟩,⟨Z2131,Z6416,Z2131,Z2131⟩,⟨Z2961,(R Z7539 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z300,Z4508,Z300,Z300⟩,⟨Z1389,(R Z5809 u102 102),Z1389,Z1389⟩,⟨Z2317,Z6659,Z2317,Z2317⟩,Z3196⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4722,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6006,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6986,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3324⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5254,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R Z6212 u82 82),Z1911,Z1911⟩,⟨Z2695,(R Z7274 u82 82),Z2695,Z2695⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4202,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1180 u88 88),Z5656,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2148 44),Z6482,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u90 Z3007 90),Z7604,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4550,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u90 Z1433 90),Z5830,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2351,(R Z6754 u82 82),Z2351,Z2351⟩,(R u118 Z3223 118)⟩,⟨⟨(R u79 Z659 79),Z5098,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6058,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),(R Z7094 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3452⟩,⟨⟨Z964,(R Z5283 u102 102),Z964,Z964⟩,⟨Z1942,Z6255,Z1942,Z1942⟩,⟨(R u118 (R u86 Z2788 86) 118),Z7336,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,Z3733⟩⟩,⟨⟨⟨Z139,Z4326,Z139,Z139⟩,⟨(R u90 Z1262 90),(R Z5724 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2180,Z6539,Z2180,Z2180⟩,⟨(R u127 Z3063 127),Z7694,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z455,Z4624,Z455,Z455⟩,⟨Z1496,Z5857,Z1496,Z1496⟩,⟨Z2367,Z6829,Z2367,Z2367⟩,(R u127 Z3254 127)⟩,⟨⟨Z707,(R Z5163 u102 102),Z707,Z707⟩,⟨(R u36 Z1774 36),Z6110,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2550 49),(R Z7178 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3519⟩,⟨⟨Z981,Z5310,Z981,Z981⟩,⟨Z2028,Z6292,Z2028,Z2028⟩,⟨(R u127 Z2850 127),Z7412,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,Z5486,Z1023,Z1023⟩,⟨Z2096,(R Z6364 u88 88),Z2096,Z2096⟩,⟨(R u49 Z2920 49),(R Z7514 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z244,Z4454,Z244,Z244⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5793 u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u44 Z2243 44),Z6590,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3124,Z7758,Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4692,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u86 Z1541 86),Z5968,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6948 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z754 79),Z5216,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1831 36),(R Z6174 u82 82),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2636 113),(R Z7231 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3595⟩⟩,⟨⟨⟨Z35,(R Z4156 u102 102),Z35,Z35⟩,⟨(R u118 (R u86 Z1122 86) 118),Z5601,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2136,Z6435,Z2136,Z2136⟩,⟨(R Z2987 u26 26),(R Z7551 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4522,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1394,(R Z5813 u102 102),Z1394,Z1394⟩,⟨Z2327,Z6670,Z2327,Z2327⟩,(R Z3203 u54 54)⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z5058,(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨Z1627,Z6019,Z1627,Z1627⟩,⟨(R u49 Z2510 49),Z7012,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3357⟩,⟨⟨(R Z887 u22 22),(R Z5259 u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1920 u102 102),(R Z6222 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2699 u100 100),(R Z7307 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3666⟩⟩,⟨⟨⟨Z88,(R Z4218 u102 102),Z88,Z88⟩,⟨Z1191,Z5691,Z1191,Z1191⟩,⟨(R u44 Z2152 44),Z6495,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3012,Z7644,Z3012,Z3012⟩⟩,⟨⟨(R u1 Z415 1),(R Z4593 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u76 Z1439 76),Z5839,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2355,(R Z6765 u88 88),Z2355,Z2355⟩,(R u63 Z3235 63)⟩,⟨⟨Z677,Z5131,Z677,Z677⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6072,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),Z7118,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3465⟩,⟨⟨Z969,Z5292,Z969,Z969⟩,⟨Z1998,Z6262,Z1998,Z1998⟩,⟨(R u118 (R Z2800 u102 102) 118),Z7346,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,Z3741⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4338,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u90 Z1268 90),Z5735,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2184 u108 108),Z6546,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3086,Z7699,Z3086,Z3086⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4650,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1503,Z5863,Z1503,Z1503⟩,⟨Z2378,Z6845,Z2378,Z2378⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z719 u80 80),Z5174,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1813 u100 100),Z6126,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2570 113),(R Z7185 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3525⟩,⟨⟨Z985,Z5436,Z985,Z985⟩,⟨Z2032,Z6310,Z2032,Z2032⟩,⟨Z2878,Z7443,Z2878,Z2878⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1046 u22 22),Z5492,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2112,(R Z6387 u88 88),Z2112,Z2112⟩,⟨(R u113 Z2943 113),(R Z7522 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z272 u22 22),Z4472,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1343,(R Z5798 u102 102),Z1343,Z1343⟩,⟨(R u44 Z2248 44),Z6604,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3153 127),Z7775,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4704,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1546 86),Z5982,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6955 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z762 15),Z5236,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z6190 u82 82),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2665,(R Z7250 u82 82),Z2665,Z2665⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4170,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1132,(R Z5623 u102 102),Z1132,Z1132⟩,⟨(R u44 Z2140 44),Z6450,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2992,Z7568,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z346 79),Z4534,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1412,Z5819,Z1412,Z1412⟩,⟨Z2342,Z6700,Z2342,Z2342⟩,Z3213⟩,⟨⟨(R u15 Z634 15),Z5066,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1631,Z6028,Z1631,Z1631⟩,⟨(R u49 Z2515 49),(R Z7050 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3378⟩,⟨⟨Z922,Z5263,Z922,Z922⟩,⟨Z1926,(R Z6238 u88 88),Z1926,Z1926⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z7313 u88 88),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4238,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1205 u8 8) u22 22),Z5699,(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨Z2156,Z6519,Z2156,Z2156⟩,⟨(R u127 Z3045 127),Z7657,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4604 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1456,Z5845,Z1456,Z1456⟩,⟨Z2359,Z6776,Z2359,Z2359⟩,(R u63 Z3242 63)⟩,⟨⟨Z690,Z5141,Z690,Z690⟩,⟨Z1737,Z6088,Z1737,Z1737⟩,⟨(R u113 Z2538 113),Z7133,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3491⟩,⟨⟨Z973,Z5297,Z973,Z973⟩,⟨Z2006,Z6272,Z2006,Z2006⟩,⟨(R u63 Z2826 63),Z7370,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3761⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),Z4354,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R u90 Z1317 90),Z5741,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2188 u108 108),Z6555,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3099,Z7708,Z3099,Z3099⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4660,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5869,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2386,Z6860,Z2386,Z2386⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z730 15),Z5179,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1819 36),Z6132,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2594,(R Z7199 u82 82),Z2594,Z2594⟩,Z3553⟩,⟨⟨Z989,Z5452,Z989,Z989⟩,⟨(R u36 Z2041 36),Z6320,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2883 u54 54),(R Z7491 u88 88),(R Z2883 u54 54),(R Z2883 u54 54)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4122,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1057 86),Z5501,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2121,Z6402,Z2121,Z2121⟩,⟨(R u113 Z2953 113),(R Z7528 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4492,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1356,(R Z5803 u102 102),Z1356,Z1356⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6626,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u127 Z3164 127),Z7839,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4714,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5994,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u44 Z2472 44),Z6972,(R u44 Z2472 44),(R u44 Z2472 44)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5244,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R Z6200 u82 82),Z1871,Z1871⟩,⟨Z2678,(R Z7262 u82 82),Z2678,Z2678⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4184,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1154,Z5643,Z1154,Z1154⟩,⟨Z2144,Z6462,Z2144,Z2144⟩,⟨(R u90 Z3001 90),Z7591,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u72 Z392 72),Z4542,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5826,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2347,Z6745,Z2347,Z2347⟩,(R u118 Z3218 118)⟩,⟨⟨(R u79 Z648 79),Z5072,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6040,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2526 113),(R Z7085 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3417⟩,⟨⟨Z938,Z5267,Z938,Z938⟩,⟨Z1933,Z6248,Z1933,Z1933⟩,⟨(R u113 Z2739 113),Z7321,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4248,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1248,(R Z5719 u102 102),Z1248,Z1248⟩,⟨Z2170,Z6534,Z2170,Z2170⟩,⟨(R u127 Z3056 127),Z7689,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4612 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1471,Z5850,Z1471,Z1471⟩,⟨Z2363,(R Z6797 u88 88),Z2363,Z2363⟩,(R u127 Z3250 127)⟩,⟨⟨Z694,Z5147,Z694,Z694⟩,⟨(R Z1762 u100 100),(R Z6102 u82 82),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2543 49),Z7169,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3498⟩,⟨⟨Z977,Z5303,Z977,Z977⟩,⟨Z2016,Z6282,Z2016,Z2016⟩,⟨(R u127 Z2841 127),Z7380,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4362,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1324 90),Z5748,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 Z2198 44),Z6560,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3110,Z7733,Z3110,Z3110⟩⟩,⟨⟨(R u76 Z498 76),Z4668,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5911,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R Z2395 u102 102),Z6891,(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z741 15),Z5188,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6147,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2621 113),(R (R Z7208 u82 82) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3560⟩,⟨⟨Z1006,Z5460,Z1006,Z1006⟩,⟨Z2064,Z6338,Z2064,Z2064⟩,⟨(R u118 Z2888 118),(R Z7501 u88 88),(R u118 Z2888 118),(R u118 Z2888 118)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1020 u82 82),(R Z5478 u102 102),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2083,(R Z6358 u88 88),Z2083,Z2083⟩,⟨Z2902,(R Z7511 u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z237 65),(R Z4434 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5789 u102 102),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R Z2238 u108 108),Z6576,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3121 u108 108),Z7750,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u90 Z504 90),Z4684,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5958,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R Z2400 u102 102),(R Z6914 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z751 79),(R Z5213 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1828 36),Z6168,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2633 113),(R Z7218 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4146,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1110 86),Z5587,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2133,Z6420,Z2133,Z2133⟩,⟨Z2965,(R Z7542 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z320 15),Z4510,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1390,(R Z5810 u102 102),Z1390,Z1390⟩,⟨Z2318,Z6660,Z2318,Z2318⟩,(R Z3199 u54 54)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4724,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6008,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2504 u80 80),Z6992,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5255,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,(R Z6218 u82 82),Z1912,Z1912⟩,⟨(R Z2696 u100 100),(R Z7275 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4206,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1181,Z5659,Z1181,Z1181⟩,⟨(R u44 Z2149 44),Z6483,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3008,Z7622,Z3008,Z3008⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4552,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u90 (R u76 Z1434 76) 90),Z5831,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2352,(R Z6755 u82 82),Z2352,Z2352⟩,Z3226⟩,⟨⟨(R u79 Z660 79),Z5099,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6062,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),Z7097,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3456⟩,⟨⟨Z965,Z5285,Z965,Z965⟩,⟨(R Z1945 u54 54),Z6256,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 (R u86 Z2792 86) 118),Z7340,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,Z3735⟩⟩,⟨⟨⟨Z141,Z4328,Z141,Z141⟩,⟨(R u90 Z1264 90),Z5728,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2181,Z6540,Z2181,Z2181⟩,⟨Z3068,Z7696,Z3068,Z3068⟩⟩,⟨⟨Z459,Z4628,Z459,Z459⟩,⟨Z1497,Z5858,Z1497,Z1497⟩,⟨Z2368,Z6836,Z2368,Z2368⟩,(R u127 Z3255 127)⟩,⟨⟨Z715,(R Z5164 u102 102),Z715,Z715⟩,⟨Z1783,(R Z6114 u88 88),Z1783,Z1783⟩,⟨(R u49 Z2551 49),(R Z7180 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3521⟩,⟨⟨Z982,Z5311,Z982,Z982⟩,⟨Z2029,Z6298,Z2029,Z2029⟩,⟨(R u127 Z2852 127),Z7423,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1037,Z5488,Z1037,Z1037⟩,⟨Z2107,(R Z6368 u88 88),Z2107,Z2107⟩,⟨(R u49 Z2921 49),(R Z7515 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z247,Z4458,Z247,Z247⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5795 u102 102),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6591,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u63 Z3127 63),Z7765,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4694,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5970,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6949 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z755 79),Z5218,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R (R Z6178 u82 82) u88 88),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2645,(R Z7235 u82 82),Z2645,Z2645⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4162,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5607,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u44 Z2137 44),Z6436,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2989 u26 26),(R Z7561 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z4524,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1399,(R Z5814 u102 102),Z1399,Z1399⟩,⟨Z2328,Z6672,Z2328,Z2328⟩,(R u118 Z3208 118)⟩,⟨⟨Z618,Z5060,Z618,Z618⟩,⟨Z1628,Z6020,Z1628,Z1628⟩,⟨(R u49 Z2511 49),(R Z7037 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3372⟩,⟨⟨(R Z888 u26 26),Z5260,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1922 u102 102),(R Z6224 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2700,(R Z7308 u88 88),Z2700,Z2700⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4226,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1200,Z5692,Z1200,Z1200⟩,⟨Z2153,Z6496,Z2153,Z2153⟩,⟨Z3018,Z7645,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z423 1),(R Z4596 u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u76 Z1440 76),Z5840,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2356,Z6767,Z2356,Z2356⟩,(R u63 Z3238 63)⟩,⟨⟨Z683,Z5134,Z683,Z683⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6076,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),Z7122,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3467⟩,⟨⟨Z970,Z5294,Z970,Z970⟩,⟨Z2001,Z6264,Z2001,Z2001⟩,⟨(R u63 Z2811 63),Z7349,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4342,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u90 Z1271 90),Z5736,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2185 u108 108),Z6547,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u44 Z3087 44),Z7702,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z484 u26 26),Z4652,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1504,Z5864,Z1504,Z1504⟩,⟨Z2380,Z6848,Z2380,Z2380⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z720 u80 80),Z5176,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1814 u100 100),Z6127,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z7187 u82 82),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3536⟩,⟨⟨Z986,Z5443,Z986,Z986⟩,⟨Z2033,Z6311,Z2033,Z2033⟩,⟨(R Z2880 u54 54),Z7470,(R Z2880 u54 54),(R Z2880 u54 54)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1048 u22 22),Z5493,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2113,(R Z6388 u88 88),Z2113,Z2113⟩,⟨(R u113 Z2946 113),(R Z7523 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4478 u102 102),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1344,(R Z5800 u102 102),Z1344,Z1344⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6608,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3154 127),Z7779,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4706,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1553,Z5990,Z1553,Z1553⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6956 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z768 15),(R Z5238 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6194 u82 82),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u36 Z2666 36),(R Z7254 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4174,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1133,Z5636,Z1133,Z1133⟩,⟨Z2141,Z6454,Z2141,Z2141⟩,⟨(R u90 Z2995 90),Z7578,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u72 Z380 72),Z4536,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1416 u26 26),Z5820,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2343,Z6706,Z2343,Z2343⟩,(R u118 Z3214 118)⟩,⟨⟨(R u79 Z645 79),Z5069,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6030,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2518 49),(R Z7054 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3380⟩,⟨⟨Z926,Z5264,Z926,Z926⟩,⟨Z1928,Z6242,Z1928,Z1928⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z7316 u88 88),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4242,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1208 u8 8) u22 22),Z5704,(R (R Z1208 u8 8) u22 22),(R (R Z1208 u8 8) u22 22)⟩,⟨Z2167,Z6522,Z2167,Z2167⟩,⟨(R u127 Z3049 127),Z7660,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4606 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1464,Z5846,Z1464,Z1464⟩,⟨Z2360,(R Z6794 u88 88),Z2360,Z2360⟩,(R u63 Z3247 63)⟩,⟨⟨Z691,Z5144,Z691,Z691⟩,⟨(R (R Z1759 u100 100) u102 102),Z6090,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2539 113),Z7136,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3493⟩,⟨⟨Z974,Z5299,Z974,Z974⟩,⟨Z2007,Z6278,Z2007,Z2007⟩,⟨(R u127 Z2834 127),Z7373,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3762⟩⟩,⟨⟨⟨Z194,Z4356,Z194,Z194⟩,⟨(R u90 Z1318 90),Z5742,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2189,Z6556,Z2189,Z2189⟩,⟨Z3101,Z7714,Z3101,Z3101⟩⟩,⟨⟨(R u76 Z489 76),Z4662,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5879,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2387,Z6866,Z2387,Z2387⟩,Z3264⟩,⟨⟨(R u15 Z732 15),Z5183,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6136,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2597 49),(R (R Z7202 u82 82) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3555⟩,⟨⟨Z990,Z5453,Z990,Z990⟩,⟨(R u36 Z2042 36),Z6328,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2884,(R Z7494 u88 88),Z2884,Z2884⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4130,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1058 86),Z5503,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2122,Z6406,Z2122,Z2122⟩,⟨(R u113 Z2955 113),(R Z7530 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 (R u72 Z285 72) 86),Z4498,(R u86 (R u72 Z285 72) 86),(R u86 (R u72 Z285 72) 86)⟩,⟨Z1364,(R Z5804 u102 102),Z1364,Z1364⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6638,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u76 Z594 76),Z4716,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5995,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2478,Z6974,Z2478,Z2478⟩,Z3316⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5246,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1873,(R Z6202 u82 82),Z1873,Z1873⟩,⟨Z2684,(R Z7265 u82 82),Z2684,Z2684⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4186,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1176 u88 88),Z5645,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2145,Z6466,Z2145,Z2145⟩,⟨Z3003,Z7596,Z3003,Z3003⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4544,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1429,Z5827,Z1429,Z1429⟩,⟨Z2348,(R Z6748 u82 82),Z2348,Z2348⟩,(R u118 Z3220 118)⟩,⟨⟨(R u79 Z656 79),Z5090,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6042,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2527 113),(R Z7088 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3418⟩,⟨⟨Z939,(R Z5279 u102 102),Z939,Z939⟩,⟨Z1935,Z6250,Z1935,Z1935⟩,⟨(R u113 Z2743 113),Z7332,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4250,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1257 u26 26),(R Z5721 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2171,Z6535,Z2171,Z2171⟩,⟨(R u127 Z3057 127),Z7690,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4616 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1490,Z5853,Z1490,Z1490⟩,⟨Z2364,(R Z6802 u88 88),Z2364,Z2364⟩,(R u127 Z3251 127)⟩,⟨⟨Z695,(R Z5158 u102 102),Z695,Z695⟩,⟨(R Z1763 u102 102),(R Z6104 u82 82),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2544 49),(R (R Z7174 u82 82) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3500⟩,⟨⟨Z978,Z5307,Z978,Z978⟩,⟨Z2024,Z6283,Z2024,Z2024⟩,⟨(R u127 Z2846 127),Z7396,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4364,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1326 90),Z5749,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2229,Z6566,Z2229,Z2229⟩,⟨Z3112,Z7734,Z3112,Z3112⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4672,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u90 Z1532 90),Z5915,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2396 u102 102),(R Z6901 u82 82),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z747 79),Z5189,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1824 36),Z6148,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2622 113),(R (R Z7211 u82 82) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3561⟩,⟨⟨Z1016,Z5462,Z1016,Z1016⟩,⟨(R u72 Z2065 72),Z6340,(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨Z2891,(R Z7502 u88 88),Z2891,Z2891⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1021 u88 88),(R Z5479 u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2084,(R Z6362 u88 88),Z2084,Z2084⟩,⟨(R Z2910 u88 88),(R Z7512 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4436 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5791 u102 102),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R Z2240 u108 108),Z6580,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3122 u108 108),Z7751,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z512,Z4686,Z512,Z512⟩,⟨(R u90 Z1539 90),(R Z5962 u82 82),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2401,Z6925,Z2401,Z2401⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z752 79),Z5214,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z6170 u82 82),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2634 113),(R Z7228 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4148,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z5591,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2134,Z6426,Z2134,Z2134⟩,⟨Z2976,(R Z7548 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4518 u102 102),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1392,(R Z5811 u102 102),Z1392,Z1392⟩,⟨Z2319,Z6662,Z2319,Z2319⟩,Z3200⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4726,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1606,Z6016,Z1606,Z1606⟩,⟨(R (R Z2505 u80 80) u108 108),Z6993,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3327⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5256,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z1918 u102 102),(R Z6219 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2697 u100 100),(R Z7291 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4210,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1187,Z5661,Z1187,Z1187⟩,⟨(R u44 Z2150 44),Z6490,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u90 Z3010 90),Z7634,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z406,(R Z4590 u102 102),Z406,Z406⟩,⟨(R u90 Z1435 90),Z5832,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2353,(R Z6760 u82 82),Z2353,Z2353⟩,(R u63 Z3232 63)⟩,⟨⟨Z669,Z5120,Z669,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6064,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),Z7098,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3458⟩,⟨⟨Z966,Z5288,Z966,Z966⟩,⟨(R Z1948 u54 54),Z6258,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R u86 Z2794 86) 118),Z7344,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,Z3738⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4334 u102 102),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u90 Z1265 90),Z5732,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2182,Z6542,Z2182,Z2182⟩,⟨Z3071,Z7697,Z3071,Z3071⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4636,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1499,Z5859,Z1499,Z1499⟩,⟨Z2375,Z6839,Z2375,Z2375⟩,(R u127 Z3256 127)⟩,⟨⟨Z717,Z5170,Z717,Z717⟩,⟨Z1808,Z6118,Z1808,Z1808⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z7181 u82 82),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3522⟩,⟨⟨Z983,Z5312,Z983,Z983⟩,⟨Z2030,Z6300,Z2030,Z2030⟩,⟨Z2855,Z7434,Z2855,Z2855⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1044 u22 22),Z5490,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2108,(R Z6378 u88 88),Z2108,Z2108⟩,⟨(R u49 Z2932 49),(R Z7518 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z4466,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5796 u102 102),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u44 Z2245 44),Z6592,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3128 63),Z7767,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4696,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5974 u88 88),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6951 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z5220,(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z6182 u82 82),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2647,(R Z7248 u82 82),Z2647,Z2647⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4164,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,(R Z5617 u102 102),Z1129,Z1129⟩,⟨(R u44 Z2138 44),Z6438,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2990 u26 26),(R Z7563 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),Z4528,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1401,Z5817,Z1401,Z1401⟩,⟨Z2338,Z6692,Z2338,Z2338⟩,(R u118 Z3211 118)⟩,⟨⟨(R u15 Z621 15),Z5061,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1629,Z6026,Z1629,Z1629⟩,⟨(R u49 Z2512 49),(R (R Z7039 u82 82) u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3375⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5261,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1923,(R Z6230 u82 82),Z1923,Z1923⟩,⟨(R u49 Z2713 49),(R Z7309 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4230,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1203 u8 8) u22 22),Z5694,(R (R Z1203 u8 8) u22 22),(R (R Z1203 u8 8) u22 22)⟩,⟨Z2154,Z6500,Z2154,Z2154⟩,⟨(R u63 Z3025 63),Z7649,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4600 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,Z5841,Z1447,Z1447⟩,⟨Z2357,Z6768,Z2357,Z2357⟩,(R u63 Z3239 63)⟩,⟨⟨Z688,Z5136,Z688,Z688⟩,⟨Z1712,Z6078,Z1712,Z1712⟩,⟨(R u113 Z2536 113),Z7129,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3488⟩,⟨⟨Z971,Z5295,Z971,Z971⟩,⟨Z2002,Z6266,Z2002,Z2002⟩,⟨(R u63 Z2814 63),Z7359,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3758⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z4348,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1287,Z5737,Z1287,Z1287⟩,⟨(R Z2186 u108 108),Z6548,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u44 Z3091 44),Z7705,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4656,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1510,Z5865,Z1510,Z1510⟩,⟨Z2381,Z6849,Z2381,Z2381⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z721 u80 80),Z5177,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1815 u100 100),Z6128,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R (R Z7188 u82 82) u88 88),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3540⟩,⟨⟨Z987,Z5447,Z987,Z987⟩,⟨(R u36 Z2035 36),Z6312,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2881 u54 54),Z7471,(R Z2881 u54 54),(R Z2881 u54 54)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1051 86),Z5495,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2115,(R Z6390 u88 88),Z2115,Z2115⟩,⟨(R u113 Z2947 113),(R Z7524 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 (R u72 Z276 72) 86),(R Z4480 u102 102),(R u86 (R u72 Z276 72) 86),(R u86 (R u72 Z276 72) 86)⟩,⟨Z1350,(R Z5801 u102 102),Z1350,Z1350⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6616,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3162 127),Z7807,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4710,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5991,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6961,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3298 127)⟩,⟨⟨Z811,Z5240,Z811,Z811⟩,⟨(R u36 Z1837 36),(R Z6196 u82 82),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2667 36),(R Z7256 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4176,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1141,Z5637,Z1141,Z1141⟩,⟨Z2142,Z6456,Z2142,Z2142⟩,⟨Z2997,Z7582,Z2997,Z2997⟩⟩,⟨⟨(R u72 Z383 72),Z4538,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5824,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2344,Z6707,Z2344,Z2344⟩,Z3215⟩,⟨⟨(R u79 Z646 79),Z5070,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1654 u88 88),(R Z6034 u82 82),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2524 49),Z7065,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3412⟩,⟨⟨Z934,Z5265,Z934,Z934⟩,⟨Z1929,Z6244,Z1929,Z1929⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7317 u88 88),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4244,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1235,Z5707,Z1235,Z1235⟩,⟨Z2168,Z6524,Z2168,Z2168⟩,⟨(R u127 Z3050 127),Z7670,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4608 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1465,Z5848,Z1465,Z1465⟩,⟨Z2361,(R Z6795 u88 88),Z2361,Z2361⟩,(R u127 Z3248 127)⟩,⟨⟨Z692,Z5145,Z692,Z692⟩,⟨(R (R Z1760 u100 100) u102 102),Z6092,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2540 113),Z7159,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3495⟩,⟨⟨Z975,Z5300,Z975,Z975⟩,⟨Z2009,Z6279,Z2009,Z2009⟩,⟨(R u127 Z2837 127),Z7374,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4358,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1320 90),Z5743,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 Z2191 44),Z6558,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3106,Z7715,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z496 76),Z4664,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5887 u82 82),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2390,Z6878,Z2390,Z2390⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z734 15),Z5185,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1821 36),Z6140,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2598 49),(R (R Z7203 u82 82) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3557⟩,⟨⟨Z1004,(R Z5455 u102 102),Z1004,Z1004⟩,⟨Z2044,Z6335,Z2044,Z2044⟩,⟨(R Z2885 u54 54),(R Z7497 u88 88),(R Z2885 u54 54),(R Z2885 u54 54)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4138,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1059 86),Z5504,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2125,Z6410,Z2125,Z2125⟩,⟨(R u113 Z2956 113),(R Z7532 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 (R u72 Z287 72) 86),Z4500,(R u86 (R u72 Z287 72) 86),(R u86 (R u72 Z287 72) 86)⟩,⟨Z1369,(R Z5806 u102 102),Z1369,Z1369⟩,⟨Z2295,Z6640,Z2295,Z2295⟩,Z3175⟩,⟨⟨(R u76 Z599 76),Z4718,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5996,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2494,Z6975,Z2494,Z2494⟩,Z3317⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5247,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1885,(R Z6206 u82 82),Z1885,Z1885⟩,⟨Z2691,(R Z7266 u82 82),Z2691,Z2691⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4194,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1177 u88 88),Z5648,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2146,Z6470,Z2146,Z2146⟩,⟨(R u90 Z3004 90),Z7597,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4546,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u76 Z1430 76),Z5828,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2349,(R (R Z6750 u82 82) u88 88),Z2349,Z2349⟩,(R u118 Z3221 118)⟩,⟨⟨(R u79 Z657 79),Z5091,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6050,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),(R Z7091 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3420⟩,⟨⟨Z940,(R Z5281 u102 102),Z940,Z940⟩,⟨Z1937,Z6252,Z1937,Z1937⟩,⟨(R u113 Z2745 113),Z7333,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4318,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1259 u26 26),(R Z5722 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2172,Z6536,Z2172,Z2172⟩,⟨(R u127 Z3061 127),Z7691,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4618 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1494,Z5854,Z1494,Z1494⟩,⟨Z2365,(R Z6803 u88 88),Z2365,Z2365⟩,(R u127 Z3252 127)⟩,⟨⟨Z704,(R Z5160 u102 102),Z704,Z704⟩,⟨Z1765,Z6106,Z1765,Z1765⟩,⟨(R u49 Z2545 49),(R Z7176 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3501⟩,⟨⟨Z979,Z5308,Z979,Z979⟩,⟨Z2025,Z6284,Z2025,Z2025⟩,⟨(R u127 Z2847 127),(R Z7400 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4366,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1327 90),Z5750,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2230,Z6567,Z2230,Z2230⟩,⟨(R Z3118 u108 108),Z7738,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u76 Z500 76),Z4676,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u90 Z1533 90),Z5939,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2397,(R Z6907 u82 82),Z2397,Z2397⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z748 79),Z5192,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1825 36),Z6155,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2623 113),(R (R Z7212 u82 82) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3572⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z5463,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u72 Z2066 72),Z6346,(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u118 Z2896 118),(R Z7503 u88 88),(R u118 Z2896 118),(R u118 Z2896 118)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5484,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2095,(R Z6363 u88 88),Z2095,Z2095⟩,⟨Z2912,(R Z7513 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z239 65),Z4450,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1337 90),(R Z5792 u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2241,Z6588,Z2241,Z2241⟩,⟨(R Z3123 u108 108),Z7755,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4688,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u86 Z1540 86),Z5966,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6929,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z753 79),Z5215,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1830 36),(R Z6172 u82 82),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2635 113),(R Z7229 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4154 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R Z5599 u102 102),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2135,Z6434,Z2135,Z2135⟩,⟨Z2977,(R Z7549 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4520 u102 102),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1393,(R Z5812 u102 102),Z1393,Z1393⟩,⟨Z2326,Z6664,Z2326,Z2326⟩,(R Z3201 u54 54)⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z4732,(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨Z1617,Z6018,Z1617,Z1617⟩,⟨(R u49 Z2509 49),Z6997,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3352⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5257,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z1919 u102 102),(R Z6220 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2698 u100 100),(R Z7293 u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4212,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1189,Z5689,Z1189,Z1189⟩,⟨(R u44 Z2151 44),Z6494,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u90 Z3011 90),Z7643,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4592 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5833,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2354,(R Z6761 u82 82),Z2354,Z2354⟩,(R u63 Z3234 63)⟩,⟨⟨Z671,Z5127,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6068,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),Z7101,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3460⟩,⟨⟨Z967,Z5290,Z967,Z967⟩,⟨Z1978,Z6260,Z1978,Z1978⟩,⟨(R u118 (R u86 Z2797 86) 118),Z7345,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,Z3739⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R Z4336 u102 102),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u90 Z1267 90),Z5734,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2183 u108 108),Z6544,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u44 Z3085 44),Z7698,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z481 u12 12),Z4646,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1500,Z5860,Z1500,Z1500⟩,⟨Z2377,Z6841,Z2377,Z2377⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z718 u80 80),Z5173,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1812 u100 100),Z6120,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2569 113),(R Z7184 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3524⟩,⟨⟨Z984,Z5431,Z984,Z984⟩,⟨(R u36 Z2031 36),Z6302,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2859,Z7440,Z2859,Z2859⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1045 u22 22),Z5491,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2110,(R Z6380 u88 88),Z2110,Z2110⟩,⟨(R u113 Z2940 113),(R Z7519 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z4470,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1341,(R Z5797 u102 102),Z1341,Z1341⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6600,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u63 Z3140 63),Z7772,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4698,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u90 Z1545 90),Z5978,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6952 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z761 15),Z5221,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1834 36),(R Z6186 u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2664 36),(R Z7249 u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4168,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1130,(R Z5621 u102 102),Z1130,Z1130⟩,⟨(R u44 Z2139 44),Z6440,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2991 u26 26),(R Z7565 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),Z4532,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1403,Z5818,Z1403,Z1403⟩,⟨Z2339,Z6698,Z2339,Z2339⟩,(R u118 Z3212 118)⟩,⟨⟨(R u15 Z622 15),Z5062,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1630,Z6027,Z1630,Z1630⟩,⟨(R u49 Z2514 49),(R Z7040 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3376⟩,⟨⟨Z917,Z5262,Z917,Z917⟩,⟨Z1925,Z6234,Z1925,Z1925⟩,⟨(R u49 Z2719 49),(R Z7312 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4234,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1204 u22 22),Z5698,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2155,Z6510,Z2155,Z2155⟩,⟨(R u63 Z3037 63),Z7653,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4602 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,Z5843,Z1452,Z1452⟩,⟨Z2358,Z6775,Z2358,Z2358⟩,(R u63 Z3240 63)⟩,⟨⟨Z689,Z5137,Z689,Z689⟩,⟨(R u36 Z1723 36),Z6086,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2537 113),Z7131,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3489⟩,⟨⟨Z972,Z5296,Z972,Z972⟩,⟨Z2004,Z6270,Z2004,Z2004⟩,⟨(R u63 Z2815 63),Z7367,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3759⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4350,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u90 Z1315 90),Z5739,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2187,Z6554,Z2187,Z2187⟩,⟨Z3093,Z7706,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z486 76),Z4658,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1516,Z5866,Z1516,Z1516⟩,⟨Z2384,Z6853,Z2384,Z2384⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z723 u80 80),Z5178,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1817,Z6130,Z1817,Z1817⟩,⟨(R u113 Z2575 113),(R Z7191 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3547⟩,⟨⟨Z988,Z5451,Z988,Z988⟩,⟨(R u36 Z2036 36),Z6316,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2882 u54 54),(R Z7490 u88 88),(R Z2882 u54 54),(R Z2882 u54 54)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3915,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1052 86),Z5499,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2116,(R Z6398 u88 88),Z2116,Z2116⟩,⟨(R u113 Z2952 113),(R Z7527 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z281 86),Z4488,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1355,(R Z5802 u102 102),Z1355,Z1355⟩,⟨(R u44 Z2254 44),Z6620,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3163 127),Z7812,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4712,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5992,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2454,Z6962,Z2454,Z2454⟩,(R u127 Z3299 127)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5243,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z6198 u82 82),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2669,(R Z7257 u82 82),Z2669,Z2669⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4178,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1142,Z5639,Z1142,Z1142⟩,⟨Z2143,Z6460,Z2143,Z2143⟩,⟨(R u90 Z2998 90),Z7588,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u72 Z386 72),Z4540,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u90 Z1422 90),Z5825,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2345,Z6708,Z2345,Z2345⟩,(R u118 Z3217 118)⟩,⟨⟨(R u79 Z647 79),Z5071,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1655 u80 80),Z6038,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2525 113),(R Z7084 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3415⟩,⟨⟨Z935,Z5266,Z935,Z935⟩,⟨Z1931,Z6246,Z1931,Z1931⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7319 u88 88),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4246,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1247,(R Z5717 u102 102),Z1247,Z1247⟩,⟨Z2169,Z6530,Z2169,Z2169⟩,⟨(R u127 Z3051 127),Z7688,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4610 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1470,Z5849,Z1470,Z1470⟩,⟨Z2362,(R Z6796 u88 88),Z2362,Z2362⟩,(R u127 Z3249 127)⟩,⟨⟨Z693,Z5146,Z693,Z693⟩,⟨(R (R Z1761 u100 100) u102 102),Z6098,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2541,Z7162,Z2541,Z2541⟩,Z3496⟩,⟨⟨Z976,Z5301,Z976,Z976⟩,⟨Z2015,Z6280,Z2015,Z2015⟩,⟨(R u127 Z2840 127),Z7379,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4360,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1321 90),Z5747,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 Z2193 44),Z6559,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3108,Z7722,Z3108,Z3108⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4666,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5891,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2393,(R Z6887 u88 88),Z2393,Z2393⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z737 15),Z5186,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1822 36),Z6142,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2610 49),(R (R Z7204 u82 82) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3559⟩,⟨⟨Z1005,Z5457,Z1005,Z1005⟩,⟨(R u36 Z2047 36),Z6336,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u118 Z2886 118),(R Z7498 u88 88),(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4142,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1063,Z5506,Z1063,Z1063⟩,⟨Z2130,Z6412,Z2130,Z2130⟩,⟨(R u113 Z2958 113),(R Z7536 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z290 86),Z4502,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1388,(R Z5807 u102 102),Z1388,Z1388⟩,⟨Z2300,Z6644,Z2300,Z2300⟩,Z3177⟩,⟨⟨(R u76 Z605 76),Z4720,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6000,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6983,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3320⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5251,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1896,(R Z6210 u82 82),Z1896,Z1896⟩,⟨(R Z2694 u100 100),(R Z7269 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4196,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1179 u88 88),(R Z5654 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2147 44),Z6479,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u90 Z3006 90),Z7599,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4548,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5829,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2350,(R Z6752 u82 82),Z2350,Z2350⟩,Z3222⟩,⟨⟨(R u79 Z658 79),Z5095,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6054,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2529 113),(R Z7092 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3451⟩,⟨⟨Z963,(R Z5282 u102 102),Z963,Z963⟩,⟨Z1939,Z6254,Z1939,Z1939⟩,⟨(R u118 (R u86 Z2783 86) 118),Z7334,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4322,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1260 u26 26),(R Z5723 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2179,Z6538,Z2179,Z2179⟩,⟨(R u127 Z3062 127),Z7693,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4620 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1495,Z5855,Z1495,Z1495⟩,⟨Z2366,Z6826,Z2366,Z2366⟩,(R u127 Z3253 127)⟩,⟨⟨Z705,(R Z5161 u102 102),Z705,Z705⟩,⟨(R u36 Z1770 36),Z6108,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2549 49),(R Z7177 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3517⟩,⟨⟨Z980,Z5309,Z980,Z980⟩,⟨Z2027,Z6290,Z2027,Z2027⟩,⟨(R u127 Z2849 127),(R Z7404 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4422,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1330 90),Z5751,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2236 u108 108),Z6568,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3119,Z7742,Z3119,Z3119⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4678,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨(R u86 Z1535 86),Z5943,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2398 u102 102),(R Z6909 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z749 79),Z5210,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6156,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2624 113),(R (R Z7214 u82 82) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3578⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z5474 u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u72 Z2076 72),(R Z6350 u88 88),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u118 Z2897 118),(R Z7505 u88 88),(R u118 Z2897 118),(R u118 Z2897 118)⟩,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22949 ok22949)
