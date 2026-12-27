import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s21464 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265069165716397735952) (lf 57349) (lf 57349)) (node (lf 10994736874783047434250) (lf 74773166325768) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1826911) (lf 6567707497755597504520) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 7231952437086679138354) (lf 3408153) (lf 3408153))) (node (node (lf 2885902347) (lf 10201563160) (lf 2885902347) (lf 2885902347)) (node (lf 67623924949035) (lf 122605478952980) (lf 67623924949035) (lf 67623924949035)) (node (lf 15503777959) (lf 9002920909869565952008) (lf 15503777959) (lf 15503777959)) (node (lf 3539279) (lf 8560280160873489334360) (lf 3539279) (lf 3539279))) (node (node (lf 3691175943) (lf 8265105211006091182126) (lf 3691175943) (lf 3691175943)) (node (lf 99740291233317385788735498) (lf 972882534013272102) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880275) (lf 118754504278028) (lf 16577880275) (lf 16577880275)) (lf 3359103)) (node (node (lf 86441664369572614215221262) (lf 981897974504865868) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9076798002144061571270) (lf 1004421477447696454) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329366109) (lf 891813885987192868) (lf 68727329366109) (lf 68727329366109)) (lf 1335372))) (node (node (node (lf 7158066364012550996100) (lf 83567178907672) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16107552912) (lf 909801897895477256) (lf 16107552912) (lf 16107552912)) (node (lf 15101304993) (lf 747672307753074696) (lf 15101304993) (lf 15101304993)) (node (lf 3309861) (lf 8560262125584258891826) (lf 3309861) (lf 3309861))) (node (node (lf 5301723143) (lf 5100797980) (lf 5301723143) (lf 5301723143)) (node (lf 680003) (lf 81371108990996) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 1098959680723648524) (lf 16040943819) (lf 16040943819)) (lf 3440987)) (node (node (lf 18143619751945) (lf 1116992771199696950) (lf 18143619751945) (lf 18143619751945)) (node (lf 51132458639373) (lf 122610311200810) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121147447) (lf 1098959680723779604) (lf 8121147447) (lf 8121147447)) (lf 1116982327450206224)) (node (node (lf 4362346525) (lf 1117015860944044108) (lf 4362346525) (lf 4362346525)) (node (lf 16711885015) (lf 1044957722653294666) (lf 16711885015) (lf 16711885015)) (node (lf 2105535) (lf 1044946171204288548) (lf 2105535) (lf 2105535)) (lf 15033720928))) (node (node (node (lf 1543577607) (lf 100065759117336) (lf 1543577607) (lf 1543577607)) (node (lf 1515669) (lf 1099000913752653832) (lf 1515669) (lf 1515669)) (node (lf 1892547) (lf 990866690986557448) (lf 1892547) (lf 1892547)) (node (lf 3440955) (lf 990893080339775544) (lf 3440955) (lf 3440955))) (node (node (lf 1319057) (lf 13825064988) (lf 1319057) (lf 1319057)) (node (lf 12027736550504854511682) (lf 108858027065380) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 110620845065368920025317422) (lf 91266713174028) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3260771)) (node (node (lf 101715631349897) (lf 622656) (lf 101715631349897) (lf 101715631349897)) (node (lf 1974479) (lf 1004411580903374904) (lf 1974479) (lf 1974479)) (node (lf 66528306077753) (lf 8560181044298291658772) (lf 66528306077753) (lf 66528306077753)) (lf 10939367452)) (node (node (lf 1368227) (lf 119861129461846) (lf 1368227) (lf 1368227)) (node (lf 121510733439179) (lf 118754504335448) (lf 121510733439179) (lf 121510733439179)) (node (lf 8657969217) (lf 1098969576328478758) (lf 8657969217) (lf 8657969217)) (lf 136350381604984))) (node (node (node (lf 13356032135) (lf 963853888912982040) (lf 13356032135) (lf 13356032135)) (node (lf 9076653868811560468630) (lf 122609103093772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852564517) (lf 7748461248061741924360) (lf 7852564517) (lf 7852564517)) (node (lf 3342661) (lf 8560280149878373056580) (lf 3342661) (lf 3342661))) (node (node (lf 7748434236364146507923) (lf 95661807058990) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1908933) (lf 134148203995172) (lf 1908933) (lf 1908933)) (node (lf 1657395039200706664) (lf 1044942872669356044) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3539313)) (node (node (lf 14698111115) (lf 16107044928) (lf 14698111115) (lf 14698111115)) (node (lf 102158438020456222074355730) (lf 990899676537126980) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9445854497302812360920) (lf 91266713174052) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 100066497888310)) (node (node (lf 7046750245) (lf 1008923972597448790) (lf 7046750245) (lf 7046750245)) (node (lf 68725718605901) (lf 666607512983797768) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326217) (lf 8560262118987189125158) (lf 3326217) (lf 3326217)) (lf 79169132642320)))) (node (node (node (node (lf 155659) (lf 119856431841296) (lf 155659) (lf 155659)) (node (lf 61026049810471) (lf 105012487602184) (lf 61026049810471) (lf 61026049810471)) (node (lf 778319) (lf 747672307484622856) (lf 778319) (lf 778319)) (node (lf 3490077) (lf 7453367409167124955186) (lf 3490077) (lf 3490077))) (node (node (lf 111061010333835) (lf 963853891463200792) (lf 111061010333835) (lf 111061010333835)) (node (lf 516155) (lf 1004410478975811604) (lf 516155) (lf 516155)) (node (lf 8121098345) (lf 972852293551194120) (lf 8121098345) (lf 8121098345)) (node (lf 3277139) (lf 1044956067077619804) (lf 3277139) (lf 3277139))) (node (node (lf 10268893319) (lf 1008901982364893230) (lf 10268893319) (lf 10268893319)) (node (lf 1053962173398212802) (lf 1044940128051331110) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727597867123) (lf 1099005860212703244) (lf 68727597867123) (lf 68727597867123)) (lf 100066497421366)) (node (node (lf 1564833) (lf 14362001484) (lf 1564833) (lf 1564833)) (node (lf 9076798001593970114710) (lf 1044957722384859206) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 990893079265738788) (lf 1056879) (lf 1056879)) (lf 13825064995))) (node (node (node (lf 4630585349) (lf 981868287690506264) (lf 4630585349) (lf 4630585349)) (node (lf 63225610002451) (lf 1004418174752014344) (lf 63225610002451) (lf 63225610002451)) (node (lf 942181) (lf 7453232278088559411208) (lf 942181) (lf 942181)) (node (lf 3309867) (lf 1044932977333436466) (lf 3309867) (lf 3309867))) (node (node (lf 13892968591) (lf 119852807749660) (lf 13892968591) (lf 13892968591)) (node (lf 1728707) (lf 122606686879780) (lf 1728707) (lf 1728707)) (node (lf 62129722712141) (lf 107756703219724) (lf 62129722712141) (lf 62129722712141)) (lf 3244381)) (node (node (lf 48932092846101) (lf 136351656640566) (lf 48932092846101) (lf 48932092846101)) (node (lf 12249052438445024641036) (lf 1004410480989077554) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16712130803) (lf 747678909252026388) (lf 16712130803) (lf 16712130803)) (lf 89620398686232)) (node (node (lf 6509830169) (lf 117661569302606) (lf 6509830169) (lf 6509830169)) (node (lf 15101272217) (lf 972892974609006674) (lf 15101272217) (lf 15101272217)) (node (lf 2023647) (lf 1044953867785797668) (lf 2023647) (lf 2023647)) (lf 16107724912))) (node (node (node (lf 4764852231) (lf 83567179153432) (lf 4764852231) (lf 4764852231)) (node (lf 134152768077972) (lf 6375637004) (lf 134152768077972) (lf 134152768077972)) (node (lf 1990851) (lf 7231925392399170682888) (lf 1990851) (lf 1990851)) (node (lf 3375425) (lf 891820485607211076) (lf 3375425) (lf 3375425))) (node (node (lf 3422724115) (lf 113258019799068) (lf 3422724115) (lf 3422724115)) (node (lf 14430101703) (lf 122609103093796) (lf 14430101703) (lf 14430101703)) (node (lf 16040943791) (lf 1044932977064558604) (lf 16040943791) (lf 16040943791)) (lf 3211625)) (node (node (lf 7969822190145161576596) (lf 131948912148544) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1974497) (lf 1004423675531460664) (lf 1974497) (lf 1974497)) (node (lf 113643749955258445950943288) (lf 1044916484659019796) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 123156241842204)) (node (node (lf 3691372583) (lf 14362312790) (lf 3691372583) (lf 3691372583)) (node (lf 138003542139035) (lf 1044957723861254236) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303889133792) (lf 9002812839971183280166) (lf 141303889133792) (lf 141303889133792)) (lf 8043465042451602014224))) (node (node (node (lf 1677795335) (lf 1116976278525280280) (lf 1677795335) (lf 1677795335)) (node (lf 8120639543) (lf 122610042732556) (lf 8120639543) (lf 8120639543)) (node (lf 16443547845) (lf 828737105475076104) (lf 16443547845) (lf 16443547845)) (node (lf 3260743) (lf 1098986069003436100) (lf 3260743) (lf 3260743))) (node (node (lf 10182728842672787832836) (lf 1008901980485582894) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1777801) (lf 860285396503117862) (lf 1777801) (lf 1777801)) (node (lf 1990771) (lf 1044943972181000204) (lf 1990771) (lf 1990771)) (lf 3342709)) (node (node (lf 18143888187405) (lf 1080981565829988416) (lf 18143888187405) (lf 18143888187405)) (node (lf 981902380672499858) (lf 1044957722250641476) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9445854497302006923448) (lf 127550328487972) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 10939367488)) (node (node (lf 3825508361) (lf 9150666047623862812768) (lf 3825508361) (lf 3825508361)) (node (lf 53332555702301) (lf 828737101985054728) (lf 53332555702301) (lf 53332555702301)) (node (lf 3326221) (lf 1098969576329019430) (lf 3326221) (lf 3326221)) (lf 9664200720)))) (node (node (node (node (lf 1138821) (lf 9664692240) (lf 1138821) (lf 1138821)) (node (lf 11745419407) (lf 828737104602660872) (lf 11745419407) (lf 11745419407)) (node (lf 1827023) (lf 882780298319003656) (lf 1827023) (lf 1827023)) (node (lf 3440927) (lf 8560172053591711318066) (lf 3440927) (lf 3440927))) (node (node (lf 9887797105876965343236) (lf 1008889887736987672) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1564847) (lf 1004413777510744084) (lf 1564847) (lf 1564847)) (node (lf 16712081641) (lf 1044909887589253128) (lf 16712081641) (lf 16712081641)) (lf 3490135)) (node (node (lf 14429642899) (lf 12214337590) (lf 14429642899) (lf 14429642899)) (node (lf 8634058124478159274122) (lf 1098983323579875366) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1675405039932162148) (lf 801722100888141844) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 819744752043212816)) (node (node (lf 1564827) (lf 16643981388) (lf 1564827) (lf 1564827)) (node (lf 66526426882073) (lf 1098987168514957382) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007679) (lf 909834881834975268) (lf 1007679) (lf 1007679)) (lf 1080977171206242382))) (node (node (node (lf 2483200005) (lf 783709902341521432) (lf 2483200005) (lf 2483200005)) (node (lf 16308953267) (lf 1004423672310235144) (lf 16308953267) (lf 16308953267)) (node (lf 106994141370981130044981282) (lf 8560036922513145774088) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440943) (lf 8117450199120411656248) (lf 3440943) (lf 3440943))) (node (node (lf 10035172900632860393480) (lf 8322023452) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11953940561512599404548) (lf 122607492284452) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13429734148749317144652) (lf 127550328438796) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3408225)) (node (node (lf 84628054252200188107210772) (lf 123151745286202) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12322920488879339945998) (lf 1004423675128807474) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880247) (lf 8560090972305744085012) (lf 16577880247) (lf 16577880247)) (lf 13087473688)) (node (node (lf 10805780625) (lf 136353267253326) (lf 10805780625) (lf 10805780625)) (node (lf 1794139) (lf 1044957723190165586) (lf 1794139) (lf 1794139)) (node (lf 8658067577) (lf 120953527566372) (lf 8658067577) (lf 8658067577)) (lf 1597564))) (node (node (node (lf 9597689991) (lf 10201071640) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407757334) (lf 122607492284428) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315726437) (lf 7969795155348894924808) (lf 7315726437) (lf 7315726437)) (node (lf 3506497) (lf 8560199085085080240196) (lf 3506497) (lf 3506497))) (node (node (lf 10134659219) (lf 16107044892) (lf 10134659219) (lf 10134659219)) (node (lf 1630405) (lf 120952655151140) (lf 1630405) (lf 1630405)) (node (lf 1974385) (lf 990893079265738764) (lf 1974385) (lf 1974385)) (lf 3342701)) (node (node (lf 1269787) (lf 963883575726948416) (lf 1269787) (lf 1269787)) (node (lf 1728595) (lf 1099000916973879352) (lf 1728595) (lf 1728595)) (node (lf 141303956283625) (lf 801731996492808228) (lf 141303956283625) (lf 141303956283625)) (lf 11678277678)) (node (node (lf 100617059360903) (lf 131956428636256) (lf 100617059360903) (lf 100617059360903)) (node (lf 9224371956933029675210) (lf 127556167499880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3285391) (lf 8560118003799113007142) (lf 3285391) (lf 3285391)) (lf 1008885487810871312))) (node (node (node (lf 10268778631) (lf 8265069170114444247064) (lf 10268778631) (lf 10268778631)) (node (lf 66524816023577) (lf 127550328922124) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047274567) (lf 882780301003620360) (lf 7047274567) (lf 7047274567)) (node (lf 3244363) (lf 945866979670638666) (lf 3244363) (lf 3244363))) (node (node (lf 1243008891726479364) (lf 963865983540887598) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 50033081294923) (lf 882810541465698342) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986896947) (lf 990902974870536204) (lf 7986896947) (lf 7986896947)) (lf 3449251)) (node (node (lf 10478164982626875817996) (lf 119855089664064) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1761367) (lf 1098986074036666436) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 909824986230177828) (lf 8389615675) (lf 8389615675)) (lf 123151745286179)) (node (node (lf 1333096278577676296) (lf 122605479125012) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 12839366271999406604316) (lf 945830694041518088) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3490065) (lf 882806686598234154) (lf 3490065) (lf 3490065)) (lf 1080943082922835984)))) (node (node (node (node (lf 1204359) (lf 9150666003643397701648) (lf 1204359) (lf 1204359)) (node (lf 1071961176664227982) (lf 1004410478170505224) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12987084341976450695200) (lf 990866690986508296) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178789) (lf 8560199075189475590194) (lf 3178789) (lf 3178789))) (node (node (lf 3154255887) (lf 95661806960668) (lf 3154255887) (lf 3154255887)) (node (lf 1441222253865320480) (lf 1004421474092253204) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315742795) (lf 747678904554258444) (lf 7315742795) (lf 7315742795)) (lf 3277145)) (node (node (lf 7896026202252887867526) (lf 927841584031563830) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 59929625469003) (lf 107764957872170) (lf 59929625469003) (lf 59929625469003)) (node (lf 16712114405) (lf 972858889278357524) (lf 16712114405) (lf 16712114405)) (lf 10939924496)) (node (node (lf 1826967) (lf 1080981565829988428) (lf 1826967) (lf 1826967)) (node (lf 1549304248486510616) (lf 1004421477716131914) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2105595) (lf 107759387836452) (lf 2105595) (lf 2105595)) (lf 14362894422))) (node (node (node (lf 13221666949) (lf 9150368770466037219352) (lf 13221666949) (lf 13221666949)) (node (lf 16443187379) (lf 105012488142856) (lf 16443187379) (lf 16443187379)) (node (lf 1876163) (lf 828737101985300488) (lf 1876163) (lf 1876163)) (node (lf 3326259) (lf 8560199078488010473528) (lf 3326259) (lf 3326259))) (node (node (lf 1224996691971768328) (lf 119852807847964) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1630279) (lf 107764957872164) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 828753594659684364) (lf 7584211023) (lf 7584211023)) (lf 3514795)) (node (node (lf 88520954912905) (lf 16107044922) (lf 88520954912905) (lf 88520954912905)) (node (lf 13893197967) (lf 1099000916571226162) (lf 13893197967) (lf 13893197967)) (node (lf 2039929) (lf 828743702544842772) (lf 2039929) (lf 2039929)) (lf 1116982327987077144)) (node (node (lf 303139) (lf 8265123242996786741326) (lf 303139) (lf 303139)) (node (lf 50033349713947) (lf 990910671653404760) (lf 50033349713947) (lf 50033349713947)) (node (lf 8658034801) (lf 134148204101668) (lf 8658034801) (lf 8658034801)) (lf 1080987066810892384))) (node (node (node (lf 11208351879) (lf 1116976278525181976) (lf 11208351879) (lf 11208351879)) (node (lf 7010591510958326464662) (lf 107758515421196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852630117) (lf 9002812823478508863496) (lf 7852630117) (lf 7852630117)) (node (lf 3195205) (lf 945863681135755332) (lf 3195205) (lf 3195205))) (node (node (lf 14161207443) (lf 1008923970718318620) (lf 14161207443) (lf 14161207443)) (node (lf 1630345) (lf 12818677796) (lf 1630345) (lf 1630345)) (node (lf 13577380161132323242088) (lf 909834881834975244) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3408241)) (node (node (lf 3959644179) (lf 1117005965339246656) (lf 3959644179) (lf 3959644179)) (node (lf 12470512453668972421186) (lf 945863686705791044) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905641238713) (lf 909818389160312868) (lf 136905641238713) (lf 136905641238713)) (lf 12215148598)) (node (node (lf 1035927981061849222) (lf 16107143280) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1810525) (lf 1099005860212703327) (lf 1810525) (lf 1810525)) (node (lf 3408135) (lf 8560172046994641551398) (lf 3408135) (lf 3408135)) (lf 783705504295010320))) (node (node (node (lf 1138699) (lf 119856968712216) (lf 1138699) (lf 1138699)) (node (lf 136901614297241) (lf 81370236092436) (lf 136901614297241) (lf 136901614297241)) (node (lf 16040911047) (lf 7969903241739952013320) (lf 16040911047) (lf 16040911047)) (node (lf 3408207) (lf 1044946171472969802) (lf 3408207) (lf 3408207))) (node (node (lf 83572884127876) (lf 927837189072076846) (lf 83572884127876) (lf 83572884127876)) (node (lf 99740291233317385855918146) (lf 1004411579695415334) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577896691) (lf 1044950569250865164) (lf 16577896691) (lf 16577896691)) (lf 3375485)) (node (node (lf 270351) (lf 131949717749824) (lf 270351) (lf 270351)) (node (lf 103367511432038939215151126) (lf 1004413780866187334) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250203) (lf 1044932977064558628) (lf 16846250203) (lf 16846250203)) (lf 136350381572160)) (node (node (lf 1333122668064702472) (lf 74773166129160) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 15034196186) (lf 74774038544392) (lf 15034196186) (lf 15034196186)) (node (lf 3277077) (lf 1044946171204288554) (lf 3277077) (lf 3277077)) (lf 1008885487811264528))))) (node (node (node (node (node (lf 90117) (lf 8855364976076177129488) (lf 90117) (lf 90117)) (node (lf 10994736881380117200906) (lf 122604673597448) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 794719) (lf 6789068426640514777096) (lf 794719) (lf 794719)) (node (lf 3424537) (lf 8560118010396182773810) (lf 3424537) (lf 3424537))) (node (node (lf 5033517067) (lf 8043744270026546003992) (lf 5033517067) (lf 5033517067)) (node (lf 11585104751532957909018) (lf 1004400583371014164) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1908841) (lf 8117513223126915891208) (lf 1908841) (lf 1908841)) (node (lf 3162451) (lf 990910672525819992) (lf 3162451) (lf 3162451))) (node (node (lf 5838659591) (lf 9150548926545760272430) (lf 5838659591) (lf 5838659591)) (node (lf 129207314800843) (lf 1004421475300212774) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315731) (lf 1044956066809085964) (lf 16846315731) (lf 16846315731)) (lf 3383707)) (node (node (lf 1319067) (lf 1008919572671742028) (lf 1319067) (lf 1319067)) (node (lf 8191327264458147414166) (lf 990900776048754758) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658419804) (lf 909828284765110308) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 1597516))) (node (node (node (lf 872488965) (lf 83567984214040) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 1004413776705437704) (lf 1466419) (lf 1466419)) (node (lf 9445746397716005191840) (lf 6789149491433807593480) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326245) (lf 972875383295377458) (lf 3326245) (lf 3326245))) (node (node (lf 5301985295) (lf 113254932676636) (lf 5301985295) (lf 5301985295)) (node (lf 1614019) (lf 122605479493652) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 91262015537164) (lf 16846250187) (lf 16846250187)) (lf 3473755)) (node (node (lf 48930482233365) (lf 9150512902146787754038) (lf 48930482233365) (lf 48930482233365)) (node (lf 59928551661581) (lf 127558314950698) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986798647) (lf 747678904822841364) (lf 7986798647) (lf 7986798647)) (lf 89619862355984)) (node (node (lf 6509830173) (lf 123153624596556) (lf 6509830173) (lf 6509830173)) (node (lf 14564384921) (lf 111057922941002) (lf 14564384921) (lf 14564384921)) (node (lf 2056439) (lf 111057922768932) (lf 2056439) (lf 2056439)) (lf 15033983072))) (node (node (node (lf 2617319431) (lf 8264961083723387158552) (lf 2617319431) (lf 2617319431)) (node (lf 2007225) (lf 81370235961356) (lf 2007225) (lf 2007225)) (node (lf 1892515) (lf 1044909887320309768) (lf 1892515) (lf 1892515)) (node (lf 3506491) (lf 1044936275868319800) (lf 3506491) (lf 3506491))) (node (node (lf 1204243) (lf 963883575726948380) (lf 1204243) (lf 1204243)) (node (lf 12027664488512300269574) (lf 122608834625572) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194347) (lf 1098969576328445964) (lf 16175194347) (lf 16175194347)) (lf 3309923)) (node (node (lf 119309428072601) (lf 117653516156992) (lf 119309428072601) (lf 119309428072601)) (node (lf 1695889) (lf 1004413779926663224) (lf 1695889) (lf 1695889)) (node (lf 66528305946681) (lf 8560199058696801173524) (lf 66528305946681) (lf 66528305946681)) (lf 113260637044764)) (node (node (lf 1466531) (lf 123159664394326) (lf 1466531) (lf 1466531)) (node (lf 138003542139091) (lf 122610042896472) (lf 138003542139091) (lf 138003542139091)) (node (lf 8657838145) (lf 6789203551122010554406) (lf 8657838145) (lf 8657838145)) (lf 684626310076760080))) (node (node (node (lf 7305658333200028598407) (lf 981868287690899480) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1515577) (lf 115455096930316) (lf 1515577) (lf 1515577)) (node (lf 6778560549) (lf 7969822176946659196936) (lf 6778560549) (lf 6778560549)) (node (lf 3162439) (lf 990899677409542212) (lf 3162439) (lf 3162439))) (node (node (lf 1220629) (lf 95662612414510) (lf 1220629) (lf 1220629)) (node (lf 1613961) (lf 134155384815652) (lf 1613961) (lf 1613961)) (node (lf 1974511) (lf 107759387836428) (lf 1974511) (lf 1974511)) (lf 3178869)) (node (node (lf 119857170497674) (lf 16643981376) (lf 119857170497674) (lf 119857170497674)) (node (lf 133605361377491) (lf 1004423676336767044) (lf 133605361377491) (lf 133605361377491)) (node (lf 9445854497302812360888) (lf 1098969576328445988) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 10939269178)) (node (node (lf 3825524745) (lf 9150666042126304673878) (lf 3825524745) (lf 3825524745)) (node (lf 51133398229021) (lf 74769206706184) (lf 51133398229021) (lf 51133398229021)) (node (lf 3178765) (lf 8560280133385698639910) (lf 3178765) (lf 3178765)) (lf 9664151568)))) (node (node (node (node (lf 286739) (lf 123154966773776) (lf 286739) (lf 286739)) (node (lf 61026049777679) (lf 122604673646600) (lf 61026049777679) (lf 61026049777679)) (node (lf 1843423) (lf 74769609555976) (lf 1843423) (lf 1843423)) (node (lf 3522845) (lf 7748515314347014651954) (lf 3522845) (lf 3522845))) (node (node (lf 42333143932939) (lf 8265123213309972791320) (lf 42333143932939) (lf 42333143932939)) (node (lf 516151) (lf 891794096455729172) (lf 516151) (lf 516151)) (node (lf 13282196226605860044900) (lf 8560280116893024223240) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293523) (lf 1099005860212736104) (lf 3293523) (lf 3293523))) (node (node (lf 12282175639) (lf 100060658876470) (lf 12282175639) (lf 12282175639)) (node (lf 981897982089117834) (lf 1044957720237375526) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727597867109) (lf 134148204101644) (lf 68727597867109) (lf 68727597867109)) (lf 10939293760)) (node (node (lf 1826977) (lf 14630469708) (lf 1826977) (lf 1826977)) (node (lf 1777753) (lf 108864469827654) (lf 1777753) (lf 1777753)) (node (lf 1056831) (lf 1044936275599491108) (lf 1056831) (lf 1056831)) (lf 13825761358))) (node (node (node (lf 1409392645) (lf 1008889885857382424) (lf 1409392645) (lf 1409392645)) (node (lf 63225878437907) (lf 972852292678778888) (lf 63225878437907) (lf 63225878437907)) (node (lf 876647) (lf 7748380183268449107976) (lf 876647) (lf 876647)) (node (lf 3326251) (lf 9003056040948131495986) (lf 3326251) (lf 3326251))) (node (node (lf 7600842263877932630150) (lf 123151745286172) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1613893) (lf 12818137124) (lf 1613893) (lf 1613893)) (node (lf 68727060930661) (lf 111055640756236) (lf 68727060930661) (lf 68727060930661)) (lf 3277149)) (node (node (lf 48932092846089) (lf 5100798010) (lf 48932092846089) (lf 48932092846089)) (node (lf 12249124504285601103884) (lf 1004411580500721714) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16712130791) (lf 9002758786880050085908) (lf 16712130791) (lf 16712130791)) (lf 89620398735384)) (node (node (lf 4362346513) (lf 119860592590926) (lf 4362346513) (lf 4362346513)) (node (lf 136904298930329) (lf 1004421478253002834) (lf 136904298930329) (lf 136904298930329)) (node (lf 2023615) (lf 118754504278052) (lf 2023615) (lf 2023615)) (lf 16644333688))) (node (node (node (lf 4764917767) (lf 1116976278525132824) (lf 4764917767) (lf 4764917767)) (node (lf 1499191) (lf 14965571596) (lf 1499191) (lf 1499191)) (node (lf 1990819) (lf 7305712368694143107080) (lf 1990819) (lf 1990819)) (node (lf 3408193) (lf 7748542345840383574084) (lf 3408193) (lf 3408193))) (node (node (lf 5570207763) (lf 14362001436) (lf 5570207763) (lf 5570207763)) (node (lf 15503909063) (lf 122609640030244) (lf 15503909063) (lf 15503909063)) (node (lf 16040911023) (lf 1098976173398310924) (lf 16040911023) (lf 16040911023)) (lf 3178861)) (node (node (lf 7969822186296669536392) (lf 136347495530560) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1843345) (lf 1044940129259290680) (lf 1843345) (lf 1843345)) (node (lf 113643749955258445145505848) (lf 9003056024455457079316) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 131952334995484)) (node (node (lf 6912598055) (lf 123159932829786) (lf 6912598055) (lf 6912598055)) (node (lf 120410684874907) (lf 120953527591004) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 7231952430489609371686) (lf 3162371) (lf 3162371)) (lf 79169132396560))) (node (node (node (lf 1677860873) (lf 83571205832728) (lf 1677860873) (lf 1677860873)) (node (lf 66524279136281) (lf 122610311200780) (lf 66524279136281) (lf 66524279136281)) (node (lf 134155989721284) (lf 9002839845076273135624) (lf 134155989721284) (lf 134155989721284)) (node (lf 3293511) (lf 8560199086184591867974) (lf 3293511) (lf 3293511))) (node (node (lf 10182728842672787832836) (lf 1116988373153087534) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1908873) (lf 1004400584578973734) (lf 1908873) (lf 1908873)) (node (lf 7986913395) (lf 108858899480588) (lf 7986913395) (lf 7986913395)) (lf 3252619)) (node (node (lf 51129237020685) (lf 117656066375744) (lf 51129237020685) (lf 51129237020685)) (node (lf 1089988771729391762) (lf 107764958199876) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9445854496202495295672) (lf 828760191729549348) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 113260637044800)) (node (node (lf 7046897701) (lf 1080987064193646688) (lf 7046897701) (lf 7046897701)) (node (lf 68725987057693) (lf 882780298318807048) (lf 68725987057693) (lf 68725987057693)) (node (lf 3408145) (lf 882803388063301674) (lf 3408145) (lf 3408145)) (lf 963849490866372624)))) (node (node (node (node (lf 1204357) (lf 8855446040869469945872) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 1004403881100640264) (lf 16040452263) (lf 16040452263)) (node (lf 1843297) (lf 891787497707962376) (lf 1843297) (lf 1843297)) (node (lf 3473695) (lf 882803390747803698) (lf 3473695) (lf 3473695))) (node (node (lf 9887797112474035109892) (lf 9150666008041444212760) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1441187619047669792) (lf 945837291984273428) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1117024664621465828) (lf 9003056017858387312648) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3178841)) (node (node (lf 12282159239) (lf 1008906378532094006) (lf 12282159239) (lf 12282159239)) (node (lf 51132458688581) (lf 1098969576328912934) (lf 51132458688581) (lf 51132458688581)) (node (lf 1675407238955417700) (lf 828743699055018004) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 89619861864464)) (node (node (lf 1826971) (lf 1015884) (lf 1826971) (lf 1826971)) (node (lf 66526963769369) (lf 1099000917913403462) (lf 66526963769369) (lf 66526963769369)) (node (lf 974959) (lf 972885277557686308) (lf 974959) (lf 974959)) (lf 1117005968225271886))) (node (node (node (lf 4630683653) (lf 95667712540696) (lf 4630683653) (lf 4630683653)) (node (lf 1089971177395601554) (lf 1044940126038065160) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1892581) (lf 747672312182259720) (lf 1892581) (lf 1892581)) (node (lf 3506479) (lf 8560172056890246201400) (lf 3506479) (lf 3506479))) (node (node (lf 1224988445433233416) (lf 113254932774940) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1459221259480481796) (lf 101159298072612) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788191944845590604) (lf 7248052236) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3440993)) (node (node (lf 84628054252200188107210760) (lf 136347495432250) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12322920488879339913230) (lf 1044940128856637490) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577781975) (lf 9002812830075578630164) (lf 16577781975) (lf 16577781975)) (lf 963859940656201752)) (node (node (lf 15100813465) (lf 13825441870) (lf 15100813465) (lf 15100813465)) (node (lf 51133398278219) (lf 115455969452114) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067569) (lf 1098999263142838308) (lf 8658067569) (lf 8658067569)) (lf 1008923975214694486))) (node (node (node (lf 10134560903) (lf 963853888912883736) (lf 10134560903) (lf 10134560903)) (node (lf 101717107957927) (lf 101161445556236) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852597349) (lf 8117369107938839773192) (lf 7852597349) (lf 7852597349)) (node (lf 3522881) (lf 909834884116725828) (lf 3522881) (lf 3522881))) (node (node (lf 10403094675) (lf 16643981340) (lf 10403094675) (lf 10403094675)) (node (lf 13356277897) (lf 122610311200804) (lf 13356277897) (lf 13356277897)) (node (lf 62129856946281) (lf 1044936275599491084) (lf 62129856946281) (lf 62129856946281)) (lf 3211631)) (node (node (lf 1946378251) (lf 981897974504865856) (lf 1946378251) (lf 1946378251)) (node (lf 63228026216531) (lf 891820484734795844) (lf 63228026216531) (lf 63228026216531)) (node (lf 141303956283609) (lf 828753594659684388) (lf 141303956283609) (lf 141303956283609)) (lf 100066497347638)) (node (node (lf 819750800901554310) (lf 136354475212896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8191345281055680184474) (lf 127550597431391) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293443) (lf 828753598149492774) (lf 3293443) (lf 3293443)) (lf 1080943082922541072))) (node (node (node (lf 10268778629) (lf 9150512885654113337368) (lf 10268778629) (lf 10268778629)) (node (lf 8120639513) (lf 127558314950668) (lf 8120639513) (lf 8120639513)) (node (lf 7047274535) (lf 7453376393276635529224) (lf 7047274535) (lf 7047274535)) (node (lf 3293515) (lf 972888577434910794) (lf 3293515) (lf 3293515))) (node (node (lf 1243008891927830532) (lf 1008901980485681198) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 43435877294091) (lf 882796792805621798) (lf 43435877294091) (lf 43435877294091)) (node (lf 8255332435) (lf 1044946171204288524) (lf 8255332435) (lf 8255332435)) (lf 3539321)) (node (node (lf 10478164980977407000588) (lf 1080987063388209216) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 48934106587207) (lf 1098986069003329604) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255332411) (lf 945853783786012708) (lf 8255332411) (lf 8255332411)) (lf 123156241842240)) (node (node (lf 1333122668064718884) (lf 122609640030271) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 12839492374438441746460) (lf 972852292208394248) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3522833) (lf 1044936275599491114) (lf 3522833) (lf 3522833)) (lf 1116971880478670864)))) (node (node (node (node (lf 1335431) (lf 1080943083728535568) (lf 1335431) (lf 1335431)) (node (lf 1433745) (lf 891817738707189768) (lf 1433745) (lf 1433745)) (node (lf 12987084341976450662432) (lf 1044909887320260616) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3195173) (lf 8117513246216660074546) (lf 3195173) (lf 3195173))) (node (node (lf 5301739535) (lf 100059853537308) (lf 5301739535) (lf 5301739535)) (node (lf 565315) (lf 1004423673115541524) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 828743699054886924) (lf 7315742763) (lf 7315742763)) (lf 3293529)) (node (node (lf 1253401) (lf 12214435894) (lf 1253401) (lf 1253401)) (node (lf 51132458688525) (lf 108864469516330) (lf 51132458688525) (lf 51132458688525)) (node (lf 136355885498596) (lf 990873288056274964) (lf 136355885498596) (lf 136355885498596)) (lf 963859940119330832)) (node (node (lf 8191210140627507527822) (lf 1117010363385823308) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1549304248956297240) (lf 990902975072010314) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 2105591) (lf 1098986069003108388) (lf 2105591) (lf 2105591)) (lf 14630469667))) (node (node (node (lf 107762072748165) (lf 783709906368053272) (lf 107762072748165) (lf 107762072748165)) (node (lf 1466517) (lf 74774039224328) (lf 1466517) (lf 1466517)) (node (lf 1876131) (lf 882780298319052808) (lf 1876131) (lf 1876131)) (node (lf 3424567) (lf 8560262128882793775160) (lf 3424567) (lf 3424567))) (node (node (lf 9731956873) (lf 123151745384476) (lf 9731956873) (lf 9731956873)) (node (lf 56630687948871) (lf 107758515421220) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584210991) (lf 882796790993436684) (lf 7584210991) (lf 7584210991)) (lf 3539297)) (node (node (lf 101715094446217) (lf 1080987063388209210) (lf 101715094446217) (lf 101715094446217)) (node (lf 16040714439) (lf 882810542673657912) (lf 16040714439) (lf 16040714439)) (node (lf 66528440393833) (lf 9002839851673342902292) (lf 66528440393833) (lf 66528440393833)) (lf 89620399226904)) (node (node (lf 319523) (lf 8855446074954330406990) (lf 319523) (lf 319523)) (node (lf 104575551798932480008470554) (lf 1004423677678944344) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8658034785) (lf 828753594659717158) (lf 8658034785) (lf 8658034785)) (lf 1117015863829921888))) (node (node (node (lf 13355835527) (lf 83571205734424) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651925158) (lf 122608700391436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7315693637) (lf 7231952413996934955016) (lf 7315693637) (lf 7315693637)) (node (lf 3227973) (lf 8117540277710028996676) (lf 3227973) (lf 3227973))) (node (node (lf 12013756563) (lf 1080987063388209180) (lf 12013756563) (lf 12013756563)) (node (lf 14564253833) (lf 7248535588) (lf 14564253833) (lf 14564253833)) (node (lf 1657386792662171752) (lf 945863679390810124) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3457393)) (node (node (lf 6107127819) (lf 113258019799104) (lf 6107127819) (lf 6107127819)) (node (lf 12470404365078690807826) (lf 1004418178778546244) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905641107641) (lf 972868784883023908) (lf 136905641107641) (lf 136905641107641)) (lf 1008906383028650038)) (node (node (lf 8486322024707295297670) (lf 16644014200) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53332555817037) (lf 1099005867393450088) (lf 53332555817037) (lf 53332555817037)) (node (lf 3178761) (lf 882796793678037030) (lf 3178761) (lf 3178761)) (lf 819734301314039824))) (node (node (node (lf 2885787659) (lf 123155503644696) (lf 2885787659) (lf 2885787659)) (node (lf 16711622809) (lf 122605478903828) (lf 16711622809) (lf 16711622809)) (node (lf 16040911015) (lf 8117477194329896861704) (lf 16040911015) (lf 16040911015)) (node (lf 3440975) (lf 9003056054142271029322) (lf 3440975) (lf 3440975))) (node (node (lf 1237015) (lf 123156980039726) (lf 1237015) (lf 1237015)) (node (lf 99739700883462732043010058) (lf 1004413778718703654) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846332147) (lf 115455969345548) (lf 16846332147) (lf 16846332147)) (lf 3391869)) (node (node (lf 221207) (lf 136347764326464) (lf 221207) (lf 221207)) (node (lf 135804250415315) (lf 945864779774967878) (lf 135804250415315) (lf 135804250415315)) (node (lf 138004951548122) (lf 97863783039012) (lf 138004951548122) (lf 138004951548122)) (lf 10939760704)) (node (node (lf 32438747488267) (lf 666607518017028104) (lf 32438747488267) (lf 32438747488267)) (node (lf 15034196186) (lf 1098953083653816328) (lf 15034196186) (lf 15034196186)) (node (lf 3293461) (lf 1044953867785797674) (lf 3293461) (lf 3293461)) (lf 1080943082922934288))))) (node (node (node (node (node (lf 155653) (lf 927820696397660176) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 860278797419986952) (lf 1433647) (lf 1433647)) (node (lf 778331) (lf 666607518889443336) (lf 778331) (lf 778331)) (node (lf 3490073) (lf 9002839868166017318962) (lf 3490073) (lf 3490073))) (node (node (lf 13624270987) (lf 8265105198911463276568) (lf 13624270987) (lf 13624270987)) (node (lf 11585104751532957843482) (lf 882810540257738772) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7584161895) (lf 8117540244724680163336) (lf 7584161895) (lf 7584161895)) (node (lf 3195219) (lf 1044953868054364248) (lf 3195219) (lf 3195219))) (node (node (lf 5838921751) (lf 8855446057362144362542) (lf 5838921751) (lf 5838921751)) (node (lf 120410416439435) (lf 990896932522786854) (lf 120410416439435) (lf 120410416439435)) (node (lf 16309182643) (lf 120953527566348) (lf 16309182643) (lf 16309182643)) (lf 3408255)) (node (node (lf 1319063) (lf 1080977167783411788) (lf 1319063) (lf 1319063)) (node (lf 9076798002144061571222) (lf 1004423676470984774) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025499227619420) (lf 945857082320945188) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 123156241842252))) (node (node (node (lf 1409359877) (lf 10200776728) (lf 1409359877) (lf 1409359877)) (node (lf 32439284424723) (lf 945860934235734024) (lf 32439284424723) (lf 32439284424723)) (node (lf 843877) (lf 7231871349203642138632) (lf 843877) (lf 843877)) (node (lf 3424553) (lf 8560280139982768406578) (lf 3424553) (lf 3424553))) (node (node (lf 11745222795) (lf 524316) (lf 11745222795) (lf 11745222795)) (node (lf 1630403) (lf 1099000914557960212) (lf 1630403) (lf 1630403)) (node (lf 137454927306954) (lf 97859890610188) (lf 137454927306954) (lf 137454927306954)) (lf 3490139)) (node (node (lf 31337759285257) (lf 123157516910646) (lf 31337759285257) (lf 31337759285257)) (node (lf 59929625468941) (lf 882803388063408178) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986667575) (lf 6567788569145960087572) (lf 7986667575) (lf 7986667575)) (lf 89620398440472)) (node (node (lf 2214797329) (lf 1117024657037197388) (lf 2214797329) (lf 2214797329)) (node (lf 136903762043033) (lf 122609103372362) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056415) (lf 1098989367538040868) (lf 2056415) (lf 2056415)) (lf 16107462768))) (node (node (node (lf 4764803079) (lf 9150404799263056248856) (lf 4764803079) (lf 4764803079)) (node (lf 16443187349) (lf 122605478772748) (lf 16443187349) (lf 16443187349)) (node (lf 1990891) (lf 1098953083654062088) (lf 1990891) (lf 1990891)) (node (lf 3522875) (lf 1098979471933669432) (lf 3522875) (lf 3522875))) (node (node (lf 1543675923) (lf 1008919572671741980) (lf 1543675923) (lf 1543675923)) (node (lf 12027736546106338197510) (lf 111063492804644) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194343) (lf 127550328487948) (lf 16175194343) (lf 16175194343)) (lf 3342691)) (node (node (lf 6789122479188201341064) (lf 119852807848000) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16175079631) (lf 1004418177973239864) (lf 16175079631) (lf 16175079631)) (node (lf 70926621024345) (lf 972858890620960788) (lf 70926621024345) (lf 70926621024345)) (lf 1335324)) (node (node (lf 1315106069256880132) (lf 131955757547606) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 138003542139083) (lf 1099000919121363032) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018097) (lf 7231925408891845099558) (lf 17249018097) (lf 17249018097)) (lf 684626312492679184))) (node (node (node (lf 1122313) (lf 1008889885857775640) (lf 1122313) (lf 1122313)) (node (lf 4362543159) (lf 122609640030220) (lf 4362543159) (lf 4362543159)) (node (lf 16443580645) (lf 8117396129536604045320) (lf 16443580645) (lf 16443580645)) (node (lf 3211591) (lf 1044942872938086468) (lf 3211591) (lf 3211591))) (node (node (lf 15944596496403) (lf 927837185984954414) (lf 15944596496403) (lf 15944596496403)) (node (lf 14564237449) (lf 105014500868134) (lf 14564237449) (lf 14564237449)) (node (lf 1974505) (lf 1098986069003108364) (lf 1974505) (lf 1974505)) (lf 3277173)) (node (node (lf 15944730714125) (lf 1015872) (lf 15944730714125) (lf 15944730714125)) (node (lf 120410953375891) (lf 1044942878508122180) (lf 120410953375891) (lf 120410953375891)) (node (lf 9445854497302812229816) (lf 101158828195876) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1335354)) (node (node (lf 7046897703) (lf 1080981566635507798) (lf 7046897703) (lf 7046897703)) (node (lf 68725718605853) (lf 747672307484426248) (lf 68725718605853) (lf 68725718605853)) (node (lf 3244301) (lf 1044926380263669798) (lf 3244301) (lf 3244301)) (lf 1080943082922786832)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131951059927056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594852366) (lf 860285394489851912) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1827035) (lf 801715503818375176) (lf 1827035) (lf 1827035)) (node (lf 3359007) (lf 7969876243231931924530) (lf 3359007) (lf 3359007))) (node (node (lf 42333143965709) (lf 8855446045267516456984) (lf 42333143965709) (lf 42333143965709)) (node (lf 516143) (lf 1004411578487455764) (lf 516143) (lf 516143)) (node (lf 16712016103) (lf 990866692060708872) (lf 16712016103) (lf 16712016103)) (lf 3342675)) (node (node (lf 14429659287) (lf 100060658925622) (lf 14429659287) (lf 14429659287)) (node (lf 1053955576127045770) (lf 105014501408806) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13724936103172250681444) (lf 747678904554389524) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 1335363)) (node (node (lf 1269911) (lf 15033172044) (lf 1269911) (lf 1269911)) (node (lf 66526963769431) (lf 108858899685446) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007727) (lf 101162317971492) (lf 1007727) (lf 1007727)) (lf 13826023502))) (node (node (node (lf 2483134469) (lf 1116976278524887064) (lf 2483134469) (lf 2483134469)) (node (lf 11289920813158002606098) (lf 990896930509520904) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 942183) (lf 7969741112153366380552) (lf 942183) (lf 942183)) (node (lf 3359023) (lf 1098976173398786098) (lf 3359023) (lf 3359023))) (node (node (lf 1187857) (lf 131948912050204) (lf 1187857) (lf 1187857)) (node (lf 1459221259950268482) (lf 14965620772) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 68727060930637) (lf 118753161674764) (lf 68727060930637) (lf 68727060930637)) (lf 3318163)) (node (node (lf 84626873552489231146975240) (lf 113254932676666) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1695823) (lf 1004418177570586674) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 1044916484390076436) (lf 16712130775) (lf 16712130775)) (lf 927831143637172248)) (node (node (lf 6509830161) (lf 123159127523406) (lf 6509830161) (lf 6509830161)) (node (lf 16711884953) (lf 1004423677276291154) (lf 16711884953) (lf 16711884953)) (node (lf 9445859000902036996286) (lf 1098997064119549988) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 16644595832))) (node (node (node (lf 4765048839) (lf 83567984508952) (lf 4765048839) (lf 4765048839)) (node (lf 93694038668630720082395158) (lf 105014500835340) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8929278100447367282850) (lf 7453286321284087955464) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440961) (lf 7969903274725300846660) (lf 3440961) (lf 3440961))) (node (node (lf 5570453523) (lf 14630469660) (lf 5570453523) (lf 5570453523)) (node (lf 14430036103) (lf 118753631862820) (lf 14430036103) (lf 14430036103)) (node (lf 16040714415) (lf 882806686598234124) (lf 16040714415) (lf 16040714415)) (lf 3244397)) (node (node (lf 7969822190145161576584) (lf 8322121792) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1974417) (lf 1044957721445335096) (lf 1974417) (lf 1974417)) (node (lf 136905775554793) (lf 1098959680724369428) (lf 136905775554793) (lf 136905775554793)) (lf 136350381572124)) (node (node (lf 6912663591) (lf 136354072559706) (lf 6912663591) (lf 6912663591)) (node (lf 138003407855771) (lf 122610311331932) (lf 138003407855771) (lf 138003407855771)) (node (lf 3187075) (lf 7305739406784581795878) (lf 3187075) (lf 3187075)) (lf 79169937702928))) (node (node (node (lf 9739988966106397196292) (lf 113259898847256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4362543129) (lf 127550328659980) (lf 4362543129) (lf 4362543129)) (node (lf 1892455) (lf 7453367386077380771848) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 909835983628353606) (lf 3342663) (lf 3342663))) (node (node (lf 1243008891927830546) (lf 95665833639982) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1044953874094915720) (lf 860288695038050342) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7852679251) (lf 945866977925742604) (lf 7852679251) (lf 7852679251)) (lf 3277175)) (node (node (lf 85837127537679366701088780) (lf 1080983764853276736) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1089990970752647314) (lf 107759388057668) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2056315) (lf 882803388063301668) (lf 2056315) (lf 2056315)) (lf 1335360)) (node (node (lf 7046733833) (lf 1117015861212676192) (lf 7046733833) (lf 7046733833)) (node (lf 68725718491165) (lf 891787497707765768) (lf 68725718491165) (lf 68725718491165)) (node (lf 3440913) (lf 1044932977064558634) (lf 3440913) (lf 3440913)) (lf 981863889644290064)))) (node (node (node (node (lf 1335429) (lf 9150593946049359642640) (lf 1335429) (lf 1335429)) (node (lf 16040452239) (lf 882810539452432392) (lf 16040452239) (lf 16040452239)) (node (lf 12986944728738600517664) (lf 909801896485879816) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3490079) (lf 9002893911361545863218) (lf 3490079) (lf 3490079))) (node (node (lf 1171471) (lf 1080947481775046680) (lf 1171471) (lf 1171471)) (node (lf 1441222253865320504) (lf 1004418175557320724) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1925227) (lf 1098953083654602760) (lf 1925227) (lf 1925227)) (lf 3211609)) (node (node (lf 14429642887) (lf 1116992771199598646) (lf 14429642887) (lf 14429642887)) (node (lf 59928551710789) (lf 1099000915765919782) (lf 59928551710789) (lf 59928551710789)) (node (lf 1675407239156768868) (lf 882786895388770324) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 89619861962768)) (node (node (lf 1237135) (lf 981902372551442508) (lf 1237135) (lf 1237135)) (node (lf 1549304248956297302) (lf 1004418179181199434) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 909407) (lf 990899676335603748) (lf 909407) (lf 909407)) (lf 113260637421646))) (node (node (node (lf 4630814725) (lf 7895990173451506008088) (lf 4630814725) (lf 4630814725)) (node (lf 1515699) (lf 1044909887320743944) (lf 1515699) (lf 1515699)) (node (lf 1925349) (lf 9002758780282980319240) (lf 1925349) (lf 1925349)) (node (lf 3162419) (lf 882806689282687032) (lf 3162419) (lf 3162419))) (node (node (lf 1224996691971784716) (lf 622620) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11953940561512599404548) (lf 105015708942372) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1957999) (lf 134148203511820) (lf 1957999) (lf 1957999)) (lf 3473761)) (node (node (lf 84122774184073) (lf 8322023482) (lf 84122774184073) (lf 84122774184073)) (node (lf 13893198023) (lf 1044957721042681906) (lf 13893198023) (lf 13893198023)) (node (lf 16577781943) (lf 7231952420594004721684) (lf 16577781943) (lf 16577781943)) (lf 963877532842246168)) (node (node (lf 123156108083344) (lf 8265105228598277226574) (lf 123156108083344) (lf 123156108083344)) (node (lf 51133398278171) (lf 122609640243282) (lf 51133398278171) (lf 51133398278171)) (node (lf 8658067553) (lf 127550597431332) (lf 8658067553) (lf 8658067553)) (lf 1117010366271782998))) (node (node (node (lf 11208302727) (lf 1008889885857677336) (lf 11208302727) (lf 11208302727)) (node (lf 101717107859607) (lf 122607894986764) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047258181) (lf 8560090965708674318344) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 9002920942854914785348) (lf 3547567) (lf 3547567))) (node (node (lf 14161191059) (lf 1015836) (lf 14161191059) (lf 14161191059)) (node (lf 1777863) (lf 127556167467044) (lf 1777863) (lf 1777863)) (node (lf 70926084186217) (lf 101162317971468) (lf 70926084186217) (lf 70926084186217)) (lf 3285391)) (node (node (lf 3959660571) (lf 1008919572671742016) (lf 3959660571) (lf 3959660571)) (node (lf 50033618214931) (lf 1004411581708681284) (lf 50033618214931) (lf 50033618214931)) (node (lf 141303956283577) (lf 882796790993436708) (lf 141303956283577) (lf 141303956283577)) (lf 100066497396790)) (node (node (lf 1035927981531652258) (lf 15033401440) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 9224371956933029675162) (lf 127558314983528) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 9002839861568947552294) (lf 3318163) (lf 3318163)) (lf 1116971880478375952))) (node (node (node (lf 10268844169) (lf 927825094444171288) (lf 10268844169) (lf 10268844169)) (node (lf 12416639129) (lf 14966161420) (lf 12416639129) (lf 12416639129)) (node (lf 6912794663) (lf 8117459179931387346952) (lf 6912794663) (lf 6912794663)) (node (lf 3490125) (lf 8560280153176907939914) (lf 3490125) (lf 3490125))) (node (node (lf 10268876947) (lf 8265069182209072152622) (lf 10268876947) (lf 10268876947)) (node (lf 58829979639883) (lf 1004410480183771174) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255332403) (lf 111057922768908) (lf 8255332403) (lf 8255332403)) (lf 3187075)) (node (node (lf 10478164982626875768844) (lf 1117015860944044096) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 48934106488855) (lf 1099000917779185732) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255135803) (lf 972875381952888868) (lf 8255135803) (lf 8255135803)) (lf 123151745310784)) (node (node (lf 1333122666856742920) (lf 127558314950719) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 15034196186) (lf 990866690986311688) (lf 15034196186) (lf 15034196186)) (node (lf 3424531) (lf 990899676335603754) (lf 3424531) (lf 3424531)) (lf 79173159223312)))) (node (node (node (node (lf 1204363) (lf 1116971880747565072) (lf 1204363) (lf 1204363)) (node (lf 1974447) (lf 1004411577682149384) (lf 1974447) (lf 1974447)) (node (lf 15101305049) (lf 74774038741000) (lf 15101305049) (lf 15101305049)) (node (lf 3227941) (lf 8560235103986494619698) (lf 3227941) (lf 3227941))) (node (node (lf 5301723147) (lf 12214255644) (lf 5301723147) (lf 5301723147)) (node (lf 581699) (lf 1044916484390510612) (lf 581699) (lf 581699)) (node (lf 7449960523) (lf 882786895388639244) (lf 7449960523) (lf 7449960523)) (lf 3359067)) (node (node (lf 48929945346069) (lf 963870381587398710) (lf 48929945346069) (lf 48929945346069)) (node (lf 59928551710733) (lf 122608834625578) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023543) (lf 1044916484390027284) (lf 2023543) (lf 2023543)) (lf 1008895936393117712)) (node (node (lf 2214830105) (lf 1008926169741606988) (lf 2214830105) (lf 2214830105)) (node (lf 136904298930391) (lf 1004423676739420234) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105583) (lf 1044943972181000228) (lf 2105583) (lf 2105583)) (lf 14631329882))) (node (node (node (lf 1105927) (lf 819738699360550936) (lf 1105927) (lf 1105927)) (node (lf 2007219) (lf 1098983321566609416) (lf 2007219) (lf 2007219)) (node (lf 1925351) (lf 945830694041763848) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 972878681830260792) (lf 3359035) (lf 3359035))) (node (node (lf 1187983) (lf 131948912148508) (lf 1187983) (lf 1187983)) (node (lf 47834057990151) (lf 122608700391460) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449927727) (lf 909818389160312844) (lf 7449927727) (lf 7449927727)) (lf 3162467)) (node (node (lf 119307280490633) (lf 1117015860944044090) (lf 119307280490633) (lf 119307280490633)) (node (lf 8781650092016033906830) (lf 882806688410271800) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926621122665) (lf 8560172037099036901396) (lf 70926621122665) (lf 70926621122665)) (lf 100066497314844)) (node (node (lf 352291) (lf 9150593980134220103758) (lf 352291) (lf 352291)) (node (lf 104576584825608357357961242) (lf 1044953867785855064) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034753) (lf 882796790993469478) (lf 8658034753) (lf 8658034753)) (lf 1117024659922944112))) (node (node (node (lf 11208417415) (lf 927825091357147160) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925142) (lf 108858027065356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315693605) (lf 7305739390291907379208) (lf 7315693605) (lf 7315693605)) (node (lf 3260741) (lf 8560262135479863541828) (lf 3260741) (lf 3260741))) (node (node (lf 14161240211) (lf 1117015860944044060) (lf 14161240211) (lf 14161240211)) (node (lf 15637995657) (lf 14966161444) (lf 15637995657) (lf 15637995657)) (node (lf 1657395039200723052) (lf 972885277557686284) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3482023)) (node (node (lf 6107389979) (lf 14362001472) (lf 6107389979) (lf 6107389979)) (node (lf 12470512451469747699730) (lf 972885278027612228) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 141303956185273) (lf 990883183660941348) (lf 141303956185273) (lf 141303956185273)) (lf 1080963977066709046)) (node (node (lf 3825524773) (lf 8265123247394833252438) (lf 3825524773) (lf 3825524773)) (node (lf 68725987057755) (lf 134148204101727) (lf 68725987057755) (lf 68725987057755)) (node (lf 3211529) (lf 9002893904764476096550) (lf 3211529) (lf 3211529)) (lf 819734302119346192))) (node (node (node (lf 5033271307) (lf 131951596797976) (lf 5033271307) (lf 5033271307)) (node (lf 136351858475160) (lf 860278798225293332) (lf 136351858475160) (lf 136351858475160)) (node (lf 16577781959) (lf 8560199052099731406856) (lf 16577781959) (lf 16577781959)) (node (lf 3457359) (lf 1098989367538319434) (lf 3457359) (lf 3457359))) (node (node (lf 3691192343) (lf 131953073193006) (lf 3691192343) (lf 3691192343)) (node (lf 99740291179273090748661770) (lf 945860936248999974) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443662547) (lf 990910671452045324) (lf 16443662547) (lf 16443662547)) (lf 3416479)) (node (node (lf 221199) (lf 13825065036) (lf 221199) (lf 221199)) (node (lf 119311441748119) (lf 1004418178912763974) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732084845) (lf 1098976173398310948) (lf 68727732084845) (lf 68727732084845)) (lf 113260637044812)) (node (node (lf 58827831894059) (lf 1004384089891045384) (lf 58827831894059) (lf 58827831894059)) (node (lf 1810650) (lf 666607514057605128) (lf 1810650) (lf 1810650)) (node (lf 3326229) (lf 1044956066809085994) (lf 3326229) (lf 3326229)) (lf 1116971880478769168))))) (node (node (node (node (node (lf 155655) (lf 117657408552976) (lf 155655) (lf 155655)) (node (lf 25841409253391) (lf 1004393985495842824) (lf 25841409253391) (lf 25841409253391)) (node (lf 778327) (lf 9002677715489687502856) (lf 778327) (lf 778327)) (node (lf 3391773) (lf 7305793456577180106802) (lf 3391773) (lf 3391773))) (node (node (lf 13624369291) (lf 8855401009271242670104) (lf 13624369291) (lf 13624369291)) (node (lf 532543) (lf 882786897200971796) (lf 532543) (lf 532543)) (node (lf 8121032807) (lf 8560262102494514708488) (lf 8121032807) (lf 8121032807)) (node (lf 3227987) (lf 1098997064119713880) (lf 3227987) (lf 3227987))) (node (node (lf 10268893331) (lf 9150593962542034059310) (lf 10268893331) (lf 10268893331)) (node (lf 129207314768011) (lf 1004423674323501094) (lf 129207314768011) (lf 129207314768011)) (node (lf 2007157) (lf 127550597431308) (lf 2007157) (lf 2007157)) (lf 3506559)) (node (node (lf 1319055) (lf 1117005965339246668) (lf 1319055) (lf 1319055)) (node (lf 9076798002144061472918) (lf 1044943972181205062) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020102025499227553884) (lf 972878680487821348) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 10939760716))) (node (node (node (lf 2483101701) (lf 963853888912588824) (lf 2483101701) (lf 2483101701)) (node (lf 63225878470707) (lf 945830694914506760) (lf 63225878470707) (lf 63225878470707)) (node (lf 876645) (lf 7305658325498614562824) (lf 876645) (lf 876645)) (node (lf 3162411) (lf 9003001997752602951730) (lf 3162411) (lf 3162411))) (node (node (lf 11745222791) (lf 117653516058652) (lf 11745222791) (lf 11745222791)) (node (lf 1663171) (lf 105014500835364) (lf 1663171) (lf 1663171)) (node (lf 68727060930667) (lf 101158828146700) (lf 68727060930667) (lf 68727060930667)) (lf 3539291)) (node (node (lf 48929945329673) (lf 131953610063926) (lf 48929945329673) (lf 48929945329673)) (node (lf 12249124504285601153092) (lf 882810542271004722) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 113038991888536552793096246) (lf 7231871355800711905300) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 819744752580083736)) (node (node (lf 4362346521) (lf 131949717749836) (lf 4362346521) (lf 4362346521)) (node (lf 16711950553) (lf 1099000918181838922) (lf 16711950553) (lf 16711950553)) (node (lf 2023663) (lf 990910671452045348) (lf 2023663) (lf 2023663)) (lf 16107044931))) (node (node (node (lf 2617368583) (lf 819738703387082776) (lf 2617368583) (lf 2617368583)) (node (lf 2007189) (lf 12818087948) (lf 2007189) (lf 2007189)) (node (lf 1925283) (lf 6789203534629336137736) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 7453376426261984362564) (lf 3350935) (lf 3350935))) (node (node (lf 1812111379) (lf 1080977167783411740) (lf 1812111379) (lf 1812111379)) (node (lf 12027736550504384708614) (lf 111057050353700) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194287) (lf 882803388063301644) (lf 16175194287) (lf 16175194287)) (lf 3178857)) (node (node (lf 7969714099905612644488) (lf 123151745384512) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15101190289) (lf 1004421476508172344) (lf 15101190289) (lf 15101190289)) (node (lf 66527500640313) (lf 9002983966861419020308) (lf 66527500640313) (lf 66527500640313)) (lf 117658683621404)) (node (node (lf 1368103) (lf 136353804124246) (lf 1368103) (lf 1368103)) (node (lf 121510733373595) (lf 1044956066809110620) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018081) (lf 801732000385220646) (lf 17249018081) (lf 17249018081)) (lf 83572547584016))) (node (node (node (lf 1140924423) (lf 1080947480969445400) (lf 1140924423) (lf 1140924423)) (node (lf 3825655833) (lf 118753631862796) (lf 3825655833) (lf 3825655833)) (node (lf 15638241477) (lf 8560117987306438590472) (lf 15638241477) (lf 15638241477)) (node (lf 3227975) (lf 9003056050843736145988) (lf 3227975) (lf 3227975))) (node (node (lf 15944596496389) (lf 11677466670) (lf 15944596496389) (lf 15944596496389)) (node (lf 1908953) (lf 122606686912550) (lf 1908953) (lf 1908953)) (node (lf 2105585) (lf 909835981346619404) (lf 2105585) (lf 2105585)) (lf 3309941)) (node (node (lf 51129237069845) (lf 1008923970718318656) (lf 51129237069845) (lf 51129237069845)) (node (lf 1089990970954113218) (lf 1044942872669577284) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9187586568371679461560) (lf 118753161723940) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 10939760698)) (node (node (lf 7046750217) (lf 1117010363654537302) (lf 7046750217) (lf 7046750217)) (node (lf 68725987057741) (lf 801715503818178568) (lf 68725987057741) (lf 68725987057741)) (node (lf 3293453) (lf 9003056034351061729318) (lf 3293453) (lf 3293453)) (lf 927820693310537744)))) (node (node (node (node (lf 1106053) (lf 136349106503696) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594819598) (lf 860288693024784392) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1827031) (lf 828737101985251336) (lf 1827031) (lf 1827031)) (node (lf 3408159) (lf 8117450195821876772914) (lf 3408159) (lf 3408159))) (node (node (lf 9887580933094851559428) (lf 9150593950447406153752) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1564855) (lf 909808494965243924) (lf 1564855) (lf 1564855)) (node (lf 16712016101) (lf 9003001974662858768392) (lf 16712016101) (lf 16712016101)) (lf 3424599)) (node (node (lf 12282159251) (lf 927841584031465526) (lf 12282159251) (lf 12282159251)) (node (lf 1053962173196812426) (lf 122606687453222) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13724936103172250681444) (lf 81366679322644) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 89619861569552)) (node (node (lf 1269903) (lf 16107044940) (lf 1269903) (lf 1269903)) (node (lf 53332287348761) (lf 122608834936902) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007711) (lf 1098979471933243428) (lf 1007711) (lf 1007711)) (lf 1008919577168183374))) (node (node (node (lf 4630618117) (lf 83571205439512) (lf 4630618117) (lf 4630618117)) (node (lf 11289920815357025861650) (lf 990866691188293640) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 942187) (lf 8117315064743311228936) (lf 942187) (lf 942187)) (node (lf 3408175) (lf 7969876246530466807864) (lf 3408175) (lf 3408175))) (node (node (lf 9346855575561) (lf 136347495432220) (lf 9346855575561) (lf 9346855575561)) (node (lf 1459208065340948484) (lf 105015306240036) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 13429788193594314408036) (lf 120952453365772) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375457)) (node (node (lf 84628054144109948558278664) (lf 524346) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 43435743043599) (lf 1004421476105519154) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130743) (lf 1098959680723828756) (lf 16712130743) (lf 16712130743)) (lf 10939990040)) (node (node (lf 6510092321) (lf 131955220676686) (lf 6510092321) (lf 6510092321)) (node (lf 1117015867454570648) (lf 1044950569250971730) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2105473) (lf 1044956066809085988) (lf 2105473) (lf 2105473)) (lf 1335420))) (node (node (node (lf 79187223900077411688054791) (lf 927825091357048856) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 93696104730989123407855638) (lf 122606686879756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876069) (lf 7748434226463977652232) (lf 1876069) (lf 1876069)) (node (lf 3473729) (lf 8117477227315245695044) (lf 3473729) (lf 3473729))) (node (node (lf 82814444134824463330082835) (lf 15033171996) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8486466157489704943750) (lf 122610042732580) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855513644349823500462) (lf 972878680487821324) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309933)) (node (node (lf 7969822190145161560200) (lf 13825065024) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 131956429406352) (lf 122607895412792) (lf 131956429406352) (lf 131956429406352)) (node (lf 136905775456441) (lf 91262283989028) (lf 136905775456441) (lf 136905775456441)) (lf 10939760668)) (node (node (lf 56628003266567) (lf 14630748250) (lf 56628003266567) (lf 56628003266567)) (node (lf 138003407790235) (lf 1099000919389798492) (lf 138003407790235) (lf 138003407790235)) (node (lf 3219847) (lf 7453313359374526644262) (lf 3219847) (lf 3219847)) (lf 9663905808))) (node (node (node (lf 84122371432583) (lf 7896134288639582126104) (lf 84122371432583) (lf 84122371432583)) (node (lf 8120705081) (lf 127556167467020) (lf 8120705081) (lf 8120705081)) (node (lf 7449944167) (lf 8117450172732132589576) (lf 7449944167) (lf 7449944167)) (node (lf 3162443) (lf 1044943972449714246) (lf 3162443) (lf 3162443))) (node (node (lf 1243006692703223812) (lf 11677564974) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1663051) (lf 1004403883113906214) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 972888576092618764) (lf 7852679219) (lf 7852679219)) (lf 3424633)) (node (node (lf 10478164982626875818004) (lf 1117012562409111616) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8929206034056095482002) (lf 122608700719172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615707) (lf 891810587452260388) (lf 8389615707) (lf 8389615707)) (lf 117658683621440)) (node (node (lf 7046897673) (lf 1117024657305698416) (lf 7046897673) (lf 7046897673)) (node (lf 12839492374438441861196) (lf 909801896485683208) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3457297) (lf 1098976173398310954) (lf 3457297) (lf 3457297)) (lf 1008885487811166224)))) (node (node (node (node (lf 1138823) (lf 1008885489690476560) (lf 1138823) (lf 1138823)) (node (lf 131403384938639) (lf 882780300131205128) (lf 131403384938639) (lf 131403384938639)) (node (lf 106390194929471084095537184) (lf 972852292208590856) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3522847) (lf 8560181060790966075442) (lf 3522847) (lf 3522847))) (node (node (lf 1140973579) (lf 1116976278794076184) (lf 1140973579) (lf 1140973579)) (node (lf 11806492703664705568800) (lf 972858889748545556) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449976939) (lf 81366276538380) (lf 7449976939) (lf 7449976939)) (lf 3227993)) (node (node (lf 14429905047) (lf 100063880151094) (lf 14429905047) (lf 14429905047)) (node (lf 42336231399437) (lf 122607894986794) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712114419) (lf 909808493555646484) (lf 16712114419) (lf 16712114419)) (lf 927831143100301328)) (node (node (lf 1564823) (lf 1008923970718318668) (lf 1564823) (lf 1564823)) (node (lf 1549291054346977304) (lf 972888576562495562) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 115457138689183988937637950) (lf 1044942872669356068) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 14362632278))) (node (node (node (lf 10000343173) (lf 8264925054926368129048) (lf 10000343173) (lf 10000343173)) (node (lf 12416606357) (lf 1044957718224109576) (lf 12416606357) (lf 12416606357)) (node (lf 1990885) (lf 801715503818424328) (lf 1990885) (lf 1990885)) (node (lf 3309875) (lf 9002893914660080746552) (lf 3309875) (lf 3309875))) (node (node (lf 1224996691971784712) (lf 117653516156956) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 125357547602052) (lf 122607894986788) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584211051) (lf 801731996492808204) (lf 7584211051) (lf 7584211051)) (lf 3490145)) (node (node (lf 101715094462601) (lf 622650) (lf 101715094462601) (lf 101715094462601)) (node (lf 16040714443) (lf 122607492759602) (lf 16040714443) (lf 16040714443)) (node (lf 16577650871) (lf 8560117993903508357140) (lf 16577650871) (lf 16577650871)) (lf 1008895936929988632)) (node (node (lf 1335331) (lf 9150548944137946316878) (lf 1335331) (lf 1335331)) (node (lf 67626206978123) (lf 1099000918718709842) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658067521) (lf 1099005860212703268) (lf 8658067521) (lf 8658067521)) (lf 117658683932758))) (node (node (node (lf 13355786375) (lf 1080947480969347096) (lf 13355786375) (lf 13355786375)) (node (lf 135802102669479) (lf 107764957872140) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047258149) (lf 801715507710803976) (lf 7047258149) (lf 7047258149)) (node (lf 3178821) (lf 8560235113882099269700) (lf 3178821) (lf 3178821))) (node (node (lf 12013723795) (lf 981902372551442460) (lf 12013723795) (lf 12013723795)) (node (lf 1908935) (lf 127558314950692) (lf 1908935) (lf 1908935)) (node (lf 13577380161132323242088) (lf 891820483057057804) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3375473)) (node (node (lf 6107144219) (lf 1080977167783411776) (lf 6107144219) (lf 6107144219)) (node (lf 63227757748243) (lf 1004413780731969604) (lf 63227757748243) (lf 63227757748243)) (node (lf 136905641238745) (lf 891803990382395428) (lf 136905641238745) (lf 136905641238745)) (lf 100066497495094)) (node (node (lf 1035923583015338118) (lf 136355548954736) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9224371956382669815962) (lf 1099005865245966440) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326211) (lf 7453367402570055188518) (lf 3326211) (lf 3326211)) (lf 79173158928400))) (node (node (node (lf 684626317392527492) (lf 117657945423896) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16711622839) (lf 134148203995148) (lf 16711622839) (lf 16711622839)) (node (lf 15638257831) (lf 7748542312855034740744) (lf 15638257831) (lf 15638257831)) (node (lf 3359055) (lf 990902975944425546) (lf 3359055) (lf 3359055))) (node (node (lf 10268876933) (lf 9150512897748741242926) (lf 10268876933) (lf 10268876933)) (node (lf 50033081278475) (lf 891817740720455718) (lf 50033081278475) (lf 50033081278475)) (node (lf 7718199347) (lf 1098989367538040844) (lf 7718199347) (lf 7718199347)) (lf 3219847)) (node (node (lf 270363) (lf 123153624596544) (lf 270363) (lf 270363)) (node (lf 103367511432038939215151174) (lf 909835982755938374) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846315739) (lf 990889780730806308) (lf 16846315739) (lf 16846315739)) (lf 131952334995520)) (node (node (lf 1333122668064718856) (lf 105012487356424) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 15034196186) (lf 1044909887320064008) (lf 15034196186) (lf 15034196186)) (node (lf 3178773) (lf 1044942872669356074) (lf 3178773) (lf 3178773)) (lf 9664299024)))) (node (node (node (node (lf 1335435) (lf 819738698689249304) (lf 1335435) (lf 1335435)) (node (lf 1974417) (lf 909832137216704520) (lf 1974417) (lf 1974417)) (node (lf 17248821469) (lf 1098953083654012936) (lf 17248821469) (lf 17248821469)) (node (lf 3260709) (lf 8117540267814424346674) (lf 3260709) (lf 3260709))) (node (node (lf 3154239495) (lf 1116992771199516700) (lf 3154239495) (lf 3154239495)) (node (lf 614467) (lf 1044957719029415956) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 1044916484389896204) (lf 7181262891) (lf 7181262891)) (lf 3391835)) (node (node (lf 31337759301641) (lf 1008906378532192310) (lf 31337759301641) (lf 31337759301641)) (node (lf 59929625468997) (lf 122610042732586) (lf 59929625468997) (lf 59929625468997)) (node (lf 8121147479) (lf 81371108507668) (lf 8121147479) (lf 8121147479)) (lf 1080953530431176720)) (node (node (lf 2214830097) (lf 1080987063388209228) (lf 2214830097) (lf 2214830097)) (node (lf 123709622509721) (lf 1044946171204460618) (lf 123709622509721) (lf 123709622509721)) (node (lf 2105567) (lf 972888576092618788) (lf 2105567) (lf 2105567)) (lf 15033172003))) (node (node (node (lf 1006706695) (lf 819738700165857304) (lf 1006706695) (lf 1006706695)) (node (lf 16443138197) (lf 1098953083654496264) (lf 16443138197) (lf 16443138197)) (node (lf 1990887) (lf 972852292208640008) (lf 1990887) (lf 1990887)) (node (lf 3391803) (lf 8560280143281303289912) (lf 3391803) (lf 3391803))) (node (node (lf 1187977) (lf 136347495530524) (lf 1187977) (lf 1187977)) (node (lf 56630687883271) (lf 108864469516324) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449731119) (lf 1044926379994693644) (lf 7449731119) (lf 7449731119)) (lf 3195235)) (node (node (lf 119309428007061) (lf 113254932774976) (lf 119309428007061) (lf 119309428007061)) (node (lf 1843407) (lf 1004410481391730744) (lf 1843407) (lf 1843407)) (node (lf 66528306077785) (lf 9002893894868871446548) (lf 66528306077785) (lf 66528306077785)) (lf 10939269148)) (node (node (lf 417827) (lf 1008919574550937678) (lf 417827) (lf 417827)) (node (lf 104576584825608357357895706) (lf 1044957723592818776) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8657969249) (lf 1044926379994726438) (lf 8657969249) (lf 8657969249)) (lf 131952335093872))) (node (node (node (lf 13355901063) (lf 10201169944) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361651826838) (lf 122608834625548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852564549) (lf 7453313342881852227592) (lf 7852564549) (lf 7852564549)) (node (lf 3293509) (lf 972885278900027460) (lf 3293509) (lf 3293509))) (node (node (lf 14161436819) (lf 123153624596508) (lf 14161436819) (lf 14161436819)) (node (lf 1777861) (lf 134153237332004) (lf 1777861) (lf 1777861)) (node (lf 1657395039200723048) (lf 990899676335603724) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3506545)) (node (node (lf 14698111123) (lf 15033172032) (lf 14698111123) (lf 14698111123)) (node (lf 12470512453668770955282) (lf 1004421477313478724) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 136904835801273) (lf 1044926379994693668) (lf 136904835801273) (lf 136904835801273)) (lf 1116992774085738550)) (node (node (lf 2617548809) (lf 8855446079352376918102) (lf 2617548809) (lf 2617548809)) (node (lf 53332555816989) (lf 134155384815724) (lf 53332555816989) (lf 53332555816989)) (node (lf 3227913) (lf 909818391442309158) (lf 3227913) (lf 3227913)) (lf 9150404794865009737744))) (node (node (node (lf 2885804043) (lf 136349643374616) (lf 2885804043) (lf 2885804043)) (node (lf 32439015923739) (lf 1004393986301149204) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577781927) (lf 909801898767892488) (lf 16577781927) (lf 16577781927)) (node (lf 3490127) (lf 972892975481421906) (lf 3490127) (lf 3490127))) (node (node (lf 5838675991) (lf 11677958190) (lf 5838675991) (lf 5838675991)) (node (lf 99740291233316286277107722) (lf 1004418176765280294) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443662515) (lf 1044953867785797644) (lf 16443662515) (lf 16443662515)) (lf 3539325)) (node (node (lf 188431) (lf 963883575726948428) (lf 188431) (lf 188431)) (node (lf 135804116164759) (lf 972886377539240006) (lf 135804116164759) (lf 135804116164759)) (node (lf 70926889558125) (lf 882806686598234148) (lf 70926889558125) (lf 70926889558125)) (lf 622627)) (node (node (lf 10994736881380318601250) (lf 105012487553032) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1835229) (lf 666607514460258312) (lf 1835229) (lf 1835229)) (node (lf 3375385) (lf 1099005860212703274) (lf 3375385) (lf 3375385)) (lf 79173159321616))))))
set_option maxRecDepth 524288 in
private def p21464 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a3a361c6fd0df51a7e37e869e8c7f1bf431f46bd8e061af22ebc7030bad1a76381869c8cef1c0c33b463d8e0618f2293c6d50a4d1b0636a86e48d571b5435546998daa1a62354c6eb0d5119c637586708bcb1bac2f244c18dee130234ac6f70d29185637a86148b971bd42e546838dea1a0a2cbc7050b2d1afe38385968d7b1c042cb45278dda149a260c6d3098110c636084308c2f1afc21846158d7a10c2309c6c5086118463618430830318540c0460d8c2606022fac6170301176630881808baf18340c040cf8bea033a027c5d9009d00362eb800c8ba7174c00645cb8b9600327a8c039056d0a0e1448282850b0a2414243bd880a0ef21bbc40706ed0de620383788667102419942fb853e0bea17fc29f05fd0be614f82f886bf0a841af44178806105a20ac40308293cc60d78f309e47102c7914f1783823c5a78fc2a91e3d3d3e0d68eee9d1b170c7464edd8a0a3b72754c29b1d513d3622e81c482bb0a240ae4ebf853a3afa10cc29104310cf6208833c87a310341e84311854e0c42185c2a706150c26153830884b70a3c12d425f851e097a130c28f04c10d9e154836683b307040ec41d5838207520edc1c103b50dbe154836e86d30aa41b441d38382074a1c4c40f07110e1e2078386870b103c1c2425d851e0972119c1c304650b3e15282ce861b0a9c186430f854e0c3a1b6c2a906d90e0620783808707103c1c144238816108a1ebc40d07ad0f5620683d487a710341e94f35854a3cd2799c2791e653ca61d18f289e2b0aa478a4ea5881e3a92755c28f1d55034e0e080d29e9700e43394f498dfa1bec2c24f478d66180e37886029e8b3a0c0ec847705d93d0e01982b29e833bec15946258de21892348c6b90d2118ee378863a8dcf1b9c2884f3f8a223cf615986e78cbe1b9a79dc0c912293ce62fd86e69e6f06cc1d4814c842f16b410b819a9e6b018424082ce814f029c052802085670a6c1594f33851e14bc085825c9e63100c2e18416903f09b4132881e86d70aa41b54f29821a3ca2797c1a11e4b05540b7460b8caa182a262c1af1e49106e201841a89871314261844c84b30a3c08582588ddf1bc4377483d84e609a4137883c9e5b11dc2494f2b80aa00dc03b4cf7862a0c8c67b4915853600cc0778efb05650dae282836a908b24544224f29881e14cc165838686d7037c1b54f2790fe01ac4074f258806170c20b86b705313c8e1d481b308453c8624d807b08620804362862b8c8e18aa48ac26d04ce2452422c84504ca216278fc0d506d93c767898f169e37006403b4f19881e102c1d74f1780aa076278ac40d081e0d9a789c47f08f616b2116c1bf04593c4615480d506d53c3e154836a9e1b06c40a64e97838211dc0ea462d9d2e18b2682c099041d33c67868cd899c7132c264844c99bf0dcc1cc4cd9837a01ec101433b85da0cec167431399b20c4c66f83151a090c4e66c8cf10626338a67ac455056533c618c8cd999ea33c418f8cd89e1b3a542f14f0b8b4616642b44f098b661612783c31b062e398a782c02f05693c0e0c1818d028d0ad622d82b4855b0c8c22d849b053606f403d802f04060ab415a465f8d5a197a780c183031a053277fce9f01dd17ee35685fa9dfb09cc2884efb8cc217f632385fc9df30c7c1908bf89def10f421f857a9d0712047414ef58b6615bc25683e10b0e1374779c6fb0dfa1b62778c5b7052d3bbe20185bf08313bb622e849b037a01ec0e282011d2a1862775c4ef019203bc11686350bed3ba61528411081e0b3a773c54f0aba16b2772c12701dd3b8e10c808501520c32770c083040118d637a86349dbf3b7c0f481e31aa93b7e6e581df1afd053e0a7846108ba39a20a7cd9908b2366a0a5c14b030a053a76ec0df06dd093e145824e9db70e3c42f4e8d850e3a32158c02905613b661c788809daf192476ac7030c59181e37e86069da704340a64ed189be3b3e74b8676899f128426741d78382075a741c1c11d051566232855909253b360be80b49d97055c1df4ec98976137a763c4bb0392083a762c403035e3a3420c86b78ca215d635c86b682bb15d40ae82829d8703240784ec184da099c4864ebf88ea013416345dd8c361bdc2ee456b89060bb22b3c56b0b36159a75ec6270c393aee2c0832509653ae62e686569d6f10c436586f50d793ad62c08512838b06e401681c49d6706e40e24eb185360ad2757c49b09613ab615884b30d9b196c313c6eb0d990ab615686268ba3174437285129d5714dc08b825c8cdf19bc156c6f50cad04e614d82ac826b04e409a819a9d53117c01982b49d4f11840e24ea58a6e045c1c24ea38b0a02dc37d86fd0bd53a860788e9f8c3e17e636a85f88c1f0efc0c0869f0dfa183a74ec54d0aa216b2069c47704aa01740ec40d181a603440cd4e9b8c6a1bd43714e998822133419e466b8d5a19aa74bc7030dad198e37a866e8b9b17343314e958dea189a749c10d03351a262e886888d9311c416245cf8b9e1b22332c5cf0cc90ade15182b69d2316cc26f4673854611a415b45d58baa19ca747c6b50bdf1b742f7410f8226043c01041078212041c0104e8380c2076214cc2870531266e43489a1071e266a157c29b055d2f867418be10046009c64b4be19d062ff40168be09d070094015803117c533f667e8d0106423a0a67ec323063e33f2746c1af052d) (ReplayFast.packedGroup 6 0x2c04800c41d07fd3ffe29f85109feb2a9c2708b0904863fd27fec3231d613fee53e8241154e13845848ff583d62bb2270c4e1154e118c7fa44e19ff62c44270828f125e2444113823d15d1155e27e851a89c33fec5888aa709c200c475986210bf6186431a8ff901de090c11e8aed15d204a41168b0104d6155c4b14ffb95ca2a9c27080311d66187c36086210bf63fea572c4ef15ca2ba27fdc4e11ff20a3c7fd89109ff3032c0648afd1ff22ba27fdc511154e00c40778ffb04d62bb27fdcaa700620a3c28880ef0a72046c13e4ff9851e3fde06f850504653fd61708af095cb0a3c27484ed0466037c57e44e1949a29f45868ff7154e091c588846104762ba47a68ff509c218742c0862709622b947a686210bce186474a802d1dda336403d8ff304fe12ec048819f0db605bc304863289c33fdc5538f4d1fea13827fbc49b15c93fc67f880909feb0c8c57884671fe93bf61488fe48c6f13bc0648ff7045a18dc31a85fb0dc63bf40774ff784ce09a40778f390a213fd61918f5115e13fce03d80929fe3179430e4fef88e201141634fed89ee03341ae4feb9d661444360861e9fd313bc2884fe7852202fc7f2c4e504413f8e14782911fc301540e94fd187223f42144c2890ae21af27efc5c11ef306ac7bc45878ae2161a7eec1b3021a108c2cd83869f3b028c7ce4fdb821a051a098c0ff0b7606a409886030d66106a7aec5c70ac905c67ae82968117022c0a981709fb305542b882829faf06b420d4fd58a4a04141284fd387d605c27e8c0ff0a3e0de2309c6230c253f3e23182b293cf0e4c1c789e69f9b12e426e4fcb84d603f429082509f933f2472185431d153f2629f85471c893d561c889c29e8f12247aa4389822e0e2273bc1a91e8d20be1ee882e9c9f0c4c3758e4f064639da739c3931335036606e80d9033521ae7398d01062e397a411c86b07ce0fac411486b90d60fa44174cfd99fa396a7e3c3e707d2235248ec0fd01fe24727dec1051f793f161428f8f8c7e192a7adc1af1eb521161f684ad0b66068c7c788451de13e8635e8fa09d8b067c2f886091d893e967d280b49d9b100c1c780ff1d9a106a7e1c1a31f1d3ee67dc816e917f0fac1f388be8cfb19f435a4fc181fe06027dfc117070d3bc62da8ef09f7b14941274fb79f6e04ca7ddc5f50d013ee630486428c1705542b8860b02e13ede30185d8908b1ad42c688448bab0ccc19884710baa0bfa7dac0911f6717a43304fb18ba618a27d7c10b02911a7e34f86b09f5b0a640b88fab8c1219427d4c09b01693e067c082b29f4f12ec763862d09b93e962f7860c9f47071c12f4ecf9d9e0cc233cc69f0cf13e8636b84dc9f3f16dc7bc4f9d897e0cc2106c4bf04193e6e3288575083517562ea86109f33168c1c24f978b963e5630c8eb28a47067c2918f8e9f27026405a4f918b4e08627c7c3eb0b6a1062749c1550ae20a12293c40f1d2510c629384309f1b16dc14c8f8b8b0e3e26361864a9f0f0e7c7694f85835e3baa7a3c41b1e8e04ca7bbc5c11eed3e0e0be8f789f03188c3304e8f9d1e106a7bfc2970c0a04ca7bec1a107d63baa291c57102aa0a241f585b50346100c35786b10c7a181c3618285050605bc0b885870b0a20f403d849b09de032404684b10d963a5431a8615040208b429184bd0d793dee085825c9ef30a647ae80b49eef3d8c37fc6e109b9182e2c3860b0dfd3dd60c38195028d3dce085825e9ee311dc7b7c05503ad3bc677884189edb3d7414c4f6b8b6e0a627b4c4b906613d9e04d84b9016e07b426f4f6588ba3d34270cebd0965136e270858909b53d8e0d08f618b820a627afc5870b1a13727aec5f10ca13d6e2e182989dd7170c7754f598d8a137a7abc15502e11b8632986e08c03181c30046058c0a19427aac4b909bd3d4e20c8f458aea1b7a790c4bf041d3c7605b85f309bd3c1e344865c9e0b06540a64ef18b0e1b0c3584eeb85323b96328857508313b8e31586129dc31af43574ecd8bae1aba029c05100a6066a765c5d30c213b1676681709d87060435f4ebb816a13742f9c5f30dc13ad600b80769d5b117c79f4ea78ade1ae2682c09b016d33d61f58416908b1b1426e483d8b0a11642c342178522085a383c1bd1e411c1614d8eac8e0707047a2470183823c7237ec1bf1dd51bee1538ee28def009477246f588b23ad2378c4591d751bb61438ec48dd70c7478346e586463c1236ec02919e91b6e1468d048dab20f442246d3850e3bc215ac29b05690ac614d82b08d93127c77046b9880a3b2a356c29d0d911a960188ea68cab00cc761420d851a08320ffc1bd03fd080e0de8202840306f41004301853e0c0220cc40308310b0614e82c0858f0a74163425185160942107c28d041d0bf614f82fc849b0a2c126422f837e08ba14bc287052d0a56143829485270a1c149435d85420d72161c29d05850b1614e82c486b30a841ac436185420d821adc2a106b50eee20283ba877f10141df433188120cc22fac6550be9194e32a86528c8b195432245f38caa17ca0c0c6b90301182635c86088ceb1ae433a467f8d7219fa323c6b90d4917c635c85f08c0b1ae4302400d8c8e0032311c6470c4517a632385e88bc3191c2f046398c8e18e22e9c6ad0ba51a6e356869a8bcf1ab42f3468b8d5a1a2a362c6dd0db519f636e867c819f1bc4067468f8de2)) (q (ReplayFast.packedGroup 6 0x214e429837305a22e222e8c5d10cb940fe18b8eb0a07b102c20689cb0b3e16a45df8561071a273281dc2e305be051a81cc5a507a140de8028a9ea06b11141b75023881e10348118bb1082240d4188801d06d13bfe77f8660a06b408c5d884451e29408e8118a728d9f1b3c32f86e4a0472b5c5ea8853206a2da416f82d120462efa81ac2a1143e1b92816d02d2067102c20683f681431034208830b0612004421a82b6813b027405085ca9337167c20585a9177e15844cd5031881e10347d6502f86423ac2816cbc910f3102c206887910f60f7c412502386e62e22106c0a30419214e4298199081e062c43b902316d20b8c16f814ca0570f6c4c45023881e408c4c450298346409e4428418a03f00d456b4695872e1a5432c485390a6103c20889a890a7214c80f840f1311407e813901f05c64092813c2df2049407e0cc818b028e407c812cb69204729cc1918bd4a03f1034208901f1ea20bc421a902186122e8280fc40f081a270280ed0071761406e1788988a033170425c81ab202f405414b48859e8a137a441c5c10529214e207840b110a1034441826310a6170c37683df104d40567ac864ea0273e242c2501180aa00dc09d900f817e01da806c0d506dd402e1218568a00b103c2069004a013032448a811b1e31401e27e8f14a00b03541b44fad85523b7252fca5f1e6a293a7c1c3ed011a067c2d98f831f59400e21282b299b3116c53e482f89ea15c41174829905220bc4154a058b8a15a20e7c4531ffd05762fd868b01de0e441ae410380fa0c6c502404f8c2a01ec0de8e9519b2080415086830b960d7c1ae8103013e073c15f815d0c7e013a750cea11e990f461a883d907a20ecc18d898aa00314347fcc4ad09153fd608d83ae9f9f01f418e809085fb01f424c82fc9f5711c47cfc04505893ce624d8cd89e3f094c0ec42fd863a0bf277fc5fd01dd3af677f8f4c871314dc1c44bd7802e0c325c5c02d004e2faa5b2c3c11e3d291e11686350c3127de523803d03c2077c5378fe713ed2cce0d08fac9637033458d4ae588c62b9258dc4f706bd2bb657e86be8ca7194c37940478b7a0a5a006c1bb00fe011c0064ac5886a111428d4abf83563e7a53eceb10d9a12c2519c2b31e0e0d72516c1dd167528962568eba9437078401e4a1585220882506c49b0de128161d982fe92533af4258490b825203ba1c2c6cf0bce08aa114c4fd1e1d00f61c28a0515da00f4114845708aa2ae2114cb6508c62b5201ecaed007a0e120edc265125100f601e8b6515723f8c0f68a14807b00f453e8a0d09de28941148abf03da29f45c581db09362c6a114ca2504522b640f68a1a8453289423884ef037e0a6c1478291145a3f8c4ff80450052074c0ea8017087a2aac24d82290c222b14335890b061928b627781ed1fc6076c24d8a08941b28345168b32941b2834516c28f05222f5c0e9403d851e0a4401e8a2d141a28cc5ebc019046610fc0ea4a33851e0a440e94a0d851e0a4455781d300aa07b45064a2d97ae08f4599403d807a2d94512cad517a23f8c5198a6f06460ac450fc6610c463d32485c32d058908ae03d8090807b08ac485803d1fc6285201ec03d14373f8c51c403d807a126c79c403d9f56286c0ed84f70079286e7f18a1e807b00d4147829103a607547f1803d002e10f451285cd061e195c1e08eb1063e28b20edcfab0536076c0df86170cca00f653e828f0522074c0ea8fe3007a005c21e8a1b143e0c3419686ac83b729f4147829108da11c40ed805514353eae18a8f81806a3acc310865f1d613ce67f18a08921708ac7f189fe845729f4147829103da074c0ea8ab9157e2b6401e8017087a11b40148aab04522b14186832d0d5a173432b8f39056108a624d829b037e0a3c18a80831d62195c30a85cb045608a44854f398646291a576c385051e0a44576843303a939ce24d86149623266c4cb8e7310c12c3614786d493370dc44cd838d07222192576caed07092c260648af71e721bda57bc45315ed2c06344866895fb1024051818095ef13bc7ff4af186e60b02576c28f05222a9e15b800f03a529f61478291090201840ed4a05851e0a4474b44e1892215820b7cfab02dd0e162708a7d154e0e145848a0515e2118c01a8eb30c42197c55380351f9d28162338f50870b2a9c22b838505be2bc401a8eb30c42197c553803508ae0aca1c2ca0515fa120c2708a7d154e065c2d085ab16020e145768af11e962c442b082d10a7e2bdc582c373138d2bb622b8ae4940b2a9c22b84e114fa28147a88ae515e12ba623882c0940b138453e8aa708ae10dc7888a0515e22a9c572c0351f023aca502c1970b560b7c168838689c33fe455380311fea1864310861f0c6a17ec36080f101de2c342708b1104862bb40948a051601138627081a115ca144c28885b704e20a5c576864d046a18ec5748fcb04592816502900116092c365868aa69feb2a9c0188eb3161b118c22b8af105c22c22502caa70372281458886a5140a2c44572861f0d823fd2502cb0d140a2a9c0f4824315d92c36553803105c62bc42318b0d0c423aca586caa708c600c432f8eb1063e2c327fdc16b119d3fd637a8b0c949b0a74238861489c32a9c2708b0908ae3fec0188eb30c4217ec7fc80f1149a3fec0b58b051fea2c442708b09154e115c7fd80311d66187c3608ae51ffe) (q (ReplayFast.packedGroup 6 0x14fc5a18b99076b04fc78c42bd8b3e16a416f8560826304c416f8b98826340145ca840f05a22c145bc410380860afc00183b5200a176414d8455005e0c840988103172a2e9c2768eb10cae0af430a81b915910af6207841108e611c457d8f3516f1040e0018455200a0af4190802f05e6040a098c3b50006401409882bd857a0ba451442bda00a07b45654131800604c415e8a2303da2b221aacfbb06610af617483b4848b0d5415e85ca82630afc1da800302622b8c0f682e9148104c62178043076a1764190802f0006115475886570d060ecc1ac865d0d82091417485110a8204c409f81ed142504c62a0838b081610344ce813110c5183e74780b6848b010c1da85d9085e0c84017800308aa3ac432b86831e7e000c2a08245156208dc55b45d985d2176455e45ff881e1044239847115ea3cd45aa45d9800607b450c43b580860afc001859f0b5215841da8b5716ea2d7c29f83b9076640145ad43b9881a27321dac5a9057e167c2b0804300060ee41da85410a7e2d1c2ec81e1159d1766207841116063cd43074589881e10445818f3517010ee600183b908e611c41ee43b980062f140178455205e195c3318ba70772173414d85a90b3e1584207840d076a151c5a885890bb20aa476e82b9167206fc30a85ff162a183e80882ec8bff0ae4205840d1d7e0c441c6839105ea222c09d82ec8bb3000c1ee8b9305b2079c5204589978a102c207840d082b2edc1d989cb071a27021eec40f08222c5479a8b92876b0ed45d39005081a2edc1d989cc8773103c206842f09d2040c8068bb6876b00bc22a840b081a40bc32e86c1139a274c1ee851480870afc0214353815a13441a74043808600bc0118b6305ef0b8c5184043973a01f414f8bcf00062f3418e82f7200a2eb4229840f081a0b7c1748b6314620ac44c4898b0efe010c32b42f7979e000c2cf85a90ac22eec29f8990857f091c15f404386aa172c0218b8506e601145dd82e91461010e20784111e6a2c1c16c804314610bce33186571d610b6e01780930bd2198475842bf95222a6c80390391529071622b81c4848b0ecc58d415b9fe63ecc15a412f8b9a1a0c1ae835b085a0bc4160411f801a102c20785d9138d0036205840f0a25000e006811f16d2000c7a58a9e8007047c5b486870005047e097901f023d04be2318ad6823f00348038bb1023e032c0668a9f047e2cd208fc2450566195c16d82d517120034207900717620a842068411023e26ac3cd89c1013a0af42e5812f01022c8a097c40d081e270400180ff082226ac0d489f5080217d43408ecd0b120cc4179898a823f0914159865705aa2e2400690071762102c206812f023e0ed4347411f80060b6c0d4800d0816103c08d83af0ab62d341c59007176227d4200815b07660cbc20a82e90d5e28dc08f85d682b7000c0d486830b9a00348038bb1054227d42008b23037a02740ad835d085a0b1c15f84f30096183a15fc40f2055056e150835305ed04be1228003001a102c207811b075e156c5a6812f153e04941748a36825f00348038bb10822103c4d48353000603fc3c482450566195c16d82d5171206a41c582a113ea100420680e302b6012402282bf025e18542ff84950bae0ee4810415b81c6000c208840f135203fc3c482450566195c16d81a9001a102c08d83af0ab60e2c8038bb1054227d420085cb02b61a8409785ff0bae01fc59146a1a0822d32188c04d08ea0b1216dc00d0816103c001811b075e156c5a6900717620a8420684111396270c4d6879f06aa0d4c17b8b891e6a0b6c58581e3146d0bde2068411057a0aec2e5861500f20bdc24a83111741091600690071762000c205840f177e1a844e183731712091454f812705b228da122c5a90b3e1a84205840f00062efc7aa89d30ad2091400646a1977e000c205840f081a0e3c4e089c907ba1a3e1fa8bc8801b0034812800d14e602845d0831d17a91a1e1718a37024e410a322c393136d17661c789d28ac726c41c889a8801b00345b480030236103c4c482df1335003680f80030236102c207800d0a723c645df851387263d52006cbdb001a13b422f86e71d6100362b18bdb08be3ac432e86c10cae18d4330800313ea103c200840d17620aa476e8b35206e13bc2fe845f0536195406485130a2206740ab882f045e08b41f283bd01fa1a84353863b0c8a17d47e5800d1d25158e5ed845f1d62197436086610bfa195c31a829b000627d4207840d0ac62ec41548edd166a06fc27790331792401454f8655019214440ce8167045a17641f585128bb3102c2078401081a10444ee89b9020a3f4404e868f0bb1158e5ed845f1d62195c34184ed06be032c54f800306b22c6c59a811b0b3e16a481e8f19046e158a001d02317422f5424c885316d20c548198bc9203a2ec41d980030d0e2f6c276835f0012001417f866f05691a1e80e8bb120662f248118ba10766214c5b48bd500062c6c59a8ee9047e2a7a001c31509321a1c34486710cba0bfc00182b49dd3214c5b4901d1762408c5d08bd5062a00cc0658ee8a03b2f548118ba110a62da418a840f081a0aa476e8b35200a2a7c01980c91dd33bfc15a405780ae3ba2429c40b081a0fd480e8bb110a62f6c5ea9023174210345e483b30b02273a80ed005205a06640c5903a90a74074429904385be2efa820c1e915ad) (ReplayFast.packedGroup 6 0x341dc86570b9a038c20681a3026205f402486ad065e026c1dd83df10110eee20c83dd0d5e1a741dd41318346019407184010262106435786b50d3a17bc05b83dd02ae0ef42c885d687bb06640c5840d0f92052413186ed0fd904c61ef8401081a401c40489f302610bd602b811f081e10341638399072e001c02485450a8e03ac0d182f507a30fa41ef899485eb103c37684190d6a17bc05b87ea8247103c20684fd06dd003608183b9081e103408d800d09fa0dbc00982f4801b0edc169845500660acc32c85cf001a048c08f848b04e6090c5a3412389a2048c1dc400d87720edc22a8033056619642e7811f001a0e4424584d10247102c20880bf069d00361e883b700ae115401982b30cb2173c09186570b9a047c16082c70092115408f840b081e103400689c11386122c2df84b908321abc33b901b06610f461db845500660acc32e8699081e103400683d1072a40ac4e043d180ae102c1c783731ff629921dcc2d300ae0ae42b543b7957a07ac1dc42d385a60b7c1db83b984862cfa1dbc1eb03de2af41728a0281e33bec07842d3876e07ac16984550906292c021802b01960acc33085fd01e2102c20683f907710ede12183b68773292c0b58ad2876f2adc2418a55008600ac22a82b30cc2188c7a68b4e85a7401c169824316890b4e0f58aca82cf032c48a41038906040c15f8aa9048207ac5774103876e0f4457a8455122a059c58a81031606046c78c855b15de07ac554416787a22bd416984550566197436083b915fe0edc0818b0309da2454288811b02cd0f4608182df16050ee60818b0307720b7c57a43b9881e0edc0818b030816115416990071e2a2c542748f3f122a14e47fa43b7881e103406580c915fe3eb457542d3806a2aa2081d0330906293c0218b0715ce040c57a845500660acc3308a4f0bd20c840b58ff28207038c583838b0332102c0c5840d149e05ac1718a07028e049c414405780ae103c208810282cf14e478c405780ae0f42098c19f02d6059c7d2405780ae0b6456181eb04860ee202bc05708820f7409882d905a504c6207840d09da13bc24a8edd02610b4e1ee8ac3076e114c02b843d023e2c742128b5505ca16247ff86e90c460b4a212c1b9081a104414d8615093e0c245bc43b788a6195c371842500623ffc2c482e505662d52169c1b90d4a109202bc05715860edc09882d303d60ee220ac0cb12150ede02b8af900aa06642d48223076e09740ec43b780ae2be478b8f6f158610940188457040a2be41db8b1d00f63acc30c8e950c6a08042178414884b120c02183b685a7015c2ec4131881e104424e411f88e204c42ff8473023e0b7c2c44131826211c4239811f0b1214ec212840f08220b4c1ee855b094e3cd4243823915d5129e09884250a7611c4239811f0b120b4c1ee855b090e08e45954487a012162220ac24b04a62cac064822c85a704c401982d2876b00cc15986570c6a03241168fcb12290b4e212842d05a504c62388473023e162429d8425085a120c15f8131076a00d41ee82d3890e3cfa08fc47108e614f41ee811f0bfe129c098411f823e11c4239853d07ba14fc1c585a90906167c2b0853b05a60afc098887f02760f460f683d085a7047c23884730a7a0f7429f838b0b52120c2cf85610a7611b4071887f0332062c0a3827505a6105208fc5a90716120c2cf853d0ac2047a2eccaf900aa3c7a253c53f084a10b425345a5806203ba29ec2430a7711cc23883b903d604c2253c0351e7d12765958f3515d51256207841115fe3cd45be423f847e0afa20acf1715f10f462078411143a3cd450343b9881e10445a08f3515dd0ede207841114bd04c6207841102610ed62ad83b486ef178433642bf8086291215ec1bd08a239ca021c043057a29ea021c2bf057a010c0018aad20662b4c1bb80a115790dde192849b00f6114414d802f06ee2b8c8028acb0dca195c330865b0d0617a4313823f012612cc55883e516350de6253848a86ef0a6c3678a0c857f2b7415ec04300060afc55182bd06ee40145da42bd881e1044239847105790dde1bc8457037210342088377092a0c221bcc61903890dde150861509ee13b459b823f17bd0afe0218003057e1034208830b0612005c21e8377043a075c0f08a7e86ef102c208834f017e086c0eb89fd03be29fa1a9ca1f1d610afe1bb8043005a000c22b840d08220c2421a82bf1e9a126c20584110c4218742f3862704560d4c25842bf86463d440f681eb03c20afa1bbca81000607ac58b81ed03c2282c8088ae685eb015480742bf94322cfc8088af4857b2e3c79a8b0e826311cc238810395523cd4561404b835e170c14b86b71e61010e8198003057e010c54d8a910262040c5528a9b15120e2c0258a9b063610344c5404b857a114c017902f0cba1b0432b85cd053e27c42078401081a0ecc1db8a9505523b7454181bf09de3fa429d853d0c2a127417a86bf0d220ee41bb837900960b121dcc40b081e10444da83df11850af6207841108e611c453f8f351519040e5528a9b0006167c20585a9020504c655280030b3e102c2d482df02072a642b0853f0772274c1ef88d280870afc021810302620af416f831b0b3e16a42b08990857b010c15f81030262401416f840b081e103415e841517890af600185a50a7e0f445d5413180062e9c15e81310a82)))) (q (q (ReplayFast.packedGroup 6 0x36a40ee8de08f9309b4137887e8f671f243d9894a8f9309bc139884c8f6709b443445138a261f244e941238f66048c39c47b394be1cdc1c887b294bf0e4c1c6818a94ab189432646c98d922742302c1330c0a0a4a23dc05508f5294604383cb02c5293e73381e11bb9292e68a8d2703c234f2522ccc3196a07846844a0b88be00cc79e8514911f09bc44749e393c6282a520c0a307b925a61c78968928721341c789428d931b2443e4a379226099c42a4333893e3b8c1994a338b7e3d4c26e4a2984fa0e241d74a2397ee07945f24a1d9446363450e8c1c9447288c50e81dd1865288e63481df1ba528760f481e31ac128666438c2d03c2305a509ceed187d273e4e78de51b6a077c64849cf939e30740f08c32939f07b44e746e18dc23d82480c2930dc31b844804a0b985e30640f08c8a93c7278c0ef81ed1bc5281e65881df197d280e0f481df1ba927f60f18d6293eb013476549f397ca07845fb49f19962079c65149e39b5e079c6ae49dd9b42079c6ac49cf9ac2079c6da45dd804e01b42ee8eb2939b115c74549cb938626ac60d8c0903ca303a4d5c9ab03d6077461849ab9356319a4e1c9c303de078c0f48d5e938727046a981e71b1527060f681df1ba126e622d84551b6926de22b845d08c6399223dc47b03ad26ae0f08c229353310c0f08c20933716fc8134995932a079c0f68d4e932b35a40ef8dbe824b34640928d86928b00cc75640df8a0a037a46bc45b029d1e6e46b879a9217170480a8f628cfb19f47ce490387463b4a1efc3df1315209e0aa8b328f371e6c41349018b8213723dacf4509b51ade4b187b510a1106e0d785c308361adc7ad47c9938e0e3c43f45138a261f2443d48d9854a0a8c17648d78f36069c0d0882a877b15bc0ab83e50779230e1f38418917306340ca8089020d0a0e2508337061105ee0bd82828dd70fb43fc43138626393c37583250642394a45bc5b1072633d2459c4ad0b0d218e2de88628f3f1e7c4a6489387da0f8c4e7488b834e06743e546cf8b861b3a06fc0df06d9221e071824890f30e3c481487787260e4448048638b6225da430c5c1052d214e06a80f8849b03f412646a18d422184429888c90c30e4c1c889de90a70e34443482f88f20b3a414c5bb0b7a25ca3cdc1af034606a441046d38f361b4a413c855033a22aa19dc33b08f20bb2404c4a106191f261c688768f87007407c47b58726257a3cfc3e512891e6e33f8650846309d4118478982aa103a089c25d04b6044c0eb477f8382070c12d46f9851215c437c85848e6b3f640aa8fb88e6719443048f2e8e0b38f47178323199d1c0615482a5070108c61188f7a8df7068c3e546cf835e1b3a376c32519b91b6e1c386db07011ba607f86908b3f09c42cf46018c0204b2373c5bb08351b9608b82608dbb08e413e404b87d6012a36dc11106d91b3e1f48ee51d191b261c789c484d71484135854a8d7f15f435e46ad992231f418e8bf6856b0c5415a46a7822e097a352c39d0ad105de73c8d07062e39920bac1a10da505ce0b9817702e91a864f48893071e278a34ec05d03b11a460d38f7e8d1f366465983171b451a1e03081d68baf01742eb46818646328a2ffc31f1951176629080fd1d85175e12a81d88b530c741984591835e16422cfc1a7072616462e18f9b1d1916262a08e868ad715ac6c8831d195115ae19183151955156e7348e7d062e342a2a2c4710e0d08be27780c9045d14f606480428a77006411944a7805a3a8224ec02d1d79125622d8704845b06ac116448783463f4a239cfe30e01110614886fa885f00bc81f442588aa3d0a207c28d15f910060d58f9287f306b477543dd851a3b1a17bc46305ed0f4601a8b8a87770e7c7ee43b983423daa1dbc1b31f0d0ece14d86e486ef0a6c36e4333837a1b22197c1b90d490bde01a8eb085eb118c7c042d380f60afe24d8200848b117c159423f87820c3a11cc5371f7d016e02d819a845b0a4c76b86da833309dc0ea418b8e661cd42264131834206ac0d387c282471ed41c787ba823f06bc0d3888e819b170c3764093813612e41994057810e0f1c187404983423d5a021c4ef0459003602b829d081a104424182d3200e00345348bab008600ac8198bbb02d603340248b9906162c7c03c8bc3037a0c9404988b9116609142f1404987660c6c45c400da00e01240069033175900360248057001a0b4c08f848306e60664207818b20663d2c15f813102460b8c0a38a31024e209a098c2bf0332103c0c582e3028e28c40938860824729ac015808d05ee011409382c706ee01b2024c0570816103c206804906e60334091899707c62772091c40f081a0f42066c40b081e103445b88d707b62362024c00d200e0b4c2418a6500860b8c07181990316051c514812710f100361698483001a010c53480490906003415f900500860edc22a805714a2299452584f7019a0dcc01a8a3282070dcc7f64049890608fc006c049001a0edc22a82d302063cec5974103801a0edc16984552062059c5d54049801a040c1dc805500ca0edc169805708aa00cc159865d0d3219842fe86570b9a038c05f82f506e601241cd8547024608e48038f3b1659048e0cc818b02922d1403b8013024501261db803300ae115415986610bfa00341b980f306ea0e341db82d300ae115401982b30cb2173c08f848b0b7e) (q (ReplayFast.packedGroup 6 0x3eaa1abc66b08e20a74228832506460354707831d1c12008c0228fab1fde0cb4079830b1bd60f040de807b0e0e382c1ab85d28a1b0c7419180d501e61432254c0d5064612a2286c2d31bd513ce19180d5002e075c254cdeb040a0b4a253c4a3078a0c3a227c50306d90efe55b866886bf021419c830a85cb035419180371ada077c62440eb878a093a06ac31d05c20b8c06a8e190a2a313206ac2e305c203ac06a8d31180207b468840d585be0b8c17084a7063a0c947a5803905ca389c6298e251c3e11640058e1b01aa0adc21b861a85cb3d2c1708f51089e10dc5b2835f1af20b940f482411c050d7e16f82e305c2129c25483bf06be31421dfc00b1afa0de60f68c5880170dcc238829d0a7e13b41df800b000e0b1c33485cd0cca1b04363861706f21432254cd7303da313a253c4a705c60b4462581ed1add129e17082d11c2d12762768a9e877f13b4238845906e614fc1ae86850d06173c371900085cb0b8c62a40eb863a0c941df82e50026030c00e82b7086a119c075835f024e12746bb823f1ae10d7e16f835e81d70b9400982b708ce0efc16f80ea86bf12a471042e585be0b941df82e101d70b440758e211c3a35e409380cb093903ae253802b024e07b46b78d73008a0dcc7f780cb0cda17f42f080eb011a01b2172c35f05ca0efc18e8b1909e50d7e1df832506bd186e28a8b1903da35da28ac1ed1ae113ce6b882e103da38621afcd7705c207b471242e5877e0b941af84a985be129e0f68d7486bf0b8416f8e2085cb10dc15b8011088a13a41df831d064a0b9417082d11c4a386470b823f061a0c3c0228e1d065a0ec4065837315de0d7a172c3bf086e0adc008844509d20c7419281ed1aee35c418782d1076235bc172823f1ae50b96065835f16020b921dfc31d064a0b8c6068c53189a0b8416882df18aa312c62884710a2a11a4339801100262c6c62780cb06e60efc274844506ba0c34342832d0cca0b021dfc51b0a723d3430d85cf0c421a6c30c86830b9a11c414e845d03720c74626832518a6122c25484d50c2a13a458c8c4f01960dcc66f84f3094e0b041ad8395033a05941df4515981a117462c8f4d0a7e187c30d86c10b9e3fe428a4b1b89fa2c661e0836c962f11942338e14953314bc54c4353805e0c8c22d8352962b11141b64a258b6628920bcc477017308440eb40b3816605e405c4a8d8b72193432786ef0d8a2a342a54b0f851603f42fa4b0b8312065c0a3469f8a1612ac2c143db81363f7a1dfc3db05e2106434f83be960f3d8c0aa8fc4960b078c0f3854a8f6b1ed47a74ad38a5e15a2516c2a314592ae642f898907222642542c43d086a124a535c4430876124a52bc23909021a1a518c52f04b928b620e8312809f00f455c8b1914ae2dac7a68eed0c3218d45168b71009e077459d8241150a03240e48042809f28b45b88ab914ae2dac7a6861908ba2c6424d802d007a06ec1478b271fee28c45ac82a109da077c0274a2d957200f41218a2c94630a3c7fb823b16b2032c54249f5916a264c1f5898c882306f403d85ca801b06ec4fa400395a629ac016800d14620bac001400d94d600345e7802d000610441708b6288232c8403d8461005a1044581832317992c0e7da82b0882310440168003081602b4272834e85cb0dcc7f7400d94d600b400181df03d22c1c5a4847709ca1562001c00303da0784518800d179e2c0c54f853f15ca2eec1728b62960713bc2768b3120622eb257fc52d0701132e14884cb0b592bee0b08afa95fb021418645858b8a146a023c5851f12011a329c6530a912bee0af802095f3086c47a4af59f160a5a2bcc5770af21132577cb0105852b5e22f8ad68f8700443e14aeb895a2db2574c409080626b2564cac9159d0bce01782f305f52b9e2e28ae38a5a158256ec5cd157a2dfa00cc01901f10bee204840505f50fbe202840307dd2b5e1598f07159f10142038acb89da0d621f7c58107dd2ab62038403024e0e5c5568ac98d061a4a561c6990cd10be6204840509320be255ec409080e2ba255bc699072d0bee03e82fa956300cc1578f07155b101420380cb06b5056602282c281033a54040820302b2172a037c06f1e190bfe24c82fe874b0e945444aa98b8e3c8a079c0a301e50cce0de8332954b0a3c29785ac954714cc1c34a9f88c23faa281c5030a0216b227dc47703b113e627d84f90b5914ae0518f208a5314ac294844c82e306ac0b84a9b8a3e0e442a54a9984f23dca54ac1ab00d605c60b880b6952316fc7eb43dd9d9218b41ee43b785b20eda546c59309bd2a26296838682b70c8c0ad4a8388fa16b253dc0a314f52a060e0821884c33e441304a7f83560a6253dc4bb09ba18b410740f3897e3e74079820e94e73a7c07440b183563db4058436789fa0d9a534c4bb0d791bfe25c86e0849f128c184417b8c9a192431d863d02f6093a079c67f0c650036006800281db170437f8294800b03cc00280ec94cb16fc814433185e212e42d984ad07c215bc26b86df0c8e19fc1df817d0661210e1368265108510be22a842e9373118c4dc48638b76218a445c1a5111520a62dc88288d4f00a412242318a6208c2343c5370d4d1206240868686ab10241aa415d8196057246cc28d1f4d0cee46c833a94bf248452f894a92430994137892094bf09a4486486990d207ac0f28d5a90d3) (ReplayFast.packedGroup 6 0xdb2182c5a70b3a15a2181c9b7137236642288d9685cb36a42a08dac858b162474240a585220294043819a850711f429682ce840f0ecc0178fb482f30f041fd41639b1614fc6c7411d823a03142d24091805e01ec04885e30bd23a543308201084e3ac2078c033064203c475841439d720bda06ac1ad0dcd033e2c18ef309b101b6085869c800b3d0400240638a6e1b92030c32301aa0c74704806d1c22018c62482e905b238347038471019e382c1b9814300c20b1c1608007065a0c241d881630d1a0d6a0b1c0d50646018c62482d91c0e01b4708847105d238340678e0b06e6018416081790c561432030c0d5064605e46e2816300c2013c594831d1c12081c042819b0022018c62480530cda18ac05f84a900ee042c0e9417982c6018419180d5009e2ca418e8e09040e02140cd801102f1081e06a832300c6312416c8e0700da384423882e91c1a033c7058373063a38240a1830d065a0b04336862b06860d041fa414381aa0c8c0318c4905d238340368e1105b2381c0678e0b06e611c421e8deb02860ec41038dc51ede081416986290cd61a2c163800706b5081e18e832301aa38240a183070606018c62482e91c1a01b470882d91c0e0c941728e0e82870c7419180d51c1210f4027806100c63124594816300a60d7c0cd81430616004410381791b89081e78b810b201d05e619180d5009e01840318c491652058c029806d1c22079470080bf026e01da0a1c0d5064637ac0318c4905b2381c1748e0d019e382c1b9806d1c2211c40a1416381aa0c8c0318c4905d238340368e1105b2381c0678e0b06e611c41928e0f063a38241e38087061637ac0a1c32d06820d0c0a182c0819f0c8c06a8061009e2ca41928e0f063a38241e0835f01b2033c58a8056819f0354191831d1c120c947078b29009e01841e0835f01b2018c624819b00a6033c187830900220d0c03b810d06d1033e19180d5009e01840318c4916520c7470483251c1e0f041af819b01b20a0c16c82e9087a1114251836f04720dfc78b85ad043202fc273822080c70c8c06a806300db035419183251c1e0c747048deb09ca01b405680cf02c60f04141835f043208820b1c0d506460b5c7038deb019e371423a806d015a13941758c49008a0b9c7068e0b06e60b1c0a1c66d0c560b4c1028220819f0c8c06a84e500f606f416b8e07053a0bac624804500460b9c7068061009e2ca41928e0f063a382406786290cd61a2c2e980c30286084c0b183b107820f14705830506e62b2a0b1c47709ca0b5c70382eb189201141738e0d02c61c0c34e801706160c3c1968445150a0b0c544837306de382a0b1cb29009e13940a1821304220bac624816301a638040f48d6c82c7066c0438057094e2a147738a30828711dc74b81d7002e017402c84a703360f1c02b8283150a2a942ae8a30819f01b405684e507e901b624d807b037a035419182d71c0e0a741758c49008a008c1738e0d164a0c94707831d1c1201b42ed85df1d2a173404085cb0bca0b4c061808f040a033c6e2850d08ee3a5c0a182c30472044c1b9853106ae382a067c3111d7e081c1048f9d06ea0dcc1aa867b02d2033a0a1c061064603540278b29064a383c18e8e0908ee034c279814303ad01b619180d509ca0b5c70382eb1892011401182e71c1a01840278b29064a383c18e8e0900da04ac7008d6d03be37140698163150a015c0cd805902f1058e06a832305d631241738e0d05ae381c022802300da04ac7008d6d03be37142ae8163049f3a5430c8f4c82c711dc19180d509ca2ca41928e0f063a382425484f31d2e129c5528337099d050e02c819b078e058a031ce1103da35b2030c2c5049e035419180631b8a015403080c11c0e31240a18e9507eb12a4110435787820dba162c61901aa0c8c1624305809e2ca470a8b171d3a3cb2031c32301aa018c70382d905ae0fd46244063838e093c19180d501820c947078421030e061415c806300e206d2172c30b07820c14705424f81aa0c8c1278c4905ca37141758e1103c235b2182c451001638540f282431c010b9606a83230182013c59483251c1e0c7470482e50442075c1a084e7087a3c4c1e2830885cb035419184a91d2a1864162cf4d1ad9093e19180d501820c947078421063a3824127834f065a0cd47038045058a004400982e5044212a4314866b06ae0b0c708837105ce38341b98e0b078240d411f42e581aa0194172803a858b0354191830505890fd60f38e10860b077c6b642c581aa0c8c18e8e0901820c947078421049e0d3c19a8e07008a0cb46e2830503a60764254846d0c5219ac162430581aa0c8c18e8e0901820c947078421049e0d3c19a8e071b8a01140c283f50442070406a8323063a382419a8e07008a0a7419b832d00460a9c0278b29095237ac31481bd00f619ac2e98fab0586030c708802105ce0c1470683731c160dbc21b85030a023cb42ae825c87eb0354191831d1c1203041928e0f08420d3c19a8e07065a0dc4161866d044218ac254424f80ca0c8c06a804f16520c94707831d1c121394271834109ce38440a18e0705aa079c6e28f350e0614dc75285ad0782093a0a1c0d50646139470881e7064603541928e0f09ca3844228831d1c1211c403282b905da134421085150d8e122c0f785391c020fd40a183c11451145674a85cd0a1a))) (q (ReplayFast.packedGroup 6 0x1d7439384031eb6170c1f5804b0ae212ec1c7864901aa18ac5838289093612ac27584308e9702dc1028221039210ec221874b09260d2c3c1875b0eaa1d847be873c8e9702dc102874b04411e0e0e181c104ee17923c0c0b7040a1c761a482208e371c74390871b071a106a3b1c0b7064a0c740668f9d0f1d1d4620d87b90f76220c3a6c4891519100605b808d08011d2e0e084d88e87087c53584d8890b070c0e08259002a006c03b89cb0876179424247378386070413a82588e5b26544d48c0a8c0b069c3024491892214b41d08a04832732e40f08cd2832306440c9461b87c2186a38fc5b70b0d0aa625d82a885e70c5c179470f8e1e26aa037c10900dd029e1518205016e029a2ecc28b0bb11c3e0f489c08d97067445b46bd8b6e04ca347ce1300c2331a2f6c2630386070413382730eaa17943bc4549872203fc7db454184b21caa280c76302aa1cfa262c1c30382018c39f8747098a0e3c1c6872515321d320d1c1a31ddd13d639f83eb0ee510e62b8876287b716dc53f83b90e1d082610486bc8267070c0e08299052a3d6c0d3826302661cda199c4071f8103560d08f8c816f0f6c05b80d50ee504ce13282590eb5035614383db0ea2140405b878f0812086c38e809b035608743dc85c11ec21944324864f0be219fc3628332816f1d4410d80b70ea214040e1801b0382005406a80770872272c13185910e261dac39581ad00d634142f68603026603f407f875500c61dba21cc0b70871035605b80d50873120c272841b016e1d4428087130ed615043bb40d581aa0eb405b81c109ea272c13185910e2606b43a885010ed61d0c3bb85bf152212e421c86b50cf23d6227ac0b70ea214040e0806505d221a42c887130ed606b421c87430b7e1dda06ac0d508761216221868e81ab02dc3a88501038212144e582630b221c4c3b587790b76035435a86c51e8e08743bb44b78912137a242c0b707b61d4428081c100ca0ba443485910e261dac3bc81ad0e8620a421c41238896070c21d84470382110c031848504ea09dc091448583860704031844b0876111c22182590bca048a1d2c10d074902de3b687430f4a1d442808f5b0c9e1b142e1838b016e025454085a7096a167426f8483090a026c244871f0f251216241859d0b4e0e2c244871f0e4102de3a187a50e323d6c32786c50ca219fc2f8864d0dde19247c285c3035e0a1c20187510a0210ec0e084431ef202dc36383330e5a12142498793132a09bc24484e109b6164c25b82d30a923a5436586f0890b01947ad864f0d8a170c1c587510382121425a8219030e065413d814c890b137c0e0848304f6270a199c0b70386070425c80931f9a3da47b384df053a120c228848503ce26546a8833309e213d435e4743843a1d423a0c09b02e11cd66e98e4303c23632398c1a704da138238fd00b0ac11c5e0d588608e0f09bc380c48909c10f6e3a8878106920f6a37fc1c10dcf14344f98be28dcb32e465381df17d10f6e1a5850107b51b8e25c8ef487b70f6c38f87910eee1d2c04d808d1ef216dc3df43db87b61c5c391870f0e2612e42568f7687b70f6c3a1874f0e7e12b4366c1ab0dfd0f6e046819f0d9a12e404d83db144a1dea366c7951f061daa363c26d1529140605484cd15010bc617885008d730fa47c2412d834a01ac096468f89ca124a300c19d0c023c92264c4c90431105e0ce8fd907d6190c39a85750252105a346c4cd10111a2e0d7867b8972138233cc1e703da356a335c5a70b3a1582315c5b720260a52307c7870f0a1d043b483eb0199003623a800c8ab7068c0d0819f0fdd146e0d0819f0e2513ce098829289c3170480b44d9817e272a267c5c509c111262f7864f0525044e11e81128873026c307425f8a5e097a20bc5b5082d108e2ad8cf71caa0c7467242a388460a8c3c1442387fe133a153c1a710c10a96137804a85470a9415182a7145a176a1c1c4bf15d90cc62e38422854b0cc415287828553170426f42a585460a9415484390706112418e84d919b510e615282a9087219ac18b8cfb06e633aa26cc37319ad112615182a5054e0aa4315438386460c541c1443985460a941548e5906e639221c1c2a5054e0aa4673837319d90cc63c184f30f320e2c26c87ad054a0e2c38085a7054e0aa41c18195067a06342d183d709b2112421c879d0f1a1ea43d8851b05e20cc4256853f1cf913ce3cc8349071613cc398867907261e8a33cc38b09b21eb2335c2a5054e0aa473883731cd918ae72583731c8d1276016849c82df05bc53f461b85e23a9a101c07d093e080a279c2a5055213ca30bcf8f1fb1064e0c985ac8c273a6c28845e58a5e096a2f0c1b9005a01f47cb45df8372117424c86131d65176e43585db1c9a0c7466e45db862a0c8c67745899d720aca258c45b09621b3415845838b4616642b2456b821609e479b4553834e09b443045418b7e2a4425c88848a6f16e404d84b909123c7228cc25703b114561c78e768a1b27c40f68a068a033da433c86b889e704341c144e3811a3d5a26cc52d0e010e8e08683a30705133e15182a706261e0a254c0a91d31129e24883a115cd11f62568a32884f15ac34743fb9d263e3c0ba43f58aa617221bfcbd1064629ba1b7c3eb03463bc21b4c8d112c2274402589d886af1464235435590ae25a44b9431190fa0e444e2430989fa) (q (ReplayFast.packedGroup 6 0xe3c32241c381960d720e0c52d0ac906de1c886e880bf067c1f684e2808f011c0a3405b80be016a0c5c48f091a010a0bfc08d1d8905ee1f38eee82df09d47d741338002001c077412d87ce11f2087c4791505041e151857882030a8c57d40e7854614a2072c2a3117103561518ce2813f0a8c261408f8546043a023c2a3020d0086151802080870a8c226401b81fe170c28a4015802a090c00d824b002a098c02381c30382010c13e82410236023c6b18dc9198637a45898dc11a5600c47a680c908ba126c30c86210c3a3a542fd86271e7203a4113828102d6027c3bc862b0f81027e05b81b70a42027c385877b0c2a16c425e86f8813f02dc14685bd052a18ac3248a69095d023e00d824b002a010c13e811b04c6011c05b81b70382023c3b687ab0f5e1d9438687450b7a0a54290850b0a1215c4326864902f618ec76a863d01920944749817f020207ec0fe820f097a18442fd85d30b4a00ac651408f802a010c1208263008e07046948d0d1932348c7a686190c3a3a543138f39141a1db43d587450b7a1ccc14a404380360054023804304c609ec3b687450e5e02dc0d082930c923b54295864d0c7618f43288609036e03f407280e7049a09443d7878b0eca1c342c98e9304fe08b410781fb0e32027c1a385cb0f42178c35c822b090d010e29c801b002a098c02381c3036e0704120827b1a5234ac6868d251932348c7a6845909de00b4104807b0c32187c30e8e950d82189c79c850f141a08942bf80430e161cac39f85cb01fa01a430040438036005413182950c9a194430186091e5e1c9404780fd0259006e00d8015008e010a03bc4ef153d010e29c81c303821e0c1208243026605bc0e58d511a1a010c6b1401b802a011c03b801b048609040b74077808e005412182410265006e00a826300361de403b888305261ef40d5821f0e4101de00a877904c6011c05b82050ca2192433f8ed50a561e4c1a1833f00ee0882021c0c909de1164309804280371d6400a8263008e070c0e0806300360904121813302de1e0406a860f064a0234262874882df070c0e08ca3196e32640918cc28267070c0e08d611b8e34a46f4812381920cbc2778a4680ef0d043b1807681ab1c6c3894077816e1c543b4877d097e08b200fc31d0646375a00dc1c1043e29ac05f86ff139e0d2c1a1821f002a098c02380b71052006c09986510c9219fc76a87630a561df200dc047016e1ddc3b5852b0c5a3d1a00ac1c101aa1d0c06a80470382007c6a9818b002a09cc13781c3038215043aa40158036070400a875f0e421cdc03b873900d6302200fc047038203540b781230316374c22e8cb9016e08147a6861d0c4e08840e08dbb003e111c2688eaf063a373c1a0830c831709a4132877882df03540e087428247121406a875f008e07043aa826f1972072c6e940d5838607042f280d5024605bc3aa826d03161cf41a58f7d0eb505be05b82050eaa0884136818b02de1c9a0e5c45d005a3d34310861d0ec21cf43aa87530bce189c1dc86490c7a3a4c0e580ad043e08ac256875c839702dc102871103960882091c0d50382070c2f28047016e08146a98dbb1972374c22e8123015a3d3430e873d0442189c0e5c08d09a23aba091c1c11972354c6e987110412072a06ac047038203540918d531b7632e46e9802d041208ac1918dcb05c60b844e542098bce18847a641cb8382354c016801f088e3f3c6e783430619048e06a82650e261dec0e084d90e7e02dc10f87770976120c1a584f514ca1dca06ac0470386070406a81cb0412353c6a88d6105120bac17182d91abe35540918d568513070405680b7040a3f944e5420981aa072c02381c103d208244e58a1d143e0b841d98c24841307ac0e5804703820bac6f282e3143e0ecc6ec41cb808e070465181e903d62f941758cbe81ab011c0e181c11b8636ec65c8dd301aa0bac16c82e31ba237346e5812388e20a741d986571d2a0af41138f3881ab011c0e08dd31b76126c65c8d53005a02dc04c8c23139607b41708dcb0646125425885b307b9011e06a834d016e0724023818b024602dc14681c303821d843b3874f0e46222c3bd806302aa026414987b7066619420c5c7610e6e1cea023c0d5016e072410f8047024605bc393872b0f0609bc39c416f89a206dc39b83490e121cf43a987110a461d6a091c26d0bd9011e06a821f016e072402387830eaa1cf438883db0ca217c42008756808f035410f80b703920a340e181c1008e048c3aa873f0e261404395877900c6146c04c806b0ede101c2a44123816e072406a821f008e16dc09187390e420264363412381aa087c05b83db0c9a1bbc32481c9008e16dc0e181c10246018c0c5872502de1d1a0c5c5b7039618f405b828d089610ec223844303161ca4203851f0ae2082474941cb8b6e1e5c0b7c0ff0722147c1444123816e07243ac404782361cdc1a487550e7a1d4c388875f0eb61af42db855b0ae205541f58649008e05bc413863d00561bf47ec40d5816e07240e5820504421d2c13180d502461cdc3aa873d0eba1d7c0d084bb0e01048e05b81cb03920354131827d0696048a144cb050d21048e0e081c300c602dc14681230ea21ddc3bd873f0e561de43b78773097616e421c84070a3e3b8436540d584c602dc0db853906961e0c13d875b0e121d543b0873d0ea6) (ReplayFast.packedGroup 6 0x2584468808d157d05c60b887e912ca214449788a5011a12b42d9888b0c1505c609885c110c205c432588110fc61b0c45944418d921424116873f1ec61ae4388865102fe202a21ccf0f087e111421c8f170882171c25443118a72005403283110b8e0d5c2228f0f093a1db425084ad124e2584302887c894322044b2860113910c4603283ff00361cfc3888cfc84c3201c3e38391101d08de11b8489062108de4eb89b10942203a053c3030eae1d6c30c863514960784527853d1c21023e110827d0e721ca400a80371e5608dc04780a704c11db64c4885f0c022502091ce871a8a36ac0918e22893b3a1c6d58d01093a39fa3b5c9c710fe18044b143698a0612241b447698dfa1d9e49288fb068e26b23b2c1010dd10e861d082388ec725744b1839110a11d861d08a888ebf10f478b84c88ebb261c4bf839110b91d6e6ed8dbd1dda32ea3acc9d51db2272239fc89d0e7e229430288248eaf14d4759475584321334417473d87fe27d439e45a184c6097c13345318b5616842b040db8b4e14c206bc0d701b51d4e2d585a10ad1110e2e38ad2847f08fc2228b18879b0f34221475188760c3a3a7cd050be63f322ebc86713320e444d244a38fee263c4a0897d094317043a0443b8942128a10bc43b0bae085a3a5c40d0a351d26478838f11e51d1e427838f12a116663958cfc8a6b00d42cc435786ae14d22c6c58d1f191d161368265108d1d0e2e3834e8c2300bc3084599805a00c464e43878b4616642b04111870e0e040888b1a801b126c00647218912012a199c43f0665099e390891104ce2142254c4a9069d1cfe46788cb071e209239ece5b05ea369a025c8bd1292267c02589a68e271224389473b932212244c741b790fa275c4b081b713891ce60098f1a8bef12243fe401b928226344c4801b10bd04be09785f6836f09c40db471187d21c42223c033088d056e017815a803b0f0421a830f003a10dc1b6440b838e102a067c5b3019d17860148b02853f0a7c2f0400b88a6002a040c1bd01011cce2dc8f468d3f16e434f472f91c60724486472b8dfa1c44467472980223ad2393c0ab0335076e0ed891104d2258a391cec10e450e0e4bb89750b620e0a28fc94d07d622821c1c79b10aa259c47489751262255445589770a3e03fc14683828e4b09bc13688728ba7174c136827312e916ee2dd897a81b7036c0cd4723909a099441f472184da0994420471b871a263238cc8af04d2226a38acc5b064631a2389c9a10b22252a322c64510b51c461f689d48e1b16dc57a43838ae20e0a385ccad063a367a384ce811b4e07b464240a1863a0282380c1a910991bfe37f8bef062a2fe237fc323062e31fa37ec4131f8e27d2221c0d908851be61f389648dd3021c18541d780ba075a1c1c155070519e650c86791bc2077c6d44385870a3aba07ac0f701ea0082368c03d0dd2078c0ee89fe8c7318e436846e9807a283c0ef8ab48d973b7c62d46c79b0e38ec0f68c628d7b10cc15b4691838e0754205c03d0815177e14f85de8cfb10cc55341fd83fa018a32acdcb03ce316a044c18d0112023a242c1010909191613389168c5b319471f81ed1b11181607e860481f3250c4a340d181a203e2309c1c90a5518460198c968a07140c4b1460f9b9635fc0f08e328c0707940f58d548327064c653460181fe18122f6cdbd03c237da152c993128222d44c882a5131917964ee8c148bc709cc13688ae801b0a7400645d3911e21522d6c2430ac116766d481ef182d046629681188af326fc7ce89088acb263406689408a9320dc43b890688c7117c23188d71b7115062d3859d0ac914c62d185308a6b039c2b04531894a138a167c003059d14a602e81d2845b08b44c6452384ea3dea28dc40b03b1146612b83dc8a2b06d413e82550335143e02284711d95142e4bb885b071e25aa284c85112ba0e3c4af450391a6274c02589da858b3f241624501887213e606c8f0e89eb274c45f89da89c714d429880428947128c1ee4145830e0654239814489b311fc28c44cb867a0d3a262c141026e066a261ccf1045503860c7819501c10f5608083d4897f11742308d4c897b2b0c1ca44b18d320e5209ac087010a04d2257c8e912aa290448943cd879a0642050c07d0141121e6538d8902d6344a242c087061d11f633e8fc288f30a3c085819a88e703d407b80a6889f029c10c405d80ba01640cd41c389da070a226c4631e75112e22f8f42888f195477d8244824b0c3418584a307a9016e02d81250256049c6894125981e04a45fe405b824a305a001c00300b5043e001810e814b000c05244438006113a21dc003099510e600185028863000c27c440d80062a9209ac0030269036600180d880a7000c02942178006085a205c0031e251006001847287bf000c74e40d1800603421eec0030b59066e001819a87b7039c2b2435d8b8e0e745714347839203ca050cf4d005a3fc2001c0a12066000a199c43709250a8e22f8f3a852b13b415e42898a7e2512078c16b01e10016019800485033aa40198efe83b709bc0ed427f91960e34469422580e20082050c0a108161034112898c845b3b6c4c4422587be22d210fc1270df90286050821f14ea0c6c5d2421f864a0c6453040a18142087c5b7832514b5087e18f832114e908261f380cc83fb120411c41fb839621cc1c6886e8397))))) (q (q (q (ReplayFast.packedGroup 6 0x20a41c1808f0c9a194432786ef0cfe1b141aa831109121e3a188c06f069a0c443d582ef0e661ee21aac06f069a2c443de804a86230c4418d83251cf10c4667983191a0d06c61f088931199053628f88230b3e13d209fc06f075d042e037834d06a9039601e8a3d03be2b7a037c0bf036201bc0cb813f00eb05341208b0a80df02fc03a834b06860da4170813f03620534085806f09f6120c09f81b10436052c07b814d02160ffc00a8a1d01ca0bbc395834d0e5e0c44340878c86d301d409f806f03620534085836880eb01d417080bf027e0e341208f02871b06c405e819b021209d41b4c21b03a60d2c13fc3ff0e56278a03ac343069601d409f81b1043609d413d826304823f6c01d827f002a0bbc3be427f8d721d9c3bd8591019a09fc1c683e913110a9637f87a8827f0b7c09f83ad075201d41c5834d05ce0ffc1e787a509ea09bc3028721096104fe16f824307920b9c1a6813f04c60eb41d4838b023608d41b487b705490f261d483fe866f1c6c6ca430f866e0646043830f03210bfe1e483f680fb01f417f446386d609220a7c463029d1efe60281ed1a3d18b66468db103da3a22227c08706190f3e227862c861f0f3c18747b78f7e1f2228cc2130a311a0676f81e903c61a02397c7b71f0a24fc39780f311c51f360ee8dd88dd30f1c374473d8e7a0c7472847b79176267c4a387b711e51f266708c9f1a120a8c66445d188be17423e0c7bf19c2341c18f8d028f7f1efc73283211d111efe19283231cc1036e06d852288a7114c6da84591b6d114e22b845308a236e23dec9a10e66260a3ddcd031b5e3a240508e74868f2554489834711d11ee67ce89048f6f12ec48546bf89a61afa3c0c78110291ec61e5830a8f5f278c3738325139d1eb66dc8d7b0546347a3d5c9b5153621c23d4cc7118da0c745f547a58a3e257a1e9c12507a51e8e2f281ed03c230a23d0c8af11560e34453479f9a062fd40f68cae826304c441045178806101c20489b4808f01c4023447387d60fa43ff43e78fa21f341f387d6830f145c0c54149830e065423981488ad3171c1d385688e2b210c51b444f8e2a322c0f58c1881c30864070844e8f3b0bac0a54533874e3d72165c53305951a962e386a4858b098c162479981363e92167ceab075d097658582ce8113022412e42cf9e060bb47ed82ce844b01cc1124797869e0cf616b833c8d73234c4b189d30d72264237dc1ad0df5135e2dc84d689c709bc13487da87030b8c27142cb85960e023cac19f011a3aea3c9c79f11411e463c9879111611e4e1f183ed12e11e461f088a88f1706cc1d4814689970b4416f8238879b0b44265437d91da3e744ad437b86fa0dec1e645498a921e443c588388f23152443b88788f1f236c1f689ea8f1b31bc5728c188f170e341c988348e371e2c73046f993221c6c4c4451f8df2147a3c5c1ed18dd1c9e02e82550e4d080e30c8e9504051e1e64981df1bcd1e160f681e1186906de19f81b68f07225c1f5882c8f030fac40e477d81ca051a365c0570d951dee4738911068e253a3bcc1df18751b3646888a50f9e1b344604777951a0a9a3b9c4bb12011dbe24484da8edb23a453d89548ed71224764472b8e5627d206ec0dd14a11da660f8db703ce358a3afc08d01651d6e25c8a248e8b02fc110473f84f6006a0f7cbe303de32c239ec317064639e2394c815011a2372392c26f10591676392895904e6167238ccef918e20c945f5471583d207bc6d74711875a052a37ec71904de099444f4145828a0862352c52d0d491b9621e8bd68d970ce40cd46c7941e079c5a546018936180234ec32318dd19ae38a8be88c8b126c66c4089832a0222302c6050c8a0c841918e408c8b335418f8cd08c172224448838d112d181671a8e31064a3332300c45d12523aca2d6c7c910a209cc4b1459d8e4a213a2ccc7450c89075e20581d68a6f043411c8aa303b1142625c812c899b13341a744f3830e3c12267c4cf17d1138e7a8814a899f334c0f68ca68963362c17a8e328953361c17a8e2e879b0f340cd40a9899a02a2253c6c7046f16740f58236815302a410c42338466288c0f781e3197d128e03587f88033003c00c44a189c6096a22ac45508b6390a1d0c465092504561d081148467334c5f481e71971035e06b8232893b01ac0d285368883197429f84b0887327b41c889e086af390c63481ed1b190c4636583230dc908de0f48c86836f3cd417641239406363a08ace830d3a2a22053cebf1aa5025652b81d30902075408a8aa2811f218414b882913d1006e121801b051e09f405f85ab0522088417484ce8037006c04a833f0692090c05f8221040a0ba416c827d0472092c17182eb04c6019404784a3046a048c3b184f3046e193431281f703f2071c57280a68247048c3b584a10b6212b40db409580360ba416c827d0472144c17183ff0129023e05f808e80370ba4175801b0a5a0c442e385ac862302fc00d82630486129c0b886fd019a15944b28961031f21144524171931a2754405895f13a23e0c46740958b321cf200dc27705d20b8c00a82eb04c60194121866b070e02541a0834909ce08741ff8357094a0bbc3b38769003603342848cfc812b0bac05f82e9070e19ac16c82e30e721ca400a806504420c4421c8441067e171c25183570ebe129404a818f024a0f640b8880d13b2) (ReplayFast.packedGroup 6 0xa3c14886d1013a032c268822100de09f411a853901ca3ab457284ef155d032e01e80cb03be2aac1c28ad8819728241c28a38813b02b477e403f9fce090c3684025853613bc01280c9037e111c151844b128a032c09081270cae16c431a803f0a7a08bc0aa811c80ff116427780250196112c4a2857f0afa195c33086590bfa01fa025c06f00960a3c13e407f888e0a8c0ce8635045e055429e84ef019206fc019829b0dee0274142849b0c2a00fc08e846f0bb100fe01f807f0b950276290828b01fa03240df803305361904321863f0c761bbc0c08597076a09ac04e846f09a6125c10584c0825f00ac012803317d5047658786f304d503be43e886d10a21a2c43d40e98bee1fea06fc4ef0511032e2e88244818b095429440af8976083a040c5b9096d01e613b825e808310fc11881d8804f01ec22d829b093605a40b28023092a336415885e10b66195c0578e9505a612ec26f86df03020314020841080130024658401d803a0adc0088013047d00260638009193e0b44674845d05c6009c0228bf6804f0b4467482df19fe020417782e31ea22fdc21a80271d66186474a85cd05863afc163832d08560c34662807901e60802040c37106e633e478884371ea1002600482df19fd0026018845d001219b43118eb28013117406382d119d20b8c5fb8045024e00c4040800905860dc41b98cf906d6332406480ef0bf2187c759400985a233a423a803105de0cb415d80f31f2a33141688ce908ea32fc216846d08563a543418201001201e4186830b086a11141d882b706c2003c0098cf903b2132c7874081824e0114018829d08ba29b45388f9f058e0dc41b9837519f233141b5849b1992032475985dd0c32188404d80810bf63e940cf80e8818f057418a831d19c213b4097845d0932031c64f82e317ee07a41208cd2818f29bc16f8cff018e342433982e3001e004c1688bf719d207a42868cd301be032c67c40df88d213f4114830909960f0c28d841f0b0a15542e440c794da29c4197813f0c32188467c86630bf61a6c08e82e317ee049c37b81330012031c0648cc906d6037c1b883b106020e5c2ee81ad0f3113b60ae8319063a340a097c15d063a32c2065c0cb004a049c1b9812f01dd05766d0815d19e61cf471c82e303d231f20aec24119e61cf46d0845d1a860b8c63e802b05a239ac14e80451bf201ec11a8da10372350c70c80c91f2d04fe30f86c10c4200c4276815d07ed02e62d5813e80b3016405c436985560da2043c0870f6114460d784130f3601bc37d44ff851e1c9a047ce8d011d02263bf808887030b7c1c044fb8b4216b2146c6af1daa1aec14685f5041e03ec7d144bf833a067c0d087c488cf1f346cb44579e160c1425241159a42115c08a8d4a88af348422b81ed03d6301c69d846709f6006a233c4671a7e12fc6a6845b19420c8c75886571d2a13fa08ac2eb022a301a25fc4671a7e00d4690411583be07a469581151a75119e17084670a210e16191845b0709119e25f8d4a88af119c22b8c07097f07b4690445785c6348469f82eb1a9612fc268803508ae353428b8a7c897f34fc6a683231941119e2728d4a822b12fc6a684e51a5e328403d8d2108ba0bac60381150442119c0568d3f0646178225fcd2f1a9a08141758c071a42328425f82d30c520b8432f8d3f06460ac208ac48108ee0754249855f022a09e46a3822106960b8469f8ca1064608b228bc49b1a5d14461718c0689ff08141698d2e89433cb454284a089f701bc11044d98c06183a258c7791b7911fe24d8eb71d5d035e0ec843f01ad10360ce87888817102c13682731265102e425826f109104662d385a30b36003c009811882db168c2cd840b02d90fde276851086f33c2c182874a85ef0bdc6e48d7d03be07841fb8c58827b00dc09e885285ef38b41bc8c5905ee332a1bcc37907ef0bac71542f786f238ac03082f686f335f41bc8e2d07ee37bc1028ccb1afa00b46be845705a60184314865f1d6212c21fbc3f71c5635f420681eb1c09103620683f71c5635f400d8378881b35f41fb8e2b08ae01bc0f68c591ede3f8423f840d1a6638b4110803109a237bc665849b00c229f4258c2e31c29103609d8f7a87ef332c7b88c5905ee018471642f7896235f471683f70c52197c17b840c89633f946be8e2d08ba12c403d8dee896302b42f0840c87ef08141fb440d85c238521fbc2d31bdd0f8602e84fa86df15c41b743c9897212ec47b416382c6151c2a18db6852b0a8414a4119881a04621d7c4ad0edd09c61388776871b240432885f10cfe16a405a438989763b240518ece84b71dfc12d84ff00850e0e71882f51b110da629a861086ab185c1dc4337866e251c0d38864866f06bc380431f99fa0c7c3768e5e863f0c8418f8d0081b3036458d405180a202aa0e5c7910f2505b612b81d4829b067c046816c827f017426c41179d0614a40c68a8881bb0c5c6ed404b84c601bc1a680ad046a09f410d81cb069604fc0fe811707160b541ff872b07120cdc31680bd0182066c3cf80dd06461eec389804a827f0d0c1a581cb0436098c09f82ed090205341ff89e2827f0d2c09f4311854a07b421341cb843601bc13e826306960d0c16f84cb07fe01bc1a6814d0c5a1c244f1879f1622152435081c7063a12b40798875039626fa0a6c51700de1e6c1a684f5029a)) (q (ReplayFast.packedGroup 6 0xcfc4be428987fe0564144834d0682102420188c513060234400428985120d0c574428982f216542038403069e0a6c4cb88bb133e0a2416482b505760a4454542bb82b216540b58b8305230a4448542b582f20564550816b17950a9e0a18159062e0c845cd429b82860564191832117950a460ac8143005e0dea0a1c15902860a44543840905360cfc1a5834912fa102415388c716da12b446442a7881202344018aeb10090a6e204840305360a9c462429b88060a6c45d82a782d60ffc5b0429b8682100c14d88db16da12b446f429b86820d0c201808d10262bac40b429182860b84171829113f62a740f68a7885230a4416f82d105362b041478acc85370b7c17082d103da2e1c1478bbc85230b8400082e3146a28040f582431421050e14d829102860a4400084e5157607a40ef8b3d15e611dc2ac429b85222d9c1728b671576078457981eb20222cf2148cf4b000105e6123800082b300040ac8247148505660bc8a5902b227e416c8a5d05d629c4122c2a7084905660bc8a59080e100c0ac8a5d05aa299c09383970d3219741bb82d714e105660bc8a5902b20a3c2e68a670cae1094122417985c60b4416f89f914ba0a3c533400182f200044fc8291149100061718000852305e400082e103da29c2147c4070806049c1df815882870bac50b400182f2050c52c8001148600cc1478a67052229c414d82eb13f10a6e20384030d4e049c34a428f82f200cc0a182d514ba0aec122c2e714e104f614d866f056900060bc8a490002298c122813d14cd09160bc824513f207a41208a52848b05e40a1803505220bac538400182f2050c1a88000827b05e41208a53027a07a44fc417982f20e145b6802f06c22e341228bc105ce0de45e9424582860a441228bd30cae0bac2e6837282f3050c2048407080605e416882e105be0b8c17882f3051e14fc1ca86930d2e173433186a9157a0bf417c82c6851f10242038b87146a011416186690cce1aac33882fd051e0be619283ee85e7102420382f30cd20c2c17c8b868617101c201853f157a0e545648b7a85e7101c20186890d322b3c1ca853f175d0bc61bf8bbc858f2ddc00e8b82851f0a3c5e381ed15a10a3e00e8b9f03da2b1a0bcc14308b2102420382c705d60b5c0bc8a1716a60114161866d0c46008c7598aba82f30b1c16b814308b21014201802f06160c8c14782f30cba1aac0bc8b7706d20fbc19f8b83078226720bcc02f051e196c31386570b9a050c22c82f306460c2c16382eb0812101c1608159085628843788a2f06d20cfc0bc42c7828611642048405080e100c1638b67005e0c2c1b08323051e0bcc5c386570cb62e7c2e68627058210ac3788bc707820dd41b442c782860b1c0178361051e0de41488add0cad0b1e0a1840708060b1c50b82d905d22d4c1788b5c870b0b841718bd3147607b456d437f945607b4566437b854e0a3a1bcc3610616050c017837905762e321bcc45f05e600bc191828f0cae19742e686ab157a2ddc1bc83ef17050de62028403078210744ce4375867e26721b9c15914750da6204897c86c30c2c0a1845f05e600bc204840505ae0b5412283690cba2f4c5cf86ab06460fbc19a8361178d0da60a1845f05e600bc2048405048a0a4432e8bc1172e1aac19183ef066a2ee41b0c3c113010c2e0a1802f15ae2ecc14786570b9a0c2c5bd82d705aa2ebc1488ba886172af40ac8301975e0bac51340018812101c5318ad7159e0004014868513f2199416c82c314b90be6161804514690bc629f84bd15790b9650b82c783da2aea148c40708060a4215dc245054f3ae455e42918882091209fc461027d07061ce85c70381050e5ee814315c10a3e22d8ffc82870a3c1488b7314ee0c8c1538b9102860562153c28f03da0b5c5ec41598812101c0ac429b862a0be2148c29105c22f62148c1ed051f28fc53b82e306a62dca144c409127e100c19f8946850b0a742a2426b9afe0c8c6c64047801e005c023425f806229cc75941938326097a12ec33f05ae0b6412e417b843605ec1a588fa82f709ac1a6821b00de20cc13688fd054e19442ba81a711fe05ec477428180ba065a135c21b11cd097e30784d908cd095613581dd03d637920c9c19304aa097c191826b9b6a07946b0425f9962079465141938e6a0c8c0c9425583ba07ac65f83231bc9031664c8c9703c2327a01ec03d018908fe01e84c481af00f406b40d1807a034209ac03d026908c601e8378845f00f41f04117807a045a06cc03d01b1083e01e8518841700f41bd4201807a1b2a0ebc03d03ad06fe01e8750835b00f427c419d807a10ea0cdc03d0a29065e01e851a80bb00f402e4003807a000a087c03d021d062601e8430830300f42934053807a014a0b2c03d07bd057601e83dc826700f40cd4131842611ea090c03d0a0104760d584b901360e3438b40e58646032414040cb928225942568960813b0f8c178407582c60b946c3403f898e133201ec03f05be0b8c0cb818900ea00fc16f82e105c600f404e8753161a1b1a04ec03f05be0b84147827d048614c2027c4bf111604c201fc04f013a00fc56a837f05e9027602789f7005e027405f8a1509a2286c56c8aab0646191204ec09d007a07844ff409d807e02740f3803c813b00f40ef8ad4807f00fc27282410da20a443a2403f807e3f9c027836913ee) (q (ReplayFast.packedGroup 6 0x12e47688f6880270b9c00982e10cd5004e23281730156004c24981cd0aae0b2a0e6cf4b0296004c55c82c882e7316c17a8c0e816313c42ea405f868a02c44e2836913ae09a44ec88d112c20ee4326863b052e20343248fd5039a3ef432586c30c7a194430483730b621e9c49c857100be3a4c38f8227107a0bea058c8d113b202c44e883eb06c102c615c887d06d2275c4ec85b111a20a5c40681b3073e25841b983b90ca21824058808d012502c6599817302fa038c05880651fb50ae614b82b8868b0da44eb89d90b6223444b08373068a209c49c434593b20dcc468896106d2275c13785b1052e20340cf808d12720ee432586c30c9218f432886090ae20d541a28e931e4a161c41e853d0c723aba1b9c8d107da024a1b4c09306d2274446883e906c10da614b880d11a2067c1b48aa9067e0f644d780930136023405a85eb0c0e0a5c40688d1033e3d5c49c4369852e21f415cc2b912c10d867c28960852f0a5c4b088d101260d2c36789d0852f0a5c4b042b991a2024c406808d05710d4e0358d04857309b440681ab0892203403580b2852f2344136826f04ca21f44eb89271e6624e4111835513b10a46272848312c20a443f4817b82f612ec03788510696257c0d487a513350a46272829709ca120c1484297867e253c04d89610972024c4b280cb0b661e54452429192be258406587a50f69024e049885f128209b41ba8297128202b438e809310be01ac0d3821d131e154c32885f11a0a0a4214bc34b0fed024e4a0806f0fee024c1a982970692263c39d901905210a5e049835306e9024e1b9809304f20dd2049c91b06e601bc3fb81ab132616dc14b864d0ca218ec33f836106920cfc4c7897d2032024c3a081e705720da21b0c99306c226321bac72b0ac90dce132891b0a5e148c49b822313260d5445a43699faa0e944c443619efa22d21afc1b3073e3f6a06cc21108f203621adc72510410d6613789d286a709bc4c842a7901e09bc3f442298452118a06bcdb901ae0bac74540d781ae07ac72240d785d63a2c06b8de903c236e206bcdb920220b8c734801b0236035c15382f686a311744e64125912604920f7c1ef03d607a45fb40098012341a1a2c5710c550ce61f6817e86630e9413d83b6861f1e1c3b4430b84de122438382970b26194a06acf0109e60352180ccb71992078465242fd8e322fd434e8c8c858b36940f68c80808f005402341d79f920b1416440bb803a30aa05cc0b903ad014605d8050807b063401e4191833a0642160c5c105810bee0de847e842f29ac25040db8e6e036a0acc4d502b1075e10b81d684ab095439a4253833a0c3a105c20b024108b6037827c8363163437041418b6a230a092c1b111a9046645a825313250446131814081cf16e43b540ab86920b84171801305be272c25386f9043a0252009c2e105be159c23482b7002204443528013002a15a4073833f01560cc40c1812508ad02ae17082df0ace3d2c088833f08d20adc008842105c6052c2b48119001e0d2c00a80e708ae1ba409980ab0422272a088c22d05f6124408842fb85c208b416f82e305f3086c144422d85c20b7c2b38f4b05c6052c11684a682230b8416f82e30ace3d2c0a5830505a2129c116852d0ec206541e681110e560f3a179c2991ec20b02129c3e5131505063d987230a5e14ca014c5c50e85008e01483d11822008c6544135826a03d206bc25300e205040e9821101ad0bc626d85f30ebd0b96288855b115501b60368f3685ab171c11842c98592318c17182d485930b2471d82e105ab1c1425442c98906019425342c78f8e21f4428901910d90b062de85b713dd003627780c900190aee4dd852b12090ad60638e88855f2fec0f68d088537138c14d42a7889a045214dc7f304ca1f7a01ac29b1a6a00d4689429b85c234dc1718c0303da344a01acc9b06a634e2003c54d033a001a014c02f005200d45f1428f8b8616d42dd4279875609e42b582eb08850a3657f84fd0db50a2604a89ca837f057408381be8507218c2a542458e1636aa0c4c3e708e61bac40b40518672014206ac1b308f1027e00a809e802719cc00982288007000c1414025840a02dc06a4001800200920bcc001051901fe000807e804f0004013415980021afa0a1c0011f4104f60008fa4821f000430640d980ba0762067c20f04f9010e7cc83d4800f11940c4804280030004087829b02b2050c0178409080a101c067835b06b2001c21485890585033e0a1810f053605640178409080e1a1434486650cba400c1604001821e0a6c00080cf027a0a2421080d9083a05e40a18a9317520a3c1228300821f0004067813d0512108406c841f083a05e40a182ab02b2102419a80eb021e0b6412e82a715262ea45138bb3024e0c8c42e42a7851204f420e8179028605641538a9717820c8c55842a7819e0cd40bc814302b210241538aa1064625f2153c2d9028605645588aad064628ea06cc3c106be036214dc1430512056419f8b8d06460da209ec28908120cfc14d897c819f033c153817902b2050c0178405080604f45cd8a8f02d60fc4355865d055d04f606782a702b2050c01782fb0cc6195c15740cf87b2050c0ac82b5062e0bec3318657085e05640a18317051200bc00085070b2a163c204813d12fa264c0678345131d0ad6144814302b210245d183230523) (ReplayFast.packedGroup 6 0xbc0cc8049019a0d0c037834b0f3601e447688e50a12238a03cc02f0332012406685bf00de0d2c3cd84190d6a1b1435786771daa0d0c00580bf015a12ec7648a3300f212ec096837d01da256a03cc483116a253449f847d0c2614ac106890d038e020c13b865501de08ca024c34b0e5500be1a1834b018201244bb85b300de215445580bd001602fc056821b01621c5407c895511d2028c25c84dd0eda1b7c36b81c703c6079476a807918e22fe4055820d01f600bc24f8317081a130a058c34b12aa23a405185b3001602fc05880fd18d238d466a876d03ce02ac18b894681fb0d2c07cc4ad128d02c61a5895511d2028c25c85b30eea01bc42a877111561e6c005827703de244c257834701fa23640e486310c663b5424c840f095a18ec33f86d702a6055c12682510162137a060c21b06960304024806f1122154c32786c50c923b54328867f001602fc48482a9068626fc2bc89a301db14ac17781e705490306024806f06961e6c07680f904da20ac08980c081f30d2c48084b90976086c1a188f481db0d0c02484ad0182154c3248ed504da02f4037834b0f3602fc4c184b909c2120c10d88f30c2614ac48f81c704ee272a060c06f10bd02f602480bd0b660d2c06088ab12ea12241a18955128e12e425683ed09ae1b6436185871261030602480bd00de0d2c2e9879b10c2193c36280c1120212b41a187bc818301bc1a5879b0ba6218425c84bb0182086c48340c18c9e1b1405e834b06860ebc4c140bd80de0d2c3cd897713da1c1c25c8343137d01261a5834d12e60d341a5806f111a09b41a5834d11b627ac1a1899f12760fb40ba864b0d86194430480490e3e0c7410d8236812b208c7c240879b6232bc1918d9480971efc6a4400b810e002c025821705a20b7c1a182e1069601bc1a680bd04722c4435080950d6e0a341a5806f03ae086c1e4811f120204b42e940bd817e01bc11686d506ad021e17082df0016021c26582d10ec2061405f89cf0436045a05dcb091b71021e17082df042e012c0058343017e273c0e380c1017a159c131834b00de086c01e816d026615842d7808701f2042c28580bb09ba1b7c36b85751daa1db40a081a90e8e14ac41840bb821601bc25c8747030d021e1a5806f0176021c42f833703321dcc3a440bb869601bc05d80ed1202069c0d7889081db12e425d88f8817701bc1a6889513ca0e3c4f5408782a20d2c037834d0412021c4ef8905057626ec44680ff0c66069c20740878696061c076400b85a20b7c17080bf0016024c04380bb15fe05ec373831d064a179400e89e282f70b4404380bb0ec2061416f82e1042e159c10d803c817705ec04340958c16279c21c40878126012c1a5806f069a1b2425687588017024c0fd82e105be085c05f80950ace030405e804b05a20d0c1a5821b03c207b4113800b191e30d4157803d063a04cc3748c808017021c099803d0dce30bc613831d001602ec6144087810e096c18e8289001631dc3748c82851331d43748c7284b72fb40058bf0810f021c1ff879f063a31ea113c1ed06320c945fd89f317de2fb4005803d17e2021c09941fb812a07840f5804b06860d2c037834d02f61a8435b8489023e2184324821b1daa152429581fa82f70b7c17080bf099608b417c4095844e02540bd8198846f0d2c037834d019a223448289bb13d6069c3698f9c83330d3402f417b868601bc0cc885f02f61cc425c897c83330b8416f82170ace0d0c1a584ad00120c9418e819912ee16fc10d88ed0712256a0ccc26306860d2c03780cd030e1cc44484187897212ec57c409580960b4416f834305c20d2c0378199069602fc037834d1396038410d81c7012a152458886a10d6e12ec18e811f0e62061c270422780960b7c170834b017e01bc29c822704360a22113c34b0a72012c16882df044d066612d822c80970b8416f80bf0cf2086c02582df05c208dc16482770cfa0662025c2df05c208dc16480bf009508de05f823685130a24289428d85a20b7c1a5822780de089a12dc23904ee144a10bc34b05c202fc39583ff04860f3a103cdb119660c846cc41ef829e001c18141b1888614bc0038f5c82ef0c44092c0c702ed04660928118830f20e4079859c824701ec7d882d282270fb40d840ef8646081a070c1ef099d02de4fe8122811309ac653400788ca001c272808905ce155c16583a0811302dc11e8088816f02dc232800709ca3cb417a824305ce120c16486b70d42220c32786c50552152410d80a9069d02de123823d01120cfc1a582f505d613941a2408989ca001c17a824308ca085c36a400789ca001a02cc89100d6205a003c2f500b2099c123800704420d2c05f82f504860b9c24182c9002600d4093834301dd0166121854d000e1234089400780b2123400382430a9a0bac170823d0112091c01d4007840a02dc2a6855104861194003819d0426096a02cc2eb040a02dc246821b0aa2038402c8213000e0cf417a824704ce0d120b2cc171912284c5f940e1840a02dc07084c9030d0386232823d05ce153410280b7091a08540b28107048e0a3410280b7091a11940b2810706ce0ae4070428d85ae0a321a2c24305ce120c01a82c90026049c16342fb924609944ac42f5848e090c173879c85730b8401d429789ca2a120fdc1fb1379089e36e8512839b06ac0d087d28157)))) (q (q (ReplayFast.packedGroup 6 0x37600f899e8183007c4c240bf803e25e203cc01f00f1026600f810a812f007c42f8891095a2232024c099012e0afa022c73f0acd00f63b48785061d007e04984e5007a011403282e3024a109c0f0801f009200f40d580bf06920114171831309ce09d47f0840104220bfc11f401f807a13940228065024a06ac05f82e3084e078413a801f043a3f8200fc01f01ba377a022c4e5007a011437389cf018e0c743d1404583560d0405f827b0692011413a816b09ea0304110821d03723ca40ea40c1835602fc022827b069213d427283ff0f3d01160d584e5007a090c11a8241018205dc168816d024a031c0048e6f1c52012c73c8db5008a0324041829e82db05ac272803d0a7e05b40cb81ed02e632d20cbc19717f503060b584e5007a019417181250a7e108a05fc3490356090c0b5838b017e139410e81ab0e7e0e1c060827e817f05ac05f81ab04fa08740b5838b046a07f20cbc31d01ad05ce18e8db882db0b1473d416b82d60b7c0b5809305d2139401e817682d7024c272803d039a176c12282e303da0802024ccbd19820c5465d403d8682139404981970356070400d821d09ce0d240da87af007a05ac0b6804902e6086a0e0c21d03560704028c07300e2082402841c189ca0d2410e81ab04ea05ac13f41b9825e0a3c7c284190f421abc0468ed5035e0704309815680a3014411f41ab89ca0d240d582e3041906ae2728349041a024c03281ab00de2b9404441ab8692024c27283ff0f821cac0f58086832f0d241ff4173810a04ca0b5c1d50dca074a079c197043103062e282770d2102be71a80a195ca3632037c01d005b06ac6bf8e35199a37c477683ff040a0d2403c401d85c6004e6348c0f17d230e400982051dd9004e61c80c104e603040098c670a0e01bc2408c5d08e2071c0b98c5b17d200b462f80a105a603cc0e286190c4218742e685e70c4e0a0c63282df003a0b245788c608143093c5f4402d8182004c633850700de120462e8471038e2fa40e28203063a126c01681c51dda02842ef8f650c02188404c857309aa179c057802b1e9218ba060cbe902e6316c63581b9006a0cbc30c816b18ce1c3c61c8eed040a120462e829d08e20a5415e8c6109d213bc62380c109960daa0dcc17318b631ac5f4845d03720b84633870f038a186411d8c47187213bc24d8eed040a12045268c5c8507126c0b98c5b064a1bc40158c6b1e9600d20b5c17305c2316a03ec31d00f900ae0b5802b1fe509ce123803482e70aac0b9425b8ae23a8a017c2d30c52197c01741738cd605ca107c3130125083639583ff079d080663c8bf3063a32220f2c0c700120ad418d8e7880af015c1008afd0265027604d809c833b026c3ad409f883605c2012c09f0049061616c8d808147067c0514049833a0122009c243002501460428050807b061401e40d781ae3252097c1e50a2204bc12d41ab8c0a024a012c02500f1049635682e3024904be0d5812e832f083c0cb40ed81da0832112cae51b6107360638e84802b0054112400b8016073202cc00b00b109a6005879682e3002c0b8426180160a9a09ac015026900a6005802884b7002c1724253802a0f6a126c00b058d08de00584a2837f00540df4043802a010a027c00b009d00fe005803e81d3002c07440f5802a03d2119c00b0f0106260058188845b002c1e6422780161b32110c00b0e51086e00584fe842f002c14d420d80160982104c0150ec907ee005873883df0054242419b8016066a0c5c01503150796005855a820f00540834101802a04020f1c00b1e4d06d600581b483bb002c3e34021802a00820ebc00b0fc9072600587e08383002c3ec41af80161f9a0d4c00b1029069e00588108347002c407419980161fa20c3c00b100d05ee005881282f3002c3f8417580161f720acc00b0ff9055e00587da82a7002c3e5415180161f4a0a0c00b0fa904be00587d0825b002c40c411f8016206a08ec00b0fd5045e00587f28217002c1a740fd80161fd207dc00b0ffd03e600587ec816f049c5f1406f9396001c05b8c6b00de307a05bca03016d02f605e81c081df0b24289800b017e0cfc1308ab901db1d8c02f811d0ac621b2073c1590d5e068a060c53b03a502fe1a48512817b001c352402780f60c8c22d802705b502c617d826904de243a056cddb03c23992055c5e306b5028e0468fa8810309ec040408388c20d42040c2e1075a159c234838080f3002c110406f83ba30d2031c687046a018a024c253089d00be1d982b117d1002e10d802f069601bc1a681990b7e0124005879b00f2023c066864f0d8a02042cf830b0ede039c2c0883a81030d2c27a40798b7e0d2c037879b0a3e106435986b50dde1b1403c806f01460d2c04088eb097604b44a54081872612241418593010101e64bd80e711d9002e024802f00de020c28f806f005e0664024808306961e6c2df800b017e106435a86c50146178c139897b00f2102a051c83101ce2162041c26f04da1e0c7c240498092020c136806f012a00ba041c04900de0d2c3cd8199005e002c05f80830976028c096892b116a01e442f40a38976098c037834b0f3616fc2cc88b1126a14bc0aa834312b6147c05181790831020e024806f06961e6c0cc802f001602fc44c88ed1062238403ccfc30d621b0c30383eb06de15c420b8f251e1212ac09786368093) (q (ReplayFast.packedGroup 6 0x1e417580810132001c2a0848d005201b40a2402985d6001c1708081013206c4001804f005201bc0888599063e0bf42db812b053207743288339103d01be00980af0c0a021c07d85811b1e2b9471b4029800e1504037848f05c200a412984a5013206c424184210dd208bc10c819509f602bc10d8093095a017a040c33f0102000a043c605070502063958080810b02540b840819f0a05c203ec859105a225c1aa884a80af05440d5811f07f605e2029c12d028206a41198eee80a30894731404785be107417383a707520ba404982fd0f82017c24481e280870b7c1708e8500f236a41028cff1dda37ea001c05f012625940c7800302e10096175802a804301e410280159dda37da001c093002a000c0e5833f004a0084021897b12de045c04e89588087122408184ad0ede1b7c36c86090be2191c33a86c30086023403e819f05e202d4195895300d605f42b783bd029a1a7c0b34043835e186c07c402582f205cc05f819702da186c35185ef014500860b988b111461b8c454401580060ff4554833f03322294046805f033225944a780a110a1000e001833f002a00842968025010e15a2012c00301e20cfc00a80210a5a171c247848d020e057416b8aff06c60092010c96301ce0774085882100fa213a00ac0cb00063ca40d9801512060bac039807104aa040406c8078802b000c198896303660cfc0788015004204ec02183c107960eec0c082d705a2021418f87c105fa0c3429f81ed158a36e2021c10d03660e8c16680f501ee010c18380568043043479481b3067e0d7c023805100e602941868021086a0d9415b825d07450056001833112c60434099806505d60494244805e800703fc02f810f12c609e419f800301fa04740d781570b6612b425c828b0a4a050c2b881c8800703fc0878963067e09e402f8003095a22c44b5895b122e067c046809b051604140a9813c800703fc08789630366171c0788003002a04a404082eb00a609ec11882548103005403c8279036602042e38133032a0424090870307ae13242bb818b02ed00560c6815f02c20054099c78b04823cda094c10f00f208542d380ff12c606cc04080f1026604240944003821e01e407f89630b8e0cfc55482790366020407883c7078a0a0400185a7042a1a340998017025304a4148833a82530bac09b8568800702040ae8219000604a4175827b032504a6176854f09e5043e02f833f0b7212244528103095a0fb426d86d90d86161c0e4807d1259040e07e807d12b503fe02f804f020604a407e88b112d601ac07f875f0bde17c436f80cb01fa0cfc4ad809b1f9a162c087815382aa24d2094c103009e04a40a9833f035d054e0a983ed095a16cc25c84dd0db21b0c2c381c8825312b42d9806b02521d3c19f88a2825312b42d983ed0ebe17ac2f886c30dbe3d7a081c04f03ba216c410808d033a0cfc42740f1874e258c02f848905ce0b7c20e87c081cf017c0cc849d129d02762b7809c80ff090c12082351b6e347403f8d78818722441d689ec814f0e9c22140a1834a0672043c24306b901f605185f30e6501be78580070b0501260028012806f02a403c4033810e0c942ff402b85d200ac03a8567012600c60d1805f13b6258c7c188d280570014174802b05c600c42a1854715ca399a015c00505d200ac171803183d62b9472e402b85c600ac00281eb15ca34f2015c00505c604a401880831d662b9431085fb0d3610542d2839901860dc40f582291cad001611680a1006a019403780331b1a116c15986610bd20aac0448ca705d6362c00285070cae3a5432d802b1ac900166c780370236019403780a1006a00cc1748d8d08b60acc32c85cf0cba1a643608ab3059200140248d8b02c6073c505839b085a13ac2c080e709150126050803500ca01bc01b811b1b1e0a8c6b582e91b1a116c0b38d850a0a080c061807100660acc32b85cd05ba360478783710a6e029a01bc037194d00ae313845b0066126c1568eaf0056056c11584b309aa05a4024825a806f0ba4032806f055609ac05080350066363422d82b30cba1aac164807d1b1e00dc6c484870b02089c505403780ca01bc0fd82c9006a116c01982b30cae1a0c32e86c11b1e03c46c28663020600da09cc20905a500de58c803706d9040e6c28505049103c60b383f70722070a03ec2e900ca01bc0fd80a1006a00cc6c6845b0566195c3418663059201f40788d85047a35ac081818481e32c6c01b830880fb00d46c6845b1b1203c4064823d1ad500de1d8807d1b05006601b8019201d0286032806f014201941168245048e04e2122c06f0556022209cc06500de116c09c865d0d8208b46c782e905920bac0b18fe9047635aa116c06515ca01ba113c3f30726217a10ecfd91e4a088c443421b834e017c4b2901913650826102807881f7217c03580fa8407019401a806f122a0bac22a409f843201e200fc01f013d03b600f80ec8403007c1fa400b803e002a0fec01f04d1017e00f805e82e3007c0b841e1803e0bca0ebc01f0581075600f824c8197007c06540e9803e03a20e9c01f0459073600f8226838b007c2e4408f803e023a0e0c01f0bad06e600f83328357007c0eb4197803e255a0bdc01f02f505e600f817882a3007c0a84173803e22b20b6c01f12d904b600f812c823f007c08f416b803e27a2085c01f10ad) (ReplayFast.packedGroup 6 0x19413182350482090c00d84530006046c005864d0c4a07c40fc81c7006e0b8c00a80110f5a3662008c0090236090411a8011195a364c68c80e51ae9005600482f7022a3cec6cd40118a7e019439f826303ae00c44c3874102b1003603c82050486090411a800d002a004400c803d0126002419180611a2a364c5848d9a803300246da807f1b2d00560048c1f02ca306c6068bfd01be3042006c00904c6000c005864d0c4a01e41028243048208d400a800d0042026405482d1038e00640f98011007a0c94066809700b201ac256817a8043002c326862510be012c1688018801b098c001800b0c9a18941028243048208d401f8be104c60b4419f80190022003401e831d064a018402180210dd2108401d403f809e098c001800b0ca217c4326863b0c4a08141218241046a217c5f0826305a20064008806b001a079c07482770081005600482630006002c326862500f208141218241046a09d47ba8093002a026401f81d301520cd40e3801903e6004401e832500c20ffc01040159e063dd4131800b0c9a18945f0820506be06cc0a38109002a0064008800d007a0c740308043067e00ea021c0091a2e367c5848da4807b00246d58d7b0176347a01dc00903ce0c940308021083e03ac05c8679007a2c2468640218012369c6d98b091a35003600484531b6a35a403d800c803b037424489a0803300245f08be303e230746068bfd1816304c0dd804d002f032414e8122802b3a0c3aa40118012325c65a8ca519622c24656400d801207cc6db8d791a3a35a40068d9c80130044170800700f2081400c83d1029e3acc30c8e9515ca002400c807303d2028c6664011801201e4102805480130024173824100322f84121800905c2053c75986191d2a01e4102801115ca006403981df0169004600480110aba153c13b853904820b84121807900322f8400e84770426076400b8ae501261a3c2478077037e108a008c24100120b84131824300322f840a78eb30c323a5401d80030016194433a8079040a06e414b8ae500e6077c05a82110426004413e81d1017a120c00182d7067e08e4049805f03c6075407682708023034c57282e100321e2c0fe82ef07fe1cac04980511bea3bb4194400980f20814120801917c2090c0418eb30c323a5400a82df0022013c03c8205048200645f0824301063acc30c8e95013a071c30f86c10c421a6c31a85cd04c6000c005864d0c4a008413b8e8300ae01740f68539013a071c001800b0c9a18ec00480431faa020404c832d073201a409382c31a810206021853908260e5202ec00b0ca217c4326863b10be01040254057803a0064056816503ee02947768c4515ee30da025c23700d606247c2404186ba171c19f891d0ac21474128817506a62462010c01100f20814120801917c2090c0418eb30c323a5404e821304220104120801917c2090c0418eb30c323a5404e827d04ae092c30f86c10c6a098c02b84cb001207b405280bf015a059420f842102423bb404a4009813a071c001801917c200740108043001202bc169804b1c52087c745404180f20814120801917c2090c0418eb30c323a5404e801104fa095c02782130422098c001800b00ae0b440204057838a066c0c881d2808319442f88239067e0104060875d0e9a261a020c04103da341407440418006010c33d81c0802301e4102824100322f8412180831d66186474a8011002b2b9400a401185be024c1558079040a090400c8be10486020c75986191d2a027410982110c3e1b0413180030016194433a801103a60bbc39583ff064e0ca405f82d31bf9004612080191e06024c03c820517c2090c0418eb30c323a5404e821103660364219843d048200645f0824301063acc30c8e95013a3c0c0d9805d00820d7c30f86c10006098c19f81ad056e004418680c507b2107c05c856d00ae028406381cc80af002c32886090342022c0bf81a701021c3415f8056818b079405fc01903da029405682d3064a3102050c1ed014a02b40508164813b006404e40bd842207140cd80cf020215ea05ac0190962376c1698cba815f37b46ff853d1a59027639689cf05a61b9a02ac01901c2015404e8012815b007400c80d71922315c57b8c88814b007400c8bfb17ce2bdc5f940a39be20b4c71a40a185a6025600c8c4517fe04fc61e4055803207ac0f48c431dda324200ec05505c208d403c8205012a007404ec01901c207b47218eed1be5025602a8003047a08ec11a82e10446006404a85670296026e136826f00f9025616f8054802b006403981ed0029023e02f812f011e1d342814055847608f402a4087817a06da02ac23515ca053c3ab86191d2a0152039cbeb18e20b4c61d405580aa07a46668e35027237c202ac01917d631c409c8c3a804b09ec014401980f200641718065009207ac1758ae5040a005200cc01905c601e413a827b004a04c478b8211047e10f402a807302023bdc07981c5083e07bc1074025803209ec09d82e304862b9400181d7046a01e4102811b05d6053c05680250bd90056732801519c10096001849b1dda03145228301065e032427786190c3e097c74a86c103fe1bd4413402183ee2954005401985c600645728065003601240f58025000e39940108ce080170a4c441800a80df15c40374081895a0684089406f843a141c784402985ce))) (q (ReplayFast.packedGroup 5 0xb8401180290906000c0058259013e12d40ed8019005a00cc01080170c8a242c0ad400b800600a424181c708ee01b409781e10c9a189400a826f09ea09841fc8358801300140038003050e0014000802905c2120c12482230012026c0248035003200b400b802700410026002800105ce052a000c00505d609040018039000a090c170855f004a098c2418235001619341048625002a007c0e380370002075403580088003007400d800d002600040074009800a0b840088127006200ac0048323012100e600282e7000a00e413e800304c6120c00581d70c9a18943778015003e071c01b806303aa078c0358a9b030d00e67ba80050006098c241800b0c9a193c31286c50072071c00a403980be00dc04f821b096a3a42004c0091a1d00ce00480888063002468a402b8012347a010c009194d007e00481f8803b002468c401b8012364a00cc0091b19005e0048d64802b00240f94013801235d2007c0091acd00360048dac800b004c007800d000a0054001826d01090056007800d0026001400a80a704cd0056007800d002616b40024013801e003400280130476091c00482e9008a01c409a800305c611ac21380db1241004e006800f05d201e40a4800300e20014015823d002a0c14799809f04ca0b5417183ff0e56004c7c2891e802b00ac11e800303ae00540028003025e078432885f100ca005c0548259042e34140584017800604bc0e3800903c219442f885750c9a189413781f500a602cc27a8f850442007200ac2e90006001403281b302de085c37e8a7f0ca217c43af8a5e802700240198206801f00340018013002a003c1c583a7003d003e00482470e22272c02d808505aa021c0078672802b00542b3401380f2003400c8247047a2f8400b80470402006c0da89cb01c2084c108820b059e00244e586d51d06004c6c58d8d1aca35ac01a8d851b0211440de849b00f6032415084f70a1d006e00181d7008e04bc14c864b0d86192431e86510c120e2c08d841b011e09bc27a80c311ba05ac037893c802f00245f08079001a016c0a581dd01c2005c0048eab02960384253805b03ba2ae404680ab01dd005e00489cb040a1b5474180131b1a35946b580351b02019c0de8016803300640068047041900660048079001a01d425389cb01c2084400c801b0476008475585131d56272c0db80390f8603444298183067e10841e98119079d00860048453040a1b547418d8b1b1a35946c78d6b1b0213bc142401b8012016c124822300f900664e5814b01ee006474180d5041900664e5820d05da1af4036400d801a005602380030716007a008c009016e325a006c009001a) (q (ReplayFast.packedGroup 1 0x2c0278003041207843288609001a00640168033004200bc00b400d800602ac205826f04da3cbc44b83ed0f65002e00282e7000213cc004823b000a) (ReplayFast.packedGroup 0 0x282eb000a001c00282e1029e002407180010052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21464 : (runProg 6 (evenMask 217) (s21464,get4 s21464 0) p21464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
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
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h42 h82 h84 h86 h88 h90 h94 h100 h102 h104 h106
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21464 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4879,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1046 u22 22),(R Z5963 u82 82),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2401,Z6735,Z2401,Z2401⟩,⟨Z3433,Z7568,Z3433,Z3433⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z5041 u42 42) u106 106) u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1465,(R Z6112 u85 85),Z1465,Z1465⟩,⟨(R u113 Z2636 113),Z6862,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3688,Z7843,Z3688,Z3688⟩⟩,⟨⟨(R u15 Z529 15),Z5495,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1897,Z6274,Z1897,Z1897⟩,⟨(R u113 Z2952 113),(R (R Z7029 u70 70) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3880⟩,⟨⟨(R u15 Z741 15),(R Z5791 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2236,Z6584,Z2236,Z2236⟩,⟨Z3194,(R Z7229 u82 82),Z3194,Z3194⟩,(R (R (R Z4594 u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4910 u78 78) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5999,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u104 Z2495 104),(R Z6764 u85 85),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3495,Z7624,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z5139 u78 78) u96 96) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6163 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6900 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3737⟩,⟨⟨Z576,(R Z5623 u102 102),Z576,Z576⟩,⟨Z1942,(R Z6336 u85 85),Z1942,Z1942⟩,⟨(R u63 Z3025 63),(R Z7052 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4042⟩,⟨⟨(R u15 Z761 15),(R Z5812 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z2276 100),Z6620,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3252 127),(R Z7269 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R (R Z4658 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4984 u42 42) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6028,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u113 Z2532 113),(R Z6789 u85 85),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3593,(R Z7683 u118 118),Z3593,Z3593⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R (R Z5165 u42 42) u78 78) u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1786 u36 36),(R Z6199 u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2829,(R (R Z6930 u70 70) u118 118),Z2829,Z2829⟩,Z3771⟩,⟨⟨Z608,(R (R (R (R Z5718 u42 42) u96 96) u102 102) u106 106),Z608,Z608⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6460,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z3086,Z7142,Z3086,Z3086⟩,(R (R Z4154 u78 78) u102 102)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5838 u42 42) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2326,(R Z6683 u118 118),Z2326,Z2326⟩,⟨(R u63 Z3273 63),(R Z7306 u85 85),(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R Z4730 u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5023 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1393,(R Z6072 u70 70),Z1393,Z1393⟩,⟨(R u49 Z2550 49),Z6823,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3641,Z7763,Z3641,Z3641⟩⟩,⟨⟨Z455,(R (R Z5443 u93 93) u96 96),Z455,Z455⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z6231 u82 82),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6998 u70 70),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3832⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5735 u42 42) u96 96) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2109,Z6555,Z2109,Z2109⟩,⟨Z3118,(R (R Z7186 u82 82) u118 118),Z3118,Z3118⟩,(R Z4466 u126 126)⟩,⟨⟨(R u20 Z974 20),(R Z5859 u126 126),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2356,(R Z6713 u70 70),Z2356,Z2356⟩,⟨Z3359,Z7389,Z3359,Z3359⟩,(R (R Z4838 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4884 u42 42) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1142,(R Z5970 u85 85),Z1142,Z1142⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6748 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3456,Z7589,Z3456,Z3456⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z5046 u126 126),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6132,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u20 Z2665 20),(R Z6876 u118 118),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3703,(R Z7849 u118 118),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z543 79),(R Z5505 u126 126),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1918 u102 102),Z6282,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2966,(R Z7035 u70 70),Z2966,Z2966⟩,Z3923⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5796 u42 42) u102 102) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2241,Z6592,Z2241,Z2241⟩,⟨(R u63 Z3234 63),(R Z7234 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R (R Z4621 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4916 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1251,Z6008,Z1251,Z1251⟩,⟨(R u49 Z2511 49),Z6771,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3524,(R Z7630 u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5143 u78 78) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6172 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2756,(R (R Z6907 u70 70) u82 82),Z2756,Z2756⟩,Z3745⟩,⟨⟨Z581,(R (R Z5636 u42 42) u106 106),Z581,Z581⟩,⟨(R Z1946 u40 40),Z6412,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z3045 127),(R Z7066 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4074 u93 93)⟩,⟨⟨(R u15 Z765 15),(R (R Z5817 u42 42) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z2286 100),Z6655,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u127 Z3258 127),(R Z7284 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R (R Z4664 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4991 u93 93) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z6035 u70 70) u82 82),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u113 Z2537 113),Z6808,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3614,(R Z7739 u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5171 u78 78) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u100 Z1796 100),(R Z6204 u82 82),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2847 127),(R Z6968 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3794⟩,⟨⟨Z614,(R (R Z5722 u96 96) u102 102),Z614,Z614⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6480,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z3093,(R Z7170 u118 118),Z3093,Z3093⟩,(R Z4174 u78 78)⟩,⟨⟨(R u20 Z922 20),(R (R (R Z5842 u42 42) u106 106) u126 126),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2331,Z6692,Z2331,Z2331⟩,⟨(R (R Z3316 u96 96) u126 126),Z7331,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩,Z4746⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z5027 u102 102),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u20 Z1403 20),(R Z6084 u70 70),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2575 113),(R Z6827 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3647,(R Z7768 u118 118),Z3647,Z3647⟩⟩,⟨⟨(R Z480 u26 26),(R Z5460 u96 96),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6242,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2912,(R Z7006 u70 70),Z2912,Z2912⟩,Z3849⟩,⟨⟨Z682,(R Z5740 u96 96),Z682,Z682⟩,⟨(R Z2131 u106 106),Z6560,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3122,(R (R Z7199 u82 82) u85 85),Z3122,Z3122⟩,(R (R Z4518 u96 96) u102 102)⟩,⟨⟨(R u20 Z984 20),Z5869,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2363,(R Z6719 u70 70),Z2363,Z2363⟩,⟨Z3380,(R Z7397 u118 118),Z3380,Z3380⟩,(R (R (R Z4852 u42 42) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4888 u42 42) u106 106) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1161 88),Z5983,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6754 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3463,Z7594,Z3463,Z3463⟩⟩,⟨⟨(R Z270 u22 22),(R Z5053 u126 126),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6140,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u100 Z2690 100),(R Z6881 u118 118),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3722⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5601 u42 42) u96 96) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1923,Z6290,Z1923,Z1923⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7040 u82 82),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3998⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5800 u42 42) u102 102) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2252,Z6599,Z2252,Z2252⟩,⟨(R u63 Z3240 63),(R Z7249 u82 82),(R u63 Z3240 63),(R u63 Z3240 63)⟩,Z4638⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4955 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1265 90),Z6016,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2524 49),Z6776,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3539,Z7648,Z3539,Z3539⟩⟩,⟨⟨(R Z374 u24 24),(R (R (R Z5147 u78 78) u96 96) u126 126),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1735 u36 36),(R Z6184 u82 82),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2776 u22 22),(R (R Z6914 u70 70) u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3759⟩,⟨⟨Z588,(R (R Z5659 u93 93) u96 96),Z588,Z588⟩,⟨(R Z2001 u40 40),Z6436,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3057 127),Z7104,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4096 u42 42) u106 106)⟩,⟨⟨(R u79 Z789 79),(R (R Z5821 u42 42) u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2295,Z6664,Z2295,Z2295⟩,⟨(R u63 Z3265 63),(R (R Z7288 u82 82) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R (R (R Z4672 u42 42) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5005 u42 42) u96 96) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1366,(R Z6052 u70 70),Z1366,Z1366⟩,⟨(R u49 Z2542 49),Z6813,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3618,Z7745,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5175 u42 42) u78 78) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6219 u82 82),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2859,(R Z6978 u70 70),Z2859,Z2859⟩,Z3817⟩,⟨⟨Z618,(R Z5726 u96 96),Z618,Z618⟩,⟨Z2083,Z6492,Z2083,Z2083⟩,⟨Z3108,(R Z7175 u82 82),Z3108,Z3108⟩,(R (R Z4342 u42 42) u106 106)⟩,⟨⟨Z960,(R (R Z5847 u42 42) u106 106),Z960,Z960⟩,⟨Z2342,(R Z6702 u118 118),Z2342,Z2342⟩,⟨Z3324,Z7340,Z3324,Z3324⟩,(R Z4764 u78 78)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z5032,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1413,(R Z6091 u70 70),Z1413,Z1413⟩,⟨(R u49 Z2597 49),(R Z6846 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3665,(R Z7806 u118 118),Z3665,Z3665⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z5475 u102 102),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1873,Z6254,Z1873,Z1873⟩,⟨(R u49 Z2927 49),(R Z7012 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3861⟩,⟨⟨(R Z695 u30 30),(R (R Z5746 u96 96) u126 126),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2189,Z6566,Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R Z7219 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4537 u96 96)⟩,⟨⟨(R (R u20 Z991 20) u24 24),Z5882,(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R Z2370 u42 42),(R Z6725 u70 70),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3397,(R Z7424 u85 85),Z3397,Z3397⟩,(R Z4856 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4901,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1181 u85 85),Z5992,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2478 u40 40),(R Z6760 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3488,Z7609,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z5091 u78 78) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6152,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2706 49),(R Z6885 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3729⟩,⟨⟨Z562,(R Z5617 u102 102),Z562,Z562⟩,⟨Z1932,(R Z6310 u85 85),Z1932,Z1932⟩,⟨(R u90 Z3006 90),(R Z7048 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩,(R (R Z4022 u42 42) u106 106)⟩,⟨⟨(R u79 Z753 79),(R Z5804 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6612,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3248 127),(R (R Z7255 u82 82) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4652 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4964,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1318 90),(R Z6022 u118 118),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2528 113),(R Z6781 u85 85),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3561,Z7664,Z3561,Z3561⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5160 u78 78) u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1765,(R Z6194 u82 82),Z1765,Z1765⟩,⟨(R u63 Z2814 63),(R Z6920 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3763⟩,⟨⟨Z602,(R (R (R Z5690 u42 42) u93 93) u106 106),Z602,Z602⟩,⟨(R u104 Z2007 104),Z6448,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3071,(R Z7116 u118 118),Z3071,Z3071⟩,Z4114⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5828,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2313,Z6675,Z2313,Z2313⟩,⟨(R u63 Z3269 63),(R (R Z7292 u82 82) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4710⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5010 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1388,(R Z6063 u70 70),Z1388,Z1388⟩,⟨(R u49 Z2546 49),Z6817,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3633,(R Z7757 u118 118),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z447 65),(R Z5179 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z6226 u82 82) u118 118),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z2881 u24 24),(R Z6993 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3827⟩,⟨⟨(R u15 Z630 15),(R Z5730 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z2104 u42 42),Z6546,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3112,(R Z7180 u82 82),Z3112,Z3112⟩,(R (R Z4442 u42 42) u106 106)⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5851 u42 42) u106 106) u126 126),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2348,Z6707,Z2348,Z2348⟩,⟨Z3342,Z7359,Z3342,Z3342⟩,(R Z4802 u96 96)⟩⟩,⟨⟨⟨Z194,(R (R Z5037 u42 42) u106 106),Z194,Z194⟩,⟨Z1430,(R Z6103 u82 82),Z1430,Z1430⟩,⟨(R u113 Z2632 113),Z6858,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3682,(R Z7815 u118 118),Z3682,Z3682⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z5487 u126 126),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1892,Z6260,Z1892,Z1892⟩,⟨(R u113 Z2940 113),(R Z7024 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3873⟩,⟨⟨(R u15 Z728 15),(R (R Z5751 u96 96) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2212,Z6572,Z2212,Z2212⟩,⟨(R u127 Z3164 127),(R Z7224 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4546 u96 96)⟩,⟨⟨(R (R u20 Z996 20) u24 24),(R Z5955 u70 70),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R Z6729 u70 70) u118 118),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨Z3417,(R Z7465 u85 85),Z3417,Z3417⟩,(R Z4872 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4880,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1048 u22 22),(R Z5964 u82 82),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6736,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3434,Z7575,Z3434,Z3434⟩⟩,⟨⟨(R u1 Z213 1),Z5042,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1470 u30 30),Z6120,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2647,Z6870,Z2647,Z2647⟩,⟨Z3697,(R Z7844 u118 118),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z530 15),Z5497,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1911,Z6276,Z1911,Z1911⟩,⟨(R u113 Z2955 113),(R Z7031 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3881⟩,⟨⟨(R u79 Z742 79),(R Z5792 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2237,Z6587,Z2237,Z2237⟩,⟨Z3198,(R Z7230 u82 82),Z3198,Z3198⟩,(R (R (R Z4596 u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4912 u78 78) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1235,Z6000,Z1235,Z1235⟩,⟨Z2503,Z6767,Z2503,Z2503⟩,⟨Z3496,(R Z7625 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5140 u78 78) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6164 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),(R (R Z6901 u70 70) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3738⟩,⟨⟨Z578,Z5630,Z578,Z578⟩,⟨Z1943,(R Z6340 u85 85),Z1943,Z1943⟩,⟨(R u63 Z3036 63),(R Z7053 u85 85),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4046 u126 126)⟩,⟨⟨(R u15 Z762 15),(R (R Z5813 u102 102) u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z2277 100),(R Z6623 u118 118),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u127 Z3253 127),(R (R Z7270 u82 82) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z4660 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4987,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z6031 u70 70),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u113 Z2533 113),(R Z6790 u85 85),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3595,(R Z7685 u118 118),Z3595,Z3595⟩⟩,⟨⟨Z406,(R Z5166 u78 78),Z406,Z406⟩,⟨(R Z1787 u36 36),(R Z6200 u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2834 127),(R Z6931 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3773⟩,⟨⟨Z610,(R (R Z5719 u96 96) u102 102),Z610,Z610⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6464,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z3087,Z7149,Z3087,Z3087⟩,(R Z4158 u78 78)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5839 u42 42) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2327,(R Z6684 u118 118),Z2327,Z2327⟩,⟨(R u63 Z3274 63),Z7320,(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R Z4733 u78 78)⟩⟩,⟨⟨⟨Z139,(R Z5024 u102 102),Z139,Z139⟩,⟨Z1394,(R Z6079 u70 70),Z1394,Z1394⟩,⟨(R u49 Z2551 49),Z6824,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3642,(R Z7764 u118 118),Z3642,Z3642⟩⟩,⟨⟨Z459,(R (R Z5455 u96 96) u102 102),Z459,Z459⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6232 u82 82),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6999 u70 70) u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3842⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R (R (R Z5736 u42 42) u96 96) u106 106),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨Z2121,Z6556,Z2121,Z2121⟩,⟨Z3119,(R Z7187 u82 82),Z3119,Z3119⟩,(R (R Z4470 u93 93) u96 96)⟩,⟨⟨(R u20 Z978 20),Z5860,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2357,(R (R Z6714 u70 70) u82 82),Z2357,Z2357⟩,⟨Z3372,Z7392,Z3372,Z3372⟩,(R (R (R Z4842 u42 42) u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4885 u42 42) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1148,(R Z5972 u85 85),Z1148,Z1148⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6749 u82 82) u85 85),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3458,Z7591,Z3458,Z3458⟩⟩,⟨⟨Z256,Z5047,Z256,Z256⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6135,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2668 u36 36),Z6878,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3704,(R Z7852 u118 118),Z3704,Z3704⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z5589 u93 93) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1919 u102 102),Z6284,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2976,(R (R Z7036 u70 70) u118 118),Z2976,Z2976⟩,(R Z3931 u96 96)⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5797 u42 42) u102 102) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2242,(R Z6594 u118 118),Z2242,Z2242⟩,⟨(R u63 Z3236 63),(R Z7235 u82 82),(R u63 Z3236 63),(R u63 Z3236 63)⟩,(R (R Z4622 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4917 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1254,Z6011,Z1254,Z1254⟩,⟨(R u49 Z2514 49),Z6773,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3525,Z7631,Z3525,Z3525⟩⟩,⟨⟨Z349,(R (R Z5144 u78 78) u96 96),Z349,Z349⟩,⟨Z1712,(R (R Z6174 u82 82) u85 85),Z1712,Z1712⟩,⟨Z2764,(R (R Z6909 u70 70) u82 82),Z2764,Z2764⟩,Z3746⟩,⟨⟨Z585,(R (R (R Z5654 u93 93) u96 96) u102 102),Z585,Z585⟩,⟨(R Z1950 u40 40),Z6416,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z3049 127),Z7067,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4078 u96 96)⟩,⟨⟨(R u15 Z766 15),(R (R Z5818 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2287,Z6656,Z2287,Z2287⟩,⟨(R u127 Z3259 127),(R (R Z7285 u82 82) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R (R Z4666 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5000 u93 93),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1341,(R (R Z6036 u70 70) u82 82),Z1341,Z1341⟩,⟨(R u113 Z2538 113),Z6809,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3615,Z7742,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5172 u42 42) u78 78) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u100 Z1799 100),(R Z6212 u82 82),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2850 127),(R Z6970 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3810⟩,⟨⟨Z615,(R (R Z5723 u96 96) u102 102),Z615,Z615⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6482,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z3096,Z7171,Z3096,Z3096⟩,(R Z4178 u78 78)⟩,⟨⟨(R u20 Z924 20),(R (R Z5843 u42 42) u106 106),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2339,(R Z6695 u118 118),Z2339,Z2339⟩,⟨Z3317,Z7333,Z3317,Z3317⟩,(R (R Z4757 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5028 u102 102) u126 126),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1404,(R Z6088 u70 70),Z1404,Z1404⟩,⟨(R (R Z2593 u82 82) u118 118),Z6828,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3649,Z7773,Z3649,Z3649⟩⟩,⟨⟨(R Z481 u42 42),(R Z5462 u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6244,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2914 49),(R (R Z7007 u70 70) u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3854⟩,⟨⟨Z689,(R (R Z5742 u96 96) u126 126),Z689,Z689⟩,⟨(R Z2133 u106 106),(R Z6562 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3123,(R Z7215 u82 82),Z3123,Z3123⟩,(R Z4522 u96 96)⟩,⟨⟨(R u20 Z985 20),(R Z5870 u126 126),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2364,(R Z6721 u70 70),Z2364,Z2364⟩,⟨Z3393,(R Z7413 u85 85),Z3393,Z3393⟩,(R Z4853 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4898,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1162 88),Z5984,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2454,(R Z6755 u82 82),Z2454,Z2454⟩,⟨Z3464,(R Z7595 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R Z272 u22 22),Z5054,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1627 u24 24) u30 30),Z6147,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2695 u84 84),Z6882,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3725⟩,⟨⟨(R u79 Z555 79),(R Z5604 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1929,Z6291,Z1929,Z1929⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7041 u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,(R Z4006 u96 96)⟩,⟨⟨(R u79 Z750 79),(R (R (R (R Z5801 u42 42) u102 102) u106 106) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2261,Z6600,Z2261,Z2261⟩,⟨(R u63 Z3241 63),(R Z7252 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4642⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4959 u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1287 u93 93),Z6018,(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u113 Z2525 113),(R Z6777 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3542,Z7649,Z3542,Z3542⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5157 u78 78) u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6185 u82 82),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2778 u22 22),(R (R (R Z6915 u70 70) u82 82) u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3760⟩,⟨⟨Z590,(R (R Z5661 u93 93) u96 96),Z590,Z590⟩,⟨(R Z2002 u40 40),Z6438,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3061 127),Z7106,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4098⟩,⟨⟨(R u79 Z791 79),(R (R (R Z5822 u42 42) u106 106) u126 126),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2300,(R Z6667 u118 118),Z2300,Z2300⟩,⟨(R u63 Z3266 63),(R Z7289 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4678⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5006 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1369,(R Z6055 u70 70),Z1369,Z1369⟩,⟨(R u49 Z2543 49),Z6814,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3619,(R Z7746 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5176 u42 42) u78 78) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u100 Z1848 100),(R Z6220 u82 82),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2860,(R Z6979 u70 70),Z2860,Z2860⟩,Z3820⟩,⟨⟨(R u15 Z620 15),(R Z5727 u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z2095,Z6535,Z2095,Z2095⟩,⟨Z3109,(R Z7176 u82 82),Z3109,Z3109⟩,(R Z4422 u93 93)⟩,⟨⟨(R Z964 u84 84),(R (R Z5848 u42 42) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2343,(R Z6703 u118 118),Z2343,Z2343⟩,⟨Z3325,(R Z7341 u118 118),Z3325,Z3325⟩,(R Z4765 u78 78)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z5034,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u20 Z1414 20),(R Z6092 u70 70),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2598 49),Z6848,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3668,(R Z7810 u118 118),Z3668,Z3668⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z5477 u102 102),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1875,Z6255,Z1875,Z1875⟩,⟨(R u49 Z2929 49),(R Z7013 u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3864⟩,⟨⟨(R Z696 u30 30),(R Z5747 u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2191,Z6567,Z2191,Z2191⟩,⟨(R u63 Z3137 63),(R Z7221 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4538 u96 96)⟩,⟨⟨(R (R u20 Z992 20) u24 24),Z5930,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R Z2374 u42 42),(R Z6726 u70 70),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3399,(R Z7431 u85 85),Z3399,Z3399⟩,(R Z4857 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4902 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5994,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2479 u40 40),(R Z6761 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3489,Z7619,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5116 u78 78) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6156,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6889 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3730⟩,⟨⟨Z565,(R (R (R Z5618 u42 42) u102 102) u106 106),Z565,Z565⟩,⟨Z1933,(R Z6314 u85 85),Z1933,Z1933⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z7049 u82 82),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,Z4026⟩,⟨⟨(R u79 Z757 79),(R Z5805 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6615,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3249 127),(R Z7256 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4653 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z4965 u126 126),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z6023 u118 118),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u113 Z2529 113),(R Z6783 u85 85),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3575,Z7679,Z3575,Z3575⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z5161 u78 78) u102 102),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1782,(R Z6195 u82 82),Z1782,Z1782⟩,⟨(R u63 Z2815 63),(R Z6922 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3764⟩,⟨⟨Z605,(R Z5702 u93 93),Z605,Z605⟩,⟨(R u104 Z2009 104),Z6454,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3073,Z7117,Z3073,Z3073⟩,(R Z4118 u126 126)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5832,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2317,Z6676,Z2317,Z2317⟩,⟨(R u63 Z3270 63),(R Z7295 u85 85),(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z4714⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5011 u96 96) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1389,(R Z6064 u70 70),Z1389,Z1389⟩,⟨(R u49 Z2547 49),Z6819,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3635,Z7759,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z449 65),(R Z5187 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u100 Z1853 100),(R (R Z6227 u82 82) u118 118),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6995 u70 70),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3829⟩,⟨⟨(R u15 Z633 15),(R (R Z5731 u96 96) u126 126),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z2105 u42 42),Z6548,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3113,(R Z7183 u82 82),Z3113,Z3113⟩,Z4454⟩,⟨⟨Z969,(R (R (R Z5852 u42 42) u106 106) u126 126),Z969,Z969⟩,⟨Z2350,Z6708,Z2350,Z2350⟩,⟨Z3351,(R Z7360 u118 118),Z3351,Z3351⟩,(R Z4827 u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5038 u42 42) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1436 90),(R Z6104 u82 82),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2633 113),Z6859,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3683,Z7816,Z3683,Z3683⟩⟩,⟨⟨Z512,(R (R Z5490 u42 42) u106 106),Z512,Z512⟩,⟨Z1893,Z6264,Z1893,Z1893⟩,⟨(R u113 Z2943 113),(R (R Z7025 u70 70) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3874⟩,⟨⟨(R u15 Z731 15),(R (R Z5752 u96 96) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2218,Z6579,Z2218,Z2218⟩,⟨(R (R Z3175 u93 93) u126 126),(R (R Z7225 u82 82) u118 118),(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩,(R (R Z4550 u96 96) u126 126)⟩,⟨⟨Z1037,Z5959,Z1037,Z1037⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R Z6730 u70 70),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨Z3418,(R Z7480 u85 85),Z3418,Z3418⟩,(R Z4873 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4882 u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1129,Z5966,Z1129,Z1129⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6746 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3437,Z7577,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z233 65),Z5043,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1471 u30 30),Z6130,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u20 Z2654 20),Z6874,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3699,(R Z7846 u118 118),Z3699,Z3699⟩⟩,⟨⟨(R u15 Z531 15),Z5503,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1912,Z6278,Z1912,Z1912⟩,⟨(R u113 Z2958 113),(R (R Z7032 u70 70) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3882⟩,⟨⟨(R u79 Z743 79),(R Z5793 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2238,Z6588,Z2238,Z2238⟩,⟨(R Z3200 u30 30),(R Z7232 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩,(R Z4606 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4914 u42 42) u78 78) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1247,Z6006,Z1247,Z1247⟩,⟨(R u49 Z2509 49),Z6769,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3510,Z7627,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R (R Z5141 u42 42) u78 78) u96 96) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6168,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z6904 u70 70) u82 82),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3739⟩,⟨⟨Z579,(R (R Z5634 u42 42) u106 106),Z579,Z579⟩,⟨Z1944,Z6409,Z1944,Z1944⟩,⟨(R u63 Z3037 63),Z7055,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4050 u78 78)⟩,⟨⟨(R u15 Z763 15),(R Z5814 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2278,(R Z6624 u118 118),Z2278,Z2278⟩,⟨(R u127 Z3255 127),(R Z7271 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R (R Z4662 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4989,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1330 90),(R Z6032 u70 70),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2534 113),(R Z6792 u85 85),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3596,(R Z7687 u118 118),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z408 1),(R Z5168 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1788 u36 36),(R Z6202 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2837 127),(R (R Z6943 u70 70) u85 85),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3774⟩,⟨⟨Z612,(R (R Z5720 u96 96) u102 102),Z612,Z612⟩,⟨(R u104 Z2064 104),Z6472,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3088,(R Z7165 u118 118),Z3088,Z3088⟩,(R (R (R Z4162 u42 42) u78 78) u106 106)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5840 u42 42) u106 106),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2329,Z6688,Z2329,Z2329⟩,⟨(R u127 Z3295 127),Z7322,(R u127 Z3295 127),(R u127 Z3295 127)⟩,(R Z4740 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5025 u102 102),Z141,Z141⟩,⟨(R u20 Z1399 20),(R Z6080 u70 70),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2569 113),Z6825,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3644,(R Z7766 u118 118),Z3644,Z3644⟩⟩,⟨⟨Z460,(R Z5456 u96 96),Z460,Z460⟩,⟨(R u100 Z1859 100),(R Z6234 u85 85),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7000 u70 70),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3847⟩,⟨⟨Z676,(R (R (R (R Z5737 u42 42) u96 96) u106 106) u126 126),Z676,Z676⟩,⟨Z2122,Z6558,Z2122,Z2122⟩,⟨Z3120,(R (R Z7190 u82 82) u85 85),Z3120,Z3120⟩,(R (R (R Z4486 u42 42) u93 93) u106 106)⟩,⟨⟨(R u20 Z979 20),(R Z5861 u126 126),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2358,(R Z6715 u70 70),Z2358,Z2358⟩,⟨Z3375,(R Z7395 u118 118),Z3375,Z3375⟩,(R Z4846 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4886 u42 42) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1153 u24 24),Z5978,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6751 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3460,Z7592,Z3460,Z3460⟩⟩,⟨⟨Z262,Z5051,Z262,Z262⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6136,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 Z2681 100),(R Z6879 u118 118),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3706⟩,⟨⟨(R u79 Z545 79),(R (R Z5599 u96 96) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1920 u102 102),(R Z6286 u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2986 u42 42),(R Z7037 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R (R Z3947 u42 42) u106 106)⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5798 u42 42) u102 102) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2248,(R Z6595 u118 118),Z2248,Z2248⟩,⟨(R u63 Z3238 63),(R (R Z7236 u82 82) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R (R Z4624 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4919 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1259 u26 26),Z6014,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2515 49),Z6774,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3536,(R Z7632 u118 118),Z3536,Z3536⟩⟩,⟨⟨Z353,(R (R Z5145 u78 78) u96 96),Z353,Z353⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R Z6176 u82 82) u85 85),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2767,(R (R Z6912 u70 70) u82 82),Z2767,Z2767⟩,Z3756⟩,⟨⟨Z586,(R (R Z5655 u93 93) u96 96),Z586,Z586⟩,⟨Z1977,Z6428,Z1977,Z1977⟩,⟨(R u127 Z3050 127),(R Z7079 u85 85),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4090⟩,⟨⟨(R u15 Z767 15),(R (R Z5819 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z2288 100),Z6660,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u127 Z3263 127),(R Z7286 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R (R Z4668 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5003 u96 96) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1362,(R Z6038 u70 70),Z1362,Z1362⟩,⟨(R u113 Z2540 113),Z6810,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3616,Z7743,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5173 u42 42) u78 78) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u100 Z1800 100),(R Z6215 u82 82),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2852 127),(R Z6972 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3813⟩,⟨⟨Z616,(R (R (R Z5724 u96 96) u102 102) u126 126),Z616,Z616⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6484,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z3099,(R Z7172 u118 118),Z3099,Z3099⟩,(R Z4182 u78 78)⟩,⟨⟨(R u20 Z926 20),(R (R Z5845 u42 42) u106 106),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2340,(R Z6696 u118 118),Z2340,Z2340⟩,⟨Z3318,Z7334,Z3318,Z3318⟩,(R (R Z4759 u78 78) u102 102)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5029 u42 42) u106 106),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u20 Z1411 20),(R Z6089 u70 70),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2594,Z6840,Z2594,Z2594⟩,⟨Z3651,(R Z7774 u118 118),Z3651,Z3651⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z5463 u96 96) u126 126),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u100 Z1868 100),Z6246,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2920 49),(R Z7010 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3855⟩,⟨⟨Z693,(R Z5744 u96 96),Z693,Z693⟩,⟨(R Z2134 u106 106),(R Z6563 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3124,(R Z7217 u82 82),Z3124,Z3124⟩,(R (R (R Z4526 u42 42) u96 96) u106 106)⟩,⟨⟨(R u20 Z986 20),(R Z5871 u126 126),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2368,(R Z6722 u70 70),Z2368,Z2368⟩,⟨Z3394,(R Z7420 u85 85),Z3394,Z3394⟩,(R Z4854 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4899,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1165 88),Z5990,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2476 u40 40),(R Z6756 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3465,Z7596,Z3465,Z3465⟩⟩,⟨⟨Z300,(R Z5055 u126 126),Z300,Z300⟩,⟨(R (R Z1628 u24 24) u30 30),Z6148,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2700,(R Z6883 u118 118),Z2700,Z2700⟩,Z3726⟩,⟨⟨(R u79 Z556 79),(R Z5606 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1930,Z6292,Z1930,Z1930⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z7043 u82 82),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,(R Z4014 u102 102)⟩,⟨⟨(R u79 Z751 79),(R Z5802 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6608,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u63 Z3244 63),(R Z7253 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z4646 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4960,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z6019,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u113 Z2526 113),Z6778,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3553,(R Z7650 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R (R Z5158 u42 42) u78 78) u102 102) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1737 u42 42),(R Z6186 u82 82),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2806,(R (R Z6916 u70 70) u82 82),Z2806,Z2806⟩,Z3761⟩,⟨⟨Z593,(R (R (R Z5662 u93 93) u96 96) u126 126),Z593,Z593⟩,⟨(R u104 Z2004 104),Z6440,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3062 127),Z7108,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4100⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5824,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z2302,(R Z6668 u118 118),Z2302,Z2302⟩,⟨(R u63 Z3267 63),(R (R Z7290 u82 82) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4686⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5008 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1375,(R Z6056 u70 70),Z1375,Z1375⟩,⟨(R u49 Z2544 49),Z6815,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3620,Z7747,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5177 u42 42) u78 78) u106 106) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z6222 u82 82),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2870,(R (R Z6980 u70 70) u118 118),Z2870,Z2870⟩,Z3823⟩,⟨⟨(R u15 Z621 15),(R Z5728 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2096,Z6536,Z2096,Z2096⟩,⟨Z3110,(R Z7178 u82 82),Z3110,Z3110⟩,(R Z4426 u96 96)⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5849 u42 42) u106 106) u126 126),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2344,(R Z6704 u118 118),Z2344,Z2344⟩,⟨Z3326,Z7342,Z3326,Z3326⟩,(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z5035 u126 126),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u90 Z1423 90),(R (R Z6096 u70 70) u118 118),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2610 49),Z6852,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3677,Z7812,Z3677,Z3677⟩⟩,⟨⟨(R u90 Z488 90),Z5484,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1885,Z6256,Z1885,Z1885⟩,⟨(R u49 Z2930 49),(R (R Z7014 u70 70) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3866⟩,⟨⟨(R Z697 u30 30),(R Z5748 u96 96),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2198,Z6568,Z2198,Z2198⟩,⟨(R u63 Z3140 63),(R Z7222 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4539 u96 96)⟩,⟨⟨(R (R u20 Z993 20) u24 24),Z5942,(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u126 126),(R Z6727 u70 70),(R (R (R Z2395 u102 102) u106 106) u126 126),(R (R (R Z2395 u102 102) u106 106) u126 126)⟩,⟨Z3405,(R Z7449 u85 85),Z3405,Z3405⟩,(R (R Z4858 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4903 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5996,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u104 Z2491 104),(R (R Z6762 u82 82) u118 118),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3491,Z7620,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z5120 u42 42) u78 78) u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6159,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2712 49),(R Z6891 u70 70),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3733⟩,⟨⟨Z569,(R Z5619 u102 102),Z569,Z569⟩,⟨Z1934,(R Z6316 u85 85),Z1934,Z1934⟩,⟨Z3018,(R Z7050 u82 82),Z3018,Z3018⟩,Z4034⟩,⟨⟨(R u15 Z759 15),(R Z5807 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2274,Z6616,Z2274,Z2274⟩,⟨(R u127 Z3250 127),(R Z7262 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R Z4656 u42 42) u106 106)⟩⟩,⟨⟨⟨Z88,(R Z4980 u96 96),Z88,Z88⟩,⟨(R u94 (R u90 Z1321 90) 94),Z6026,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u113 Z2530 113),(R Z6787 u85 85),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3589,(R Z7680 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z5162 u78 78) u102 102),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1783,(R Z6196 u82 82),Z1783,Z1783⟩,⟨(R u63 Z2824 63),(R Z6924 u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3765⟩,⟨⟨Z606,(R Z5703 u93 93),Z606,Z606⟩,⟨Z2029,Z6455,Z2029,Z2029⟩,⟨Z3082,Z7134,Z3082,Z3082⟩,(R Z4138 u78 78)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5833,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2318,Z6679,Z2318,Z2318⟩,⟨(R u63 Z3271 63),(R Z7297 u85 85),(R u63 Z3271 63),(R u63 Z3271 63)⟩,Z4722⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5021 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1390,(R Z6067 u70 70),Z1390,Z1390⟩,⟨(R u49 Z2548 49),Z6820,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3637,Z7760,Z3637,Z3637⟩⟩,⟨⟨(R u65 Z450 65),(R Z5188 u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u100 Z1854 100),(R (R Z6228 u82 82) u118 118),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6996 u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3830⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5732 u42 42) u96 96) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z2107 u42 42),Z6551,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3115,(R Z7184 u82 82),Z3115,Z3115⟩,Z4458⟩,⟨⟨(R u20 Z972 20),Z5853,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2351,(R Z6711 u118 118),Z2351,Z2351⟩,⟨Z3352,Z7361,Z3352,Z3352⟩,(R Z4829 u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5039 u42 42) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1445 u84 84) u96 96),Z6106,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2634 113),Z6860,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3684,(R Z7817 u118 118),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5491 u42 42) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1894,Z6270,Z1894,Z1894⟩,⟨(R u113 Z2946 113),(R Z7027 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3875⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5789 u42 42) u102 102) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2219,Z6580,Z2219,Z2219⟩,⟨Z3182,(R Z7226 u82 82),Z3182,Z3182⟩,(R Z4590 u102 102)⟩,⟨⟨Z1038,Z5960,Z1038,Z1038⟩,⟨(R (R (R (R Z2399 u78 78) u102 102) u106 106) u126 126),(R Z6731 u82 82),(R (R (R (R Z2399 u78 78) u102 102) u106 106) u126 126),(R (R (R (R Z2399 u78 78) u102 102) u106 106) u126 126)⟩,⟨Z3420,(R Z7483 u85 85),Z3420,Z3420⟩,(R Z4874 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4883 u42 42) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1141,Z5968,Z1141,Z1141⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6747,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3452,Z7588,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z238 65),Z5044,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6131,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u20 Z2656 20),Z6875,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3701,(R Z7848 u118 118),Z3701,Z3701⟩⟩,⟨⟨(R u79 Z539 79),Z5504,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1917,Z6280,Z1917,Z1917⟩,⟨Z2965,(R (R Z7034 u70 70) u118 118),Z2965,Z2965⟩,Z3885⟩,⟨⟨(R u79 Z744 79),(R Z5794 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2240,Z6591,Z2240,Z2240⟩,⟨(R Z3201 u30 30),(R Z7233 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R (R Z4618 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4915 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1248,Z6007,Z1248,Z1248⟩,⟨(R u49 Z2510 49),Z6770,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3517,Z7629,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5142 u78 78) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6170 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2755,(R (R Z6905 u70 70) u82 82),Z2755,Z2755⟩,Z3741⟩,⟨⟨Z580,(R (R Z5635 u42 42) u106 106),Z580,Z580⟩,⟨(R Z1945 u40 40),Z6410,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z3042,Z7058,Z3042,Z3042⟩,Z4070⟩,⟨⟨(R u15 Z764 15),(R (R Z5815 u102 102) u126 126),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z2285 100),Z6628,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u127 Z3257 127),(R Z7283 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R (R Z4663 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4990 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R Z6034 u70 70) u82 82),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u113 Z2536 113),Z6806,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3613,Z7733,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z411 1),(R Z5169 u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1789 u36 36),(R Z6203 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2841 127),(R Z6961 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3793⟩,⟨⟨Z613,(R (R Z5721 u96 96) u102 102),Z613,Z613⟩,⟨(R u104 Z2065 104),Z6476,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3091,Z7166,Z3091,Z3091⟩,(R Z4166 u78 78)⟩,⟨⟨Z917,(R (R Z5841 u42 42) u106 106),Z917,Z917⟩,⟨Z2330,Z6691,Z2330,Z2330⟩,⟨(R u127 Z3296 127),(R Z7330 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩,(R (R Z4744 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z5026 u102 102),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u20 Z1402 20),(R Z6083 u70 70),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2570 113),Z6826,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3645,Z7767,Z3645,Z3645⟩⟩,⟨⟨Z470,(R (R (R Z5457 u42 42) u96 96) u106 106),Z470,Z470⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z6236 u85 85),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7001 u70 70),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3848⟩,⟨⟨Z678,(R Z5739 u96 96),Z678,Z678⟩,⟨(R Z2130 u106 106),Z6559,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3121,(R (R Z7197 u82 82) u85 85),Z3121,Z3121⟩,(R (R Z4510 u93 93) u126 126)⟩,⟨⟨(R u20 Z980 20),(R Z5862 u126 126),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2362,(R Z6718 u70 70),Z2362,Z2362⟩,⟨Z3378,Z7396,Z3378,Z3378⟩,(R Z4851 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4887 u42 42) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1154 u24 24),Z5982,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6752 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3462,Z7593,Z3462,Z3462⟩⟩,⟨⟨(R Z268 u22 22),Z5052,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6139,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2687 100),Z6880,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3719⟩,⟨⟨(R u79 Z550 79),(R Z5600 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1922 u102 102),(R Z6288 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2987 u26 26),(R (R Z7038 u82 82) u85 85),(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R Z3978 u78 78)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5799 u42 42) u102 102) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2249,(R Z6596 u118 118),Z2249,Z2249⟩,⟨(R u63 Z3239 63),(R Z7237 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4634⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4920 u78 78) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1260 u26 26),Z6015,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2518 49),Z6775,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3538,Z7647,Z3538,Z3538⟩⟩,⟨⟨Z354,(R (R Z5146 u78 78) u96 96),Z354,Z354⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z6182 u82 82),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R Z2775 u22 22),(R (R Z6913 u70 70) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3758⟩,⟨⟨Z587,(R (R (R (R Z5656 u42 42) u93 93) u96 96) u106 106),Z587,Z587⟩,⟨Z1990,Z6432,Z1990,Z1990⟩,⟨(R u127 Z3051 127),(R Z7081 u85 85),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4094 u42 42) u106 106)⟩,⟨⟨(R u15 Z768 15),(R (R Z5820 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2291 u106 106),Z6663,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3264,(R Z7287 u82 82),Z3264,Z3264⟩,(R (R (R Z4670 u42 42) u106 106) u126 126)⟩⟩,⟨⟨⟨Z113,(R Z5004 u96 96),Z113,Z113⟩,⟨Z1364,(R Z6040 u70 70),Z1364,Z1364⟩,⟨Z2541,Z6812,Z2541,Z2541⟩,⟨Z3617,Z7744,Z3617,Z3617⟩⟩,⟨⟨Z429,(R (R (R Z5174 u42 42) u78 78) u106 106),Z429,Z429⟩,⟨Z1817,(R Z6216 u82 82),Z1817,Z1817⟩,⟨Z2855,(R Z6977 u70 70),Z2855,Z2855⟩,Z3816⟩,⟨⟨Z617,(R (R (R Z5725 u42 42) u96 96) u106 106),Z617,Z617⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6488 u118 118),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z3106,(R (R Z7173 u82 82) u85 85),Z3106,Z3106⟩,(R (R Z4186 u78 78) u126 126)⟩,⟨⟨Z936,(R (R (R Z5846 u42 42) u106 106) u126 126),Z936,Z936⟩,⟨Z2341,Z6700,Z2341,Z2341⟩,⟨Z3320,Z7335,Z3320,Z3320⟩,(R (R (R Z4761 u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨Z172,Z5030,Z172,Z172⟩,⟨(R u20 Z1412 20),(R Z6090 u70 70),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2595 49),Z6844,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3661,(R Z7794 u118 118),Z3661,Z3661⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R (R Z5474 u42 42) u102 102) u106 106),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1871,Z6248,Z1871,Z1871⟩,⟨(R u49 Z2921 49),(R Z7011 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3860⟩,⟨⟨(R Z694 u30 30),(R Z5745 u96 96),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2135,(R Z6564 u118 118),Z2135,Z2135⟩,⟨(R u63 Z3127 63),(R Z7218 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4530 u96 96)⟩,⟨⟨(R u20 Z990 20),(R Z5872 u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z2369 u42 42),(R Z6723 u70 70),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3395,(R Z7422 u85 85),Z3395,Z3395⟩,(R Z4855 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4900 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1174,Z5991,Z1174,Z1174⟩,⟨Z2477,(R Z6759 u82 82),Z2477,Z2477⟩,⟨Z3467,Z7602,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z302 15),(R Z5056 u126 126),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1629 u30 30),Z6151,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2701 49),(R (R Z6884 u70 70) u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3727⟩,⟨⟨(R u79 Z557 79),(R (R Z5607 u96 96) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1931,(R Z6304 u85 85),Z1931,Z1931⟩,⟨(R u90 Z2995 90),(R Z7045 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4018⟩,⟨⟨(R u79 Z752 79),(R Z5803 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6611,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3247 63),(R Z7254 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4650 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4962,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1317 90),Z6020,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2527 113),(R Z6780 u85 85),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3560,Z7651,Z3560,Z3560⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5159 u78 78) u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6188 u82 82),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u63 Z2808 63),(R Z6919 u70 70),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3762⟩,⟨⟨Z599,(R (R (R (R Z5673 u42 42) u93 93) u102 102) u106 106),Z599,Z599⟩,⟨(R u104 Z2006 104),(R Z6444 u118 118),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3063 127),Z7115,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4106⟩,⟨⟨Z811,Z5826,Z811,Z811⟩,⟨Z2303,Z6672,Z2303,Z2303⟩,⟨(R u63 Z3268 63),(R Z7291 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R Z4690 u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5009 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1376,(R Z6062 u70 70),Z1376,Z1376⟩,⟨(R u49 Z2545 49),(R Z6816 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3632,Z7756,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z446 65),(R Z5178 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6224 u82 82),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2880 u40 40),(R Z6992 u70 70),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3826⟩,⟨⟨(R u15 Z622 15),(R Z5729 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2099,Z6540,Z2099,Z2099⟩,⟨Z3111,(R Z7179 u82 82),Z3111,Z3111⟩,(R Z4434 u102 102)⟩,⟨⟨(R Z966 u84 84),(R (R Z5850 u42 42) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2347,Z6706,Z2347,Z2347⟩,⟨Z3327,Z7354,Z3327,Z3327⟩,(R (R Z4767 u78 78) u126 126)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5036 u42 42) u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u90 Z1424 90),(R Z6099 u70 70),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2624 113),Z6857,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3680,(R Z7813 u118 118),Z3680,Z3680⟩⟩,⟨⟨(R u90 Z499 90),Z5486,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1886,Z6258,Z1886,Z1886⟩,⟨(R u49 Z2932 49),(R Z7015 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3868⟩,⟨⟨(R u15 Z726 15),(R (R Z5749 u96 96) u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2210,Z6571,Z2210,Z2210⟩,⟨(R u127 Z3162 127),(R Z7223 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4542 u96 96)⟩,⟨⟨(R (R u20 Z995 20) u24 24),(R Z5954 u70 70),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),(R Z6728 u70 70),(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨Z3412,(R Z7450 u85 85),Z3412,Z3412⟩,(R (R (R Z4869 u42 42) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4908 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5998,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u104 Z2494 104),(R Z6763 u82 82),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3493,Z7623,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z317 15),(R Z5125 u78 78),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6160,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6898 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3735⟩,⟨⟨Z573,(R Z5621 u102 102),Z573,Z573⟩,⟨Z1941,(R Z6332 u85 85),Z1941,Z1941⟩,⟨(R u63 Z3024 63),(R (R Z7051 u82 82) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4038⟩,⟨⟨(R u15 Z760 15),(R Z5811 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2275,Z6619,Z2275,Z2275⟩,⟨(R u127 Z3251 127),(R Z7267 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R Z4657 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4982 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1324 90),Z6027,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2531 113),(R Z6788 u85 85),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3591,Z7682,Z3591,Z3591⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z5163 u78 78) u102 102),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1785,(R Z6198 u82 82),Z1785,Z1785⟩,⟨(R u63 Z2826 63),(R Z6929 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3767⟩,⟨⟨Z607,(R (R Z5717 u96 96) u102 102),Z607,Z607⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6456,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z3085,Z7136,Z3085,Z3085⟩,(R (R Z4146 u78 78) u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5834 u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2319,Z6680,Z2319,Z2319⟩,⟨(R u63 Z3272 63),(R Z7304 u85 85),(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R Z4726 u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5022 u42 42) u102 102) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1392,(R Z6068 u70 70),Z1392,Z1392⟩,⟨(R u49 Z2549 49),Z6821,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3639,(R Z7761 u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5189 u78 78) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z6230 u82 82),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6997 u70 70),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3831⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5734 u42 42) u96 96) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z2108 u42 42),Z6552,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3117,(R Z7185 u82 82),Z3117,Z3117⟩,Z4462⟩,⟨⟨(R u20 Z973 20),Z5857,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2352,(R Z6712 u118 118),Z2352,Z2352⟩,⟨Z3353,(R Z7375 u118 118),Z3353,Z3353⟩,Z4836⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5040 u42 42) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1464,Z6108,Z1464,Z1464⟩,⟨(R u113 Z2635 113),(R Z6861 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3686,(R Z7835 u118 118),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5493 u42 42) u106 106) u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1896,Z6272,Z1896,Z1896⟩,⟨(R u113 Z2947 113),(R Z7028 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3879⟩,⟨⟨(R u15 Z735 15),(R Z5790 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2231,Z6583,Z2231,Z2231⟩,⟨Z3188,(R Z7228 u82 82),Z3188,Z3188⟩,(R (R (R Z4593 u42 42) u102 102) u106 106)⟩,⟨⟨(R Z1045 u22 22),(R Z5962 u82 82),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R (R (R Z2400 u78 78) u102 102) u106 106) u126 126),(R Z6733 u85 85),(R (R (R (R Z2400 u78 78) u102 102) u106 106) u126 126),(R (R (R (R Z2400 u78 78) u102 102) u106 106) u126 126)⟩,⟨Z3432,(R Z7487 u85 85),Z3432,Z3432⟩,(R (R Z4875 u102 102) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21464 ok21464)
