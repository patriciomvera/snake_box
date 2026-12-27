import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s32467 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326229) (lf 7231862342004387381256) (lf 90117)) (node (lf 85837127663780156267462668) (lf 1116991671687995444) (lf 1098976173398556722) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 1116994970222805032) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 1004410478438940684) (lf 1876163) (lf 1876163))) (node (node (lf 1677860873) (lf 3375433) (lf 8117513223126915891208) (lf 1677860873)) (node (lf 417827) (lf 6641512492847125954576) (lf 417827) (lf 417827)) (node (lf 4765294601) (lf 1117004865827602476) (lf 4765294601) (lf 4765294601)) (node (lf 2056427) (lf 1004413778584485924) (lf 2056427) (lf 2056427))) (node (node (lf 9731956871) (lf 3441021) (lf 828755799856988180) (lf 9731956871)) (node (lf 1351112876580175884) (lf 123155503185944) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 1071978770998050958) (lf 1008923976758116410) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936103172250681444) (lf 122608164470844) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1677910023) (lf 981870486713819164) (lf 891802891542118436) (lf 1677910023)) (node (lf 134702859460757) (lf 810733699129049116) (lf 134702859460757) (lf 134702859460757)) (node (lf 2040033) (lf 105013293342740) (lf 2040033) (lf 2040033)) (node (lf 14020102025499227619388) (lf 122609103142986) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1335435) (lf 3260709) (lf 828755799051681800) (lf 1335435)) (node (lf 6936696433977169445004) (lf 981886984287633466) (lf 1044946176573243466) (lf 6936696433977169445004)) (node (lf 103916332548252) (lf 123159664312360) (lf 103916332548252) (lf 103916332548252)) (node (lf 7047258149) (lf 1044957718492545036) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033517067) (lf 3195219) (lf 738667310071709708) (lf 5033517067)) (node (lf 125355399856260) (lf 1116971880478474256) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291179273090748661770) (lf 123156979777582) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 105015709843494) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 783715955024183312) (lf 8560136008302017871892) (lf 9731956877)) (node (lf 16107552912) (lf 1008906382290108440) (lf 16107552912) (lf 16107552912)) (node (lf 50033618214931) (lf 131956428636224) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130803) (lf 134153237889140) (lf 16712130803) (lf 16712130803))) (node (node (lf 1253401) (lf 10939269160) (lf 882806693175001126) (lf 1253401)) (node (lf 135802102669479) (lf 1116978477548437532) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 1004392885984198664) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 134148203995216) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9463472261) (lf 3408175) (lf 909828288926007304) (lf 9463472261)) (node (lf 86441664369572614215221262) (lf 136352529055808) (lf 1044938474622943292) (lf 86441664369572614215221262)) (node (lf 565315) (lf 95661806960684) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 1004410478975811604) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957921293) (lf 3244381) (lf 891813890684928012) (lf 24740957921293)) (node (lf 127005875298439) (lf 963849490866372624) (lf 127005875298439) (lf 127005875298439)) (node (lf 51132727140427) (lf 1008918478797242420) (lf 51132727140427) (lf 51132727140427)) (node (lf 1974385) (lf 1044957720237375526) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 107212584583192) (lf 8117315080136474017828) (lf 12013723795)) (node (lf 8929061901273753084066) (lf 927825094444171288) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443482323) (lf 123158993535052) (lf 16443482323) (lf 16443482323)) (node (lf 1693423836756623464) (lf 891820484734795844) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 10268876937) (lf 100060054863916) (lf 801734197529428010) (lf 10268876937)) (node (lf 1116994424628740248) (lf 9150666010240467468316) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15101305051) (lf 1004413776705437704) (lf 15101305051) (lf 15101305051)) (node (lf 8658067577) (lf 1099005860212703327) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764917767) (lf 3473723) (lf 9002893888271801679880) (lf 4764917767)) (node (lf 2214830105) (lf 123159665205334) (lf 8117477228414757322822) (lf 2214830105)) (node (lf 5839118407) (lf 963870381587218476) (lf 5839118407) (lf 5839118407)) (node (lf 8121032805) (lf 1098959680724262932) (lf 8121032805) (lf 8121032805))) (node (node (lf 702640716170477700) (lf 3277173) (lf 8117477196528920117260) (lf 702640716170477700)) (node (lf 58827831877675) (lf 1008926172962832400) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832738501) (lf 100063880151094) (lf 14832738501) (lf 14832738501)) (node (lf 7852679219) (lf 1044957720505810986) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268876947) (lf 123158389784600) (lf 846777896021753892) (lf 10268876947)) (node (lf 101716973740197) (lf 981870486713860124) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248573974) (lf 8855419057754612645974) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445854497302812360888) (lf 1044957722250641476) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627475) (lf 107214061174830) (lf 1044928579018293290) (lf 12550627475)) (node (lf 138001260109979) (lf 819750793317302312) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 860268902083624972) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 6124985639985762959368) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 286739) (lf 3490073) (lf 7748371176069194350600) (lf 286739)) (node (lf 103914386186381) (lf 100066497396790) (lf 103366441697340) (lf 103914386186381)) (node (lf 35738221912093) (lf 15032909864) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892547) (lf 909804096918732812) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432581) (lf 3244363) (lf 9003001974662858768392) (lf 84122371432581)) (node (lf 1466531) (lf 1008889889078575120) (lf 1466531) (lf 1466531)) (node (lf 7047094341) (lf 1117010363385823276) (lf 7047094341) (lf 7047094341)) (node (lf 16040943787) (lf 945860936114782244) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706443) (lf 3359103) (lf 7305712375291212873748) (lf 13892706443)) (node (lf 11142328850567594819598) (lf 83567179038744) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843434573) (lf 927853678659469376) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712114419) (lf 122608835559494) (lf 16712114419) (lf 16712114419))) (node (node (lf 5838659591) (lf 123158389817372) (lf 945846087204864036) (lf 5838659591)) (node (lf 9002857885867424759956) (lf 810733703155580956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136354475983000) (lf 107764958093380) (lf 136354475983000) (lf 136354475983000)) (node (lf 14020102025498824769596) (lf 1044946171204460618) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 7453250292487068925960) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 112163272884288) (lf 134152767570000) (lf 8117414155484147122316)) (node (lf 516155) (lf 123159932780584) (lf 516155) (lf 516155)) (node (lf 1908965) (lf 860277698713649172) (lf 1908965) (lf 1908965))) (node (node (lf 13624254603) (lf 3342675) (lf 6936723446222775697420) (lf 13624254603)) (node (lf 30239724216359) (lf 7527082309176361648144) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509478091) (lf 123156980269102) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584210991) (lf 882810541465698342) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715085) (lf 918841536031588368) (lf 9002893894868871446548) (lf 10805715085)) (node (lf 32439284424723) (lf 927825091357048856) (lf 32439284424723) (lf 32439284424723)) (node (lf 12470512453668770955282) (lf 131949717749824) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880279) (lf 1004410481660166204) (lf 16577880279) (lf 16577880279))) (node (node (lf 1261025489527685128) (lf 117660831105064) (lf 1044936279760633894) (lf 1261025489527685128)) (node (lf 7010591510958326464662) (lf 1008918477186629660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 860285394489851912) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 1004423677276291154) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10000375941) (lf 3162419) (lf 1044936277747367944) (lf 10000375941)) (node (lf 1564833) (lf 963882483530252364) (lf 9003056046445689634876) (lf 1564833)) (node (lf 1614019) (lf 837768490630152236) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 1004413777510744084) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 1098979473544347660) (lf 81000833945388945089052676)) (node (lf 1035927981061849222) (lf 7896125277042280857616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132458688525) (lf 9150512901047276126260) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200723024) (lf 860290894329774122) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 14161436819) (lf 878300893584719896) (lf 6936741473815424745508) (lf 14161436819)) (node (lf 1482805) (lf 1008926173499703320) (lf 1482805) (lf 1482805)) (node (lf 1810629) (lf 8855401038958056620110) (lf 1810629) (lf 1810629)) (node (lf 16712130793) (lf 1004413780731969604) (lf 16712130793) (lf 16712130793))) (node (node (lf 12416458905) (lf 10939269164) (lf 101166478917674) (lf 12416458905)) (node (lf 33539064487979) (lf 100059182366760) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853149) (lf 945860934235734024) (lf 14832853149) (lf 14832853149)) (node (lf 8658034753) (lf 6124949611188743929864) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 8117459179931387346952) (lf 11208302727)) (node (lf 4362346521) (lf 117660831416406) (lf 1044943972181082182) (lf 4362346521)) (node (lf 56630687883271) (lf 927843783054671916) (lf 56630687883271) (lf 56630687883271)) (node (lf 8121032745) (lf 860280998322323492) (lf 8121032745) (lf 8121032745))) (node (node (lf 918820095354028164) (lf 3375481) (lf 1098955282677628940) (lf 918820095354028164)) (node (lf 102816082649227) (lf 702645107438092312) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695823) (lf 1008926175512969270) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 882810542271004722) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657349) (lf 107212585271320) (lf 990893084097871908) (lf 86321931657349)) (node (lf 103915996995733) (lf 85770228793372) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134423) (lf 1117015867252473942) (lf 14430134423) (lf 14430134423)) (node (lf 8255332411) (lf 1004413780866187334) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698373275) (lf 981880387217866798) (lf 846774591849726002) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 837768490630152232) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101304993) (lf 1004392886252634124) (lf 15101304993) (lf 15101304993)) (node (lf 3244301) (lf 6936642379230459625480) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 6272640657369000624136) (lf 1204357)) (node (lf 103914654638229) (lf 123158390030390) (lf 891820490707484740) (lf 103914654638229)) (node (lf 68723570810925) (lf 963882476215304232) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925283) (lf 122604942393356) (lf 1925283) (lf 1925283))) (node (node (lf 83572078723204) (lf 3457357) (lf 7231790286609372577804) (lf 83572078723204)) (node (lf 55528357437477) (lf 7526974222785304559632) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477237857751449608) (lf 136354475212844) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16175161549) (lf 1044940127917113380) (lf 16175161549) (lf 16175161549))) (node (node (lf 7600842263877932630150) (lf 3473791) (lf 846777894948012052) (lf 7600842263877932630150)) (node (lf 11745419407) (lf 123155503218712) (lf 11745419407) (lf 11745419407)) (node (lf 62127843434513) (lf 123159127375936) (lf 62127843434513) (lf 62127843434513)) (node (lf 136905641205941) (lf 14966784080) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12282175639) (lf 107212853706780) (lf 8560280132286187012132) (lf 12282175639)) (node (lf 1499191) (lf 7527109337371195686940) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 127558314950719) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 115461539381328) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2483101701) (lf 3506473) (lf 9002776794681489833992) (lf 2483101701)) (node (lf 270351) (lf 119857706909760) (lf 7305793462074738245692) (lf 270351)) (node (lf 1564855) (lf 136354475212840) (lf 1564855) (lf 1564855)) (node (lf 2007269) (lf 1004396185324437524) (lf 2007269) (lf 2007269))) (node (node (lf 13624369291) (lf 3490135) (lf 6936741460621285212172) (lf 13624369291)) (node (lf 56627600613383) (lf 9150395787665754980368) (lf 56627600613383) (lf 56627600613383)) (node (lf 120410416439435) (lf 1008908583192444980) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 105014501179430) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111379) (lf 123156242235408) (lf 1044916484390387732) (lf 1812111379)) (node (lf 92487031319405306755432466) (lf 7600977376260437671960) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14698569875) (lf 9150512914241415659596) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 945860937725395004) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893333) (lf 131954482479144) (lf 9002857875967457067046) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 1008919576698273820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 860290892048072712) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 1098993770618060882) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 846751502105542664) (lf 13221666949)) (node (lf 1564827) (lf 963883583041880142) (lf 909834882237677636) (lf 1564827)) (node (lf 1613893) (lf 963869282075574316) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 945837291984273428) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017453136398098436) (lf 3342691) (lf 7305793435686459179020) (lf 81000834017453136398098436)) (node (lf 57727112241161) (lf 8043708236831480463376) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458639373) (lf 1080987067951743028) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974511) (lf 891817740988891178) (lf 1974511) (lf 1974511))) (node (node (lf 83417800140907063963435012) (lf 107212584779800) (lf 8560054952304818077732) (lf 83417800140907063963435012)) (node (lf 29140480991253) (lf 1080947481775046680) (lf 29140480991253) (lf 29140480991253)) (node (lf 1613973) (lf 8855419053356566134862) (lf 1613973) (lf 1613973)) (node (lf 141303956283577) (lf 945863686705791044) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959660571) (lf 119857706909740) (lf 8117414162626811232298) (lf 3959660571)) (node (lf 103916399648939) (lf 113254932512808) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890863261) (lf 1004423672310235144) (lf 123709890863261) (lf 123709890863261)) (node (lf 17248952545) (lf 7231754255613330292744) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 7748542312855034740744) (lf 11208417415)) (node (lf 15100813469) (lf 131956429316208) (lf 990902974870585418) (lf 15100813469)) (node (lf 127008023044231) (lf 113254932676652) (lf 127008023044231) (lf 127008023044231)) (node (lf 131957033582820) (lf 122607895871524) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1140973575) (lf 3473785) (lf 828752501322055700) (lf 1140973575)) (node (lf 1053944578863022218) (lf 702645109048705048) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 43435743043599) (lf 918836583665762362) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 945860937054306354) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268876933) (lf 819744752848519196) (lf 846766895268331556) (lf 10268876933)) (node (lf 103916265447589) (lf 918820090991181852) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 1117015867520909402) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 1004418178912763974) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237069845) (lf 95668451377198) (lf 8560172053591711318066) (lf 51129237069845)) (node (lf 35738222026805) (lf 1116991671687872552) (lf 35738222026805) (lf 35738222026805)) (node (lf 942181) (lf 765688908842614796) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 666607517010395144) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 747672310303211528) (lf 1204359)) (node (lf 103914386137229) (lf 107214598537270) (lf 108863999836230) (lf 103914386137229)) (node (lf 103916332548252) (lf 112158508154920) (lf 103916332548252) (lf 103916332548252)) (node (lf 8929278100447367282850) (lf 990896930777956364) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885787659) (lf 3457359) (lf 828752500785184780) (lf 2885787659)) (node (lf 88255274414894044026257412) (lf 79167790317584) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 58829979623499) (lf 6862999539014284247086) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957100675276) (lf 1099000915631702052) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 10035389073414974177288) (lf 878285499884830736) (lf 990893083024130068) (lf 10035389073414974177288)) (node (lf 1425552) (lf 7527082313574408159256) (lf 1425552) (lf 1425552)) (node (lf 7583965201) (lf 981902372551442496) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 122610311954524) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 95668450738216) (lf 7231889380094826070054) (lf 12282159239)) (node (lf 101717107957927) (lf 918820090991345692) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 1004379691844468744) (lf 121510733439131) (lf 121510733439131)) (node (lf 974959) (lf 127556167467088) (lf 974959) (lf 974959)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 9002812823478508863496) (lf 4630618117)) (node (lf 778267) (lf 15032934464) (lf 8560181066288524214332) (lf 778267)) (node (lf 11806492703664705601568) (lf 136347764326440) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443547813) (lf 860290892853379092) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740152582155) (lf 3473755) (lf 8560054939110678544396) (lf 24740152582155)) (node (lf 88859811120682653817520134) (lf 1008908580776525840) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058123378647646346) (lf 927840484519837748) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943791) (lf 1004418176765280294) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 107212048400400) (lf 6567788577942053109796) (lf 10134659219)) (node (lf 133603213615283) (lf 7896134288639582126104) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728709) (lf 9150548943038434689100) (lf 1728709) (lf 1728709)) (node (lf 13872528070710259515496) (lf 1044940129527726140) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 88520954912905) (lf 95662008287276) (lf 8560181054193896308774) (lf 88520954912905)) (node (lf 136901614280857) (lf 1008926173768138780) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725718605853) (lf 1004410478170505224) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958111) (lf 1098999268176199772) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 7305793433487435923464) (lf 2617319431)) (node (lf 1826967) (lf 1080977173353726030) (lf 1098986069003206724) (lf 1826967)) (node (lf 13758931077) (lf 98964368425004) (lf 13758931077) (lf 13758931077)) (node (lf 15503777959) (lf 1044940126843371540) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720901) (lf 3482023) (lf 8560172032700990390284) (lf 86321394720901)) (node (lf 1333122667058069512) (lf 8043744265628499492880) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 112713566560397) (lf 1116991671956865076) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105585) (lf 990896932791222314) (lf 2105585) (lf 2105585))) (node (node (lf 10182836931262867980292) (lf 963859940656201752) (lf 7305712384087305895972) (lf 10182836931262867980292)) (node (lf 64325524299813) (lf 85766202261532) (lf 64325524299813) (lf 64325524299813)) (node (lf 1098999269451923604) (lf 9150666037728258162766) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17249018089) (lf 990899676537126980) (lf 17249018089) (lf 17249018089))) (node (node (lf 10537361555) (lf 136352529055788) (lf 882798990822244394) (lf 10537361555)) (node (lf 138001394393259) (lf 131948911886376) (lf 138001394393259) (lf 138001394393259)) (node (lf 778331) (lf 1098953083654234120) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 8117197971152999383048) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3260741) (lf 945830694042075144) (lf 1122313)) (node (lf 1008894837687255184) (lf 15033983100) (lf 1098999263142838352) (lf 1008894837687255184)) (node (lf 1035945575395639430) (lf 136347495432236) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 1004410480049553444) (lf 1925227) (lf 1925227))) (node (node (lf 3154239495) (lf 3219847) (lf 738671708118220820) (lf 3154239495)) (node (lf 33538124898317) (lf 83565836828696) (lf 33538124898317) (lf 33538124898317)) (node (lf 113813078204559) (lf 1008918479199895610) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 1044957721042681906) (lf 16309182643) (lf 16309182643))) (node (node (lf 12147990677) (lf 918841536836894748) (lf 7305793448880598712356) (lf 12147990677)) (node (lf 134702591025317) (lf 1116978477548273692) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761433) (lf 136354475245688) (lf 1761433) (lf 1761433)) (node (lf 1130536563082215610) (lf 1044957722384859206) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 51131384569877) (lf 123157383241780) (lf 9002902918560800620594) (lf 51131384569877)) (node (lf 33539064504365) (lf 1116992771199516712) (lf 33539064504365) (lf 33539064504365)) (node (lf 106994141370981130044981282) (lf 122607895674892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 6272631650169745866760) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 155653) (lf 3375385) (lf 7305649318299359805448) (lf 155653)) (node (lf 85837127663781805736230924) (lf 1116999922052169780) (lf 9003056040948131495986) (lf 85837127663781805736230924)) (node (lf 35738221977645) (lf 102262903357480) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876131) (lf 891817738975625228) (lf 1876131) (lf 1876131))) (node (node (lf 2751602697) (lf 3424585) (lf 8560235080896750436360) (lf 2751602697)) (node (lf 1351843) (lf 7526956208386795044880) (lf 1351843) (lf 1351843)) (node (lf 7047094343) (lf 123159127375916) (lf 7047094343) (lf 7047094343)) (node (lf 1925323) (lf 105014366961700) (lf 1925323) (lf 1925323))) (node (node (lf 11745239183) (lf 3473789) (lf 828760197903564820) (lf 11745239183)) (node (lf 1433647) (lf 1080947480969150488) (lf 1433647) (lf 1433647)) (node (lf 1071978770998018190) (lf 1008926175781404730) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724918087124272316468) (lf 107764958822468) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3691192343) (lf 981874339434151964) (lf 8560181053094384680996) (lf 3691192343)) (node (lf 134702322458773) (lf 7896017197248293535772) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843353) (lf 122606687084582) (lf 1843353) (lf 1843353)) (node (lf 114852675792889672658288700) (lf 945866978798223434) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597579) (lf 3309861) (lf 6936741458422261956616) (lf 1597579)) (node (lf 8117288054694580748428) (lf 123157785894970) (lf 115461069619280) (lf 8117288054694580748428)) (node (lf 12685050012) (lf 1080981565829988392) (lf 12685050012) (lf 12685050012)) (node (lf 7852564549) (lf 1098983321835044876) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3227987) (lf 8560027917512914272268) (lf 9597722763)) (node (lf 1026919682161262724) (lf 79173159026704) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291233316286277107722) (lf 95665833639982) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211051) (lf 122607895887910) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956873) (lf 837759150552727568) (lf 9002857866071852417044) (lf 9731956873)) (node (lf 1966224) (lf 837753097870065688) (lf 1966224) (lf 1966224)) (node (lf 12470512453668972421186) (lf 136354475212864) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130791) (lf 134155385372788) (lf 16712130791) (lf 16712130791))) (node (node (lf 13745439023113) (lf 13086752808) (lf 891813892429758502) (lf 13745439023113)) (node (lf 100617327796375) (lf 85770228989980) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 860278797419986952) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105591) (lf 134155384815696) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000343173) (lf 3440943) (lf 101164197216264) (lf 10000343173)) (node (lf 1319067) (lf 10939760704) (lf 1098981670956695612) (lf 1319067)) (node (lf 581699) (lf 918829986595848236) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 1004411578487455764) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143965709) (lf 3277149) (lf 909828289194442764) (lf 42333143965709)) (node (lf 819750800901554310) (lf 123154966511632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921869) (lf 9150503893848021368884) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577380161132323209296) (lf 1098983323579875366) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14161207443) (lf 107212584615960) (lf 8560036937906308562980) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 8043744270026546003992) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832787605) (lf 9150666036628746534988) (lf 14832787605) (lf 14832787605)) (node (lf 1693423836756607080) (lf 1004411581708681284) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 12416393365) (lf 107214597963820) (lf 846777896424407082) (lf 12416393365)) (node (lf 136351858475160) (lf 1116978477817331740) (lf 136351858475160) (lf 136351858475160)) (node (lf 123709890977997) (lf 105012487913480) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658067569) (lf 1099005867393450088) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4765048839) (lf 3506491) (lf 7453376393276635529224) (lf 4765048839)) (node (lf 2214830097) (lf 1080981571400237142) (lf 8560199086184591867974) (lf 2214830097)) (node (lf 6912925767) (lf 123157516566572) (lf 6912925767) (lf 6912925767)) (node (lf 8121098345) (lf 1099000914557960212) (lf 8121098345) (lf 8121098345))) (node (node (lf 7526974222789667537028) (lf 3309941) (lf 945832893065330700) (lf 7526974222789667537028)) (node (lf 90068884532267570048622626) (lf 1080987065535823888) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13758931085) (lf 1008918478931460150) (lf 13758931085) (lf 13758931085)) (node (lf 8255332435) (lf 1098983323848310826) (lf 8255332435) (lf 8255332435))) (node (node (lf 99516339626131) (lf 1080971123154092056) (lf 882806693040783396) (lf 99516339626131)) (node (lf 101716973740181) (lf 123155771621404) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038389123694614) (lf 9150566962934502342742) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056315) (lf 1098986074036666436) (lf 2056315) (lf 2056315))) (node (node (lf 14698111123) (lf 918829992434565166) (lf 846777896961278002) (lf 14698111123)) (node (lf 138001260044443) (lf 837765192095219752) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 666609717040283660) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 6272559592575707807752) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 8117306057544056471560) (lf 77978150488493595035746308)) (node (lf 121506572230797) (lf 107214598045750) (lf 990895284463304764) (lf 121506572230797)) (node (lf 68723839311917) (lf 131948912050216) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892515) (lf 1004413776973873164) (lf 1892515) (lf 1892515))) (node (node (lf 684626317392527492) (lf 3260747) (lf 9003056017858387312648) (lf 684626317392527492)) (node (lf 1351717) (lf 702640709391581200) (lf 1351717) (lf 1351717)) (node (lf 5436383241) (lf 117656066375724) (lf 5436383241) (lf 5436383241)) (node (lf 16846250187) (lf 1004418176631062564) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222791) (lf 3383707) (lf 801722102901522452) (lf 11745222791)) (node (lf 11745452199) (lf 918817891967926296) (lf 11745452199) (lf 11745452199)) (node (lf 44535523155985) (lf 123158993141824) (lf 44535523155985) (lf 44535523155985)) (node (lf 136905641320629) (lf 122609103994954) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5838921751) (lf 1080953531236483100) (lf 990882084149657636) (lf 5838921751)) (node (lf 9002839869819446395028) (lf 6863008536317934354460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 122608834625599) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 1044957722653294666) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1089541) (lf 3375401) (lf 765686708812726280) (lf 1089541)) (node (lf 8117414157133615890572) (lf 113260637044800) (lf 1044950574619754578) (lf 8117414157133615890572)) (node (lf 516151) (lf 1117012562409111592) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 1004392886789505044) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 3359063) (lf 7231871351402665394188) (lf 11476787339)) (node (lf 25841275035655) (lf 7600869285471334072336) (lf 25841275035655) (lf 25841275035655)) (node (lf 113813212455051) (lf 6863008549512073887796) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449960527) (lf 1004410480183771174) (lf 7449960527) (lf 7449960527))) (node (node (lf 10805715081) (lf 927848735286345744) (lf 891794095449096212) (lf 10805715081)) (node (lf 63225878470707) (lf 123155503382552) (lf 63225878470707) (lf 63225878470707)) (node (lf 14698602707) (lf 136347764326464) (lf 14698602707) (lf 14698602707)) (node (lf 16577880247) (lf 1004411581171810364) (lf 16577880247) (lf 16577880247))) (node (node (lf 1261025489527668744) (lf 15033720872) (lf 7231970444888118886438) (lf 1261025489527668744)) (node (lf 9076653869361651925158) (lf 8855355975473992138780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 1004400582565707784) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 1044950575089516626) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11074117765) (lf 3195187) (lf 1098979473275912200) (lf 11074117765)) (node (lf 1826977) (lf 123158993854540) (lf 891820483728162884) (lf 1826977)) (node (lf 1630403) (lf 98960341893164) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 105013293219860) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017446539126980612) (lf 3162467) (lf 846753701128798220) (lf 81000834017446539126980612)) (node (lf 8486322024707295297670) (lf 1008918476381323280) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132727140421) (lf 1008923976355463220) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577380161132323209296) (lf 882810541734133802) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7748434236364146507923) (lf 878301993096364056) (lf 7231889378995314442276) (lf 7748434236364146507923)) (node (lf 33538661834789) (lf 1080987066072694808) (lf 33538661834789) (lf 33538661834789)) (node (lf 2007261) (lf 9150548944137946316878) (lf 2007261) (lf 2007261)) (node (lf 136905775456441) (lf 107764957970500) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416393353) (lf 13086752812) (lf 1044936280029069354) (lf 12416393353)) (node (lf 94905178124558541550665754) (lf 102258474057768) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733389981) (lf 945830694914506760) (lf 121510733389981) (lf 121510733389981)) (node (lf 8657969217) (lf 6272523563778688778248) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 8560181037701221892104) (lf 13355786375)) (node (lf 4362346513) (lf 123159933378650) (lf 1098987168514834502) (lf 4362346513)) (node (lf 98531217821735768159698950) (lf 123157785034796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803303) (lf 860285396368900132) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918820095555379332) (lf 3408249) (lf 8560280119092047478796) (lf 918820095555379332)) (node (lf 837765199679471754) (lf 702645107706527768) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523139655) (lf 1080987068085960758) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 1004410480989077554) (lf 16846332147) (lf 16846332147))) (node (node (lf 99516339658901) (lf 89620667007004) (lf 1044936279626416164) (lf 99516339658901)) (node (lf 134702859460787) (lf 810733698323677212) (lf 134702859460787) (lf 134702859460787)) (node (lf 16577650887) (lf 123159664623702) (lf 16577650887) (lf 16577650887)) (node (lf 8255266875) (lf 108858027147334) (lf 8255266875) (lf 8255266875))) (node (node (lf 8043618171440365453450) (lf 123156980588590) (lf 8117414167024857743410) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 98960341893160) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564941984) (lf 860278797688422412) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260685) (lf 7231790284410349322248) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 828753600028393480) (lf 1335429)) (node (lf 103914654638221) (lf 1080971125167358006) (lf 909834889216999492) (lf 103914654638221)) (node (lf 68723570810909) (lf 123158993141800) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990851) (lf 945860934504169484) (lf 1990851) (lf 1990851))) (node (node (lf 83572548509830) (lf 3490125) (lf 666609716033650700) (lf 83572548509830)) (node (lf 88253503491431971867082756) (lf 7600761199080276983824) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1477237857751433224) (lf 15033401388) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16175112397) (lf 1044957720103157796) (lf 16175112397) (lf 16175112397))) (node (node (lf 1187857) (lf 3506559) (lf 882806691967041556) (lf 1187857)) (node (lf 16040452263) (lf 1080947480969183256) (lf 16040452263) (lf 16040452263)) (node (lf 7583965261) (lf 1080977167783411776) (lf 7583965261) (lf 7583965261)) (node (lf 16712114357) (lf 115461540216914) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429659287) (lf 10939105320) (lf 9003056033251550101540) (lf 14429659287)) (node (lf 65424633258023) (lf 7600896313666168111132) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825607806998102042) (lf 127556167467103) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007735) (lf 115455096930384) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 7231925392399170682888) (lf 4630585349)) (node (lf 778273) (lf 119859854393408) (lf 882808886426894396) (lf 778273)) (node (lf 1564847) (lf 15033401384) (lf 1564847) (lf 1564847)) (node (lf 1876165) (lf 860285395295158292) (lf 1876165) (lf 1876165))) (node (node (lf 13624500363) (lf 3539287) (lf 7231889365801174908940) (lf 13624500363)) (node (lf 30239724199943) (lf 1008906381753237520) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634058124478226456770) (lf 9150422829054728552500) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194319) (lf 91265841102886) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 123158389719056) (lf 1098959680724140052) (lf 3422724115)) (node (lf 102816619602099) (lf 7896125281440327368728) (lf 102816619602099) (lf 102816619602099)) (node (lf 133605361377491) (lf 8043744298613848326220) (lf 133605361377491) (lf 133605361377491)) (node (lf 9150697582724241866934) (lf 990896933999181884) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 101715094462601) (lf 136350381572136) (lf 7305793449980110340134) (lf 101715094462601)) (node (lf 101717107974297) (lf 8855364982673246896156) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810525) (lf 1004406080123928584) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 1098993765584724050) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 8117414143935113560072) (lf 13221798021)) (node (lf 1826971) (lf 981897981551394894) (lf 8117477227315245695044) (lf 1826971)) (node (lf 6778626117) (lf 123157382332460) (lf 6778626117) (lf 6778626117)) (node (lf 16040911015) (lf 1004418175557320724) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321394720907) (lf 3285391) (lf 7453367388276404027404) (lf 86321394720907)) (node (lf 57727112224777) (lf 1008919575892967440) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249052440094493458444) (lf 1117015864970772532) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16175194345) (lf 1004411579963850794) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182728842672787832836) (lf 918823944382414872) (lf 828760198977306660) (lf 10182728842672787832836)) (node (lf 64324987412517) (lf 85764860084252) (lf 64324987412517) (lf 64324987412517)) (node (lf 2007189) (lf 1080987069696573518) (lf 2007189) (lf 2007189)) (node (lf 16712114409) (lf 945863680263340100) (lf 16712114409) (lf 16712114409))) (node (node (lf 6107144219) (lf 15033720876) (lf 8560136020396645777450) (lf 6107144219)) (node (lf 103916399648923) (lf 117653515894824) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832738461) (lf 1044940126038065160) (lf 14832738461) (lf 14832738461)) (node (lf 141303889133792) (lf 7305541231908302716936) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 8117477194329896861704) (lf 13355901063)) (node (lf 10805780625) (lf 136354475565176) (lf 1044946171204337738) (lf 10805780625)) (node (lf 1035945575865442498) (lf 117653516058668) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136355080093924) (lf 860290893927120932) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3154255887) (lf 3506553) (lf 6936714443421567451156) (lf 3154255887)) (node (lf 8633913991695749628042) (lf 7526974227183351070744) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644900102929465358) (lf 927843783054721082) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 990896933328093234) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147957909) (lf 837759151358033948) (lf 8117414159328276348964) (lf 12147957909)) (node (lf 103916265447573) (lf 927827290380140572) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 123159933059162) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 1004423676470984774) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143888187405) (lf 107214061666350) (lf 9002893911361545863218) (lf 18143888187405)) (node (lf 35738222026797) (lf 98964368425000) (lf 35738222026797) (lf 35738222026797)) (node (lf 827459) (lf 860285394758287372) (lf 827459) (lf 827459)) (node (lf 3440913) (lf 8117233999950018412552) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 8117315064743311228936) (lf 1335431)) (node (lf 121506572181645) (lf 102265520652346) (lf 945864785747656774) (lf 121506572181645)) (node (lf 12685099188) (lf 963883575726948392) (lf 12685099188) (lf 12685099188)) (node (lf 1876069) (lf 1004423672578670604) (lf 1876069) (lf 1876069))) (node (node (lf 5033271307) (lf 3490127) (lf 6936714439023520940044) (lf 5033271307)) (node (lf 125906229436549) (lf 810727101253877776) (lf 125906229436549) (lf 125906229436549)) (node (lf 50032947060747) (lf 810743594733699118) (lf 50032947060747) (lf 50032947060747)) (node (lf 16108044492) (lf 860280998456541222) (lf 16108044492) (lf 16108044492))) (node (node (lf 10035389081661512728588) (lf 734172510832263184) (lf 1044936278552674324) (lf 10035389081661512728588)) (node (lf 1966254) (lf 7600869289869380583448) (lf 1966254) (lf 1966254)) (node (lf 12396716465226540220432) (lf 123159664312384) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147479) (lf 127556168122472) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 107214061027368) (lf 7305676356389798494246) (lf 14429642887)) (node (lf 101717107957911) (lf 927827290380304412) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139083) (lf 860268901815189512) (lf 138003542139083) (lf 138003542139083)) (node (lf 974943) (lf 127550328922192) (lf 974943) (lf 974943)))) (node (node (node (lf 2483200005) (lf 3391789) (lf 846777894142705672) (lf 2483200005)) (node (lf 188431) (lf 15033983040) (lf 909830484191166524) (lf 188431)) (node (lf 11806492703664705601568) (lf 810743593928343596) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15369543845) (lf 1004406080929234964) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957888523) (lf 3490139) (lf 801717704855011340) (lf 24740957888523)) (node (lf 100617059360903) (lf 837748703850086416) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 123157382430772) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 990896932522786854) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 734172511369134104) (lf 828753601907441700) (lf 10403094675)) (node (lf 102816619585683) (lf 1008919576429838360) (lf 102816619585683) (lf 102816619585683)) (node (lf 2007251) (lf 1008926176989364300) (lf 2007251) (lf 2007251)) (node (lf 13872528070710259515496) (lf 1044957721713770556) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 101715631349909) (lf 98966985670700) (lf 990883183661285414) (lf 101715631349909)) (node (lf 101717040857240) (lf 1080987066341130268) (lf 101717040857240) (lf 101717040857240)) (node (lf 68725718491165) (lf 891817738707189768) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958079) (lf 1098999263142862940) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 882780299124572168) (lf 4764803079)) (node (lf 1564815) (lf 113262784905294) (lf 8560280149878373056580) (lf 1564815)) (node (lf 15369543813) (lf 837769590141796396) (lf 15369543813) (lf 15369543813)) (node (lf 9076870068535266164902) (lf 1044916484390510612) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112709673787525) (lf 3506545) (lf 891789697402585100) (lf 112709673787525)) (node (lf 1400875) (lf 1008923973939544080) (lf 1400875) (lf 1400875)) (node (lf 14832738507) (lf 837769590544482358) (lf 14832738507) (lf 14832738507)) (node (lf 17248952553) (lf 1004423674591936554) (lf 17248952553) (lf 17248952553))) (node (node (lf 10182836931263069331460) (lf 963877532842246168) (lf 801730898994544676) (lf 10182836931263069331460)) (node (lf 64325524299797) (lf 918820090991149084) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761367) (lf 1080977168588996686) (lf 1761367) (lf 1761367)) (node (lf 141303956185273) (lf 1004423676336767044) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361547) (lf 10939760684) (lf 8560172049193664806954) (lf 10537361547)) (node (lf 138001394393243) (lf 136347495268392) (lf 138001394393243) (lf 138001394393243)) (node (lf 778327) (lf 1098983321566609416) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 8559919828922833928200) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1140924423) (lf 3293509) (lf 990866690986868744) (lf 1140924423)) (node (lf 303139) (lf 131954482577520) (lf 1099005860212703312) (lf 303139)) (node (lf 8486466157489704943750) (lf 8322023468) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960523) (lf 891817740586237988) (lf 7449960523) (lf 7449960523))) (node (node (lf 5301723143) (lf 3375485) (lf 8560027921910960783380) (lf 5301723143)) (node (lf 33538124849165) (lf 810731499300388888) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532717199) (lf 7896134307331279798330) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 1098983324385181746) (lf 2007157) (lf 2007157))) (node (node (lf 12147925125) (lf 927831143905607708) (lf 882795692287361060) (lf 12147925125)) (node (lf 134702591025301) (lf 85770228826140) (lf 134702591025301) (lf 134702591025301)) (node (lf 16711950551) (lf 1117024657305698416) (lf 16711950551) (lf 16711950551)) (node (lf 70926889558109) (lf 1098987168514957382) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 51131384569869) (lf 123158390014004) (lf 945853783786258482) (lf 51131384569869)) (node (lf 68723570860085) (lf 100063880069160) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892581) (lf 860290892316508172) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 6567779555349635563528) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155655) (lf 3424537) (lf 7453223270889304653832) (lf 155655)) (node (lf 86322065875085) (lf 107214464319540) (lf 882808893406216252) (lf 86322065875085)) (node (lf 35738221977629) (lf 112155286831144) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925351) (lf 891789698409218060) (lf 1925351) (lf 1925351))) (node (node (lf 2751668233) (lf 3490121) (lf 9002956938666584981512) (lf 2751668233)) (node (lf 1368227) (lf 7600743184681767469072) (lf 1368227) (lf 1368227)) (node (lf 5436399625) (lf 123159664312364) (lf 5436399625) (lf 5436399625)) (node (lf 1925291) (lf 90166329475108) (lf 1925291) (lf 1925291))) (node (node (lf 13892722831) (lf 3506557) (lf 6936777493816350752788) (lf 13892722831)) (node (lf 11142112669538808283150) (lf 1116976278524985368) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8781650092016033906830) (lf 1117015865373425722) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936101522781798452) (lf 107764488331332) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5838675991) (lf 981891931620196380) (lf 9002902910864219226148) (lf 5838675991)) (node (lf 6936804533563976614036) (lf 1008905283046899740) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2039961) (lf 12819300447) (lf 2039961) (lf 2039961)) (node (lf 14020102025499227422780) (lf 990902975072010314) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1335443) (lf 3326245) (lf 7231889363602151653384) (lf 1335443)) (node (lf 8117414157133615939732) (lf 123158390063162) (lf 120958627840080) (lf 8117414157133615939732)) (node (lf 1564735) (lf 1117010363385823272) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 1098955282677751820) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403029131) (lf 3277139) (lf 6272640659568023879692) (lf 10403029131)) (node (lf 1026919682161262724) (lf 837748699420786704) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291233317385788735498) (lf 1008923975952810030) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211047) (lf 860290894061338662) (lf 7584211047) (lf 7584211047))) (node (node (lf 88520417976457) (lf 89619861864464) (lf 882786896194338836) (lf 88520417976457)) (node (lf 1466419) (lf 1008908581313396760) (lf 1466419) (lf 1466419)) (node (lf 12470404365078690807826) (lf 15033401408) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130775) (lf 882810542942093372) (lf 16712130775) (lf 16712130775))) (node (node (lf 1261025489527685140) (lf 113262784528424) (lf 101166210482214) (lf 1261025489527685140)) (node (lf 135801968418983) (lf 7600977378459460927516) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 1004393985495842824) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105583) (lf 990907379560972370) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074084997) (lf 3457327) (lf 945857085945036808) (lf 11074084997)) (node (lf 1319063) (lf 13087244352) (lf 8560280145480326545468) (lf 1319063)) (node (lf 614467) (lf 123156979630124) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 909832138022010900) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217707533) (lf 3342685) (lf 101164465651724) (lf 42334217707533)) (node (lf 1035927981531652258) (lf 79173159223312) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132458688581) (lf 1008919578308886580) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723048) (lf 1099000915765919782) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 12013756563) (lf 783715955561054232) (lf 9002758795676143108132) (lf 12013756563)) (node (lf 8929061900174174208146) (lf 1008923974476415000) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443400389) (lf 8043744299713359953998) (lf 16443400389) (lf 16443400389)) (node (lf 16712130805) (lf 909834889686761540) (lf 16712130805) (lf 16712130805))) (node (node (lf 101715631349897) (lf 102265520603180) (lf 882806693443436586) (lf 101715631349897)) (node (lf 136351858458776) (lf 95660598984744) (lf 136351858458776) (lf 136351858458776)) (node (lf 123709890977949) (lf 74773166686216) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067521) (lf 5460866824533992112136) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9597689991) (lf 3522875) (lf 891787498379329544) (lf 9597689991)) (node (lf 4362346525) (lf 1117010366271782998) (lf 945864778902536262) (lf 4362346525)) (node (lf 5839052807) (lf 102258876825644) (lf 5839052807) (lf 5839052807)) (node (lf 66528037642281) (lf 860278799299035172) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 918813498284261508) (lf 3342709) (lf 990868890010124300) (lf 918813498284261508)) (node (lf 90068884478223274941366282) (lf 1117015862554853392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832738445) (lf 1008919578443104310) (lf 14832738445) (lf 14832738445)) (node (lf 8255332403) (lf 105015709941810) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537312403) (lf 1116999920173121560) (lf 891813892295540772) (lf 10537312403)) (node (lf 134702591025331) (lf 1080949679992406044) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134471) (lf 981902374833176662) (lf 14430134471) (lf 14430134471)) (node (lf 8389615707) (lf 1098986069003329604) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627467) (lf 927837191689322542) (lf 1044936280565940274) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 95661806960680) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 1004384090159480844) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 6567707497755597504520) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 8560027915313891016712) (lf 1106053)) (node (lf 121508719730843) (lf 963870386754863158) (lf 1044938479991849020) (lf 121508719730843)) (node (lf 68723839311901) (lf 136347495432232) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 105012756348940) (lf 1990891) (lf 1990891))) (node (node (lf 684626317392527492) (lf 3293515) (lf 6051198665889813790732) (lf 684626317392527492)) (node (lf 29140078370853) (lf 6862891436130552741904) (lf 29140078370853) (lf 29140078370853)) (node (lf 7046995977) (lf 123159932780588) (lf 7046995977) (lf 7046995977)) (node (lf 16846250155) (lf 990896932388569124) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706439) (lf 3408255) (lf 8560090972305744085012) (lf 13892706439)) (node (lf 11745452175) (lf 927825091356885016) (lf 11745452175) (lf 11745452175)) (node (lf 7583965263) (lf 1080976068271767616) (lf 7583965263) (lf 7583965263)) (node (lf 16443662517) (lf 12819300432) (lf 16443662517) (lf 16443662517))) (node (node (lf 10268893331) (lf 1116999920441557020) (lf 1044925280483409956) (lf 10268893331)) (node (lf 9002857884217955877012) (lf 7527091322972686172188) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51133398278219) (lf 115461539487826) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 1098989372571549770) (lf 1056887) (lf 1056887)))) (node (node (node (lf 872488965) (lf 3424553) (lf 8117333079141820743688) (lf 872488965)) (node (lf 270363) (lf 113262784528448) (lf 1044956072177893468) (lf 270363)) (node (lf 516143) (lf 119855089664040) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 860278798225293332) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 3424599) (lf 747674509326467084) (lf 13624270987)) (node (lf 30239321546759) (lf 1008905282241593360) (lf 30239321546759) (lf 30239321546759)) (node (lf 120410282221707) (lf 819754092523339828) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449731119) (lf 891817740720455718) (lf 7449731119) (lf 7449731119))) (node (node (lf 720655664502898824) (lf 963877532305375248) (lf 9002902902068126203924) (lf 720655664502898824)) (node (lf 92487031319406406334308386) (lf 1080947480969347096) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14430134419) (lf 7896134317226884448332) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 103360469008444) (lf 16577781975) (lf 16577781975))) (node (node (lf 84122774184073) (lf 15032934440) (lf 846767994779959334) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 9150503880653881835548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 105015709597704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 1044950569250971730) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221601413) (lf 3227955) (lf 7231970428395444469768) (lf 13221601413)) (node (lf 1269911) (lf 123158994116684) (lf 8560181070686570725444) (lf 1269911)) (node (lf 1663171) (lf 918833285130780716) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 81370236452884) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017453136398098442) (lf 3260771) (lf 8117414146134136815628) (lf 81000834017453136398098442)) (node (lf 22542605918217) (lf 9150503874056812068880) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 1008926175378751540) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657395039200673872) (lf 882798991828877354) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 1220629) (lf 837759151089598488) (lf 7305676355290286866468) (lf 1220629)) (node (lf 33538661834773) (lf 123155503874072) (lf 33538661834773) (lf 33538661834773)) (node (lf 1810581) (lf 963883578277150798) (lf 1810581) (lf 1810581)) (node (lf 16712130745) (lf 107758515519556) (lf 16712130745) (lf 16712130745))) (node (node (lf 6789122479188201341064) (lf 113262784528428) (lf 7231970447087142141994) (lf 6789122479188201341064)) (node (lf 94905178124558541550600218) (lf 4295327784) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305037) (lf 1004418174752014344) (lf 15101305037) (lf 15101305037)) (node (lf 17249018097) (lf 828739306377019400) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 9002902895471056437256) (lf 11208351879)) (node (lf 10805813401) (lf 123159933640794) (lf 8560235114981610897478) (lf 10805813401)) (node (lf 127008023109831) (lf 102262903357484) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465828) (lf 1004400584444756004) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1171471) (lf 3424633) (lf 6125057704176870785044) (lf 1171471)) (node (lf 1053944579064422562) (lf 6641530511643681980440) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 61028331806795) (lf 1117015865104990262) (lf 61028331806795) (lf 61028331806795)) (node (lf 16443662547) (lf 1004411580500721714) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537345173) (lf 783715955829489692) (lf 1098979475154960420) (lf 10537345173)) (node (lf 134702322573477) (lf 837755296490553372) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430036119) (lf 1080981566635507798) (lf 14430036119) (lf 14430036119)) (node (lf 8255135803) (lf 122608834707526) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 123158389964846) (lf 9002857882564526833714) (lf 1286173)) (node (lf 9224227823600260169882) (lf 123157382332456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 1004393985764278284) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 7305577260705321746440) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 6936723444023752441864) (lf 1597573)) (node (lf 121506840682637) (lf 1116992774085738550) (lf 107764488208452) (lf 121506840682637)) (node (lf 68723570745373) (lf 1080976068271767592) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990819) (lf 945832893937762316) (lf 1990819) (lf 1990819))) (node (node (lf 83572548509828) (lf 3359055) (lf 8559955859918876213260) (lf 83572548509828)) (node (lf 88255274378863047984037892) (lf 1008892088101863440) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 1117024657037197356) (lf 1663051) (lf 1663051)) (node (lf 131957100675276) (lf 1098983323445657636) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 44531361882121) (lf 3539327) (lf 891813891221798932) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 83571205570584) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448785) (lf 1117005965339246656) (lf 5436448785) (lf 5436448785)) (node (lf 16443547829) (lf 122609640865874) (lf 16443547829) (lf 16443547829))) (node (node (lf 12282159251) (lf 4496654376) (lf 828755801064947750) (lf 12282159251)) (node (lf 11437512784544503578646) (lf 1008908581581832220) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510733439179) (lf 134153237332063) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 120952655151184) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 801715505831755784) (lf 1409392645)) (node (lf 221207) (lf 15032909859) (lf 8560172059089269456956) (lf 221207)) (node (lf 1441187619047702560) (lf 1117024657037197352) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1876133) (lf 1004400583371014164) (lf 1876133) (lf 1876133))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 7305676342096147333132) (lf 7453250302387237781643)) (node (lf 56628540203047) (lf 837748699823554576) (lf 56628540203047) (lf 56628540203047)) (node (lf 8043708269824413548682) (lf 837768495059386420) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194287) (lf 122606687223846) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570207763) (lf 1080971122617221136) (lf 9003056024455457079316) (lf 5570207763)) (node (lf 133602945179827) (lf 1008918476918194200) (lf 133602945179827) (lf 133602945179827)) (node (lf 8929206034056095482002) (lf 1008923977966075980) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 990895278490615868) (lf 2039929) (lf 2039929))) (node (node (lf 10268893321) (lf 10939760680) (lf 882796791798988838) (lf 10268893321)) (node (lf 136901614297269) (lf 8043744272225569259548) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718605901) (lf 882810539452432392) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023647) (lf 1044956066809110620) (lf 2023647) (lf 2023647)))) (node (node (node (lf 7231862348606289805445) (lf 3424567) (lf 8560136001704948105224) (lf 7231862348606289805445)) (node (lf 1237135) (lf 123159128072270) (lf 990899676335702084) (lf 1237135)) (node (lf 11953940561512599404548) (lf 1080962874132037676) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781959) (lf 990896931314827284) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787531) (lf 3441009) (lf 882782498147827724) (lf 112709673787531)) (node (lf 1333088032240467976) (lf 8855364976076177129488) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 121509793849541) (lf 123157382922292) (lf 121509793849541) (lf 121509793849541)) (node (lf 17248952553) (lf 105014769614890) (lf 17248952553) (lf 17248952553))) (node (node (lf 10182836931263069331474) (lf 918841536568459288) (lf 6936777502612443775012) (lf 10182836931263069331474)) (node (lf 64324987412501) (lf 810733698323644444) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443482309) (lf 1117015866715603022) (lf 16443482309) (lf 16443482309)) (node (lf 136905641238713) (lf 1004418178778546244) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3959644171) (lf 15033983020) (lf 7305793452179133595690) (lf 3959644171)) (node (lf 138001394393267) (lf 119852807585832) (lf 138001394393267) (lf 138001394393267)) (node (lf 1008927827197264028) (lf 1044909887320743944) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3162371) (lf 630578719991365640) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 8560199052099731406856) (lf 13356032135)) (node (lf 15100813465) (lf 136354475827320) (lf 1044950569250865232) (lf 15100813465)) (node (lf 963883583311200390) (lf 15032909868) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355549880550) (lf 882810541331480612) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 5301739535) (lf 3539321) (lf 7231862348601457147924) (lf 5301739535)) (node (lf 33538124898341) (lf 1008892088638734360) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929432590) (lf 123157785083962) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315731) (lf 1004423675128807474) (lf 16846315731) (lf 16846315731))) (node (node (lf 99516339626117) (lf 89620667170844) (lf 8560136017098110894116) (lf 99516339626117)) (node (lf 134702859493557) (lf 963856087935975452) (lf 134702859493557) (lf 134702859493557)) (node (lf 1843415) (lf 1117024664016584816) (lf 1843415) (lf 1843415)) (node (lf 16846250171) (lf 1044943978019749958) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537050976269) (lf 837768497676632116) (lf 891810588123512882) (lf 33537050976269)) (node (lf 35738222026781) (lf 963870381587218472) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 1004400582834143244) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 8559955857719852957704) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 9002758780282980319240) (lf 1597575)) (node (lf 121508719730837) (lf 107214866481210) (lf 1044943977549987910) (lf 121508719730837)) (node (lf 103916332548252) (lf 123159127375912) (lf 103916332548252) (lf 103916332548252)) (node (lf 7852597349) (lf 1044940126306500620) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885804043) (lf 3211601) (lf 7231862344203410636812) (lf 2885804043)) (node (lf 98967120789636) (lf 918813493921382416) (lf 98967120789636) (lf 98967120789636)) (node (lf 99740291233317385855918146) (lf 9150395804158429397038) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15705342156) (lf 860285396503117862) (lf 15705342156) (lf 15705342156))) (node (node (lf 10035389081661512728584) (lf 878287698908119056) (lf 1098979474081218580) (lf 10035389081661512728584)) (node (lf 16107552912) (lf 1008905282778464280) (lf 16107552912) (lf 16107552912)) (node (lf 1728595) (lf 1080981565829988416) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 127555697705055) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 100066497314856) (lf 8560054953404329705510) (lf 14429905047)) (node (lf 135802102669491) (lf 963856087936139292) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 1004384089891045384) (lf 121510733373595) (lf 121510733373595)) (node (lf 909407) (lf 127558314950736) (lf 909407) (lf 909407)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 882806691161735176) (lf 4630683653)) (node (lf 778263) (lf 131952334995520) (lf 945859281344397372) (lf 778263)) (node (lf 1441222253865320480) (lf 819750793317302316) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892455) (lf 882810540257738772) (lf 1892455) (lf 1892455))) (node (node (lf 42334217674763) (lf 3539291) (lf 846777894411141132) (lf 42334217674763)) (node (lf 127005875364007) (lf 918813493921579024) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 1116991671687970868) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 1004423674323501094) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 878287699444989976) (lf 6936723459416915230756) (lf 12013707411)) (node (lf 133602945163411) (lf 8855364980474223640600) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728661) (lf 1080987069562355788) (lf 1728661) (lf 1728661)) (node (lf 1693423836756623476) (lf 1098983325056270396) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10805780629) (lf 98960543219756) (lf 1044926379995037734) (lf 10805780629)) (node (lf 136351858475188) (lf 1117015863360159772) (lf 136351858475188) (lf 136351858475188)) (node (lf 1567320846287716428) (lf 891787499385962504) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 9445859000902036996286) (lf 1099000919389798492) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 8117450172732132589576) (lf 2617368583)) (node (lf 1826959) (lf 981902379597906006) (lf 9003056050843736145988) (lf 1826959)) (node (lf 1026932878448541828) (lf 100059853537324) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 1044957719029415956) (lf 1908841) (lf 1908841))) (node (node (lf 112710479126669) (lf 3539313) (lf 8560181039900245147660) (lf 112710479126669)) (node (lf 32438747504683) (lf 9150548910053085855760) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793849485) (lf 1008908583326662710) (lf 121509793849485) (lf 121509793849485)) (node (lf 1990771) (lf 1044940128319766570) (lf 1990771) (lf 1990771))) (node (node (lf 86321931657363) (lf 981874339165716504) (lf 8560090981101837107236) (lf 86321931657363)) (node (lf 64324987297813) (lf 927827290380107804) (lf 64324987297813) (lf 64324987297813)) (node (lf 12617996332616565440534) (lf 1117005965608026190) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249018041) (lf 1044942878508122180) (lf 17249018041) (lf 17249018041))) (node (node (lf 12550643867) (lf 13087244332) (lf 8560181056392919564330) (lf 12550643867)) (node (lf 102816351084699) (lf 8321859624) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 1098953083654496264) (lf 778319) (lf 778319)) (node (lf 3260675) (lf 9002641686692668473352) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2751537159) (lf 3342661) (lf 1044909887320621064) (lf 2751537159)) (node (lf 319523) (lf 136352529088632) (lf 319523) (lf 319523)) (node (lf 5436399685) (lf 963882476215304236) (lf 5436399685) (lf 5436399685)) (node (lf 7181262891) (lf 1004411579561197604) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301985295) (lf 3391869) (lf 9002749779680795328532) (lf 5301985295)) (node (lf 1351112876580225060) (lf 918817891967893528) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1071978770998051014) (lf 1008919578711539770) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867123) (lf 1099000916571226162) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6641530511650192507012) (lf 927848736091652124) (lf 8560172045895129923620) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 6715425576528734748700) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101255833) (lf 105012488036360) (lf 15101255833) (lf 15101255833)) (node (lf 68727329235005) (lf 1099000917913403462) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280084) (lf 1116991671687872547) (lf 990889780731052082) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 102258876825640) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925349) (lf 882810539720867852) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 828752500516749320) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155659) (lf 3473689) (lf 738665111048454152) (lf 155659)) (node (lf 103914386186389) (lf 837769597188259894) (lf 891816092660973628) (lf 103914386186389)) (node (lf 68723839311925) (lf 113254932676648) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990887) (lf 1004411577950584844) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432583) (lf 3162443) (lf 8560280116893024223240) (lf 84122371432583)) (node (lf 1400995) (lf 7895891089861657165840) (lf 1400995) (lf 1400995)) (node (lf 7047012361) (lf 1080981565829988396) (lf 7047012361) (lf 7047012361)) (node (lf 16040943819) (lf 122606553006116) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222795) (lf 3539325) (lf 7231925398996240449556) (lf 11745222795)) (node (lf 11142328850567594852366) (lf 83571205537816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436465229) (lf 123157785575482) (lf 5436465229) (lf 5436465229)) (node (lf 13724936103172250566708) (lf 122608701341764) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3691175955) (lf 123156242333724) (lf 909817290051633188) (lf 3691175955)) (node (lf 9002857885867424759972) (lf 9150395794262824747036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950489) (lf 105015977697340) (lf 16711950489) (lf 16711950489)) (node (lf 14020088513050675216444) (lf 1004423676739420234) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1597587) (lf 3162407) (lf 7305676339897124077576) (lf 1597587)) (node (lf 8117414157133615939724) (lf 102265521143866) (lf 127555697705040) (lf 8117414157133615939724)) (node (lf 532543) (lf 117656066375720) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 1099000914021089292) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 3293523) (lf 828753600296828940) (lf 11476770955)) (node (lf 1368103) (lf 123154966347792) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 1117015864568119342) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211023) (lf 1004406082137194534) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731940489) (lf 107212047908880) (lf 8560172037099036901396) (lf 9731940489)) (node (lf 32439284441139) (lf 837753101896597528) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470512451469747699730) (lf 1117024657037197376) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130743) (lf 882808887433527356) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261021641035644936) (lf 117658683621416) (lf 990893084232089638) (lf 1261021641035644936)) (node (lf 135801968418967) (lf 7896125283639350624284) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407790235) (lf 1004396184519131144) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105567) (lf 990907373118521426) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221568645) (lf 3506479) (lf 990893082218823688) (lf 13221568645)) (node (lf 1319055) (lf 927853686511222860) (lf 9003002003250161090620) (lf 1319055)) (node (lf 680003) (lf 819754091852234796) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 909808494965243924) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217805837) (lf 3318163) (lf 1044936278015803404) (lf 42334217805837)) (node (lf 1035923583015338118) (lf 7600977371862391160848) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 8855364995867386429492) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792662138960) (lf 860285396771553322) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14161240211) (lf 878297595049787416) (lf 828755800930730020) (lf 14161240211)) (node (lf 8929061901273685835922) (lf 8855401009271242670104) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14161584277) (lf 1008923978100293710) (lf 14161584277) (lf 14161584277)) (node (lf 136905775554745) (lf 909834883244310596) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10805780617) (lf 102259078152236) (lf 891813892698193962) (lf 10805780617)) (node (lf 1531963) (lf 98959536521256) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 122604673957896) (lf 14832853197) (lf 14832853197)) (node (lf 8658034801) (lf 6051162634893771505672) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 7748524298456525225992) (lf 10134560903)) (node (lf 2214797329) (lf 1117010368419266646) (lf 990900775847329862) (lf 2214797329)) (node (lf 47834057990151) (lf 918836583665713196) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584161833) (lf 1004393987374891044) (lf 7584161833) (lf 7584161833))) (node (node (lf 918820095555379338) (lf 3252619) (lf 1044912086343876620) (lf 918820095555379338)) (node (lf 90068884532266470469812234) (lf 123154967003152) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 990904631520952460) (lf 1008923976489680950) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7718199347) (lf 860290894866645042) (lf 7718199347) (lf 7718199347))) (node (node (lf 12147925139) (lf 89620399226904) (lf 101166076264484) (lf 12147925139)) (node (lf 103915996995749) (lf 1116978477548240924) (lf 103915996995749) (lf 103915996995749)) (node (lf 16577650899) (lf 1080987070233444438) (lf 16577650899) (lf 16577650899)) (node (lf 8389615675) (lf 1099000917779185732) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111115) (lf 963865988708352046) (lf 1098979476094484530) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 123156979630120) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248821469) (lf 860277698176778252) (lf 17248821469) (lf 17248821469)) (node (lf 3178765) (lf 828743704423596040) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3473693) (lf 9002749773083725561864) (lf 1138821)) (node (lf 88521223348365) (lf 981884785264377910) (lf 1098981675520393276) (lf 88521223348365)) (node (lf 33538661785629) (lf 8322023464) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925315) (lf 76972189941772) (lf 1925315) (lf 1925315))) (node (node (lf 79174032212100) (lf 3342667) (lf 828743704692031500) (lf 79174032212100)) (node (lf 24741763391493) (lf 702640711002193936) (lf 24741763391493) (lf 24741763391493)) (node (lf 7047094281) (lf 131956428636204) (lf 7047094281) (lf 7047094281)) (node (lf 15772246187) (lf 1004423674189283364) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892968591) (lf 3441023) (lf 9002812830075578630164) (lf 13892968591)) (node (lf 16040452267) (lf 981868287690637336) (lf 16040452267) (lf 16040452267)) (node (lf 5436465169) (lf 963883575726948416) (lf 5436465169) (lf 5436465169)) (node (lf 16712114405) (lf 12348809296) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893319) (lf 89620667662364) (lf 1098968476817162276) (lf 10268893319)) (node (lf 9002857885867424645268) (lf 837755296893321244) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 104576584825608357357961242) (lf 122610311200831) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056879) (lf 1098989367538212938) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1409359877) (lf 3457321) (lf 8560054936911655288840) (lf 1409359877)) (node (lf 270359) (lf 117660831105088) (lf 1099005864776204392) (lf 270359)) (node (lf 1564859) (lf 131956428636200) (lf 1564859) (lf 1564859)) (node (lf 15638241445) (lf 860280997248581652) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476885643) (lf 3473751) (lf 8560036924712169029644) (lf 11476885643)) (node (lf 56628540153895) (lf 8855247882485865283600) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314800843) (lf 837768491032854580) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 1004411579695415334) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 981891930814890000) (lf 990873288056635412) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 83571205734424) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309248211) (lf 1008919579919499340) (lf 16309248211) (lf 16309248211)) (node (lf 16577781943) (lf 122608163618876) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462613) (lf 15033983016) (lf 8560136018197622521894) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 8043708243428550230044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 122607895642120) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 1044957723190165586) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11074183301) (lf 3309875) (lf 7305757404690416893960) (lf 11074183301)) (node (lf 1269903) (lf 112163273277516) (lf 9002902928456405270596) (lf 1269903)) (node (lf 1728707) (lf 927840484519739436) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 122605479264276) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017453136196747268) (lf 3309923) (lf 8560136003903971360780) (lf 81000834017453136196747268)) (node (lf 57727112241189) (lf 7896134284241535614992) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132727140365) (lf 9150566944242804670516) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194345) (lf 1004410480452206634) (lf 16175194345) (lf 16175194345))) (node (node (lf 29139004497941) (lf 89620398735384) (lf 765702101975515172) (lf 29139004497941)) (node (lf 64325524299827) (lf 9150666008041444212760) (lf 64325524299827) (lf 64325524299827)) (node (lf 2007237) (lf 1008926177123582030) (lf 2007237) (lf 2007237)) (node (lf 17249018101) (lf 122608700489796) (lf 17249018101) (lf 17249018101))) (node (node (lf 1269787) (lf 117660831105068) (lf 846770193803214890) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 112155286667304) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101304989) (lf 990866691188293640) (lf 15101304989) (lf 15101304989)) (node (lf 17249018081) (lf 6936606350433440595976) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 909801896888844296) (lf 13355835527)) (node (lf 10805813393) (lf 119859854671962) (lf 9003056051943247773766) (lf 10805813393)) (node (lf 127007486173319) (lf 112155286831148) (lf 127007486173319) (lf 127007486173319)) (node (lf 1117024664621465828) (lf 105015709827108) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1140973579) (lf 3449251) (lf 6567779561946705330196) (lf 1140973579)) (node (lf 1053937981793255562) (lf 6862891440528599253016) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 61028197556295) (lf 123157517140022) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 105015306485810) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190661) (lf 878300893853155356) (lf 7231970443788607258660) (lf 99516071190661)) (node (lf 134702322573461) (lf 85766202294300) (lf 134702322573461) (lf 134702322573461)) (node (lf 16577650839) (lf 1080987070501879898) (lf 16577650839) (lf 16577650839)) (node (lf 16846315739) (lf 945864779774967878) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944730714125) (lf 1116988376039227438) (lf 882803388868755506) (lf 15944730714125)) (node (lf 1548349) (lf 1080962874132037672) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 860280996711710732) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 7453151213295266594824) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 7305658325498614562824) (lf 1138823)) (node (lf 121508719763613) (lf 100066497888310) (lf 1044942878038360132) (lf 121508719763613)) (node (lf 103916399665309) (lf 1117004865827602472) (lf 103916399665309) (lf 103916399665309)) (node (lf 1597603) (lf 1004418175020449804) (lf 1597603) (lf 1597603))) (node (node (lf 1138699) (lf 3440975) (lf 6125057699778824273932) (lf 1138699)) (node (lf 88255274414891845003001860) (lf 702640715028725776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 50033081294923) (lf 136347764326444) (lf 50033081294923) (lf 50033081294923)) (node (lf 16108044516) (lf 1098968476817285156) (lf 16108044516) (lf 16108044516))) (node (node (lf 10035172900632860393480) (lf 113262784528419) (lf 101165002522644) (lf 10035172900632860393480)) (node (lf 16174669969) (lf 1008901984243531800) (lf 16174669969) (lf 16174669969)) (node (lf 62127843418129) (lf 113258019799104) (lf 62127843418129) (lf 62127843418129)) (node (lf 1117027414004498612) (lf 120959098355804) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14429642899) (lf 13086588968) (lf 6936741474914936373286) (lf 14429642899)) (node (lf 11437512784544503480342) (lf 837755300919853084) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 138003542139091) (lf 630578720997998600) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007711) (lf 122610311200848) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 8560090965708674318344) (lf 2483134469)) (node (lf 221199) (lf 15033720896) (lf 891816085681651772) (lf 221199)) (node (lf 1441222253865320508) (lf 131949717749800) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 16443547845) (lf 122607895740436) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3440987) (lf 765688907835981836) (lf 1155085)) (node (lf 88859811084653856798556166) (lf 7896044212248988041232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634004080183119200394) (lf 918833285130879028) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 945860936248999974) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570453523) (lf 89619862355984) (lf 6272640672762163413028) (lf 5570453523)) (node (lf 102816485367955) (lf 8855355973274968883224) (lf 102816485367955) (lf 102816485367955)) (node (lf 1810643) (lf 8855401037858544992332) (lf 1810643) (lf 1810643)) (node (lf 70926621122665) (lf 1004423675799896124) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12416393367) (lf 95668450738220) (lf 8560172046994641551398) (lf 12416393367)) (node (lf 136901614297241) (lf 1008923974744850460) (lf 136901614297241) (lf 136901614297241)) (node (lf 51133398229021) (lf 882780300131205128) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023615) (lf 1044957723861254236) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1105927) (lf 3506487) (lf 9002857859474782650376) (lf 1105927)) (node (lf 1564823) (lf 123159128334414) (lf 1044942872669454404) (lf 1564823)) (node (lf 15369609413) (lf 1116991671687872556) (lf 15369609413) (lf 15369609413)) (node (lf 16577781927) (lf 1004423673115541524) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093899) (lf 3457393) (lf 8117450174931155845132) (lf 112710479093899)) (node (lf 1333122667058085896) (lf 9150512881256066826256) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 13758980293) (lf 9150666023434607001652) (lf 13758980293) (lf 13758980293)) (node (lf 1974505) (lf 93464864358442) (lf 1974505) (lf 1974505))) (node (node (lf 10182836929063844724740) (lf 927848735823216664) (lf 7231925407792333471780) (lf 10182836929063844724740)) (node (lf 33538661720085) (lf 837755296490520604) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443285653) (lf 123159127752782) (lf 16443285653) (lf 16443285653)) (node (lf 16712114361) (lf 990899682979577924) (lf 16712114361) (lf 16712114361))) (node (node (lf 6107389979) (lf 136350381572140) (lf 7453367404769078444074) (lf 6107389979)) (node (lf 103916399583387) (lf 15032746024) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 1044957718224109576) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 7748263089678137262088) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 9002920909869565952008) (lf 7305658333200028598407)) (node (lf 15100813457) (lf 15033720956) (lf 1044956066809086032) (lf 15100813457)) (node (lf 1035941177349128326) (lf 131948912050220) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549880548) (lf 882795693293994020) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 5301723147) (lf 3187075) (lf 7305649324896429572116) (lf 5301723147)) (node (lf 24741897609229) (lf 702645113075236888) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717255) (lf 102262903406650) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 1044940128856637490) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312389) (lf 107212853215260) (lf 9002857874867945439268) (lf 10537312389)) (node (lf 101716973625493) (lf 123155771654172) (lf 101716973625493) (lf 101716973625493)) (node (lf 2040023) (lf 131956428734576) (lf 2040023) (lf 2040023)) (node (lf 16846119099) (lf 1044943972181205062) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 963877534721294388) (lf 8560181060790966075442) (lf 51129237020685)) (node (lf 68723839311931) (lf 123157516566568) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 105015709630476) (lf 942187) (lf 942187)) (node (lf 3490065) (lf 9002677715489687502856) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 6567806576947399835656) (lf 1204363)) (node (lf 121508719730829) (lf 927843788759089210) (lf 111063023091786) (lf 121508719730829)) (node (lf 12685099164) (lf 1117005965339246632) (lf 12685099164) (lf 12685099164)) (node (lf 7047258181) (lf 1044912086343999500) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033287691) (lf 3162451) (lf 7305649320498383061004) (lf 5033287691)) (node (lf 125356406513826) (lf 123154966315024) (lf 125356406513826) (lf 125356406513826)) (node (lf 99739700883462732043010058) (lf 1008906383766503470) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16107995340) (lf 1004400584578973734) (lf 16107995340) (lf 16107995340))) (node (node (lf 10035389081661512712200) (lf 107212047712272) (lf 846758099175309332) (lf 10035389081661512712200)) (node (lf 16107552912) (lf 9150395792063801491480) (lf 16107552912) (lf 16107552912)) (node (lf 63228026216531) (lf 123159932780608) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986667575) (lf 127558315606120) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026202252887867526) (lf 107214597963816) (lf 846777896155971622) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 123155771818012) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139035) (lf 860277697908342792) (lf 138003542139035) (lf 138003542139035)) (node (lf 115457138689183988937637950) (lf 134153237332048) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630814725) (lf 3359023) (lf 891813890416492552) (lf 4630814725)) (node (lf 778255) (lf 131954482479168) (lf 990895278289190972) (lf 778255)) (node (lf 1597507) (lf 837765192095219756) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 882786897200971796) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740152582149) (lf 3178845) (lf 882806691430170636) (lf 24740152582149)) (node (lf 127005338427527) (lf 927820693310537744) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535388921925) (lf 98964368523316) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040714415) (lf 1044940128051331110) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 89620398538776) (lf 747687703466000420) (lf 14161191059)) (node (lf 6863008549520194945170) (lf 9150512885654113337368) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832787653) (lf 1117015866581385292) (lf 14832787653) (lf 14832787653)) (node (lf 1693419988264583272) (lf 891820491177246788) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 101715094446217) (lf 107214463729708) (lf 8560280133385698639910) (lf 101715094446217)) (node (lf 1116994424628740248) (lf 123155772309532) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1567303803656044572) (lf 1004411577682149384) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 2105473) (lf 1099005865245966440) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764852231) (lf 3440955) (lf 8560172030501967134728) (lf 4764852231)) (node (lf 8191210140627507527822) (lf 123159664943190) (lf 909835981749305414) (lf 8191210140627507527822)) (node (lf 1630279) (lf 918834384642424876) (lf 1630279) (lf 1630279)) (node (lf 8121032807) (lf 1098983322371915796) (lf 8121032807) (lf 8121032807))) (node (node (lf 112710479093893) (lf 3178869) (lf 909804095912099852) (lf 112710479093893)) (node (lf 32438613270539) (lf 963849493416689680) (lf 32438613270539) (lf 32438613270539)) (node (lf 13758980237) (lf 123157516648502) (lf 13758980237) (lf 13758980237)) (node (lf 7852679251) (lf 1044928579018416170) (lf 7852679251) (lf 7852679251))) (node (node (lf 99516071190675) (lf 981891931351760920) (lf 9002812838871671652388) (lf 99516071190675)) (node (lf 103916265447603) (lf 963856087935942684) (lf 103916265447603) (lf 103916265447603)) (node (lf 12618104422856248672278) (lf 1008926177660452950) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712016057) (lf 1044942872669577284) (lf 16712016057) (lf 16712016057))) (node (node (lf 14698127515) (lf 95668450885678) (lf 990885382684540970) (lf 14698127515)) (node (lf 138001260109995) (lf 810743593928343592) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 1099000913752653832) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 6051198663690790535176) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541666230281) (lf 3211591) (lf 1098953083654373384) (lf 22541666230281)) (node (lf 352291) (lf 684626311150501904) (lf 352291) (lf 352291)) (node (lf 7047012421) (lf 123158993141804) (lf 7047012421) (lf 7047012421)) (node (lf 1958123) (lf 909832139095752740) (lf 1958123) (lf 1958123))) (node (node (lf 9731956875) (lf 3416479) (lf 828753600833699860) (lf 9731956875)) (node (lf 1351112876580225036) (lf 927825091356852248) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 999912930287337614) (lf 8043744288718243676218) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867061) (lf 105015978426428) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237015) (lf 963877533110681628) (lf 9002893903664964468772) (lf 1237015)) (node (lf 134702859460773) (lf 6862999529118679597084) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711868569) (lf 105012756471820) (lf 16711868569) (lf 16711868569)) (node (lf 14020102025499227619420) (lf 111057050402890) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 85837127663781805736280076) (lf 1116991674574110772) (lf 1044932977064804402) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 123157785034792) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990885) (lf 882782499154460684) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 6936714436824497684488) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p32467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2382461c8d31185230647388c09113239c44447e991ce1fa244ec8f91139232e47b88ca8fab23dc3ea489f91ee227a3cfc9110f3d243648a879e921324343cf48d192261e7a467c90f0f3d2336484879e8bf323342fc48cb919617e240dc8d10bf1206646785f8848320641204817903609023f2c8170481002e3f2800a8fc31f8400547dd8fba002a3edc7db00151f5e3eb800a8fab1f5400543cf88520f3a1e5c42907950f3621483cc8b2717642c9458f8bb2163a2afc5db0abd158e2ed85628abb176c2ae45618bb6158227ac5dd09e949fe289927e893f111424f44a3888a128a24ec445093914a62238528a6570a1c9a55321850a4c82988c28726550a76141829ca5fb19f4988410b82164bf225ac44d09694bb637c92eca5c3113497052c388824b0a96bc42925ad02561418094a5cf1134973422b889208aa95ac44925694d1e02792a0862b10cc18a429f85060a7a282c5e50a090bae14382ea85df0a1c17742ed850e0bb222ec44908b916a62f085a88977113425d44b3889a12ca946c289251913fe2f284fe89fb179427e45038bca140a1d5c43107550ebe21883ae876310c41d843ed885e0fb21f3c42f07cd0f9621783e485930a1416442c5850a0b12165c28505950bc614382f0867f0a2419f434385120d0a29ac44f0a690b0e14282c288f3112c23c45738bc615ca1d4c43107510eb621883ac868f0a241a3434185120d021a2c28906890bce14382f288f7112c23d4477889611da239c44b08e511d62258474896f113425b44b9889a12e2948c6b3252116c62f085b08b5b17842d645ab8bc216aa2d7c5e10b5d4a1e22692868bd7177c2f5533f88964d1a1dbc3b7267d4ca631a92d8a6270a1c98946178c2e4ca21c1c63907050a8e14182a2837310c40dc535389c21a72402c8ef10090b1e32c82c6902b2054120482d91de20b29a8c85711632324458485591de21529a7c70310f6238a9a6c5cd19a54d2e18680ab05dd4d263ff88e2a68f01d432c847aa68b042c0838028a687005430082a0a683182400e92e8a67f10c4393819107594cf613283f503a207f299dc6290ce5204e43a8812a67309cc0e653378c9e19ca99ac6b10d5e1862999c43103220ea2476c8ef11d9414e829933303f207ec7e253339fe607d47ec53318c9e19ba829cfe91f9e07dc829532f80d2010c045532d86160bb2982c63b26094cae226868f0c314ca6304801d05910fa621783e89073219c41c5327849609640e65325802a00740455323a63e4c8603482c8a63f195c32987bc865f0a04197531d84da073298dc63505414c6602181c101214c5e142864f05890fae21783eaa62b077411353138d1e02cc17846bd8d7a1ae430c42e784fe02641735253899e133426192528fc7111433e87e3262309fc05082e6854b0a0c152487b918e21ea151c63b00a60a8a987c13500760d7495e930da56e055a3ffc8c70ffd0a76025829c854b012c152530b8c621c5a984c44109a207dc96192d1260f21f4400c86710014c1602982a0a60718143038778a60317f42ff8778a527196494952ff8f621eb43d582bd0762095418a52fd8f621eb415f83148a03177c0828500a5e71aa421680f3060d10e63e2843887070a0c1c192f2a5f720cc40e52f990921fea3adc44b0bca178c23d474b8e961d6c3de52f781420b92424c8f710914bd6141837725e7013c15152f184e64bbe082812ca5db052429a439588560e52163c28500ea0c4c16344b5815212d2975c5e3032e00a40ec825e907f242c41f40eb8492096c09640e781ce003c07552e9850a0b1a973c0a9096d4a4e1429292a5cb08dc08d52e383a61642953c5e5021e4a9a970c0a909714b7e31492dd8d061a6296dc62f25b3012c15052d78eda075c1e552d5885e1dd435787bca5a7178421787770f7908ae028845c845308a4121822aa5a30d540998158a59f188414b52cd9156242c40152cb85a60a52964c041024e0392963c1ed02b14b1613d835905ea0a6222ac44108a906e6398819d075906b60dc81ad04bd4b0e311803d08a94b0636a86cf0f794afe09a8158a57b18941ae8298a577111c36f81350a514ae60ac92b790421ff646987fca56b013422e52b3830a1c6c958c1a9255f1d04956c809119223ca955c42b03061c741cb874110a2242c47440958c5e0a7a049c095001a024a954c7590f7904ee053830b05dd04e609d813904bd4a9e35f8500a5170a241b7928aa54b06441d981cca5471794280488791ee221a452c6392535224646c8890906723dc419487f8326097a3efc7df11491f663ec887ea5430a0c1bb829ca53f222447388a2a53b18bc15047e389421f8c41b482991f220a2446c28305391f8e3f1888c85430a0c150482791ee209a41ac8e710694a6e14182a48feb23643fa469f84de03641114197832e066c014469b8d3e17f434d529983320654014418d831e0634014529781e6047294ac0c509a54a4e03a82c8a52317842538500a51f216c48588fa8877109c21d528d86c604f41a1528b827a1bbc1a15289848a0934113528783b6077c25c5285848e093c113429584f60a52941c7a90f4207741f45281a5024a0c1a7835922a54a0e8b6834b23cd4a068b091e306a6483a93fc50d1a5d49f628a850715a5423693e927f005a00c4846527fa4fa3f7c01b8fc4a4fb00bc01a803b1f8d) (ReplayFast.packedGroup 6 0x27fc66b87d10bd6091c5f89297163d2fc635185b9199e4a4458fc50f199127fe28c86a29127334c5c38cbd04ca4f944388811081a16cc2e68cc3018607fc0e986c78b82333a351c8930d8e1a8c06e8127197a315c46e8cd908162fc2351c8930d8e09bc66986a313fe335a351ccd919a632f444986c704de2374360869b0ba21a8c114928504d22c7c09652e581ba1a6a94ac1df0b8a089a58fc1c1163d32760f483e88d8f2e1c66c86c71986336444988dd18ae031c20a90cb024e2fc634d86d720a249045f8829d05a645c2363d34d170e224c62b841519a64d843df87d1197a335c132843b10de235c9fe86c69407439491f82fb2315224e5018c571562336465e826b0f8a102c97280b727564ea464e80f519924a9c6698271112617ac3e884df0d35224e66c8cbd156209ac62b840b0f8a4b9405b93a901ea33249d58c9d254e334c24a843b10e2224c50185b30ba24a5466152e598ae336465e840b156209ac50188dd2196334c06282711986174435185eb0fa2335a80cd07d200e0b3c80c4a0394063362659c4db254d280e62b8ab1170e03049728cbc940309c44ffc7d1273527f644285908d4b09c42e893d88d4709c43e288dd140627fc50089fd0ba208a41139315039e077c0ec81db1966333c1fb87670876432c434886b10de216c47088d725ae0f340bb85510a7a026401487810d9248cc91e80570c461b8435186a5007204dc40c5403887607fc4088870a5cb2ac413193e510e220443fb840d27c6046c9728c9d01ea16ec2dc8cc919864e046675401892a4a9a379c6f30e654bae06c92eaa7b707449ed53ff83b2076c01453fd8cce2fc29edc40127b54fee0c181a8a7f3097c1d183148ff3199c04187f8a7ef07640b28224a7eb1f1420593cea7e71ca43de53f1892e13ce35684f2a7df1dc41f493ed8de61ef29f5c6ad060d4fa6027929aa7cf1f5440e8298a7cb103421c53e381e6046a9f0c7b306294f7e02781cca7bb07449edc76707994f663e885eaa7af1a14176487f8bc621fa9eac7c527a710ec3c293d191c221aa9e7c26b018a4ea29e6c16902ba00a29e5c2dd07994f2694884a7021a04242d5853100514f1e46793c5915a15829e1c0df02ee088a9d3c7cb274d4f0611b93a8a77f209443e53bd84aa07329ddc76d092e16429dcc43b101206a29dbd299075d4ed63bb85b0a7671c7c9d8c18b0ac14ebe0c883aca75b03d427a84870d954eae07993a9887620f408d53a7a6ea4d8c36448139026241a9d2c1d70eda0f32407c80f0235237646e8cd2a74706441d753a180d24ba2972d2e503fd4e7e0e58092a73b06140d448dd91ba1f4421182712737173c2f5538983be16ba46ec8dd0fa64e229c7c083023923769c487bf19ae2fc41f78cbd271e199c36388dd10e610da9ccc65908f14e3e9c784230ba209c49c487a519ae143428c8cc91562041428180dd25de01ac98c822303ba106a9cbc223272b093c096538ba7162e1c65e937510e222142868cc90a0212542538ccf2727074c2dc93918eca16429c7d3890fa62fc466b8cbd07de4e3c33386c711ba21cc9b982690b062c7a9c7ccd7271b144c661538b8a322ac29c4c69b08464dfc669538784da05b41115385846e4e0e17b83cca703129c953537f84e217442f5537d84ee4dee2e685eaa6f3129c9bbc1e90eee16ba3c7c80b11791b3643788d70d8f1b343c786c6a6eb09949b9c7cb08754dc616e8306907b1fdc438430188760c0441e886ea6df4a9c18e536d808a4a6a9b5c10525214da63158672a6cf235c36553658d4e118427a536390e623729b0c2770bd520264048870a4bf125c230925e89231184248535fa5ee023a9aec7670f094d6e2e78222a6b31ab418453578c9a19ca3fcc11d0ff21b2a407c7f5101d4d5627280e6a6970374111532d8eca1e1294bc6b325224a5c95148399072206a991c04f0c5e4a6a987c635053d4c2605580b325454bde032806704bd20663f08818a5c718a433752d184822342967c11b0d921fe63fc88dca58b1acc28152bd802e022a94bcccf092a24563b288e6922703d408e4911808a2232487c1490df20d12485c8e10f1124064808805035123fe14293228fc702843f148fd850a4cb221cc427087123e613d930e91ef00f498448ef8cfa4bda473c5d925c5236601d92bc9193189496248c784f64b3a45dc03d25a104ee143813a852709ec149443d884e10f2183c42d060d0b8e13f82e285cb09fc17244a5888a129243ac26b252d0e5e2158396857309f415c42b784fa0ada184c42d06110c16216830489431114250429784f60a5a14cc27b05310cc61408330865b0a041964437884e10da21ac4270869149e223852688d7110c2354523888e148a292c4470a4916462ec859089e71774279481790ea205a439c87510e5219643a886490b321d442c480b90ea202a3fcc8750ff1090646482409023232440848939192224a44dc8c91135221646488ba8fef23243fb486791922212404c8c91011002e433800a904b219c41247ef90ce1fba3f0c8c70fc11fb646387ec914f231c45348d791b2235a44cc8d91131211646c8844907b236441e482f91b220ba456c8ef1159220e477888291c323fc47e48b591fe22d242ec8ff10b920ee47f883a919b242c46648ab921622aa44ac90b1129216e485885a90a3242c42848d391a6)) (q (ReplayFast.packedGroup 6 0xd1c3778fb0a95f04cc09a8e6b291e3a22a56c5890dbe52ae39a8702a56f026404d8ecb256e3d12a54c5370b5d20e633e883925f9529e0b981cca94b181434e54a3801a0a82a4bd4970c42187c73a54979eba189c7484f3f88660c62754cf3f090e36d26ddc5551d5236eaa4ac5fb0c0a1a62a49c42f086204f41a35491a55a0692a3ec68325cd36eea3e8dbb29131204750848d1ee936ee7509491291236eaa48d44f1ba5522623f947d9d423cfca3e8f5ca8ff183438b54538862514aa3ac42f08623d8ca3a8ee8a8fb121c98b547b88fe12346dd545f814e0bcaa2ac09901954c5ea278db49b77513c6dd52b7885e10cc34780b305e53b0e0188353118d3aa62aa8ea9086610c42fd82c49d7f38b42aa4ebb801a1172754cea90aa93ade39a83bf1dc93aa621884331d521172758c1350dbe149a756c13306a24ada754c00d05853a963f088229d4310c421982cb8cb201d41654e2d886210cc98b4da38d064b822aac5551c5a368c2a88ea89d3b023400b80e29b473ac42aa8e2d08fa122c7568cd91b453a6e3f680ce9ccb15946f5c06b08f1155675b8ebf1d7637ac40e88491042234ca2a834928fe399401d88230ffe05640ab85551d3a3a6c7614e9da8fa0994a2a834929121c14381840d0f8a3a9421d8ea110da0d7c42a8e9d283e0cba74dcebf0a963aea2aad47f1cca3afc75d86270c4a3aa42aa8ec29bd737aca3f8e6504f62364a2f8ec29bd751fc732842f28f651e47528e9b05ee37ac10f841e9d7f51fc732803b04f651541a4843329263b0c312949111b20a5ca3c8e9b05ee0c6418d8deb0dae049ca4b8ebea92351fc7328eb7007651541a494911045524e75b947f1cca00eca2a834928be208c3ff815903f2524aa2fd47f1cca00eca2f9494a9431d54a4fc6d70ce95256a3f8e6528aa0d2414c947b29273a941ba8ea0a9231ffca48530da61a0a62a3ed4951d7651fc73294871d7e1884a2a8349292651f401d829910461ffc75b9491a9220562a4ec21f085e107aa4ad4871d7e1524a4a8ea8a93707b420f549988023192a3ece2d28aa3a841b18e9d06e651f4752549785a6368aa4ac4891d61524ea2a947b1d4a524c71683731d41524ea3f8e6528f23a6c17b8deb0866520c75b947f1cca00eca3c8e9b28f63a94a438ebf0c4251541a484331b460b4c14b881d10923a841ba835f1d863a74a44833105ba2f92a48c1ed085e07e420f8ea4a9131b84a448e9c9d6f04d40998eb71d3a523e2178431291b052437c8346a917011c22e5489885e10c436e86df068e052475b54878866516aa42c4e308b951f6a3d842f28fa3192a3dd47f1cca0bd4a3d5483824e0c62a37c42f086651baa3fd47f1d41520600782a0a8ff51541b8837906c20ddc7528ec31d3a38b49948deb28fe4c14754547f83ea1b840999455069222ec3fd8849066251f61e4947b9d3651e6217843327ad51de10c8418a8eb1bbc1a0481f8fd2207aa39c43103861d5c1df5351a6a250b2a38c42f083551be05382eaa56f055c95b88c6a8db00eca35c157256e0a5aa34c54f0ec1519e3268478a8cb0a64381946391a62082a30c42f08620d0419f85ff00224a6aa29d4530779517e313854f1d5151763708702a8b71b5c18d5459a6a21582a2ad45508623a84a2bc5850775515621883bd1d41514e3d484310f6e1d84a28c1c30775229602288a4a89f10c4219944d80d20b0aa25c4290ece2332a24c85110d1511e56d850f1a8d4fb637b93eca88b445c914835d22cd510e01d8292a883030c13181fea87f1f449b0543d8d52146436544f381fa13caa1dc71b030a1582a1cc0dd04de089aa1bc1e90eee16b2a1ac0ff020200a2a19c1db03b202240438028907b20f421e543183a21d9c1e5542f8e5e0ec2a16c71f03160e5aa15c41505ba4f72a14c1850e36157aa13c85510bd509637d838ca84723b446b87410f321b0aa10c53b0ae5507e0c1871d072d50763318c2ea837198c61c5419833a15ca630c183030a31820a1c1470286097a98ac227262a076c178541783ba105c110541584d2504e2038438a8231f143b285b527a5503e21781dd04bd50362e285eaa81707741f5540981024fea942c5d327864a140144bf185de1adc5f854078d7e043c28153a587e60b749d25405842204e29fec3cd0876217443553ef814e4f1634282eea7572b942878d548ceb19d42fd8676a753062c38f824110ae0e529cdc16102e200a29c6c04101c14e2e04081a8a69b1a341785297846a0f32942c1d902ca088a866c13d067d216642c890c99af14d42ac4cd38a561eac2d64ccf889e11342d54cc983ba0892661c4a71979225e9e28896997b1e843d285af1563093c9514813902607fa4ffc04901c11b1e19283ac8d471a8c3638cbd19a6237613893d88d47335c4ff8ab10d46333c66481050d8e09bc65e8cd30bd61e9428188dd0a26330c06e92ef045233660359318999f14343514cbd99a6173c3634b87885e4fba449c04325ee00a2363c6a311261b1c66982770bd61f4466b938d170e32f466986a30d8e224c13b85eb19b210343e88cd70f4a4e2a62bc80510da10f25f8c68f25452c7e32a84788d8f2e1c65e826519b21f1420685b319a64f4c3b286c691272ac465e8b8711ba33642068893163e330c06185bb01ce433258fcab11126334c5c38cbd04ca4f9443888850d46) (ReplayFast.packedGroup 6 0x1b9c2944ce1879237bc0998441086210cc20083f519c2328c19582b58aaa09f421784330569326e2aa827d085e10cc19583f519360ad615a82b310361f5433c809705e538a617a94791bdd379e17a946f1d8d368e31884df1b3f1a0c34e4cad8aaa10cc14b8c99859e368c18c4be987ee312a10dc87311e9027604f8e6b1cea379c04e821b17d238a4739834d0aaa10bc218843328de39a41b7c3c919320dbc6554be9813e39d46f3809d043639bc7358be91ce60d3ca398e9497d310bc04e8e73013e39ac73a8de7043651bc73483c9086232ac2aa843319320dbe1548be8843739ac6568e291cf639bc1bd8e950c460d24739836f07921b84198884f109a2124453883511be1c143be8e8d0436367c97e8e7f1eea162c2ca85291d1132b6735824904a205341c68cad0a960892716c7c90e7a23d4439843c9b931f2421e4cad9ce651bc73483c9195a367e2178d9f172e102c5c74d9f885e102420a8cf6995b10bc5b68c6516fb1034636409d813e39ac73a8e6f28e2379c1a4837306ea38a474a8133013917ce3ff949b02b10276311803d085e107c0f6821f02b23a343fe887908aa132c741405d84fa027402e800a884b10bc2188cab195a0fd45be436f826e14f4744409f885e10c404f85f31b9239d46f38e4b069238b474a836f0dde0dac7148347084a004400f8e9d1d060384093848b1b3d3a763188e29007a092412881ed044a056427287fd10f2115434e8e830d0612fc73f4e2d813e37246f38e2d1cf751bc7344e2d813e372473a85f31bce392c716842f08620d1c097948f1d121b7c74e809f291e372474486df0be6379c72583491cea38b4a498e29085e10c41a38011025e007c01e8ebf1eea162c29488a9100239ea75fce7f1d7e21e496184bf1d053afe01e87fd1cf705640f680e89c5b39eca478e890dbe18347168e691f323a7625e84e509be3a3473f80a10cfa1634294929f094539eea478e890dbe0d2400194af1c520da47398fb110f2234c382877d1d1a13947cc4e4ba91e10bc21890cd06821bbc725842f0832087c2ac4e4b9d2a38a412482511ce60d6c7cc84e51d1a08943be81f9171137269948df71b870d84a3045f3813e17cc30e86231eba39d496d8dfc8be7027ca47842f0862370c30f8dc90dde0d1c1a0836d06de04bc74485f31c51372674a8e2325b63efa2f9c03d0c3e17c42f9855504fa10bc21886ef068e0d0400c834906d60db47398e911bce51bc7348dc90ff6227c29385290ab6162c7ba8e7f01421f5403194671cf537260ac81f90a963a326e1c3251cea51d41b68f62813f0c9404f86270c4a4a2a04fc09f1e7d36b6008801f01c9361600b80e491cb010474e478f90f61152212c12f2961027e212803f11ca1e3ca4793171b0a35fc7098de11bee027c75f8e229b0b00fca478e4b1b0a36b46e18f211b92122c7c84f2186ba0a5c40e889f026a027c36f85db0a4d370e75f8dc29b5b36b42458f0c9b0b392c01f948f085e10c47d58d851e2604d404f8f210dde0d041a4836b052e3bfc41187ff02b207e42a58f169f5700fca478ebf28be364c7d58fbf013f0d7404f8296a8bf10c40e5875f0785392e0938d9b0916392a98bcda3290e387275fc42f08621bbc1b283409b4715541668433024e0c6c36b8dd2884b23943c7948f064a15546c48dfd1ea238f401d8da31e7e4c5c04f8297059a3afa04fc6df026a111c2aa827d084a20744118821113e1ffc46985270a524afc0ab87030e0a1c6c0c287650b72074c13087c10e824acc4798059110a09043ea809f0b214c5e192928ba8ea3d8c1b28f029d7f049c6da4da38692239e1ae947491cb1e3c2178431219a0d8c4728f02863f10cc36b831e91cb10c421790cd06c60d24219803f1b462394412829711ce520c6fb4da3886210bc86683690692524c36e928b1b46388c6fd87050efa153470c4da3886210bc866836906c60d24a4985ff0c1a1b74303928b1b461cd47168ebf0e0a4c5c764877d0a9a3b6298bceff007e2324411887b1f63115425e8f998bfe3e36306869c9d7f19cc7df4e2d885e10cca2f4dc39bb6122c7cf4da3886210bc86683630692524c36e83250e0638b2473c555059a36b23c7c42f08623afc3c790cd06c61224786478f9d7e1e3c463c4891c951e3e75f803f0882155432282cf291e09f47c688c7103a208c41087ff10f6234c6d192c3091a12247c8889f026a1b7c95f81571196149c294870504c2061424c87650b6e239c3c781a89b47368c2448e0c9b47368ca3784891da9368e01f8555059e231c411887b0ffe368c7d8812f02b2115424681ed097a12246e14da3904621ec3ff85550c8a10bc218813502b2115424681ed097a12246d183471b87004400f80e3024e370a6d1c6dd0dde368a7c6c42f08620d241ae835706821bbc20d8f3c9b4711042aa827d103a208c44f88cb10f614a433e84550b163e3425e8da29eeb137c6d14ebf9bfa3afc6da8f4b8866520a75fc48f1e953a8642a87f29b77163425145559b763a842718555289e03ac79f4ea99bfa0bdc7654ea19d7e15547508f7500f252247544f759d7e1554750947b262e155275fc555289e3afc6e98ebf0aaa3a847ba84851f3152d6219831aa9133afca4485549dcb1cd41e14e2d88623c849458ee49b7715547168dbaa9671d4c33654b1826a3ec62178431291e))) (q (q (ReplayFast.packedGroup 6 0x1440158011001a111c05d8fdf1fde09ec312809b03e620740c0834903120d641a283431fd23f9c1e383d107323f8c7f082f705ce0a5441c883705621f820f9c6050cf2111c44f88cb0faa149c2ad84691ba5060614c82f70d0a3f8a05dc0f90d06181433c86df008e014c00680bb200a026c6ec88a31112401c2618de1094102ee07c862501760d5414086790dbe00ac22385f911b223e440e88231042227c46587ff11a6149c95f87050e0606040f987c10c864aca2fcc0f901760d5417b8683008e00ac34290290946152481640bb817619dc3128053008e1b8c33c86df088e22a440d852708c6060600686050ab611e41ae8683008e00ac83184a31bb502ee01586770c4a328c1ae8053008e1b8c33c86df088e200441292bf02ae236414b81f303ee0bdc05d800b030237cc2fc88d30fbe1c1438185290eca1f0448087849be7181422c845b008e00341588df30d0a407c3eb90109be733848104ddb8a9241a233bc053008e1a0c33c86df200a376445188890cee36ee04d84c91b75376602380530a52163433b46e384f609fc3428ff88cef152480545f390ba0f2a0c4c18906a60d547ef41899fca0d747fd40f9808e376c83b8053201e09ec0288ff7026a37646ee845908b600ac0098011001e003422484470d0612e42c586771066227c2948def0a4a17dc2f886dd2072328c30c905719c237cc818809905ce0b943ea83c701f237dc0c4834521160d242f988230ffe05640f981ef0482218c3714677801e011c029900f00a23fdc09a845b00560044006881d1c320d441ab903920ae37cc33b4e198ff605640fb8e189bb7011c0288ff70056376c2518e198a924222251c09b026a07dc264858d02b21fec443889f0946384e2fb85288dc71b8c37383ca9bb7011c6ed84c320fd376e00680110056011c22d80511fee014c807800f06a240e41ab90571be611641a486770136207441188330fda033c0f68ce1206219f417383c7083919de825835720ae0d4481c83491bb6377c2f9908b0dae19da6fbc64f0c9a4074031906c8cef19c433b86070c920d141ea874a9be70bdc8188da98d0a36a26f3c64d08ed328e17d8ca29bc313a427584772005374e23c8fec9b530f441784da386b607d495f4ce18d0a1a72656c30b278917ce3108299052a0d441679039209640741cc85f30c0e0b22651c35703ea4ae414c4c9b8d0612da453c68f097121363e687bc906b07240db825e8faf0e64164470790521f5a2f9c34906860e64825454187320d0a212c80102ad0efe398941886df00fc14c431f806e00c47e842e38aaa10c416782cd07760ef40df87551ba50ad604e809f05c600fc31385f3063e0ad46f98de11bf638a41a8813305322074411882510921ffc0ac81f919c2386419885410dce384a15ac36f056a0d2c1a88e38856b0dbc313803f056a38e46568133103a208c44f87ff10f6056422a853b0a963cc441a8f32856b00fc3138cad10461ffc40e8833104a0dbc15a946f1c5e0bd41e492fd1b450ad64248441086604cc0ac81f90a9614ec7d286e706620cbc1e4840107ea3b6415a8ca286df189c01f8e331dce0d5c65688230ffe36a40fc854b1de50c7e313803f071a0c7c6fb836f1dce379c77d8cad104620843ff88d31dce38cc21283bf1de24afc36f884c877f3b9c71983bf03f214dc77943bf9dce38cc124825102b60efc5c0853704490efe0d0843107ee0efa212c42f18910efe75b870686df189c01f8441085e0dbc72f8f3d026632b440e8823104a1ffc0ac83bf195e103465a43bf83da10941e48c9b1dc50dbe2aa842f086210cc1df8e3928de0dbc71743bf8dc2189c01f84310266229c656882310421ffc46981570e06068439a83bf1dfd229e09986e10c4e00fc4538cac9bef0c7c313803f1be637846fd8e291c4604cc14c86e1114f2074411882110921ffc46983311176213620087048be70b8c04e809f0be621341c59470909b10bc6fb884d0692106a426c627007e229c411887b08aa2134a4e8e55098a368e6d18e44909b00fc45388230ffe10bc426949b1b53056409a853b1de1229e313803f195921360998627007e2074411889f0ffe21ec0ac84550a76152c7898f17106b16dc6f745f3813a027c41a8df31bc217cc2f78e228be70d440998555086617cc167945b1c3920d604e82e30c4e00fc04f85550bde0c7c426949d106a3bcc7358ef728be36a41668297104621ec22a84cb1ddd20d62f78835114d326621d88c784361cf2453d49d1f72189c01f85551f3e132c22a887d104a0a5c1668e7e906b04cc41a484d8866231ca2d8e58906b15542198c990be50c7e7258e3306ba3bea171c09d013e3ba46fe8e3d1e060b8c09983510aaa17bc7b185f3059e0b347ae8db5024e0c7a2f7c42f06ea106a171cee90aaa38f44538f0302660d4401d8f251d1232b42f785f128de3b2c17a83c928860cc4154884d106a0b8a744cee91c7a04cc1a8803b10461ffc0ab81a108620eec1e187130719229e2aa8433114e0b34a418db4914f00ec1a8813305c23d8c29d854b1ea23d5c373832f109e229c6f7858d1b463d12170c6250dc20a5c197884910390b7e17082df055d17ce01d86250be60a5a157c27d055a0abc40c4e7f9e96376a73dc265280517ce21785f3104539ae2448eee9cd31b5c96f4e4b86a60d4472f4def826e) (ReplayFast.packedGroup 6 0x175c2f085e51abe353c0c5942901ee22b43f241539f86188c22a8877113e1b7c29481351cba054c2a68fb689473edc2a68e5c82a700247e1862308aa21e446986df10ee227c29481351cba04bc6f78ef9118606840a9804309460d240be81ed0b7d128e2ef85e10e0a1df479d83691999054e31184550dbe21e446980090342177c2f184a302a61c0a251cdd70c46115443b889f0dbe14a409a812f10f2230c1a48e5d001206842f185e50b7e07b4240817d1ef2003423a41538e6a16220a8c06b0eb503ee2f185e50dc500260a980090a9e3d82004c153001238840a88f8b0a76154c2a58faf1cba3edc09a803d098a163407d84550be2189c2948e9311520a74400834902ad03ee0a9853b1f5e05447c5854b1f6e16342a98e5d007a04d407d858510ee21f444f88010a52055c36e83492615054e0a98fb70a923d840a88f8b1c32128a2a1c5fb2949128e0a98fb70012388427285df0bc220dc0f685d482a7002471084a302a63d8431992b482a716cc0a88f8b01f611442628152894716cc0048e2101f612f427181539dde3d847e185e30bc239742ac803d2586113c976887d1df22004099835502ad002600481530a763eba0a9c54b0a9e154c7db81511f16163407d80b704a64e1c7b08039013611146f985e30bc2179472e81f7026a26045d781530ff611843ea8f7900ae11d2004c00909463eda29fc4c708a9128e2a68fc30bc6178472e8035094639fc22792ed0a7e150c77c8f61026610949614e7f9f86397425180351f5e04d42a48f61258621f440081570fd70d241ae930f1d25128e0a88f8b09863e72004cfc302a23e2c04d84c91cfe128c7738e5d03ee033c3f587ef0fda1ff443e882302a6002476c4ee79cfe3b9a777c1c31e3d39fe01a80391cfe3972251cfc309463b9e2a88ee70a7a3eba773cfc31ec2188c7358877113e221c0a88f8b0992026c07d8df30dbe163424f85291bde04bc77c817303863b9c2308f789dcf09642f187b50bca4cfc23983af0c0e0d0a251c5b3016e05447c585e30496094c2f08e5d04463b9c7b08449260a3a4c17d835d1e76128c7d792ed1df207cc1e3841e9dcf07dc0a88f8b099223dc9618ef910fa3a344008faf026a054a771c11306313b660a88f8b099200d40fb92c302b623647b0834905463a4a763c455277e0dba75fc53d1cb93ade3068534884b109443e4e9d8bc2179474ac0b30d1e12ea6fbc2f905ee3cec1be8e9282a3206c26b8f9d1ec211f47448f7881f705442a68e5d0a963f0c29b8faf026a15247b0803d01f612f4961887d1002055c1ae8e931e3e3a7441b84131ba63cea58ec01701c1150e2f185e125da150c77c83551cb903ee0a885df0bc217540f680fb106f15342a485370a9639747b08faf1f8600f496181351bed03ee2f081510bbe17540f685e30a9a152429b854b1cba3d847d78fc3007a206c31181350dbe054c7c587ff098e238c710821f1e7616241ad94aa81ef03dc07d87d482a3177c5a68eb702a23edc2ef85e11caa3c7c1258253106e3cec112841106f62c7241bcfb70bbe178472a824b04a620dc111855302a120de7db85df0bc2395478f815106ea0a947498631163a086472e83511df21bbc3ab8716854b092c1298837053a088a0a8cfb70bbe178472a8fc302a239741528b1d1d2a086471088371d260d4c77c8eb705ee3b841e8841a9d6f177c5884e9d8bbe2d3274ac2a5163a054472e8fc31e3e3cec1ac93471d250a960a88e5d1f6e177c2f081791ca905467e18fb70bbe178472a81ed1e3e092c129814d044a0a941a4835f06e23be474981330dc200ec31281510ff61ffc42488e3065e1c0c1c88ee4854b092c7db85df0bc23954129814d04463f0c58e835d06aa3a4c77c82a51d1a18ec2ac4e8d8bc617846ed4e898bc617842f2847308ea181400b84ba9cff15447b04e6b89a2115272fd3490e0939662f185889cab2bd45a485b91699392e0bc8224963b177c58e4e458ec216226f9cdf31e3d38e640d8f8a9c6703f49f54e2f9bb61562714c03f007a3a4c9a38e5c9c3b0dc42114df7a60e054a6f9cdf31f3a177c2f285e3288d37ce6fb8df304ba092c7ce8e1d1c47072c0964e1d824e138c6eb848b1ec137de2ef85e31a6a177c2f185e51bee351a70cc4bf1f3937de40d8f8b0bbe178c2f084971abd37d66a3850d1acd37ce2f185df168937b69b3886e827f04fc29a46e58dca38826f0c5e30bc204bc09a81331c2e37d437c85349bb7113c9764dd980d24c626e9c63506e20a7a6cdc04526352c8e1ae82969203381c99f8dec906f18d49f4437d8c6a0df49f4481b8bc217943a5c68309651b962f185e5091a11fc6cc8e070dc701ac23a46d38b76145c06182630f8610349e094028cef1c6c0c287c9087a21b440288ad11da06a42fcc561090e1d02250c77703d20faa234c40d08022c8a22dc7c50eca4f4a173c6e50ece0cc2158c075273107ce09986e106aa055c97c83308313090c9ca41818f9e4d8207cc345068e0ebc1d983b50b1102ee1e382f080a3014422c845b0d39014607c845b008e014c028802b002219e434180bb026e04d47f28fdf1fde060440e88871b7615247f941818c4a36746cd860d0c0a06041a48359068a0d0c7f48fe707a20f541cc8fe31fc20bdc14a82cf1fea19cc33886d30e9502ee07c86830c1a19e436f804700a6)) (q (ReplayFast.packedGroup 6 0x4dc7558eaf0be236942f685f58aa203da2f8c1cb008e20022f6c6430c8a3b143f588bd026e360c320863f0bda17d42eb802f0be222dc77b881d1046208444f87ff11a61cdc29c8eb88e6f04d429381570a521c0c38281850e6e1d949e345f18c86191445e81370a723ae432286431dce22f409b863d1d563be476287eb0bda054c2a485f09df33cac1b882a282a707e43be81529def0b4c14b4eed87220e647768133065d362e75781cb008a20026c1c5e30bca362c99f8d829de7518c14b4ef19d5e3bbe03487d69d4f3cac99f8ea69d3f3bb499f8e9e9dcf19143218ea29d73178c2f28eb9267e3dc2770c65d1c753b6602080909d8b153c45e81369d8718f476181c11b4a3aac2478f6c9b4b178c2f28dbf267e3692761c5530cba39163d385df0bc61ed47224ebf81ee0d247518eab1d5e0e64a284eab8bc617942394ea38bc61794784933f1d453a4e1698ec29203178c2f289009cff0e641b183ba9cd713942ea4e67859e0b4c6d248b78bc6179445b4e5f814e0bba72ec6850275396610c86dc9ca7049c04546e58dca380271dc55301ed38e60df8127265d38c60938e298396022a710c633009a52126f2c5e10bca02a425d4dd98b1a3c2a5d7c1a5101210ea4c0c0cf13024ca46f240cf8bc217940678dd70d0612ec0078dd91036135c5d74dd9a63638aa6ebc009019e3a7440d84d71bae0bdc45e8ece9baf033c40d84d7001222f47a785e1019e179434184bb012e206c26b8037001218847208e210fda208c14a8dd7059e36e46ec8eaa9c4312f401b80cb0bbe179470cc50f190537de09e817c9be703ec73e4def8c8a016416882b69baf188496546dd86e6108a067c0cf0a9a1b726c8c68505e12ebe00488bd1cf22606027931a917b123423f84891eda03ec6e348b78c8a190c432ce67267e39f236ec0cf00121b742a4847f1c811f9e0e585888dbb033c72186dd1c8218cc270875b8bc6179475d84748dbb1b7400440cf819e03da36ece4301f612346ce40f78012393c2418e4301f6123c6ce40cf8aa21d6c06780f7001214f436e848d1b9a03ec23f8f708dbb1d6c06780f700121b743f3848d1b811f9e06786dd0eb603dc00480fb08fe3da236ec0cf0eb603dc268858d016e177c2f084e71a7503de07b8f48826f178c2f286450c8603e6755933f1e8503de7b3853d1eaa1b7c004861d0992026c3d387b5116e1d8409b8f43090e190c6dc88371d5609f403180f91dd603dc01b88651cf103e641b8eab04fa010c0e1809b016e092c129813d06c605f40f6822701f217fc36e833f0fce4db401b8e788dbb11141e383d127d21b723f3c39101264db40898e7901920b3c3f38827057103e609e83631d5609f422282590bbe178c3da80f9078e0f4444686dd9d9e39e417b8838826f070c29e8f550b1a026c05b82590bbe178c12582530f6a17842f2933f08e611d475585fb0c0e003402b801900d609f46dc802d05a203dc775836301f205f411392f507a22f5473c82f71d9d03de22286dd026e03da45bc5df0bc616240e18f0690cb010c9504837808606fc400c06901211fae2f185e51d8a4cfc7be413f8bc6178409f47e5827a0d123adc0090aa23d6c2448f968e03374407d8f728be3178c2f286450c860dfe75e933f1ee50db63428696819f02dc004824b04a6154c72b8e490446132404d870106da0dfc2a28e410c3e00e4735887710fa1fbc06781fb0be238ea1bfce571ca616342ef85e119190db604d84c906920dfc44f836d1c56188401b875b10461fb443d80cf08aa07ec7208e3b0a8a0dac72986dd1c690db61bf889f06da38d436e853b1ca50dfe1a4809b09921f9c40e875b1c560dfc71d81fb019e00e42a78e408eb7188401b82988e03154c380875b06ea38da3adc0b70496094c11184230e0318c471d82f905f638c4715829f0d0a18c43d7825306da0fa4a4082f08dbb16346f745f1913e221c210853b1ca616346dd8def0cfa38d41e88e3086df189c1b7405d8d0612ea004c05d001206842ef85e30b121d5c78f458f8e72128e47688ce82a71b7c72f92be80bb054c7b0805d097a206c70c8f8a82a73e7402e84bd02a638842618e3882a7017425e85e10bca12d47c584c10a923eda02ec05d1ec2054c2a48fb70a723ebc27185e10bca12d47c5858d0bc2177c69d415380ba3d840a980fb1ef238842f1824b04a617842f285490a7215447db8faf1cba088c0fb84a31f1616345d784611769128e2f085e509ae12cc2fe948a85cf17842f284eb0b1a2eba0a9c05d1ec2375c2a48fb71c4209742ef824b04a6154472e822303ee3e740968115152903de3ef87dc80bb01747148f1e80bb3f0c311845510f2234c02e86df01ee054c3f5870283e3136c40d40f781ee054e39a80090342177c72c40f79cba3f0c02e86df01ee188c22a887911a621f43f78701094617842f2858d0b723e2c74e881b09be1a0c25d8ee11c42025c6fb80ce80bb03dc7e1862308aa21e44698877109221f40048d910bc6175c2f08faf089e4bb477c8ebf0dc22004311844106aa22ec09987050e0609840e982e706620cbc2dc858f0802060c45b88bd10aa219440b941f00ba4f7207bcfc30c46115443c88d310fa200443b8849088200246c885e30bc2054c7d7844f25da3be414086e10a6e3edc29e8e5d06aa22ec099870304c207c419785df0bc6) (q (ReplayFast.packedGroup 6 0x3abe2458eae9d3f051474f4ef78c423bda7e1c12727193efe318869686f700e429f42e386f60b8a6d1c0351b453ee607e93f09f6f075c9dd4fb18ba64f0a7d7c26b27c53eae286936487070ddc1c1495b8e62256a18fc03f063d3e9620094309f3f09c4a064f9d84ca4f927c8c2712529236613d88d89f17011494e4f79829a26027b4c10525893b060d18ec09ec33d847b48a2707ea263a7b4c3f7081a25ca7b0ca1b148610044ba4f57890612248bc4f4b85120a1c7a2c41b084607741f64d8b8c4e362a79ec62b0ea64cda79dc6490c961ef2795c5c91e553cce38e83949e63171446e4f2b8a563c860ef85ac9e3f3c7c247848320cd3c7e9368485210514ce3b785329e2f01cc23a4f13849a0914111453383be14cc2e585ac9df73bec28785191aa53bee569850d15c53be632884769de301bc12f4eefa4fa2b2c2878d2e9ddb3bb4571851315953bb628c85151a793b9e2878d109da7143c6724eb584de040412f4eab9dce3aac75a84871da53aae7738eab20b6120c82f4ee79dda3ad47738ed29ddb3aac82c4ee79d6a123c9254ee1a31a12148c14ed39d5e495a75ac48b1d693b1e23f848923013b16762847f08fa49ea762d26f091249aa322c645056d3b0e761835106ba4802761d13306a6442a75fcebf06a60d448964ebfa2120d748fc4eb99d72480c1ae910c9d730d4c1a891349d6b123424092689d5f123c242924c9d573aac83e847f20c93aae244847d20d53a9e246848123713a8e2aa82cf1e350e0e1c192f50c5e514a74fc25304a23a4e9f683449ca71794082825e9c6309a40d2495b8a7650624acc95912b618626b4c5db1ad1384e65380f315c9379635380f510e221bc3fb889b11ae4eb408e46b78d6e18626ebc5c3094e330c6ddc5eb0486091c2d787ad25453696058859d0971362e01f8ec69b07029c17849fd8b6a1d949969411120a08b44fe490184de037497748ef831a0732197c6e1065d22de1ae83551cd9219601d92b9052d1fae3f5854f005e120c7a747eb88fe00ba3adc8ab11d118e631c8379053d1be630686968c7f010431f46e78c720de494d464386ea0f1231fc0691ca514a618582ea85cb16347098dba834700bc2418eb482a7135c40d4151803e0044070413f84f6236497d88ee811718e4140402f805e18743f5861f0a9e03e2017c08b1b4a19740a881a3130200bc2f185e505ca18ec02985290fd6152429c8eb91d4618fc99f8ebd02a604fc1b8929a8c7f3dcc77c815386b6054a294c54f05cb03e4045848d1b49068e2f185e510c9054632e815101ee068c29e8eb8834719740a880cf120203dc0458da50062188413d8137088e068c3f586df05ca3abc29488cb103a3bdc74986430c7e181c75f45298cf237946c18f6885cb054432e80cf1202022c6d2848d01f218cc271875a8347054477040f98bc6179407c41518df2022c6d2803105a618842f185e502a20a5c40e88231042212444f87ff11a651ac0ac8d8b1d46068c99f82e50c7e14a475c848d0a723d0a30bd3510ab914a6373832f0a4e50b438f945885cb17942f1933f0116369474683991d72185c2468f430a9e1fac17287050a5216e42a48f728df304d409988b71d721be431f4d8b9d5e112c0458da505a600c431082971042234c2ef85e328d63a8c0d085890e6a1d5c3f582e50e0505461a4835d06a21fac751863f0dde1d5c985413f8bc61794753408b81f63abc034808b0bda2402045c13f0cba033c0a680b701f6022c79581510c0a17ec12582530d3a108c2e98222827f03ec09f808b1e560dd4751408b81f605442fd808b1202362c1408e7c9b170544303865d0c42362a045c0fb1d5e01a409f81510c0e18142fd865d00824b640938e7d011618840d08eaf1c7604ec01d88b706ae3b4c17a930c9b17375c45b8ca38076328a45bc5e30bc204bc09a85351d71190610c89fe827f054430487eb05ca03ec09f42e58bc6178436f86e11d724bb431f413f85ca39f413d8eaf0fd618740a886070c0a04dc32e8641116e033c07b8901027e379475c8f69088e232c6c1c67d02763b4a45bcea31d5e01a43f582e51cfa1904424835d1dda0b0c30e81510c0a04dc1858ed3116e17c47a148b7807609ec2f085e50882232c33e8f691bca12cc48084bd05ee11549df88d88c83187440e88df0c82229601d873786ba0a5c33487028c870d4c31f8ea307324a32320c65d019e240407b8eaf1c723a8a172c1510bf60a0602282a082a3054431f87371d4505460a88eaf00d209643da832505ca0eb416440bb90920a0446583310cf202ea172c1511d5e4c849d082e51b1639f22fbc1cb012117b60208127011d0b962f6803b06a218841818eaf0c8224041858ed305ee026414c881d1066212417285f71dd919060208eaf00d238c22f6ceaf0cba033c07b8e39120104de32e863d0c8a190c2f681371b4a0544320898101ee22dc6c1863f06a622926c1c65d0c7a191432181371b4a054432080f70e6e3b0a452c5530fd51cde0a88ef08c83191432181371b4a17b41a4863d1d5e1cdc45b936d114a17fc3f583551d46190431f473786a218fc7778ea28c833abc1cc834300321f5a31fc5e30bca3a7a09bc63f091a04da31fc6430c8a3a8c32e85f50c7a3aac32186450c7e153c3f5463f8bda190c1ad835d1df222da2f6c6430c8a18f432e8ee7117a) (ReplayFast.packedGroup 6 0x19a43338d42a24f449c2458ff4a26f457416882d3226d45768a882cd233944fe8ae82d105a644fa8aed18d059a46f2812d15d204a40bc244902aa2bb457424794eaa6eb4dd482a904d091241429bad375091e12349195375a46a122c9204af595ea52da6f6c7cb1bda4dd25d9cbb30a2614345d24bb39756141c5d9540da81a1622a79d4190912120c9084c6787ea10246334cf187fa33c2a78c013004203a29ddd3bb1a4153be3e5843ca9db04cc17046c98f961b22a75c48b23b553a6272812ca9cf1f2c36254e581aa036c94c481f85ee207a683c24504aa04b257ac26904ca2bd25cacd0707ee10345ca4d079a0e0fd45df452d8a5a1622a71cd750a1a3552a41c4c7243d2b164298ac4a5a3086c94a4ab580c60ae2547c17928d52a362ed871b25a1214e5468a8f08022ad22f9c5f310a54f6ea4193daa71317149c454cd8f925332546c3f7081a2a32a70c50b1aa5537e1ab9132a3c744448f1835122c153760b5931ca9b71c74962446b80c611aaa6cc0410119535e12185ea9dcf3b9c56154d58026008407154d3844e153411054d19676141c59a54cf88fe3afaa66c7c11a49532e2868b3aa9931f2421d54c7973e33d42008d24a98b48041a5918ea98745c48f48353248552a6a5485b090b3176c42c54c1820a13faa5fc7c91a414b163e492c4a97b040403b52cb8f924b2aa5dc65108e552e65168507145152de5958261173d52c605280a304bd0446006800f022152be0a283d3067d4f4e03784768ac31c6c23093d30ac152ae20f8384a94b14742af46898d120bbaa4ec0af04bd057e0c6815f0051524e10280e8a9231474a1b548f801a005c07454899a22141c68554878b9e50faa42d42b29074a3c9ae54598e360614a488740a7d31724a2c529f83061c7494f4ec58b6615625b6c6490ce1069676293e882bf057c0e6414f829e10140d245f9830a1c6c13487c9081a10e48ac886d115a23b42fc41a584c210ec4368871100a20440d249cf889e112c1df89ce87e30fc45b583f518910fc620283f116d952061d683ab03324ba27f2c3e71fca0fa2463d4150dfe231a9f8c14f27e151ee33f8696a8e7077420b833307d151ae2e9822883fb0a1414483aa834b07f40d24c9d86663272a33c6490cd9518e33f86988d6f1aec35b54618ba24d82a2fc41316dd51662978f20a8a707a420f5367a6ce4f927fdcc6b07ee324a4e1c44f0896273c1df89c293b30dc47fd49d793ae276430c49d593a6275430c5451a30612048be53678e3622ac474874097b31c7c9b347438cc619a45ec473f8e861e3439f544983be088aa23c0ab05dd225e07e818b112d242e3e0840b04d2242ca185443830a4562a18c40b08714db647688e10dfe4db244bc4610e3e225aa01d4030b1146de75391b6a853320c2838c7ea833489c90c847f2429503629c8572a49f10345bb4ec59d8a4974241924ea813098495948598ece2162249c6690925500e29583bea7e3524439e53eb866606e28aed1e1091a476287bc19d07613ae675c90f722ba464a761cec3231e43e41aa915aa6db1e043c9873ca59b3f54873848d21a945761aa835d22b93eae23e917c90b310ac38f88592859225e44b84f491673b1c8c648af830a4f94361d2cd0351124628687c70cc61b0c9b684909017060c230871f0ac222bc459889910163eac11881a8a7d33b1492c4ec79d8e45ea9f2c18527b94f8e12683b0a7bb118438d8560a1f7238447550f79d7243ea75fcebf21ed4f4e11d84f4a2f312342439178a78f401c8bd848d23194f0e01f8454a78304e40cf53bb8a1a344268ac50d1a294eb608293ac9217242c43553b98a1a320a9d6c0a50152394c95c84fea75314ac2c448ef8c061804477446b8c8e11aa956c1a9255a1cf29ccc19d075d4e5601f8296a6db219c46d4cc78a1e331a9b3c18b11014d9690a904309024862950c145254122d645a886aa6a3174c9c3481f806e207ca2a5349806e000440fc81f0529204e0e988132659080e3af867484030f441c541ab840208b410141a7835608bc0d341fd846a07f2997c3d1083d4c5e2c485370ae546163e4915984d24ee287bd18521ee0d548ac530d80ce15ca97dc37112214bb60f483eca5bf01d497452d986ea1d5c1e2526980e249a2957c71d255e3f82886c7c904d24432965c269258b10ec95ec21b0e8110860f481df08414ae6039856d08f14a861e98344a53f201442a88ed1e6606941aa873ca52b1f0437f873ca517003c00b8090a4fb1c740c192d0a4db01a403383b0963b003458e4de78092379a934c39f05914936052820901d1492e13c825ea373003c95e488188c212442b088ab11014436a0f94490875442647488f510a221cc1cb822f0875420e1eb82f0a0d71c7c833c4610ac1417e09e8342a0b3087c0734de7843205f400f80e081a3050c29a40cd8e3a1d02000c0d100020332636c06b1bcd128e251874087f70fec20383f118d90fee63283fb18f5415e5e68bdd07ee2f2a818c0a701c940b61378220a053303c1ff8bfc9bdf0c0c6f7501f80d611da80ec6e102660cc2807cc0f082a2d627fdc36107d10cbe099832e9fdb2f745a9840d17993fa600b82ee9fcb02bc1774de58a3237924fec7c513f920e622288389fc7176c9d446178316185a29fc03d0a7d0b861a982e09d5b00ec7564fe184ce502247fd44f11fd))))) (q (q (q (ReplayFast.packedGroup 6 0x3992022c06b008a17dc78240459bba227c46f88a9104a1b7c30e8043008a38fc4528e769b2f117495a948b1b2e01446e541258c6604926e5c5391b95398603580908e6f011ca884523809246fa24ec4df065b02a407241ad8bba176473041398dc20d4c1964125917e180c30085fd0c3617ec2ec85d70bb618a424e848b091211f46ea8d931eee407c95c806b1bd615947d686df0a461f7c43c8f1d0e6e04140928455258600ac01c8e5b1c3e06b409c41259b2612f426684cb097e387c7da8f89024a16749704f1d83963c7239bd4d9011a387c01584cd08a912763148f5f09063d042478db7093a17ec6f585651ea615e430d8dff00d63a5c73b80370dbe17642ed85231152227c41288df0e6e3b3666c8e3e9d2f0114048449d8bf637ac2bc901f00d636243018601093a536408280d304de4baa24ec5fb1bd615947a9901f257236242eb8e970bb61b7c2ec8523114622242fe85dd097a137c7a392a71cbe127433e8ecc9d2f049c02080e311ca071ca584125824a394a712c04125c213e4054859d04be04940714ddd8dbe17642ed8522835b0294a5881ad024a53626cac277011904e60148125027122fe45f95331eca122474b48bf917e54cc7b248bf917e12f46ca85d70916122423e84cd099612fc6ee8fc11ef638947dd8f8f0c9a37ac3418f750ad6166c9608694aa6718cc45f84bd256a152471284cf1f7554c6319948aa8cb028c05492a29f67044c1914e978c523f02730c09b093d22fea328e61117e3d9401e848b091211f46ee8fc11ef619340358deb0aca3ecc29287df10f2115430d86271d2e0114339857f012122fea328e612a62377424784851f823dec32688bf001a013423c8e250aca04547d985250c5a1774450889d0a361b042bb866caa6351947308047117d54be0fb85be8a4b17642ed81350a4922fe2ee85d90c66388422e8e2509c2135c7dd8f8f03ee026c2df849f110e22faa96c4e301cd5196a32952f2a5a37728dfc219237d54be23e8cd91ef554b624594658aa23d92984c6b326124f12184c0fd06115146034808ea69b10c439387bc914f02cc453517980ea5192883c7250ec143d687a835d06a6441a57dd34d22f2514254dca9b01022beaa32c65908ed4d36806900108fe400a540c08501062a028abc3d9269943d687a835522ad1bd631294648de31bd437887bca51f4a3c1e6552b8dd61ba43de538f84c6105406081fe95bf09ac287938e82ef05940bb9344956f2b7c1fb8ab6a6b303f49ac55298e461c8430c5527887a08ec436880527153f861358c571fc1360e3428d82aa3f09aca8f55258e361d02a91c3b90ce9548612a850280ff09ac03f951f907a04729c5c26727151e363c6843caa3b3e2c096551b88e652ec9f0c6550f79379679d866c97df198c5f748db850a0c5246ad3e10761211e03784748d9709ac21d44f384d61f2c6f2843a86131ab427988470611158635387c70cc61b2c46a88db115a158208dc83d023554260c881cc91375424898456191361582a8cc60f0c021a5aa8bc6630e81086e10d843689231a9c248551582da0892a89c5fb0c0a1a5a5f4cc4917d23162a88c06b011d4af695e843ca55719a495553fd8d021a5a183c3f305ba1f2c3549511060e08c411b93fcaa23210441f885d10d20f341169372908f226c423415b8fd600220aac627026a51b2001c15b00060552734c4d71cd1080e36b8202aa1f1934338550d9d4a0a4aa85c3f716ad5426892847f22552ff65ac8c0f08022ff2a83cd6f1aee16e45dd54f3985230cc2dc8b62a97f09cc0b5943304415066a0c94f3242e11f490e53f98f8e52fa77bc0311ded4fa63b793e8a7331cc49cc52df8cb24b7a3fcc5190ff14f2621993f8a61b333c9e4522d80d64c32367c6bf0d660c6a324c6cf0c91469691391a5059e459a8d3d0c523920bdc8b35169a34e48b41679168aa0b004400c809098cf0b5c416886c96e331bc6338b70aa07004c00d80909df301ac77c54e7a2ea433c17b91d2a98f4c4c273527f8aee0f0a932d27f236234f292bc513185d46d6852914f05f242828d6d1ad236a45c2924c47d091248e28dac2cf248146c693f85071aa520260d48809086946ae26290dea2970bdc8e750a585f60bd485282cf217142ce8a582f505f642ca8b7d24923620b3c8bb40c9a35645bc1679234800f07dc0ac8007019145ee8bd91b5059e495a855d0ab213a0b3c86c51bf8152137c0744f1f9e3e49d4932848720f1450613b92eea037406c8a082d3059a46fa9b1d36329dd1b2636494ee972b2e54a635363a6c6539aa80c273025953fe3649372a9fb02140d454fb985e143460e467784d219daa7cc57708e51b269b186c8a297452c17c909ca14b0bec17a90a4a9ef0bd47e5501ba036402c1679086a15f428c16690aea32346447e394f585f23fe28c8cfc905ee40427e4cfc9059e3f6a84bd0a305a2425a8a0d19105a24502a75c18d267146a68d483c2a327188c8c954b7871e46a61cc838ca02746a47fe9013209146a68d4913b05a245aa8d4c2d3059a46a2329c65325d140be329831325d1404e1679012a02340bc1679010a35f1b7c3825015a35e41547ff82cf202946be8d7917505a244f28d7c2cd05a646ba324c649237b18a4338519da34a459c1669042a27f0f0c1af90f6a03344fc80c518da42a410c2469226a2bb) (ReplayFast.packedGroup 6 0x176c25980970bba351c9538ca50bb2357c02281250a5e4a8c27e81050212043456d84790a2a18143268d350b8e4ddc68082f30cfa3b7a297c5db14be17746a385d91abe29843d686b30d6e359c29785130b52171c69a44b38b0215d404b84b30b8217642ed876f0b9a34ca3b7c5db0bb217746a285130a2a35846e58ad8896715d42ec85db0ede12cc69985130a2a3584a1f8ad88edf025c3b78cbd1b751dbe04b93770aea01143cd85dd0466176c6a58cfb1a1e4b141fb8d4c8dab13f4951856508da093c2d884d58ede1dcc30c44b78d664a8a04bc097024a367a04bc5dd0bb61b5426a84a7008a025c3d484b71a96351c2c18b3911ca122c26b8f58896f176c2ee8d470b0e060459c8acf010212da3d4c5db0bba135425386d51a8e011445f85810bb61774687879b0466352c6a6877d25891b562ba86d509aa129c2ee85771aa91b5626a8575008a129c2ee8579167616562ca8c1c89ab025c259857509a919ae7bb847d1ebd13562ec84d5012e12cc02285790b3b2d242ec8d711852165604288e489ef041428144d5812e15dc25944b78126373a259c0450bb2176c6af84b31ac250fc3e88ad90bd609d45a184b70b02358a25bc08111c912ce2ed85d91abe34642ee8d45008a1e6c11984b31ac6160c28c8b4315b24b144728d6500f210344808bb4896717642ed8d5f0302146456c40978bb2176c04b84b3096e17346af44b78bba176c2e184a71a8d12ce04b85dd0bb2176c25984b70b8234cc6a285130a2a35847b48ad8896f17742ed8d351a8e144c28a8d671ed22b6a259c0970bb2176c2598d350b8234ca259c097089a04942ee85d70bb612cc2cd859d09aa17046a38a5f09f213dc28a8adb096e19ac2ca85131acd16562ed8a5f024a175c2ca95291099165602285890a923d7c78e85948cd7193495c825f04e61624a9492a88b2b122c36b8dd4896f01143d485950a9237ac25b8d888b2b175c32686551b261ef226ac605095e11ca259c0970bb2176c28a8ad90d06176c2ec85dd1a8a357c022812525c212e48a0801f291637ac66c86070c9a14d42ca8f5e812f011409285d90bae1a0c04b86d51afe135425984b9001e02b422e8f5f1b1219ac281889d0bd234ec28a8ae104de1752335c5d90bae1e943d686b31bca15ec69d85131add135626a86d5008a3d7c04b81250bba176433585751a9e35bc28c8ae1020a2db2335c6d509aa025c341844d0aea01147af81250bba17645358d4f1b2a1acc6c0864d0cd615e44524d818ce61d7c7824d7f8daa025c3418045024a093c05884b9097613547af8b6d0d66140c2368d7d8aee19ca5b6d50f16da140a36ac537012e1a0c6bf86d5016212ec127824d024a2304281846d1af935fe04b85e90bb2091c2ee8d4f048a14dc460850308da1a0c0928d7d8a9a15dc339859491cb1e6c119823d0f224ac2460c7b309ee15ca36ac5370da922762b684f904bd1b5645f80970d06136c2ec92e1097202b436a8e15099a15d469d46d58c4637743ef88790daa1334444c03908a91b562eb8d7f04be15b423e8e048b2b011445f8fad1cb637743ef8879258612f426692e11c3d025e2ba80968a37122c6ea44b7891635f204bc097117e049434188c10b8e16742cd844d0bba175c2a685790aee172425b8ddd114222742ca86c1111223946c08d8d1496146c6ca86d49b1b36042eb84cd1bc64b042b58d951ed25352472c8890d06230445f81250b8e025c2bc8577096e37743ef88790b2a172496184cd08fa122c9ab8f691c0a23946de4889917e12dc6ee87df10f217242a68097008a1a0c46085c70bae364c72d92c3099a11f42458e1f1eee37542b68e248b2b049434a44b78b9215dc2bc8097118216742cd85950d0601140928fad111212dc33694670c9a229225bc44d111236342eb84b70dab044c36a48898ad611f47b746d58d6637c445244b79b1a1b544444097824a011434188c10b8e166c22685d7096e4b9c04b8021099a387c6bf8db69183171c2cd8683089a011409285dd0bae15d42a48f5f1b12230452a80971b2a4b048d84df18ada13e492548c18b3615d42a48d89008a3d7c341844d024a175c4608a4b1b6f1a549608d958c961ca430c48c18d06049428a86950b3615d42a48d89008a3d7c2bb85790d06113409286b311121e8c9ab88a5aa424c5a444c6b30bae3cec3de87290ad618647b48930812f17742ba8d2e808b025c45288bf0bb2176c44484df0912120c2478f411b6e112c020806b008a3d4c2b28e650dc6182c32892a3020a028c04680290b0614c46af4045891e36dc24180451e81222645280971112139c25e88bf091237fc7a381ad11161f7c6ee85371ea5222624488bf114a025c6ff84831e822224451c48f1b6d222626d8f591b1212f42ec88891ea6377445188c10b7e07dc766488980d617642eb85db0aca39943718607094e13e46af85350286160c0088d94812f229425e84e309c2135c45f85d90aa214e404b88a31bba38547d38f831ca206b40fb888b093f230c2df40978bba17642ed88891c8e382424f80a1012e37c49e28d91254e4ddc6a785751a89391e46088890bb206b47c2952f1c8d39de34186189c7f0dc414e467d85ba3212252c6d10f7902862ee85d9014219f42524dcb8d6614026cbc1cb1d2d22962448483024a123c6cb8f411b6e22fc0228f530a86)) (q (ReplayFast.packedGroup 6 0x1b5c34c86e91d3a154427346eb8c4a3bcc8d746e9814e08642718fc31f2e3d6c2458dd08cfb1974067867d1c351b567e18dd08d8b3cdc17d8e1b0d0a18dc004867d917a19ae7108f5a8c6f18a436b86968b5b04d409985ac8347002416982cf1e3237440ad81a31f7a16c431b835d0cd21bd231bce57019e38e470d45b18dc21b7c2d6cef51d1a3ea22cac7c5087221b49b6886a8a3718cc96e41e383c6052a259d2df021e45e213ac1df04e21714112423d980a1f246098581182d049638787090c31011613a8125008a1bec3cd85dd046608f43c885db0aea160c2a785811a962ce495680791146146c257c64d08e50bce0f3867c84eb0bcc3b785db0bba04946a380450df61e6c119823d0f2209d42b2856b0a9615e42bb8b3b1aaa12bc28d8079255912be2ee85d91a9e295c52a85d70c9a135433685ad04a24b02179c1250bba176c6a38579024a177402286fb0f3608cc11e879116760bcc31b8d5485e704942ee85db0aee351a13ac54f008908e64808780824b165409280450472152c6614239808a04943a7866b0b2a12cc3d287a10f461e6c119823d0f22176c2d88d351496293437d853b0af23cac13a823905e612bc23687150c3116c602281250e9e19ac2ca84b30f4a1e8437d879704661e4429d854b04ea50dc2d68f21089a12bc1278631172a1b14426861914e628dc53b89870b7616c2362c66b172a176c5db88a51ad519ae2ca8dd7024a1f4402285c111ca32f22cac5950daa19ac09280450df61e5c2ec8233047a1e446b986c51a3d1b5602286fb0f361e4439e46c58f4223a447588f510a22384439878128260fbc20683f7199a2ee4681928328e60c947998ce88cd71654092879d0bb208cc2ed87d10aea34646b0866326c5165609285950bb2176c6af87cf1ac516562ba8125008a17643a78d708967049402286fb0dde12cc2ca87cf0aea1e6c2ec82330f22176c6b28d191ac632642ec85db07de10341fb8bb5250633fa2d8c78327a253222cac4b30bb2049402285db1abe1e6c3c8874f1ae235cc68f85791692231c3868ccc8967011437681250f4a1e8413a84a7113a50dc79084b289f71b643bf44b38bfe1b54022870d0bb612cc6b58d35176e332c2dd8413083a3cd2259c0450e121c3437d879b046608f43c885790a9e0bcc20e8b951e4e132c79a42f397522cd466093f11a7d09d627e85b1254508e61798502824b227411c8275008a1e6c2ec8791024a29ac25984fb08da16543d444fb8bb209d40928239008a1bec3cd8233047a1e4427d87090af235c45a486378a9e228c95644fb84ea08e409285d909f612cc5358a6d008a1adc2818255020a2b8428a8d3b09521864396942089f7011431b862b0cd512ce13a85d9024a29ac5368239008a1dbc27d84b309fa1bb435b44fb84ea04942ec8239008a1e6c3c884fb0b2b1c343848579199a35cc6b88b49118e347a27dc275024a1dbc2ec8a6b14da1adc09282750bb208e42368a6b14da0114951810515c2145428c8d3b1ade18c42ca4125847213ec295812489f708e413a84a70d8a093c27d8cd3117d1b1625384af0472011442686c50dd61ba4460c6030d391ba63d480448d8b08e42eb852b0b5a093412888c10f7a15ac281423984ea176c6b5823904ea176c36286e91acd2396257877f8c621a52374c5d90bb6357c37484a70a2634d2374c5d90bb6357c3bf80448d8b08e413a85db14be29842ec8d5f008a18c43628bb727d2077c47289030dd2181402289058c621a72481c5d90bb6357c123826f25222b6c28a8d3491cb135430c84af0b5d1ba67d8930c8d8b08e413a85db0d8a1ba4452d49b0bb617646af80451e6a16ec69a84a70eff14ec09246e98bb6011413a85d91abe1acc0f686e90c6208e452f8a6126ee4de425785430c3108e613a85db0bb2357c2e48d6b176e08e4362c415190908e602282750bb617646af85c90d8a2edc2e38d351ad616cc37d879704721e443c189051022510456d810511c91ba62ed8bb71ad617646af85d70e1a1ba4a958ccb25a6104c20e8d868d8b09d42ed85d91abe171c69a8d6b008a16cc37d87970f22359c28b877f15b6240c08288d7114a30843628d690e1e4b72362c79d0f221994362427584ea22762a5804484eb15d42f5827526c2011437d879b0bb208cc11e87910bb6227456c8b430b0202049568d62913b17ac13a9361008a1bec3cd8233047a1e442ed8dd7113a145459980810b024ab469c489d808a1bec3cd8233047a1e442ed8ac1150e160429d8add286e2adc44e4ab183d21ddc1f44901920e21cc21d48e58d664a8c31884db1b3d228e24584851e81146e451851b1ebd22fe082825b04aa175c3de88e5089611b402288bf0c621352472c5730b4213f245fca4b0a2a24c2451c48911452296951876f0d66518a44ed2ad091e4b2a426c6bb08da140a335c66b0912120c7a047a9889a18c473b476f8c62011236ac7d125b919f60f180288b63093c27c85b08b3b09bc97745958d221862297c683097112ce27e84ff0f660bce12a8572824b16a42d587ad1561025e0f493b4808b12cc02285d905e6025c2bc85770b39025e25982f3008a177404b85790aee2cec2ca8d54812f049404b84b305e614bc95184fd049e041422585650daa16ac49885c70a2a292a297c125012e0bcc3d686b30a5616a42e3946285e7) (ReplayFast.packedGroup 6 0x140618892e884630f4c1a3411f84ee02a428087bb0d764eb208cc1190462047a33cc7c710da508c437466f8f8a074c2dc8e7a866b1cac1d783b1066a0f12335c7c326b918f616282c30c0a3fa22d8c3ff0ece0b742d8823704760f34a1383968c770bac055949c8b630ffc16e8767060a210c420885510ba4a5c1cb45ad85524aaa2abc95512a600a20d3c1a704d2315a2a2d2352466120c9184529a782097a233c6111181111e22390bf218a12fc8614447888e48542619212888f1334a41444380ba139a1c1c28b21ea47cc1a8912885c7187c8c942b7892e27f2159c6050bfa19ba155c60b0c0619ba14cc60f0c021a5214ac28711b50a4e39383ac84b74ffc11041ef80a618ec22e41a38e0e0ada0a9c2cf1d59027e0a98e75086207bc0d1825b013e4adc01b82ab1c7a0a54774947506ba0a4c62342958aaa10c41a882950532311a155c1531cea027c01b92b70346096c0f78555085e10c48668ee9052a0a6462383531ec63c0c1718bc8853309f4194832705520acc4de950c852b10c42198c3b064e30f204fc1a304b607bc0a9842f1bfa027c15a946f1dd23b2c1e494771e49068e0a9838303460ad212dc1ef02a6111c77482951bfa0ad4a37825b1d950a561a481531cea10cc01b82950532516ca4b4295888e3ba415581331c7a0a542238ee903de096e1e4825b1e490aae40e81531cea00dc95b8431088627042198c3d0aaa09f43ea82ab1791110e2238ee903de054c73a855508660ca478184431e4a0dcc1ba8e3d056a3d8c01d92b711b2207423389b905522652233c55504fa10cc3ea82b3055a2f12221c44303dd111e2238e3d06c63c0a223c43106920a4c5e481531cea155421984468527054c73a855508660a4c223c2cf06361b5c7ae4293886210bca468f51088e054c73a8555013e00dc95b813504fa10cc149881d0faa0acc5e241ef82a639d42aa827d085e10c421981ef08ce38f415a803b256e0e0c61f89c705520acc2948349052620743ea8133026a3ba4a468f508a53054c23382b5070638f473a842f18920d44473446783de15542178433034630fc1548bca834710bc0d183831e4a37f410c825b083107be0a9842f0862316c1c1809f056a07bc774438382a639d405b94791d5107be218842f18b6068c79281ef04b70dcc78141ef886210bc62d81a31e4a054c73a8cab06a63c0c2f78f628347054c73a82f50529054e781932903463ba41c18e3d03de0dc47928153049209446fe822103ea096c221c3c9052b51e4765425b8aaa10bc2188b5705522e2a0f7c4330632244414e80ea8347370c78141539e06054c6e18ee882a7054c2aa842f04b6092421981a303de2f8a0d1c2951e06155412d824908660c9c18c81a31eba0b445f28bdf178a0dc41f98f24852b155412d8249086210cc5f081ef85a20c647ae81a3a5b654720a9cd9b1b6904ee217843106c60cfa065c75326d102ee134826b1511018e1f08e9e80c31ab444b405f8aae3d6c02f93051d1d017e09d866b0bca032c6e88e1b006e02ec02f81a318da3dcc0a98f971f0e177c2f284eb1905017e2948f5b00be054c7c3405f8a523d6c02f86250a9e3ef202fce1b019637442948f5b01f63dcc030854f00be3ef2030c5511cad017e2d880bb006e0a5441088d310461ffc40e889f1066026c221827b1b1e177c2eb85e50b5a0d743f08ca328da056438286f500c6018402f8f3704c207bc40a824110ba215ca0f82e11dea3e9474692fd1f523b6c29383d108ce33f2294ce1b006e02ec3138295104621ec1bd8f870a8a1152065c0cb1f0e18f40a98f5a819714a47de86251c3600dc05d80cb03460b3475e864f0cf218f47ad46798c5a0dfe36b86708197026c222837f006e02ec13d82950c7a20744118f5b0faa1fb42d68e57019e18b433c80cb097a08aa294c52906ff178c2f2805900b60dfa294ce1b0a5215147c384c31f2d151625e881a8a53386c33e8f871d3a3b6c04c863d1eb615147d484470a5119f670d8445013618f47ad85298cfa16b4294467d806e02ec13d87db0fd2032c33cc1151f2d02ee05d866b8aae3d6a31ec5e30bca12342408009095e3dca2abc5e51f2e22f423e848b00123dcc6368dd08a53155c72b40bb8a9e02ec76d82f70276386a198c041024e514209dcf970cd6178c2f2847d09163dcc3718dd081773ef42d886251d3a3e1c362867d0b5a00ec1ae80bb1c36026c34283311eb60dec43b887d1092209409d829711fa3af431b82cf00110cc6342835d007616b474e8f87088a16c4312827b04b2178c3da85e50662207414b85291d7a4cfc47e830b195a3dcc1e8813b002e213c16187e1075a016c2f88dd08a530b3c00482031e310cc674e8f87088a21243ea813b11fa3af403180590e0104ee1e383d106623bd205dcfbd0cfa0d742d686c51d3a3e1c22285b10c4a029c33c8ef50276212405d83310c7a1ba41e385291d7904ee053835d007618943fd881d052e1bb436a813b1d791bb6312835d0076207414b87fb0cf2029c12c87b50c0a17f436a8ebd06164e841628dd1075a0b4c004875f266d1b5601d85ad059a37449638fc28cf3029c1ae803b1d3a3e1c22285b10c4a09ec74683d11f520bc417586790c0a0c2c75e86e911961fec40e92bf052e07b416686d48dd3178c2f2864708e63dca33ec6c51cae1a1433e80090c52))) (q (q (ReplayFast.packedGroup 6 0x113422785d31202156452b86fb09ce118c06e893312c2007400a844d089e0234040850f20de163483c44638c261804307860913aa242c0ff42998d820a62216c44b089e1c6c38e8890853310fc071898902f229c43548a7914ea1f0421684490896113c33182990ba6228c2ac858914da1bec1df85d90eca163c38e8a10887f1ce4071843f2a31114e20b8cc8887f112c2268901087e118c48e892b0b8a173c3528575125e24a4229892c88c71f44480844b089a521ca1f937d12fa25e42e085750a0e261492f897e887f24043098027003a1804011860f0c120054225844d087e24f44ab85750b8a173c352895912be155c229c461092e16d4930443f8226240400e843f08920054225844d089e02342ba880f11fa25f4528891711b217140bc8081148e294c2da9073210241a47f9905d09361264290851f08c6119401e84531031203e22580810a1e203c2309064901f15d4226897f0b8a173c3528a5d1492125c2da90728e73038c00e8449002a112c226844f12d229f44c885c502f2173c53785590df615d4534873914f62404a4386a514b624e40468a4f08c2020424b90628e731c6c225844d0f8e198c39c88f311e222c446b93e514b614144f9943d298224e2071c0e314f2203c4868a4e901f17344a988d92a31038e486895112c229d452688d11266038c4f6826314ae03f4356880e81c7234449987c108961134227850501c6295c2068f9d0bba21a443588e1062e29c435488db14da025c2e385a9144a333c3d5944b049a15cc38d8a6091b716e499648d191b6240c40786a914e2240452b86ad13da038c20680812309203e3e0826111b610b4225844d089e203c53685c7199e16a40e7824d0f561d8c2b98a8d14c1203e3e0826111b610b4225844f0bb21d940e9824124fa2344508871b101d240e07a80f3120525460f68023002a254407480e10b9a254ea1f951892a318043078449089a1a742e684e689d3112c2278185030613a2493c71b0e3a270a48ac4490896049c755466f881a19ba486c60f097a180434e442d884e10b407189ec8d531a9c354890394ae14144f648fd8b9e25f2473c5cf1319233e3e2843691971d943e287829183139407448b984a61ef244ec62727290dee443887706f522660ee83e4902f189c1bd480d84f600dc04d93e68fc70d0c1c882b88f3f1804307869c8c8f26a423089a48a17191c55a44e994320efc534426388961134a6041ff948a28ec0ff8977113a07fc4bb85cf03fe25dc46e829883ff226407189e1085a07fc2748a4111ce1f042858a3b04c61e7c484885d2856272a3cfc5d90bba28cc6eb8a2c84c728ec131826112a21e7c2be8a2e8f3f098c117879f09d229043e0850b01c62784216889911ce113c2268a1d012e28cc2ec88cf115a4f72131c899089e113450e80971466074c2748a410f82239c07189e1085a142c2ec890d1476098c40b87e3145e061446547e38896113c1df857d1416060c4a8479f889e113450e8097146616e40e9889909d229043e088e701c6278421681ff0a161764468888527221e7c42288cd101a12f42258a2d120228fca608927271e1f8c9794899889a113c3b388c08a17038c4f0844b089a1a8435684fd145913a62c08a3a84c7038c4f0844b089a03cc07e88fd124d07fe14c8a3b120228b427481ff124e1704a1f41ff889e113414c8901145a13a404b8a1d01c6278407e8a290b76098c061850b03fd13a65198a290b76038c4f084e9092e245445c889929723ee2480c44b089a229247ed4c11459038ea8c831701c5134e2698a788e0b172445147018e0a1c02475c3a10591239684b82d3215d236e225844f03060614448ca11101f0efc53047f99f9e53dc7e344d3931216e453640e38a0a28b446d80e3143a28a4227844d012e28cc24b89270a16239426990de81c7038c52244d38046005407240e389a628ec4938505145a236c514850b0ff2008c00a88dd12ee038c06185bb21c9134e51d892711b628a452284d304c6173c4bb44d38b661414516850b01ea134c4bb80c303ff203c0ff44d38b661414516850b0b8a28cc24b8fb71172224426941ff818607fa473c44b089e1c7438d8a0b077e28ba269c4d311cb03144e548db8ff228ec2e688d98d4a008c2248015089a038427345c58b8a228a3fcc9a30a0a28b451f86a7124e03d452287c314761fe413388cb8b062542282c6bf0a09230650e8765012e28ca282c44b089a043c28248bf889611343598504914b1acc27e48a383be333a44ec6a52a31225e136816b04490a4e1998292840308041c7487b84da503a437c26d2891215e008800f041a07aa426c84d06b21c02426c84d21fa0d3c877484d869a0d6c8af484189b64a8a419c40127b5108621083db260520563f483ae90270ccc1e247e98caa1cc46f547db87ee4d723eac6550e4a37aa3ddc5a10ab10e0e87a83828cff19fc34087bc8f3717f4a3f46c38e3e061436193b087831c9439883c08f2f137ca3e477f8c46187c917476f820a12da38ac7151532021453f47158106020457c470f8e6243da1c1c38322fd1c2631792f48e0f1a2c2cd84b88d1f02cc34782ee8e0b0d4c1ac835d22091c06380835106ae47b2380d1230696443a37ad4910abd1bb638d951683ff074420081fe8dd316e440946d58c0e17fc33946c58bc64fca33ed3ed068d) (ReplayFast.packedGroup 6 0x274c4ed878703da3d8414a830305120a0c4e489c50f8a3e743b3887110d221ac408885b11c23e9439c8319287e16cc99e8783029a0d5437d838d13751e1e4ed8289050e0f940ee896b0f0e10344e4478785120a1c1f281dd04c627244e8896b0eb716e43a7c26508b5170e1448285050e0f9c1f287ab27c5155e4b980c112450a562ab82951355155e2ab8739062e170c36b873d0036004c14282831c5240622e1c5570e720c5c14a89310aae170c14a850f14a91cf6141828523491ce630186110d2d1ae60bc8222852b155c23386b902060a543d2937c8e0b09aca7746e985120a14143824d049e2352360c9c914860ffc50d46b98aae119c1918285050e1ad43e88315048e4dea354c283050a18264728fc91f8d170e08786bf0529155e23389eb0aae180c30886a50d2d163e2dc845a8aaf25b44f88557083e098c4f489df0c1216e422d89df04d2163c4a245578042004c35485c301c2155ca7845c393be1aa44b682650c1226dc2e189210182432c35c89f10f8a1ba44f489eb0a1e375c4f246b9936e1aa44b686090b86248406090cb0a2a278a2e1c6a912da18244db82830c0618442ab89e30d32031c36b909b0c8e26622abc9eb13be1aa44b682650c12180c308855713e21a5c22d943f0b8627a2354c6030c221a5c23386a513d51a560ef84428c8f0a1430990a9059e433a309c285050e0bdc8cb82cf23a5183e8a590ca8c1326dc4ef840b13e118061448283248e45cc1a991ea8b8b0a24141859582e60e2a2c7c58313d5098e0f482628aaf16cc0c089ef0b0615d44a2867713cd148635c83148a3f1f24a8f4169802a09cc0b493cd286a034c096450584e24d6a27ac1dd083608a2274c7890f161e1a269c461112a22ac27a879920cd126e00a818901b24ffa24cc565056111963d7940e88c70fa41f2868d1cbd113ea92875b28751136185831a88971d143a787bc88930ac43f493a2887f1c8c32d4383808e023a14cd0cb247e07dc88f426385120a1c3bb83ec8437043c0828318804f06743989316804718a434a401d803a41342439234803b120423f9054802b009c0d08015003a0244300860900461b043388298804f009c21f846283ff0b2480c40978706533c75c402384c6086c04b801d004600540ff844d08963da418b8449142227b415489ed004e112c2278a5726b2210c4028855285a29842bf87250ae625840bf826903511126013801d002a161c048844884c7098c013858714e1098e23289350046284c04b802712c6060c0ff826914e206a42bd82631006298c52c88ab20d5119604b8015003a044c226c08f0893009c224844b1d561d7c232421b812e008c4d8899f089a247c10d850f1202269210dc4990436250224cc1832716099c40387f5023a244c07688bf134911362258f69134a009c00e8449002a086c0488eab0ebe113210dc0270b0e26ba04bc0270b0a008c04b8499043613a400e860905920c5c24d850508963da4269449b8892112c8d184812341126604b80270ebe00740118609059211242258eaf09323da418b849b0a0a26944cf899b00c215dc4d44505810a251c154894a89a7009c2bb8646893746dc7538487236512664b180851361025e24c85211281008e0138023087e1d7c04b4499810a020448f4023887e008c10dc9b112c6007430084490c12005422580910ce2021424c903c804710fc01180270936086c9a08505264a112c22783bf09a6147c04285218106246224dd3250896113c1df86130c02183c3048255117e134c29089591232255c041849a8a43021428fc4490896119681e8465207d134e992844b1282247c32384d2804710fc011844b1ed2007400a8943139e265c4e68091010a126a011c0270e4e1f34225844f077e10fc01186d70ec113a6224844b2422122c90c4023802a0074048934308963da401380230c1e11243a9831705de4d04809864715f624548e382f721811136225844d207e4104275904289a7020481f449b88c240fa24cd03f08fe4122232c47d2085118e2c08960887f1614013421b8e4e0eba0bec71d0e79053e116928e81c709a4a774097803a112400a844b029d009e04b89dd01c6025c5028a7d087e25a427486130c021c5c224844f03fe1f240138269080626445d7814d0ab2173c53c414f81223aaa04bc6130c02038c38b809703fe11940a786a3129209a4a18886d100a27ec0be896f0aea17e44fb417d8892113c2e785590aea053424c89f6829f038c04b81ff0f8a118c30086130e2e086c4b2941510da2014013849b14e9009e0138449002a113c0f6814f02fa3b1224dc449089e239c2ac8575029a299c24cc1851c61086e3e284990936086c94a449b8c26180430786090896113c38d871d12b20efc4a5449984d21652232c7c50c2618043078609137e250c4eb8927118d025e071809708c707fc203840b137d025e04b81fe885b0774a69409781c6184c30087170b06005494d8027089a113c21680970e0a0d1420e89fb2502118c2e3890d1499118e224844f03861562216c6130c02038c38b8449089e10b42d984d302da1562216ca7513f629b421686ff119643ec94a40e381c610fe30086090ce61124225843f03963aaa21fc4490896506214cc44908963aaa071c0e3087e262414c870514d90a663cf843f12c229d40718989053229c40bc8a790892)) (q (ReplayFast.packedGroup 6 0x1d6c4e441d3829e074c20f40e99dc24032012c289050a0ecc999401b8f3e0a54181814f08ca0c6c0e981f3076e0dd41b9801b0c2a009420f80e904c615e429a41f3852a119400d83b7076613a40f982a90ea6072c2c741f3829e11941db84e906ea0dcc00d81a103960a541448283050a163c354908d05ba0bdc89c90ed03e64512232c29505060a1423282a922761e7c14182850b86049c27490128b8713a4463446580360a241429333076e170c2328753829e0fbc14a82dd140e285c20b826312e2283c3ad8a088b87006c144828526660edc0a782950ea60b7417b8a07142e105c13185c28ea70a141439195050e0b3c27491ca8ce715e4399401b89d2006a2e1ca0912e219bc507446585060a1c8a343b7852a0c0c18c8295060611940e9831a80370a54181801b00260c6c18c81d308ca0edc048858f850a0a1c1418587a26e40447fc44658846053a1dbc2950606053c18c831b03a6107c0a784650b0e0dcc96c83b70c2a0094131853501d30a5418183190636074c010801301d2230427185588b0f006c009858705ee0244354458788ca0a5416e830306320c6c0e983b705060a14a8186d10db2341c0c4858f0ce6098c233858709c24d8480d85c314ed161e1428289050e0fb43d583b10506119c13182950036182c2c38a43146225d42dc8a0920360aa4420914308f61802339c41f029d161e0a783ef05120a1414383ed0f560ec41e187350b0e0214301458f829e0fbc4a6893b129e098c13289670b1e2572301c2691011161e0c1818514ca0ed4506446580360a0c142801308c90ede142801b0506004c1db84658122404a1dbc28505120c1e387927e85ff1c3c1e141d385fe540c17f81270c06161c0e98307051a0edc23288c6876f0ee44fc43078c060bfc0e98307076e072c232c2ff0246180c137814f0ce61d4c20d846510891d4e144828302d61d4c1c54673836a0bfa1dbc289076e22e43398123036a232a45cc14f03660ee420d88450f5e048c43d46738506182c241857f1bd64592301c2ff03a60a5414482830c060a14305867311724ccc0938123036a231c4658669142a0aa489d48cb852a0a0c1428287001245448a1887b05ba0aa450348c7850a0a1c45f82f7232a0b3c8e548bfa14e0b3c86348b983960bfa458c6d10db2228e12888b88aaf0a2414283bd0aae211244ad4870b110bfe137860b09d20bfc0c4812d25de4f4c2338eab09c2154411148918816233a420c105108121361f7884c8ddb1f1c376486181ea2b7a422cf4b029d0a4e1da82928463051411842e38c4e0b8a28dc4d70a35210e27290589073029c8ab413b827a04ea40cc0451c9920460228f4c900f01146e247db808a3e6a3c2c0451f291e0e0228eb28eab0114787474f808a3b5a39ec0451d091c5e0228e0e8d8301147bf466b808a3e4a323c0451f41184e0228f6a8c23005418182952689001e01a80068c033d5c763427f84fe20e22fbc42b1fc503363e480cc8aaf1eac1d84307860e13a63088636860f0a1414190190e7a006c00985f685ff037423342438eaa1c5a0e9ca0113a5074608292a283570a241428183030a267438789a6829f0a541818319029e16cc0d5943f0e7106ae1218783052a28dc51182dd0e7220640d5814f0b86119c12186c10f060a543e2843710d220fc42d8e3326d6287ca15897a83571b043c182950506180c308828703560b748a484670d2e1a943cf80dd216218dc30989aa8357119c12186030c22074434b414f848606ac0a786030c221a5c23381d18d4a288a0d5c6c10f060a54308828705ba474423384e1239a473c31b848923a5053e12186c110321e0c14a81ab12ea25cc16e87670f8a1f6c0a793d48357074c12186c110321e0c14a81ab14360b740e8942b10c6218442d8811108a23ec9c7866b124a28f4183874e83571e0c14a88191f3a21a441f886b1076216ca1582ff11c221c440885570d82206427486fb04861e0c14191730c020bdc0d589f48aaf074c2e38466860f0414948846685ff074c12186c10f060a5430186111c66287c17f869708ce4dac2ab41d38f062064360824303a60a544ba898312e61d9416e93a503ae0c1c431886110b6262c442884510d216447198807092a1dbc4bd41d384861b0440c8783052a074c5188a210f8a52120e9c2430d8220643c182950eca074c3238a1b05ba50ac431886110b62044442884511f64e3c2c8866b124a125451e876f0e9f38cc51546478d821d3c40c45c38c8e261a121c5c310321f14144828707ca090c1f387a10ec6077413186c110861e144838873119d210e3e285b30bd610dc43588e1130e1e14323c5b914d5170e2e18a090c8e0a2414383e503ba53c412183e70f4213942f58a368c8f1b043c1829505061844142863713420aa4323913c8d8320643c18289050e102c20a86c1113225d240cc78305120a1c521881907e610245138899131d20663c182950506184414389b510320aa450b85c3144e0b748a482cf0c6e474a40cc9b5103224dc3c182830c220a14143913d232e0bdc85481270c6e405240cc29506063b8a407cea51ded201e3e286cb1f3a246a0d5c289050606ac274814d28491fd60228f2c8fd31f449be479f852a0c0c18c478b83be17249c3478989ee110a3c1c9d30f060a54181896b06320a54181948706351e1e13695148f07) (q (ReplayFast.packedGroup 6 0x227c17242b9824e024a152c2a500060ae40018f06857311f478842a5800e000c78442978bfe1be20a9c64f0ce104de3848f78805f3adc25d40038006056c2d985e10bca00bc2f8806903964a2c76c8442805f000c1538137001200bc2438003054e00bc2418dc6826f000c3af864f2675012e6d084811cf1000e2ef85e30006012c3ab87e6809704dc0258da10006153c3ab8e79293e090209bc003026e528400441378006153c14b80030fd60b3c2ef85e30bc214ec3ab85890342072c0a981371eaa36e42438f431d123d242c68c28826f18843f582cf026e056c25e85e30bca11fc9e182b9091a21dc1a48dbf1b56209c23a86ef00ae00643f142978cba38ec001427f86da0c520dfc1cb0bbe178c3af85888007080c00140078bc617942574003854a001c01d814d00123b04167804b0006249c0ad84bd0b6609643da84e30ab23a341d8893105720a5c7b38eeb1042054c37088d303423b943814007809600244938ec100060a94167827f01ee00240ad84e3117a3d3c794848f0432001c0df8db884ff03dc004813702b612f42ef84e309be13bc3be835905723d2413f836319a909fe1f787af04a63bac1f486e11b063b3c17a83c904fd13be00488bd1ecd0ae69e193bf11390a960258ec10006388473c8131917a0022003c373009209643da8df707620eea001c009124e16cc125825309de000c6f480cf03ee05341118007054a37cc01bc00909063a1a003c0071b42123c74340078bc6179401b8df2800700242d985e30496094c2f282cf0006389c06781f7029a088c0038ddf01f63df401bcb5d08c22d7a003c48f1f45000e00482cf000617d41ae803b1bc20a5ca3688210342234c29c85df0bc652b470b400380120b3c09b815b097a16cc2ef85e30496094c06781f7006e05341ae822310ca0a5c00281330262207441188270ffe1fb432282b90006001c07982670bee2eda277c009124e16cc27782cf0aba3d9c70080cf03ee05341ae855910ca3a34496455d89de0024493815b097a16cc2f185e1278621f4412889d0aba389c067814d1c5e22da2aec35d019e1b92277c5b31d3239e46f480cf029a23dc2ac8e8d1cd910e600f8534809718e40258f7904b21ed421c83b109de0dc425a44ef80963de421c84ee89e3198c3338b6689df094c2d9824b1ef2089400493050f5e094c1f484ef1e5e122479444ef8bbe2e5225ad457077910e62d985e30bc2376c1b082a30ab100f630f803d08a9012e3af804b0e120de498285b30bc617842ac86d50a6a004494e4425a58600f4212404b8c5e056c2d985e10bca0a8c94d800f0096110a193c89d0c4e4efc9e142a5854e399c1688da08483123400441d78c464d3c9e1418b8d0a18da0adc5df1036056c660832707de0a9428e85e11a7617946978c7f0bc634d42eb89331a8205e420b87651a1633e43e281d70a76090459a85851a7e1c6c21c83b319c622440c5886d10e221a445688852896158c277859288733a341c593270a723e2c07d94188483109c2ef85e11a761d942f28d2f0bc634d42eb818504d210e44368871115a2214120855d09e2164a193c5b30496094c7258932854b177c40d815b1982178469d85b30496094c2f2893302f2089411184b5125e0dd46ec8f1482b70d2440d85b3128218c44a18933054a24d47c683490bbe056c1938ce2926b1ebc129824399c20fb20adc63104b21ed41d683b1054e090c0ad43278bbe31fc67c8327126a39b24a1c9330bc2178c6ed85e50e960d242ef881b1a7631fc2d982a5126a3a042c68e8a9283206c2ef85e10bca1d2c4998c130692177c2f0881b1a7631fc2d9828d054a3a042c68e8b1d1a14f449846c3810a1b0a49ec127127701046c2808e9273005c04749378b0a19d2363c6c725ad24d61468c129267206c2ef85e11a8234ec2dc8ba8926322dc7318e2b06a638d245bc8b71dfa0d4474c492f9c421562495c60d0bfe1a6240dc81b125e13042628f4f103624bc26484c1125524be4978f4909963e02497cf811c42133c705405980b2016c017492d82663baa495ce211c211bfe61986ff186124a60068d84924f18743108e988f77166c3dd49259d4639ba491c5551e720b3c739446988d22bbc1fb8af0894b1b6425247118d221a4c232470b8e221c2c23244a1868e0d0c1b584a092430d1c1a1835f0941247e66085b51999247623c8eaa92370d74881491983a6264a483c5cb03be241a48bc6290d2d24560398ef0921b170c111490b918e088a483c26f2695240e8bb835522a92406086802891fb09b4126822111e7034c06c818c8f0f17240ef878691cf4b7c953917891b713643198d9e91b3074c4d048d78f92033438e910891a30294a4947c38f864cb20b4c7b30f4a1d820aec15d02d1233e32893e0824b4b44a094015802a049226ac01509a90bce00a82f284b7005412d4177802a05da465c01525d5231e00a93fe91830054a9448b9802a4eda449c015297d211600a94ea90130054a72415f802a057a35bc0150d6d1d4e00a94328d7b0054a1a46a9802a4e6a30cc0152509185600a86bc8b870054449458f802a4cd2274c0152531063600a818c832f00540cb4029802a00a2232c0150c310ede26d874a84c7172443741f3830a180a0e9c29506060c6400d83b703e60a5418181d3063507ce0a783ef082e098c4b589db13a2) (ReplayFast.packedGroup 6 0x24b62439236924f4a8c48ad1791d55243e152869c921b029407049038c6a0db2475c65711d523fe1538555026e0e94152846491f30b2446384e9009523de2bb82b091a7093c1238224919f1eac3d08760917b4f1c45e9001091e45f245ec4890916403210ac2150416012a45bd1a907892276807840908162da243dc19f009520d691c848d209d2086907835d22211ae635c9242890348dc82884812465013602684e301c907162b68474836707140d9821c903706cc0254817a2e2123c7ff480f8a864ba23fec1b5038e012a3fdc13708c91fb610e80e48fd704a4090804a8fcf09bc0ee82228fc7093c12a814a8fbb1a9c6f647bd8e26108a3dcc4d50df11ed62178337043a00a23d7ce19154d1e9e211932f07151c260a0819e8e07189401d8b228d730d7488f455d826e0d0a172c6d705c90dfe20d86b9083d0b962ae82e502560dfca5a809a8e0314346bb46db8a1a2ec2325ccc50a1a33421bfc62d0db6192c1bf46db8c5a1c0436d86710c0a18da380c251054a18da37cc68b09751bc62d288a28dcb0f8c178415b9e7e056a36ac5a7097519fe633843c85cb1b5c172467d9aae143c57342e5926e024a0acc13503ee00d417287fb02b1197648793771bb5191635e80290a6a035417984ad016918ee25685aa8abb011c2ae80908c7307940f080288c4f2a7c2878c1c8ae315c458f461f816212e22fbc195029517d62048cbe8bcb091c9de45e38862064402545e184de03ea2efc2730206012a2ebc701120643ca2e1cc2f0a1a2a7c27b8c1c8ac70ecca6e453f8a56171ca1b45298c4e4f0a277c611062913ae038806d00951296095804a865f0d54197444b815e012a212c62927f90ede3d9865503a211da001c00312290dbe00188ce8613000c48642d180061292159c00308950a96001867e84bf000c43d425d800614a212cc0031069094e001863a8497000c33e424180063a4a10ec003296107c600186f0837f000ca95418b8006546a0adc00326bd055e001934c8287000c75a413780064fb2098c003280903ee001940e81f3000c0a140f78006170a068c0032791033e0018b868137000c97b409580064c7a03ec00311fd017e00192d480b3000c3de404b8006097a01bc0030de20342004d2a717e1001e001891508ed000e00380370006178c2f2847d09121b8c00481bf1e1100de01b8003037e3c4201bc131000d00c61548308800f18e400180fb1e863d3c2418009037e3c1a001c04b0006017c01885f7009600c46d0848d0012001c2408e7c8063025407b80590136033c1528451088200c413d80370006017c2ef85e3091a12042c480090a9614dc0d080070ac63dc4721813511f205540ab842500fa1ff405e87dc819f016407b80cf091a120400480071c0d026e3af824080b3016431c82a51c81016607b803104f6033c01b800300be17842f283b70c7238047a484450136152c29b8f671eaa189409a80f90012016440740f98006017c2f285e1076e3d242228037000e3d0c02d880d05ee062c76740f78006017c07b85491b7103de0678d99006e097412580f710fa209444e836f05ee369c34286370012399c185812d063103de001805f102e07c46e040cf81ee033c6e340f7819e000c02f854901ee00242468f4e81ef000c02f85491e9e001c2408f6c819f000c02f8549019e002445e80f6819f0254001805f09ca033a07bc48f1b71033e314875f0dae0acc34c409584b2092c6d7821d029a0734001805f0a96033a025c15b009602546d780cf8006017c3d385df0bc61ed42c485490ec23c1c00384811e110256025800300be1534993404b8096260400481370006017c2f085e5076e374c99485490dca02542a58537091a36cc6ef8dcd1b82368c98384ee812b092c12982210bca1784001805f076e002412e86e51e5236e47a481f5025a3d3c08a8a8b15260b4427580f880974b6c3af809506e21ebc129836107d218bc3dc825d04964c6c36b800f05664cc41788315025a0c7201bc03706924c3a01bc00300be153406785f501ee012c3af8036809703dc2fa80cf0006017c2ef85e30b1215240e5804a81ef17d4067861f06ba03dc0df86390bae120429f461f8006017c2a4815b0bea117c067861f037e158a30fc53f001211fc2fac61f0bea001c07d80090bae18e4246853e8c73000c2a4805e8c3f000c02f8e7d000e03ec0048da1091a17de2a48e788beb056c721835d1ef9175e0ad8ddf06ba367229fc15b1ece0d7472044ef8c3e14fa067c34902b63c8c0678f0106b20d6c7388e3726462602067c15b1e46033c738835d043b0a9471b40cf89de0d2410e80cf053e39c2067c15b1e46000c067805e8b1b007c178421d8c6a056c791800300be39c4067c35d1c6e033c10e8df90006017c2ef85e11cd5158e6ef8f6709023df2277c34901290a96001854d00bd056e001854b00bd000e00182a501f6056c78442a580060a946d7415b9e22056c2418008854b056c15280f70012000c2a8848d1e0d0b9e2a98760854b092c12c8079000605340e6815b00120a94246854f1e0d0a960ad80031c89056e0ad84ef0ac5056e2d98253054a1544125815b09c6088c26b8563000e000c7848f0b1bf23c440fb82e68ac70a9429c80031e2915762c2949e89df0a942a8800702b6177c2f085e51c86135c7248e4f0b1a13ac6a742e5910e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24491683ab01791a7e03c83ef03561a7a3f0c5d30a960e2c211469f824e1b640958123000a139c3b7869f00d6174c20f842f12d60f6c0e2469f800a049c27386d90dae174c20f84bf0a174df42c444bf8d261b6436883ab0e221ca44dd43ab8e5a196a05ec7290e2100863498691001e005c00f8021017a51e44e9899b137201644b3896312ae1cb438841ab91b2006c49f81ab0c0509ee218802909d209ec02543a7a342458c167921686d322fc84c423d82fe08f4602915915f909ee46381e1083d02f605a88c703ca107a02bd1c5217e0bdc8b14005aa620c5c94593c5024e01e436b83ef00ae00ac021850b0722150c1b483c50c860d241af870f1bd63da464d8589290e107c1e38601034a02f4522800504f604e609c847d091212fc93141398c4a226c2b3813905c2213c42487ff11be22eca2e80c70cd2439a1b4c0570086142c218812302561b6436883ab06d20b444c189df07aa093420f93010b921a7a1b4c431026e0e9c1b4804a87574a2c02b80430a164e6418b93c507560ea42c487ab049a521c4cc450b862e4a2c9e2950502561b6436886d70786290c220c543203e1dbc34184b90d3a17fc3188441068e08c4217857125a511061c589a50835015e18b928b278a540c093812b00f21b5c1f7809100ae01ac0338f691936290c1c8843114160cd404d873106d20ea41e2864306e61624a43841f078e02f630081a5148a02f413dca470a0e09ec85582f70986475a13dcaff180e07cc60d40bd817a11f424484cd21b902f6300803f088209ec44d8567027204cc427884b0fc220a405e90e70a16436a522c601148a292485582f723320b3c8ed4a499832301460b8afd18221f04a214a478c02226c8f7917b007653b2522c625278621dc42481390ace11f424491f68acf42ec17b91c086d706148c24369a5420f4c1b4836b083e0834a43856694870f0ca0c4a41943e178a51fca1f0ff928f621189df08ce057e4db815e94430864510842294774634519ca33091e122c90b4a3785524432519d03d09124122518c41f084628be19983ec90270ebc40983b0945b062409680070c0a4caa515c2ef015e21fc9454a298a9250fa285d0a1215a0b3c2854a27804e1622511c24d073e288a512c4e9031a0f0a511c3c304e62642510c3691331282e4008a0a943f021c3a98a1d8c72107a50dc48f2005286624184852019285650a82ee942f120c7e94a15815e1ff49454a13a27e0f12508c423083e0d7c4d24a0f88f211cca478a0d89ba1dba505d28b09d2260a345c68b0ef127a64f289e9171e0ffc5d14a09886211944b381372901125e38988ce8063125c0184a0787c6253a502c8e51f9127f674882f71db927ee1ef894e838b000c0e2804a93f31cc40ce83af06c21c3a4fbc47308ea17eca5149f5858a0b0c2fd8eba93e7092c1c549f1a026249404a82c493df0f8c45149ed833a1cc419983b082bf09cc0af933893d70aec01449e987e6102c5cb49e788d22bda4f2c409082a0ff467b45f5882a17d24f1c1bf026e0e324f0c403081e10445d149df8d021a720c1c1830c0527764b383ac93b7259c9d749d78766106a4eac16d02e6108a4e9c0af210527460408aa0939f0dcc6f349cd92ce0ec24e5c5790e6625be0df896e936f108c4db841e939302bc17849c78c52251a4e2c3b10f5626624e1c9bf08451f1e3e387409383036c06a884482df25d41f6415f82de057a468c04911a126fe199841e937b03fc30c414b86be0dcc0a549bb885e01644b9c05f12e5059e0b3802884af1edc21782570ae614f4a46853b071526e69e2895128f203fc025485787b6167c42b49b786be0fb24dac69d19c21a0c05a49b1a22e488c862921f02b248924d7d40d262e139a4d4c4bf21c1269e31889469197034c465499b8d1a266a4d2c77725d922ce15287788c0318044598fab2305268ea0c896b13433c3478d8489013d159e2b385888f3718c43cd8696933f06fc9854957802e255a4cec56b0b11266e1ec82ec93330fb420f499789564a8a4cac54308ed15c62b884f90095264e0018478932313ac161498f84de088a4c6c7ab07aa0ec24c5c96700b126263d583d50759261e1da870b0ec126168b6915306aa43c24c1c3af076226061af83c492ff1ad4181829508661f34460805892fb0ecc9d7497b812a0b224bcc3a100b125de13c83c3073e012a296c5590a5a00a24bac68112e71dc423246c58d8a1cb423245678ace15624b8c63319c125be0f8855892db42547e2848d212125ae1b7847692d3410c91384872431259e397872b08c9259634580588f9f1f3c2f5496380961b140cf49618e8e1d4402c495f8e161a04159495d8e6601624acc68508c9255e00f819e92ab03e42ac42118ade1622098c1310422081c43d4953826e4a324a8c3d7015e36424a7c74d0eba01624a6c74d0e651206240894d209e11f4826494d890a122c918494b8ad601624a4c56b0e6515c60398570928f0a9434b4945a73216224a1d0c5091242fa499c933219525067e590b9091e42da49bc09f1b62123479c45458a8a4924920847f246d24d60cb8f16926347148e584892391245671084df03a22452496c92d20aa24c4828492d925a48e42429240925b24c44964933a47e48ec88f8159247924c6241848f209d24be906903b091e482241ac8c10ec1007600e88352461) (ReplayFast.packedGroup 6 0xf642bb847308721dba265c1390a8603ac0c492ef000e04e44ab44c1930e263420d4467a036133c26590aa878f478417b90e6847b277c4b04193899e130426590d28273048c09585430dae00143e68317274201e423383ef25165414a9893c503261eac3d889df0d02186c31887610702026c025809102fe4ae40158f69193608f407b839b0722261c20d83c7012e06942b181390a0e2c6c3018cb88273180444d8567148e04cc09c45639632180c65b423d809605fca8280790e6a0fbc1dd834906be0dcc0af85690ab615ec2b18601034a226c2b386e1047a19cc34fd0d505ee4762339d45d11be238c44f87ff1d6222ec06390e2847b08f40eb917a8ac75344301948887030f6c20f81df2601064e36b80050f9a0c5c94593c52a62541409586d102ae064c1689471013e0e04220c373056a27f42448ed505ee3a0a1c0d5310dae00143e68317278a1d841c082b5088200920c9c0050e9a1b5c00287d52a6250620afc09b10f503561549358817b388415a4025813e180417b8ed108fa3b52002c1930d261a4405e80d5000a03742118563004a259a002c193017a00140c480d502be1eac9a885638846107c12ec33312f903560c986930d2202f4002825d09be037406a80db09ca1dbc20f943f085e158c339824f07b622c40f083170da21b6400d86c50052062c03b8657058919ce06e841f085e1faa2b1c01b031909760c986930d2202f413980050dae1b440758189025a4bbc18b81011322057c3d5856309c22754a1f898f083e1dc400d825d08c9158e36b8005017a064c0af87ab04e603ac0c48317132204b408092ef0da2158c12ec25d0cb5158e13992ef031203ac291c0071d55057e18b869104e604b4a23818902be0a241f6869e82bf0c5c139812d288e040407f81891a0e4d440af4193817a00140c98523032210c42a182730f560c5c3f0898d13ae4e8a291c0bd0326119c13980050a46158c10488d08ac7001405e84670326148c0c884310fd5148e0c8843104e60624096831705a203fc08089b902be057498e8563073a3d120afc15f0845064e7cc8543017a09cc4a280b71c42064c082876f1ed21acc2918f750db20ad433985a710fe264a339c94900b1064e4a281930f6219cc10486f88ce7150c05e8273000e001436b8e211d55064e7cc8543017a064c33988b08327251471080b703262606a3c896394420ad20c9c9451f32150c05e87eb03261ccc16849458a8602f4139800501d6341c0c492ef062e001c4dc8945000a255e36b8eaa928b09cc096810101fe0624683863311b228f249fc14b0d79234621188d1254923662a4938690132fdc5f38c21183a141c030472fa3be0bdc8c5427b801a155c001425d8af211d205ec27b0fd2001412e827b0d261a4439784e309ae13843688d0703120c5c36c801b12ce02f44c186591a0e26ba397c00504ba09ec36b88090c161cbc23d89831093196475548099012006e00d89aa9013001412e827b0d261a44218896708f611944c1880901ba107c3b882d090131b440c483170db24ba44dd8143083d11ee4048d0684f711eca1f8549000a097436b827b1d551f86974800d0aae13aa13dc849130209ea23dc7e10c66277c12e843105a21cc42c444399422175425c84390ab109ee2a18467062e4b7c9cc88bf11b211ec082876f127e09bc2ce80d301b209ea49fc423083e0ccc4d283a91eea341a46cc431001a06642ab83a90286270a45fd309278a005c23d484b8a8610c480992e9001a005c0388557278a050c211841f131228ba3f0c25d000a1b5c3f083c506be3aac424c543062e10c496f870f08f211cc00681992612155c0a189c48fc30c5c12e80050dae3aac96f894484bb001436b825d0fc250fc27083c314751f8612e87e107860014271818901d6138436c86d10d261a442c4854f0aa2263c211841f07160a241ea86c505a11f861e180050e971b5c51d45fb8b762d8a12ec0050dae0f0c12e943f0a9228ea12ec6d7000a0f0c2a18317058a404c2fd40218042000c12e46f987b6107a2fdc0050dae28ec710863312e208ac2c4854901d606244c7853313be0b446098c330ad625a45b1848f018e16ec7ec4557a49a0622010c8d1031100160958123000a022401081910bc6287c1428289004a155c9994021800a008400d85831355008601080050112287c09385fb085e1a7e9a8841e8bf700140448a1f02461ff2010c467000a54c40448087024e04ac36c86d100421a0c2a1869d0bfe17ec6f587331ed21d2c969841f083605ac2e4890a8bf715e400240218ede001436b8543203e072ca0c400582561b643688317000a0a14a2792df27423da42fd86050cae02544ef81ab004114ce8e590c705ee45aa1d1d1db05ee43620d5d28b2a0a1be436a80f7120e4b4c20f4021862e00149d085fb289e1b6404a89df050a01a41618123024e04ac368802104f6011c02184e710ae012c51183a30fc102f64b38a0913760f1420f8373131d001603c83ef0356001405e84db287e1624299806b0122010c9458005017a136c26b81270db21b442b585650ab21a7c2368443120e14fc20f469f8d261c444dd870d083514ce00280bd09b650fc26b81270dae3da4368928b088616241d584bf0e2214cc20f40bd8d3e20a4a8180bc9053011c73040bd800a1a7c270943f008e1b4436b85390b12)) (q (ReplayFast.packedGroup 6 0x3ac05b8e21013a24dc04fc2f52049008600283bb0786150c00d86d90da2053c2b180210c663884115845d0d3a06241c680110d0a1a041f5824a804300140a786d90a860f0c1dd856300361b4436b8645025204844a785770d861dbc7b48021013d1b0e2398eaa8c8b00140a786d90a860f0c1dd8563062e0b1400d86d10dae06244a785770c8a0d8c0bc93750dae27a41f288bf1d5519160c4902d071a191444e93748c8b40544f483df214a22f230bc8bd05f628122b1c7470ac517561f08145068d16961f9840916fd096e85e916105ee470a04fc7bb1ee900962bc86e28037006ca988089010e009409181270dae0c5c002814f0a8607cc9d0809f0ede407c12d82b38d0a285204fc683013e1ff200dc01b08620c5c94593c52a62009409386d7000a150c9d082b28a671ddca54442d83ce07943bc4057886213a4014804b028a0ec200dc01b024e1b5c18b8005077654c494593c50a66015c498894309120be490442b385660d96091812b193614bc7b48deb257215ac02585a705a10ace3b7901f04b5006e012801b000a049c02183170a864e8436b9531251602449e2806b04b718042a290a51139006e0028127004a07cc18b854327421b6436b814f04b6006c159838f273210b2159c005029e1b5c36c8543024e00940f9825b00360c5c9d082b306ca1c3c216c5890a9650fa159c005024e00940f9825b2a0a4a2ca98812302560e341cd839d0666012c16881eb0b4a167c2ac425b862e4a2c9e295052a623e642a186d7000a0acc3b7901f1486150c0028127004a07cc368814f04b60014093802503e6150c368814f085a1c2c3408960885b00147cc9505024e00940f9812302561b441c68347129e0f842bb815e870b16042ea42b3829e1ea4297838f12420e3212dc95f071d07ce217947913d206ae7398dfb05ee3b2204fc2f30c3d0096093812b000a053c04f81ab004a049c095800529a64a2c1e29531062e150c9d086d90da209340ee8e9f03be0ea4297876f203e07ca0d5c179035507ce36b8a42835700140a7812711264a2ca828f990a860094095902d0452505c0ef81ab0a5e1dbc80f9487144d06ae1e1834707090096093812b000a00940a7809f810e02240e0825a804b3e64093812b0db21b440029505013e0094218872702ae0a94216843104821de493681df26320882012c09f000a0c5c2a1812725164f14a988f990db21b4436b814f077606ac31887a9004a1a720d5c7610faa18042a282f5078e0bec85b84832169027e2a186d90dae00140a781ab000a150c093928b2a623e64368814f013e1ea438580258ede1a0480f80250565027e00281272a0a3e64095817903e5009618b93c50dae027c0128e0308fa38320f9c38d282e0d1a0d5c43100371c9c1528986800b006c2c280048273270406acd072671006e36b8005027206ac00d943f04ee15ec26d84e109ca04b43b7810108ea3aaa00dc6d7003606ac06a8285202626aa06ac01b035604e43498691000a1f3436b88350f621ef200dc0050b02006c00286d7027206ac3e683170eae1d3436886930aee1ec4211841f0dba2bd41a483b5085e4b4c4dd894f0ec6266c1ed887b01aa07cc5958cdf1a22346c60484610d8507ce09c81ab0dae00143e683170da21d5c2bb87b10dba2bd42118349076a1d3420f92d30d2626ec217894f0ec6266c1ed887b01aa1dbc7b484d708be156428e8cdf1942346c604812f8552185a06ac7b1062e0fbc21a871f10da21c443588ad110a238409780d503e60214a7941f3830607ca097c6070dae0c5c1f7876f1ed211bc24a84d709be117c96f80550ab2191409788df0f8a1e0481288bd05ee18944b688d110ca4e4c61448dfa04a22f417b88d1184e4ecc5fd48d1810a3f2243dc7b115ea0fbc2d984db09c2139429b884100aa341c0a586bd01aa2cac493865b08be337c68d86c31811035621a93d510d230cc6ab8cef195220fc06a47b181ba09bc0758d07031204b40a189bc8e3f39549ea8b4c8bdf06244c741ab82721a4c34880050f9a1b5c0d59503251620d438985b0878f0e8c1e3847d21ba0bdc8ee45b18846106c06e826f03ba10bc04d86188357049c36b800502720c5c349874d0356135c27088290be215dc94593c52a0650fc3b780790f9a0fbc368865b1376106c1da84418882337c6048d1119ea328468d846105ba0aa48cd444183e6060c580818308822c5c5a68b25168a1c7c2d841f3964207cc67344418552060c58b41ab8dae0c5c94593c5035651c4220809e83575414a81812302561b4400287570e9a04e434887cd129e15dc3398f690356139c2e985ee8ce733646f586e30c0e21049488cd68bdf108c20f83b507b6057a265c0b704a21ec44c0423d8c6217bc11e41398272388409c86d7000a1f3418b93ef0996150c339812910f62024755487b816e18c43a289df05a222c44b148098ec2441c3db827b08f119ce09c84cb0a8602dc72c82b5000a1d3416889df07021fac95c89568acf22b49d944cb824e04e60028585099618cc34e86830ede00143e681390da2277c0ab83170dae03ac02c87250ace27c42c08809182515a61a18f448acf0014265863313be04e436880eb129d158e152870a899704e436b8eab09961b5c09c8a3a89970014265826f0846107c2a187cd04ee09243688f990dba0dd43a6894f054a) (ReplayFast.packedGroup 6 0x374c36886d70f9a025c002891907760dcc1af841703c6132c10487eb25723aaa0f1c26f0e9a062468380eb00aa04b44c7894f054a1af43bc859703c5025e00289192516025c18383c507860d7c15b804710022894a1783350e210ade18383c30862190c04b95052516048c093812b000a246436886d90d221a4c4b382d1056e107c1ed804b033a142a183c097060e011c4148f6905ca1d3440087cd000a246418b86d10c66138421f943f0aee26ec20d83b5053d0c1e3a6875f0f9a025ca8281230256001448c83170da21a4c1838423083e0ed421789bb289a253c21f83db038a11b40af43078da21d3496c87cd012e541494581270256001448c82b78ba6139c15b842f03ba0c2215bc41b06fe0dcc12883070ab1025ea988317012e108c20f835f085e172c1e1844107861624a1f85c1000a01e4027928b062e150c1b293a10ede0adc38c83b102fe167c639871b18f10ade15b8c7318e231e45848bcd030a141c3348880856f0adc2cf818519122f4c33492ca8b97025c21183b50e9a15dc20f842f2a0a048c095815f07b60b4204bc317012e0f141e1835f112a1106387839b8a864e8204bc5770e9a1d7c3e692d92a0a4a2c091812b25f601e40028919062e013c1e38f69088210c41da841b03ba03ec02f80f702fe0e6c17789a50b3e025c625459f8c060ada220c3c71ed2001418b83bb082e160414f43c780d6150c23c430780b207c43dd868a853f311464186ad053d0ade58a8b0d056e2c3a14fcc9318ea31145eb8c8518c631ac3e282a910b107ce1e181891a0e16744c187ab136d013e5858c7d030a2c2c3018c6e800b00146cd932903124c6c0078317278a1b5c31a829f009e4c140f983ef205a27a41f28361147507ce36b80051b364c149ba80051b3618d414f837103571b5c067d305147502d692a925321ad006e41b94b6800b001418b86d7003602d427193ef024e027a05ac01b0d261a4436c86d10dae0c5c002814f035602d40c481f31d561384a1c889d13d227840678711060e4f14a238017025a09cc1e382c30a9e1544a5b83ea885b0bec1f090dd21ce12147ed43e185a6285c7ea43c7a026196c21f896707850c1e18380e905f60bd44a04307860e110450c83b7890e401a183c2fb05a61fe20f9c0b5031203ac0d5801b0db21b4436b8317000a053c96f81f309ae13843b79439113a27a404e9013019e4f145168711002e09cc1b784750b3e0c1a0f9c31725be02d407581ab0dae001404f9309145a09bc30b889c816b06ac00d86910db21b5c18b80050256048c05a84d709c21dbc36a83b7008e053c1e3889d07c207cc21643e1a36a4294220848307c1110684f82f922990f1e2a88228816b006c0918691062e02d41dbd479142902d60d586d7216602d430082fb078e0bd424490b6816b048c09581ab00361a4436886d7062e001403592df0882227444984db10820edc05a88b1263240b2220d1b5214a12241f0d15105f2428a0d5c01b0d221b6436886d7062e00140a781ab07c2135c3b784410312341c2e593d7288e033c096871104e600849e28017125a25ac23a859f285e15dc1e1892e8b97539c40b87d5091e183a220c01b07c200140d586910db20c5c0a7812b0246011c2168a15088110b603493a1289a200430380950bc610b4179802903c21de2220c0050882072c12d4441800a053c36c801b0d2206ac1f084d70ede1a4c36a80470da21b5c04880670882259c1d8865b0ff5110600283e10dae053c00d869109ae1dbc34986d500f21384a1f86d1062e172c21f85770db21b4446089bb08811b56012882887c3001436b83e126e919ce13b812c87c3001436b83e10a8912b68cf82cf24190f8609180050356006c34886d90da20c5c0a7806b26fa0f8427384ad0d1e4c644b7871106de4c0c2b1800f00220224221846d0b1219cc3ab825a8ac7024431c87fc87c34b7c0358123025606ac42085c7203e1b8c4b593031456158c0ce870f07c2012a2b1d01f0dc601ac091812b029e07142b180890aee172a256c0050036139c0358123025606ac34886d926d612b44b586d50389224e0a782270452010c46345cb8786096a05ad01f0c0e053c2e5877903ba03ec05a902d008624d243dc2f30b551f567e785f585ee408a2cfc3df27ad158e303842d0b3e00a40f0930287d717d44f08b8108162e220d5d4790355006e1f58e210035126e0a7849b0449008696f892c80370c5c1f5863308ba003c9e2800d00360624002822b205a008421886d90dae150c34e92e90d060a9404e85628c8b0ff45c0452387e610245c8405781a6036402b43eb80361b5c18b800507d6006c0c48543004210c436b87d50c8a2274137859d0a45219619983e48fab006c36b83170faa4b7c75547d58a86006c36b8317000a027498493c5002e1e0623b8eaa8c8b006c36b800526e9027680a9191226e0be447240218dae006c18b8543058a008480986d9000a02743198e210456117434e80eb031240b40068683054a158e44e83b71259027636b801b062e00141f586d700360c5c2a182c50042404c00280eb26ea3aac04f889d261209bc51640219f32150c00d86d9004202743198e210af21a74075894d0549027618b801b0dae001404e83eba7de027e9ba809f1179027601082730a86006c36b80eb03124bc4291402180361b5c002802128f2))) (q (q (ReplayFast.packedGroup 6 0x1c4211841b03ba050a027c031261e0c5c02b80310002212c10f826f0845000601880571222249402780010246049c0958031000a2464211841b03ba03ec0ca85d325160c22000c03100ae04bc0278113000a12f40938911062e51341b4842303da00043f7887d0256249420d81dd0136048c48c86d10db2267c04a83a71052138425f8131131d02563bf8888809f015c0188911124a048c093812b00f200140978919062e108c20d81dd01f6026c04a819d009e203c1b491a5099a0e9c0238633136a13a204ac911124a513404a8369234a13341d386d91f32150c319890f0ade1cca121c00512321ec4211412f8dae1f340188057261e24941218273025e0a6c39382e72a11090e02b8031261e1f3418b824320264b7c14d87270ec2153c755429ba61e404c49287cd062e27c416182c5119e01c421081430f79090e02b8031261e2494945950504860a6c02b87cd0e4e1d8400289191f320a94318854308c9090e091831704860a6e00289190b61090e987892505663e6420d85690eea241446741f3854e4b7c9ac8f6917a1025e5e993991791019e217856280631b5c0188057000a246418b806703e62f345ed837f0486025c1c28bd30cee0a6c57c4385a7d61ec420f437f806200140f98bdb00ce015c18b82432a620dfc57c82730322529a1bfc031000a07cc5ed8bcd0cee2f5c2ba8bd2848728ec5e687c9123201e4095812306ce2be48ac941902fe4b7c40a41f380ce00c402b8005123207cc121809708f60a6c18b930520264b7c13dc7e90b121cc4a064097800a246418b812b0246011c1b388011052025a121c057147607cc3f480051232019c095812306ce4a2c18b8057024e00c42c493990e62067496f89af1ed2500c02e41f380ce015c18b81f3260a54c442541f380ae28ec0338057000a246418b80790256049c0918367251609eca1f824303e50d9e0448a4084f7019c0188057062e1624121c39b2731025e36886d90d221a4c50489670cb5019e0188057000a246404b806704f6090c14dc1730271090e03387e9260a001448c83170486404c5eb42438b124b7c161819b048509ee02b8031012e019c9828317000a27d4809825794522f5a033c0051232049c091804700ce287c3fe842f11b2107a033d3052a62011c00289191052024403387e904871624a06845704ae1e8c3d587b30d221b1210fd013124a0b0c4c8800d0aad025e04b80571475025e02b8097134204be0da8089024604ac0028919143e012a04bc031062e001409787e9012d04be097800500ae01e4093928b287e15d40f9c04f088e1704297412f800a00c418b8096817b231c50e4095988631bc6408c5f146e2c2a018c6d70b02001448c80570f9a0254018849702ad00c62bb8057000a24643e680310d221a4c389883480631c4c02b80050062233c18b8543058a02f420f8bd720264ca498d83670536062412140bd862e00143e68543058a09bc4048bd720264c1475540318f9a1d843db80051232048c0188089147d00c600289190f9a02543b081231b3602f420f83c71ed250a418b812b0f6e54140af81e9006102f63db8417017a1d4c3fe40bd8f6e54140bc89f2812b1abc358870b02d1017e2aa809480af017c2c1805680c350fc506914080af017c2bc805f00ae1b7470e842306ea0ecc0028919083e10bc05e81b700c209cc18b837f025e324c0f980b718ea2ddc3378c8c83e7062409680ff03e6110c29c8459127d07ce2a4853703e504be18b80050ede3da497884d909ba117c2ac851d188a2f5c631812f1909018620f8579062e001410f942900c1087e21782730ede3da49788e5304f611e40f4860525c101866228c63190a018464140bd84e6048c0448a1f1035015e02f80051232015c0e587b0812f31d46228bd718c63244154866911ad015e02f8579012e017c0e181b7039609cc05e841b077a10bc0ee805702861fac23a82230a92255a05ec00512320dc410f9397016e082405e87ea843f0dc410f820d0a9214dc1c240978b0a017a018cc7f188a2f5c6318c830062323202fc05f0fd2025a1c2c12d03e7015449f411f8d66210204bc11f0846017c04b800512320c5c0f983c308f616243988385227d07ce2bb800500be047c20f8423076a10bc18b837f0da207ca1bfc41f142207a43bb85c70d1e16ba0f9c94f0ec631d457a871f18c20adc301411f80be025c00289190f61017e1bf805f07860f141af837106e6025c21c811f0aea09dca1f80051232152429b81f3291e11d44ab41f3831204b402a85f70d79047e3e8943f078610c48a0876f1ed21acc08f81f30e0e252a21cc09700be0f0c1e283170b121cc489f819d070b4b7ca06895683e70c5c3b78f690d1e4b7c50881f325c2523c302847886ff017c1e283c3012e2254398913f062e09bc21885430fc1015e1378431000a246418b81050ede3da42ce92df04f608242b88056860f0e0445142b7962202145eb429f961202145e641e38fce106a02fc05f0f9a025c18b80050da218cc4b88e2113be1a742c085770312055c34189b707761dbc1da8417053d017e3e683170dae1b442a18f99047a1d340f1841f085e4b4c02f894f070a266ca1f85770dba025c21c876f0d85078e3a685430da21b5c3e68097000a246418b826f03c610c40ab82a50fc2130412a8d070332015a0f1cf990a86) (ReplayFast.packedGroup 6 0xade1348bae8567514c518429f8b1e196a14ec35706b2447214dc0fd18f109ee3fb883084630e2c118838e84af003c49c425384a6095c203840d170909964ee82850751064e05a927121ca131c92a40b5832602d212bccbb08262e7a129cbbf1a4a101466a41fd83fa22e20a2c145009508e619c83e6843f08e410f424384ca536c962871b17e908e65fe840d07ea300a10fcb692a162d620e7c7c5047106a61ef838c816b02d492989a8832b41ec92a848d24ed05d62038bdc82bb1b1402c406398b2018c625414d87f62fa204ac09528be31ea0a1c24318e9047e1ea834080e318a434e40618b1214f41df402183be0532002c4230bc2106a000c021000a01845ee800500422f34000840d290e2d4a030c00517ae00860308583000a31d4000800504860004002807100c209cc00083ef000a246418b816b11fa3114649802107ee31ac0ee87eb282d03f65bc840d192d025e1fa8b7c80c710345b540618dae01840028063012e03f45b7811f18e231ec0028b0904c20a7c18b8c410002104c2008c4b18ca160463c87c1115e16b463993eb18b9047e04b8061023d03f6a438097800a31d4031c005012e018c00081cf01fa0574134843d10da201404281a9030a15d40ba411f84ee50fc3b78f69023e1a0c34e85431b4a18d495c89251ca503f6a438062812f1604031c063000a090c000406384de025c002806100022c446488c93010a19a403181272091025e0008005048615dc0028001062e050c588826904de0adc6228c851906087c07e80dd2852025a0a1c005000209bc030876f056e087c09388db147501860308005028631e458480850cd2065463d87c1290e2dbc13092b30aea31ca0cac00518ea050e0ca8575000200140a18243a49e324a0a1c26f00c20f0c21883c500020fbc00289190486050c0bc84531ff5090e1378079024e087e5888063192506560308001000a06540e7948702ba09a421e886d100a05d40f9c18529f905d65ba840d1915050e0f98d07031204b4110814301fe058e0b18175005107ce06980d9041628943f541cf8f921f1464b41958b12018603080050b0231d2030c57700c104e6241906c80c7101c20687c507ee314c5bb81a7027231aa030c0611ed20004002858100c5057658a840d15d5053612888a303ba22ca031cb11190a320c134846100c504e60a6941680c315dc22f8001000a04e4030847308ea04042a1813102ba50fc13b94e882bb321457a806280c3117c3e6815d00c206520aec001000a05720cac76f287e45047ba8f9f0a86283a09cc45f0002001409c815d96223214134806380c6324a09cc6e3287e047c1e34097830a025a098c26f01ba04b2097d43901ba0622064c6830c66135c34e40978352134c4014095880e10145bd40719926101c6294063880e1f14629843d076a21b42b38c62804310c42aa82a918c5000636b8021000a018c000825726e9018e36b8005004201c40318123024e04ac5e6800112320c5c04a8bdb0112021c0898eff241242f490680570ffa122433081c1036a019c43881cf0ea60bcc90291111796094c4428b5317aa4c140fb91c30eda16448b084c3103d02562c28071800a008457c807117b61b5c04a407180c601e40028021179a1f2402b9443030621a45e98bc9107e01c49cc4095800a00845e68af900c600043e68079241248340c1848917924814393946880c7072c03c800500422f3457c80630c0606145e9857b17ad018e0108005179a2be4134843510d220fc038885b17b60f0c3e491850862510c0bf823517a61cc43878813064a2f2c1e5876305a1008636b802100020c5c904920d09124814982803125be120c9034031895a4582010c6d70062000401040578f9210da027c5510a9e52da018c6d7000200c404a8d9b03964a2c02783c300623da40008005123246b42a2804700ae289413d4031824e013c0008317000a4b7c0e583c5069220a40358d970061013e0008317009e0ee43af857f039624b496f9015053a4bc44fb404f8dae0004027802180c6000418b802080c740549829374809f1d5c02783b500020c5c03192df012b17c42a240638da210c404a872705a24a2c48887cd0002001448c91ad22de018c21f87110dee0ec427480470a89018e4888431024604ac000882900d63364064809708ea0714031870e812f24440008005023e50fc629848922ea0d748904095a516000418b9531012a1dbc04b92df0a89025e4888001000a46b42c09428812b150c1b2404f824e00040028317077651340274057800a28a4a14404f8eae0d2448c86d11b36248c4a78031105254c42a8843f0e221bdc1c64031a35a032424490cf22ea13346c5400180ae000404b8005009e2f6c0188bc704e624640978bc9032202540ae81cc825f00145e687c9086e21b4476871d252a2f7204bc005006200045e38bcd00ae2be4134843510da21a441f8071009e2f6c3e4929f0cee025a027c001009d01c6002831703e62f12027c0050b022f5a000c6d70062015c00289190002013c0978925202604c4038813903220576211841b02ba040412f4131825e404c4928273000a246418b821f0fc25424160815d084504be139829d111a341c9ef404f800200c40274095824609cc002891906cd013e0028089010e048c48c80670835000601880010486013a038c3170586)) (q (ReplayFast.packedGroup 6 0x1424571410982122402357d27b24b2123483f46ad86b21f941a7469f9c5e0e321a7c34f29851a56314950e8af715ec2be83c48d1749a407d46898dee502a274c4e907611a1e0fa90ea8cf319e4071467387ce0f94338c7a129ad19be17186250c424972330c7c51fc1190e16990508c7b506c61b446988d2021410f463b923e335218cc14f04720f9430a8318869f0d3ca62461f8f561ecc3db815c8c371a0c30f4619a80e4a4c22644cb86de11921acc4cb06b2463c1ad90f88c2f0ccc12e87ab07cd180e10787ec815f02bc372458d8d1a0f7c2c6824a88831b4422045238a4633c45cc453383d214ca300c5d51825050e300814282f715bc00b801902f518063008d25082a2e7a300c40b08122efa2cfc6830b3d17f64b393a2889702ac2254155a23e45c49198155247917de06f80d7031917c60d885e1843a27fa2e4c57708e9101e6048407186505d62e48bc702ea2f322efc7610e421c8c1734199a546066408684788b230f7c2c840c7818e2d6c0608a9c8baf15dc4b78cd68bab145454f4177848e05dc11140ad815a012a2e4c5c9181e100c5f944418882057a2e5c65b137505960b28205000600a22e4c41108162faa2e3c5b91ae116c6825835d1fcd11a623489e7165e0fd459345a58cce32522c8c68d0ef1158e0af850b820619ca1d7d179075d12b6359800128ca27fa248cfcd218e0b4c84c43afa73211cc78b8655075d031e06380c51515118625e869a889b1afc220c10f06290fde185815e87470c2c31e432f80b20dbc399431d82be0c8c08183148637501c18e4319849e0c520bdc1eb0005059e0bd8166860f489c82182d322cd0b86187868884ff1adc0e842538b722b82109c461122d075e4109160834b05041a241998d6e13f200dcd9b003605fe219815f8b220c62099d313254d01f66968d31166219dc684401b80fa0f141e1809300020c6c09581230d36084c00d864306e60d7c099819d0aea284c02587d30ad20c4c18341338126000434d82132a06282c023802b07de12f4a8983910cea0c6c0958123024e4a2c2c4850b1bd617343df87a1280e110c2738559095a0acc2d1844d06da012c30d817f034a18040af889b033204cc19782e1109e1e3c8bd4199a3ea47bc23f91fe82bf01e40af83f70332075c6898d1d26ce2cb20ebc50d09222ca4a048d0e83333454693415fa2b210dc43688ad11da057c0cc8b3d27ba2d1a0ccc50d0dda2ce20afcb4f0a1a2cfa00dc09300fa0f0c000869b04260f1418d812b0246049ca82928b2a06057c0ce8575009615a4319863100361c3c40983630b49057e000869b2a2616242858deb0b9a1e843d2940702be110c209801b062a32746c8415f8be218cc13f407d80fa0ed404980010256048c093928b2a06057c2118005049a066430c869a82bf15dc3ae875f00fa0ed439380930b02000418d812b024e4a2ca89869b128e37ac319940702be094c2a2415fa9a6174c34a407d87761c4c04980010636048c945807d06e6057c94983a30ac5057e1dd807d06be0dcc049812b024654142bb815f0e9a1d743af87130692000418d8127251601e4a0383ef0b021cd4000869b052e251c4a884bd0c6612b45088535088206940eb86008883110458844ad895a174c221407d812604ac09195050aee057c3ae83bb0e26000418d928b00fa16c41d18cd90ac501f641b807d05e60e322d8c09300020c6c09581232a0a15dc0af874d0eba1d7c1dd8581024e544c34d894726422a3c31985b10a8a180444e90a513d20c3c50345b1828615122b1c563129d16662cc85a309cd0e8e3678ef883af0e8c34f81d70dbe1b848fd43a3874616c40eb84890dc247da2d8d0d105ee47521d1c48308fa0e8a2d7c1dd1b2116b6a0e8c308b4b2a3c0f593a90b8e15622b7c56f08f110e621c93ba8b3f136c6d24439887210343808d568a2f1ad4000879f0d220b9c4b382bd0cb513468f48351223d0d661ac94de89971ae48b841938a2e538205ac0b503261344265459787b2106a2c8c0010635163e42685d68adf4c0c1b745698fa6251a2b3c8a7254d134626891aa8ac706a418a4217842e083402542138f461cc42854145842608240254141828205122b0c0010d35155e358865a895b077c2ab43f787ee12b22abc5c9131d155688d916b06a2479229bc6a30cd22fba288d15d182a198c60b44f18d0e259226cd4cb1695132e86a84c924a10d3e1a7835922b5130e3718deb0d760742260c4310e4e0a9200ac751002912fe2bb853487ef19a41fb8d26895b0fdc605449197362e842488b9c89431e549ea449788c2008a23dc431131511b691f90e503ea44ba230c6050bfa19c20fed28b100207f2223c38f137e0e2a0d4c68d22ae06a41784445959634bc2888d3c888331843018c5d18ee31c44058c72887f105c13c44398db62eea124c249044110862788bc10cd22d92209c54b0e1a10163d484e6880318cc26b948a87ef199c3318c0c87e32eac3328bac87d30ccc1f483c78f56204a1dfc54b09cd0ea615e8464802b1d1c152801487370e6c1f8409593c202521cdc4030b490e16000947a86ff16d43e1417d8f9205f21b3c6ef09410d96286856084731dc411c411f8dee047a19cc1e70c750c5e21985de85cf0b9c38842f38dee1752173c0010f3d017e153805e84fb000418c41a384fa068a160c4451019) (q (ReplayFast.packedGroup 6 0x1e3c06980d904e605b42bc84c3010e0a0c4798845054238fc37385ff0d12082c18b40878b0a019c3c780d301b209cc0b685790986000404381cd108a063c30582ab1239021e3c78121098602dc033816d056a16142c18579000206dc12c8145042a077c04383b308321a7a043c06702da1e3c09084c3016e0ad40db8145042a126c12c81df036e1e3c090858500ce0374139816d0af20ef40af82bb297a0d6c27f84730c0e0692033c067024e021a04ad2410c8645c2043c585000219d41a0808704e602540b081710d7a178c261817102e606440af81e502e6022204ac087032210c403387eb02be1ba42bc84c3012a0ac47554095812a021c0af819100ce10c43f5812104e615e410e84c31d5611e41e98605285e0f741784095810e057c0c8806708621fac0908273254a130c00681e50113018c9ba408780ce049c0434063812a018a043c087029e019c00080d502e6022407f932900cd03fe0db827300ce130c05b80d502e60ad410e80012a4616142c18579010e04840af87eb1d560f4c17080ff0a9614ec38687730fa605ec1f1832e81ff0e340d485c70fa6016206ac5850986000433a84b51475021e0338127010e130c00085850cea28ea052c0a5206e122481940a5891e122c8f8408993821a6a043c1c30396130c03380b7010e108c1b882b500ce06dc3f5408784e615e400084c300ce093c12889510b06161433a8e3f096a0dd40af861904860224a748955010d0226a4a948f24ca07fa043c303052a16142c18951014a0944127824d04e615e4261800129d2036c0148147057e0c4c36f87010fa60e0402c40678ede03540a7806704aa03fc08086a902464ce2031c3eb00c5019e0009501011203540a781c10ede130c98d8067071e1a6ca89841280cf5404044931b01aa053c0438067038216142c185790ede09cc00081410892057ca0385c50f36075a0a0c17f0002050433a861d0aaa478c1cd85a48c3b19d429b86452419171633a864b0a6e191492044198c621d4206ac0d50832048c0d8c17f0ff903563b780d5083206c418b45a58eda1d0c2d2441983120224043815f06060a5405e43d7800219d21e9c2b1062a1134a5d4147820613bca5d8077017900be0a3802e83cb10641eb81e103ca0f4c4f588d487370e6c32244ff857650bc3de402f8162168c01744c3898613fc06980dd01b205b43ca8273256a049c47744ff84e61e5426184ff0112021c0b685490b06242c2e1c1d3135513fe0b687c30a923c4a261c7d5024e1f54a9887d508ae130c04482a0898714e42a887d5036a16142bc85490b06022404387950a9e09cc091817f0096130c1c785c50179130e091800105ca021c26184d709fe170c29b864b0c39170e09181b504e605fc0258089010e075c2e181d300ce10622e1c1d7288a000408985c30f6640bc9d194af1d7e120c75c44c389ae130a3eace2104e61e5468387c2883b50dc20e47c38aa2073207ec0fd081610245e147c182fe012a1a0c2950606057a0d2c25f0682089412881d9034a0ecc1a3434186be08242f183408f7f05fc0a247bd88e652f23b9d43726260bc43b985a88f6b33ac2868ce48f2b38843b7424387de0004121478f84e61dd63ba812c8eff19a43338d748edf1dbc3bac10302bd1dbe1398e22848730c45b18c09185e198c121476d8e862f6a3b0c4e12a610c5e18b815e869b0004a89434b8696456c1a691708ea351eca8986de817702ec3a88267158511962dc8c28873b4b4c1ce8ab0867b0cf4232475181762caa3a3c3f30816300a393d3f518111c8e953815e8abb102c9ea442f885e1572301c0e70092180a265c17f054a132a390c17f02b91c7e0e5801a8d131a242ac471398124f54619471190f61de2203c40717d917ee2fd8c328e1709ac41e811688070c543f184ee87f7100c1fd4707850e2562380c7a313951bce00089468ddb0a1447c46e58c9a53e224dc26f09350a2614487b48dc30a2447f45718f6e15c236fc29727fa1f4c4ae4445992632342dc8b76881f11145de43f9a9ea3ffa1cdc40f07360fe45c7446d85c20162201c40307f2104467b4299853211b2344c22503b2077c29a460f8d0a4caa19fd111241607dc85e413d827a417c344833e8b1b174411445238a462dc2061c0c3179d159e2c6805886b7159c226429d853a0d6c3074645873632bc3228c4a8a5f030462640ad8c3602b4297435b85f60bd485b429da142453c17c917083af075c14e916d06b643c230fc7a30c3d1b6e8ef83c923f905060a0833e8dab2b144298abb07ea2a5a362cfd500a241e235dc48724cd13fe95184ff0d7611e235fc35912650e0e0348382821b4a9c96f810c8cdf19bc28c8cc68cdf2aac2868aae8c3b49d4898927721ce05649394357959e2a1433b8abe85330d5c14c413fa4e2462c8ef9279027e44ba2a0c5410c0e1f5a171c66f05c645fc30e917c8d5f144c283851515a919461ce83d500b110be217833e821300a408489968b8f195437943e78ca237aa1e3c333078e0f9a284c6af0a121224245908a89fb4494898848d1fe1045608a881e89a315d466b4165841e05921abc1f903f6424a1a5c4d106ae0d2c88544458b8e35e2086c4ff09fa043432941938326111235cc24f048e08821d8c24d07a60ec2358cb81170619dc5764509a0c2123c92e434d869a43e20c9c19315a6) (ReplayFast.packedGroup 6 0x10cc096828107f60ba4025850b09be4a9c2ba86c28097060413b8067050e049c38f95050aea37ac27b844303d2012c04d80f7062e1e9c0eb80630a6e48321fdcd83298d0f8e21182f180c61512151c61f11821622096c68505460bc434d89d30ba609bc08180dd025a10cc06e898f04de026c98c42f184de1a1434d80dd0ba64c52151d3ef0d360db42e9868f0c66139a140c63106d906ee033801b004d066e851915105f2539a048d3b9191d009e26185770122130c000926500ce066c218819d0e620ebc013940300ce049c0dd82f1135d066e03c819a84231fbc43e8528834f0f8c8b5419b8002538c03384d927764fe4134843d10da20149fd87b48123130c02380670122130c0cd8067105215dca06419b8986019c39887250786069a048c19b0121069e000926508ae0a0426187310e52069c03387b70a9e08440dd8551046108463928210834f0004261872d203e1c94a718719065e01e432582a307f6019c00084d9277609a49fc81a706ba38b2261c0790002019c26c8df5277609a49ce880510da038c03c800100ce13646fa93bb04d24e74402886d100622ac0c28d530f1a419a260cfd520560bdc80344ad8e5e439224ecff509123faa0ffc41b03fd00f6262803c8903174c46943fba2d6120c8b243d38082049c24e432d8c5e054a0e2c1c507a644a20e2c29f065a019c0e28ff7226644d4241882922590cb60e2832d1fed07160e29134865b0cb489943d3a266122414f9134865b1cdc14f9135090644b214fc6d704250866020832c838b123c89941b79faa06dc87341bd89c2174c044c4230111065e5668a83157a19dc564413d955a143c66240a9a18a07dc88b40a383721b849cc40878562113442383d280e315440bf807113fe06f419191b90e96028c191807113fe05fc0de91b9163a12b42ba8475010e15440d784808147021c038855113fe0c8c256804902fe06f4051890d237202a40d7848104f20712054c5510e95021e038855113fe0c8c256817f037a2c740a1857508ea46e44ab40718aa20c8c0bf820f040a1e7c03880d70a9a08649fb80f70e9602a4024816502da14f43488693010e16243af813c810f065c043413d8aa23aaa072c693053e0b9a054c17f041e08143cf807101ae01240b2854d04324fdc07b855111ba0fec75540718a9a01c446e869a80e3012407280a90a9a1e7c29e892910f605fc3018255206205e410c855326523e6434d84b71dde01c4261813d0d5a18ec65886db247d01c60bf86030092039434d8543257205b48dc855100c21f3426080711d551296191815f0d6a0c520d3c00109b2069c9dd43fb8c52544c252866c829b0fec0a68cbf18b20fcc65a414d829a0ffc2058cae89a730cc2da8c128987077409e83e4896b07741368417112e1374a0b44a58eb21d244e341f182fe07c224dc299073511f63a3905688db160c5f642a18f561e8c02f82a088931f2495e4419810a09a43e586670cfd10560348047011d102631594b287fb48041fe92030812123c81c440987fa480c9008409091247cc023848323f202340e591e6811b01ac046440987fa480c9008409090647e2204c415081247ca20ac3fd24061224900440980ce48041fe9203091e20a481c43fd87fa1b5c34a43fda3f20ff48f991f924020b94242903887fb11f490041bd837a019c2f8408f811e019c04843f98c5e543a1fac84309ca1582039c00f00e64f120d9c1b323710946033801a8377048c25241af939e08640dd81af0bc105760ae81608493094412443eb84d6045a1f1c2f72395089e1118373044d05c612781dd02e10ef628c838082230c4408843ab8d6a51ea1d1c06706450e6e1cd8aeb0b062dda1cdcb77073615d45ba867716dd0e6e2c08b788703099c04087c92a4e547a1aac0f51226134c3f84341a2ae11b2197c00104250c5e1c584470e110bc6058844285df2d8c6198c210a5611920c6c287031a097e17882ef0c22097a15ac355203901ce219814f0c6a1a149a3930f26524c6c00780111b22240c00086b50dae0ad43e683b9076a23044bf83a30b960f8c995869d00e6012c2c0946b04f101ce2b68072856b4c3c98d800f1b22240c342932b06161b6431a86d70d6a053c34e82b5062e0f8c23d82be862f10cc35a83610c6a27643d589750b960c5c12c83c2862f50bc4f682451e2e32cc2f542b58d0a18d498d800f1b22240c185932b0db2366c98784330dae1ad4006831707c6096415a4317a60a10cc0a7815d02c23aaa170c0110032023a162c56507550afe2c0858307850ad61e189f90b110aae1e189fb068d0a861d082c484e71fe41fc82fb0be909362b68588848712642ac42218cee308a10ec0a5206a47fc24691ee842b31542868c4e83ff4dd404f814c83cb09bc0f240fd81fa34ac20a8ba083cb062411041cdaa2618cc39c836d02dd04e60e6848f0271073693784852115067e83f927b090e49aa039c073033d06de24390da834b007c19b8d90820304040d28b9307e62e6a0d2c3fd081233ca0c8c5590aca19720c7c94f133905ee09b859100b105cea4c8c7a82e3272418a416186de11e20a3d257182505060588141114505163bf85ac826704cc30c41418b4e12e2080cc7116e60fd463440ff853a0a641ac8b6a81ab0c4c4bc40878c3e15ca033c08702fe048c03385830ffa170c3a9408780ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8c6f583e707ca181432a8723097213e40d881410b4613ec2ac43e58dc637ac30287231b4a13e40d8417f8e3e12f46cd9531074e24f48d284cd06d100de0bf803687c305fc225415d82fe05721a0c17f068105860bf8160831f05fc0c7417b82fe05ea06ac17f01a90f260bf8650815b05fc05643c782fe159a0a1c17f02850ede0bf85d6871b05fc2b7421782fe085a096c17f02590e260bf84f0870f05fc4d3401582fe00521bcc17f13c50dde0bf896e86e305fc4cf436f82fe25da1b2c17f12f50d860bf894e866705fc275431982fe243a184c17f0dd90bbe0bf86f285d305fc3f5400782fe001a001c17f00050b460bf836e856b05fc18442ab82fe0b42152c17f054909660bf8258849705fc125424182fe09020dfc17f037d062e0bf818a852705fc43f413782fe04da07cc17f01f1026e0bf809a80b305fc02c404380862002102c3e105ee409a06dc0db12d1058e0bf820502c6083c00142878d463154627836518a105ce4f4839b012f025c0b94283a5122732140c7ab12e5094693280011ddd092628c850d158d069602381a480570e34015838880e705fc03942398cd2112210fc02b261d084613683ba806f093c0ef803683d70cbc1d391a509120cbc0938369022600c48b591a5074e133401c91cb034e0844a2a41e58002019c58141b3836607e40fb90ce83671a1c9224101a526057c252861927a503ae099815e814b501c0af409984d61c742244073a592049c0d9405384a20c8a015c0eb0c6a014c1b8836106f24c6c9948d9b00e64c14006802b03d604040f2821f0dae4dd4812823901320be41cd88990a1202941e482b5154a213c28a8e9a84733f442448fda843f0dc40398d9b0c6a4ca498d800d03d60c8a080d30506ee0d841b880530c6a03ac9948d9b00e64c6c00681eb20a605fc191815f0dae1b4436c821f121e040426d83e50632093c493421f82be05fc3d588eb089a25ac755410186461b5c36c815f20a607b40bf890f09b64a9c9ba86d503ea04042878fd483d705fc00083850eea0c7413b88eb043d079681a905b20fe414481583c911764be415a40eb86ee0dc431a80eb03d64ca498d800d00e6092435c81e50d361a7434082d111d612920f5d32906ee0dc4a3580ea83cb4ca4075807906e20ddc0f240eb86e201cc075930500f218d40f586d71d5605fc0af80870ad6277c16841eb86e218d403980eb260a01e434c8683092e5254a31831d00da249a075c371260a01cc14082390c0e03ac348931b0022003c00680790c6a0a0c36b86d10db205fc9ba8eab02ba11dc26a81eb02be043c12c8468850303ac982837100e601e417382810dae3aac32c8440850303ac348863701d600049829329263600341b8807300f240949ba8eab08ea15e438a82f9259a123c24590d881d718d41918371265201cc98d800d00f2057c2858385063a23ac075821f843e0ed42b4421f80020e1418e95130591014e1bb82031b364c6c02981bd89fa449c27e848f093906be1c2831c834b01ac047413b8276254a0cfc17f035d0236023808c80db01b42804031800200c20ccc617078d06062a7841282cb0a4c1f441458d6e06620a1c04902c904e63498516825b09bc46540c784ee17043e740c3818e0e6c0618a9881ef04e40cf40e981d203dc50c8a1a81ef0edc8c040db81b64874242904881b7120c247903e80e701cc98d407780ce0eea025c145244d00c60af830b086604b414080670d0a0a1c481863700961c7c945812b2a0a364406d80f70062018c03b820081ef0a1c4e980f70f4d036e033815f00965414095928b03020db43199513052e1a1431b8903061e10cc096828101b61c7c0a187a70ab239942a24143850e03dc66c89d30a89036e6c8871f050e0fbc031814300ef0e1c1ee80f680970604096806702be012c14b869b0d0a18dc481830b061e10cc14082db037a01dc80d8c2f0286036c6108c0915ea1f2c6198b6308b620cc614853f17fd050e1f780630556087a06dc06715ea30243e5937318662d8c580886d08b620cc9ea8185115a30a45ff87930de901de0de818102be0db431995130d36240c1858103050e0fec17480db27024ddca1b879700aa341c29f8531005211cc03b40db82be0db431981810d360fec17481bd025a012ca898297061e040c219828101b61564177855b0a6a006407c8129088611e428140db809604b40af836d0c66060434d83fb05d206f414b86850c6e240c185830f020610cc14080672026036c74a850308be050c1f781a500c5050e8098e552a0e2bd480a842307b2253c3e9840f07860d049fc8665089e27b438c92c51a35036e1859013061e10cc14384e70286036c80a89d310721fac4a78a24837b0604025869b0d0a18dc481815f061604b40de83330a7a0ce43b94333a9e6404c36e814320290c5e2328b62837b06041b686330d0a18dc0ca81bd24b6122c84341bd891e122482e4181850204b40af89030d36544c1b6863300960c3c42081810d0a18dc0de841f172a4dd20dec15f05d21534140812d12061a6ca89836d0c66012c187884103020a5c34286370866019c0de87a722ae253c3e9858907861cc41a041bd8a9a06f4155c38f034b0e340d2833305550606342863700ce1c7c945901f1b22153410083e280971a6c2e6869b06da18cca8986850c6e240c0af830f0206) (ReplayFast.packedGroup 6 0x77420d832304e217ac3d185ef008e522c00d85ff03fa08c2124c249047d09e62d586710b51099e28985071a92356459e8d5b0bf2344a129d07b0d7649da125c4d3185109063ae87d282c3121c2429130802718cc22e800d0026277c0b086d90d3505860b0856b055624ac265423f8aea160c2c08d371a1a2cdc33b8d4281fb03f414d42338d36544c14b8404844b22747f6421188fa40a482b420f841e14345a88d291af619dc6b6420f9682345c6ae86771a990696041811e82ef10ac213842919b504561278176807f445c01f908f034a3884889403f807e0694889848f22364c1487886d70c5a12140a9911521fe152432682cd22324b8c20484cf0dca07143128115220200c4734936e807f00fc7f341a5807e122c7f3403f853e445c88d803f0912444a01fd11705ca446c24181a5222900e67cc930a806700e4019803f1f8d07fe2d88ffc83d700c414e41ad8cb201d4184419f89ae18cc28d819193be0aaa0c6c18504ce02040c840e381c606345ad81ad174e1c6c0008a9104722e62071c18d0e6a2d6c1f88bab035a2e9c38d87c711ea21cc5cc870501c6067c54841ad975206345cc87c9035a2e34398819d0e6a15f45798269087a21b44348805105a216c0f580010fa22a4404083812716143c11a8ba50d6601643b18b5b0cd20b5c153870f10260c945c88523079507ae2be818d1756198c5cc8af3035a2e34398819d0e6a2d6c33a808508320a9c9cc89831026006c2919054835b06b4579857d175106b60c6871d035a2eac33187c711ea21cc0718b98835b06340d687c9173106b60c6800115224abc3348b5a833f019c57941918a1e0d520c6cbad0b022ea2002c06707760e7c00241638b060f120a8c7bf04f21be43e0414986be0bfa09dd4cd0e81035e1c58417049500ee01d80d6823f2a541298ae6821710bc1e4824081af1c0c41187ff103a227c1ae86eb257616e495f40a98152489206ac30d05d500661d286570592006412540cb86060a5430a40a787760af418e40098012128a050c00928950226004890880e70024466407184da0f840c6404d86660b22024c0d5078500f6a9881ea8047008c3e68745054a00f402480010b0a024c3a540498eae008a01ec63109c61a72011ce210f9a0004368803d09ca008c173807106ed008e02480010f3e00f4348869311820aac36887cd0dae177c26f80230cb6057c953804d163a1722026c65b0c0e4ca406f80d7004213a402681630352100c1628086809b0eec108857f081d012600087cd0dae00f42ef939f09be239c755403d8dae0224039803d10921b5c0448001125200f40af83111cba01cc073802326520b2493483b50f7e22640ff403d8dae022403980011b5a008c368804d01420ed40af8543007a00ac024903109dd00f600088390079028636b808900e600040118543125216141dd870f1239013604486d106c1008e011804d011324f43a5404d8002008c6d689290da21f3409b86d700e601342a0842f068a055c1ea839d02be0d6c2a18780809b1b443e68001076a150c3a683c7007b040475540238da21f3409b86d700021e7c27284df0d22177c34982e711820aac01183b502be0f1c085803d01be035c014833702921c4201ec363076a04dc0a88921076d008e00087cd0dae177c9cf808900021e7c348869311820aac36b87cd0da2177c09b82e709be139406f80d70042008c1cc815f0cb64a9c01e840f041e064201ec56508e221ec014833b2605008e09d811f04220892004c03d0046002432680ca807b112405040238c260024053804d1022008c292803c804711fc45087d9004600243c18f3d0fb500f601e8818814f14ec33540a18012153c408404d8a9e002201ec5530011008e2ee85db08d5002601e804d0012191c38b86c11022188c011403d809a002432387170d8200f42a48784807b1764264803d0359013602680c91021013622486830c6d00f644587df118637742df866b03ee151c40c4023898e0dec0d640098012191c01185d90d3612f426f84e509c61d3c36088110f0a02844458887118621dc2de92c30a521df440c873d06fa1fd2011ce2100464ca439e402390221b5c3ed80090e9e0004323803f0046011436080a1111e221c412887711921fd43aa8843033e1e1401e8818808b00047ba84df1e62039a011c6d100121d3c00085dd0bb2176c0118ad3154e2b6c57082f50fea210c29594650c821562011c15f0dae1f6c05b8045047e1e4408d85dd1812344416992a707a6201a004c0b7008a08fc3c880310882002436b8e5d0fb61e0c994873d059e2a7c08d8c08801302dc01884410466029c026868510224cac00483d309be201c011848d0fb508ce022879d0bba08cc11f879115a64b3c6a94441a7de00c405b80450f3a17742ec8233047e1e44225869b09be4a9c2208ad1259e3542225c031014e013440886d708931f6c3aa871f091a201a220cd830eee00c49bb938926a904b6082812d0b3906be31a81ae886709bc3ba443188f213e414944139b220a720f5c1eb074d046e135811a84170104105815a881f000c23a423984d608e21fec6a70a1a4e9a1f4c01722ae042a1a8c98507d207141a883fc87d30d4c48d43e79b52469a1f2c1b10b3e12da0f5c4511b361c7c0f58d9b0e3e024c12b815f07ca4694a03858304a10f962bc81c108a2)) (q (ReplayFast.packedGroup 6 0x1e849908559093213dc22189070b320acc06883ed0065012e19180270bce012a02ec027064600c418e87a500974df434d4027864600c40af871f1b36009c02591a5089a06ea025c323024e019c38f8d9b00be010c07094450d36012ca8993210ba6111c21181eb18a5012e34d832301c2019c4008047024e01a481780432516057c02f84e701ca1564025871f00be233c0338043024e00c46cd82bd1cca13dc02e8907088e0acc07f40e580ce16242ac93a90aca1e22070c0671002011c0958069205e010c091803102be1c7c02f829b03764a4c24c808711ce06e434180d10ab221046d24027864600c4033805f004e01a44008043205e011c070829b0376051c24c88410ab10386191806700be00c40138801008e049c0958069205e010c945812302be1c7c6cd944500961a6c5f6838f0716111c0688907041a110c12184f68097544c99040278646057c38f831d089a05a4013804a8197019c3008142811700fc8b5835d245d01c6342932b13a606c2032c2e10c66011c1c183ab09dd017e02f85830a9e540c04982b90002152c119405f8a9e017c31880710e72152c1b68233024e17b403284a480e30004038818d03961b5c02f854f0116152c49d8111007a02d460940718002024c36885850002095c17080710f3e1a440e5863100be17f40da81c70382022c29d86d906e200043cf86d90182137c26d827d014601743b9886f286e0d9ca5540a38c32501c32a824880e3153c03885ed077d01c6000825705c206d402f854f001a019434880010a96139c07080710949017e051805f0b0606fa051c63100d206fc0e581830b0a4c2a02fc2850a9e0cc402f854b0db208ca02fc349014606fc033825700d2023c19886310396060c79e82850a9e152c2bc81810466139c15886050cae017c0f780e50885028e0df8067066201a431881cb0306032c0e082850a96150c17593a105921ea4051853b010e0a1c4d841ef894e501c3bc825d0585060e142860703060b220dfc54b0c7e153c0df84e7031a1a6a0dfc6310d061a5c0c6c0010125060e30686ef13b5050ea22846d071e1654097c3e717ad044601e800104321a0c12b84b90126070413180c38002030c30090c481cb1e7c3d585a701ca04440d840f180ce0f0a060c1bf0f5101e62978aa880a7303461c805308162f6a029cc0d186203042c18b0504d230e40c68c350306303461880c101e2160c5828269186a1f2c21d886b11c230e403c818d136616cc0298c1706fe53fc61586a10d4e3ecc7c88275183e2a84069814309ed014e61880c100f219d47d98aa101ba04bc2c6805319b215120c1c4a129fd01e61f78c0d018230d43e58c3101e2160c5828269087621a442d85cf04e230e44d985eb0aea1e847d98c251542060c60b87b101ba01e49459505040e0ad20c1cc310b062c140c28c0d018230d43e58269087621ac470886d115a06341bf94ff18561e64a528f2080f330c413885cf0bd61e8c2c18b0513661ec406e8907047e01e43f38f131856060c60086c717f106360608c3518621464289850d1542305c60f80671bae0414078813128c21744a8287a50a064a8c66c882909523efc14b84d0818330c40608b6718721a9460b8c0d00022a841358bdb081650447988c2a81832f6c606800103da06340738c17154203046188583160a145404989d11fa9063661885830aea2c1461280010d4a2d9c550818d183e375c61582ed187103c661c8c0d16ce30d4618822b00ce2c14078840d05fe307c0f78513182e375c1768c2a85ff14343ee42ed881a1d6a115cc35181a10345508f9d09e61b4c4388c1f182e22146eb8c2b2726500419040f196ce30c46068c39186a103413480f10a22144c2dd84a1274d03c66068c39186a103407883fd183d03c660682691bae30ac2dc87650aba2f6a03dc07b01e2547a0f7c6cd1f39055e3bb8156836f1b5c80c821f0e9505862a7838e8197032c32940f7853208a414e839a80a318cca4581ef0d361b5c176807d060e4ad422e822b0026153c2a4853901ee03a40db92251e3e00ec028816122550bb64b8863308ba003434d89df055623ac0f7948b0dae152403e901900021294609824727b10bae2a18706859b1a147f282ec8067544c0b9901f0a8900b6019831f200200b484e42c580c6108c029429b89ee06ea085c34902163b0a143ceed114a3bba12dc0df00a9066ea73819b05ea0bec85c41d7810602360408b0080a70b1414d85390aa2153c3b084011c42366c166803100a6023435f40538b0215d402981d7071e096c14342cd9b360b1414d85510a9e4e7c0eb838f0cde4822162c29b05ca1d8471085510452153ca9880011b361b649cf81d7071e48242ef86a3027a160c2ba833f0d610a6e2008722811b06ec77d4025804a0232133c64f0dae46f2124c2a526560f846c8830f13de1f0211fc06700361ec2107d419203e28ea0f1c2fb0735065e0f1822883272a0454d407d8326000410782510aea160c2c0807d0a2a141c1ab8ad680fb065c287807c841f064c00980c9114907f67e38fd71fba00ec7e241938026083c0fe831b0325083e0fe801304a2146ca6040a5814a09420fec549002615d42c1858103fa09249b087a509ee2ecc133823f041e14345988d311a1217e4696424980260c6c357824883fb160c0f785490aa2153c71082290a0a) (q (ReplayFast.packedGroup 6 0x1942038bed00ba12f4125832318122a7c135806f00e31bfc0e7406f97da2a7c3e686a10f3230243e2826b0d96073c436886910aa216c5eb80c506024f3c1a9823704760e541e58bf702ae2ffa035c40b17ad01a602e83231402012a032c05d009616cc5518c33181e019446e8c3680cb16040298583077a2c1a02ec00108c1012e2fd805d0002019c02585b50b762d845b28ae916b2031c28984210cf2014a025c5fb00ba019c0008b69186e2c1c60785b70f960984616804b018e014c38d863d258a07e4a2c405d8bf601742fd85bb0096160455180530b06303c1128065160d01765ac858315d2160402e867700a50196040836a80bf00040f28221181501762ba8b5e809715d461340359f3a22d49c9402f8c4e04f414687ae80130ecc1dc858300ce002402e8c75154e324404c8c628013160c033802f158600bc0b6826d0012505c05b80670096105c0ee83b30772160c3cf8d2319be1c7402f8ee70a2a14646858d21006a17dc06f88a5254e12dc037828908c5017e60480830cd204643f98883105a23b424982d70f8e114415381b71a4100be0b6826d0012505c05b83b30772160c033802f00be014c041806501da1c2c3e28d7880cb00240ee825880bf09ac0b6826d282e02dc20b81dd0b06372443887f700be2fdc0418239022e1c6c076829319cd017e1358dc910e21fdc43688ed10aa1f240be80cd0df600ac1928f3304760fac247811a805f2b9454f8ab30cd2033447a887311222b9a004c3b30b06019c03280090f9200bc02f886d11da2a7c55986690199017e21b83f3157100be00480650766160c033826b1b9221a441f800b005e33745fb8ed3047204cc3cc8c9f01e64dc2017c71d047203ac313400b84d6372443688ed10aa22b43e4858300f6002c38e80cd0472197c5ff89ad00be00bc24393b30af23082017c71d04d6372443887f710da215428f8875023208ec07780bf03460e5a005c26b1b9221a442d88710fee21b44168cdd17ee0fcc33480830472147c16c81190f264e12004c3b30b06019c005800900ce160c561858301063022005c0eb1dcd002603283b30b06302466f86690e3a002416b882f11e204ea004c0650b060ecc66f871d181219a467a800900d6017a004c009005e1a144e482588013160c1d98cdf18120aa465082a700ce2b0c032866900e201a467a816d089a1294004800b1a2101c605f828f023209ec16c406b90a223a409d40698cd20a4416c8831105e219c47884930c461cfa005c0f506561da400580690232047405b822f0d723ccc1f785f280d31fcc3f8882d10b60b641e582f5079d002e11a822d1e663a8448940098b060a9c1d98cdf18120aa4650844d1a22019438e8669147233d40bb800b03aa0abc3b586ab299a0022005c58318120ecc66f8cf50552328415380650cd211346888bd902ee160c1d98cdf181253340058d2480cb0ecc1dc858300ce348c029806501062b92032c06500a62b946768d050a1e09ac1f98d55086a04cc4348ca71c2620fc15482dd060901960298ae51a0a09ac1f9843510e21fdc43088751aaa04cc653400b8ece0ffc38e8583146a28e40338ac303da002c16c883110561fdc42d80a102320f349e586a1016e031416d8ca11a160c54127935080171d9c1ff8065105a002c16b40658fe6217c9c1811880170ab414782910ece0ffc38e885511da1cec37e805f05be0f34431885b10ba1fdc44288fb0112046406280b900160abc9ae88a9118a19ec2df85270b25017e19481871e6501765eb86691921012e229820b282d011e18883330611010e02a852c80830dcc1ba8558807b1e84140403793ca025a01ac16b096900ce1c48140805f02ac06a40278f66063a00cc29f02be1c7c6cd805f004e000436886d901260b8412b81c1038e06d400c802f008200cc01e817f007e0da48b48691006a07dc2bc8037008e01946c8825f04020b1201bd16905c60e9c2ac837708aa14d443c858b093d00ce0af802700021b4404981c700320104019802f036a070438f805f006d010612b82e100824e340ad85af09dd00de36c85eb00020b8404986d102be0c0c14a8d9b006e1a443498043254e501c22680a3026601ac988877102b9010e12b8627288a2fb41c7812f071500de00086010186511411480d708d900ce01386d90002024c0e3802f0bd600640da81c104ae057c38f8d9b00be4e8c40a872b006d00be00c80270002024c0da81c104ae057c38f8d9b00be15242c18579005e00cc40a8037827224ec01e80ca8067017c6cd871f02be009c36c80010126070400c85490af200bc0e382e100660e3c1c5823100e20d1c1ea809b089a268a019c05f1b361c7c0af80270002024c0e080190a92160c2bc802f05c20d0c1a88bed234a00f4659813c805f181c6f59407041d006601380010126057c188801907ca45e40d88069011e1b4438f86d900be0e0c0da81c70382366c2c1802f26420d94303865710ae08c401082f0805f45e40af8311005e03ec10685d3071e09440a69208805f111c1f14019804e0004049815f062206c4368871f0db2017c1988383038e07041708d9b0ab21264a0381f10bd615e401b8535005e14cc3788599016a006412880e30b2a511403c90c4804f057c02f832300ce00c4093812b02464a2c013805d00d22004021902f008e012c2f5869b2a26) (ReplayFast.packedGroup 6 0x5e445b87bb087e4c0200dc005002b4e7c001401187ee406a002c34d000a00040188011063a46f434d884109c200268bc806a800b019c00d8011000200c418e801507860e840af802b22f219d400281d1033e0022015c0010062004418e8067002a0f0c00d821f000a00ac00086750d3624542b1402b80c216244ad88b6802b00441b080010062004418e8015076a4a4c21287ab0f420bbc00ec63300d5005600080310022057c002814f00ce0f14053801500720014000803100220c74033802b00c6057c05391bd078a006c1b086810d2e18cc2ac8499003900e6000803102be004403380a7237a0f140158005003615442bb808700c60072015c15f0206019c00d81310ac100460af810300ce006c000801102621a6a008c011043e0014324815f0626019c00d802b202a1b3c0008439203100ae36786490d42001410f8067003600c4000801115ea1a6c014805301221b245e64029813e138c010c071053900463d2815f0206019c00d80010d3609dca749360800b00440188001000a008406e80d304de0364104949502be011c18e4021800a0fd4710801100620004a8982971422108c20f837506e604a4033800102be048418e92690ab20ba407c853507b615d42bb8241009100160088067003600c400081890eea0c74123826f000a0d7c01081cd083d0086033801b0eea091c008800100620c7410180210d36136c493402180ce006c3ba824700220004018831d000a0dcc1ba82030ab21264035401180ce006c01887ad002200840c489b680430044033801b0865004600092e507ea388400087a50f660e1c20f801103c207a40af8313076201dc0788373052e12fc2ac40118f5a00c44db4009a80e00c4226807506060a54043812d254e1a6c26f818900ba4dd2003c6010002051a001c5830012093c00184b7000e152436b857900d611cc0af86d90021000e2c180090006032401081e9083e05cc36b93748043160c00480b101921a0c0e1824f043e000c033879f09761b5c7ba86b300aa140c010842312a202f41d9846f020100860648f7500aa186c26d80b10d0612ec010817326e9008612786b30a0618e4237806f05cd001e0e185830012093c10f8003034212dc00386d700561d5c29d804d0072254434289c900d20f74166830b069640642a7822502a9001e36b85830012079c0f48d91000605cc20f821f00ce00845eb8627000d00860018173083e087c80a917900520082015c5830012093c25b81c3043e000c03386d70072254434289c907ba00ac2c78063027a02545f640398b06002412784b700ce1b4401c84a4809b019c00185830012093c25b86271dce4eac026811f0af2143c11c871b1a8d01362c18009049e12dc10f901b0da200e68bc89270053070c2c18009049e087c00180671c4203242a484b70b0a03a401483ef0846107c4a8837507b607a401c862717ae30cc18b84ac807300e477393ab00ae19a443688ed05561c6409d403982be0c0c01c84ad034a130201cc445027d00a649680fd044a10b4334839b0f5e06cc898401185a201a404340098012019c12c80ed005200446098a9f17ae1c9c619402984360942004c5830012004636b821f00ce072412c815f0c1e0c44087858720321ebc0088579081d004603580e91c420bdc30440098b06000c0af8259021e0c4430782250d261b5c10f80670f3e189c5eb80070846107c1af89b702de1eac2ab8579010d001e14e952d26e9000e36b826d0b06000c00380290386150c0528009043e057c36c86d100724064035817508da18cc22e892d0022017c08540398622178c026402980ce001c001858303be186c14381c303ba076410f80091f32106c0a683450b0a150c99d80390b1e025423640078006070c00380218dae01aa003c26d001201e2001c21f04da070c033879f000e1a44349815f0db21b4403d800302ba008412a860f0966120408380870aca00a412d80df09c2089c03c40298052100c0a583d50835008613682930042103a03dc24f03b605c447381ad0192096a010c4b70f82136c26f8f12800f057c36c86d104da3e642a1807b08e6001c2b5802080f709b49538683250e000c21840799c42138427a822280e309cc247819a80bf0dd411e803880a70c8c02f80530b0230ba02fc05f0aea30ba037c6d906ed01ae00c8eaa80d31a340574065860e054c8ce405d82e62194031404b809632542c08c8e8097012c64383a3162619dc63b404b8aea323a005c06500ba012c25e806904962a7c6048323001601bc0358b0100f230243e2807080f306142bb8c2080e33024580808122b101be011878a80170194034805300e2012c0378179097a092c0ef8c0900ba2a7c2d9807901da01ec13685e308a6002c5eb407b80a630241c08b0080f3302454f93f517ad01c602e80690ba901be2d9804b00ba019403484bd049630243e28a9f04d62fb4203806f0f261d8c7908f2b0a3a01c4092805280e330846048a9f0b0a1b2c580886d030a22b42af406f80d2019420385b30096017425e824b064630243e28427153e09ac0ef807900de01c4365887110d21fdc0398719039e01ec5f38faf10ea02dc9c3808c80f7101c60487cd17da09ac35a92d317ae106c0628301279e1e1c1ae823b056e2c02038c06500d201742038bed18122a7c135807080f301742ea406f80d2)))) (q (q (ReplayFast.packedGroup 6 0x3c00b80090fa21b440af802b06221a0400882711f3e150c7cc868b0ef10046007801907ee087c00b800501ce008400b800501ce00243e8800f0da20064001802b02be0c441fb839b0e2a004482985511cfe19cc01b93748023006400485490bd2150c93489270b3602b2007c0091402005c00280e7043e0064004801b27b2091400886330aa211742c082bf00fa003c67081630332104c00f401180124f641238017000a039c10f88bd26ea129411286090022078a00dc549002e0014073821f003222f49ba82250c120bec1cd81f50a9a06f200bc0090b9a00249ec8247000a005c25286d1048a1f442c186930d221e7c2c082bf12ce11ec19a88130ef20fec989853904f1005e004815f0da21b5c3e8871f0b06087c3528693000a1e7c0158581057e058c15e803d083e05cc0279374802b00ec87140098066080c004821f002e005400c9018802b008c1f780170e3e00241fb8027002a006c10f8203000a0104014871480831c7c803907d20560bd464986690efa32443ab907e8047002436c801b0da200ac00b871f07ee005410f8203000a025496c804120fe008c2608b11154e324c3bd8c7500fe08ec8ac402382be0c4400d8005004605441cf83c2808302140418a88804f002436c801b0da2005c10f82030e3e40640158027007301ac31989de805701641b080490541009e0048017043e080c38f90190036004c0159178802b005c00a821f040600248c5927705a6006483d4017802a080c0048019002e009c0058c12804f094c0098194802f006400b83490012005400d821f040600143cf86910d26009c83d918b24ee3bdc40e8827091a495427182a30e2a0aac2568a0307ee266c6f791ba804f009c00c80170692002410f82030072428445e84d70aa214e48c390f902b2462201cce211179009e00480050036009c5eb8c3300822a7c36c86930f3e1a4436883c308f6259c0af84bd0032005c1a48015043e16240ce83270086284c1fb831102a200e2021d23309ae138c2a88539126501062058c08804f005c1da801b000a2a7c6198b01181219845fb401f8452126a00bc01b0012005410f80170556007c01187570082009c1ac822905322d52020c01f0046002400d801705560014049821f0b2e2f5c54f803983ae1302013cbd717da0a741a783df0dee1f9200fc01b0789005e3a683c10b110056368854d0036087c1018009000a00540118093003e005c34986332032304c9668bd7018a2a7a00bc009000a006c049821f0406007c80c8015004616cc36c879f002e009c34884e111820aac3b1803907de02ec389403981264dd445e92cd05f62f5a017c3e902bd009e7cc854306321a743928683028a11ca00fc0150aee0ac400bc0150db2080c3a682a5002e01aa00ac549000a006c04980150012087c101801f2032009c1e293750b1227b41084027805e0f1200fc0050036024c00a821f0f3e0e7c00f83f502be015418882bb042e02f41b7401f8db200541d082a50036087c002879f078a22dc0af83790c620ea200bc63326a5005600d83c28023004430481fb202900260af8039004e005c26b80330d26080c1d58015001e007c059800909dd005600280390c4e010c00a8017004e00cc3498691040612ec02080470b4225fc2c44047804e080c0198017002a010c01c80050c4e010434884bb09b6135c3b9808700d5010634884bb0d260eac002809309b6137c26b821f0f3e187c295877305561ee402082bd24fd010618a809d022a010420e40398086009c00b8033040600143cf86910d260a8c25584a70d66024c26d84df09ae087c36c80470b12057c1e283c300721c3c0bd844c808f00143cf82a305561b6435987570aee0014049821f0f3e057ca03808705624c4c8ab817b12ea11bc02383bb139a4dd49448062808f059c0d44043803600ca00ac027002e00cc10180050f5e2f5c00a84ab094e136c26f800501261b6402186930d22087c002879f02be0eec1e1861911820aac8ab8011151e1112021c693000a1e7c34880930956129c35984db09be087c0af9407008623dc23d8967089a406c8ab817b05061112021c6b3000a024c0af94070d261e7c348847b0956087c1e28039089a4c4c8ab80690b1215b40b24039a80e1acc25584db09be135c03a82bd0182059c02140178e46005a017c1490b11005e00286270f5e00cc38f8003004e1a4c3488203043e1e7c33e8017027a00bc20880e922f240540af841b07760f144bf83d907aa4bfc4ba4017800a009c019867d0c4e1ebc38f80030da21b6434986910406087c3cf80390cd2120c24793ab00462304155815f1dce02ec3b1840b11224f54436886b0b6620b441d8017054e239c1fb820505a9005e2738551202a0d7c2bb853908b2100c16d915707b20bf400b8339059e0e3480b4039800a009c019867d0f5e1c7c00186d10db21a4c34882030c4e1e7c77380bb084e1f14205889110da21a440280390a1e2a2404281f320ea19fc82a8adb09da0a9c1af87210e1e40dc3b18ab3072601ca01ccb3b15a602140f9867f20aa351c153835f0e1e3f846724033800a0c8a013c251000a3bb403e801b00561b64359815f0e4611341ad940726261ddc01392d280571b642a18f990d66087c002879f021a49a403686830f52140c34e807505624b7c4758577078a0124019836f0f82) (ReplayFast.packedGroup 5 0x43a486a85512126005c86a85490a72005487240058032001400186d701b5001636c86d10006006c00c874b00121a442a884e109ae14e41d7800f0356001409b82e705a20bcc2d5877907aa0582007c021261e006c00786290039003e00c801b0002000c3a5855122f2404c0078627288a2fb2010c01b0006153c3a586d10db21b8c2bb837080370064001874b0012135c391400b801612440d382d3090e4592005cfcd20420bdc7fe4005800a000c2a7838b00161b5c007c00900061f449bf806308460b14497400b800a1b5c00280030a9e0e2c010800108a2002c09e801717d9002e00484d70d220004001854f0716008431988a5254e12dc12a82650596003c00185e52026064c00540058a36000c2a7838b004218cc39c869b052e0db427084e3004609fc109801b032e03dc16280050429008e34d84e309c218cc1b693fd0006153c1c5802100463d1433780f68047146c9b740218a9e000c2a88350803f000c3148064803b19346be84ae8037065c21140098a9e0022008c5510021005e00b801100064c148ce8267060d005e008800305ca4c1420a91a48023000c90a400b8032002a007c7230049002e0048551000607fc007800b002e138426b853900224114001904702b200fa00bc00909c2135c84481c520ee056429c9084802341cc7f7803b20e1003e0048551000607fc00584e109ae40147ef900b02b214e4804400b8aa2002427184e11fb214e40fe400980fa0024a988e210c66117429c86c480134c14004800300fa459a004d5310c66000c145800b001201f436b806480131544001800b007e0024145953100263884319901309224874045922f00b6189429c922b026a0fdc6cf81a705824882005c0510016152403e800324490026001800900fa152491240098aa201440098e21000614e400482d3007e00ec243921a801343242679228800b1a6c1b6802880070014191800902be0044a0380030aea0ac2001c00902be004495380450fa21c7c0078dd3002e032401680030da2017c36b835b089a3e7c2588d9106821b741e8801b0e9a0f0c1c8801c803700440af92a7001e11344a8940700121f4400b835b09620d042b88d9f0bd2006a00ec8bd0a120874a7681bc8023002438f8003001e005c368815f0022007c0118f99003a1a7467089df032214841b08733049e2804518401d80421b5c00e4023802e150a010c009001e005c3e8871f0006004400f899508e600bc0c5401f8aee05242bd401b80121c7c0078dd30dae40643198017000a237480d80e70dba119c30480e303ee06f2008c0090fa21c7c00186d10dae005c8bc80390055003e36b80190006)) (q (ReplayFast.packedGroup 3 0x196416388e722f20eb408484a90679003e004800129f500360068e21003228ec2c083d68013000c004400d84ee00643ba4009865e489c00a800d003a199c8b380192086044c9138a3b091a188471085490012004400780a9097a4d2200ac0190002006c00a8e21042628ea00dc0310002006c0d7401d803200049828a3b07f24d9200dc001065a005e00c80ce802b00c48d3400d80060004029800d0032000400f8306801b00040258003006218d46cd931b26520e1418e81890eea0034007826f2a26472434b82c905f21a045189208800b0014191400f8032003c228829f2599003e86a854f21aa003c98290a0801f) (q (ReplayFast.packedGroup 2 0x240a39381185200d46194007800e002c0068105001d001e0058019001a002409880068017006400080310016404c31a947b0639002e0188019001a002400080170022388428d810d11ce002c0484011802223dc03540118032003400480671466036c2c49305049a004c2b5845908ae404c0e9929300ea) (ReplayFast.packedGroup 0 0xa000c197800d0016003c604800716c6057c95384950002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32467 : (runProg 6 (evenMask 217) (s32467,get4 s32467 0) p32467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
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
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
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
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h28 h36 h48 h84 h86 h88 h96 h104 h106 h108 h118 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32467 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,Z6754,(R u1 Z4 1)⟩,⟨Z696,Z4415,(R Z7617 u104 104),Z696⟩,⟨Z1510,(R Z5256 u84 84),Z1510,Z1510⟩,⟨(R u113 Z2528 113),Z6064,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u36 Z159 36),Z3652,Z6870,(R u36 Z159 36)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4737,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1822 36),(R Z5388 u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6204,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3876,(R Z7070 u28 28),(R u79 Z331 79)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z4933 u48 48) u84 84),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R Z2027 u104 104),(R Z5694 u48 48),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2986 u42 42),(R Z6452 u28 28),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z517 15),Z4169,(R Z7258 u104 104),(R u15 Z517 15)⟩,⟨Z1333,(R Z5104 u96 96),Z1333,Z1333⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5883,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R Z3199 u54 54),(R Z6604 u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,(R Z6781 u28 28),(R u65 Z29 65)⟩,⟨Z718,Z4494,(R Z7664 u28 28),Z718⟩,⟨(R (R Z1551 u86 86) u126 126),(R (R Z5299 u48 48) u84 84),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u49 Z2545 49),Z6092,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3699,(R Z6910 u104 104),(R u1 Z213 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4782 u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1894,(R (R Z5460 u48 48) u96 96),Z1894,Z1894⟩,⟨Z2806,(R Z6246 u28 28),Z2806,Z2806⟩⟩,⟨⟨(R u88 Z382 88),Z3990,Z7125,(R u88 Z382 88)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4987 u48 48),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2096,(R (R Z5747 u48 48) u96 96),Z2096,Z2096⟩,⟨(R u127 Z3045 127),(R Z6490 u28 28),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z565,(R (R Z4210 u84 84) u96 96),(R Z7333 u28 28),Z565⟩,⟨Z1376,(R Z5146 u96 96),Z1376,Z1376⟩,⟨Z2338,Z5964,Z2338,Z2338⟩,⟨(R u127 Z3248 127),(R Z6651 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3538,(R Z6821 u28 28),(R u65 Z62 65)⟩,⟨(R u15 Z741 15),(R Z4548 u96 96),(R Z7715 u104 104),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5316 u86 86) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2596 49),Z6132,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z261,Z3745,(R Z6973 u28 28),Z261⟩,⟨Z963,(R Z4853 u96 96),Z963,Z963⟩,⟨Z1926,(R Z5555 u48 48),Z1926,Z1926⟩,⟨Z2859,Z6284,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z446 65),(R Z4056 u84 84),Z7184,(R u65 Z446 65)⟩,⟨Z1283,(R Z5035 u126 126),Z1283,Z1283⟩,⟨(R u106 Z2168 106),(R (R Z5813 u48 48) u126 126),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R (R Z3096 u28 28) u44 44),Z6535,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4263 u86 86),(R Z7416 u104 104),(R u108 Z606 108)⟩,⟨(R Z1444 u84 84),Z5190,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u106 Z2375 106),Z6000,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3265 63),Z6707,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3594,Z6847,(R u1 Z103 1)⟩,⟨(R u15 Z759 15),(R Z4680 u48 48),Z7772,(R u15 Z759 15)⟩,⟨(R u36 Z1770 36),(R Z5346 u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2661 36),Z6167,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R Z294 u86 86),Z3847,Z7012,(R Z294 u86 86)⟩,⟨Z1032,(R Z4894 u48 48),Z1032,Z1032⟩,⟨(R u118 Z1967 118),(R (R Z5607 u96 96) u126 126),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u49 Z2921 49),Z6340,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4108 u48 48),(R Z7227 u28 28),(R u106 Z489 106)⟩,⟨Z1316,(R Z5068 u84 84),Z1316,Z1316⟩,⟨(R Z2214 u44 44),Z5854,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3119,Z6560,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z656 79),(R Z4328 u96 96),(R Z7471 u104 104),(R u79 Z656 79)⟩,⟨Z1492,(R Z5209 u84 84),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6030,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,Z6732,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3437,Z6758,(R u1 Z15 1)⟩,⟨Z705,(R Z4426 u96 96),(R (R Z7636 u28 28) u104 104),Z705⟩,⟨Z1514,(R (R (R Z5264 u48 48) u84 84) u96 96),Z1514,Z1514⟩,⟨(R u113 Z2532 113),Z6071,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z178,Z3665,Z6880,Z178⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4747 u48 48),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1830 36),(R Z5406 u86 86),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2739 113),Z6210,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3880,Z7098,(R u79 Z341 79)⟩,⟨(R Z1154 u24 24),(R (R Z4941 u86 86) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2033,(R Z5717 u96 96),Z2033,Z2033⟩,⟨(R u106 Z2994 106),(R Z6460 u28 28),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4176 u48 48),(R Z7272 u104 104),(R u15 Z530 15)⟩,⟨Z1337,(R Z5114 u126 126),Z1337,Z1337⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5915,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R Z3203 u54 54),Z6619,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z6785,(R u65 Z34 65)⟩,⟨Z722,(R Z4520 u96 96),(R (R Z7672 u28 28) u104 104),Z722⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5303 u48 48) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6102,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u65 Z227 65),Z3706,Z6921,(R u65 Z227 65)⟩,⟨Z922,Z4817,Z922,Z922⟩,⟨Z1900,(R (R Z5505 u48 48) u126 126),Z1900,Z1900⟩,⟨(R u63 Z2815 63),Z6254,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4016,Z7136,(R u88 Z393 88)⟩,⟨Z1247,(R Z5004 u96 96),Z1247,Z1247⟩,⟨(R Z2108 u42 42),(R (R Z5751 u96 96) u126 126),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3056 127),Z6496,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4232 u84 84),(R Z7340 u28 28),(R (R Z590 u28 28) u44 44)⟩,⟨Z1388,(R Z5161 u48 48),Z1388,Z1388⟩,⟨Z2342,Z5978,Z2342,Z2342⟩,⟨(R u127 Z3252 127),Z6660,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3553,(R Z6826 u28 28),(R u65 Z66 65)⟩,⟨(R u79 Z745 79),Z4600,Z7731,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5328 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),Z6140,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z269,Z3763,(R Z6981 u28 28),Z269⟩,⟨(R Z967 u84 84),Z4870,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1933,Z5564,Z1933,Z1933⟩,⟨(R (R Z2883 u24 24) u54 54),Z6306,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z452 65),Z4068,Z7191,(R u65 Z452 65)⟩,⟨Z1288,(R Z5047 u48 48),Z1288,Z1288⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5825,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u108 Z3105 108),Z6540,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4270 u86 86) u96 96),(R (R Z7427 u28 28) u104 104),(R u108 Z610 108)⟩,⟨Z1452,(R (R Z5195 u84 84) u86 86),Z1452,Z1452⟩,⟨(R u106 Z2381 106),Z6006,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3271 63),Z6715,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,Z6852,(R u65 Z117 65)⟩,⟨(R u15 Z764 15),(R Z4692 u126 126),(R Z7779 u104 104),(R u15 Z764 15)⟩,⟨Z1785,(R Z5355 u86 86),Z1785,Z1785⟩,⟨(R u36 Z2667 36),Z6174,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R Z298 u86 86),Z3858,(R Z7021 u104 104),(R Z298 u86 86)⟩,⟨Z1063,(R Z4904 u84 84),Z1063,Z1063⟩,⟨Z1977,(R Z5643 u48 48),Z1977,Z1977⟩,⟨(R u113 Z2940 113),Z6410,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z496,(R Z4120 u126 126),(R Z7234 u28 28),Z496⟩,⟨Z1320,(R (R Z5072 u84 84) u126 126),Z1320,Z1320⟩,⟨(R u108 Z2219 108),(R Z5858 u48 48),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3137 63),Z6572,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4350,(R Z7581 u104 104),(R u79 Z660 79)⟩,⟨Z1496,(R Z5223 u84 84),Z1496,Z1496⟩,⟨(R u108 Z2493 108),Z6036,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3375,Z6737,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,Z6764,(R u65 Z21 65)⟩,⟨Z709,(R Z4456 u48 48),(R Z7643 u28 28),Z709⟩,⟨Z1518,(R Z5279 u84 84),Z1518,Z1518⟩,⟨(R u113 Z2536 113),(R Z6076 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3675,Z6891,(R (R Z191 u84 84) u100 100)⟩,⟨Z877,Z4759,Z877,Z877⟩,⟨(R (R u36 Z1843 36) u44 44),(R (R Z5413 u48 48) u86 86),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u118 Z2782 118),Z6222,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z349,Z3884,(R Z7107 u28 28),Z349⟩,⟨(R u88 Z1161 88),(R (R Z4948 u48 48) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2040,(R (R Z5728 u48 48) u96 96),Z2040,Z2040⟩,⟨Z3006,(R (R Z6468 u28 28) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z544 79),(R Z4188 u126 126),Z7287,(R u79 Z544 79)⟩,⟨Z1341,Z5129,Z1341,Z1341⟩,⟨Z2319,Z5942,Z2319,Z2319⟩,⟨(R u63 Z3235 63),(R Z6630 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3514,Z6792,(R u1 Z38 1)⟩,⟨(R u15 Z728 15),(R Z4534 u96 96),Z7688,(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5308 u48 48) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6112,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u65 Z238 65),Z3722,Z6935,(R u65 Z238 65)⟩,⟨Z927,Z4824,Z927,Z927⟩,⟨Z1912,(R Z5528 u48 48),Z1912,Z1912⟩,⟨(R u127 Z2837 127),(R Z6266 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4034 u48 48),(R Z7155 u104 104),(R u1 Z411 1)⟩,⟨Z1260,Z5021,Z1260,Z1260⟩,⟨(R u106 Z2116 106),Z5794,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3063 127),Z6510,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4244 u84 84),Z7352,(R u108 Z595 108)⟩,⟨Z1393,(R Z5168 u48 48),Z1393,Z1393⟩,⟨Z2347,Z5986,Z2347,Z2347⟩,⟨(R u127 Z3256 127),Z6670,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R Z6832 u104 104),(R u65 Z70 65)⟩,⟨(R u79 Z749 79),Z4628,(R Z7741 u104 104),(R u79 Z749 79)⟩,⟨Z1712,(R Z5334 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2632 113),Z6147,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z273,Z3774,Z6992,Z273⟩,⟨Z980,Z4878,Z980,Z980⟩,⟨Z1942,(R Z5581 u48 48),Z1942,Z1942⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6314,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z480,(R Z4080 u96 96),Z7199,Z480⟩,⟨Z1296,(R Z5055 u126 126),Z1296,Z1296⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5829,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3110,Z6546,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z621 15),(R Z4294 u86 86),Z7440,(R u15 Z621 15)⟩,⟨Z1478,(R (R Z5200 u84 84) u86 86),Z1478,Z1478⟩,⟨Z2389,Z6016,Z2389,Z2389⟩,⟨(R u127 Z3298 127),Z6721,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,Z6857,(R u65 Z128 65)⟩,⟨(R u79 Z788 79),(R Z4712 u48 48),(R Z7799 u104 104),(R u79 Z788 79)⟩,⟨Z1811,(R (R Z5365 u86 86) u96 96),Z1811,Z1811⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6188 u28 28),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z305 15),Z3862,(R Z7041 u28 28),(R u15 Z305 15)⟩,⟨(R Z1074 u86 86),(R Z4910 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1990,(R Z5654 u96 96),Z1990,Z1990⟩,⟨(R u113 Z2952 113),Z6426,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u106 Z500 106),Z4138,(R Z7241 u104 104),(R u106 Z500 106)⟩,⟨Z1325,(R Z5079 u86 86),Z1325,Z1325⟩,⟨Z2235,(R Z5864 u48 48),Z2235,Z2235⟩,⟨(R u127 Z3163 127),Z6580,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z678,(R Z4366 u126 126),Z7594,Z678⟩,⟨Z1501,(R Z5233 u84 84),Z1501,Z1501⟩,⟨(R u49 Z2511 49),Z6043,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3392,(R Z6741 u104 104),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R Z6772 u104 104),(R u65 Z25 65)⟩,⟨Z714,(R Z4468 u126 126),(R (R Z7653 u28 28) u104 104),Z714⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5284 u84 84) u126 126),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2540 113),Z6086,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3684,(R Z6905 u28 28),(R u1 Z200 1)⟩,⟨Z889,(R (R Z4768 u84 84) u86 86),Z889,Z889⟩,⟨Z1879,Z5419,Z1879,Z1879⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6232,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R Z376 u24 24),Z3976,(R Z7114 u28 28),(R Z376 u24 24)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z4970,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u36 Z2049 36),(R Z5738 u96 96),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3018,(R Z6480 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),(R Z4194 u84 84),Z7297,(R u79 Z555 79)⟩,⟨Z1369,(R Z5139 u96 96),Z1369,Z1369⟩,⟨Z2328,Z5956,Z2328,Z2328⟩,⟨(R u63 Z3241 63),(R Z6642 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,Z6817,(R u1 Z42 1)⟩,⟨(R u15 Z734 15),(R (R Z4539 u48 48) u96 96),Z7702,(R u15 Z734 15)⟩,⟨(R Z1629 u28 28),(R (R Z5312 u84 84) u126 126),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2576 113),Z6126,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z250,Z3738,Z6943,Z250⟩,⟨Z941,(R Z4845 u48 48),Z941,Z941⟩,⟨Z1922,(R Z5534 u96 96),Z1922,Z1922⟩,⟨(R u127 Z2847 127),Z6272,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4048 u126 126),Z7175,(R u65 Z434 65)⟩,⟨Z1268,Z5030,Z1268,Z1268⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5805,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R Z3092 u44 44),Z6522,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z602,(R Z4255 u86 86),Z7367,Z602⟩,⟨Z1436,(R Z5183 u48 48),Z1436,Z1436⟩,⟨Z2358,Z5992,Z2358,Z2358⟩,⟨(R u127 Z3260 127),Z6698,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,Z6839,(R u1 Z91 1)⟩,⟨(R u79 Z753 79),Z4640,(R Z7753 u104 104),(R u79 Z753 79)⟩,⟨(R u106 Z1756 106),(R (R Z5339 u86 86) u126 126),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2636 113),Z6158,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z284,Z3830,Z6998,Z284⟩,⟨(R (R Z996 u24 24) u28 28),Z4889,(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z1957,(R Z5586 u126 126),Z1957,Z1957⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6334,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R Z484 u42 42),Z4098,Z7218,(R Z484 u42 42)⟩,⟨Z1306,(R (R Z5062 u84 84) u96 96),Z1306,Z1306⟩,⟨(R u106 Z2187 106),Z5835,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u108 Z3114 108),Z6555,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4308 u86 86),(R Z7446 u104 104),(R u79 Z645 79)⟩,⟨Z1482,(R (R Z5205 u84 84) u86 86),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6025,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,Z6727,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3637,(R Z6863 u104 104),Z141⟩,⟨(R Z810 u96 96),(R (R Z4720 u48 48) u126 126),(R Z7829 u104 104),(R Z810 u96 96)⟩,⟨(R Z1815 u100 100),(R (R Z5371 u86 86) u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2700,Z6196,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z317 15),Z3868,(R Z7046 u104 104),(R u15 Z317 15)⟩,⟨Z1084,(R (R Z4921 u84 84) u86 86),Z1084,Z1084⟩,⟨Z2016,(R Z5676 u48 48),Z2016,Z2016⟩,⟨(R u113 Z2958 113),Z6440,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u106 Z504 106),Z4156,Z7248,(R u106 Z504 106)⟩,⟨Z1329,(R Z5086 u86 86),Z1329,Z1329⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z5871 u48 48) u126 126),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R Z3175 u126 126),Z6592,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z690,(R Z4406 u48 48),Z7604,Z690⟩,⟨Z1505,(R Z5245 u84 84),Z1505,Z1505⟩,⟨(R u49 Z2524 49),(R Z6056 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,Z6749,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,Z6755,(R u1 Z5 1)⟩,⟨Z697,Z4416,Z7631,Z697⟩,⟨Z1511,(R (R Z5257 u84 84) u126 126),Z1511,Z1511⟩,⟨(R u113 Z2529 113),Z6066,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u36 Z160 36),Z3654,Z6871,(R u36 Z160 36)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4742,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1824 36),(R (R Z5393 u48 48) u86 86),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6206 u104 104),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3877,(R Z7095 u28 28),(R u79 Z334 79)⟩,⟨Z1129,(R Z4934 u84 84),Z1129,Z1129⟩,⟨(R Z2028 u104 104),(R Z5698 u48 48),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2989 u42 42),(R Z6454 u28 28),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z518 15),Z4170,Z7262,(R u15 Z518 15)⟩,⟨Z1334,Z5109,Z1334,Z1334⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5890,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3200,Z6607,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,Z6782,(R u65 Z30 65)⟩,⟨Z719,(R Z4498 u48 48),(R (R Z7667 u28 28) u104 104),Z719⟩,⟨(R (R (R Z1552 u86 86) u96 96) u126 126),(R Z5300 u84 84),(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R (R Z1552 u86 86) u96 96) u126 126)⟩,⟨(R u49 Z2549 49),Z6098,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3701,Z6914,(R u65 Z221 65)⟩,⟨(R Z914 u84 84),(R (R Z4783 u84 84) u126 126),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1896,(R (R Z5463 u96 96) u126 126),Z1896,Z1896⟩,⟨(R u63 Z2808 63),(R Z6248 u28 28),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4002,Z7127,(R u88 Z385 88)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4991 u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2104 u42 42),(R (R Z5748 u48 48) u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3049 127),(R Z6492 u28 28),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z567,(R (R Z4212 u84 84) u96 96),(R Z7334 u28 28),Z567⟩,⟨Z1381,(R (R Z5147 u96 96) u126 126),Z1381,Z1381⟩,⟨Z2339,Z5966,Z2339,Z2339⟩,⟨(R u127 Z3249 127),(R Z6652 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3539,(R (R Z6822 u28 28) u104 104),(R u65 Z63 65)⟩,⟨(R u79 Z742 79),(R (R Z4550 u96 96) u126 126),(R Z7717 u104 104),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5318 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z6136,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z262,Z3746,(R Z6974 u28 28),Z262⟩,⟨(R Z964 u84 84),(R (R Z4855 u48 48) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1928,Z5557,Z1928,Z1928⟩,⟨(R Z2880 u54 54),Z6290,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4060 u86 86),Z7185,(R u65 Z447 65)⟩,⟨Z1285,Z5042,Z1285,Z1285⟩,⟨(R u106 Z2169 106),Z5814,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R Z3097 u28 28) u44 44),Z6536,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4264 u86 86),(R Z7423 u28 28),(R u108 Z607 108)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5192 u126 126),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2376,(R Z6002 u104 104),Z2376,Z2376⟩,⟨(R u63 Z3266 63),Z6708,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,Z6848,(R u1 Z104 1)⟩,⟨(R u15 Z760 15),Z4684,Z7773,(R u15 Z760 15)⟩,⟨(R u36 Z1773 36),(R (R Z5348 u48 48) u86 86),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u36 Z2664 36),Z6168,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z295,Z3848,(R Z7016 u104 104),Z295⟩,⟨Z1045,(R Z4898 u48 48),Z1045,Z1045⟩,⟨(R u118 Z1969 118),(R Z5621 u48 48),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u49 Z2929 49),Z6346,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z491,Z4112,(R Z7228 u28 28),Z491⟩,⟨Z1317,(R (R Z5069 u48 48) u84 84),Z1317,Z1317⟩,⟨Z2215,Z5855,Z2215,Z2215⟩,⟨Z3124,Z6566,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z657 79),Z4334,(R Z7567 u28 28),(R u79 Z657 79)⟩,⟨Z1493,(R Z5210 u84 84),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6031,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,Z6733,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3439,Z6760,(R u1 Z18 1)⟩,⟨Z706,(R Z4428 u96 96),(R Z7639 u28 28),Z706⟩,⟨Z1515,(R (R Z5265 u84 84) u96 96),Z1515,Z1515⟩,⟨(R u113 Z2533 113),Z6072,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3666,Z6882,(R Z188 u84 84)⟩,⟨Z864,(R Z4751 u84 84),Z864,Z864⟩,⟨(R u36 Z1831 36),(R (R Z5407 u86 86) u126 126),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2743 113),Z6212,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3881,(R Z7100 u104 104),(R u79 Z343 79)⟩,⟨(R u88 Z1156 88),(R Z4943 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2034,(R (R Z5721 u48 48) u96 96),Z2034,Z2034⟩,⟨Z2995,(R Z6464 u28 28),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z531 15),Z4178,(R Z7274 u104 104),(R u15 Z531 15)⟩,⟨Z1338,Z5115,Z1338,Z1338⟩,⟨Z2295,Z5918,Z2295,Z2295⟩,⟨(R u63 Z3232 63),Z6620,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z35,Z3508,(R Z6786 u104 104),Z35⟩,⟨Z723,(R Z4522 u96 96),(R Z7675 u28 28),Z723⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5305 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2569 113),Z6104,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,Z6922,(R u65 Z232 65)⟩,⟨Z923,Z4818,Z923,Z923⟩,⟨Z1901,Z5509,Z1901,Z1901⟩,⟨(R u63 Z2820 63),Z6256,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u88 Z396 88),Z4020,(R Z7138 u104 104),(R u88 Z396 88)⟩,⟨Z1248,(R (R Z5008 u48 48) u96 96),Z1248,Z1248⟩,⟨(R u106 Z2110 106),(R (R Z5752 u96 96) u126 126),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3057 127),Z6500,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z4238 u48 48) u84 84),Z7343,(R (R Z591 u28 28) u44 44)⟩,⟨Z1389,Z5162,Z1389,Z1389⟩,⟨Z2343,Z5980,Z2343,Z2343⟩,⟨(R u127 Z3253 127),Z6662,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3555,(R Z6828 u28 28),(R u65 Z67 65)⟩,⟨(R u79 Z746 79),(R Z4606 u48 48),(R Z7734 u104 104),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5329 u86 86) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6142 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z270,Z3765,(R Z6985 u104 104),Z270⟩,⟨Z969,(R Z4872 u48 48),Z969,Z969⟩,⟨Z1935,(R Z5573 u48 48),Z1935,Z1935⟩,⟨(R Z2884 u24 24),Z6310,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z455,Z4072,Z7192,Z455⟩,⟨Z1293,(R Z5051 u48 48),Z1293,Z1293⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5826,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3106,(R Z6542 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4272 u86 86) u96 96),(R Z7431 u28 28),(R u108 Z611 108)⟩,⟨Z1470,(R (R Z5196 u84 84) u86 86),Z1470,Z1470⟩,⟨Z2383,Z6007,Z2383,Z2383⟩,⟨(R u63 Z3273 63),Z6716,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,Z6853,(R u65 Z118 65)⟩,⟨(R u15 Z766 15),(R Z4694 u48 48),(R Z7781 u104 104),(R u15 Z766 15)⟩,⟨Z1791,(R (R Z5359 u48 48) u86 86),Z1791,Z1791⟩,⟨Z2678,Z6182,Z2678,Z2678⟩⟩,⟨⟨(R Z299 u86 86),Z3859,Z7031,(R Z299 u86 86)⟩,⟨(R Z1070 u86 86),(R Z4905 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1978,(R Z5647 u48 48),Z1978,Z1978⟩,⟨(R u113 Z2943 113),Z6412,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z497,(R Z4126 u86 86),(R Z7235 u28 28),Z497⟩,⟨Z1321,(R Z5074 u86 86),Z1321,Z1321⟩,⟨(R u108 Z2223 108),(R (R Z5859 u48 48) u126 126),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3139 63),(R Z6575 u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z669,(R Z4354 u48 48),Z7584,Z669⟩,⟨Z1497,(R (R Z5224 u84 84) u96 96),Z1497,Z1497⟩,⟨(R Z2504 u104 104),Z6038,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3376,Z6738,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R Z6767 u28 28),(R u65 Z22 65)⟩,⟨Z711,Z4460,(R Z7644 u28 28),Z711⟩,⟨Z1519,(R (R Z5281 u48 48) u84 84),Z1519,Z1519⟩,⟨(R u113 Z2537 113),Z6078,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3677,(R Z6894 u104 104),(R (R Z192 u84 84) u100 100)⟩,⟨Z885,Z4760,Z885,Z885⟩,⟨(R (R u36 Z1844 36) u44 44),(R (R (R Z5414 u48 48) u86 86) u126 126),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u118 Z2791 118),Z6224,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨Z353,Z3885,(R Z7108 u28 28),Z353⟩,⟨(R u88 Z1162 88),(R Z4949 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u36 Z2042 36),(R Z5729 u96 96),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u106 Z3007 106),(R Z6470 u28 28),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4190 u84 84) u86 86),Z7291,(R u79 Z545 79)⟩,⟨Z1356,Z5130,Z1356,Z1356⟩,⟨Z2321,Z5943,Z2321,Z2321⟩,⟨(R u63 Z3237 63),(R Z6631 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,Z6808,(R u1 Z39 1)⟩,⟨(R u15 Z730 15),(R Z4536 u96 96),(R Z7690 u104 104),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5309 u48 48) u84 84) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6118,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3724,Z6936,(R u65 Z239 65)⟩,⟨Z934,(R Z4834 u48 48),Z934,Z934⟩,⟨Z1918,Z5530,Z1918,Z1918⟩,⟨(R u127 Z2840 127),(R Z6267 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4036 u48 48),(R Z7157 u104 104),(R u1 Z414 1)⟩,⟨Z1262,Z5023,Z1262,Z1262⟩,⟨Z2121,Z5802,Z2121,Z2121⟩,⟨Z3068,Z6518,Z3068,Z3068⟩⟩,⟨⟨Z599,(R Z4246 u84 84),Z7353,Z599⟩,⟨Z1423,Z5169,Z1423,Z1423⟩,⟨Z2348,Z5988,Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z6671,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,Z6835,(R u65 Z71 65)⟩,⟨(R u79 Z750 79),Z4632,Z7744,(R u79 Z750 79)⟩,⟨(R u36 Z1724 36),(R (R Z5336 u48 48) u86 86),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u113 Z2633 113),Z6148,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z275,Z3823,Z6993,Z275⟩,⟨Z986,(R Z4879 u48 48),Z986,Z986⟩,⟨(R Z1948 u54 54),(R Z5582 u48 48),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u88 Z2892 88),Z6316,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z481 u42 42),Z4086,(R Z7215 u28 28),(R Z481 u42 42)⟩,⟨Z1297,(R (R Z5057 u84 84) u86 86),Z1297,Z1297⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5832 u48 48),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u108 Z3111 108),Z6547,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4298 u48 48) u86 86),Z7441,(R u15 Z622 15)⟩,⟨Z1479,(R (R Z5202 u84 84) u86 86),Z1479,Z1479⟩,⟨(R u106 Z2392 106),Z6018,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R (R Z3316 u96 96) u126 126),Z6722,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,Z6859,(R u65 Z129 65)⟩,⟨(R u79 Z789 79),(R Z4714 u48 48),(R Z7800 u104 104),(R u79 Z789 79)⟩,⟨(R Z1812 u100 100),(R (R Z5367 u86 86) u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6190,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3863,Z7042,(R u15 Z308 15)⟩,⟨Z1075,Z4912,Z1075,Z1075⟩,⟨Z2001,(R Z5655 u96 96),Z2001,Z2001⟩,⟨(R u113 Z2953 113),Z6434,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u106 Z501 106),Z4142,Z7244,(R u106 Z501 106)⟩,⟨Z1326,(R Z5080 u86 86),Z1326,Z1326⟩,⟨Z2241,(R (R Z5865 u48 48) u126 126),Z2241,Z2241⟩,⟨(R u127 Z3164 127),Z6588,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z682,(R Z4368 u126 126),Z7596,Z682⟩,⟨Z1502,(R (R Z5234 u84 84) u126 126),Z1502,Z1502⟩,⟨(R u49 Z2512 49),Z6050,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3394,Z6744,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,Z6775,(R u65 Z26 65)⟩,⟨Z715,(R Z4470 u96 96),(R Z7654 u28 28),Z715⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R Z5286 u84 84),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨Z2541,Z6088,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z201 1),Z3686,Z6906,(R u1 Z201 1)⟩,⟨Z910,(R Z4770 u84 84),Z910,Z910⟩,⟨Z1880,(R Z5420 u96 96),Z1880,Z1880⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z6234,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨(R Z377 u24 24),Z3978,(R Z7115 u28 28),(R Z377 u24 24)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z4971,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2054 u48 48),(R (R Z5739 u48 48) u96 96),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u63 Z3024 63),(R Z6482 u28 28),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4196 u84 84),Z7298,(R u79 Z556 79)⟩,⟨Z1370,(R Z5140 u96 96),Z1370,Z1370⟩,⟨Z2329,Z5958,Z2329,Z2329⟩,⟨(R u63 Z3242 63),(R Z6643 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,(R Z6818 u28 28),(R u1 Z43 1)⟩,⟨(R u15 Z735 15),(R (R Z4540 u48 48) u96 96),(R Z7705 u104 104),(R u15 Z735 15)⟩,⟨(R Z1630 u24 24),(R Z5313 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2577 113),Z6128,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z255,Z3739,(R Z6964 u104 104),Z255⟩,⟨Z960,(R Z4848 u126 126),Z960,Z960⟩,⟨Z1923,(R (R Z5538 u48 48) u96 96),Z1923,Z1923⟩,⟨(R u127 Z2849 127),Z6278,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4050,(R Z7176 u28 28),(R u65 Z437 65)⟩,⟨Z1273,(R Z5032 u48 48),Z1273,Z1273⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5807 u48 48),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R Z3093 u28 28),Z6524,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z603,(R Z4258 u86 86),(R Z7379 u104 104),Z603⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5187 u48 48),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2368,Z5994,Z2368,Z2368⟩,⟨(R u127 Z3261 127),Z6699,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R Z6841 u104 104),(R u1 Z92 1)⟩,⟨(R u79 Z754 79),(R Z4648 u126 126),Z7763,(R u79 Z754 79)⟩,⟨(R u106 Z1758 106),(R Z5340 u86 86),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2645,Z6159,Z2645,Z2645⟩⟩,⟨⟨Z286,Z3831,(R Z7002 u104 104),Z286⟩,⟨Z1023,(R Z4890 u48 48),Z1023,Z1023⟩,⟨(R u118 Z1958 118),(R Z5587 u96 96),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u88 Z2903 88),Z6336,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z485 u42 42),Z4100,(R Z7220 u104 104),(R Z485 u42 42)⟩,⟨Z1307,(R Z5064 u84 84),Z1307,Z1307⟩,⟨Z2189,(R Z5836 u126 126),Z2189,Z2189⟩,⟨Z3115,Z6556,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4310 u86 86) u126 126),Z7450,(R u79 Z646 79)⟩,⟨Z1483,(R (R Z5206 u84 84) u86 86),Z1483,Z1483⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6026,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,Z6728,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3639,(R Z6865 u104 104),(R u36 Z148 36)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4728 u126 126),(R Z7831 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,(R (R (R Z5372 u86 86) u96 96) u126 126),Z1817,Z1817⟩,⟨(R u49 Z2712 49),Z6198,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3873,Z7050,(R u15 Z318 15)⟩,⟨Z1093,(R Z4923 u84 84),Z1093,Z1093⟩,⟨Z2019,Z5681,Z2019,Z2019⟩,⟨Z2965,Z6446,Z2965,Z2965⟩⟩,⟨⟨(R u106 Z505 106),Z4158,(R Z7250 u104 104),(R u106 Z505 106)⟩,⟨Z1330,(R (R Z5087 u86 86) u126 126),Z1330,Z1330⟩,⟨(R u108 Z2274 108),(R Z5872 u126 126),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3189,Z6599,Z3189,Z3189⟩⟩,⟨⟨Z691,(R Z4408 u48 48),(R Z7612 u104 104),Z691⟩,⟨Z1507,(R (R Z5246 u84 84) u126 126),Z1507,Z1507⟩,⟨(R u113 Z2525 113),Z6058,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3412,Z6751,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3434,Z6756,(R u1 Z9 1)⟩,⟨Z702,(R Z4420 u126 126),(R Z7633 u28 28),Z702⟩,⟨Z1512,(R (R Z5259 u84 84) u96 96),Z1512,Z1512⟩,⟨(R u113 Z2530 113),Z6067,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u36 Z161 36),Z3658,Z6873,(R u36 Z161 36)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4743,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1825 36),(R (R Z5404 u48 48) u86 86),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6207 u104 104),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3878,Z7096,(R u79 Z335 79)⟩,⟨(R Z1150 u24 24),(R Z4935 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2029,(R Z5703 u48 48),Z2029,Z2029⟩,⟨(R Z2990 u42 42),(R Z6455 u28 28),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z519 15),Z4172,Z7264,(R u15 Z519 15)⟩,⟨Z1335,(R Z5111 u48 48),Z1335,Z1335⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5907 u28 28),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R Z3201 u54 54),Z6615,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,Z6783,(R u65 Z31 65)⟩,⟨Z720,(R Z4500 u48 48),(R (R Z7669 u28 28) u104 104),Z720⟩,⟨Z1553,(R Z5301 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2550 49),Z6099,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3703,Z6917,(R u65 Z225 65)⟩,⟨(R Z915 u86 86),(R Z4787 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1897,(R Z5495 u48 48),Z1897,Z1897⟩,⟨(R u63 Z2811 63),Z6250,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z390,(R Z4006 u96 96),(R Z7130 u104 104),Z390⟩,⟨Z1235,(R Z4998 u48 48),Z1235,Z1235⟩,⟨(R Z2105 u42 42),(R (R (R Z5749 u48 48) u96 96) u126 126),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3050 127),Z6494,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4224 u84 84),(R (R Z7336 u28 28) u104 104),(R (R Z588 u28 28) u44 44)⟩,⟨Z1382,Z5157,Z1382,Z1382⟩,⟨Z2340,Z5968,Z2340,Z2340⟩,⟨(R u127 Z3250 127),Z6658,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,(R Z6823 u28 28),(R u65 Z64 65)⟩,⟨(R u79 Z743 79),(R (R Z4552 u96 96) u126 126),Z7727,(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5323 u48 48) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),Z6138,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z263,Z3749,(R (R Z6975 u28 28) u104 104),Z263⟩,⟨(R Z965 u84 84),(R (R Z4858 u96 96) u126 126),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1929,(R Z5562 u48 48),Z1929,Z1929⟩,⟨(R (R Z2881 u24 24) u54 54),Z6292,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z449 65),Z4062,Z7187,(R u65 Z449 65)⟩,⟨Z1286,(R Z5043 u48 48),Z1286,Z1286⟩,⟨(R u106 Z2170 106),Z5823,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u108 Z3100 108),Z6538,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z608,(R Z4266 u86 86),(R Z7424 u28 28),Z608⟩,⟨(R (R Z1446 u84 84) u96 96),(R (R Z5193 u84 84) u86 86),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2378,(R Z6003 u104 104),Z2378,Z2378⟩,⟨(R u63 Z3268 63),Z6713,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,(R Z6849 u104 104),(R u65 Z115 65)⟩,⟨(R u15 Z761 15),Z4686,(R Z7776 u104 104),(R u15 Z761 15)⟩,⟨(R u36 Z1774 36),(R (R Z5352 u86 86) u96 96),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2665,Z6170,Z2665,Z2665⟩⟩,⟨⟨(R Z296 u86 86),Z3849,(R Z7018 u104 104),(R Z296 u86 86)⟩,⟨Z1046,(R Z4899 u48 48),Z1046,Z1046⟩,⟨(R u118 Z1970 118),(R Z5628 u48 48),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u49 Z2930 49),(R Z6402 u28 28),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u106 Z492 106),Z4116,(R Z7229 u28 28),(R u106 Z492 106)⟩,⟨Z1318,(R Z5070 u84 84),Z1318,Z1318⟩,⟨(R u108 Z2217 108),(R Z5856 u126 126),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3127 63),Z6567,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4338,(R Z7575 u28 28),(R u79 Z658 79)⟩,⟨Z1494,(R (R Z5211 u84 84) u96 96),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6032,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,Z6735,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,Z6761,(R u65 Z19 65)⟩,⟨Z707,Z4446,(R Z7640 u28 28),Z707⟩,⟨Z1516,(R (R Z5266 u84 84) u96 96),Z1516,Z1516⟩,⟨(R u113 Z2534 113),(R Z6074 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3668,Z6884,(R Z189 u100 100)⟩,⟨Z875,Z4756,Z875,Z875⟩,⟨(R u36 Z1834 36),(R (R Z5408 u48 48) u86 86),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2744 113),Z6218,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3882,Z7104,(R u79 Z344 79)⟩,⟨(R u88 Z1158 88),(R Z4944 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u36 Z2036 36),(R Z5722 u96 96),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u106 Z3001 106),(R (R Z6466 u28 28) u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z539 79),Z4184,(R Z7275 u104 104),(R u79 Z539 79)⟩,⟨Z1339,Z5118,Z1339,Z1339⟩,⟨Z2300,Z5931,Z2300,Z2300⟩,⟨(R u63 Z3233 63),Z6626,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3510,Z6789,(R u1 Z36 1)⟩,⟨(R u15 Z726 15),(R Z4524 u96 96),(R Z7682 u28 28),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5306 u84 84) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2570 113),Z6106,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R Z6925 u104 104),(R u65 Z233 65)⟩,⟨Z925,(R Z4822 u48 48),Z925,Z925⟩,⟨Z1906,(R Z5510 u96 96),Z1906,Z1906⟩,⟨(R u63 Z2826 63),Z6258,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4028,Z7144,(R Z401 u104 104)⟩,⟨Z1257,(R Z5009 u96 96),Z1257,Z1257⟩,⟨(R u106 Z2113 106),Z5790,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3061 127),(R Z6507 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z593,(R (R Z4239 u48 48) u84 84),(R Z7346 u104 104),Z593⟩,⟨Z1390,Z5163,Z1390,Z1390⟩,⟨Z2344,(R Z5982 u28 28),Z2344,Z2344⟩,⟨(R u127 Z3254 127),Z6663,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3557,Z6829,(R u65 Z68 65)⟩,⟨(R u79 Z747 79),(R Z4608 u48 48),Z7738,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5331 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6143 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z271,Z3771,Z6988,Z271⟩,⟨Z973,Z4874,Z973,Z973⟩,⟨Z1937,(R Z5577 u48 48),Z1937,Z1937⟩,⟨(R (R Z2885 u24 24) u54 54),Z6311,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨Z459,Z4074,Z7193,Z459⟩,⟨Z1294,(R (R Z5053 u48 48) u126 126),Z1294,Z1294⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5827 u126 126),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u108 Z3107 108),(R Z6543 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z612,(R Z4284 u86 86),Z7434,Z612⟩,⟨Z1471,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1471,Z1471⟩,⟨(R u106 Z2385 106),Z6008,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3295 127),(R Z6719 u28 28),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,Z6855,(R u65 Z126 65)⟩,⟨(R u79 Z785 79),(R Z4696 u48 48),Z7784,(R u79 Z785 79)⟩,⟨Z1808,(R (R Z5362 u86 86) u126 126),Z1808,Z1808⟩,⟨(R Z2694 u100 100),Z6184,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z300,Z3860,Z7037,Z300⟩,⟨(R Z1071 u86 86),Z4907,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1980,(R Z5648 u48 48),Z1980,Z1980⟩,⟨(R u113 Z2946 113),Z6416,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u106 Z498 106),Z4130,(R Z7237 u28 28),(R u106 Z498 106)⟩,⟨Z1323,(R Z5076 u86 86),Z1323,Z1323⟩,⟨(R u108 Z2224 108),(R Z5861 u126 126),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3140 63),(R Z6576 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,(R Z4356 u48 48),Z7587,Z671⟩,⟨Z1499,(R (R Z5231 u48 48) u84 84),Z1499,Z1499⟩,⟨(R u49 Z2509 49),Z6040,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3378,Z6739,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,Z6768,(R u65 Z23 65)⟩,⟨Z712,Z4462,(R (R Z7645 u28 28) u104 104),Z712⟩,⟨Z1520,(R Z5282 u84 84),Z1520,Z1520⟩,⟨(R u113 Z2538 113),Z6079,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3680,Z6898,(R (R Z193 u84 84) u100 100)⟩,⟨Z887,(R Z4764 u48 48),Z887,Z887⟩,⟨Z1871,(R Z5415 u86 86),Z1871,Z1871⟩,⟨(R (R u118 Z2800 118) u126 126),Z6230,(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩⟩,⟨⟨Z366,Z3886,(R Z7109 u28 28),Z366⟩,⟨Z1181,(R (R Z4951 u86 86) u126 126),Z1181,Z1181⟩,⟨(R u36 Z2043 36),(R Z5730 u96 96),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u106 Z3011 106),(R Z6472 u28 28),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4191 u84 84) u86 86),(R Z7295 u28 28),(R u79 Z550 79)⟩,⟨(R Z1364 u28 28),(R Z5134 u48 48),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2326,Z5951,Z2326,Z2326⟩,⟨(R u63 Z3238 63),(R Z6639 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R Z6811 u104 104),(R u1 Z40 1)⟩,⟨(R u15 Z731 15),(R (R Z4537 u48 48) u96 96),Z7694,(R u15 Z731 15)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5310 u84 84),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6120,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨Z244,Z3735,Z6937,Z244⟩,⟨Z935,(R Z4838 u96 96),Z935,Z935⟩,⟨Z1919,(R Z5531 u126 126),Z1919,Z1919⟩,⟨(R u127 Z2841 127),(R Z6268 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4040,Z7171,(R u1 Z415 1)⟩,⟨Z1265,(R Z5025 u48 48),Z1265,Z1265⟩,⟨Z2135,(R Z5803 u48 48),Z2135,Z2135⟩,⟨Z3071,Z6519,Z3071,Z3071⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4250 u84 84) u126 126),(R Z7355 u104 104),(R u108 Z600 108)⟩,⟨Z1424,Z5178,Z1424,Z1424⟩,⟨Z2356,Z5990,Z2356,Z2356⟩,⟨(R u127 Z3258 127),Z6691,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z87,Z3575,Z6836,Z87⟩,⟨(R u79 Z751 79),(R Z4634 u48 48),(R Z7750 u104 104),(R u79 Z751 79)⟩,⟨(R Z1737 u42 42),(R Z5337 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2634 113),Z6154,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z277,Z3828,(R Z6994 u104 104),Z277⟩,⟨(R (R Z991 u24 24) u28 28),Z4880,(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨Z1955,(R (R Z5583 u48 48) u126 126),Z1955,Z1955⟩,⟨(R u118 Z2896 118),(R Z6322 u104 104),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R Z482 u42 42),Z4088,Z7216,(R Z482 u42 42)⟩,⟨Z1298,(R Z5059 u84 84),Z1298,Z1298⟩,⟨(R u106 Z2179 106),(R Z5833 u48 48),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3112,Z6548,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4300 u48 48) u86 86),Z7444,(R u15 Z632 15)⟩,⟨Z1480,(R (R Z5203 u84 84) u86 86),Z1480,Z1480⟩,⟨(R Z2398 u126 126),Z6019,(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨Z3317,(R Z6724 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,Z6860,(R u65 Z130 65)⟩,⟨(R u79 Z791 79),(R Z4716 u48 48),(R Z7820 u104 104),(R u79 Z791 79)⟩,⟨(R Z1813 u100 100),(R (R (R Z5369 u48 48) u86 86) u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6194,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z309 15),Z3864,Z7043,(R u15 Z309 15)⟩,⟨Z1081,(R Z4917 u48 48),Z1081,Z1081⟩,⟨Z2002,(R (R Z5659 u48 48) u96 96),Z2002,Z2002⟩,⟨(R u113 Z2955 113),Z6436,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z502,(R Z4146 u96 96),Z7245,Z502⟩,⟨Z1327,(R Z5082 u86 86),Z1327,Z1327⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5869 u48 48),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3165 127),Z6590,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z688,Z4374,(R Z7598 u104 104),Z688⟩,⟨Z1503,(R Z5241 u84 84),Z1503,Z1503⟩,⟨(R u49 Z2515 49),Z6052,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,Z6745,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,Z6778,(R u65 Z27 65)⟩,⟨Z716,(R Z4472 u96 96),(R Z7657 u28 28),Z716⟩,⟨(R (R Z1549 u96 96) u126 126),(R (R Z5288 u48 48) u84 84),(R (R Z1549 u96 96) u126 126),(R (R Z1549 u96 96) u126 126)⟩,⟨(R u49 Z2543 49),Z6090,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3690,Z6907,(R u1 Z206 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4775 u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1892,Z5429,Z1892,Z1892⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z6242,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨(R Z378 u24 24),Z3980,(R Z7117 u28 28),(R Z378 u24 24)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4975 u48 48),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2083,(R Z5740 u96 96),Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R Z6483 u28 28),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4202 u84 84),Z7304,(R u79 Z557 79)⟩,⟨Z1371,(R Z5142 u96 96),Z1371,Z1371⟩,⟨Z2330,Z5960,Z2330,Z2330⟩,⟨(R u63 Z3244 63),(R Z6644 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,(R Z6819 u28 28),(R u1 Z44 1)⟩,⟨(R u15 Z737 15),(R Z4542 u96 96),(R Z7712 u104 104),(R u15 Z737 15)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5314 u86 86),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨Z2594,Z6130,Z2594,Z2594⟩⟩,⟨⟨Z257,Z3741,(R Z6971 u28 28),Z257⟩,⟨Z961,(R Z4850 u96 96),Z961,Z961⟩,⟨Z1924,(R Z5540 u96 96),Z1924,Z1924⟩,⟨(R u127 Z2850 127),Z6280,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4052,Z7177,(R u65 Z440 65)⟩,⟨Z1277,Z5033,Z1277,Z1277⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5811 u48 48),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R (R Z3094 u28 28) u44 44),Z6530,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4259 u86 86),(R Z7380 u104 104),(R u108 Z604 108)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5188 u48 48),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R (R Z2369 u42 42) u48 48),Z5995,(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨(R u127 Z3263 127),Z6700,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,Z6844,(R u1 Z100 1)⟩,⟨(R u79 Z755 79),Z4676,Z7767,(R u79 Z755 79)⟩,⟨(R Z1761 u100 100),(R (R Z5341 u86 86) u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2647,Z6160,Z2647,Z2647⟩⟩,⟨⟨Z288,Z3832,Z7006,Z288⟩,⟨Z1025,Z4892,Z1025,Z1025⟩,⟨Z1959,(R Z5594 u48 48),Z1959,Z1959⟩,⟨Z2912,Z6338,Z2912,Z2912⟩⟩,⟨⟨Z486,Z4102,Z7224,Z486⟩,⟨Z1308,(R Z5065 u84 84),Z1308,Z1308⟩,⟨(R Z2211 u44 44),(R Z5837 u126 126),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u108 Z3116 108),Z6558,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4312 u86 86) u126 126),Z7458,(R u79 Z647 79)⟩,⟨Z1490,(R (R (R Z5207 u84 84) u86 86) u126 126),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6027,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3323,Z6730,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3641,(R Z6866 u104 104),(R u36 Z151 36)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4732 u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1819 36),(R Z5384 u86 86),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2719 49),Z6200,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3874,Z7052,(R u15 Z320 15)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z4928 u84 84),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R Z2024 u104 104),(R Z5683 u48 48),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2966,Z6448,Z2966,Z2966⟩⟩,⟨⟨Z506,Z4160,Z7254,Z506⟩,⟨Z1331,Z5102,Z1331,Z1331⟩,⟨(R u108 Z2275 108),Z5875,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3196,Z6600,Z3196,Z3196⟩⟩,⟨⟨Z694,Z4413,(R Z7614 u104 104),Z694⟩,⟨Z1508,(R (R Z5247 u84 84) u96 96),Z1508,Z1508⟩,⟨(R u113 Z2526 113),Z6062,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,(R Z6752 u28 28),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3436,(R Z6757 u104 104),(R u1 Z12 1)⟩,⟨Z703,Z4422,(R Z7634 u28 28),Z703⟩,⟨Z1513,(R (R Z5260 u84 84) u96 96),Z1513,Z1513⟩,⟨(R u113 Z2531 113),Z6068,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z172,Z3661,Z6878,Z172⟩,⟨(R u113 (R u65 Z856 65) 113),Z4745,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1828 36),(R Z5405 u86 86),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2738 113),(R Z6208 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3879,Z7097,(R u79 Z340 79)⟩,⟨(R Z1153 u24 24),(R (R Z4936 u84 84) u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u36 Z2031 36),(R (R Z5704 u48 48) u126 126),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z2991 u42 42),(R Z6456 u28 28),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4174 u48 48),(R Z7265 u104 104),(R u15 Z524 15)⟩,⟨Z1336,Z5113,Z1336,Z1336⟩,⟨(R u108 Z2287 108),Z5911,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3202 u54 54),Z6616,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,Z6784,(R u65 Z32 65)⟩,⟨Z721,(R Z4510 u126 126),(R (R Z7670 u28 28) u104 104),Z721⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5302 u84 84) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),Z6100,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3704,(R Z6920 u28 28),(R u65 Z226 65)⟩,⟨Z917,(R (R Z4795 u48 48) u86 86),Z917,Z917⟩,⟨Z1899,(R Z5504 u48 48),Z1899,Z1899⟩,⟨(R u63 Z2814 63),Z6252,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4008 u96 96),Z7134,(R u88 Z391 88)⟩,⟨Z1236,(R Z5001 u126 126),Z1236,Z1236⟩,⟨(R Z2107 u42 42),(R Z5750 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3051 127),Z6495,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4230 u84 84),(R Z7339 u28 28),(R (R Z589 u28 28) u44 44)⟩,⟨Z1383,Z5159,Z1383,Z1383⟩,⟨Z2341,Z5972,Z2341,Z2341⟩,⟨(R u127 Z3251 127),Z6659,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3542,(R Z6825 u28 28),(R u65 Z65 65)⟩,⟨(R u79 Z744 79),Z4592,Z7729,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5327 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z6139,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z267,Z3756,(R Z6979 u28 28),Z267⟩,⟨(R Z966 u84 84),Z4868,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,Z5563,Z1931,Z1931⟩,⟨(R (R Z2882 u24 24) u54 54),Z6298,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z450 65),Z4064,(R Z7190 u28 28),(R u65 Z450 65)⟩,⟨Z1287,Z5044,Z1287,Z1287⟩,⟨(R u106 Z2171 106),(R Z5824 u48 48),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3101,Z6539,Z3101,Z3101⟩⟩,⟨⟨(R u108 Z609 108),(R Z4267 u86 86),(R Z7425 u28 28),(R u108 Z609 108)⟩,⟨Z1447,(R (R Z5194 u84 84) u86 86),Z1447,Z1447⟩,⟨(R u106 Z2379 106),(R Z6004 u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3269 63),Z6714,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,Z6850,(R u65 Z116 65)⟩,⟨(R u15 Z763 15),Z4688,(R Z7778 u104 104),(R u15 Z763 15)⟩,⟨Z1783,(R Z5354 u86 86),Z1783,Z1783⟩,⟨(R u36 Z2666 36),Z6172,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R Z297 u86 86),Z3854,(R Z7019 u104 104),(R Z297 u86 86)⟩,⟨Z1048,(R (R Z4900 u48 48) u126 126),Z1048,Z1048⟩,⟨(R Z1972 u104 104),(R Z5639 u48 48),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2932 49),Z6406,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4118 u126 126),(R (R Z7231 u28 28) u104 104),(R u106 Z495 106)⟩,⟨Z1319,(R Z5071 u84 84),Z1319,Z1319⟩,⟨(R u108 Z2218 108),(R Z5857 u48 48),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3128 63),Z6568,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4346,(R Z7577 u28 28),(R u79 Z659 79)⟩,⟨Z1495,(R (R Z5218 u48 48) u84 84),Z1495,Z1495⟩,⟨(R u108 Z2492 108),Z6034,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3372,(R Z6736 u28 28),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3455,Z6763,(R u65 Z20 65)⟩,⟨Z708,Z4450,(R Z7642 u28 28),Z708⟩,⟨Z1517,(R (R (R Z5267 u84 84) u96 96) u126 126),Z1517,Z1517⟩,⟨(R u113 Z2535 113),(R Z6075 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3670,(R Z6889 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨Z876,(R Z4757 u96 96),Z876,Z876⟩,⟨(R u36 Z1837 36),(R (R Z5412 u48 48) u86 86),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2745 113),Z6220,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3883,Z7106,(R u79 Z346 79)⟩,⟨(R u88 Z1159 88),(R Z4947 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u36 Z2037 36),(R Z5726 u96 96),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u106 Z3005 106),(R (R Z6467 u28 28) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4186 u126 126),(R Z7277 u104 104),(R u79 Z543 79)⟩,⟨Z1340,(R Z5127 u96 96),Z1340,Z1340⟩,⟨Z2318,Z5938,Z2318,Z2318⟩,⟨(R u63 Z3234 63),Z6627,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3512,Z6790,(R u1 Z37 1)⟩,⟨(R u15 Z727 15),(R Z4532 u96 96),(R Z7686 u28 28),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5307 u48 48) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2571 113),Z6110,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3721,Z6929,(R u65 Z237 65)⟩,⟨Z926,Z4823,Z926,Z926⟩,⟨Z1911,(R Z5521 u96 96),Z1911,Z1911⟩,⟨(R u127 Z2834 127),Z6260,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z406,Z4032,(R Z7154 u104 104),Z406⟩,⟨Z1259,(R (R Z5011 u96 96) u126 126),Z1259,Z1259⟩,⟨(R u106 Z2115 106),(R Z5792 u48 48),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3062 127),(R Z6508 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z594,(R (R Z4240 u48 48) u84 84),Z7350,Z594⟩,⟨Z1392,Z5167,Z1392,Z1392⟩,⟨Z2345,(R Z5984 u28 28),Z2345,Z2345⟩,⟨(R u127 Z3255 127),Z6664,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3560,Z6830,(R u65 Z69 65)⟩,⟨(R u79 Z748 79),(R Z4620 u126 126),Z7740,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5332 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),(R Z6144 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z272,Z3773,Z6989,Z272⟩,⟨Z974,Z4877,Z974,Z974⟩,⟨Z1939,Z5579,Z1939,Z1939⟩,⟨(R u118 Z2886 118),Z6312,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z471,(R Z4078 u96 96),(R Z7195 u104 104),Z471⟩,⟨Z1295,Z5054,Z1295,Z1295⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5828 u48 48),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u108 Z3109 108),(R Z6544 u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z618,(R Z4292 u86 86),(R Z7437 u104 104),Z618⟩,⟨Z1473,(R (R Z5199 u84 84) u86 86),Z1473,Z1473⟩,⟨(R u106 Z2387 106),Z6015,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3296 127),Z6720,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R Z6856 u104 104),(R u65 Z127 65)⟩,⟨(R u79 Z786 79),(R Z4708 u126 126),Z7795,(R u79 Z786 79)⟩,⟨Z1810,(R (R Z5364 u86 86) u96 96),Z1810,Z1810⟩,⟨(R Z2695 u84 84),(R Z6186 u28 28),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u15 Z302 15),Z3861,Z7040,(R u15 Z302 15)⟩,⟨(R Z1072 u86 86),Z4909,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1989,(R (R Z5649 u48 48) u126 126),Z1989,Z1989⟩,⟨(R u113 Z2947 113),(R Z6422 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z499,Z4136,Z7238,Z499⟩,⟨Z1324,(R (R Z5077 u86 86) u96 96),Z1324,Z1324⟩,⟨(R u108 Z2225 108),(R Z5863 u48 48),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3162 127),Z6579,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z676,Z4362,(R Z7590 u104 104),Z676⟩,⟨Z1500,(R Z5232 u84 84),Z1500,Z1500⟩,⟨(R u49 Z2510 49),Z6042,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3380,Z6740,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,Z6770,(R u65 Z24 65)⟩,⟨Z713,(R Z4466 u126 126),(R Z7649 u28 28),Z713⟩,⟨Z1532,(R Z5283 u84 84),Z1532,Z1532⟩,⟨(R u113 Z2539 113),Z6080,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z194,Z3683,Z6901,Z194⟩,⟨Z888,(R Z4767 u126 126),Z888,Z888⟩,⟨Z1873,(R (R Z5417 u86 86) u126 126),Z1873,Z1873⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z6231,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨(R Z374 u24 24),Z3942,(R (R Z7111 u28 28) u104 104),(R Z374 u24 24)⟩,⟨(R u88 Z1218 88),(R Z4962 u48 48),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2046,(R (R Z5731 u96 96) u126 126),Z2046,Z2046⟩,⟨(R Z3013 u126 126),(R Z6478 u28 28),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4192 u84 84) u86 86),Z7296,(R u79 Z551 79)⟩,⟨(R Z1366 u28 28),(R Z5137 u126 126),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2327,Z5955,Z2327,Z2327⟩,⟨(R u63 Z3239 63),(R Z6640 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,Z6815,(R u1 Z41 1)⟩,⟨(R u15 Z732 15),(R (R Z4538 u48 48) u96 96),(R Z7698 u104 104),(R u15 Z732 15)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z5311 u84 84) u126 126),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2575 113),(R Z6124 u28 28),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z247,Z3737,(R Z6939 u104 104),Z247⟩,⟨Z940,Z4843,Z940,Z940⟩,⟨Z1920,(R Z5533 u96 96),Z1920,Z1920⟩,⟨(R u127 Z2846 127),Z6270,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4046 u126 126),Z7173,(R u1 Z426 1)⟩,⟨Z1267,Z5026,Z1267,Z1267⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5804,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3082,Z6520,Z3082,Z3082⟩⟩,⟨⟨(R u108 Z601 108),(R Z4254 u86 86),Z7359,(R u108 Z601 108)⟩,⟨Z1430,(R Z5179 u48 48),Z1430,Z1430⟩,⟨Z2357,Z5991,Z2357,Z2357⟩,⟨(R u127 Z3259 127),Z6692,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z88,Z3578,Z6838,Z88⟩,⟨(R u79 Z752 79),(R Z4636 u48 48),(R Z7751 u104 104),(R u79 Z752 79)⟩,⟨(R u106 Z1755 106),(R Z5338 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2635 113),Z6156,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z282,Z3829,Z6997,Z282⟩,⟨(R (R Z995 u24 24) u28 28),Z4881,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u118 Z1956 118),Z5584,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R u88 Z2898 88) 118),(R Z6323 u104 104),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R Z483 u42 42),Z4092,Z7217,(R Z483 u42 42)⟩,⟨Z1305,(R Z5061 u84 84),Z1305,Z1305⟩,⟨(R u106 Z2182 106),(R (R Z5834 u48 48) u126 126),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u108 Z3113 108),Z6554,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4306 u86 86),Z7445,(R u15 Z634 15)⟩,⟨Z1481,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1481,Z1481⟩,⟨Z2401,Z6020,Z2401,Z2401⟩,⟨Z3319,Z6725,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3632,Z6862,Z139⟩,⟨(R u79 Z793 79),(R (R Z4718 u48 48) u126 126),(R Z7827 u104 104),(R u79 Z793 79)⟩,⟨(R Z1814 u100 100),(R (R Z5370 u86 86) u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6195,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z315 15),Z3866,Z7044,(R u15 Z315 15)⟩,⟨Z1082,(R Z4920 u126 126),Z1082,Z1082⟩,⟨Z2015,(R (R Z5662 u96 96) u126 126),Z2015,Z2015⟩,⟨(R u113 Z2956 113),Z6438,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4148 u96 96),Z7247,(R u106 Z503 106)⟩,⟨Z1328,(R (R Z5084 u48 48) u86 86),Z1328,Z1328⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z5870 u48 48) u126 126),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3166 127),Z6591,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,Z4400,Z7602,Z689⟩,⟨Z1504,(R (R Z5243 u48 48) u84 84),Z1504,Z1504⟩,⟨(R u49 Z2518 49),(R Z6054 u28 28),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3397,Z6747,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,Z6780,(R u65 Z28 65)⟩,⟨Z717,Z4482,(R (R Z7660 u28 28) u104 104),Z717⟩,⟨(R (R (R Z1550 u86 86) u96 96) u126 126),(R Z5290 u84 84),(R (R (R Z1550 u86 86) u96 96) u126 126),(R (R (R Z1550 u86 86) u96 96) u126 126)⟩,⟨(R u49 Z2544 49),Z6091,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3697,Z6908,(R u1 Z207 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z4780 u48 48) u84 84),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1893,(R Z5439 u48 48),Z1893,Z1893⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z6244,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨(R Z379 u24 24),(R Z3984 u84 84),(R Z7121 u104 104),(R Z379 u24 24)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4977,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2095,(R (R Z5743 u48 48) u96 96),Z2095,Z2095⟩,⟨(R u63 Z3037 63),(R Z6484 u28 28),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z562,(R Z4204 u84 84),(R Z7332 u28 28),Z562⟩,⟨Z1375,(R (R Z5144 u48 48) u96 96),Z1375,Z1375⟩,⟨Z2331,Z5962,Z2331,Z2331⟩,⟨(R u63 Z3247 63),(R Z6650 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,(R Z6820 u28 28),(R u1 Z45 1)⟩,⟨(R u15 Z739 15),(R Z4544 u96 96),(R Z7714 u104 104),(R u15 Z739 15)⟩,⟨Z1659,(R Z5315 u86 86),Z1659,Z1659⟩,⟨(R u49 Z2595 49),Z6131,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z259,Z3742,(R Z6972 u28 28),Z259⟩,⟨Z962,(R Z4851 u96 96),Z962,Z962⟩,⟨Z1925,(R (R Z5541 u96 96) u126 126),Z1925,Z1925⟩,⟨(R u127 Z2852 127),Z6282,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4054 u84 84),(R Z7181 u104 104),(R u65 Z441 65)⟩,⟨Z1282,Z5034,Z1282,Z1282⟩,⟨(R u106 Z2167 106),(R Z5812 u48 48),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z3095 u28 28) u44 44),Z6534,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨Z605,(R Z4260 u86 86),Z7392,Z605⟩,⟨(R Z1443 u96 96),(R (R Z5189 u48 48) u126 126),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R Z2370 u42 42) u48 48),Z5996,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3264,Z6706,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3593,Z6845,(R u1 Z101 1)⟩,⟨(R u79 Z757 79),(R Z4678 u48 48),(R Z7769 u104 104),(R u79 Z757 79)⟩,⟨Z1765,(R Z5343 u86 86),Z1765,Z1765⟩,⟨(R u36 Z2655 36),Z6166,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z291,Z3842,(R Z7009 u104 104),Z291⟩,⟨Z1031,(R Z4893 u126 126),Z1031,Z1031⟩,⟨(R u118 Z1960 118),(R (R Z5604 u48 48) u96 96),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u49 Z2920 49),Z6339,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z488,Z4104,Z7226,Z488⟩,⟨Z1315,(R Z5067 u84 84),Z1315,Z1315⟩,⟨(R Z2212 u44 44),(R Z5853 u48 48),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3117 108),Z6559,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4326 u96 96),(R Z7470 u104 104),(R u79 Z648 79)⟩,⟨Z1491,(R Z5208 u84 84),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6028,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,Z6731,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z158,Z3644,(R Z6868 u104 104),Z158⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4735 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1821 36),(R (R Z5386 u48 48) u86 86),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6202,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3875,(R Z7056 u28 28),(R u79 Z328 79)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z4929 u84 84),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z2025 u104 104),Z5693,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2978,(R Z6450 u28 28),Z2978,Z2978⟩⟩,⟨⟨Z512,Z4168,Z7256,Z512⟩,⟨Z1332,Z5103,Z1332,Z1332⟩,⟨(R u108 Z2278 108),Z5879,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3198 u54 54),(R Z6603 u104 104),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z695,Z4414,(R Z7615 u104 104),Z695⟩,⟨Z1509,(R (R Z5254 u48 48) u84 84),Z1509,Z1509⟩,⟨(R u113 Z2527 113),Z6063,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3418,Z6753,Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32467 ok32467)
