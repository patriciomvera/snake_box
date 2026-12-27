import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s38809 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277113) (lf 134153237332036) (lf 90117)) (node (lf 778273) (lf 107214598225974) (lf 990882085223497764) (lf 778273)) (node (lf 8389042205) (lf 8053768216) (lf 8389042205) (lf 8389042205)) (node (lf 7449976939) (lf 9298239982621621616704) (lf 7449976939) (lf 7449976939))) (node (node (lf 22541129293831) (lf 3195235) (lf 7453223270889304653832) (lf 22541129293831)) (node (lf 1035927981531652258) (lf 138551552344150) (lf 97863783186482) (lf 1035927981531652258)) (node (lf 120410282221707) (lf 8043708243428550230044) (lf 120410282221707) (lf 120410282221707)) (node (lf 16309182643) (lf 1004384089891045384) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892722831) (lf 927820693310300176) (lf 9002758782482003574796) (lf 13892722831)) (node (lf 63225878437907) (lf 8855220860888101011472) (lf 63225878437907) (lf 63225878437907)) (node (lf 12617996332616565440534) (lf 6443155496) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8658067573) (lf 105013293121556) (lf 8658067573) (lf 8658067573))) (node (node (lf 3691192343) (lf 1080971123422527516) (lf 828743702544842772) (lf 3691192343)) (node (lf 101717107957911) (lf 981870486713761816) (lf 101717107957911) (lf 101717107957911)) (node (lf 876579) (lf 9298239976024551850036) (lf 876579) (lf 876579)) (node (lf 3293449) (lf 909820589593149482) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204359) (lf 3195205) (lf 1044957722653294666) (lf 1204359)) (node (lf 1826967) (lf 107214866939962) (lf 9002812839971183280166) (lf 1826967)) (node (lf 4362543137) (lf 85767678656540) (lf 4362543137) (lf 4362543137)) (node (lf 68727060930667) (lf 131955086458976) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2885787659) (lf 3375473) (lf 8560054936911655288840) (lf 2885787659)) (node (lf 10920940888539839889416) (lf 1135039060579942512) (lf 1044936275599589432) (lf 10920940888539839889416)) (node (lf 1695823) (lf 837765192095219752) (lf 1695823) (lf 1695823)) (node (lf 139104664461493) (lf 909832137216704520) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731956877) (lf 107212852920344) (lf 828739304498331660) (lf 9731956877)) (node (lf 8929061900174174208146) (lf 7084387473004291375120) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510733439131) (lf 7084387489496965791790) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056863) (lf 1004396186398179364) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345598996) (lf 13691805736) (lf 1044916484659019796) (lf 10330428900450345598996)) (node (lf 31339772813337) (lf 138546786926616) (lf 31339772813337) (lf 31339772813337)) (node (lf 1597603) (lf 1080963974181027894) (lf 1597603) (lf 1597603)) (node (lf 3293461) (lf 909832140035276850) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 127556167499880) (lf 4630618117)) (node (lf 12953329821) (lf 107215269593152) (lf 9002956955159259398182) (lf 12953329821)) (node (lf 1459221259480481796) (lf 8043591149838238384156) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943823) (lf 1080983764853276758) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624500363) (lf 3506553) (lf 990866690986770440) (lf 13624500363)) (node (lf 1400997) (lf 702640709391581200) (lf 1098979471933669432) (lf 1400997)) (node (lf 8781650092016033906830) (lf 981884780365135912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926621122665) (lf 1004393985764278284) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10403094675) (lf 119859854393368) (lf 6789140490831622602772) (lf 10403094675)) (node (lf 31339638464533) (lf 927853683088670736) (lf 31339638464533) (lf 31339638464533)) (node (lf 1567305453124927516) (lf 9297978767246163886132) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1958111) (lf 1044957720103157796) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 819750800632234030) (lf 8117333094534983532580) (lf 12550627467)) (node (lf 66524816023577) (lf 100062001020952) (lf 66524816023577) (lf 66524816023577)) (node (lf 134155989721252) (lf 981886979388653626) (lf 134155989721252) (lf 134155989721252)) (node (lf 3227941) (lf 1004411580903374904) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 9002641686692668473352) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 138552156905596) (lf 909820588183814186) (lf 88255274414891845003001860)) (node (lf 1630345) (lf 837755300651417628) (lf 1630345) (lf 1630345)) (node (lf 1990771) (lf 105012488036360) (lf 1990771) (lf 1990771))) (node (node (lf 13758505101) (lf 13691805731) (lf 666609715228344332) (lf 13758505101)) (node (lf 96218744414351) (lf 837748699420753936) (lf 8560280153176907939914) (lf 96218744414351)) (node (lf 12470512453668770955282) (lf 1080969471201902632) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255135803) (lf 1044957718492545036) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182728842672787832836) (lf 878301993364799516) (lf 765693305077186580) (lf 10182728842672787832836)) (node (lf 134702591025301) (lf 981863891657768976) (lf 134702591025301) (lf 134702591025301)) (node (lf 778331) (lf 112162266415156) (lf 778331) (lf 778331)) (node (lf 17249050817) (lf 1004423674323501094) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127537679366701088780) (lf 1135002774548742190) (lf 9002839860469435924516) (lf 85837127537679366701088780)) (node (lf 138001260109979) (lf 1080969471201902616) (lf 138001260109979) (lf 138001260109979)) (node (lf 15503777959) (lf 1135019269169315904) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 111055641018431) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155655) (lf 3277117) (lf 1004418178912763974) (lf 155655)) (node (lf 778263) (lf 1135007172595253302) (lf 1098968476817391652) (lf 778263)) (node (lf 1423205655862738972) (lf 1135026961187029016) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 7449960523) (lf 113263388655694) (lf 7449960523) (lf 7449960523))) (node (node (lf 22541666230281) (lf 3211625) (lf 738665112927502344) (lf 22541666230281)) (node (lf 31338833174565) (lf 119859854639194) (lf 9002920932959310135346) (lf 31338833174565)) (node (lf 8634058124478226456770) (lf 9298086840443081441308) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727597867109) (lf 860280996443275272) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892706439) (lf 107212048089104) (lf 8560054939110678544396) (lf 13892706439)) (node (lf 92487031319405306755432466) (lf 7600869285471334072336) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398278219) (lf 119853210615848) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389566557) (lf 1004418175557320724) (lf 8389566557) (lf 8389566557))) (node (node (lf 5838659591) (lf 1134996726765027356) (lf 81371108769812) (lf 5838659591)) (node (lf 135802102669463) (lf 1134992876326060056) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990885) (lf 837769592020877366) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 1044957720505810986) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3342661) (lf 1004423677276291154) (lf 1335435)) (node (lf 1318945) (lf 112163273834560) (lf 8560118003799113007142) (lf 1318945)) (node (lf 17248559289) (lf 85769960357916) (lf 17248559289) (lf 17248559289)) (node (lf 1639371844329750628) (lf 1135039061183922288) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 2885902347) (lf 3178869) (lf 7748434226463977652232) (lf 2885902347)) (node (lf 32438747488267) (lf 783705503086870544) (lf 8560181064089500958776) (lf 32438747488267)) (node (lf 5302181903) (lf 95663954444328) (lf 5302181903) (lf 5302181903)) (node (lf 2023543) (lf 1004423672310235144) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 107214463729688) (lf 1098955282677530636) (lf 10805715081)) (node (lf 31339638579237) (lf 837748701971038224) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003407790235) (lf 918839888777314350) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138689183988937637950) (lf 1004403882979688484) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269787) (lf 119857706909736) (lf 6567788577942053109796) (lf 1269787)) (node (lf 66524816023607) (lf 819754091852234776) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852597349) (lf 864793389479493690) (lf 7852597349) (lf 7852597349)) (node (lf 3473689) (lf 990896933328093234) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 1099005867393450088) (lf 9463472261)) (node (lf 319523) (lf 113263389466702) (lf 1044926380263669798) (lf 319523)) (node (lf 56630687948871) (lf 9297969746852769595420) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040714415) (lf 138546787385430) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887580933094851559428) (lf 3375485) (lf 9002902895471056437256) (lf 9887580933094851559428)) (node (lf 11409850508) (lf 7084252365015470014480) (lf 111057922768964) (lf 11409850508)) (node (lf 7584096273) (lf 1135007169977434152) (lf 7584096273) (lf 7584096273)) (node (lf 13872528070710259515448) (lf 1004400582834143244) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161207443) (lf 131954482479128) (lf 8117306064141126238228) (lf 14161207443)) (node (lf 7852171301) (lf 1080976070419546128) (lf 7852171301) (lf 7852171301)) (node (lf 16980353243) (lf 8855274923874838855732) (lf 16980353243) (lf 16980353243)) (node (lf 2105473) (lf 1098968476817285156) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 864786796906020910) (lf 801730898189238308) (lf 1286173)) (node (lf 105565532897460) (lf 864793387331960856) (lf 105565532897460) (lf 105565532897460)) (node (lf 7047274567) (lf 1080966172667281466) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 1004418177973239864) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 6567707497755597504520) (lf 9597689991)) (node (lf 1026919682161262724) (lf 1080977167783411747) (lf 7453376411968333201450) (lf 1026919682161262724)) (node (lf 1663051) (lf 864776896133988380) (lf 1663051) (lf 1663051)) (node (lf 7986896979) (lf 105014367084580) (lf 7986896979) (lf 7986896979))) (node (node (lf 13758603405) (lf 878287698908119056) (lf 6789140486433576091660) (lf 13758603405)) (node (lf 1433745) (lf 981863889644093456) (lf 1044956067077619804) (lf 1433745)) (node (lf 1728661) (lf 13690912808) (lf 1728661) (lf 1728661)) (node (lf 16980598971) (lf 1098955282677751820) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182836931263069331460) (lf 878307490923020316) (lf 9002776801278559600660) (lf 10182836931263069331460)) (node (lf 1098979476296319124) (lf 1134986279256850448) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827023) (lf 927840485727911988) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 1099000915765919782) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 112163273736244) (lf 990882084149559332) (lf 88521223348365)) (node (lf 1126004372998078618) (lf 13690912792) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 62129454227497) (lf 9298086860234290741312) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506479) (lf 115461539381316) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 286739) (lf 3375425) (lf 108864469827654) (lf 286739)) (node (lf 1319055) (lf 112163273785402) (lf 8117333095634495160358) (lf 1319055)) (node (lf 516155) (lf 131949449314328) (lf 516155) (lf 516155)) (node (lf 7181262891) (lf 119860458373206) (lf 7181262891) (lf 7181262891))) (node (node (lf 9740061028098481635332) (lf 3342697) (lf 747672309497905160) (lf 9740061028098481635332)) (node (lf 57728185999399) (lf 131954482479200) (lf 9003001997752602951730) (lf 57728185999399)) (node (lf 8634058124478159274122) (lf 8855419025868775440412) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936103172250681396) (lf 828737102455177224) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9346855575561) (lf 107212048171024) (lf 8560090967907697573900) (lf 9346855575561)) (node (lf 102816485367955) (lf 8855247882485865283600) (lf 102816485367955) (lf 102816485367955)) (node (lf 67626072694859) (lf 138546787385384) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224719069) (lf 1044957719029415956) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 100065692762246) (lf 107214463729704) (lf 9002902902068126203924) (lf 100065692762246)) (node (lf 7010591510958326464662) (lf 102258474024984) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990887) (lf 864791189785149494) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 1098971775352168490) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 1098993770618060882) (lf 7158066364012550996100)) (node (lf 6509830173) (lf 107215269314624) (lf 990883183661187110) (lf 6509830173)) (node (lf 581699) (lf 918829991964557340) (lf 581699) (lf 581699)) (node (lf 1957999) (lf 981897974907617358) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 3309941) (lf 828737102790721544) (lf 9597722763)) (node (lf 10994736874783047434250) (lf 864770297587499024) (lf 8560235107285029503032) (lf 10994736874783047434250)) (node (lf 131405532717255) (lf 864790088797028392) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147447) (lf 122604674187272) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 105564055535640) (lf 8560280119092047478796) (lf 3422724115)) (node (lf 3557187605) (lf 918839886764048400) (lf 3557187605) (lf 3557187605)) (node (lf 9224371956933029609626) (lf 1080976072432812078) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 1004411579561197604) (lf 2105567) (lf 2105567))) (node (node (lf 6107127819) (lf 131952334995496) (lf 8117315080136474017828) (lf 6107127819)) (node (lf 35737953542185) (lf 981883680853491736) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315693637) (lf 112162668986426) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 97863783407666) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3277139) (lf 5460866824533992112136) (lf 11074117765)) (node (lf 1368227) (lf 13690994723) (lf 7453286339975785627690) (lf 1368227)) (node (lf 12027664488512300269574) (lf 8855256896282189807644) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211053) (lf 119854821277786) (lf 7584211053) (lf 7584211053))) (node (node (lf 1206980094371930116) (lf 3383707) (lf 990866692060708872) (lf 1206980094371930116)) (node (lf 11142328850567594852390) (lf 8043483056850111528976) (lf 120953527566404) (lf 11142328850567594852390)) (node (lf 184725470445584) (lf 1080966172666970152) (lf 184725470445584) (lf 184725470445584)) (node (lf 2056315) (lf 76972189843468) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 89620666974236) (lf 6567788569145960087572) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 927820696129224720) (lf 101716973740197) (lf 101716973740197)) (node (lf 139103053766813) (lf 864790090273521716) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067521) (lf 1004400584578973734) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237069837) (lf 927848737299611694) (lf 9002812838871671652388) (lf 51129237069837)) (node (lf 12886417590) (lf 1080966172666970136) (lf 12886417590) (lf 12886417590)) (node (lf 6912794663) (lf 9298239979323086733370) (lf 6912794663) (lf 6912794663)) (node (lf 3424553) (lf 1044957721445335096) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 8559955857719852957704) (lf 11208351879)) (node (lf 56628540203047) (lf 119857706909782) (lf 9002920928561263624234) (lf 56628540203047)) (node (lf 12175328519692063694914) (lf 9298023790048298139676) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7718199347) (lf 14965833791) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 878297594512916496) (lf 8560027917512914272268) (lf 3154255887)) (node (lf 1581201) (lf 1134986279256391696) (lf 1581201) (lf 1581201)) (node (lf 2007261) (lf 13691191336) (lf 2007261) (lf 2007261)) (node (lf 16846250171) (lf 1004393986301149204) (lf 16846250171) (lf 16846250171))) (node (node (lf 99516339626117) (lf 927848736091652124) (lf 8560090972305744085012) (lf 99516339626117)) (node (lf 1499191) (lf 85764591550488) (lf 1499191) (lf 1499191)) (node (lf 843877) (lf 1080962874132316212) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 860288695306485802) (lf 3285391) (lf 3285391))) (node (node (lf 720662262378037388) (lf 98966986031156) (lf 7453376408669798318116) (lf 720662262378037388)) (node (lf 4362559517) (lf 13691191320) (lf 4362559517) (lf 4362559517)) (node (lf 13282160193960349040680) (lf 105561170034752) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3277107) (lf 120952655151172) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1099000917913403462) (lf 1204357)) (node (lf 1269903) (lf 102265520914490) (lf 801731997700866086) (lf 1269903)) (node (lf 1564859) (lf 819740897712603164) (lf 1564859) (lf 1564859)) (node (lf 16846250187) (lf 138552156323926) (lf 16846250187) (lf 16846250187))) (node (node (lf 79174032212100) (lf 3244397) (lf 9002758780282980319240) (lf 79174032212100)) (node (lf 57727112224777) (lf 138551552344160) (lf 891813885987291192) (lf 57727112224777)) (node (lf 13758972044) (lf 1134992876326617116) (lf 13758972044) (lf 13758972044)) (node (lf 16980549875) (lf 74773166587912) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140957193) (lf 107212048367632) (lf 7305739392490930634764) (lf 1140957193)) (node (lf 133603213598867) (lf 918834389205827600) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357961242) (lf 7084360467899201519662) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754468946140) (lf 1098959680724262932) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 31338296188949) (lf 105564055535656) (lf 8117513229723985657876) (lf 31338296188949)) (node (lf 9076653868811560468630) (lf 119852807553048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925315) (lf 1080976072969682998) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 105015306387506) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 120953527566399) (lf 2483101701)) (node (lf 4362346513) (lf 107215269396544) (lf 891803992932794406) (lf 4362346513)) (node (lf 1663171) (lf 7084360458003596869660) (lf 1663171) (lf 1663171)) (node (lf 7449731119) (lf 1135020364117311566) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 3408249) (lf 8560117987306438590472) (lf 11476787339)) (node (lf 15772016811) (lf 79171279847440) (lf 990893080339775544) (lf 15772016811)) (node (lf 1071978770998051014) (lf 1135006070465789992) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880247) (lf 860268902083624972) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422773267) (lf 13691805720) (lf 1098955282677858316) (lf 3422773267)) (node (lf 64324987412501) (lf 864770299735310352) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555816989) (lf 95665565466670) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056415) (lf 1004418176631062564) (lf 2056415) (lf 2056415))) (node (node (lf 12550643867) (lf 138549404860456) (lf 6567806592340562624548) (lf 12550643867)) (node (lf 66524279119913) (lf 1135006070465789976) (lf 66524279119913) (lf 66524279119913)) (node (lf 6778560549) (lf 1135019268766662714) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 1099000916571226162) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3408215) (lf 630578719186059272) (lf 1006706695)) (node (lf 55528894308389) (lf 13691543672) (lf 7748461266753439596586) (lf 55528894308389)) (node (lf 13893165191) (lf 918836589034422300) (lf 13893165191) (lf 13893165191)) (node (lf 13577380161132323242088) (lf 131949449314400) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13758472331) (lf 3506559) (lf 6051198665889813790732) (lf 13758472331)) (node (lf 11745452175) (lf 9297861653864642740240) (lf 134148204101700) (lf 11745452175)) (node (lf 63227757748243) (lf 927847081589604392) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389615675) (lf 945860934504169484) (lf 8389615675) (lf 8389615675))) (node (node (lf 29139004465171) (lf 810737553593761820) (lf 8560036929110215540756) (lf 29139004465171)) (node (lf 134702322573477) (lf 1080943082923016208) (lf 134702322573477) (lf 134702322573477)) (node (lf 139103053652125) (lf 864790092555223092) (lf 139103053652125) (lf 139103053652125)) (node (lf 8657969249) (lf 122606687125542) (lf 8657969249) (lf 8657969249))) (node (node (lf 1946329101) (lf 107214061436974) (lf 7748461263454904713252) (lf 1946329101)) (node (lf 3959775259) (lf 927847081589604376) (lf 3959775259) (lf 3959775259)) (node (lf 15638257831) (lf 981896881838440512) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 1099000916973879352) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 6272631650169745866760) (lf 13356032135)) (node (lf 100617059360903) (lf 131952334995542) (lf 9002839868166017318962) (lf 100617059360903)) (node (lf 120410416455883) (lf 1080976071224852508) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577880275) (lf 122610311200831) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723143) (lf 837759150552727568) (lf 747674508521160716) (lf 5301723143)) (node (lf 1466419) (lf 7600842263873569800208) (lf 1466419) (lf 1466419)) (node (lf 134155184259220) (lf 113256140750888) (lf 134155184259220) (lf 134155184259220)) (node (lf 68727732084829) (lf 1004400583371014164) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 810733704834072708) (lf 981891931620196380) (lf 7305739396888977145876) (lf 810733704834072708)) (node (lf 93696104730989123407855654) (lf 837755296490422296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 942183) (lf 1080962874132398132) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 122606955561002) (lf 3178761) (lf 3178761))) (node (node (lf 990878240020267148) (lf 107214464286772) (lf 8117477209723059650596) (lf 990878240020267148)) (node (lf 8389091357) (lf 1080977167783411736) (lf 8389091357) (lf 8389091357)) (node (lf 16175145191) (lf 1080969471202164800) (lf 16175145191) (lf 16175145191)) (node (lf 3359031) (lf 7248314431) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 134148203995204) (lf 155653)) (node (lf 516123) (lf 981891933365026870) (lf 9003001990056021557284) (lf 516123)) (node (lf 1423172670513905692) (lf 119853210615832) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 8255283307) (lf 1135012667536113728) (lf 8255283307) (lf 8255283307))) (node (node (lf 22541666164743) (lf 3309923) (lf 7748371176069194350600) (lf 22541666164743)) (node (lf 1035923583015338118) (lf 119859854442586) (lf 1098976173398458418) (lf 1035923583015338118)) (node (lf 129206375243915) (lf 927827291588378652) (lf 129206375243915) (lf 129206375243915)) (node (lf 9224480056519836713138) (lf 860277697908342792) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 927831143100301328) (lf 6789167508031340363788) (lf 11745222795)) (node (lf 92484965266054652776169490) (lf 783705508053106704) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12618104422856248672278) (lf 131948912230440) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889492573) (lf 122605479165972) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 5838675991) (lf 89620667629596) (lf 9002839851673342902292) (lf 5838675991)) (node (lf 135802102669491) (lf 85768349646872) (lf 135802102669491) (lf 135802102669491)) (node (lf 106994141370981130044981282) (lf 1135006070466347060) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 1004418177033715754) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335431) (lf 3227973) (lf 122609103372362) (lf 1335431)) (node (lf 1564815) (lf 1135009371618508858) (lf 828753595465138214) (lf 1564815)) (node (lf 8657575993) (lf 981870486713860124) (lf 8657575993) (lf 8657575993)) (node (lf 68727060930661) (lf 13691191392) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033271307) (lf 3441009) (lf 765686710691774472) (lf 5033271307)) (node (lf 10920940896786378440712) (lf 138551552344184) (lf 101162318069816) (lf 10920940896786378440712)) (node (lf 5302214727) (lf 864786790262095912) (lf 5302214727) (lf 5302214727)) (node (lf 16980549813) (lf 1004413776705437704) (lf 16980549813) (lf 16980549813))) (node (node (lf 9731956873) (lf 13086556184) (lf 9002839847275296391180) (lf 9731956873)) (node (lf 8929061901273685835922) (lf 918836588229115920) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139083) (lf 837765194645454894) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007735) (lf 860285396368900132) (lf 1007735) (lf 1007735))) (node (node (lf 10330428896601853558792) (lf 10939449384) (lf 9003056024455457079316) (lf 10330428896601853558792)) (node (lf 66524279136309) (lf 864786790262095896) (lf 66524279136309) (lf 66524279136309)) (node (lf 8929278100447367282850) (lf 1135007169977974838) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 1004413779524010034) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483200005) (lf 3211601) (lf 127558314983528) (lf 2483200005)) (node (lf 12953329809) (lf 1135012670153392192) (lf 8560280133385698639910) (lf 12953329809)) (node (lf 1459221259480481796) (lf 810733701276532764) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943791) (lf 1135026961187029078) (lf 16040943791) (lf 16040943791))) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 1044909887320522760) (lf 7453250302387237781643)) (node (lf 1400973) (lf 6420169578360718196752) (lf 1044943972181000260) (lf 1400973)) (node (lf 7584096335) (lf 100062001020968) (lf 7584096335) (lf 7584096335)) (node (lf 66528306077753) (lf 860280996711710732) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013707411) (lf 10939531288) (lf 738671707312914452) (lf 12013707411)) (node (lf 64325255864357) (lf 112159850414096) (lf 64325255864357) (lf 64325255864357)) (node (lf 1567320846287716380) (lf 7084387492795500675124) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1958079) (lf 105014367191076) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 878301994572759086) (lf 8560054952304818077732) (lf 14698111115)) (node (lf 66524279021593) (lf 1080963973643681816) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892455) (lf 981886979791339578) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 909832140437930040) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764852231) (lf 3391835) (lf 6051198663690790535176) (lf 4764852231)) (node (lf 10773348927598900822020) (lf 113262784593998) (lf 1044928579018194986) (lf 10773348927598900822020)) (node (lf 15637995657) (lf 9297996768450533867548) (lf 15637995657) (lf 15637995657)) (node (lf 7986913395) (lf 105012756471820) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537246853) (lf 89619861536784) (lf 666609717912698892) (lf 10537246853)) (node (lf 131403384971431) (lf 864770297587630096) (lf 1098989367538319434) (lf 131403384971431)) (node (lf 1089990970752647314) (lf 105561169854504) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599027) (lf 105012756578316) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182836931263069331474) (lf 837759151358033948) (lf 7453250299084138692628) (lf 10182836931263069331474)) (node (lf 134702322458773) (lf 9298140877041540218896) (lf 134702322458773) (lf 134702322458773)) (node (lf 778327) (lf 1080976072835465268) (lf 778327) (lf 778327)) (node (lf 17248952513) (lf 1044957720237375526) (lf 17248952513) (lf 17248952513))) (node (node (lf 86322065875085) (lf 1135014320159031342) (lf 891802890871013412) (lf 86322065875085)) (node (lf 138001260044443) (lf 105561169854488) (lf 138001260044443) (lf 138001260044443)) (node (lf 9076870068535266164902) (lf 927847082797678656) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359023) (lf 111063492804676) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286727) (lf 3309885) (lf 1004423676470984774) (lf 286727)) (node (lf 86441664369572614215221262) (lf 864793393975787578) (lf 6789167522324991524902) (lf 86441664369572614215221262)) (node (lf 1423205656265392156) (lf 131948912312344) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 7449960491) (lf 1080977173957705806) (lf 7449960491) (lf 7449960491))) (node (node (lf 79790579942186610048679940) (lf 3228009) (lf 9002749773083725561864) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 1135026963804553306) (lf 8560235103986494619698) (lf 22542605918217)) (node (lf 8043708269824413548682) (lf 85768350122012) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727597867061) (lf 1004396184519131144) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892968591) (lf 981874338628845584) (lf 9002776796880513089548) (lf 13892968591)) (node (lf 102816619602099) (lf 810727103535677456) (lf 102816619602099) (lf 102816619602099)) (node (lf 67626206978131) (lf 1135026961187029032) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389501021) (lf 990873288056496148) (lf 8389501021) (lf 8389501021))) (node (node (lf 5838921751) (lf 1135014318951071772) (lf 1098959680724041748) (lf 5838921751)) (node (lf 100617327796375) (lf 95660598951960) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876163) (lf 8855274924974350483510) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 105014769844266) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3162439) (lf 1044957723190165586) (lf 1597579)) (node (lf 2214830105) (lf 927847087293972544) (lf 828753598149492774) (lf 2214830105)) (node (lf 1153027620231119008) (lf 1134992876326158364) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1639378441600868458) (lf 138552156323960) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 5033385995) (lf 3195253) (lf 8560090965708674318344) (lf 5033385995)) (node (lf 58827831894059) (lf 810727101253746704) (lf 891813888537444408) (lf 58827831894059)) (node (lf 61028197556295) (lf 95665565057064) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147507) (lf 1044940126038065160) (lf 8121147507) (lf 8121147507))) (node (node (lf 720655664502898824) (lf 102265520603160) (lf 9002902897670079692812) (lf 720655664502898824)) (node (lf 31339638579221) (lf 8855274904083629555728) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029675210) (lf 864786794020339758) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 105014366863396) (lf 2105595) (lf 2105595))) (node (node (lf 3959660571) (lf 119859854393384) (lf 6789149506826970382372) (lf 3959660571)) (node (lf 31339772715033) (lf 837768490630152216) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047258181) (lf 8855301948771138011194) (lf 7047258181) (lf 7047258181)) (node (lf 3490073) (lf 1044940128856637490) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3342673) (lf 134153237332076) (lf 10000343173)) (node (lf 352291) (lf 13691543638) (lf 9003056034351061729318) (lf 352291)) (node (lf 47834057990151) (lf 6863008536317934354460) (lf 47834057990151) (lf 47834057990151)) (node (lf 8855513644349823500462) (lf 131949449314390) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1206973497100812292) (lf 3391869) (lf 9002920909869565952008) (lf 1206973497100812292)) (node (lf 1433647) (lf 918820095554453520) (lf 1044950569250865220) (lf 1433647)) (node (lf 184725470445646) (lf 864793387331960872) (lf 184725470445646) (lf 184725470445646)) (node (lf 13872496543863466164280) (lf 860288693293219852) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013756563) (lf 10939727896) (lf 8560027921910960783380) (lf 12013756563)) (node (lf 7852171285) (lf 112159850692624) (lf 7852171285) (lf 7852171285)) (node (lf 14832853149) (lf 9297996781644673400884) (lf 14832853149) (lf 14832853149)) (node (lf 8658067577) (lf 1099000915631702052) (lf 8658067577) (lf 8658067577))) (node (node (lf 15944730714125) (lf 878307492130979886) (lf 8117369123332002562084) (lf 15944730714125)) (node (lf 105565532897460) (lf 112162668757016) (lf 105565532897460) (lf 105565532897460)) (node (lf 7047274535) (lf 102262635233338) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 990896933730746424) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3244381) (lf 6789068426640514777096) (lf 10134560903)) (node (lf 1368103) (lf 1080977171206242382) (lf 7748542331546732412970) (lf 1368103)) (node (lf 58829979639883) (lf 864776896805077020) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986896947) (lf 122606687084582) (lf 7986896947) (lf 7986896947))) (node (node (lf 7526974222789667537028) (lf 89619861667856) (lf 738667309266403340) (lf 7526974222789667537028)) (node (lf 1974447) (lf 79171279978512) (lf 9003056064037875679324) (lf 1974447)) (node (lf 16443482323) (lf 119860458373160) (lf 16443482323) (lf 16443482323)) (node (lf 16846315739) (lf 1099000914021089292) (lf 16846315739) (lf 16846315739))) (node (node (lf 99516339626131) (lf 112161126055964) (lf 6789203541226405904404) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 1080943083460100112) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8657838173) (lf 8855364995867386429492) (lf 8657838173) (lf 8657838173)) (node (lf 3195139) (lf 860285396771553322) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682645) (lf 927848737702264884) (lf 1044925280483311652) (lf 121506840682645)) (node (lf 1126004372998013082) (lf 119860458373144) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66527500738601) (lf 981890277923536960) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522863) (lf 115455096930372) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 122608834936902) (lf 77978150488493595035746308)) (node (lf 1564833) (lf 102265520832570) (lf 8560054953404329705510) (lf 1564833)) (node (lf 516151) (lf 1135039055815114776) (lf 516151) (lf 516151)) (node (lf 109412288176133265261412394) (lf 13690994774) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9740061028098951421956) (lf 3391851) (lf 8117315064743311228936) (lf 9740061028098951421956)) (node (lf 57727112241161) (lf 10939727968) (lf 1044932977333436466) (lf 57727112241161)) (node (lf 121509793849485) (lf 981870488727535644) (lf 121509793849485) (lf 121509793849485)) (node (lf 13724918087124272316468) (lf 860288693024784392) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1140973581) (lf 1080953530431176720) (lf 801717706734059532) (lf 1140973581)) (node (lf 133603213615283) (lf 810727105817378832) (lf 133603213615283) (lf 133603213615283)) (node (lf 50033349713947) (lf 131949449314344) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606975708) (lf 105013293449236) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 13745439023113) (lf 102265520603176) (lf 8117477200926966628372) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 105557411561496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892547) (lf 864791192066850870) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 1099000916034355242) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1089541) (lf 3293511) (lf 1098993765584724050) (lf 1089541)) (node (lf 2214797329) (lf 981890282822516800) (lf 1044926379994939430) (lf 2214797329)) (node (lf 614467) (lf 783712103512260636) (lf 614467) (lf 614467)) (node (lf 7584211023) (lf 8855419053356566134862) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403029131) (lf 3342709) (lf 7305739390291907379208) (lf 10403029131)) (node (lf 10994736881380117200906) (lf 112159849906192) (lf 945857084065988664) (lf 10994736881380117200906)) (node (lf 113813078204559) (lf 112162266054696) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896983) (lf 1098983321566609416) (lf 7986896983) (lf 7986896983))) (node (node (lf 5570207763) (lf 105557613084696) (lf 990868891083964428) (lf 5570207763)) (node (lf 7852171315) (lf 7600923328666862616592) (lf 7852171315) (lf 7852171315)) (node (lf 9224371956382669815962) (lf 95663954772014) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 909832139095752740) (lf 2105535) (lf 2105535))) (node (node (lf 6107389979) (lf 131954482479144) (lf 8560036937906308562980) (lf 6107389979)) (node (lf 35737953542169) (lf 98962489376792) (lf 35737953542169) (lf 35737953542169)) (node (lf 7315693605) (lf 112162669068346) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 122607492759602) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074183301) (lf 3293523) (lf 6051162634893771505672) (lf 11074183301)) (node (lf 1400995) (lf 13691543648) (lf 9002812842170206535722) (lf 1400995)) (node (lf 12027736546106338197510) (lf 819740902141902876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211049) (lf 1080983765390327898) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731940491) (lf 3408255) (lf 1044909887589253128) (lf 9731940491)) (node (lf 11142328850567594852366) (lf 702640713149677584) (lf 1098999263142838340) (lf 11142328850567594852366)) (node (lf 1728595) (lf 102262634922024) (lf 1728595) (lf 1728595)) (node (lf 8389615731) (lf 122604942295052) (lf 8389615731) (lf 8389615731))) (node (node (lf 1220629) (lf 107212853018652) (lf 6789149498030877360148) (lf 1220629)) (node (lf 101716973740181) (lf 9298086833846011674640) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980353229) (lf 8043645206227906461748) (lf 16980353229) (lf 16980353229)) (node (lf 8658034801) (lf 860288695038050342) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830101) (lf 107214061355054) (lf 828752495953510436) (lf 2214830101)) (node (lf 12886417588) (lf 102262634922008) (lf 12886417588) (lf 12886417588)) (node (lf 16040927463) (lf 1135009369001230394) (lf 16040927463) (lf 16040927463)) (node (lf 3457321) (lf 105015709368376) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 666607518889443336) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 119859854393430) (lf 1098971775352274986) (lf 88859811084653856798556166)) (node (lf 12175256455500754599946) (lf 112160655720476) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577896691) (lf 12818571332) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301739535) (lf 810737552788455440) (lf 738667311950757900) (lf 5301739535)) (node (lf 1974465) (lf 6641611572038928285712) (lf 1974465) (lf 1974465)) (node (lf 1810581) (lf 138552156323880) (lf 1810581) (lf 1810581)) (node (lf 16846119099) (lf 860280997248581652) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312389) (lf 89620667351068) (lf 801722104780570644) (lf 10537312389)) (node (lf 31339772796967) (lf 783712100156669976) (lf 31339772796967) (lf 31339772796967)) (node (lf 876645) (lf 1135006070466068532) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 1004403883382341674) (lf 3293443) (lf 3293443))) (node (node (lf 8117288054694580748428) (lf 107214464090164) (lf 8117459195324550135844) (lf 8117288054694580748428)) (node (lf 8389140539) (lf 138552156323864) (lf 8389140539) (lf 8389140539)) (node (lf 13282196222757368004648) (lf 1135012667535835200) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309875) (lf 122610311200836) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1004418179181199434) (lf 1335429)) (node (lf 1564827) (lf 1080966176089964602) (lf 7453286337776762372134) (lf 1564827)) (node (lf 1564855) (lf 837755296490520604) (lf 1564855) (lf 1564855)) (node (lf 16846250155) (lf 119860458422362) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3309933) (lf 6789167505832317108232) (lf 1138699)) (node (lf 57728185999369) (lf 131952335061104) (lf 909828284765208632) (lf 57728185999369)) (node (lf 120960038027404) (lf 1080949680529866780) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104664576181) (lf 122604673859592) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2214731789) (lf 1134996725959720976) (lf 7453313345080875483148) (lf 2214731789)) (node (lf 6863008549520194945170) (lf 819734302790434832) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357895706) (lf 8855247898978539700270) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105000128732) (lf 1099000914557960212) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 31337759285257) (lf 105557613084712) (lf 8560280123490093989908) (lf 31337759285257)) (node (lf 1515577) (lf 6442778648) (lf 1515577) (lf 1515577)) (node (lf 1925283) (lf 112162400829494) (lf 1925283) (lf 1925283)) (node (lf 3195157) (lf 122607492431922) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3260747) (lf 120953527591004) (lf 4630585349)) (node (lf 6509830161) (lf 1080969474624847936) (lf 909818391442309158) (lf 6509830161)) (node (lf 1728707) (lf 918833290499489820) (lf 1728707) (lf 1728707)) (node (lf 16175194347) (lf 1080977168320561230) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624270987) (lf 3424633) (lf 828737105475076104) (lf 13624270987)) (node (lf 12550758539) (lf 1080943082922508304) (lf 9003002001051137835064) (lf 12550758539)) (node (lf 999912930287337614) (lf 837769590141796392) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577781943) (lf 1004384090159480844) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570256915) (lf 113262784528408) (lf 6125057704176870785044) (lf 5570256915)) (node (lf 3825639461) (lf 8855301925681393827856) (lf 3825639461) (lf 3825639461)) (node (lf 68725718605853) (lf 1080959576134516782) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 990896932388569124) (lf 2056383) (lf 2056383))) (node (node (lf 14698127515) (lf 138551552344104) (lf 6789167521225479897124) (lf 14698127515)) (node (lf 66524279119897) (lf 864791188308672536) (lf 66524279119897) (lf 66524279119897)) (node (lf 16443580645) (lf 927843784262795322) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 105015709040696) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543577607) (lf 3424599) (lf 8117197971152999383048) (lf 1543577607)) (node (lf 10773132748219717271556) (lf 13691805816) (lf 8560118005998136262698) (lf 10773132748219717271556)) (node (lf 15503777927) (lf 7600896313666168111132) (lf 15503777927) (lf 15503777927)) (node (lf 16175194345) (lf 1135039055815114848) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731940485) (lf 3539327) (lf 6272559594774731063308) (lf 9731940485)) (node (lf 16040452267) (lf 783705503087001616) (lf 8560280150977884684358) (lf 16040452267)) (node (lf 12470512453668972421186) (lf 105558888153128) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255332411) (lf 1004418175020449804) (lf 8255332411) (lf 8255332411))) (node (node (lf 15944596496389) (lf 810733699330375708) (lf 747678909252026388) (lf 15944596496389)) (node (lf 134702322573461) (lf 1134986279256768528) (lf 134702322573461) (lf 134702322573461)) (node (lf 1135028616763637916) (lf 9298023803242437673012) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8657969217) (lf 1004411579695415334) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129237020685) (lf 1080959579020197934) (lf 8117396144929766834212) (lf 51129237020685)) (node (lf 94905178124557991190806554) (lf 105558888153112) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16040911047) (lf 112163071721536) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 108864469516356) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 6567779555349635563528) (lf 7305658333200028598407)) (node (lf 127005875364007) (lf 131954482479190) (lf 945853783786160178) (lf 127005875364007)) (node (lf 129206509478091) (lf 112160655999004) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880243) (lf 127558314950719) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 864780748316999696) (lf 8117315066942334484492) (lf 5301985295)) (node (lf 63225610018867) (lf 783705505771405328) (lf 63225610018867) (lf 63225610018867)) (node (lf 65426781003847) (lf 1080977167783411752) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615733) (lf 828743699524943892) (lf 8389615733) (lf 8389615733))) (node (node (lf 1237015) (lf 89620667432988) (lf 7453313349478921994260) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 864776894657298456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843843) (lf 98964100350004) (lf 843843) (lf 843843)) (node (lf 3211529) (lf 891817740988891178) (lf 3211529) (lf 3211529))) (node (node (lf 990879889489035404) (lf 1135014320561684532) (lf 8560199067492894195748) (lf 990879889489035404)) (node (lf 4362510365) (lf 113257751363608) (lf 4362510365) (lf 4362510365)) (node (lf 16175145189) (lf 105561170116672) (lf 16175145189) (lf 16175145189)) (node (lf 3424567) (lf 12818677828) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3178813) (lf 134155384815684) (lf 286725)) (node (lf 188431) (lf 100066497658934) (lf 1044925280752042020) (lf 188431)) (node (lf 1423205656265441332) (lf 1080983764853276696) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 7315742795) (lf 113263388573774) (lf 7315742795) (lf 7315742795))) (node (node (lf 22541129293829) (lf 3342691) (lf 8117306057544056471560) (lf 22541129293829)) (node (lf 1035927981061849222) (lf 1080983768276009050) (lf 891810590002561074) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 8855364982673246896156) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007157) (lf 1004392885984198664) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 927848735286345744) (lf 765688907030675468) (lf 13892706443)) (node (lf 92487031319406406334308386) (lf 7084360451406527102992) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12618104422856248573974) (lf 8053768232) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329366109) (lf 1004411578487455764) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691175955) (lf 107212853674012) (lf 990873288056537108) (lf 3691175955)) (node (lf 101717107859607) (lf 1080949679992307736) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 7084387493895012302902) (lf 1892581) (lf 1892581)) (node (lf 3457291) (lf 1004423674591936554) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1597575) (lf 3260741) (lf 1098989367538212938) (lf 1597575)) (node (lf 1826959) (lf 1135014320964337722) (lf 7453313359374526644262) (lf 1826959)) (node (lf 11806492703664705568800) (lf 85768349745180) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13429788193594314408036) (lf 138552156323936) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885804043) (lf 3457393) (lf 9002776794681489833992) (lf 2885804043)) (node (lf 10920940896786378424328) (lf 702640708586242064) (lf 1098979471933341752) (lf 10920940896786378424328)) (node (lf 7449731147) (lf 112161863352360) (lf 7449731147) (lf 7449731147)) (node (lf 16443547829) (lf 945860934235734024) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731940489) (lf 95668450738200) (lf 1044912086343778316) (lf 9731940489)) (node (lf 1482805) (lf 837748701299949584) (lf 1482805) (lf 1482805)) (node (lf 121510733373595) (lf 8855274920576303972398) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 1004400584444756004) (lf 974959) (lf 974959))) (node (node (lf 10330428900450345598984) (lf 5771911208) (lf 1098959680724369428) (lf 10330428900450345598984)) (node (lf 35737953558569) (lf 95663954444312) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876069) (lf 918839889582620730) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 945860937054306354) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 1099005865245966440) (lf 4630683653)) (node (lf 105563922071696) (lf 1135014321366990912) (lf 990883184735125542) (lf 105563922071696)) (node (lf 1459221259480481796) (lf 8855247889082935050268) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911055) (lf 131948912312406) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 3187075) (lf 74774039003144) (lf 1155085)) (node (lf 11476967565) (lf 6641530507245635469328) (lf 108858899480644) (lf 11476967565)) (node (lf 6510206993) (lf 1080963973643681832) (lf 6510206993) (lf 6510206993)) (node (lf 13872528070710259515496) (lf 1004396184787566604) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161191059) (lf 13087014936) (lf 7305649324896429572116) (lf 14161191059)) (node (lf 64325255864341) (lf 981896878617214992) (lf 64325255864341) (lf 64325255864341)) (node (lf 1567320846489067548) (lf 918836590645035060) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1827007) (lf 122606553235492) (lf 1827007) (lf 1827007))) (node (node (lf 14698373275) (lf 837765199141748782) (lf 765702103854563364) (lf 14698373275)) (node (lf 94300641436780481776877608) (lf 100063611633688) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 7449944167) (lf 981886981401952314) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 1004413779926663224) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764917767) (lf 3440987) (lf 6124985639985762959368) (lf 4764917767)) (node (lf 12148056197) (lf 113260637192270) (lf 93465736675370) (lf 12148056197)) (node (lf 1908873) (lf 918839887569354780) (lf 1908873) (lf 1908873)) (node (lf 7852679251) (lf 122605479125012) (lf 7852679251) (lf 7852679251))) (node (node (lf 112710479093893) (lf 107212047581200) (lf 9002677717688710758412) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 112159850037264) (lf 9003056058540317540434) (lf 8781505959233624260750)) (node (lf 1810643) (lf 1135012667535654952) (lf 1810643) (lf 1810643)) (node (lf 16980599019) (lf 122604942622732) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182836929063844724740) (lf 878304192388087836) (lf 8117333085738890510356) (lf 10182836929063844724740)) (node (lf 828761849185206420) (lf 1080943082923098128) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 778319) (lf 112162266611764) (lf 778319) (lf 778319)) (node (lf 141304157569216) (lf 122606687453222) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 121506572230805) (lf 837768491234181172) (lf 909817289648930852) (lf 121506572230805)) (node (lf 855786745484361882) (lf 1135012667535654936) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1908841) (lf 8855365002464456196160) (lf 1908841) (lf 1908841)) (node (lf 3440943) (lf 111057050353732) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 155659) (lf 3326269) (lf 1044943978019749958) (lf 155659)) (node (lf 1319067) (lf 878307492936286266) (lf 765703200681836582) (lf 1319067)) (node (lf 1564735) (lf 8053850136) (lf 1564735) (lf 1564735)) (node (lf 8255266891) (lf 113263388852302) (lf 8255266891) (lf 8255266891))) (node (node (lf 9739988966106397196292) (lf 3260777) (lf 6272640657369000624136) (lf 9739988966106397196292)) (node (lf 57727112241189) (lf 1135026965952036954) (lf 945853785531105330) (lf 57727112241189)) (node (lf 8634004080183119200394) (lf 1080949679992782876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13724936103172250681444) (lf 860285394489851912) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7600842263877932630150) (lf 981891930814890000) (lf 6789203536828359393292) (lf 7600842263877932630150)) (node (lf 100617462112403) (lf 8043591143241168617488) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133398278171) (lf 131948912312360) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658419804) (lf 1004423673115541524) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159251) (lf 95668450738216) (lf 8117459186528457113620) (lf 12282159251)) (node (lf 135801968418983) (lf 98959536488472) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876131) (lf 9297996782744185028662) (lf 1876131) (lf 1876131)) (node (lf 3260685) (lf 122606955888682) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3211591) (lf 115455969452114) (lf 1335443)) (node (lf 2214830097) (lf 927848738507571264) (lf 9002839861568947552294) (lf 2214830097)) (node (lf 1597507) (lf 6641611578635998052380) (lf 1597507) (lf 1597507)) (node (lf 1639378441399517284) (lf 981897974504931406) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5033517067) (lf 3228021) (lf 801715507710803976) (lf 5033517067)) (node (lf 10994520702000933650442) (lf 819734300642705424) (lf 8560199078488010473528) (lf 10994520702000933650442)) (node (lf 43435743043599) (lf 819754091852234792) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147495) (lf 1044957718224109576) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 107214866432024) (lf 9002920912068589207564) (lf 1204243)) (node (lf 64325255864371) (lf 837748703581650960) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191345281055680184474) (lf 927853685101936686) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 122606552907812) (lf 2105591) (lf 2105591))) (node (node (lf 6107144219) (lf 10939531304) (lf 747687702660694052) (lf 6107144219)) (node (lf 66524279136297) (lf 864790088797028376) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047258149) (lf 864793391090106426) (lf 7047258149) (lf 7047258149)) (node (lf 3522841) (lf 1044957721042681906) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074084997) (lf 3162451) (lf 134148204101727) (lf 11074084997)) (node (lf 417827) (lf 13691805782) (lf 1098969576329019430) (lf 417827)) (node (lf 56630687883271) (lf 7084369465202851627036) (lf 56630687883271) (lf 56630687883271)) (node (lf 1974385) (lf 1135039055815114838) (lf 1974385) (lf 1974385))) (node (node (lf 1206980094371930122) (lf 3416479) (lf 9002956938666584981512) (lf 1206980094371930122)) (node (lf 25841409253391) (lf 7600761199080276983824) (lf 115455969345604) (lf 25841409253391)) (node (lf 184724396556304) (lf 112162668757032) (lf 184724396556304) (lf 184724396556304)) (node (lf 13872528070710259417144) (lf 1004403881369075724) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161240211) (lf 13087211544) (lf 738671709997269012) (lf 14161240211)) (node (lf 64324987297813) (lf 1135019265948090384) (lf 64324987297813) (lf 64324987297813)) (node (lf 139103053766861) (lf 918839889179967540) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658067569) (lf 1004396186532397094) (lf 8658067569) (lf 8658067569))) (node (node (lf 1946378261) (lf 112161864310830) (lf 8560090981101837107236) (lf 1946378261)) (node (lf 105565532897460) (lf 981886979388424216) (lf 105565532897460) (lf 105565532897460)) (node (lf 7449927751) (lf 1135009369001033786) (lf 7449927751) (lf 7449927751)) (node (lf 3309863) (lf 1044940129259290680) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3277149) (lf 666607516205088776) (lf 11208302727)) (node (lf 30239724216359) (lf 1080977173353726030) (lf 8560199070791429079082) (lf 30239724216359)) (node (lf 50033081278475) (lf 8855301932278463594524) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255332435) (lf 122607895044152) (lf 8255332435) (lf 8255332435))) (node (node (lf 1171471) (lf 107212047712272) (lf 7305649320498383061004) (lf 1171471)) (node (lf 12953444497) (lf 1080943082922639376) (lf 1099005860212736104) (lf 12953444497)) (node (lf 14832787605) (lf 13690994728) (lf 14832787605) (lf 14832787605)) (node (lf 16846315707) (lf 860277698713649172) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312403) (lf 112163273539612) (lf 801722102096216084) (lf 10537312403)) (node (lf 1098977826827436180) (lf 9298239956233342550032) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510321697) (lf 927840487338524724) (lf 6510321697) (lf 6510321697)) (node (lf 3219847) (lf 1004400584847409194) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682637) (lf 107214464008244) (lf 90167201792036) (lf 121506840682637)) (node (lf 9224227823600260169882) (lf 13690994712) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66528037642281) (lf 105559559422016) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162419) (lf 122609640030276) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1098987173548294214) (lf 1106053)) (node (lf 1826977) (lf 107214866661434) (lf 765703203366191142) (lf 1826977)) (node (lf 516143) (lf 138546787581976) (lf 516143) (lf 516143)) (node (lf 16040943819) (lf 131955086458966) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731907719) (lf 3178861) (lf 8560036922513145774088) (lf 9731907719)) (node (lf 31338833158153) (lf 13087211616) (lf 9003056040948131495986) (lf 31338833158153)) (node (lf 14765629642) (lf 1080949679992864796) (lf 14765629642) (lf 14765629642)) (node (lf 13724936101522781798452) (lf 1004403881100640264) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1140973577) (lf 1080971122617221136) (lf 9002812825677532119052) (lf 1140973577)) (node (lf 102816619585683) (lf 9297969740255699828752) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626072694811) (lf 1135039055815114792) (lf 67626072694811) (lf 67626072694811)) (node (lf 140754468946164) (lf 122605479493652) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 31337759301653) (lf 107214866432040) (lf 909808495837659156) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 13690535960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892515) (lf 9298023804341949300790) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 860288695843356722) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3342663) (lf 1099000918718709842) (lf 872488965)) (node (lf 4362346521) (lf 981891934036115520) (lf 91266713419814) (lf 4362346521)) (node (lf 680003) (lf 6715425576528734748700) (lf 680003) (lf 680003)) (node (lf 7584210991) (lf 981897976518230094) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 3252619) (lf 7453313342881852227592) (lf 11476770955)) (node (lf 12550791339) (lf 927820693310210064) (lf 9002956965054864048184) (lf 12550791339)) (node (lf 131405532717199) (lf 98962489376808) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986798679) (lf 1098953083654496264) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422740499) (lf 107215269134360) (lf 1044912086612508684) (lf 3422740499)) (node (lf 29140480991253) (lf 864770299064221712) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810525) (lf 1080959575597432878) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 1004413778584485924) (lf 2056439) (lf 2056439))) (node (node (lf 10537361555) (lf 10939727912) (lf 747687705345048612) (lf 10537361555)) (node (lf 66524816023605) (lf 1080962874132037656) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852564549) (lf 1080976073238118458) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 1098983324385181746) (lf 3440927) (lf 3440927)))) (node (node (node (lf 738671712145571973) (lf 3342675) (lf 6124949611188743929864) (lf 738671712145571973)) (node (lf 1466531) (lf 13690994755) (lf 828755794488393770) (lf 1466531)) (node (lf 12027736550504384708614) (lf 9297978754052024352796) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194665) (lf 9298239996915272777818) (lf 7584194665) (lf 7584194665))) (node (node (lf 112709673787531) (lf 3441023) (lf 9003056017858387312648) (lf 112709673787531)) (node (lf 11142328850567594819598) (lf 8855139796094808195088) (lf 127550597431364) (lf 11142328850567594819598)) (node (lf 63228026216531) (lf 1135009369000722472) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389615723) (lf 1004411577950584844) (lf 8389615723) (lf 8389615723))) (node (node (lf 15944596496403) (lf 783715955829489692) (lf 747678906567671828) (lf 15944596496403)) (node (lf 134702591025331) (lf 981863889644470288) (lf 134702591025331) (lf 134702591025331)) (node (lf 14832738461) (lf 864790090944610356) (lf 14832738461) (lf 14832738461)) (node (lf 8658034785) (lf 1004403883113906214) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214830093) (lf 981880387217866798) (lf 7305739405685070168100) (lf 2214830093)) (node (lf 1531963) (lf 1135009369000722456) (lf 1531963) (lf 1531963)) (node (lf 16577798375) (lf 927853686309896256) (lf 16577798375) (lf 16577798375)) (node (lf 3506473) (lf 122607895412792) (lf 3506473) (lf 3506473)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 9002677715489687502856) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 10939531350) (lf 828760192534904882) (lf 88859811120682653817520134)) (node (lf 12175328513094792527882) (lf 981896879422521372) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846332147) (lf 122608834625599) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154239499) (lf 878300893047848976) (lf 9002749775282748817420) (lf 3154239499)) (node (lf 1974417) (lf 6862972500923845558288) (lf 1974417) (lf 1974417)) (node (lf 2007189) (lf 113255469662248) (lf 2007189) (lf 2007189)) (node (lf 9298289549712696230074) (lf 1004396185324437524) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12147990677) (lf 107212853395484) (lf 9002812830075578630164) (lf 12147990677)) (node (lf 31339772698647) (lf 810733698323546136) (lf 31339772698647) (lf 31339772698647)) (node (lf 942181) (lf 981883681256456244) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 105014769516586) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489084564) (lf 1080962877555081268) (lf 8560181053094384680996) (lf 990879889489084564)) (node (lf 3959857181) (lf 113255469662232) (lf 3959857181) (lf 3959857181)) (node (lf 13282196226605860044840) (lf 981890278326222912) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326259) (lf 127556167467076) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1004423676739420234) (lf 1597573)) (node (lf 1826971) (lf 1080971125435793466) (lf 8117369124431514189862) (lf 1826971)) (node (lf 1564847) (lf 864776894657396764) (lf 1564847) (lf 1564847)) (node (lf 15772246187) (lf 1080983771027472474) (lf 15772246187) (lf 15772246187))) (node (node (lf 1006739467) (lf 3342701) (lf 765686708007419912) (lf 1006739467)) (node (lf 10920724715757726105608) (lf 131954482544752) (lf 945857082321043512) (lf 10920724715757726105608)) (node (lf 120960038027404) (lf 9298239962830412316700) (lf 120960038027404) (lf 120960038027404)) (node (lf 16443662517) (lf 891817738707189768) (lf 16443662517) (lf 16443662517))) (node (node (lf 10035172900632860393480) (lf 1135014318145765392) (lf 8117396131735627300876) (lf 10035172900632860393480)) (node (lf 8929061901273753084066) (lf 819734303461523472) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510733439179) (lf 9297969756748374245422) (lf 121510733439179) (lf 121510733439179)) (node (lf 140754468896988) (lf 1004393987374891044) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 84626873552489231146975240) (lf 107215269134376) (lf 990873289130475540) (lf 84626873552489231146975240)) (node (lf 35737953558581) (lf 131948911853592) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990851) (lf 1080963973643943990) (lf 1990851) (lf 1990851)) (node (lf 3227925) (lf 891817741525762098) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 122610311331932) (lf 1409392645)) (node (lf 6510092321) (lf 1080971125838446656) (lf 9002920926362240368678) (lf 6510092321)) (node (lf 178127595151426) (lf 7600869292068403839004) (lf 178127595151426) (lf 178127595151426)) (node (lf 16175194343) (lf 9298239990318203011150) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 3449251) (lf 9002839845076273135624) (lf 11476885643)) (node (lf 15772115115) (lf 79172890460176) (lf 1044936275868319800) (lf 15772115115)) (node (lf 1071978770998050958) (lf 864791188308672552) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 135805928259766) (lf 860277698176778252) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5570453523) (lf 10939449368) (lf 6272631656766815633428) (lf 5570453523)) (node (lf 3825639445) (lf 864770301345923088) (lf 3825639445) (lf 3825639445)) (node (lf 68725987057693) (lf 7084369478396991160372) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 1004423674189283364) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 810743601377476654) (lf 765702101170208804) (lf 12550627475)) (node (lf 35737953443865) (lf 112162400288792) (lf 35737953443865) (lf 35737953443865)) (node (lf 15638241445) (lf 8855364999165921312826) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 122607895085112) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 8559919828922833928200) (lf 2617319431)) (node (lf 10773348927599102173218) (lf 138552156323875) (lf 828755797172748330) (lf 10773348927599102173218)) (node (lf 1035941177349128326) (lf 837755299040804892) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17248952553) (lf 138546787582048) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537279629) (lf 107214061027363) (lf 6567707499954620760076) (lf 10537279629)) (node (lf 11745419407) (lf 810727101253877776) (lf 9003002008747719229510) (lf 11745419407)) (node (lf 12470404365078690807826) (lf 981890277923356712) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255266907) (lf 1004423672578670604) (lf 8255266907) (lf 8255266907))) (node (node (lf 29139004497941) (lf 878300893853155356) (lf 9002758786880050085908) (lf 29139004497941)) (node (lf 101716973625493) (lf 981863890047156240) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826911) (lf 112162266333236) (lf 1826911) (lf 1826911)) (node (lf 8657838145) (lf 1004413778718703654) (lf 8657838145) (lf 8657838145))) (node (node (lf 6241361941) (lf 95668451344430) (lf 8560118002699601379364) (lf 6241361941)) (node (lf 102816351084699) (lf 981890277923356696) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911015) (lf 1080976073640771648) (lf 16040911015) (lf 16040911015)) (node (lf 3260715) (lf 108858027065412) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122313) (lf 3539297) (lf 6789140484234552836104) (lf 1122313)) (node (lf 127005875298439) (lf 13087211606) (lf 990889780730953778) (lf 127005875298439)) (node (lf 113813212455051) (lf 1135019266753396764) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846315731) (lf 1004379691844468744) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 878307490117713936) (lf 8560036924712169029644) (lf 9731956875)) (node (lf 63225878454323) (lf 8043564121643404345360) (lf 63225878454323) (lf 63225878454323)) (node (lf 47834326425623) (lf 113257751363624) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727732019293) (lf 860288693830090772) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1677910035) (lf 107212853477404) (lf 8117396136133673811988) (lf 1677910035)) (node (lf 93696104730989123407757334) (lf 112160655245336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843811) (lf 1135006070466150452) (lf 843811) (lf 843811)) (node (lf 3227913) (lf 1004411579963850794) (lf 3227913) (lf 3227913))) (node (node (lf 270359) (lf 837769597188259894) (lf 909817291930681380) (lf 270359)) (node (lf 8389140533) (lf 6443155480) (lf 8389140533) (lf 8389140533)) (node (lf 131957033582820) (lf 1135012667535917120) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506487) (lf 7248535620) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90119) (lf 3244349) (lf 1004413780866187334) (lf 90119)) (node (lf 516119) (lf 1080963977066709046) (lf 9003056033251550101540) (lf 516119)) (node (lf 1423205656265441308) (lf 119854821228568) (lf 1423205656265441308) (lf 1423205656265441308)) (node (lf 7315742763) (lf 981897982155374670) (lf 7315742763) (lf 7315742763))) (node (node (lf 22541666164741) (lf 3178857) (lf 8560027915313891016712) (lf 22541666164741)) (node (lf 8486322024707295297670) (lf 1080983770423492698) (lf 9002902918560800620594) (lf 8486322024707295297670)) (node (lf 129206509461643) (lf 927827293198991388) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727597867123) (lf 1004393985495842824) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745222791) (lf 89619862044688) (lf 7453250294686092181516) (lf 11745222791)) (node (lf 92487031301390908245950482) (lf 918833289694183440) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1794139) (lf 138546787303464) (lf 1794139) (lf 1794139)) (node (lf 8389566573) (lf 1004413777510744084) (lf 8389566573) (lf 8389566573))) (node (node (lf 5838659603) (lf 1134992876326117404) (lf 1044916484390289428) (lf 5838659603)) (node (lf 135802102669479) (lf 85769960259608) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 918836590779252790) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 1044940128319766570) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3293509) (lf 1099000918181838922) (lf 1204363)) (node (lf 8191210140627507527822) (lf 112163072270400) (lf 8117396146029278461990) (lf 8191210140627507527822)) (node (lf 12953526433) (lf 1080949679992406044) (lf 12953526433) (lf 12953526433)) (node (lf 13429788193594314408036) (lf 131955086524528) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033287691) (lf 3482023) (lf 801715505026449416) (lf 5033287691)) (node (lf 1400875) (lf 79167521751056) (lf 7453376419664914595896) (lf 1400875)) (node (lf 7449731143) (lf 927837185984806952) (lf 7449731143) (lf 7449731143)) (node (lf 1135041812513980596) (lf 1004418174752014344) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10805715085) (lf 107214061027352) (lf 76973062258700) (lf 10805715085)) (node (lf 3825639475) (lf 8043618164838932889616) (lf 3825639475) (lf 3825639475)) (node (lf 120410684874907) (lf 9297996778346138517550) (lf 120410684874907) (lf 120410684874907)) (node (lf 974943) (lf 860288694903832612) (lf 974943) (lf 974943))) (node (node (lf 10330428900450345582600) (lf 13086933032) (lf 6272640672762163413028) (lf 10330428900450345582600)) (node (lf 35737953558553) (lf 1080959575597105176) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315726437) (lf 7600923351756606799930) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 1004418177570586674) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3260753) (lf 1099005860212703327) (lf 4630814725)) (node (lf 303139) (lf 113263389204558) (lf 9003001991155533185062) (lf 303139)) (node (lf 1630279) (lf 810733702887145500) (lf 1630279) (lf 1630279)) (node (lf 16040911023) (lf 8053850198) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887580933094851559428) (lf 3219847) (lf 1098953083654275080) (lf 9887580933094851559428)) (node (lf 1351821) (lf 6862891436130552741904) (lf 1044946171204288580) (lf 1351821)) (node (lf 7583948817) (lf 100063611633704) (lf 7583948817) (lf 7583948817)) (node (lf 113643749955258445950943288) (lf 860285394758287372) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013723795) (lf 131952334995480) (lf 7453223277486374420500) (lf 12013723795)) (node (lf 3557072917) (lf 112159850496016) (lf 3557072917) (lf 3557072917)) (node (lf 14832853197) (lf 837768493180338228) (lf 14832853197) (lf 14832853197)) (node (lf 9445859000902036996286) (lf 1098983323445657636) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8043618171440365453450) (lf 878304193596047406) (lf 6789203550022498926628) (lf 8043618171440365453450)) (node (lf 106115288719541) (lf 1135007169977434136) (lf 106115288719541) (lf 106115288719541)) (node (lf 7986815079) (lf 9298140900131284402234) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 945860937456959544) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 6272559592575707807752) (lf 4765048839)) (node (lf 15369412773) (lf 113262784675918) (lf 1098971775351947306) (lf 15369412773)) (node (lf 15570878600) (lf 7600923335263932383260) (lf 15570878600) (lf 15570878600)) (node (lf 7852679219) (lf 122606552866852) (lf 7852679219) (lf 7852679219))) (node (node (lf 13758472325) (lf 734172510832263184) (lf 6125057699778824273932) (lf 13758472325)) (node (lf 1581231) (lf 927820693310341136) (lf 1098993765584830546) (lf 1581231)) (node (lf 2007251) (lf 113263388508200) (lf 2007251) (lf 2007251)) (node (lf 16980599003) (lf 1098983321835044876) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182836931262867980292) (lf 864780749122306076) (lf 765693307761541140) (lf 10182836931262867980292)) (node (lf 1098979476296319140) (lf 79172891050000) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1827035) (lf 1135019268364009524) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 1098969576328912934) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230797) (lf 878304193998700596) (lf 945846087204765732) (lf 121506572230797)) (node (lf 1126004372998078634) (lf 113263388508184) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66527500754985) (lf 927847084408291392) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457327) (lf 122609103093828) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 1044957722384859206) (lf 548875)) (node (lf 1319063) (lf 112162669617210) (lf 7453250308979743342630) (lf 1319063)) (node (lf 532543) (lf 138546787385368) (lf 532543) (lf 532543)) (node (lf 8255266859) (lf 1135020369486250062) (lf 8255266859) (lf 8255266859))) (node (node (lf 9740061023700435124228) (lf 3309929) (lf 6789149491433807593480) (lf 9740061023700435124228)) (node (lf 31338833174537) (lf 131952334995552) (lf 990889781804892210) (lf 31338833174537)) (node (lf 8634058123378647646346) (lf 85769960734748) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 112434676557187077582389300) (lf 1004400582565707784) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1187857) (lf 89619862126608) (lf 801717704049704972) (lf 1187857)) (node (lf 133602945179827) (lf 810727104206766096) (lf 133602945179827) (lf 133602945179827)) (node (lf 67626206978123) (lf 8053850152) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245789) (lf 1044940126843371540) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12282159239) (lf 107214061027368) (lf 891794097328144404) (lf 12282159239)) (node (lf 135801968418967) (lf 100059182333976) (lf 135801968418967) (lf 135801968418967)) (node (lf 1925351) (lf 918839889314185270) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 1098983323848310826) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3227975) (lf 122609640243282) (lf 1597587)) (node (lf 4362346525) (lf 105564055715904) (lf 909818389160558630) (lf 4362346525)) (node (lf 565315) (lf 6862972507520915324956) (lf 565315) (lf 565315)) (node (lf 1639378441600868452) (lf 113256140816462) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 80396297311661228071944203) (lf 3277173) (lf 9002812823478508863496) (lf 80396297311661228071944203)) (node (lf 10994736881380318601250) (lf 837748699420622864) (lf 909828287046959160) (lf 10994736881380318601250)) (node (lf 100949364644899552838074382) (lf 837768490630152232) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121147479) (lf 105012488142856) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 105557411520536) (lf 945832894810177548) (lf 1812111379)) (node (lf 3557187621) (lf 9297996761853464100880) (lf 3557187621) (lf 3557187621)) (node (lf 9224371956933029675162) (lf 112161863761966) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 891817740586237988) (lf 2105583) (lf 2105583))) (node (node (lf 3959644171) (lf 13087014952) (lf 7453232293481722200100) (lf 3959644171)) (node (lf 66524279136281) (lf 112162266054680) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852630117) (lf 9298023806540972556346) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 105015306715186) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3227987) (lf 134155384815724) (lf 10000375941)) (node (lf 1351843) (lf 119860459233370) (lf 801734196724121642) (lf 1351843)) (node (lf 12027736550504854511682) (lf 918834390011133980) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129856946281) (lf 1080983764853325914) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1206980094170578948) (lf 3359103) (lf 8560280116893024223240) (lf 1206980094170578948)) (node (lf 61026049810471) (lf 702640712478588944) (lf 1044956066809086020) (lf 61026049810471)) (node (lf 184725470298128) (lf 102261024309288) (lf 184725470298128) (lf 184725470298128)) (node (lf 13872528070710125199416) (lf 105012756250636) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14161436819) (lf 138551552344088) (lf 9002749779680795328532) (lf 14161436819)) (node (lf 93091568007182266614972436) (lf 927820693847523344) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510733389981) (lf 7600923348458071916596) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658067553) (lf 801731999512805414) (lf 8658067553) (lf 8658067553))) (node (node (lf 51129237069845) (lf 112163273687086) (lf 801730900873592868) (lf 51129237069845)) (node (lf 12416630964) (lf 102261024309272) (lf 12416630964) (lf 12416630964)) (node (lf 7986798663) (lf 1080966173204283450) (lf 7986798663) (lf 7986798663)) (node (lf 3375401) (lf 1044936275599810616) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 8117233999950018412552) (lf 13355786375)) (node (lf 30239724199943) (lf 1135020368882270286) (lf 909820590465564714) (lf 30239724199943)) (node (lf 58829174300683) (lf 864776898415689756) (lf 58829174300683) (lf 58829174300683)) (node (lf 8255332403) (lf 105015709261880) (lf 8255332403) (lf 8255332403))) (node (node (lf 1140973575) (lf 783715955024183312) (lf 8117306059743079727116) (lf 1140973575)) (node (lf 16174817455) (lf 79172890591248) (lf 16174817455) (lf 16174817455)) (node (lf 16443400341) (lf 131955086458920) (lf 16443400341) (lf 16443400341)) (node (lf 16846250203) (lf 1004392886789505044) (lf 16846250203) (lf 16846250203))) (node (node (lf 12147925139) (lf 927831143905607708) (lf 8117369114535909539860) (lf 12147925139)) (node (lf 1098979476296204436) (lf 1134986279257047056) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12987084341976450695200) (lf 98962489655348) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3252619) (lf 828755794152849450) (lf 3252619) (lf 3252619))) (node (node (lf 121506572181645) (lf 981891933230809140) (lf 1098968476817063972) (lf 121506572181645)) (node (lf 4362559541) (lf 131955086458904) (lf 4362559541) (lf 4362559541)) (node (lf 13282196226605860044900) (lf 1080969471202082880) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227955) (lf 120959097602116) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 1098987168514957382) (lf 1138821)) (node (lf 1269911) (lf 981891933633462330) (lf 6789203551122010554406) (lf 1269911)) (node (lf 1581247) (lf 810733698323644444) (lf 1581247) (lf 1581247)) (node (lf 16040943787) (lf 13691191382) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731907717) (lf 3195245) (lf 747672312182259720) (lf 9731907717)) (node (lf 57728185999397) (lf 138549404860512) (lf 1098976173398786098) (lf 57728185999397)) (node (lf 120960038027404) (lf 85769960816668) (lf 120960038027404) (lf 120960038027404)) (node (lf 13724936103172250566708) (lf 105012487815176) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 18143082815497) (lf 89619862323216) (lf 828739301813977100) (lf 18143082815497)) (node (lf 133603213631667) (lf 6863008529720864587792) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357961290) (lf 138546787581992) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606975708) (lf 1098983322371915796) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 18143619751945) (lf 105557411561507) (lf 9002920916466635718676) (lf 18143619751945)) (node (lf 9076653869361651826838) (lf 113254932480024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990891) (lf 112162400550966) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 1004403883919212594) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 1044957723861254236) (lf 1409359877)) (node (lf 6509830169) (lf 105564055797824) (lf 1098969576328691750) (lf 6509830169)) (node (lf 1630403) (lf 6862999529118679597084) (lf 1630403) (lf 1630403)) (node (lf 7449960527) (lf 113257751511118) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624254603) (lf 3375481) (lf 8117396129536604045320) (lf 13624254603)) (node (lf 11745452171) (lf 981863889643962384) (lf 8560280143281303289912) (lf 11745452171)) (node (lf 131405532684431) (lf 1080962874132037672) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986667575) (lf 1099000913752653832) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570224147) (lf 13691543576) (lf 9003056020057410568204) (lf 5570224147)) (node (lf 64324987412517) (lf 8043645186436697161744) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725987057755) (lf 1080959575597514798) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 945860936114782244) (lf 2056431) (lf 2056431))) (node (node (lf 10537361547) (lf 13087211560) (lf 9002758795676143108132) (lf 10537361547)) (node (lf 31339638497305) (lf 98964099989528) (lf 31339638497305) (lf 31339638497305)) (node (lf 7852564517) (lf 112162669264954) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 1098976173398679602) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3359063) (lf 6789032397843495747592) (lf 1105927)) (node (lf 1351717) (lf 13691805792) (lf 7453313361573549899818) (lf 1351717)) (node (lf 15503843527) (lf 7084387479601361141788) (lf 15503843527) (lf 15503843527)) (node (lf 8657969261) (lf 1135026961187274842) (lf 8657969261) (lf 8657969261))) (node (node (lf 10537246859) (lf 3473791) (lf 1098953083654602760) (lf 10537246859)) (node (lf 11745452199) (lf 702640714760290320) (lf 1099005860212703300) (lf 11745452199)) (node (lf 50033618214931) (lf 112163071459368) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389615707) (lf 909832137485139980) (lf 8389615707) (lf 8389615707))) (node (node (lf 29138736029715) (lf 878297595318222876) (lf 8117315071340380995604) (lf 29138736029715)) (node (lf 99517816152213) (lf 79171280355344) (lf 99517816152213) (lf 99517816152213)) (node (lf 16980353181) (lf 8855301945472603127860) (lf 16980353181) (lf 16980353181)) (node (lf 8658034753) (lf 91265841004582) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129505521677) (lf 95668451147822) (lf 7453313358275015016484) (lf 51129505521677)) (node (lf 3959840811) (lf 112163071459352) (lf 3959840811) (lf 3959840811)) (node (lf 15638257863) (lf 112163071639616) (lf 15638257863) (lf 15638257863)) (node (lf 3522857) (lf 1098983324787834936) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 6125057697579801018376) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 13087014998) (lf 8560118010396182773810) (lf 88859811120685952352403462)) (node (lf 12175328519691862294538) (lf 112160655802396) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662515) (lf 122609103093823) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723147) (lf 819744752043212816) (lf 6789149493632830849036) (lf 5301723147)) (node (lf 131954281660560) (lf 918829991159250960) (lf 131954281660560) (lf 131954281660560)) (node (lf 16443482261) (lf 981897974504865832) (lf 16443482261) (lf 16443482261)) (node (lf 2072701) (lf 860285395295158292) (lf 2072701) (lf 2072701))) (node (node (lf 12147925125) (lf 981874339434151964) (lf 828743699860488212) (lf 12147925125)) (node (lf 65424767508519) (lf 819740897712504856) (lf 65424767508519) (lf 65424767508519)) (node (lf 876647) (lf 8855419039062914973748) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 93464864260138) (lf 3326211) (lf 3326211))) (node (node (lf 990879889489084556) (lf 98966986227764) (lf 9002902910864219226148) (lf 990879889489084556)) (node (lf 8389091381) (lf 113256140750872) (lf 8389091381) (lf 8389091381)) (node (lf 13282196226605860028456) (lf 8855419045659984740416) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3391797) (lf 127558314950724) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1044946177043005514) (lf 1138823)) (node (lf 1237135) (lf 102265521111098) (lf 801732000385220646) (lf 1237135)) (node (lf 1581121) (lf 112160655343644) (lf 1581121) (lf 1581121)) (node (lf 1126030764498567338) (lf 1135026966556016730) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1812045835) (lf 3285391) (lf 7453250292487068925960) (lf 1812045835)) (node (lf 10920940896786378440740) (lf 1135039058432458864) (lf 990893079265837112) (lf 10920940896786378440740)) (node (lf 14765629580) (lf 1134992876326813724) (lf 14765629580) (lf 14765629580)) (node (lf 16980549861) (lf 1004411577682149384) (lf 16980549861) (lf 16980549861))) (node (node (lf 79724190736521) (lf 89620666875928) (lf 8560117989505461846028) (lf 79724190736521)) (node (lf 8929043885775664726162) (lf 819734305072136208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003542139091) (lf 6863008546213539004462) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056887) (lf 860280998322323492) (lf 1056887) (lf 1056887))) (node (node (lf 10330320810210796666888) (lf 13691543592) (lf 9003001981259928535060) (lf 10330320810210796666888)) (node (lf 31339772813353) (lf 8053391384) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990819) (lf 100063611977782) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 1004411580500721714) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3490127) (lf 1099000919389798492) (lf 2483134469)) (node (lf 10805813393) (lf 105564055994432) (lf 945847188461338662) (lf 10805813393)) (node (lf 178125514752004) (lf 810733700605444124) (lf 178125514752004) (lf 178125514752004)) (node (lf 16175194319) (lf 119853210615894) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624369291) (lf 3473785) (lf 945830694041976840) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 1134986279256260624) (lf 9003056044246666379320) (lf 8633913991695749628042)) (node (lf 1071978770998018190) (lf 112162400288808) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528440393833) (lf 1004392886252634124) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10134659219) (lf 13086933016) (lf 6567779561946705330196) (lf 10134659219)) (node (lf 7852204085) (lf 9298023783451228373008) (lf 7852204085) (lf 7852204085)) (node (lf 1567320846489067610) (lf 819754096281436212) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2023647) (lf 1044940127917113380) (lf 2023647) (lf 2023647))) (node (node (lf 14698111123) (lf 878300895061114926) (lf 7453250307880231714852) (lf 14698111123)) (node (lf 66524816023593) (lf 100061329932312) (lf 66524816023593) (lf 66524816023593)) (node (lf 16443547813) (lf 9298086856935755857978) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 891817741928415288) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3539287) (lf 630578721870413832) (lf 4764803079)) (node (lf 10773348921001831055364) (lf 138552156643452) (lf 9002839863767970807850) (lf 10773348921001831055364)) (node (lf 1908935) (lf 8855274910680699322396) (lf 1908935) (lf 1908935)) (node (lf 140753663541480) (lf 1135039055815180400) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 112710479126669) (lf 107214463729699) (lf 6789068428839538032652) (lf 112710479126669)) (node (lf 16040452263) (lf 819734300642836496) (lf 1098987168515063878) (lf 16040452263)) (node (lf 12470512451469747699730) (lf 105559559241768) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255266875) (lf 1044940126306500620) (lf 8255266875) (lf 8255266875))) (node (node (lf 83417800140907063963435012) (lf 819744752848519196) (lf 6789167512429386874900) (lf 83417800140907063963435012)) (node (lf 134702591025317) (lf 8855419019271705673744) (lf 134702591025317) (lf 134702591025317)) (node (lf 794719) (lf 981896881033134132) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 1004418176765280294) (lf 17249050865) (lf 17249050865))) (node (node (lf 6241361933) (lf 107214061633582) (lf 828752498637864996) (lf 6241361933)) (node (lf 138001260109995) (lf 105559559241752) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781927) (lf 112163071918144) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 122608834625604) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13745036271623) (lf 3162467) (lf 738665110243147784) (lf 13745036271623)) (node (lf 819750800901554310) (lf 138549404860502) (lf 1044932977064706098) (lf 819750800901554310)) (node (lf 129207314784459) (lf 927827290917290012) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846315699) (lf 860268901815189512) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 112161125957648) (lf 747674511205515276) (lf 9731956871)) (node (lf 63225610002451) (lf 783705506442493968) (lf 63225610002451) (lf 63225610002451)) (node (lf 12618104422856248672326) (lf 1135020364117164072) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615725) (lf 1004403881905946644) (lf 8389615725) (lf 8389615725))) (node (node (lf 1677910023) (lf 1080953531236483100) (lf 8560117993903508357140) (lf 1677910023)) (node (lf 101717107957927) (lf 927827290380009496) (lf 101717107957927) (lf 101717107957927)) (node (lf 942187) (lf 1080962874669400116) (lf 942187) (lf 942187)) (node (lf 3260681) (lf 909820588183773226) (lf 3260681) (lf 3260681))) (node (node (lf 516129) (lf 864791194952532022) (lf 8560280132286187012132) (lf 516129)) (node (lf 8389140509) (lf 131948912230424) (lf 8389140509) (lf 8389140509)) (node (lf 1925227) (lf 1080969471739166784) (lf 1925227) (lf 1925227)) (node (lf 3522871) (lf 14966161476) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p38809 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4beaa01c437284116862d09402a76716fc9d9462f84a218baa24c04b27f605e2a23c131060e4eec0b354458342510e43a87a7917a1e9aa20c045088950fe0b3943da79a1112a1dc133088550e62dd85fd286f164435347d1917a1f42a1ac7fd10bb21ec42e47fb917a1feaa19c2b507c950c60dc81f0a85f076482f542d84fe0a0400a858504d150ae3499429888a509e41388b0a84b04c422147cf8fc61f3aa11c7a11161508603c85e108b9507e12a86e90dc60c8a081c107020600c2a0ec593004a0a0aa0dc55f0eba15ba3d8c81d0f6132f637483e68c7718f431d85a2977721d445dc8bd117526764ce8bbb17260ea45c74bbb87820ebc65e499d87860eb41df8bba926b24d449183c1133924d61e183bf1269506606e81f8a82f41740ec9070a0df41bc0ee81df20a141be83781d920b550562ec85fca82701b4a08c04b01314ffe3f6881e888710bc0228165279a110a6c9cd9327fd503e3af8714a81b26dc4a680891231502e3af937f27ee168aa04c3f117a5501e4db8a41077a2532a02c4390c3a168aa01c593004a0a121f4c41907d15006026806d01311f8640787e09b27364c1de83a7198d364e67183ab1b254ffe5e28b9f074a2f8a9fec01d004a02629fdc02101314fe60368284a7ef177c2ee8746860f093418353f58dd20fa29f9cddf18f60fc46db53f18c0e092c9ac537f8ebe4dfa215c76108554fbe447878190de1e029f6c2510bb20a029f5c0f105a90fae20c83eaa7d3106437483eaa7cf06e40fb53e58142181c06393e3976e4f7a9f0c5ab0be5191e32386430b454f7e12580a105654f762d584429a7f181c12580a1277e0acc5dbd3130f0d0e761ce8bb727ba34f41e08d3ea7bb0e9c1d78d58976f0e745db8ba907522eb29edc05302f14f6670e8e290a6e3882985c4330c224c2c9ea4441808211029ebc4190cea19dc1f353d5849602b415947698b62181c217824b014201043b4482790de209a9e9c5bf0d4d1e8643787a0a7a3197432d8746a79f10bc0ed933d26fa4f3641487a3901e1e8a9e5c58f0b221bd2981c5e126054f263b087188e3b03a406e80d70e3a01c401853b3849e0d8c9d953c7885e11062d88440a78b04645a353c38b5e4f0601c9350a77f02849af535d8b5e4d729dec5b30c0e092c050935505624c4c3de53bb8fda1e629dcc4370ad211729dbc0ad05611fb646287eca76b093c1ae93b380a609a29d8d3b1052a0a3c8d653b1a4460a2c8e953afa75e16dc2d992d8a75f47b42d791eea75b053c271437b88260dea9d5c03b088202349d4c77b10414e0e2079382a74f00ec22053a5816e122a9d1c1bb036e122a9d0c4c909862d029cfc8110fc723443f1539d8426088c09547af919a1eba9cdc6e50dc6168a9ccc6150c950a0e1288282a72f02dc246530384a24c0a9cac619091a122401486eb0b454e4e20b842aa72316ec2fe538f8dce154438c538d835a146a9c5c63504da0b5225ec569021612f29c4c0b7091d4e1e40c887990f621e29c2c413074a4e0e11e8424a7031064378937f8c761d1a0fdc56708321bcc3a341f983f208340fd53598b064d64316537d86724dee0988166a6f316b413053778ba2019c22a5375817a16542c9858f057e06f4018537385164dc612f936f811e4db63df877b918e1dea9b5c6e90e8d4da69a187c0a6cf1954315536590ae23443d253638532097a9b0c7050c594d7e01a88998232032a3b7c8230caa1dbc44c8628887b10bc21e535d8e0e18b29adc58326b32254462887ea6af1c1434a425d848e09729aac247007e098a9a9c6050c514d46123934f8692098a222c42f08894d363038628a6971c1c315534988824d1e316934590464d0e45a8898a6830d2499fc7070d291f6699f87d88ee31dc445786948ed30acc3ec8769103e111241bc837267f231440f533d8b6a0114222533b8cfe1bcc19053398266059a99bc5b7069a098a99ac231041615bc3d988d110e14cce0b393318f861e7e44f879ea65f060c357932d834a1b34995c7ab10f62302994c41303021ac41be93278d9a4c963fc88d1116d4c8e373852e8eeb10e43ba462f8bb20e1403a82848c5718bc2b9862aa6434bc40bc48ab8c0a18b23bac61d018212323b6c5a90ef61e043b687751156223c34985790be54c7e1639126a63b1bc41f3531b8aee17c2002c00500064c6a978c141027e089a25ec64909791c760f181e901ae089c09f92f08e371c6c395871ca5e30944075803103c607a497852ff84aa0d6c97f531b8cce0c1a98cc569097920ce4378832a62f231441b482b8ed220aa98ac6070c0a46fa989c8c50fb14c464168838a61f00140008607056121463b88850a61b172422948898eda22223f8c7710fe120b63b6882ca61711d441e87de8f97231c3e5483d8eea20f23e4c8c50f914c2644c876f115a1a52983c7ef0fb722d43ed4795914e1e52982c18f031a00c2981c07905094c061a98143063d0e761ce930107760e8c5dd5301873a364c1d08be2873b0ed41ce83b317894bfe0a18677063d4bf6107821703ed4bee0db81bb091d4be6108821903ed4bde95d834923b5097e123825ea5eb4bd419f83270676474297ad2f506660d248e352f5a3c20cbc93c52f387660ed44a652f180ea089a21fc42f087d4bbe97792f1006a00e486c52f1a5de418c01f9050a5df00dc01e804320a5) (ReplayFast.packedGroup 6 0x52c60dc94b0a9d7062c35b820b0ffa0deaa74c7850f4e0672a73c05d04e953963d587fca9c71cd499d8394a9c306341c854df81d207c2a6ec1430635536e27184f8a9b310ec21c852ca9af00840bc54d5a9920692a69c18b0d6e4e52a68c3210729533e0df8226a99b14c4a65c219263151962a39464a9931e9c3c254c7843214c2a62c041088a530e0658d838f2220a26b2c889104127de4fb8d831aca5306074849ea90707e497c81f7290604aaa4ec0e927cd520e0258095295d516ea4184249b0735942aa89f69aff1bc415e83ea9af71064a4e4d5980964e9c01849f9a74e02624fbcd6513f2516c4fb49f993f23592623c7a71627205421249f98aa627e24fbc9f9162635ec2648d7f0ebe27da4fccd83188e27e41ff8d589adb116425d49f985e2530c58949f793f227dc2628d6d1aca18fc32f85f90bf64e6ca6054c3a9860bcc6bf54c3899235eaa60c5530e3152fe22c84bea97b154c9e454bb90c621caa5cc553093d52de32682f6a96b521422254b380a609a2a58c2b527d152be0da81b7006152b60dd81f6a95706e49f454a9836a05b40fa54a78e5a1cd438c54a58c5a528e3c8889ca94303a40fc93e703ee1c6438d81b70dca4ecca4fc2bf0591527637683e90cf719ec3a3549b8c720b4aa4cc24127cd525e44487bea92b010406754938de20faaa48c7670f7a098aa47c73d05c95236440885b0a09522ea2181a4a913222444b548784c252163e38828a907514c0d25481a60a0e5aa3fc6f30a6551f606d80d3006151ee0c58504a8f3013c075547780da0a0aa3ac5d9050551ce0c181a4a8e306ec298546f843204aaa36c1ad0a7651ae36b851aa8d34d549b4862ca8cf11f4061546588f2518e0e286f30a6151863d68868a8bf1e5c40c545d809a09a2a2dc0e1093d51663738530a8af1d9c40f5455809a4f3aa29c7ab1031514631c82d4a89f17649fc544d90a22092a19c6d70a31502e0b3800d019d4d460c19350a80f209c3db53eb8fc21ee29eec053279f16f413453b790fe21c29d5c77710e14e9e034806b044d4e561058882a71b18fc25f5385803e02629bfc5b528554df631f865ea6f31b5c46353738e9e4d8629e856ea6af053c3408320a6a31e9c0d2534984a2502a38ec04f0e394cd62af9334a68310bc9a45337885e4eaa994c03926e54c362d79356a61716dc9a04d938b5e4d824cec3af265124d620c943291b700ec9ee48d98dca4dfa46bc0ad2615235649a940691a710549f548d1933a364a467c42f274d233602293ce919718449db48c78ac24e32462c431261922f60219336916b16dc9a848a7848e4de243dc75d270921be21c939490cf01149be4303849a0c0a12dc24704b51096207842485a7105416942af84960aba159c24b05650ac612582b0889f10c42274455886211521bec41306f909d6124827484e709241394277849209da16ac41505a911d6219847486f3104c1bc42d1882a0b42130c24704c10ab612582ac84c7091c1314309849a0c22182c24d06092076022843e89bf10d426f445188621142229c43108a5136e21a84da89bb10d426e451b8ac2146a28bc5610a2d1ece40e87b29037207440d47ff903a1ffa3f5c81d0fd51f5e40e87d68f5b20743d6420b90f6082a41fc87b107d203e43d88668f2f21ec3cb47ab90f61eaa009c80f00252036407880c8f8f203c3e34791901e1e423c1c80f0f051fd640787f48ee721bc3b9484990de21223c7c86f0f1d214e4378852815f229c05748a5914e22923f3c8a70fcd1f4e45387d290b722f442d4613919a184a457c8cd1195218e46688628fef23343fb487f91a221fa3bbc8d10eed2186468886090af234442b480391a2200a3fcc8d10ff1227e44f88ae90db227c4364809913e2022400c89f100121ae45a886a908b22d44224807916a201a3c5c8b50f15210e46388428f7723143dd4767918a1d9a426c8c510991ca646b87289127236c394488591a61ca2441c8d90e51220646a872890ff233c39446139126184a2c1c8810b051eee43f85828f7322142c147b79106160a105c7b904151ed63db820a8f671eec10547858f6a082a3bbc7b3041502be3c280ae80271ddc00947738ee6004a3b5c76b00251d9e3b38012a897127c247534f848e16bc9a743db88220f6a28cc5610a3113fe2b184fe8a07158c28145018ac61402282c5630a0912be2b284ae88e710cc2394477886611da238c43308e1138621a84e08adf157c2b7541b847a506a65ec41919794c8e2b393228857105c21553f984a24fe2a02c25328094fd620c93f4a8431d749c153d58c224f529d1c43927454e9621c93a4a75b1a049d6538988724e2299ec42f26794d562d99354a677095499d539788724e5a9bbc43126ed4c7620c931c85cb10741724269849e09a2260c569098114ae2b3852a892310e4248448b8872122a244c43909114c0612a9300897715a425d44b98ad212e225fc569097d0e4e20d8392872f106c1cb439988360e621f6c41907d90f9e20c83e687cb10641f2428584a20a12140c25105010a1e12882868637095418d431f84aa0c7a271c43b09c509fe128827e8723106c1c8439588360e52191c25506450c7612a831c8643095419042bf84a60afa22ec43708b9123621c848c891f10e424745338ace14ca297c5670a5d14b62b3852c8a63159c29852fb8872)) (q (ReplayFast.packedGroup 6 0x4104ada8ff505823e1cac2900d2a623aac02f803b0836107413f82812b76007c2c785c31f560bfc80f848d094256ac22955b5ab6a3fd42d89040ab7b094420d841d06be50b2adac5a70b563fea17dc2fb2b6756cc2d685ab1e5556ce7fa85b91e7d56be3fd8784ab5b07740b342fb85f63d4aad4c4a308a5569620c841b2b43050c19154b783065404a42d32b03414e5e02f8090879b106c20b839d079a3eea808c5970d4d3deeaa58f26905b1e1c06342fb85f620b419295b31ef6404479f83371f55404619295b30836105c8088f23065a0f2c7935011864a56cc20d841d066e56927bdcf2b066e3e62416d585083a105c4168fdb1fea3cac2e495311d2e017c14c803904c21f143df87811112023ca5b85f0905b0becac295b50cce4e5ca428f2f2b42561480895a9105a56b4303959f1ef552169cb94851e8656bcad0c047053256842225485a72e1724333824d085e106420d841d290a54c4741805f007609fc140801f0b1e0afc78f860705fe1edc79995a39066568c24654858cce106420d841d2b720a6413f82812a6220b400f858f0c0e0afc74453979e7e4104a988eab272e3b7c9aa9485119d56d6ada95bb1f5556d6ada95bb8832106c20e95bb04fd56e60238e9da96a098217dc4190836107417d8e9d2b6a56e4addc0210646164414055b98836107413f55b780be066c04855b5883610747cc8f232b4b3ebc13f804700da3a3414c95a504bd56ce20c841b083a56c618e831b0b220084143555b8832106c800955b1f313a7620c841b1fea3cfc8228fab008e19dcabd831c85f7106420d841d049a3a747fa8f3f208210bca988eab272e3b7c467881f10521f1c9aa82fb04fe0a0400f858f0b860afc3dd86071f0d4e5eac2900d00be011c20d841d272e407c1408419083a163c2e182ff1f0e02d605a82bea72f5614806805f008e5614806841b083a0a049cb88350f8e0cbc13153978b1e170c9cb95a38942114aacdc0a101953a76acd95a31d3a54c474b4e9d9d3a56bea988eae9d3b56a474e55adaa623a8274ec0471d3a56ae41595a7903e1112416d5a9085e569c1268583105a3a76ac2841b083a09fc140953100ae007c2c78e9d1d42123425088c4ab53011c21795a7049a181417e82fb2ada1edaad3d585083610742e185c9050e01b474e42fd808e55ca17dc41908360bf417d8d86ab47566ca988e82ab37561420c841b083a566c14c827f05023cac7978f4300ae007c2c785c300760afc78f82ff1e66123425088c5060320ac40f88ce85ff181c217824d0832106c0568445103e1eec3b3830105fe361aacdd5852b363f6ca958f2eab371034ad18f2b1cd23d0cacd95a71e65566e01d85c900be10c41268605088a207c414882110561eec3c1959aab4f00ec73485c900be10c4126840d2b3e3c7c30395a7111e1edc2f885f30ce219bc33587530c9e220c42e8445103e20a4415878308aa544c04855a7807655b2ad2c03b0f8a209c9e355a38b92017c01c825f0f7a1f143df882b0f022224462808f098e17c2ad0c0392a4d567e20c841d2b3b187406082beab37222446284550ce219bc33580910be217cc31995130ea621744415599a92e17c2acbc6070f755656ac18f52ab271e840b355918c2211d2ac7cbf12b1b366c1d383af1bbd20c64288830ab1716dc19b8260ab13159407d820a8ed720b43b5554982620cd4aa455878ee61f12ac2c41b083a178403c8286ab07106c20e93ecab03010c1a0819b2a9155fe37b8694aafb007c075557b864a55caabcc7bd0f8a1f0498b878f268611d406584c70c5155de05187c52aeb1e3c0675573a96a098aab8c5c9089d55be05180ceaadb209c222556b83b2059aab4c49301d53d4e7a995678836105c1e84f538836105c4688f52aacb106420d814f829e1a041915563a686189aab0c00100060acc9838308aabf1f143c780ca8fd71fac449555d8fce1ed2aadc677063955661f88d4aaaaf528c06755558142033aaa9c3d72aa3181c9ef554f87ae0c22aa6c78b0f81552e20d8417079950d6a1a9514987330e461b83f3189155260b29331114d551e2e4805f08a955160b2933104c15436023950caa8719c409e84deaa83227c349553f913e1f0aa9ec41908360c7418d85892a77006413448b3916654e63e38262a96f043ca5b5537a86a1412a9ac04d2a6716fc134553188361074a97c06d04fd54b620886d910fd537e108821929bd54ae0239529887a549ea42825e8cf719fc33d55258086096aa91c0bb016212629b6c039052a16dc1a1809126da0982a90c05d007602449d4843eaa3f1abc0c18755046e06843d287ab10ae230428286cd088e54762f28466aa370714379852eaa3303f407f8030a8bf517c21255178d760e62a8ac6b703160df2a89c1830d5e140aa88c7c70f71543e17c868506d954362dc84448fff1ffc43e550ba60a00c41868394aa130c441f45507875e0604358837caa0b14dc5c45503846e0692a80c6af0d9105260a68149044d53fe5f9853d16f953f60ba81f09b2f06040c18d96a9f710640dc8226a97f042431f94bea9f306e41f540e58aaa039424f4e3b898a379a5a8cb511cb22dac2628e3a96a32d4426484c71c6d2d465b384c316a153de324810b097d519e0829466a9eb0c94a6e92f4a9e74e7c16954f19696388c2648e26a9df154ca76c4790929) (q (ReplayFast.packedGroup 6 0x5694a928eecaab71d9c3cc4fd79e86165c05a8f1f0c0e559479b8665064a3b663838695115a4d0c9ae4e9daaca106420d831b29ba0c7409686771d393ae6af7889b0c593a767a38f371e563bb475c8e9d1e853ae639d87330e2939be737953c9d3b011420c841706961c1caf08d4b1ab622c41f895929cdf3a747eb8f3b1cc255947378ed9058e3ae276cc3251db25496af095ef11613b661638ed89d3b3fbc74e50318336110a7f7c419083619dc1ac831c9faf0b1c7714fc786a254f279dc41908360d5ca6e4e618f0239842da8f2b1cdf0b1c7674e618f0239847378f471d3b0b1c7734e6f8b62106420d8677063a0d647a14e6382ce07742788f3a9cc30be4795955b06b240023c0c2f905f61e042dc85b72ab64004192835506b63eec780828900863e74a9287c50f42059c0ee84f11fdd1e0617d90310f02011c7308fc71d72398c77395e31d963f5c74e4e638f0240c4aed8e611f8e3ae4ab28ed90266398c02384190836105c1a686652bca0984af587c50f861e8444f816502ce1a4c7378694abcb0d34ab28ed91cc60bec12495e49f8f57a47e355e585125792af4c2fb049257a499e95f190521f1c45e55e9808e107420b84451052208c3e393432bd2578c17b82c3209619349a68f8eabd3011caf48fd704c157be413933cabdb006401380ea9faf106420d832506820c7433b8fd6abd3011c17d841d082e0a2417b8fd3058619347b8957b8c0e3f2e22293450c513f1e7e38efd008e106c20b957b07953f1e17d8289067656e2730d00d1cc13e760968f9c9cdf0ebc1e083f91b0939863c080472062576cab28e611cde398c76c8eb91d9657acaf18ee69cdf57a402395650832106cab38e6f1f8e04ccaf58fd70cee0c7419282610f8a1e840b381dd09e23f2aaf5c34d2bd60982af4c10f05f6049473f95e780ba0bfa730c2fb0516398475c81251cfd398617d80472aca09247308e631db23b2caf18ee7069a5796af588bcabc7106420d95e49cc30bec14595e3069a3982af1c1252bc5579633b83550639578e20d84171d263acc1aa83ca9cc30bec14580472aca098c0928e612bd63a923c0d0312bb6559417c82fb1ce63b3c7f48f0100865794af195e90f0257ac130828b2bcd57ae3328133086a0bec124840d0f7a1f143e1884d0f42227c26f84e12672059434986950d5e060c36b853b035a08ac3a586cd265e230402e880f04161d9c053851a8f03043c0218ecf0f020beaaf4c10f05f2579402182fb2ab640041aa8fbb0f030a2413087c50f02022caf3c1251d2d022e02e819b01155796192834d2ab5578e7fd80432aca3fa420c841b04c61ef43e287c30f824c4c3d0889f268657848008677064600640139339039207740758fef09263f8caf182c31ee9578e303862d07f24f52af0c665267d40c617d841908364bfcad294dd0cc20c941a990311f760a2412e87c3113e40049858ffaabbf0fcc347503188361064a6e8353064a0be48188047296a22d2818c04705f63a7481840b58832107405a4e9d85123a72aeec6c30d255186a3081a4abb7576c02382fb051a54a2aedc2f90832106caed832529ba556c1a68f00abb70bec146825d1ff60bec14685cb0f7e2224ae855cfa686573aaecc6071b25575e2848476abab076caaa559584ba3d4e9b4862885f70bec7a987430e66565432f841d082e5712ae9c5c92ba319542f855cf88ee5736067853b1155572e20e841705ed4fbe04793ef0be157264158452ab8f128c23a55c581c20bda9afc78f26bd407e30386051f0e567c80f55bd87ae558276bcec32b3e3b5aadac5c90be156ae2d385c90caa52262f894890c514c4698884749ea73d4caca95310e861ccc20e8417273a197c17b55a3aaa61f7c3c79554ab0b107420b939d05ed553e25188d6a85b0764aaa53eb82660592818c41b1fae4bfc7ca501587ae3dd217dcf532b060bea7dfc04700763a0a7d0c597057d3e760998419083655941918677206114c69d4844489b302840518f752b3e3f8a17fc03b088a4ea404742fb9ea60bec80682ff2b6a54c4ac282510836107413f8281285a56ec02b801f0b0a163c2e184d91d2e3a4c74693b52b7a39fc759804527d5136620c841d08360a042c7827f003e0afc128942d064a170c2c280572b764034ada958509b23f6c7dd8f991eea10c49da95bd049a3c0480081310cce0f5c7ce83091fc6568c3f944d9883a106c140858f04fe007c2e185910042015cadd8251285a403417f95b52b0a00ec26c8fa127d6553c33890151f7e14c47e35015883a106c140858f04fe007c2e185910042015cac295bd202a40c4298d5ab0e76086c22984a1091a14c2aa7c24d085e106420e841b0502163c13f801f057e0944a1683250b86015cac28445103e20ac3f687bb2b8a56f478b8f8f0262553aae2c419083a0afc7df8f7108a61844250848d1f85570e41987b6a7d73e8420d841707a21a141b44fa1849a10bc20c841d057e0d749d98fbf1ee23f5c33383d71f3a3f0c24684a12b5623127cec61127d64f5226cc03b2b0a10bc20c841d08360a042c7827f003e0afc2e185910042015cadd95b50e76086c7ce8f6b0496111440f882b08a61154250848d1f42184405687bb0ece13647d2853189c6139429855c1853600ec41488210f06222404883af27c156fe3ec8444a01b106c20b88d085ff) (ReplayFast.packedGroup 6 0x1d9a13bcbf5046e1d5413b9661265d09de5fa8755046e39ec2ae856909be002409b81a10f4a1eac3bb88c10d9a1ab43588455201e500c7b182cd04ed59be78890492ca619942da8445104a227c34696698e1259a2b29d0490b6a1114412889f103e1fb44148567205610ec9d68fad2ca659b633387a30b6a0ce443381310d2a0fe41845663a09216d42228825113e20a43d1881f0fda10bc5fa8e7b0ace598c815843b275a3eb4126866709ca40dc2748f110672219c09886930456073c183966d0a7a1a52b36c55d0ace15a471f8e310316544c07c966b90b61e12b31d0490b6a111440f884d0cca13840998f112cc659a62799036a88b060c11b874f288a15bab31d0490b6a1114412889f0cca207c42684e102663c44096886d2cc6012cb32832502f207243848542accf0f0c99756638b6a11143328825113e598cb32c7090d29598e2da8445103e213433284e102662fd426d8825067e1c24436889f0b6a14fca8f868cacc301f4a8f565f8eaa4cd2b2ec06f2771596e45d8784acb31dc441256579ac230ec29c8d5eacab04cc0b0565389d23c42b28c59709c55696ad28828ac9f0314164564d8ace15a4b24c0c10c3a1242256c677064112ae27e84fb095a12ac9ca4bf5ac9213cc78884f12092139481581331fee011499e88290f4605945fa840109e613942788f111fee40ac8248045267a04cca79542389e21c525facbf50e821cc432f942317da592e2618beea84715a45f34bf5ac9213c45fa40f981ee03e43b34bf5ac92154c6078555171208c4b258f112092303cb24853517ea305435787550ade508c43a834511761b32b25c4f32c91508e2728ff7205601142da81330cca508ab24d6492c7e592c81b856717e62e0410a821d01d207cab24c4f52c91592e81b870b2085592681b963f2092159c5c08215043a07dc38480e917e5591e2b39624ac8b050cb21c399079d59061459520ac7f1ce43988718ac7b1ce439887178d461c5aa11c1651813508c34a4b81970258f4601853d181158f629c853b181d58ee0ba81f4ac7313d478853478ace15a49d2848909163b842ff858f003e410c9dc900f086216c49a38440ac6f03eca4d5635ac4a13e2b19c39706393d0602382c71e8153ce9e68160a7071d749c180fb0c7253ca720c4c31c091df63c5877c9c5b159c2b48e3f1c82130c7164bf58e821cc45fa865f17fd2fd65fe856909862fd2b18c14509c558be1a38f2eac5b159c096813302623b6c764868109c558ae0a193daac534e4c1ca88d0ac4f199c0988fbf888a207c41488250fda1e8c7df562588764eb2b11c2f107a53b5676a94031d81588637981c507d5587e1ff83f9179158763028fcb8b623f2aa82cbbb0add2e065c0950517054dae3af936aa7774eec184561b9aca17c2a37c20d28dd58660338272ac2f1764af5561585ae0a0aaebc0a32bad584e18493072aa158462bf84e0aaf3028c3029578ac1f059c3cf878cac1b13142a0560b8e7a197ab04c4df00121152b03c34b03b24ce2b02c6e70a55580e1a381d92666098aae9c61d091d525e2d395d3292e097ab00c11901a157fe05180caabfb10d409d809f0ecd57ee2bb8628abf31814afbc6550c5157d6051860508e957ce2e4805f08a557be1a595e103b222c43d093389063138441888c4abd70dfc14255e98dd21c52af2c5cb29cd576e1bf831eab4b1e8c0b255938e6a1cb4350c6a10e2955b605f80c107d555961318409100e1f02ab0c03f00724162a92c2bb03820f92a26c13d065e0c2475e82629e3f51342ba825d0f7a4c4c3f68f1ea89b0c14ab087f10f86096a7ebc04307ae04c415987dd26261fc43de83090aea098a7bdd44d08893c7e18283030afe00341594e9d800a1e0478f8e9d1ef63ea619782fc9ef716e40238ef7068e098c3e287a11ef607742788fa89d3b3a7417e4fbf913e3e9618488671f3b0fe434a4f7b82ce04cc2738fa49e6f16e4797c04704c53a7674e8ef7069a3ed278fc0050f023b3c7cc82fb1e023c7c1b995671f753c7e098833500863fec16185b31eea098c1eb87bd0fda0c0a76cc5b70cce09841838ebd8fda1ef274ec337066a3c5a737c13d0ce21382730d5891105371e006830885fb16e417e40b59036230a002c7811e563af400280b51ef506be6e38dcd0a72318a05acf271e460c947308eed06c23d1c2da8667035e3c7c05a8f430bfe3b620d7cf2706c23d1c2da8325035e0f5c33383090fda22a434a87071e85398679181531cc20db23fac3090fea1ee2402c3090fda2012734c7570d92230c40d84249cc71d5c2124e61864a04c47a185b11cc5018612480a500c2004a625c4190836105c6c28d8d07fe312a3dac4190836105c057cc4f1b1e0fc46c34005800a16c47a140059e4602bc1938eed000a06be09e84e91e6d00167768005035e0bec1b986671cc100167df84f51e8e0bec1b98667000a1fb445486930d86119479f41af89ea3d1a057cf230262011419580af287a0592057c32b008a04c417d83731cd206640ca819b1d061184797806705f617442178249081a111440f882b0f921fb43b3845304ee0c0c0d784a309520aa405787b49cc30c1cab687f28f031e047308e6f1e563a741928fd71e8e0d6c7768f9d1dda398e022844510521e8c7314fd78f0239bc7a187812aca39bc79b8e611d7a3a741928f2b1fae)))) (q (q (ReplayFast.packedGroup 6 0x207c426882b0afe14dc34686bf0d82220c41f844f095e391427e8850889f03dc22740638a82061c8138e770a26004402080610b561114412889f103e213441585810afe15dc21780c50aba01f441d86dd0a1a118480380630c6e214426b84fb09fa03e424b8e350a6e1a3436088831c8b15b41054e358aba2fb471186c30d82068c703c7ad112521462bf85772c11112e26b844b0ecd113e020853910a1018e230900700fa39dc2ae8569089e114c27e8063092e38245f3856d2992067a41dc0410b561114412886d113e20a43c8881f109a03142b385691cde13847d1800d025a20ec5f5c4971c0d20ee02580c50ace20ec3618fc506a6125c0bc8e1b0392214626280c8830f1504302904f0afe15042898011008201842d58445103e213428484e109b6061c0969317014611cc412886d113e20a43c880c510a22fac647c7090d192fae36184970ace386ca8f8bea90a3028c062856700fa012c41d86bf0d86125c5f581a309461e9442b850490771a4c192817903925834064401189d201847f390051fda16a43328e33191e142421995d7107620f442887b700221382719c5690b961724718cf5928063f7a716c44708cd1df60eb81170efa0322647c6051ffd2fd62b48f692806406235ac5672c6119a60a183208a27144c27490288a27150480e8061207e19a47f985a9088a2084444881f1056195c73c80c50aba159c2b486b50d862fd423084972016128c5f38e051c0e38242298183046e0684289806329912fd62a0901d00c240fc33480c51fe616a4222882111121ad432b8225042a15a47548bf50be2125c09593a127892fd62f6961d20791ad603086570b5215a42f986b51d520a4c7b08703a806119a35ad01d0ad2118424b900b09463832334c0411fe5195e2b485cb0b923d84a01900a8a8313d47868f070a823c522b5c5091cdd150605180610b4e18147818041088a207c4148823262e1e44ae744a58cee050c1ad832084ef028cae641cf83be033a030c27709e212947fb80611dc2010421f80610a8240dc7888ff71dc201044148791039e033c7c480a32091150627a8276894b09dcb1c806103b23b82226c8290f22033a0e7c0611dc23fdc02095d4815355546c193c680c33fdc13b84f51e2201142789037087e207c426931709ce40ac099806101524084055c509094613842bf847081533fdc13b84f51e2201142789037087e01844108843103e21344148bf5191e060c273902b026610bc73d855d2c9a3e2412580a9015615e4226844909c2004c28680a50f6608dc11984cc815702a47fb8567208616c4b268f890c0e092c3a087310cbe09dc273902b191e13d4788804509e240dc21f806109f62094436881f17ea060c099842f0d0a39ec2ae85691c5a1eec33680ab094a1504718822b039e03e43d944a58aba159c2b4856b10fe22dc3628e53098638d2055c5670ad2129c25240a99fee159c82185b12c9a3e24303824b0e821cc432f827709ce40ac64784f51e2201142789037087e018427d882110862094436881f109a04cc2178e7b0aba15a40548e2d0f7619b4055856b1e82224c252c6511c6502ae2ae85670a7e393c3818651112502a627d85790b9a1124270850b112615ac32b84ca80c320a440f8bf5191e060c13b84f1206e139c8158569201e500c7b182490152142471690210d6a018442f8504815315a480794031ec60924412886d103e213498b882917ea323c0c18ff704ee13d4788804509e240dc273902b026610bc73d855d09c215fc33686690a0a217c42e8061204211c423b80f9094a02ac44187b30ad608ac2a040618ad2500c7b1824917ea323c0c18ff704ee13d4788804509ce40ac099842f1cf61574b268f8908c20184756819700ba1ecc05480129c5b323c13b84f1206e139c8158ff7085e142426a90212c9a3e2482186070b621eea647cff704ee13d4788804509e240dc273902b026610bc3428bf51cf61d04398855d0ace15a49d290212c9a02dc7c490430922197c9e3858f0b0e165c716881f10521434285882b109a137c2bc86690ce23eb4722900f28064ee47b1802100de0184756819b032e064c7e887b306aa230c35383210d9652ac4fb815d191d39162ae8455089e019403184a72ca6391c72286572cd31b14b31c8bb1101594e11b87b31e814e967fb827709ea3c4402284f1206e139c81581330a1213744288825087d1df63be808ea09359348104f41894e15ac4494c8189264e924c3c0670ba2114a356c66518124ce213bc2771fed15162b3856909461424640427784ee01047a08ee084ef41242da8445104a227cb29866504ee15141a586928a8b2fd482496530cca16d4222881f109a09dc09984df0306054c269966310521e442178e7b0d5e13e429a8545068a1a2c0ae86ad2042144c4c393472cc308dc9d5c7550ade2eec36653479c4a155c63b49878a6a15742b485530aaa32646448987046e1d542b780f927551ab6b26934709263e24aaa8ee08a8b19942da8445104a227c34a8707208509de82496530cca16d42228825113e3c4413b96690d2909deb378f112092594c33296630b6a1114412886d103e21343e4882b085e2fd473d87390e6215741dd868b09e640dc284850d204259347c482770a8a08ac35687131c911ab612581830d5e135c0d087a510ae1ddc28280a500c6) (q (ReplayFast.packedGroup 6 0x6647aa81331f393d562b48f5f280640220ccc1990edb179477041998bca06647aa8e768333172c2e48f4117ea1b0c07c8f8d053600dc0cd8f9d00121db404840f98b9617247a085710af23d540888fad01f22fd4361942b1c6503e674385c91eaa04447d685cb1e8215c471994b52c8e172423090091f5a04cc73a85c70ae215e42bd857d0aba1114221881f105206640ca884d0f46138426f81670a0a06b442f87b301f23fdc1ac81d7052e09827fbc5691ad213c429c86569fa316fc1ac945c9f5b01147194e878b9617247a08f5502223a1c7ad82210e7e0e542e193f91eaa04442e485cb1e823a1c7cf81311f1a3e762b88f9c9d0f172c2b88569280611847a88e8702623e760cd84431c653e362b48e9f28063a1a7aac4f51ea93e262b884449eab17940a981af03ae172c2e48f410ae215e45fa86c31c66011ca154f418ad23f04a018f549dab15a476a4f11851a0a6474341d78ad2075a770c4f51ced39ee09294129cef3c5473d8e769d5b159c2b480b7092139ee30286071cf33c1cb268ef49cef06bc77780611e0616b40238608835f0b1c0d780111ccb13cc75d4e558496169cacb41af8e721cc438c8011035e0b1c76e870b1dc938d6827870b207d21461638edc835f214400880530e72085410e8567058e0b0476e83eb1d8a07dc0d783d71d92364e0a1835706421624134460d8c1a3272428c0110e070b1c75d468d827a19c43fa40118022593403087030b4e1a340888ef50496181c42884e509e23c2478d8f03086a38d2428c68d0022593477a870300c23c3430385a71e06010438593408d1b1c0c2bb80110d1a0184b268f2109e63cf479686070142169c217804110a23d2c2748f3908821da440f882910460f54426879126861294067862d1e4a14ec737468d8e060044279868c991f35949f0468d80c2169cb268c8f1b263e147bc842f09d23e0c2208825113e3954332868c9cab59349d98f929c0f3df4a018f4c8d1b1c143464d9380c213a46c98e071ca713d48024e0780c213a46c98e530b4e381c33084f5206a19c43b48fb907aa050c1ab83209ca701842e585c91c8b13d45fa4e07885e181c1258e069b27181c12585a71b2610bc4288657205238d63328e07a80e11026c9c6070496169c7f68e331b263fca647c0610b4e593427484f5191e3de47f68e331fe6401412586071b2710d4382866526b1323e2d3964d0082111441488230f224d0c5f58f851f261b0c7b9835d0ace15a46c985ff0922026c01380cf03924f6a5f5c607008229762d3860890a310bcaec934508811df630395aa8e07018438185ab1ffd1c0e03080111e2a13a4817964d1f1a1df42b3856910a212242ff8fff0082569c125870290a3214478a4885a766413a428c0c509e6127a41dc32504d11df62b485cb0b9201923b7c02702f11c0e21a93130f764f7c338866507aa3ecc252904e8dbb0174994461390521e44acd460d9caa14e472d46098ede11122bbc0112c9a095cb274541ab32097a289c14302f1143e09e830889fb128c4c344fb87ea3e7223bc7ed060911ae1eb961284e7172c02e829304e5113e2d69362889716b412f42778b561112032d01328063d92008c01109e601920ebc5cb0b92061e78e94031e61061611e875d084a04ee9c3941a826f360c222406580c23c1c0328f030b560104222881f262e128cafa8f1480c701740314065802201842b48f0528063bc42308e811e0601942788f1a80cb16a402e829300c700d422288290f0604640474011818a018410a821d0aba15a42a080111e1a3c1c73281f31e3610cc05185a91e060104222881f105220843e493170f061e44444811100c611dc2c086090c1a0194782940308c23bc4740805d03ae0a4c3b393e1012209d40c286bf0d861b0470381a080cb3c6c7868f030b520104222881f262e028c0628215043a07cc03184a308e5018e08885a900821114412889f103e20ac2198e650aba159c284850f1e1210ec9d68ef9049a199c03186bf0d821eec304846b1106217409b84ff0a06019422941378ad238bc29c8c7e822315a42e585c91de2500c78240638cce323a008c5130a82031403087390e6213a4008842f0b56010403181112036409c3328445103e046c3dd8713093a408c3828a5c823715a42e585c91eba500c8034111808201842d5842f09d2028c08d811111b6207c4148823262e1e449a1847704ee40ba08dc0412bae20dc222411180c216ac2748ea708c21114804881f262e571a031c4e900c6406c302902e80c715fc2bb85130a82004402080610b5603142ae8569088a207c42681871cee409c0318ea3022239bc26d84e1001a002409d811b026e1c0c7ae41d78082075c08b80c8826f207c3e4804105265794139877d2b8203eca75411b8ace15a45f541119cee01042d584451042222440f87c9105615dc2ae85690dba143408d95f3200e500c7ae805d0526579413995210be60bfc2f886b10c6a06043608111022e4e5208dc50d0dba39dc02085ab088a2084421881f1052160421780c50aba113c09b84fb09ae112c07c80a1023513ee24b8e12889715a426b844b0026401c02e94031eb9046e31b8e77018a157424b8e230d7e1b0444188850416184c08d865509a104de426857f018a04dc26f8183092e2fb2227c6370a1a1b7402085ab088a209444f88290f22) (ReplayFast.packedGroup 6 0x13c428081870afa10bc07b8f8d11b6207c05285c70222093433887bb0bfe15a44d2940310521e443d1884d0fda17940d785e7006e159c7b085770ad6066c0c98f5d1c661244756815d01363b5435fc1190191171e28081870b8e16fc1ac867709e258fc35345c7934a10dc2be842f01ee3e3446d88211086209444f88290f46207c42685e50a02061c0d785e7006e39ac2ae8bf51c0e171c26f84e11cea065c0c98f5b28564ce436086bf035a1ff4282885f10ae1ecc4388653022a15bc2684f5b8a02061c2f28ed9869606ba73ac57d0bca14040c381af0bce3b624d2c57d085e03dc7c688db104a227c414881f0bca14040c381af0bce26945fa8e07201613947aa8e31022239d476cc34b088539d67ad80f71f1a17942808187035e066c7a083511c8b0dfc1e74e31885e236c40f884d0fda0ce48188443032638ca703cbf50fda15f40a985670a6a13e421d93ad2cda04424d2cf5b0afa10bc07b8f8d11b620a43d1881f0bca14040c381af006e02942df84e71eaa13c4805857703363d041af8269002e26941e7837f0221269642685670ad20934338856b0f76401c2ff84908aef179c0ee8160830f15a40c340658ad20192280c5e50a0239dc2bb84e91ea922b62ff86051d5a3d722bbc4350afa03dc7c6803911b615dc414457d8ad238c2280c5e701ee3e3401c82990b5a15a41a382610f7a1f143f6884d104e5604aa2857d0326500c70381111c663d5445685011db2139c5fa48ad934a22b2280d4350a0138ce338830709be545435b95369c0f15a4a0180f71f1a591c7aa8435115b236c7ef45e7826604c42f38f550d0204422bec0f71f1a0a6401c85ad04c21f1441384451eb1113e01c844e8af74cc47ce45778f8e113a07bc4610afa179407b8ed5002200f40ec85771e623f4408890130582568c7be45778af616442f285ad0aed03de230857b0b1e0b1c7568f31200e16b480995f9113a1f1c07b8043068e098a2bbc5770bce010cb0145e78ace04b409984e31ea915f62bd859317ea171c230857c8b8f159c33286671eaa4eb4088457d8afa3cc41238bf50b5215ec2c8858f014a17942e385e7002239dc76a86b51d5a3d5480384351c0d179e5fa857d1e6216a47ef8043048e57c422245c78b52207c07b80431c6515f65fa85a90af6161405285e5035e5174192857d1e820d44088866702623f7c21780452b4e09343f687bb06120f5c7be964d0bce401a2bec3250bca06bc0a98bf50b520e6c36183692c8e3d5421a86650d2622a445693430afa593480390130c0a4d722bec0a51efa3954809457b8bca59742e381112c8e15f47aa8f410af63cc40d78fd117ea0d143618fdf0cca16ac022942a8af7171c088857d1e8259747ad85e51cea15ec1a18e451ced39d62e381110afa3d0414b85ad2cba56e47ef4e33888a3f7a703c7bb0bcf181480945c7acba3d6c03682210e7e0be42e383950509171eb2e8f5b27f251dc07b85c71e62195c5fa83390cae2fd42d485e68caf0d7ca9a45e79eb6199c73a87f3104e51047ef45c781ee010c19a85ad05963d6c2e38ed505ae3df405082630f7a4c4c3f682b10afe39d22e3c0491eb6075e0368199824a026207bcf5b0bca004473b8e7b1da902962f285c30b96172407b80a51f1a59740cc81af1cee075c2e38111066e39122e3c5e50b86172c2e480a51f1a59740cc8e770afa3d047fb8e448afb597481041998b9617240528f8d01ee0c942e18f5b0af6075ca2e95350b122fd41a283391e820664088457b866a0d04088900f1e8106667ad811b86fe0c7c01095ea814b15c42f28e33007602940d781d70532549c7c440a58b92172c0528bf5069603da088c569033102962e485cb1c6600ec73585c70ae215e42bd857d0aba15a427a811109e2139c22286571eaa207c099884d09be1384284850d023659342f381970326141442f87b300b21d9c0528e068bcf172c2e484e71eaa13c432b857909ea04440998e33007615c4222881f109a138428684df10521e0c3d18e6b0b8e15740b085392052179c606502981260244116805b00b259ac2824ff781ee17941a18345205103de07b8e328ffb04cc26f816509c21a4c34a81830d821b5ca4646fb83ba1c2435640f98532098207bd043008a17242e580f9073639ac2e385710af215ec2be85c30aba15a437d8bf5088a207c414884d0f4640dca0193b908c2015c7c687fd1ea2591c1aa8f550266138426f844302ce1d9c0d681830a0a065c7fb80f72cd540de82180450ae203e42e485cb0df62fd4222881f0fda0e6c2e385790b863d6c73a93f91f1a1ff47cf867706aa0c7c01082848ffb0114222881f109a1fb40988443060e064c1be87fd09ce21747aa850509bd39d61b8837f1f3e04c418346fba086011481b81d70b92172c07c85c70b8a15c42bc85c328561b042f386fb1eb64ee423080571f1a0bfc08c82c71da91bee0228445104a227c34a942b073639ac2ae856928061bec44087fb1cea3e7c1bc835106fe32b273ac045088a207c3f68131060e541c2214e6b8ad239d4a018e6aa06f15c42bc9036a08717242e585710af217940d78e7703ae13d40238bf5206f50ac22285e7290d40aea9f8260a05306bc0eb50219eb6403e03695ea9f5b1dec3cd4f9d80860592743d563104506667cf94031ea103e62e585c91e823a1cb2380f91f1a))) (q (ReplayFast.packedGroup 6 0xdf2350c863102507f639b872f0d41069e36788c10f56068e0d381fd034535969f08d65087935ae6b58b11098a35e2af8c555093957be29a849e95db2bb457395e589862baaaeec3c317c157660e283eca75301e41414093a752024a6f2cde5098a37e2aebc0b50d9957560c181811b3957463a5868b0d91573e036806b0731573636b887eab8f4d149e348338f9a20cc9bb55b7806e41faad3c1ab26694ede37093b681a31ac436640cd81a20004066559583720fa2ac4d6630d99228e45d88a2aab7556c0b35581847e07c2ab5c66726fd558e333813106115586b0d8444aa9304c47185545916e1b22a9fc5890b0a0dfcaf5953780420c8a38ec2510e391a3621a868caa4f16ccaca544d8ce251327ebc3311fad53ae2b194eaa8971854a2553418b624d02a67c5a92bb952d62d995f8a91b00fca4b41cf8142073a045c28f0115521e2d395d0a9070d2caf054358b5e57baa16c0352c0150ae2d395f6a80f010caa453f98536560249fc231127d03e62d680f8a7b700fc12f4e078086381a9e2c5ab28814dae20c936aa77300f4b0353ad808211129d2c5b111554e2e2d395f8a70f1054ac4537b882a4e2a4cec75513394d8e1ae954aa6670a4caf25331808e5582220c42f0881232e12588ca917b091c45e532982a606ba7b1c00b1ec5288e994933114460fc44c4533187e60ffc4b153299416290c1fc8966a09316ac467504399ce131467650378142181c15850318a3a123a814c23f2905408623e81050975403e2e985d50e8d402e2ec961486f71ac41bd5007837614ba7fbc341068a422a7e6c61509213e2603982269efb08fc07f82269ebb0bec14682891f993d6e33d83209eab08d40d0493f8a7215ba49ec93d127e168a427c54310d6213a7a6cd3901e22d9a2a8c61d018215642a8848e9e5f19042d14ed58ace533a762c24127252d3e5a784c316b13b063aa95009cd721f440d94209c8b409cb268f929c63199c18349a5869a0ce479247fd86b22692298c355063d140609981311f4d11ae2f28ee10a0211ac79685ad09ce3fb409980430a62580c769476d8cee1a9a2bbc04326660982298c501001601943fe84470bca01f4233446b8bca06bc0a985310a02139c00580651fda04cc2358e9b006e15dc7de819b2b6e1dfc3cf86fb867a05922bbc1af06be236c0288ed302a6085410e81f103b2305c19885768a631404273800b0e72085410e85e50a6206bc9d98fed026611ac74d829b1f7a0d7c16386fb03e23b4c7cd83e9058207641988f7907ae30da298c76d0a0214c4796850100160a643fec0ab1d3514c679685ad0086139c7f68e311da514062f285ab0ffa14047228531052e39ac75f8011007a0764099833d287d39d69e681669cd70a6c2d585e5035e01140998445103e20a43f687a31cea3b04a9a8fd1064a55ac76445319c8a14043fe85ab0bca3b1412b81af008a04cc2988445103e20a43d187911d823f447354ec19d8239f2762ce450a021ff43b685ab008a04cc22288290f461f1c7038ebf1d830cf4ab54531807601942d585312b6d39d609986710656110c1d583069c8b179472284f51cee01142d5844510521f1c3c887a3103e14043fe800b0df639ac12b85c71e5d39ae09980451cd63afc2e3956a9cd71fb41608133008a39ac33883310612059c1eb81d91d8939ae0228ec9285a3db2722c5010ffa16ac39c821d0bca3b34008803d0266111441487a31c8a3ca42df81d902ce0c9419882691f2e006433b832105820faa722c5e50ffa3b34008803d0b561404718c1332c0514063fe85ab09ce002c2f28edb002200f4222881f10524c4c3e38e310a023f22719c857116d14062f280110b56139c280962f1e7114061af850105823e9c81795531f0538c62f28011007a01942d5844510521f1c3c187a31c660a5c14d8f391c623a9a719c03d2b6e3a9c7038f391c6354d47e883251f4e07649bd4e07868209824d2c0512a65236e2df835f04d122b63dd85ff1d591ff62f280650016111c2d046fb86aa14022f3c1dd1e79171e19883471e49140639c821d0cee0dfc18f831d004214022d0c0ab08cd075e74a80ab8092075a005c5e5001639dc0088ec1035e3c742748f5f0b5a091c0328431014a02ac7b486651eb21684222881f0f7622b47b240ab8bca3b84005cf650bce3d7c0328f590bca16842d58445103e02ac7b084f11ed219942e38f5d105610c405286050f76002c25188c48b8f019421880a52c9a3d3472a8f64815701947ac85e50b4216ac222881f109a4c5c2f38f5f0b8e1bec0558f5c8df7179c7af85e51eb216842d58445103e4c5c42688290f221bec41193431d5a3d942ff86550e16189237dc5c71d82076c3fe86fb1eb91ff628496112bad1beeb2695551e99179e7ac85e50b5616842228825113e20a440f87ed0ace10ec9d68f5109ce59b47b445c78ace04cc0988f5f2c4a3d422d0c045008e06bc78e45779c8a3e6a280c27f05ae0faa235c24f09a6088410e873f009a01b432b8fd12a6a0e547cd8151064a168413f867100620adc1638f791da611ac7ff40f7806e56da032c0f70b4e0192088c34b0df503de0888f5509ce04447aa8569134a500c2be842f01ee3e3446d8825113e20a440f85e50a02061c0d78e0709ca3d82088c57d01ee3e342f28501030e06bc2f385c7022215dc7188bf48aef) (q (ReplayFast.packedGroup 6 0x5e246ef5793877e0f0c5eb57918eaa15babc7d3450879184e3098444af1b0a4414b91b0af17489c95b828d23b55e261de8bf0ad8f5b1c164578785465e163e88814af035e0460f57839bba36d41f88c78af0333341f88cd6aeff02f41ee814b038d192e2e9864aaefb1f4c3d4577b80da5cea435c86b10455de605f8527038d5dde87c81d9230d5dd62dc95b8aee707041f55771a5ae0a3491b5187a28645541469186a1f343e4875828d22494bae9759203051a491a918d23123d20a3496754298b6a0114a148696aedf1e4444e862aaedb0efc6065417a0de505c0ef82992ea5505ea0b975b03b2452c1459158aebb0fc46d95751aeba5d4414c828b248517762ee8280aed70764ad15769861632f2bb3c17700a95d96baf8ceea0bb18143039256a0ab41741489054a12f5d948698291212d5d9614d828f24915d8e2de9686aec35d8c8ef976121115d8ebb197610512425abb1d0bb051648aabb0c295051e46d2bafcced0986339a5dbd3bf176e40daba1d7432492481414590d2ae875d0c844828d212d5d0e14c9742ab2302b4ac8575da126421414690ceaeb743c414590fc8487090c2155759852a0a2c9165757851e46dabaad055051a4172ba9d0f10526439aba8d1ff052646c2ba7c27907a15cdeb9b83d0ae9b04ccba5c5b508855d262da9206ae8f2e5467883c119ad5d168fd8293235d5d0e8da829324095d061b7973786fe0db28d9c5ad25d942568d99095210e41dc148907ca12b5cdc14b828921295cdeb9b90b8a3675d0414d828f052a46caba0d74123560a4c8ee574185320a2c914573f8b6216ac902573d8b5a16cc2dc92d4ae77177414157398bba0b7c1415737851a423a854c6650cce42a2b93c28b2e4d5cd63338694ae6747ac8d6829320fd5cc6850828d21195cbe3328694ae5b20dc23a572585165c92b95c5ed01695ca632093892da9484e90982930532469a909d1c30516484ab93c05d26dd5c9602e85b326df00e49b78260a73312c49cc4093919e00ec049523980be017491c5723808a4dfab8ac04320d95b2e96289872469529630380a1294a032ab5ec5b1275d5a76b8a96bc98a70ebcb4e4b7796ee314ab5ed6cb2d7902d63ab80b508492dde1e08b76ae431d6c212571f8b7254aab8ec3a907822ef2b8dc4f306dd228e4518658ae3311e425d5717841e087c09544ff8d5e13fab8ad6cb046a08bc5c14dcd9b9a0fcc1ff8c5c9b9b37341f88c98ae27038424c4c5398a60e9c5c356d1ada2389ab88d71107e60ffc6305711993e0fc46e9570f96422cfa30bc7430e82185c15f96dd0172089ab86c5490e255c2e1fb8da4816b02d43655709967e1004582570780ce09d2b04c1832c125402b82c17503f15c0e0ba968aa6c31d2c9b056f98ac61abc9ca4b21adf22b241fc8b20ae0314f499a469b8d360db2b7fc3f507ee31c2b71c7572dc55bf602480eaadf710046e656f987e60ffc56356f78b5654aab7ac0b52a015afe34e836683fb1cdcb5f81fd0c755abe18596af07d15bce2648ddcade35bc41fe83ff15895bc656c83fb16295bbe39b872f0e295bb63578b1aadd7006c01480eaadd3116403d557d802a55f2b73c20f072d143e333850eadcb07dc27981f096ef2dec1d48b76adc71d2c6fe46cf807e1b3ab70c30b2a495b7e15d80c2adbb02f4b634da998d636a41fc8dfcadb35b6463e96db87e63162b6cc3ff07e236e26dfc3f11b7d4ede20893b6adaf1c542788718adab040425d56d38eaa1d5c6fc471f8e3e544ab68c4c31c195b3e07f807aa6e300e49b856cd80724dbc12d4d9d8d5e1ac46ce56cb847a08c411b8b7aad933104621853718915b1e30b82bead8b03fc0c7807aad870cc493c4dab9c0231b41fc8daaad832eb45bd840117c95afe34d940e98c70fbc1fd83fd18c55af65ef822b18d55aee6ee8ddb09863752b5ccd8107fe31126e2c1ad0356371268ec53b1c3530b661683ff1a395ade33b93d2ad6b02cc0588226a087410c57256b3802a005c086418b83165ab2b58c30b27ea5abe10b8394a76f157c9db893e9abf14dc6af56ad8a7206b499a56ab8876546c54656a990ba2062a42c6af0306521436656a780d60642acac3132b295a962a481c6ad471a8c38a56a18a6a13e2b4fc5910b2e192ab4ec1810d6259d21d9c3b313ed5a4e0d59386a6931d0c39b87410e7a18ec9a4825304aa5a4ab4dc3950726063c141569990ea15bab49d69307315a5e3458ec0ad2b510c2b75693842e0fb2b48c04f02f15a3e0dc968d86160fa2b45c55503f15a26128825507255a1e2e985fc9e5f1914797568586260fa2b41d32b1ea95a0618783948e3f215c45b86cc8d9f16cc12f46cb8d9e1c7c365567f8d5e1b32b3ec10d044d4d969b29502acf7155424f567980fa38b2b3bc5bf25b159d6a4286c8ace734bc2628d2cace31394299566f8eaa344ab36c06f097559ae36b9662acbb0c2c1b65653a6ca0692b27c30b27e958e610b839886f706041bd45058d5e1412b17c18103411fe63fc87a486fb1fec1be561d808e1112b0cc7430e821cf41cc83dd044d585635883af0d99584635285c0a99353240d0560d8d6206049965609a656069295dc70b0e0e4aeab03c5bb218d580e09984deac0300e4227805f26dd57e63aa81a526561b22afbc895113a4c4c3e3930f04bd4c9e2e8961890274c9ca8a47f98ff2) (ReplayFast.packedGroup 6 0x509ca6740098b960dcc14885f3110e1f243f6827500120c1a73dd4a32aa9214681e8e7b1e7a21447f98041278e20a43c88feb1fe6031402093c710464d0c2d88e7b1e7a0b047f88f849d53092c05087669cf73fcc76e85b91eee3aa473d864d119e208c9a1903d269a0b0c7c24e7b9eee3aa42dc88cf2a5620a473d828b0f8e3d8479b85d927220d2481f4f778b72011c2328e7b2a513b767bb8ea91dba119473d4ff1821e15a481e849f269a4e842638e089fd7032cacd80a31f0a593480e4fe5899233e276ecff31dba00fc2dc95289fbb530c4674f779dba3f7480e964d1f0a02847bb4fdd9dba028c7bbcff31eaf00fc2dc8899919e20a43c888989e935cb4a864f0d8b6e40acb974e7b80c20a641468ea902d2002c81f8e7b069a0bf47f94e7b9e1a004473d8edc9c5f19942704863973a309c0ae8cb690b3218c42c41c3847e03740fb4145828a38ba0dfc1c3037d137602484dc8e4f0d641f441459e92158c2af85611c7e0514709847909ce1c9a7a4c4f102893b460e286f307d13ad61cd9392837f06fc0184e99af36168a708c4570c8a12fa5aac6e70a65211e25c84bb0e6e531a393c52b0a5a1cdca654721aaf24d52377c1c528fd1baeb0a932506f505162b1855f0289136e37586ef0b4511ce31f9318841316dc38483492e5d05160a28bfd1c8e158c2af820907863402104c5630abe11cc6f6820905e22d5c0448d0088e71c9c100872107822d52238c101097d0c063e386ce84131c9c10082090e424cb20a2c473028a136c75a83011da211c47f28f4910822134708884688e311c498b889527150c06180814509b63ad432a85a90aca157c265884b108621243c88897111e118474c93bf1eee57eca4382931eae3ede16b85e09dd30ba42f04473828a136c75a84728603051426d8eb50caa15942af83011fb93ad62d48eb49c2315842b184931c21136e0a285a91ffa10f440f884d09b63ba27c8c845105d3ba67c885351dd13e4681684e520753d9e1a294ce9073210c41c4301860220bc42284ca91572254455484789b63faa239c1451fe23ff42b2855f0caa132c423886d08e53ad675a8f489dd33c64774849508f238ba7a4c5650abe19542654f198ac2158c2af8e3e9c5f15942b1855f1c5d3ba62b1855f1c25384628e8e109d6b19d421e44db8cca15842b184da8a7f01b480544738ac2157c23944dd816e00c2239c7050a7d05160a2900288e315942b0860508e10c062b285632ae105160a28f19008a5f242b285630abe207c410882b1086132c239904708be119418044738caa4132228c82b2a8d0c0675a901700be11420a2d0030aca158c7c88f490b723edc75a8145202e017c1808450828b3e447a48fb71d6a5f147b38079086e09442b285610abe543440f8821262e213442184cd02323ba402781450062026c05b8473204905162b08563025a051426e90329f6f012c7c88f490aca157ca86881f104220ac42184cd021e02642b2856300ae01bc22890169f235f1cbe58eb5008215942af904d278e207c41093131086132c32a904728aa0b041ab8f912aa63edabe5c0410aca157c08c84cd10862084be4d3c720995f1e1638ee8af8b0a2cb8f57c38516579abe0c671060d5efe01a808eaf7b1f1c22755c18b96017440f95c10f92539abddc7070b5e189abdcd45d0b0a51da23bc28906e6096c78f87bd0afe11dabdbc4c9098e35a2bdad59d2631034613680d1053e1f5c461566784660224b3355d38182574a33cc67d0cf21d1abd9c22b045a2acabd8c4d10ceb211441146738cea19cc3a356f584721d5cb7a8424af4f05ac0b88102a8a303eca2848318eba08f4212881511761abc36681832f4e0f04357875d047a157c20784c30ca60614212881510221e9c42d887f1eaa1414a89866d0a1604cc02f8830af4f0f04bd357af8e4a1b32bd6c75d08495eae62381a0af530ef404497a7aa06514ea2994208a0b060c28257a5a8a65c82bd1c3c128415e8631c84150ac2205440c881110b64e1c43f85150a055e7e31594a301995e6e014848eaf3307cc0628e9c90d74cf44358542ae570944172548fa91e0e623f5c565082a18e43f582d4abaf08e405a55878c6a21fa5b0c3bf2e552d56aeb8424966f186424448818dce22045b0490d8aae1c6a440c6e7121a2cdc1798880964f17e4ac348818dce5e645af8ab70ea62bf431a86e9164e1044368979b16aa1abc0c1887f11021e9443888b710b61b24a89868509a62d7411b979103425e7629a815309f15e6e2af8b5caf331b9c55b86e707862ba2bcbc6a30e352436486841f05ed243637387370e56197c485890d2f2e17e49cd57978dce1cdc395865f0dd22c9c2dd871b2f2e0fc456857978ab22d12ac3c5fb273520fe41f87e882d311ac030416382d2000c0b15509848e0a2c02e958704b537a61f98c1a9b4f0304ace95090061319e6338da707f237a2bcacc1d19ca0fe46654dcd87e632726d4cdcd1b510b8e171977a9c9f393c72d853b19295dce688853b1849022e01b808aa90716bca415435807a50d2b9fc2bb2ee55b8e2dc973eada71d54b7156b786b25adab40c7532da558ae1ab962aab2b1ae4b40437b875e0dea07cc03901f14ea637695948bc317849d444ab8aca12aa3fac24d0fe952862ac94a0af271a8c1b757898a6a0612b51c7370e5e5a8aba3d7472f26))))) (q (q (q (ReplayFast.packedGroup 6 0x1c52514c413082a270a506c43708725b5247ec5492bb919ae47e8a45004a0074017802b0cd6272e21c8553092925a621c843b16a923f65148a0d147a28e44e5896908725cb451684c511fa037caf84a0d9472283421b843909865caa506c4c911f9272e51c973d14821d2c51895471396105421c843b0abe08c429e856f10e221e4441952d14195cf6aa389cb086e10e43188639097228b2b96c437087251fab95d6d5145957eead795fb13155b8e1db83bb136d551e1749546adbf152ca3d5685870e0a12b41d75305325d6ab3ec18314ed594e44186af1211592e1069392ac275d0c3859750ac0b0eeca8f5601848210aa543c9b3150e2a4429b9750aa8f0b9caa355fbabf62a62afec439092929b626284c914d957ee29c8a8cabc71d4caefc5ed2ccd577621c843b2c0956bead7853b0a7a2a0aad7c97d0a6e25e2518c6af1461551e1759546aae305d427c555986160d9aaa3ca35145a28f426388fc946b1924aa34a0d941a1b5c3778a34aa8f10dc21c810b0981542610b820f03e9532e21b84390c7e1302a63c1532f55530e074849ca8ff18fc25c547b83765362a34c24103e91ffe11b93610ffe0deaa1ec3ff1871318e61c8c632ab14d8e9b1936586923c029b1d363229e0ccc89f536386620d2c8e846758cea133a996cc1f07fe33ca992c30b07a541360e096dea08f02fc248503f83020ebca81503dad6a59f26e8c3bb196137361b083d29b5736ac6e68c5f07fe37426e6c3f11b9940462c3901099f733ec2628d0c890f0414243503bae7a5b8c8f685a723d540ce68983bb196d36be2008daea05b1d84af4502b88ba163c24850258afe0c2280ed78f0c55147628e855aa02b452c19891cca003013404c4ffd820203f42464ffb80823fd62d585cb2ac13fa60ec81369fc70b2c2f0412f839a04bc0b34dc787ae371c1594487890e4c6273ac1311ce92fe62628bf89fb7060cb2985049f8f0f0c0c193650a09144623486b728f6140c2238511098218c443f4fbb8cce0cb40044f99a87a058a647cc8f20913e1637883ec9eef16f49da4f7585820b92795c6190a46123a78fc3e92b393c061a3832f22e915960798565102a20643d38797041606740e5c1cb02393b3e0c095af06f5315e14c9600987330e463196ff18ad3a5e08782f69ce70f5c3b4483b8b7a20ea6c2c67b0645348616e82829a3f16e49d64ca1882606043d94c4b97da311eb258be6985f085c1f449398d720e5c1cc830f07a5062e3aa818a916b1bb4b4248018dd24f223f8c05d0fbb16ac17f4721877e5082347c7370e821cbc8079390856316cc158466f86a60f4a335ca29144e00c226cc939126e00c2151c5ed054511de23b83b317e111de1da83c1175d108e0d18235188d108609e97c0881b1cf4bbd8396881301042228d8301910f36129824f05910f166c180cc875316e42d692a086ef16c42d585b525d90dd62d59748826f04dc06642cf877e5772166cc11077a37fa158c03f0e410ab62c785870bf90aae2ca858d0bf909c6129972a84df0c341c8425b8eae060cb41967e826b52bc0f84003879a0c9409a8f2b05f6106420e80031eea56741618fe31ff63b3c30285b326aa136401f94690f8a1bdc383878f2002405c0678f0103920fe41b0835b18963ddc7dd4003879a0c9409a8f2b05f6092420c841b00060f5c7cc814f0f023fa426c803f086a09bc80095e3094a3eec78082890266096ca8487bd1d2e1d9c03384611fb509be09a800307ae3e643c08f2b007e106c20c814f1fd20f3419282fb0b6e22d433287bd0f8a1f0c3e487a1113e20049dc8f0106a63eec144826f04e21b0c7fa846508be3a5c7ed85d129cd09c6aef83c484df04d4795800307ae3e643c0841b0832053c7f4803f116a1f143d093b91e020f3419283531f760bec14487c3113e1ef498986650b6e10d426c8249075209bc3dd8271056109be20e84170556328a001d567083610640018f99029e3fa421a81351e561e0401f84d9079a0c9417d82491ce610347dd828904b61ef43e287c326261e3c40482ad05660b3c166860f084209bc1bb83750ee657f409683230cee400420481d50416220c21187010809102620480c708061c0411c9394884304d479582fb1f760a2420c841b1975000e1e68325026a3cac17d80032ace3eec144837304ba15cc78f4003879a0c9409a8f2b05f61ef43f6800308423eea001c37308ee000c18144218f7a10843f69313079a0c9409a93df05663a7400683611f0a0c22210c6071ff50ea61f983a90d1d04d668f8f99185e39cc17d8419081a106c20b8ca11f760dcc1638ecf058234847fd8f751b0a0c9caa9842108460b3c16687dd0fe20c0c1828139026a19bc33593949943347c7cc93631e0204c4650832506be40043338d1f1f320b041638d211ff63dd4b098ece99434d8c7808d1f1f321064109821b058e34840f88ecf0662076461b4c2f994230bc7e38f98985f32849b18f010832084c10d841d058e34846178ece9943328468f8f991a430b0480a4d1f8f023ff47fd4ca19f76106420d841d082e347c69083a51941405e01e81d9019d400e2d98f530d9d3ff620c841b029e3fbc79d8fe9200250d47804ff387f23692617c1f103b230ba7f8c5cb0be13fae20c841b06a60c6a7c2c66720013dde1b98f989ec308d411c8ab89e7b181c3164edd887a) (ReplayFast.packedGroup 6 0x28a499a8183140123c620f9547120a0bc447849058a7a1d3c20a8905266a060c1788908920b03ec076843708720bc425d8904922b107caa389df082a245407882f11231245699a818314f9173e1ff866b0b9e0bc448c84c905e62a722e7c74f0a7a06b4118856f10e61ebc1ff95470dae19ac2e781e110ea1e9c17988e1030604640cf48e1899229ea2e7c5cf05e20bcc48a45cf8e9e15bc43c855f05e223c420a86352ca5081e0e6893b0407065401780250056007421d8203124205d427c855509b1080e0ca843b040626140ba84f90aaa296a101c237039a1d3c0ca855f086e10e421d82030f4a1e9c42b88750ade14d427c81750d1a56bc377884712ca25c4a9684a70a0a25d2101c1cd032a0c9421d85cf123a05d427c85350aaa152c10186af1499080e470874f046e15bc43a88bb0d921a2434386cd10b610b410182072a0606842369513149911b601b85c502664ce43cc882b109a1eec26f86372be61412103c1831499080e3a782370ade21d445d86cd0d9221c4430885b10f2157c101895308da069410381831291254e11b874f0ade21c42af81a1288a081c4a4d5cd14e5080ea898a730dae50cc101888288db00dc343887510b621e4216843902664ce43cc879f105621344128e2f09be412436b85051106017caf98fe108da1d9a48ec2370e9e10dc21d868d12ea060ca8181a100fa23960a984f90a6a15bc43a88bb2a3a1b322e7c1950786254c21d817509f215544d041cd839a5cf421c843b0b9e06b40d58a8d0dde28922e7c94f046e2a8c3aa81cd0a6a15bc43e881b10e2253c24b8aa3046e157c2e689e32f46551a2e6c4150eee03c407d891c839b57f45304195887206540e684f1298629820e6c1951546253c342898b09e20734aa389e30b9a230414383c3137517363aa8237086e10e443c893f151a536442381a914de4e1c24bc183150107363aa83c1039a0a1e7608a80839b230443c893f2d560fc451241958872173c2788195146a551c1ff897112da131447480e1092d06562e685cf09e21d3c342843908760a1c29595fb032a19aca0d8875117607341ff8984839b0ffc490868d07821b220cac6850e9e239411b856f10ea22ec4ca88e50e9e073417893fd032a2524476898f01e2105499a4949a7fa065411b856f10ea1e9c4a489df11e20f0c04481a49293105411b856f10ea22ec34293fd032a4cd407680f101f6246448283c30d96532c2f68914832b0c940ca8193216e43041af864f85fa4212143c28729b257ec327892112770ffc33588e585e2239426284c912765cb44a4464f8d0a1b443a782370ade21d443b88bb0f2a26541ff81d90cd6193c4ef82f1281a2464457c0f10239193e3a78685046e15bc43988af0e1a21d445d89a70d92193c1e18415131d269e34286af13661b2c2f282f1283a4ff44d3961306be0b1c88e49b38786269a327c2370ade21d445d88710abe1b2443f86c50786193c17989b2932b261434686c90786254a346c6af12e90a1e39b86d10e9e157c21b84390352086426082870a7a24844c2895712ea25c411b841503061abc3464287841a1cac34282870cd6506c1ff8875124226144ba88bb07823b02143c0250b264e4c1af83c7050e0bc417993fd27225d44476895314c60fe44ca4a63887210ec37784c9150d28861f283e7041a25e639593928d1b18e473045cf8b9a1a1427881530d1a173a496c1b928d1173e0a9802f004a00ac00e81f901d213640a981f901d250643a78437087208dc2b788751176173c10c81b909764e8452d892d0cd60bcc5368914925b0f04a8097c08b9f07e40749419086e10e40fa9469042219ac25d8a5b0782540453145cd89e217340ba85ce8d1b51ec346876981d207e237fd4b714e5173e37f832503f251ec21c843b01d21a348cc91930b9e45bc16286712e0e459237fc1f928f60c94b5b80e90b9e1a3629b8a4e8b9f3ad48c245cd89ea1d3c342855f064a10dc21c843b144257ec8cc9185232646343b483d50b9e24844bc82370dae15bc4388873115e173438645cf886e463421c9193230a10ec8cc874f0d0a157c118856f10ea21c443988bb115e173438687230dae2a2436489ab078625022e6cf0b064a1bfc30285b105fa45241ac916f049a1a342e685cf10fd1da6afd91850e9e1a1401585992f9624b44b28a17046e06b41ff893f2a8e21cc15f87af115e45940f087692f555f2eafd9185005616641f99547057e45941eb916f2d6e3ad617e914894431d3c21c843b0dde5364295820d0e5628841fc83f3124226144ba866b030608dc3579393073659d2510c74f144224b44b28a150d5e060c11b83ff2cea3ad4335491d923a283453757c9897224eabe3c2f10cd55f061f98a1494c724242628a62af571c3436c86d7142d5e6e20784152a8e2762badc6330c6a5d4e5338a3513b15d262a984d8ae7b5cf42aa855714c15cf64b6855313155cae20784152a8e26fa7bdc21d0e8d15ae02385b91ef615aab83c13d07ae0c2498393d4abbb131c9a9483789464eb441b95f4aa23596421e549183720f92a1ec247007e028ca484c63848e16cc302951104c527aea1e8c6291eb03c407d88f5141a27aa5aac30b07260e4439a8c2e88a3114440f4a458b62233a520c5b904bd28f62da82fe947316c43149345119d25a64b48a8294631744b834a2d8e6a)) (q (ReplayFast.packedGroup 6 0x356a1f6c25504a61bcc1f64451845e08b447d443b846a5e947aa44398b6a111221bd17f0caa4602216c23f2dc90a1e25191fa839b085c49a41958e9e15ba0bcc74f01e25ab2053c6d50da6160a017c2c329f100ae11a9720803b007405389cb14b500962a984f8803b007405389cb149900760538179050e0654494894511fa2504490819f10e61ebc1188539035a1a8c01780250056007421d81cd03c2054cba484f8839b00bc012802b003a10e406284d90aa612720cfc755127d0656053819511fa272c5274195814e10b4143843708da11440e686a3030610ec0ca87a5033e054c27c855314ad06560e681830ac625f4bcd8911035a06543bb446d886e11444888089135d114621b80a703061abc2c597c70eae08d45068a6705d22764bd08424886f029c21686a303060a1c357843708761d5411b8451141a11b428a858b11ca06822c5c39b0782090c335451580fa540c1cd824311a911b611b87550306158c3d287a710ae21d4a8985052f2224fc286846d12e212a43c24497a8865e42228c42d050e029c2288153092e272c4b64497846e1d540c181ad127e14e443a88730f4e1ebc0d0819f03c20f0c08c88ec88a308dc3aa86a30306158c21d84f90a6a154cbc8887510fa216c2828497035a114421b843901da12a425d8a48892f21d43fd887111d211b424b877701e603c44b88a3512ad125e0d481b312ca4fd4b2782f906f62582236c40f082a551c4ab4451ad5a32842078411082a551c33589c70b9e270a216c179085a029a143c179014e0a1c216c9cb13d10a1e2ab843b0d4655c2100c4f503f105e60bc8201005e0094015801d0872125426c420182f2029c017802500560074ba4417983060eec35781790cd61d5c11a8b1307761e9c45d81a106961b220bcc325014e167401781790482155c14381f52a1206e41909601083e551ca538200850f029c0bc82078aae080e27a871a84035074b214179814e0bc40bc815d11d225f40ae84c9098a080c4c0417985e20734192801d005e05e40c183bb0ac610ec0d087a70f5621d446082012f223b0429a868509f1080617881cd12fa5e6c4888195299206a40d68968839b08ac11988e8814f073454c80a70b3a162c35381cd15460804143853513f6253c5408563040e107caa389e3082a0eec24b8755046e15bc43a88710f4e216c2e681a12a2605744c596df151a0bcc28a958715410a1e4fd894f083e551c017801d087613e40a9817904820bccb6f8a8d0776125c14387a5034208dc54c428793c62a8431a87530ac2081c20a887f0dc22894a4e8a60840f1abc5404201839a029c4fd8aa3129e0eec24b859d0b161a9c21d866b0eae08d410094c709f1080611a83bb092e14d454c979110ea1e9c45d81a106960a1a0e6c46d085a029c2cc81cd129a25142c995d1116e1d2c20a84370872157c20089212dbe250436b887f0c6218e4be441cd814e10b42cc859d0b161a9c21b843b0d121bbc33588df0e961a2c0e6823704025b7c10384f902a61bfca5b85370ade4b7496988750f4e22ec0d186cb08a24122103c2f3046e1a2c3a585350ade21d445d8ec105e2238448442018e9600bc00e843b02f21a3427c95d10a6a54120e6c68912fa10b423686890dde19ac46f874b014e166420a96df11e218d41038201039a2a0cb3595d091e30bcc5484207885a1a2446f868b0e96029c2cc859d0b161a9c103843b09f2054c0e6967d2ce9237e4c2843914b603a4af846ef87fa10b2344c4010859166647889b70776248a236c42d08da4bccaa389270776277a236c42d08da277c1fe954688db10b42ce858b014e1a9c1fe868b0e9610ecaa3892713b2274c11b8401296e255c0a989cf0aaa13e2216c0a7125211b4aa389bf120a24a42cc89f70e96237cb9589f3046e27b40c188f50d1227bc29b96ad0ade21d443c87a710b622ec2164689ae5610e421d86ef2dbe279c4ae81ab2e01166621c843b0db21b5c4f386ef13dd11b605389f7078227cc7358598885b157c3a5842d0d5e060c76094452a2659fc44195030d121a1c2364599a83614dc1ff89ef2dbe25722c9c59d0b1616642c986af1279241647896e3132123c646e894d077224a246ec3b7078627da288c30b06c9080eb968970814f029c52b80a7040625f42aa851090ab1d8c76245118872530a103c55514ad080e0538a99014e251454a8a570a22244410389d9141a299c07d8639040514460ca82032eb62a44b968a670c722764103c3ff2a8d080e3a5822b2cfa5e6c21c843b04062a0c2a394d90a5606a436896f914ed080e3a5822b2cfa5e6c2b086d7035a082c44181cd8d5e29da0cac0f301e25d4a0aac5ed2cfd029e10381cd0406065421c843b014e0ffc3358155149e1bbc1fc8a1082ab0554544851102a621541fc8a1690ab14f43a782310ade21d445d87fb0f4e173c5019507207e585414989aa8b9f0f1c18583688a2314f4288944514e514461e189aa82ab14f421c843b0dde151c27c94d90a56054c106872b07f228549c9839b2889029e05383ff0cd5029e20f95470b9e054c0ad81550a7a1b5c3a782310ade21c443081ad0a324de443a885b0abe10b448a88f1123228a448280ed040a029c07880f301de23744e189d100261ffc28888552a85246617983c706d20c2c1fc84c914392416118853d0e9e15bc43e855f1942) (q (ReplayFast.packedGroup 6 0x23ac1fa9095078e23ca473c96712fe0bc43ac8951123e260c47395df12e5248e264896b01c223b209dc25504a603d465e813b11dd21a629a97968277107c09d895f12a223d40c283bf130504ee12980f504aa32f420f83f113fa264c47a813b10d124861788a26923b16cc9ac491b847a08ec118896705e2239a48aca0b0356259a481c6af14b123d607a8271059609542ca8535294e1c6cb4d88ab8d460f4a3d8c0f504aa093c3d848658a72231a2c6c86505e621942c689ad13620bc426488ea8b1b2194129802300360bc42c68a8f013222ac54982ab0bda42822c6c86504aa094c07a8cbd05e2163450d84c911f11636011801b0132093c2c682510b2a094c455908d20f20a342fe87849157093c2c682510b2a094c2fe921290cb219451b88ab11e30f3451348ab947e1d5407a82f511f61314515863f0ebe197c2f28999145e599c498486590ca095412980f5197a09c41f8897b12a21d74455875f05ea23b407884c512de18fc32f85e513061c841df8815102222ec3f197af05a522ae43283f1079a25aa432c25504a603d465e8a1904aa094c07a8cbd10ca282c12a825301ea32f44c9827111f203c44b18231049e0b24062886910321e5c08e8089125521a63908a1e90cb095412980f5197a0bd41e68a0e8f631a8c1b3466b8d5e060c9ca43ed8ac6158453840f587da03d433588df14450fb61f6866b144d0fb607a83ed0cd609c416582f7049e094c16480dd0cd6288a1f6ca5f01ea0bd4127825305925bac0e483f307d91a8606e82c88b3f093c12982c901d2289a2bdc17507a5114646f899e87db258c0748a0e879b09c4165824f04a6571416440f58cd609c412a825307da0f9c1f288f10da206a40dc80f5148626e45048a8b13120e9413683cd08a2167c28d445190ca1feca8a8a7e879b09c407a89b911e22824136866b1486095412983e5037226241f68a8b07aa093c128846905920fec2cf8451079a1ec49898895274a46b21e6c45107aa0f342bd459f8a722a5a1e6d3d50b664c4c45540f584aa094c1f281b9035223c4335827111ea240c13680f512ce0e941e686a104aa094c1f281b90cd6259c23483fd12b20fb41ea859f10d215ec2ad897b2e26235c26288e68b3f25dc2cf802d04a21c2c28484e3247d21a612a824f04a2094c90e92112362489c2288607015a1c1c7eb924706c2455a350c3ed12ee25ec29b887b0d4251aa3d8c24f04a2094c8d393d5235d1466020955481eb09c4335825504a60f940dc88f511e2240c13683ed049e0ffc2008a330a7603d4164845187da0f54127825104a646d490a92450a3248ec9ea93130f7a3cdc91a40f587da19ac1ff8a330a761004478825504a60f940dc8903049e0b242bd80f508a20384513457b849e094412991a705fa483207ac24f0cd6094c16483ed07aa094407a91b1235a16c428c91af27aa289c46b93132e262254aee88fa8a3300742cf858d0b36165428c40f5803a181c1278253059203141f683d50b3e09542c6859b04a216542d980f5243a486479b87bd26264f5490d851989263a6207ac3ed0cd628cc2b0825504a60f940d483e70da20f5413889050a3221a43d881e11fae010c09880f504c632842bd49058ce256f4a26490393fe0ffc4af48f593320ffc4a8466b85e219aa478c25504a2094c1f383e50e6a58e2335c8f105e619ac48d84c9153d19ae482890305e623c4127825111ea244c11d82ab0cd61c2cba1466b8e9e0954127825104a6425433589f507ee100450d949112fd19ae1cd824f078e2a6c4a38a070cd65a6247ac905120623c4138824f04a2132448a909511ea0f1c47b891711c6246613685ed1339245617982aa922303a4484c2412959241617988f111d613244d849038046006c04c48fd83061d3c1e186af2bf2540c384969491eb095412988f307ee100447c949111cd1e1612a82530f0923c648789ad128602241798a97152626b4487802300362a3c3a68099128608cc155824f04a242541cd85ed265e29d237fc5532f2d09c637f82eb04e123be4bd83f1143123b647d88f907e2239a138c8ed0dfe09c447888ef14ca131c48748f18dfe09c44898a6b098a2a3a477c4c90986240a476c2e90dfd23a691592bd051a477a472d6832eaa414a46ad0f721d20a2c82b42718216192413846ff91aa255437f89c911ca278437783f11389239637f89c911aa0ffc4aa48e18112068a46fc0e9079923561278253059203a44e6485787260e4439687ad841e4e4a37fc98d124a277437f89c504aa008c129801b05e20bcc477809913b60aac04485ed0f0b42841eb90aa833b08cc044819c8dff1e1412a825307ca08341f3872b27260e6ca4889550dde278412787ad0d0a0db437f89d68f5b0954129949112aa249412886ef13c227744c683ed13aa14ec011824f00360bc417988ef0132276c15580890bda5d4427890d48f0b0954129949112aa26f465e840113c10fb60e283ec8dff054c37f887d04624d844ee46ff84621eb41ff89c9078e2704b1789248ddf09541298cbc8dab11e4a6646438c860b92346c87903291a2639a872d2c960fa2335c6b103021e9c3fd88bb03420dec36481532a1d18e6b688e228b9f16e4b9345cdacfe38cc282459d8b9616b414685f28b330114a7984448b270ff463e458ba15242bc33890cc8a2b00ec9a0446d87f2) (ReplayFast.packedGroup 6 0x589480d47718ace3eccb12902e84c314d427c964712a656e413090051ffe3e6c3e187050cce1dc24a7c96d00c225347b1894f051a14d44b989812a5640124c0c3492b723ffc12e87c30f82227c9a1897d8d2a15fc9ae494f92da01847b1894f12fa39dc4a680a51e961c244bf8f2d085e0b0c79093f11e8925fe33086650d6a3ce24becf2d1e9614d40a984f9278a591c4148f250f46179c433494f80c2253429a88cd051a25f48028ed30022076c0a9834d09f215dcb23894e92fb2334030894d2a55233629a8f4b1e5a3afc0088153119a13e44bdd6471e4925de56c8ad10a6e2b4a4bac5350e721cc438c96b692e71c2471a49719d1e41247cd496f8ba24d624b1c5bd005e14d44b1496d805e14d44b4c2c7093d258e13480e7093d257e1358f1105263a1249dc06102d219ae3359048838758947e4402f8a6a58fc01789690a6a08742b3856912b224ec0e193a127b20bcc4b183fd1c1e13145a6402f8a6a1ce410a821d12da36ccb1f895f005e07da4b6c9691ac225c45a3896d05e625ba4b8c2f112df0fbc6ed496d8ad225ae70484c71c4125a629a8215043a58f4b1d895e88ef11dc6ef8bd7077635324b3cb4d0a6e2d124b2c05d00c9258e6ec85371bc12586679853719d5257e2b3895d92b2389470d853b18ed25664ab8c7d0a6e31d24abc5390a7a387a49dc5671276359a4aad035069a3ce24a9c9531e363bbc19b8ef892a726947dc83351e95254602e805f00c9253e0988f9a929b16a42d68f4a929719943338fed1293591c7cd494781e6526a43dcf5d10f51eb6b0f8b7907e62dea344c3c70d125abc1ca872b0f59251602489f89287199c2d787070c0e1a5445493130fda371a4a0c5b50e0a59649e3493dac420c8a3b6c5bb0ed924ee6af8d609263310c29d8d7492570d348b545f58302060c2fa49298442089403d49278436084cbcc407780ee3e220e2c1c50de65a3238bc7610e2d249613593f70bb205a2491c109006124862a9871a90d321a40c2491f857a564c2d1491b898e579248bc01b0eda23bc3af8718922b0bacace4913ab86114a42cc13309c116562ca85d90bae01ec01848338dae14dc43f8871032917de1a8953f04d117d64198a308ae317dc2b885f48a2f13fc42c8516803b00746d344dd803a137226dc01d09b506fe00e81be826b007409a490f803a52ba485c01d2f4d241e00e94809207007459341fd803a07f247fc01d1e5d23ee00e934891f3007481448f7803a546247ac01d2a15191e00e864691e700746ac48f1803a51f231dc01d0c751c7600e871c91df00749cd48ed803a4c12018c01d0061168e00e85a291d71554a4e467d8cfa147c27148e7851a4b1a471c42f275a0104a2b47f58262199c3fa48dfa4265cc483c402d805a126243dc2fb1e7e0a447934837a4160a3492d47fba1ee0a3488f47b184363dea3c2c5b1106d1a8620f89ea8d1f1d0c347466b851e57022cfc6e72e1916360238a4086eb16e41ba455f847a3d82137c18d04dd121e320848684e3050c7f54103803a0b2c138810289b35ca42384451883e2dda1f6c5b32bed0f3620994ea86f308ac9b0413b87de5bfa07ac1092dd100b624f854f0921006e00d824f04a61a8409d401b82761144016813b0b3e006c1de83bf1295006e1f69421102a22ec3ae837901ea006c3af84c5079a291c9be8a4b120617943668a5887db294c1e6c8df02750de609d88df11fd00b6179801a8053022408e401b879a006c138825504a603d465e813b04821d8416594a1141d006e07a813b079a58041cd8761271e09c420a801b122626c454280f10ac206cc53c8947030608cc04494d480370f3407a813b0ec24e3c00d88eb12161b8409d80f50ec24e3c485856104e218d4b00839b082a241c48b86af0ea617b4ac4401b84e204ec16580f5079a09043b0938f29422964155875304e203c431a84150046006c1f68099005208cc1bc89a9134606cc370866a805300b40118029003613621e6c27105960bda1bcc0890bda1e1209dc25504a603d465e8271082a09442c6813b079a0bc41bc8a1912f626b448783d907ae08b413680f11e9e2a4c767894286f30f34178813b0b1a095412980f5197a09c41288379099223e447583d704da487c32a8917133a238a1bcc91b0abe0f3417883790276163412a825301ea32f413884151436244c1ec83d701e22a6c7678946879b0de44788253049e0b2412a825301ea32f44778379079a0fc450d87b1099223b23d8c25504a603d465e80e1141d0f3612a825301ea32f44778379124625fa1bcc13b0b1a095412980f5197a09c417982f511da0f3447787b112c625441eb826d074a21ec40a88110ff61f8c1bc872511a51ec613883f1132609b41d2887b102a1feca8a8a12879b093c12980f505e6193409d858d04aa32f437b827104a2259c505899907ae0fd4136921f235218ac44e87c71e6e486209dc25504a603d465e8271082a04ec3d883cd05e60bd44ff8967122a23ec0788a2f11ea24c451f81832cbd1ec609d825504a603d465e8a1912f6281451b83f50f6227c21e6c13b04aa094c07a8cbd11ce0f3450d8a0714760fd44fa87b1878e1ec21e6c13b04aa094c07a8cbd11e623dc47683cd124123de13882cb1d2d23ce09d88e704aa094c07a8cbd05e223cc26488f691e7008c12782510036026415584c911f2)))) (q (q (ReplayFast.packedGroup 6 0x3ef41a2944f1eb20dcc71887ed11521a4e9868ffe8b373c0c1ce80431e5a0da4a2a408d811a166c7818043007a3cb42e3c2c71da5166e0208045008e3aec1638eee873b0e74022803b1d010e7678180371d350236273859b036214d410a821d0ad20e747de8f031fda04cc2e38f2d0df607d40ee81670f361dec2328e9b00be066c0468b83098a2dfa2e3c39d1e06139c7f6813303623ef42cd834108ca3a6c14a819b0b8d0e761ce81b10d261c9c1a3833b1dfd1c9e794833d1ddd1a4e27382fd129d179e0ee816288a33ce49f58eee873b1bec21f88290f461ce410e839d0d461c9c1ac822103621cfc1ca8535042a08740fa8731272620a43d1881f109a139c2f386931e123be46d48e6f0a6e14e42288c708d27139c4aa45e783623bfc28085e6873b1cc410a81b12726139c349839d12ea255477f46fb83621cc410a832527261a4c1ce89751dfe0cc47cb46938b7606c429a82210e7e0e541cb85d9122e5052312c5350e721cc42b381c90e322e022cdc45f03623f047ef862509ea139c7829009008a04cc2cd869310521e8c37d469388be2074782459b88be066c2cd462588be3f7c0d88fc10a6a40642da862509f23c14b23933d068a3e7c40f88250262199c3f6889f2e9655241d786928c4b16d422f84e9201218943a284451093209444f87092e5d1d1622f803b0b3518960d8833f1f8111762b4845c8b8f3e747d680f688d7569440e445d8bae1172130cf77265106c6130896f12c6262c0d88325079e0dfc2e341b192de258c0d884e70c4a253a0d8c98b04c209ac4b781690b76139c39c87450e62249401782510a6a06c4192869d06aa168c28084950bfe593423585e783ba24a2235cfed1f363ffc7bc85b3060f0f5c48241b19316010c123826104d625bc0b485bb282a1934273846b0d0a179c2b49403073615741e7837106fe14044c68fdf1ce23a6c7f68f9b0862017c3388335060e27dc3f986cb0f42214c4248773118205940b38e6f0362064c0cb8539041635a407984d0931b25bc273898b04c20f3c1bf85010086258c21f88290f46171cad6498b92de258c13086251dde262c19283cf06fe0cbc77c496384c209ac0b4835f12c5262e31282fd1e0525be31285e7005e15a413094030a6a13e423385d9092a127c4b78ead05060bac15649898afe4d024b7c5670ad2007c010896daca21242312c26109ea179c0178569280614d439c821d0ace119c7bb8495093e593405b849107d617fc156864d0c4a0d4c1bf94dc8c4b18948028f2d1f363ffc7bc834912851896312904f1e8a22ce1a482fc8c4b14d4b5e843d10464d0c31287051c69179e13080ab0a8b57bc01742a99d02595475342618a8a0aa47b1802f04c225b439c88b3297a0bcc27a80610a6a085410e85671cee07d44b7828d0bce26244c58537192a17b464b498b993e17b464e4989992217b4649496f8a6a159c4b785e7185630944bfc537184525be0ee8347182d15161548f6300c209844b6832506c20d5473b896f051a15124b7c5351e5a3c942f385ab12a710f40228e7491670984110873f07a60d5445945778b5615b60228f988a8b139c4a785010b5a07742bb450d85ca0bda184c28d2e3d0aa6154826109ce13d44b6853506123bbc4a785c72c7e1db2184c2a908ca117c13084e709ea1794342839b06121434b8f834712a51436a8688290f46011c29a8215043a07d42b389f72eea1b2c4a988c103ba21745ba8c41187e059c26b9512861314d410a821d03ea15742b385691ce23c0c7ac8fed1fbe3a6c1a381dd051627dc61e8c4316ea31042fa86cb095215b4286965a8553119422f826109ce13d44b68535042a0874192835503ea253c123896f1e063d647f68f9b1fbe3a6c0218501086a077433880670a8a0a2c0b38fe70f3259343e487ed0ece3de499382a9061125bea8680472eea20a43d1895312ab1404ad649539de20a2c740494f8a6a3bbc7968f390bce04cc494c04502ce4f3421f4301860220d2459c39907a1226601d88988d6b159c4a9962512aa3c222cdc4651d3d09864a7892904c2117c80c42619252253c130845f1fbd0986494894f04c21c1422f901284c322cc2db961d104a227c130894f0a6a25cc35a84f908be166a35ac02f0a6a591c77c897f0d6a25bc24f49738b6e0cdcb9a4929916609844a78535088e10c44c4898b0b6e166c7818ef109f258742e884d32c8e25cc3338ef88b3700bc29a82210e7e1194494849f092a013c05b8ead0b3600c40b7964492e716dc123881f104a1eec44f8695066e1dc4302860712e659347b6498b929e22cc7b4900508ca5f1475b49898a6a38d44598261130a16e40178047088a207c21882470a6a1c147b28f150ba213a48178665093e22b424a49858e124012459c261129e25b478e88b31ddd25fe0178535092922ce7a58f450e0a25fc2d788b308be3cc24b7c5971d5922ce459824912dd09864a7896d04c23d2c78e8f450b5e092438288b312f6117c798896f886225ba4bdc6650cce25ec79c48b38c0a181c79a964d1e41098613085b30b6e413a130c15312da0984bce964712a60bf4802426182a614d413084d309f109861a6804304c23d7c7b296471ea2199c459930c84c30d340218153129e25b429a84f904c2591c232828b1d623a6c74786671281260e3128981aa7222724b9c5671f46) (q (ReplayFast.packedGroup 6 0xcfc0058091064a4f7419e8f1a8123002c19e81ae80170024428802f09e6002a046c00909e62142017c00909e22142005c00b1e960d14777400b86820d0c78d4009801213d4004808d265201844a684e90122002c0178f2d1e723d2c3328edc805f002c048800909d202349948061129a029414b95b9200a3fb43618665005e17ca005c091001202349948061129a054c00881b11e523b347de95b9051a0a640eb800a8123023400493290362024479483491fb102460488009011a4ca4030894d014a0edc1dd85f3111e209c21e8f2d06864012017c08d00124ca4030894d111e2234413889f087a533c802400981ee00bc0468e7702c240141a2800882c3024404680f702c25a84b238e77005e066c03085ab278a0114235872708c21d12004c091011a03dcb5081612c8e39dc017819b00c2401474d8f9b0b521b0c28486670011058604880f72d42591c269808d036200bc03086b506d6253446e89f70d863d2cadc900481ef1cc410a81b127261cfc110808d02d209ac1cb88d1005f03dc0468e7703623ef401781612e3e3ca20b0c1b109ce3f2409981b1011a01847de93c510521e8c02281dd02ce0cc44ba8f96805f00bc0468061036214d407b8169051a25a479440f7811a39dc03081b11f7a4f14412889f2d423f64b238f970672199c9868fd4812306c407b82a9011a01840488169051a05842d680432a523ef20b0c0f703621cfc110808d012205a4135839700c20aa42d68247014a39dc00884ef25fe3b347de8fc91f2e10bcb0e856b0ce2207c4568fc481ef02340488ee1011a02440b4806105520a342d68e0706821f143d085e68123023403082a90b5a14d4048829701ee054c1a0940709f256e44a440f781220aa40468e770676023403082a901220a5c2d685672b72401436189f702ea2e1c6038539181902460468061055216b404881b11f7a3a547ec80472c3a20a43e381611d9a08247cb958b051a03da104c08d00c216b40d88fbd2c3a209444f8fd90ace58941044161811a018415485ad03623ef4b0e88290f46058400842a9855203142a242a98b320aa42e341c3858e3baa0b0c1b10ace076c01e816108a204cc0e18f968b333cb4154c091011a0aa402281af1d0a02340d780610b56166421e4451836204c40b2832b06723f62154c08d00c216ac22288290f4602442289329035e11ac42985bf09ce18947cc82a9064a5172429c08d00c216ac04881b10a6a13e4b23872708c21d147ec8f97103b0ce4a1247459042222440f87c9014a0a442f986c31f7240641b98a308e4f023403081b11d2a3adc74786c31f7511ae04681af265206c429a816909f214242358e948a130234017806100165004070854488a3023403085ab088a0244742859902a611440b48509119911460d88f2901223a1404680610b561114410888910521e8c40f87c9014a0a442f986c308c23d2c79884e714620e8c228459983623ca44108889011a01842d580a51cee004475f8509052217cc36184f51e951426046806101ef02ac0054091811a02440d780f71e5a00ec28440f7811a03dc0488e77007214242cc805d26da394a2ccc57d02d2017c9b690048a13023403080f70536029449d9049191e548441486c30a1103de0468091035e01840d88fbd1e52412401d82992c8220a407b8f408a132fd407bc783272d02460a985090e4e591c0468061036202447de8f970b5604c40ee85988123054c28487272c8e00dc03e808d00c202443bf87830f3e20a44b8813106560592048c29b006e024407b89648e4f06c404696a11f9224ec7f64509811a01840a981b109a65a840b482930a1254847de4509811a01840a984d32d4205a402e8037052602443bc8249026610d43b387270a121d14b2693f912763cb47bc80a10b8d1d1604681b11f8a24ec7f347278ace2e622cdcfd90e4e3c6a046c465011a13d42cd900509d23fb40d88fbd1d361d1419288531e5a1c2440e4853811a166c0d888531f791d1604684f50b3640140d88fbd0e8a0d0c4298f2c8e8b166c74d808d09ea40142748fed03623ef43a2881d27ba3cb240ec039052a3c323a2c59b011a13d44c246fb926214f429b8c408b3711943a286fb011a13d42cd88531e95166e40e87450df6023427485b510a63ce42cd8e8490a706c41108731042a1cfc9ee83572c5121263f68420903b207419f86fa903b0c943a2808d09ea4f747a547458b72587441487c70b1a1bec04684f5052a1d141a182fc8e8b119475b46fb811a13d40d88fd90df60c943a28e9528aa0d2479447458df60c9404681b10e8a4f747944745811a13d40d88fd90b6a233c412889f09d208261048fc88df7023427a81b11fb216d42748fc908ca3a542cdc849119d0236232859b036214d404684f92c8e0e7437d8eff1e363be42da8667065a1114412889f2cc91beeb2381b108d63f647cb8667067225047ea446bac8e11ac1a2832b1f7111aeb23856708d604b409884e31d1e3ee4330819b0b6a4cf47cc88250392227cabf8b8088d71bec2358799103e059499e872783363ada37dce8f1f721a4e0cd974a88d71fb423586670d265522235ceb7033611aa349c5b5267a5d2c41283af2a81166e11081b10e7e14d404684f92c8e0e547de8f03200a3e6c1a281310cce166c37d8e9b033605943d088b10d251bee33381310362) (ReplayFast.packedGroup 6 0x4f82154c4d50d66140a112c06d28e908867068b4b098a388a10ac46500fd061e03f84611fbe061c7f382a9005e40144a58fff0b5e1814251807f0e821cc42b4846500c2197c052865514d21edc489883d000e11d20c3d64d1ef23ffc303802f200a061c44a935c830f59347bc8fff0c0e00bc80285af049611ac769807f08c23f7c154894b26261eec81b85c30ba20b2ca3b8f58822b4d5401f955e81f3060ca459790812317443dd407f812201fc796809100fe3a1407c8ebf022a018422f8f3100be0234777842f006a399c005800910a2089410a856909e213947a58f390b6a25ec21c813328765c8c40f8829104a3aa40cb884d0f46227c790960309c24ce4b97964d035a1b5c3a58f350256028c255811912021d9a08ac08d1dde10bc01a8e670016002442889510b5604540cb84f109ca11147a58f39103e20a4412897b02664c5c42687a3113e5c8cb0184e10d2a059c75486c1035a1b5c790964d1e6a028c3b38581049211d4255818680ff06bc03f416582324cda03fc07f011a3c0a03fc22101f23b4c7ff800b26aa1f143c787a10b6600e4004885109ca3fb421a813309523f9ca1e95ff00fe0592254d64d277e3de2110ce9b01f239f400582211a3d0456005800910a23cb42d5943b1e7213acb238f4b022a3c9207cc0f908d63a8c0488f3508d63f9c2dc803b001655ca235c00910a2159c2b48c8081f3140403080a5012203e47428f2d007611ac2d58445103e208498b88890952131c25185f112be061a254c091095103e6048800b0b5a03e402384452eea207c14c895f262e3e34251959105863a2a07cc0a500163a6c14c80f90f7e2224a438ffe8a030244005845f0a023a6c7968fdf0072128c7ff85b304c61ef498b959105863de2280c0910016140417e8e848a03024400582fd08be3cc47a284a3148a13be40f9317095356441618f2088d716ac05280912092254440f82ff10560a644af95a9030d11763df88892b69110e16b82c8873b16242fe422190521f1c79b41af80160bf2048c0910012139442841158b6a2072048c091035e3f240178091035e3f643328e9500160024428855d09e63ef477f839d0b6a4dfc21c8133103e20a441284430f9221343d1889f032e2164b0181670d2a06b43a58115088e3d042e6850505260174139933310be0bfc0788ca0822b0024428800b005e02440d78fd90cca3ef42da8e9509e60e7421c8825113e1a5477f813310521e8c0b3881f109a21649bf874b035a580c35784430326065c41088431f82119c73680090aba179436688c110f2082c2b78115095213320d7c2c7005e002442884f3035e088404882250e620854095845d02322a9c55e83bf27262ac222ec00b1d763b4c775962d0d2506be004885109e60e742728221005e0244005819b0b3606bc7818f0908be16d43328f0500be4dfc1e182ff02321c0a130c4c519b108861638e7d001221442798e8109ca3a9c74d839d005e3adc21c88290f464ee2048c02f01221174130800910a2139423590048123117404881af00c2098400488510e821ce4398856900a2236c1ce8fff1d361c5480285a70e0e13bc249865f1fce195468a82211c7913be005800910a2159c2ad81c909ca1ab47f6445d858e024403081af0012214427884e508ba39f47758ee51db64124412889f2905117604881af00c2002442884f109ca0114005845d209220a43d1879103b2502a22eceb71d4e4ee49e693c484430a4c251857c843b50541cc4091858e08841a8835f04c20e6c12b8215043a07c41ce800b0012214439c87310ace1c542ad84e509325934048846b087216d441488250f46227c22e850102ce076477294831db511760058f092bc23c52048c45d012111ae7818ed31ffe50d47f642218b7a098439c821d04d2005400b801900a20b041f5822088bb3ee48278eeb2ed63e4a110c22108a351d417594148443085410e81f10012214439c82210e621cfc2b38569005e1c542ad83cf07320c842cb849109310dae4138438855310bc2188fde84130a2c12f41c38caa1502005c02f0386002c7a58347011a3c6a0e1c00b06920d2c0d8c08d1ddd058638393408017058400488510412002c27596471f71002e104800b02c206c47dc8fa70cae16fc74781c302d21cfc110826b0732002c123c325079d070e005826102c23be401b8133086a0c941348f9b002a014422e8ec91f3e076402f81c305823db20d8c209001609841928739043a0b041f581b128aa16f4134839d002a0064028845d095a406478d90351dd63e4c75b90050862017c09981d903873aa43c3851883631ce410e82c107d608240e181af007a07641238061036240d47c98eb7200a10d4099824b01422544a2b9048848f002c32b8f93200a02a482741c38412002c12386570385091e39c821d05820fac1048061014a002c19281b1206a3bac7c98eb7200a10d402890490bee413c40f8f690f92395414994e70cc20dc418e41b1864a16fc0d842099db20d2c192800b28aa09841ce8f030b6a111441193431e2a075e2da8707274a3cf473c400b80160c940178fd906920d2c7948eff27ba06ba0d8d53b09590586005833306620cbc01780919e363d2c048932881ef0054a6b40919fb23ddc7a5400b864e0c9400580910b7a09a400c80f70e72087416083eb095a4ecc19e8ef881ef))) (q (ReplayFast.packedGroup 6 0x2e345c983b5173d272e2ea86bc93931eb45c449c780f6243a4e2c47503ae0db2359d58f0d665c745eb46b38d6656324e1c3c3075e2b7a4e0cb0b0d162d6a4dfc97b073113ae23a84ea937b187c2d149bb84ee4e424a7c5d90ce6253a4dcc7530d9926de3aa874b1cb526ce2da85b92d7a48224d8c5bb08ea1a9a306c60d0a7a14dc648498d8832018403fc07f131926be0b7803093571cd44d549ad8292138a4d5c61f12f526a60a784f88de71bccaec49a78bc6168a4b7c01f12dd269623e931893471a2c65949a18ce609fa4cfc97b00c126765ca8c1f02ba32ca4ccd1e1238e0ce48a0499584c22b8a1d3c3a71991264e118822d15d5264612283d1070a00ba4c7c1510061263637685a2931713146ea4985846e2ac2275c4eb09f11ace35983af1b1d25ee35d86b90b4525d63588bbe92e31864030496f804e06424b4cb6f08022b5a4b2c1d72601258e604816692bf05ac47b495980361d7c481871492ab177cb4249518ab6136cb38494f850a243c476802e929b16c433a88ce9297086410881f4929307b40f3802e928b12843ba493bae6e0f4a498c311006124967c884ce922f16ec33b94049227064401749058d3a0dba18cc3190b45240649c83d091e716acab048d98b56586c9d6412780ba172c9f74121824e048401748cd80d259b2456d3e32b3522a610c821f02a11c4e4778712911f136c39c488d817e00ba442c1bf0a5d219e15e861e90bf136c295485383ba1c2c6244851807a1e843c7940a907b0c9418f48318b6616dc8d2481d8afe17fc27085070921204ea8d959c8f6f00fcaff46938d621a4a3b8d59b1d521e1a3b3c13303b21d1e01e960f01991d161ee82c88e83075c18f473f8a521ce630c84908e631c2c3154727af0e10921f1c3e3057d1c7605181148e074d5ca31962481ab23dc01884e301aa1b060df8481018507060e086b5837a00c2359c3a70782366a356c18d02a11a4e13683ad10251a2618586888cf7501424c467982060b92339c07500e200ba320c21927464bec32084be8ce30bc41e8462589862ae22fbc129005d179e19c95488ba3219c9e684388b8f078c017459b809615022ccc95903091606085938c8afb02f4017456b8bda0f0c3654569848250c22b3c02f121e150203bccf70a6e33fa004c00900ed157600489f88a8b00244a2454180124c8229fc009207914260048d848a0300247ad44ef80125ad2275c0090cf111d6004867288d700247be42778012403a113c00927a10856004936a83af002433d41b1801253ea0a4c009029106be00488f2833300246bd418780124e9a0b4c00911b1029600493f6811b002438e407f80124e02032c00925e101860048746805f0024113401180920662005c00903c64c82004c061035e06c403f806100ca00442318009011a3c12004c07f00c201940089455014a061c02093c710464d0c004808d1df20d640eb8f1a801300240c38065008202949e3881f0fda0184008807f001610841b8944f011a00bc0b4400980c20024428808d09ca3c220b4c24d030e019402080a5278e207c3c285b100c210bc7838ef11e3659342e886672b2e3bd2052c08d00c23c52032c06508d6029404681870b72018403f8e771e0e118c782961d0946207c415931709fa5644778853f1de902960308187014a16c42da8f15110a3d12052c0610012214405284f31ced029603f846308d6061c1638f311e6a10f425184ee80cb01840048e6510a1018603f8465042a061c022806104ee208c9a1806508d259340528291051a11d40c385ab00fe05a4254904f1faa195c7a2416980fe39147b986571e4102960328469030e0114030827710464d0c2d58169014a413c72284a98caa4d32052c475030e01140308277104a227c3618f670cca029223ac0652c9a061c022806104ee208c9a1821508ea12a4052c187008a018413b8821111216ac052800b0bde5c8c32a86670ee112a60c385ab001221442f684e51f064d34817447580ca11a40c3804500c209dc412889f10521e8c40f884d0b5601fc03e800b095101960c3804500c209dc4108889104a227c41487a3103e21342d580a500fe01f4005800910a2019481186550bde11d40b490270d86139480d84a98266199499c8e2f2e5e50ecb01822b28da060ca30447580c2061c022827700ca408c412889f042a01fc004885105220a347e28f350cae409ca4184e520350196030821500fe11d42548065051a1402254c4750952061c022806104ee2084444881f1056029410a800b0caa17b47a2859d00ca05a4251904f08a65c8c003857f1e9111d60c3804500c209dc40f93171056029410a800b09d619542f6850909fa128c0b48453209e001cb91857f08e9142603f8461202513ae3a087310cbe061c022806104ee208444485ab014a085403f807d0bde12a42758509058e126470a8fc71c41142603f8bef181612642628125157513ae3a087310cbe15a470582c7093112a63a087310cbe061c022806104ee207c415807f0ad213f42518f631c1602ac24c41af835e061a10ac187008a12a410a827700c112a610a84a9104222240c38061014a16ac27585f08a03118479844eb80c215a4baf8655030e16ac02284eb19f2131c48d80e11fd23b92275c5690992130c67a8ae705e22e5c66c84ab878220c2254c8211112061c10a8061014a) (q (ReplayFast.packedGroup 6 0x31922c9c3fb0b252c1e5838d4d175e3584bd48cb29cdf17041b6830f280939b6b888c6e9cd735641314e678a9a592234dc30f0d353996b5d84231895273e1c08a69139e00ba617c30b185e27c2730ca270931395622b847b0b45394e55884c517b12de610b8b789c8b24541644e3d884a061440887e3168e34bc4a38e089c6b03a43204bf98c4a13245fc411f8432047c2a24e33868e3cda4d5c73d135538c62c29436975327dc5d489f7195a0ebc5c64e2f86425a7c2804e1f96da396c2628e3c9c370114a1f495592aa51dcbbd93cb00c1383e0188a69828e29a26d1c3ab1b45381e24a84bf208d37a61aa85c08c7b18f42f14dd188fe071a5d4c3c317510cd68bf91dd066a49da4fdc14b028e27ec18e4cc792e2123a1cfc39f17890e8646e83a1198d36ee0c18b9a9b5f2f645f084c317bd369e14b971e947f1d8451f4d93ad3e11d24b8c61512e135ae56e8cb7099232d24b5cd6b12d5068e0ae81a29b1f181c4564d859c52100463c4d6ba7422d242628e0a961335acbdb8b0909862c3a55ac23f2861280e0d182372d2927361a382fc8767280c4e68ab507820eca55acdd119c5189655d8625156935f625d84b929ee084410f861697530eb45d44d7b95662fbc2648bec9ad3358c58384c91ac135660238d58933f106c4cf43a5877a0e945e343a7874e283a631c3dd1f420c8a33dc58f0b0e165c33d42cf8e16077cbcf42cd859a2e746318ce0859b0b3c1664d5f981a0eac6cf4a09808228226acc03f008643824b5c96b168d350e0dc8a4e9a3f1c1ca524cf599ea567267dd5d31da2567267cc4bf19ef1cf439b868311fd21460ec885099eb3b44b244cebab3a12621cec591073932f65c883f3174132862618c669923084c0f84c858992131c6dd4aed990a2b542628c9492372bb467d8aed12363f92647c8ff097d3206404840298eb20342014c7199de2b942648cec8c2701043094c638782344a620cc791bba0ffc7144c3f98f217b463d4c3d86160fa4611c73513e130261e08b96980f25ec4834bfb9c56377c1ff8c7a97eb00649fd4bbf8bda2d2a5d6c5ed18c12e669f997830bda5e025c4c347065e45c2337d4130cdd2dfe6ae8183175d19be544804b0132241c33795ce96f3083c0f844a98b4e12a25bbc333128504d600d81348ba301142e84b278b663cf2573c6771279096e1e0825a815301040544adf80a6364a189c6ed062526de3a989b695a308c49b945318cee14c23b6c3550ed9285e33f8a16814b09ac0524aa38bbe01822b2c2330ac92a862b194d2953f16d476e4a9d80763f72068c3ad01a128e63038a389537104c7674a9991ba40ca09bc5ab026d062e209818a91f3006c47c48f5ad1223d254bc4bd0bc12a56598898b1bb52a4e0f681e70a8923f65598b4d169623f45a14a919baa13145984a8f87a22a2400d804d280227a44f94a8d87862cf2545c3470692460a544c01727092a1e9a2934c863306f418c4a858c0e18a2541d6212c492a068f291ad23c602b48de49bd803626f253fd52723a527864f0849894fb12642488a6f8a8e127a4d1ccf1134633ca509d5cf142529b65368a6f07fa0ffc6214a7b86920ccc8e54a799bc214f46324a71ada61d3c70149d193a229c253bc3c1183929d6244848b0b1e007c1414a73877e0ef45fd49d193a20ef41e18dfa94e3337c68783c1173529be6aa840118d529b664c8dfd07f635f2535c391072e09544bd4907ad12241a18cc01b06320faa534c14b005d0c4e18983e691ef006c47b4a6789ea0d9a532ccb307fa33ca526d6d91499298e5328a62941f283c5f243a7874e2e82532d79507fe0fc466a4a63985637a460e4a6186220f9252fccb51a2210046124a5b9d3a271218cc2bd06320fa24d4c9a906d911b62368d4294b304ec6d74a57ab3a22d4a0249bd8c7626f2529c23717ad293e05e82be949b369463283f91bc1292e350979494931d7c38c84f1281d291ea5d8864948b19cc1414a438bf6168a520c5e108cd28fe373806094771cdc38c4a378306516a51ac23f01be04aa09bc041026d28ce85f8421214d18a62d8978f0c5128be95182fd23bd28ae44d8827119e543483e4a29a76242c2052c2fb014910ce2198c62944f197c9be8fcc944b1cac39b865e9447488c14990b0943f0a0c00f888e943b006c0fb81f90096243a50dc1bf0a59286610b80c311d9285e1f0814b0645285627a8e9c9427106c4768031005e052c1cc496f92de00ba508c74b0d5e1fae07d87ea941f33941d58d94941b42dc95b829923b5282e1368bc09227061c4894a09808a4362501c8dd14060ec41dc8be29407280c4fb4a07a446474c14692a0940b0a4414b91ac94070f0c1df8bac8ff71fec8744a0186ea54424ffd20d051a498a4fed32d19ad27ee20c802e93f31ccc3a1865e93eb1cb4b0549f3872e0e641a883d293e30e5c992839893df5ec49d649ed808e172c14688f293d70e141e849e991da0f42093c293024d279eba2908093c72e5c67e83c119b127862488525093d277e05f81bf092119d633a93c693bb16e4be149db87860ef463749d9a7fe10824ebc0b709261494245492589fa128c4924611a4564aac95780ad8c2202b4251931109f9275620d85a312f6075cb4d49d39ac206146a6483999ae33b467393831949133e25195f51072133a4e8d76d17bd273e05e8030939b) (ReplayFast.packedGroup 6 0x3942643cad7098a321a79ac4f309e20dba798c03b008e41f2797ca6f2c913cb654a82210abe02d2794c01b0c9a11d44d885a3064a17fc51c4f25a3aa46ec8d580ad23ad25fe29e897e9e43006c48196d692635cfc49883e69e3b5cfc1f3831107d600c410b8f1b843201ea78ad2a121620a648e94f1185d61782786d5ed2d213c2e07180d7120d3c2685d922b05264af2783c4ef01d53c1613385c09e07006c477940e997b32f45c94eff8b663d4c1314ecda17a0d348354a399d9a28e2546ceff077a2a3277fcab1077e2af25ecca7317b13be633983c30f593bd600d88b5131a2d5435e4ef1857a168a777c3672b420dba1d0c3a117513bae0b5808c9dcb039c06c88f500f2241a743c051279d30262d88e87088926565538995098a302467e4bd5858e0dba542d405122a574cacf81d71da129fe5079761150a28a251cca2f0c5229fa515c01b0832263439a89bd03ae0f9a4e4d761145218ac2d88a2a8f5b1eb44e48be507e22f52507d1bb24160a2c84d49cf80063dc47e98a391d2519ceb8889ce874f008433943a5941e0e941d34bbd875a2ef2770c61b0de93b762d189cb12e13b6e14490909db3477417e92a09dab52eca364ed3897e0424a3a4ecfaec228a476682fd0c0e46ea766d7610c5228a2764c2770b453afe4bd83968c93192475f4cbf875e32fa75fc10b05c92a9e5538aef07822b8a75dd4930b453a5e74b905505360a3c87e4d9b8756366a75bc089168d3ad651192a08ce7007c0e386729d6325ec1c94eadad364fb2753c295051e46c2751c5ab0b624af274fc03b008a41aa74dc1d902c53a6692d909b0526482a74bd11f20ae0a4c87b4b9f94d20c8a34bc3ad17811a4634b85750d212a5e54b94028dab151c36a49af82ee26ba5c7c47b09290e861d08b9f07462e3a1d0c3bb07413a56bac91e09d1f19cca3a4b5d8a762d72745d0bd1cdf42dc38290ba9cdb29a41904e6bac424e221cfc8dd07720e7a246c971091a149c25a802e9ba70fd42008dd29bef23fc25c4dcd95ae132464d4cb390a2202c2014ca1a1e607648a64bfb9a1e13245774a13a1ce076489d49ad8ab626b427c41039426040a323ca631b56191c2f689ce944f07645134b7fae421094b408e58960f5c2c6f04a8f87de0ff46dc49cf9cda25566d683f91c0524e6b7086b507c9040e08189cf07a60d741e884610cae0e6c49c8095009a048cb5184bf05825da409482c7026a1c6c29a86ff2d3a0bd403e93f317325aec6259681265e06147094939820601344e7812907a60d741638095026a099c1a883d108c20ba409182f50582195c127839b0eca2a3c01888ed02921ab476a84f9037a255429a8939191e3282547c1290246025409a82f52dc22a3c3608a4c951f2a3c549c49f14992a3e29a855b204232824e7c10305820134a00809900d601a41e883d3151e0d44a4789cf05ed289e01e95a28207040c509c41b07a127c624f84990a461ce24f5d2cf05fa47fa47ccdb91bc20fc463e411f9c0214dc6fb41038206047c23089eb07a60d546e683d10736119451282c305d60bd400d86850d3a1a9435184f10c7607e424f88f9271a12e410c8f1e93d7047c08183d306aa0f4417a82c900920264ae789cf88ca27d247cca4d17f6071454a8599168e5bd4709464794c636ac2f69710820711840818129012e0f4408f83d306aa191c04a89cf024a23e404b81290246049400d84f10d3a1a94351849f191e1dd4526904d057a25ec50949cf8252048c1c389eb196600ba323ce790207047c00d8a8917ea0bdc1e983550c8e0f4402480ab058627a4081464788ca047c23082f70036191a337c2fd1cd6553487c9187202e028c963828d245d191e1e983d105920b6416b869d0d4a191a114cb7f160d047e1e98465023e0f444e78a89003611841cd89f50cde3a2c5138049015623b44f88939045123f65b483f3165108a61b68a25281e08a2457ce3d1bb508a60248099297e0b0c05580c5144a27d400d85c10c76197c2f187490b4626f454984f92c4a149c23f8545152a08a421288190f2e38f403e90431cfa22bc47e4e3d9b660fcc7124a9380922a245499568944f17041e889f50cde0e6c5138a25281e006c164836d054e0c3c185863b2b3a197c25c8749152a38f429a81f9149938f62af8e3c944f0f444fa866f151212645378a270e5e5d042f18e6f05913a2e175811e9ca7394c5ef411f88ca047a740ca8914f9269e1f98ccc823f047c23089cf05ee53dc4b546478c8e0b9415c897b134d047e4e782f707a23a0437f811e9d0313cc7408e858586127a08fc76508c217044e782f707a22a2400d94f706da5d041c1830f0c8e01842f1888f0b46126430d86430422047a740cbf51512006c025941306a623b4081c103291d07f60fe865e9cfb59cc57b4e399b520614633cc67098a5c3a70fce1f16a72d4c5b484c71c712d4e26184c916a5399602581eb03ca1572151c2a30bda1f4c45f89b8939f273c1e94cb3842e0e6416b937528ed273e09481231cf2025c04a801b196600c4230839b07a2273c1b68125018212640a9812309760bd403e8e649cf304941644e779056261a650cdab1b5206146504dbf87fe36fa732ce652d765a043ad8e268b27164c6a68c3b07fe359a47cc097026a13dc47c4e758caa47aa738c5ff0b4532ce0328a6906d9164e2c98de10802)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3db6a928f389ed3155c0fc4f67843208440f84f65ac4254942474f6387020e0c1f087b1005d31f663e83491d3f4354145924a98fb0d2461cc299051a426252cc28d20c911b62368c390d422962599c4c309922cca236c6a108da30e23c6cc7d07ee3162337c01b08f2323c74f93ca83d74bbc472866f13ce028c0f5901703b21e343c8879f10524ce421f91e69bc7131c6f14bf78c4a2fdc2638c0a9ec318d44414f4b85d219244b541eba30e07ac7a59071051a418a7afc4c90c1936e620083f51b71286650c83989ebb26dc3a787591cbd248e08289229eb7353463283f51b493d669ea910a9eab38547208e129ea70bf479f427d803607e497e92f902e6545c13e85669deb58d41b64d938e5e178a653c1d922952b3677a8ac09133130c5664633882e0b9c6c943758c6a18cc65341eb86ea22620f2c1eb03ca00ba7a8d0a724320a2c8e44f4fa1220a348614f4ba1324244459907691471d4c45189b89e930a2c84e4f4597c630541ff8b869e8319fca7c43e1805e0f847364f3991da0e62797c0a111313cb6a0b97509e53192417b4f278cf20bda791d6a90a0908764bd821c942f56ec50b4f21a3de431c1459236942f0a044d08a1701493c760a697789e37422c9038293236d3c26845833320f53bd657883f915c13bc68a5834b240d3b96b4f89c49b1b46dc4c391f69a4f2b2c63c84c918ed32ce2648e2495070764659466f85fa5dc42db866e93530db427c8a83135133566938cd504da363264ccc9907ee317253dca7b24060cbc9484c8395da2b4c2638c8293f727ec18f4ee1878e040a76ec5ed259535266228d8107f2352276cc0c107be0afa6f3c3bf170d2f666ed975d18ed29ce5398de707862f620f6c1ed03ce14fa767c295053647fa75dc32706763c8a758c2910536424a299c4db0a6537d6a368df49d3f08641f24e03967e14f456446c58eaa1b120ccc1991de2380a74cc8ef0e2939c6ae3862a8afb02e42be4e0383323aea6c8c1430a0132fe65f8b94954f0c3c7584a8d951a2a9a4e3d2fd2dca4be44e34ceb83764f2a5d4c021021a29a2543cf27065e3e52542c4f103f1299695d92c10e124ae2524c3df1dc128e686a82912131286610f8a1904ca5d9a4fcceb30e0e3aba4eac23b0329269e3038efe92ab5bc4b848ac892632b8c56083ff15e10e3e3038fca84bb02ec247422984520bcc12e82c1058e0e3c4e8974711a20ecc13289d505ea59ec37f89f513e6241c10b946712a90e3e12e82c705820bcc114838e91e74d14222438f8c9a0e3c49895ef11e50e3e7848e971d6a3a642d88a8727590976179825d076608a41c79095134e57bc498438f84520bcc12e9095144a0b0c524838f14ca335a1c7ca2513f20ecc17a864d01d2039c1228a6307d60864005838e934f4254479c2f50c9a23cc572493185ea19344798ae3030a2baa12ec2f3045227d4233825d11a25d1c7728f35093d097611481fd20760c9484a82f305ea193476c8931150a23cc12e8ae315d62bc48ef870b030924c611481fd05e60b0c49841fd80361d7c0fe4931944a425449889fd19ae33cca7c89a6926319342338a25064a425400d80e901ce298c498831308b658447388a3896ab087c50c4b3798520ebc60c48f3966e23cc08c90b11ff6423a479d057222e00ec47990f6966f42e408c911e950b1f143df8827111217c42e59223275a43da479c5cb223e23cc88b407780ee25fc2628af08fb31f649d64a7fa9f2588459b4a4b89e61c6a4eac8d116aa0eca4e7cf2f09312726199834b22d5249e39a85e2871f0e3c49386070c524a8491185a70b9652221c7d25b24aa0e3c9054927a57a4a8c915838f9d3e3fd2114c2f3071e2654ba38927071e2654179845f0bf617e432e865b0bca0bd47908229058e0b04a5989cf03f2292c29a89d5115d08a617982f50c9a29fc54284b90452410c4e48f2d0d16088253fc64d14fe273c525c2f50452335c1f78ccc939f006c4c6873529f1249e1c7899505e617ec2fc865d0cb6179417a81751e42249c16381f90a6a273c457818519ae27560c28dd71bc2377c5eb8b310e9e599a4e7c1b91de9249e0ba8f3506de249c794499581d259ea1c7c2f3071e5d1c4ca838f0cba3c841798592932b0e3c179845f0bf617e432e865b00363c844ca82c104ca29344c687351e39265619282f30c9a27f45178a3914523b3c30282fd150a475a1c7c2f3071e27442fc82eb0bf6196c17a801b0cba0bcc46889d507663c845aa8995058e126423d895594c62a344e783bd13b60f0c4aa49cf898a2f624cac8d107662d5417a8f351df2125423d8994871f0bac17985fb0bf2197432d85e5003619345d4838f058e0b0424f84992972273c29a8a6d030a5b0452596610d521abc358897113aa3642525c9f71c061004637438f97520bac179845f0bf617e432e865b0c9a3c841c78a4b058633aa525ca4b187227242008ece871f006c4c6873506320e3c164849914de5924a02938d043206621c7c73508320b0c06c80e707ce0fac01881d7063e0e3c78d4ba985e617ec2fc865d0cb6179400d864d17520b1c160849f093252e44e7853509e613c41b481d70b463b744b88b550d5239463d68da92cc219ca5d4c3250036193451c85ff0b461a7479a8367093e075c0628780845b08b455c43a1847608c4552439f87420e7c5d4453b8a76) (ReplayFast.packedGroup 6 0x26145ef48bd966206145a3456581121592457cf1d038e149427c488f8d5e25d2437c3a127551bd61198089054a5df40d241edaf660e8463b41eb84da2bba085c715124e3a62004c39b00360bcc004845f0cba196c2fc85fb1e06042c0f680c5058607ac07480e701b21bd4249886f02a60d4c0b78fc1111e0f9c53186730f5a403c63396d3084521be52d8ef508fe168a37ac39b092a12e451585351c7107ae1618f030cb6197417983d108360e6c00d86f5135612e4515822709b607ac77a88398a6a2a540c28e3c8deb031420d801b016e3ef452d836d0b460e0c4b841ed82160bcc1e881ed0932127c279965d1c89116e93280a1224d07b608580090bf617e417983d100363c0c20d82f3059207b41c1897b06da0af40f541ed8cb61974113898d0c36136c37a89c503d705d4526410b801217ec2fc8f030cb6197422f85e505e60f44175801b058e0d4416081eb2e06126424f853508b6042c4c681ed14c5116e1cd86a90e6a0f9c72841ed8cb6197420d801b044e263448f89f302f640a20f5c0090bf63ddc16385f91e06117c17981eb2086378c4fe41eb85820d4400485fb1eee0b1c2fc8f030cb6197422f82f31dc20f44175839b003607ac0f6845b0e6a0f9c41c938d1ece293241cc8af149a2a44341d7892e09116e2fd85f90836042c437822683db26ac50c41eb84ae17ec2fc85e507a20e6c00d826b070e0a7c085898d0fa6205c50888af0abe5eb2004c2f307a2106c770839b00361a0c2e08f6d06a60dfc187830d061607ac16181ed08ce3fac07480d9144a00c4122845b001226f46e885a283db006c1cd82f31dc20f4420d86831eda0d4c1bf830f061a0c2c0f582c307021704175864d144a119c0fe883903da410c05b801b297e374c25980310b4612140718245135907b61e8841b137a374c22d89fd03da51c477a4839ae86237c30386292e663c848c388bd26d25eea0f5c5c105d60bcc02a82c9054e24540fe8fd709320c9441c81eb149a1394b824f6d8d060bcc1e88ee105d6006c7b6846713ea28947888399042e409c07380d913d1409e24c8f1f05913db61798ee107a2006c81384f302ea05dc38d89f508ce3c447b68a4ca04f0db4341c2f307a23b8400d826706a20b0416390270dfe119cb818499093e27d45128f1109ca0f9c4f9868302f63954531902998ce1eb46d497a91641409e16382c106a2099c9da82f307a23b844fa8a2508ce07f41f38f1113e62de4526502380824142633cc671b51042ea5f938d0216087ca3a89f29f7b05d4a3c4de5a5ae49fc9318b7725a9378e7b3938c96672ccc6f284c91bc5261611d89848e833ef43a0501b86660d2c8a84cff898a33fa130c18504c13fb67f684f89bab00540108c5c942337846eb8dd51b4a377c69486d91421406629e8b4c9ba717e46e94d93804e0c6415f4c85990a3722551c72d1b251c363a5870c931f243c4c74a4f8472517c08e46b587ca549435a496f850217749e58aa281730afc52780b912dd259e4b38b46a02705b4046500f8f5a0224590454b8a965c12226c44d27593b3e0c28a6c91533b3c867829721090b9617288a90cf1402697b833f0676480a76cc457191d3aee05d8c8e9adb119c2f082289a3b32bc65c83f31961327e545866925e9002e10d800a992753d4545490b8036242a4abc9571a39318e074968a94ff1dd453f4a879d762a1a55ac0bd18c504260848d6c85c301c41704a3f8c3a3b6250fc417147d280606e8ab48e7f02fc39f494f8d0a2802419c251129d15862b08832803b094c00e491f84a2287a005c20d00151bbe377891e8feb0ce43fa4aa188262a82183c32f060d320e62e89a48a7714ec64b8c9f0a6e324a289ca8b0a264bd262ec4591f812cde1d0979091c30f0c4704ac7958e317c2648c5c95db2cdc5b8489995da320c2648898a00b077c0ee90de91332bb444c8c829fff03a4b814ffb921e07da3b7c0170edd395e0b9816d006114ee29d853d0a72395a7f6c1f5036a06ec2714feb81ce01527f4cb5507293f9e6878cc3075e2e6a1d0c23707413f9618f831d02964fa26b3c5910d725a6a046c26b05f60232655cd671a9a0fcc6a24a8b95160cec19f833d229d2a2e54591e106964502226c0410899328e520909497172e2c65583c119453f8698184669fbf0ad43344a9b81e22a6a68ecd1d1c492c86b878b21165e0fc456c4d7398262e141ff8be08df71bec6b94fdd88ae191425c4ee19dc20f420dbc1b701853f66b798b309ef312f42f08f789faf248c7eac8ff26310b86170827e9f93576c2c895ea9f8b086425f89de9acb16ac6b24fc1924612fa7dec41906352696018892313492cce5998b3a91d709044754fbb9246137425d4fb98616308c1f34fb3874e0a0a7d6c3df1b21096e5988b4b04b62d0a451c6af114535f6ace8d7c96672ccc59c407380e604327d3c015279d242e4858f669b7b13242628dbc9f4702247e34c4398862b142648c449f43325c2008e5c9f3f090409a4dd388ae119a630cdd3193e0fdc6304c9999320fd4b7d453b8a7639726dcc08917091e366dc878c8c9f193c8604f9b8eaa1b227ccc3531da13e5e0ec89289f2707dc9f38a4e9f2300ec02290629f1b035c07180309f1326fc1e84eeb84d60bec7754f8386fe56c27bec2992e3d3dee1bf93629ef312ec25c81092e753dce5d280891951)) (q (ReplayFast.packedGroup 6 0x43c90783430b9e4982067c5b72781023606791d1011a011c941408d811a488422792950b96033c8e8828d0b5a070c94b444f811a488423290af019e4744145971f250502360469297089e42bc06791d10b66233c941408d811a4a5c22790af019e474401c82d724a6181c2d982cb103e20a441193130f8e4d0c157826307ee2c9a22ec7d9206d113e94b808d05d201b416b92530596113c93c8099019e4744024804b222a45d41a093bc811b023494a845d0caa4a5a22ec08d252a033c8e8845d215e08942f0928688bb023494a80cf23a21df493c82970b5a02ac2f09115250e11749ed477d811a4a5406791d10bc24a1c11290af089f01b408180cf23a20bc4a089363204508962d6829908ba113a046c08d064a033c82a408d844a4454a3a802125061df404680f68efb033c3be91d0844b08948578bb7252e0c9406791d126aa1f1441380cf23a216cc9d69282976f033c8e892970b662edca3a8fb500ae49e414a811926e12ede94b82cb05ae2edc9294fb5819e031416485e1250e51d401080152c464a5c1288fb505ee19342b38cf50232133c9444fb5a8ea01c42ec81f70c5e033c8e88fb5084e10a474780bd0c2e4a0c0d880f70efb4d8c17e45678cb63f02067c0cf058e4452067c77d2506010485590af252e51742d280cf088910b62b38541042e10b2855c2c12506046485592969f4f3e9ca3a50aba4a602842d88a9c8efb4a0c16391150efa42bc01a92970b62033c46742ff85fe001c54e477da1864a5c16391150efa043c23292950caa0b3c27992908efb119494a9297009a42ac93c9401013248840378291250e0b043be9252819f033c41150c3a1560da2093c119024d42ae941929721863ddc94a85a72155430e1639175252e44540ec92830b62113405090c2819f033c861c2c124a542ae16082c724a6445402090a9819e208c22050a18ad2040a82ad1d120470bf494145f7824617da067c0a10fb61e2c9a19551019e0fe479e4cb18c0e1814938458d8b1a10041ff8cb08b1b305c1fe8c1c8aa3111446790228a33011402090e4840342740da855125464af410090550f8e163485d844f0a31163695e82c70156477c915828d0b194156414950d0a330b1c8ef4201a13a15449519121008224340e4905510521e4428c949524ba028c10092aea0ab42740da855125463a8c22245518aa242748509117036a4a842d3890d21221bdc0e490a920aa043c0668791113a4d9a854d11705924954a9a90a92079415684e85512142445c0da92a10b4e1bdc82a87c126864d9a854c035216141560da92a12c020b0482a91d327b60a3491182d705ed42860da909d0aa24a84848960101d2415432a8d631bba0fbc2ca8db48aa34244b00820701ba03a42a8905505ee52c432a8d631bba0fbc6da4551840e42740da8ea3121a1bdc27a917f008a51049a088290c0e1f1c92d8e33058a4772100c551040140762d88655203927264e496c32305427684896010765424e78592fd072d42462ab9796a11b1184a4b9298826b08fc04b80950269165616194aa8abf157c21241b5921a13d42ca820701ba038c48695cb0b76035c00d82ad2d0e17f4a0a8ec908ca54240da81f504220904286c2c30a1928b63968a2c90670b74419508587a6593c1e84207840e3da2840c32505f9324610d8c90a0ef0f5c9f24f2785823c9a764c7110e1e11d4764506585d651d22cac55720a106d610c81b50b29415682a8557147541562ab904f20a31d7c00d89030e31413e3af865ea09b282422249c78036271a823c03f2aee4f6a81ed55529463cf281ad0ad0e0e42ba515d78b2f1a28aa7b1c72f1d8905c60b8805493f73d8c4fd411b8b12161408d400985ea002275cc1b11d7140ce234849892c7199c0988962a05f0ef42124e69846a1abc1e08e68a05340a43ac966ea05334343a98d0e892f08dc24b81a0a04f0bc44685015a29a2a0c8794fe58c0e0aca7ebd29f05fa476a504cd591411294e1788102847b08f46ed823517d908f611e8a5294771cbc51d4fbd9a02308429e8d0686730ce4ab14f6d80d204321bdd4e506f5054610c815083ef0e1c14041e58036395a0b5c23f03ee05ac0b881e49e1326ac1cc4f03895631ca77ac0df1dc10a1e14391f49dc308fca3781f08bb7176c9cc41278caa049a768c05705fd3ae673683989493075c52480609d63076489348f7a66648d2085d6ef0215079647b81e49d330864b6e97b48f630dcc65d44c1852e0a5486143e3898202fc74c87b0817b02f43d8861b07c528363038dd2936726cc9d748a99152283274cc529091d399675890cf051e490a728c6771fc9391639687352846529a71cc3771c724b5c2d792d49c73169c2d492d89bc7378c8c44a4da63a29326f1c34b25b1374e2d78eb8893b3c241978349215d12062a384810939374695092bf25625d348bf4c67851248ca583cb8920292a462da965892db442489b8b772221149e278849c829b053405f852712d928ae515978a951f16dc9b84a5b8b5a16a42d39208860f181c1834a4d8626168a515d1ff0512490a50cc7a710b651ccb3c8504930b157c4c249158abe24541198b3894231ac4b764151843e0544491422d845608b24dece65289126b64818a2483f707ec1c18ed0931b2a3c5834009801225d617983d2924f19744b841eb963e07ac58149158abe) (q (ReplayFast.packedGroup 6 0x1b6436f86db1239120e0df8097012a04a4092801b07660efc1de8483170e15de48794fc8ac7048c04a83a32e723ba425f44d588c253da241c097012a048c09483f1089106fe17481bf1726025c04a812302520e8c22483b311a20e6ca3b85df11ea120c84883f116e106fe04b8095024604a41d18449082209ac00d83b305ea0b34468839b09aa338c3a982e9061e2e2ca3b85851db2336407d94510fca216c66d86af0306544c3f584d30db21b846728cdd212206fc9918c1d13a214d4ad344d5878208d46828183012e0254091812907461124135801b076623441cd82e9061e2e2ca3b85851db233f4a2887e9270e06ac61483f30402345a224c44909aa334c66583c11721135600d83b311a240340e0802f2dc223b2224c01b076623448068449061613540188065029206f435644d587665b84468444988920ef41e18dac88932f4c1df8bc887475d1c1d18097073623441d9826f012a006c01882f5059a049424c847d13a2130c53943a391a20ecc04b839b04de025400d80312dc20e8c2248d1719a60fcc6714449812e0e6c46883b304de025400d803107460bd416681250252048c3a985771726336c67285630d5e0ba4b708b8b1996105431a86d92a5a220c45088c910ba544c28284490cb2298c3618a1d0a6a1c32224c4470c6a10542b187290fce266c4cb88d106e2188c3109747204233643f59637089228c415387cb0d82160c26a8cdc8aef025c1cd88d1076609bc04a801b00620e8c1e0848387662344b708cbc8747006c1d988d107360e8c2cb8589154d0e8e1d9839b2d460e8c04b88d104de0254018812508ca0b2413380cf09061a8c516448387660b2413385770b46120cba3457788c2178a1d1c097073623441d9826f012a00c409280c107450f1617a8dae861f0c3c6b343a389325d1a052c7350e5a02940fb42758e5a0e0c3a04239803609040b98e5701ae3fea057c23904ea0fc40578bd684eb2f2c057d78127e609d45ec823907e20e8c057839b078a2c8c17a9783095636c21e2c089084607740c2427584ea23e42e783c52d4602bc2bb8b9927e60e8c1cd8dd70b9a111c23896ba878b15dcbc193f32f022cc4af18dd6815f173c13a88f90d4602ba1d1c7530eae15dcbc140af8ce20bd45cc97472f065e0405783c527e61d4c2f98fcf1b4a10441d182e91a5218d46eb86af2cc659fa1e2c5e7047102be9f98753047208ac05783c5205e205445d96148747369413a88f90e361b841d14671847219c42f3c3f10bcd19c62bb8b312f0613246ed45f384ea23e451685cf08ca17cc1328267282a0e5c483820f043e034c09545f39e6a1c6a2f3c5f304ea23e44ac85e68be74fcc2f98b232f02173c13a88f90ce207f4bc14671abc636c22f9c2f50bcf2e649f98da507821d5c11c822b084a205445d967f1b6108e663d8c6504722b2c17a978316fa3c0c63b423998ca08e42e7827511f2006c2f381fd2f024fcc3ab83bf084a205445d89ad0bca503c34286c70d521ac43da82268bcf3194bc18c7727e63c0c5be45cf9eb6173c62c83ef1875173e1f883fb1a8915de13a88f918ca36941fa8d4d00361a8c4d6940e878b02bc9f9864d0d621acc6328da507ea353413a88f917b25e5c29a8b992cc10e8e2a48dd884eb09d4b6d8c6484eb0ffc7f941c384422a541df9042819f2d544d583968117022c84f8a530116427c937846524da195417a925705e20b32045c10f019e483c02e808b24c200ec0e1926d0526023c3bc87c926660dc41e7839f24ad070e04581c3237e49840878e8727ba441c8b181d924de16c41e29440811749840e191bf0116033c907836324e20d7492b828f00ba043c51e408b838646fc8b1808b24ae0d7c1a8927124a209d41d144218526023a1d1c5e70fe6209c99e92608117458c067920f021e022c3bf879f03360c942108e9b220d033e930803b0842441c067925707460c942e7926d0be6458c0ec85768be7070c8df832527660d5c93892510d8655aa2e7c1c3237e0e8c13382f528290e8e0e191bf0b9e49b49e780150745173e21080cf24ae0a6c2e7916303360cf45c645cf8842033c92b829b24c216ac0e191bf021e52cc2c282e91da20a0a067d10724c2043c7c08f7f073649bc2d880cf05d249b42f0904924d22a7440f882900be172404e809f10561e4499b8455019a060c0ea81d9299115de8b1819b0aed10860e182c7237d09d61b88670838749840e1920f0842427c13a926d019e495c14a833b2ee909d613a8421213e441c2dc93ad2f7a20a2210c42108ca369c93645b7864a4d5a1d1c2e928e909d61d1926d04ea427c2dc81c3241e043c0679257052a0cec9b7805f08be49a21d1c275213e070c907810f05d2315c2f0926884eb070c055920e8387070c232926d051a5bdc93041c3a13e0a2c02e83a324da070c2db827524e116de0878a8e84eb00e402e810f0516023c3bc87c905ea4e442e1827506e20f3c19296cc838700e402e810f051609ac1d1926d011e1de43e482f524ae070c93885bb0bfa170c13a8371204d0e8e145803900ba043c2e585ad2e4e023c19287790f061f2444893330be60dc41d183cf24ad10865299256819f0bd42ec939124e2119484f82e927da0dc41bf9251089e46fc1a480cf0f7a1fb42f3842122c613a4935444f8b7a5052176c37f27da0bb41e841c3a4ae) (ReplayFast.packedGroup 6 0x3c5c08c82cf099e467c8cb85230c421242311cf1705be0b5c8b4867107aa188c1eb808c8ce346943388611889e1764140837f2316453c418846520ea00e430888290f8e4d8c79b467188ca41d416582d722d2181c33890e5058e453c01c8831055e4c4c3de8263064a505408d93628ce3119469f90748c470dfcb0b953f0042142432e94148c43249c1564611888a462a301c32507a516b62d686552636400a2fac4652346469432a8465234646942d3918b05820b1c8b485192af517ce413950c8be30a4cb8f45ef8d5e4eda2f3c60d1c9d177e29e8b5c8b9f184492e459d8c0e1c2c9a0458394ee30a22b1c4cd174233241d78d16899b13346d18c14899b0f0c1d68bc689471c1c4b94437886e106420b95cb01ba038405744378946193427a873b0e660314163871500061e0400285632a960c9479b87c12686133482284372f764102266c2fb051a13322b1c4190836105c43d8c9306ce3472266ca5b05f6172cacc44a385f609ac20d841708ca0f441144437a03e4102216c2c1058e440a180d6d305e626da150c1dd1c3506fe00d8c711906246a0dbc0e9005905664b08cec826b4d4c0519556825328145034123824641f48ee91d30fe246aa091c3a92e3e42c436e922281ab0004b8b40d19e924832065c5b50d290326099876a8003294c00040ad808a112204fc045013e442c2249136813f0114383843912da2094411889f26861a542bf86552f7502767589188813734c47058d9904da0a743e79450812f31e460f8c7b187e30c4627875301a102560eb89fa811734941368d8a8027028401e813103b23aa44164001836e06fc09284650002447c89090f7222e16ac32a89ed21d2004c9d982c121be440c022957a8027119409281bf036e0004009910d222e447c890865521ee27b4874842f0b9609342d591230cce022c16091028117181c9ad934c80cf19548ee4001837e004c0db81290246025404b8465021e022c12980670002026c0518031013a3a8c22288290f22033404f8065015a076421b40ad8252048c232808b04a6019c04d80310146027c0a48001001a0b04751844510464d0c40f884d021e02b406491dd23be4764a15867509422072064c10f1d4611144148791019a208c9a187c704be0bf447484010c5502b6956922513da475a04fd59f1f8502760db8013012e119404a8123025206fc045806700024a8c95082c123a6281c8464067821e019c95192a1244602b42d385cb013a032c3c488890be20b04503409d807e0b048e9408b821e022c03392a324ea495495084a9112a4c4caa9408b828a0bd408780010136028c04f809d01423dc492d920b1ede022c92a925d0b56172c22281370caa182441089ef0cea17fc30186010036222411884a113be00c42f7802f29c21d540bd8d9d2729004e2308012815b4a8c32a92a080cf3a8ca624013815a06dc0df81250252048c04a809708ca043c09a81230252158c0928465021e004c91492a9257a4ab416084fd01aa0c048ee4013824604a42b196d5024a1194087842d255648ac95784310582092403380a309fa128c06a82a1106a20bc4158b9719ce00fc3c887c70026211444385f5093603244538159099a167429a84968aef1c1c6e9442d824604a42b1812508ca043c16080d50859158e12a959f0182383a216c5a7054200fc367948d2af24a9a09ac255223e4464765912121ee195453489250062030488d40d584aa21ec3fd8a690062026c06088e901aa0a848ee40d5807e032c3c387911056227406a9229255213f495640d5851a52d491240ad837e0494232810f1cf202b492d911f257a3f4495f87070b5e529402092a0815b04940df8e79024604a412a8095012e02b47659103224229a42d3865500624d3404d889511364c4c4138fe507aa2b7c86f9441222d02b609281bf1cf2048c0948255012a025c0568f7101aa457c1ab842c81ab06fc08781d9026e4952056c125037e39e40878123025206dc12a8095012e0bd4050856325563f4c915843100ce02b453492af006202fc2bb80cb0ee21e1c41587c9130e128448983711462160c09a918102660764959868101aa30fa2c1cadf2c56265453f457780824a8a2b1c0a10b4e12a444a889b26261e3c413955101964eb41ea803d15be45da241c4ad151511263038608836f120c09282e9036e5ee416441b782520494174952f012e51dc2ef809511ea5b84241812305e254c42b18449036e12640574563824a0ba4a97809728ee177c04a88f52dc20bc42b1813506d21a8c2788a928ac7049409482e928ee120c2f085630b1e0254b9c809704a254bc2ef8fe91f8a23d4b7082f127665b94279871b1525120e09482e928ee54bca988123012a025c1609375005e0e2c241856394ce0d92241c129024a0ba4a978251012e048ca98809528ee4dd401788ed01820aec1788499085a04d42e7444984a229a41c5888d00610e8e0e093e88543477c87491d523ae195426741bf85e204940948123012a025c1d9801b074609ac22481bf09060a841e1856314e60ba469594510fd237c40c185830aee31ba2c1c22b2d250a860df82f5059a120c5f185ed028a1d4c499892f012e0254091812907461124208826b00360ecc468839b00fa0ba41878ba328ee18d42c285c31db229cca288bdb0fca1f8c3f386af0fa2228439482a10cb2)))) (q (q (ReplayFast.packedGroup 6 0x11438381d48a470d441af808d0226011419284e525164a34383865503aa15fc604427389ca4a32047c3250226148c402827306be0ddc04781d3a8820596412889f104604be9a187b4811f148c1af827306ee044ca208825113e20a43d1881f0fda2014022831306a20c943be812f252642b47d8816503ba074c40e928f011e124c90f8a9708cd0596a208825113e20a43d1881f0fda1df40229339251a04b4272928e825b24a4096870902ca21ac330850709c509ce16382730e8e044c29181d922491d1e139811303b20d448878747100a16a419286550f111d1e1ae809c84e7044c189870106be148c71c880506a20c943a3910f04e6449a3a3c11306260d441af835d064a20d43b59281026204643a3483582260c4c380835f0a4638e44028351064a1c1c41a896324fd20d60898313100a50d424f883509ca42fa402c11306a20d7c0468845006e0b1c44192d9225207644024883864a0d7c089852306a2023409888451c720b1ca20882911063e5c417c037011a04c4417913891071e4489b885183b250b2417c82f125121161af831321ae0d440468113058e418401e81d92b460b0485248358e0e1954bb7942c84e71c1c4b1408fa09220a43c1881f0f92172c149805d04e64ccc6b295211536023a418c2931fe920be82488232686207c3f686550c560fe48128608905b07740ec91328f131c1c3338788903b07648894805ab461fee16092668fe3199ca234701807a1c02291c45f0a451fae6de8c848fcf32241f98c5a8a470b1c29147e5ae2e3e22380c037008a4162291c7010a451f667ba82f68f9709040f845238932127c3ec84170f9616f42fe842904ee148ca5c93ca8fb316f4a0a97630bfa0e74156831306a2093c1e889bf043e0634b8b8ed914fa005c79347cb86a21f2c16083e48f971f2c05f84988f9708642de87cb0b22165c4f084bf0c7e17f23e5c5bd0432093c64789e1055a1c061af80088627040c178804d013201a420b84270aba0b1c5fa8a890582118438087cb0b2e0c4c3ec81c72e3227823ecc35d18c61c023e7c5ed2c191f2e1ae870118c6099c08182f1009a02640348417084e15741638bf515120b04230870106a2093c24f8499191e14944f0931d038d1efe4028402845f08bc73147b58e0e16bc4be477f83b200f4098866707ae4eec0b3462d82621dfc3169267144e44a2316ccb1008a16c49e3881f1052208c98987a32686059c31681d907f23d64896477fa4e644e497183d710a21f7c9ea477d8b6a04c43338fa48e0301341a8835f06ba1184081841705820bcc178842701322a245fa855d0e021dc6084896a8e03190433a88ae8c1f2d245df8ae48c17000404c44398cce4cfa0eaca91087105962d481d482270b1c3be835d21c60b041ae811302ca1df4839835f234207dc2d491891e5e459a2a8c2c122cd075638487708273306c5d68c5e822705943be835f06ba07dc1a8832508c2040c20f91732342462471c918f0b920b1c17882c12002438c8b3805707ae10bc333824d275a028440f882911c61134a62882b0fda1eec406813903aa044c22a83050c1e182c2028701154105961ae877d23120d743be835f08be16f41a8877f064a11940fb85b5018a154440f882b0bca0e6c83991731e26463c126866700be05940049415055a17f48ad85d5012213f44c393770c6e465425087b52e2e0e641e88427085204ac13b80fd13e23ff23dad073023216d406285511042210c02087b511464dfa3dac4d12a3e2daa3bfc2c721c51df61af835d03ee0c94383877f0efa1ed434ac5af0d2a509c22047b586ba0b1c1af81f706a243745bb82c121b51e26984862a8efb0d741af81f706a20c94160877c8eff0b1c1af835d03ee1c1c2d783510afe199c86e862d1136209c220916c8efb45b44a191608ef34c4c3f686671b8d024621880908ee31a54a1390488ed741cc85690d70ba243123a0c4152aba4dea1c2c38513411ca62f0947508cd0df61be87e48e1b4a9414892368dbf23bc38c46db913e4c2a183c5b3060d19fe10b820f043e29a41c093e9063509c613889648747006c1d14023804619fa1f0c73b07c1002e10c800a84eb1cf413a46d980e23482363c39b213906f60de8a608d87261448a422d846208b2360c00114691ace0a58ab48b8f07a421b85c68cdf1614337427dae0a09f2246c73d09191ab610c8e068d5350845bf468180923eea0ccc01b033115863a785608cff005462e463385e618ca33ad31d1ec90f8633f83e0878b0f147294671931a32aa2a7c54f1221188e874971f222d1886b3186c68913123c75d84888b1b16346728cb907f630aa308d005223a07648be45f58a6a126c4ae45ad98ce47aa248c4910eb61d4471444919bba1d346f041f7a34a462c2d885f520ea233c414879103ee453c16390e5277e12420fbc5f520ea462c2d681f7234517d68d2918b0b6211942fa91a3229e1954023971f0c120bf44f682970c0e45748c1916900da0b5c7bd827e83ef5c7c145829522ba07dc8c142ff8b560bfa2d6cf7d2315159e01c825f0dba1ef42638e76899f1efc44485ac89230b048b442cf85e6040a0fbc1f705d6188a0fbd1a50c221764140837f28ea008400f80150bc246440fb825108ca41d478b864d044e159c16790e5058e453c9b180390b66098c3e28827278e462a167c46520ea) (q (ReplayFast.packedGroup 6 0x449c22d8112842b003ca5996770b12014c1608003006e4b54199928115be046c980923506e20e04163912708b658ac0dc8113813e43142fb80c98206109c2ae409f839200d499987cd0f1e1afa01bc00f1d0e032404f8f77022607e40b282c1006d059696892d90e36378c3848c48806f003c06492651d0e3ddc08981f9224e000ca2a90c502ca027c9e78033002a16f42289623006e48d4940805d02620cc460b895b158a3aa4044879902bd044e064800f0006044c16080c9001e3ddc6f192d91d0e449c0b2809f279e00cc00c801528aa499422d82150efe4a0210ad2650496378c8628fc9246a017427281cfa59a10d4099955a8193027c0078e8728aa032482f82c1214602840e790d70b6a11320e7c0c9001e51549e780190066027c743905f0582428c0e790d11d5e044e4ba8112839f02840e7844d0f0e15cc2da93130566435c1ea83d7095a42b2064c45f001e4f3c00a8019042a3f2491c953d085e059404f80331d0e16f416080372c46093420f82f305ce10a421385fd073a5d8c28085c3012a0f54b1084e32d661284162913925be49cc97384530496028406442c5a67a0d2c63a8828842b003cb11809f1d0e515413995852ec60f4c2148215136206d4a5c8d26842b16f413985fd001e3a1ca2a9585279e093c1e9842904ee0e74b11845f02ca027c00b8215058a1c6c0da83031bee2484795430393e2046456542c58b7a17f40078e8728aa56149e7801508a2093c1e9842904ee0e74160809f002e3ddc16283cf2a2e085c10f83e51db227c43c68c3a858b1f2c2b48cea84e7003c4ba4215a226174489c4037801e4f3c00c82750b7a0b0401b84ad0eda588c51d880127d2085410c87d882cb003c7438f7721c6027c9e780330032515413981f70582459c05081650ae60b149ef95750fbd0b161ea83d7095a45ca139c00f28aa3ddc74391890b6a15440b2d0e320e63cbc8c4409f801e3a1c7bb9455013e41cc871811902c9044e2de800f049e044a0b2cf77013e15447bb809f001e3a1c87181df233a515483993cf006600642de80a123123c4c54e85730b6a22b40fb83d7006e45ca04fc165001e3a1c41684f1013d05960078e870b7a4f3c0b28685003251542f280092b0a17f4126842904ee20b429a962303920e6c33e8273069627dc5878b0b0d5e21ba139c119224e44bc1a585b5287602246b5424d801e0f4a0b2c00f1d0e5154a174113a8721a3c1568ec8813f076489c403784ea19dc3b68531095a1c44387806111f626ea007c037013e003c1ae8111858e027201bc09f001e023c0b282c704e6017c218809f001e044c01b811102620934192955b0582116a0b2c45f2589027e04f811304e600dc08883250b6a589a007c09f02260b144588827267a0444089809f058a22c43c7808f0b7a0594326800f04e60b1c160885122090b161928111013e16bc21c416788261ac4ac4400f8b5e0f5c30383390fde1f6c7f2800f0bfa170c3fa4165813e044419281650c0e1de41624165864a044c088809f0e0e199c0ea82c1064a044c088809f0b5e0b1c0b29104811f0b1c088809f0cce044c139803702620934047835f064a38e4181831303b20d4496a877f02ce49943cc882b08424b14218805f0b9257ccaad87bb094211bc3ba92c88843044c0ec8273006e0c94088813102ce1e6c3bd809f0fe20dc49819235023201742104351862607644a943138cce00dc0988fbf224d0c0e04f870706be38e4088866702260c94160816503aa2ddc88241658e0e0592162c8952f75027e04f835f058e4b64089913903b2044409883251251027e16382c1022609cc01b811106be027c894976b24cd027e0898273006e027c0ec93c71b0650b204fc31306a2023c160835f02260444098827306060c9401b85b10cea442c9e383d7013e207c4148b23199a117c98987ed0f060224162431385820d7c163811302220c943164303858e0d7c181810f022609cc0888351064a0c4c22a81d9226e38e4417445586be044c0888273021e0c0c0988313064a38e470d4313806e44a40ec90770ff50c0e17a831306a2093c2de82ad282a0b1c17887e4858b442c89583d70c0e4e5c1578303059609b41b893ed220109ce088831302260d7c13990d7058a428c1eb83390fe6209c99e90c4858b0c4c139811306a20d7c1ae82c520be07643b5427382220c4c089832504e6199c2d7870703aa0b1c0b2905883ab01140ea427382260444098831306be0c941639061007a07640b3879f104a11048634165807a07644b141118626044c1a8835f064a04440b29035011a429c0e9c045131207520b2c165022600dc088835106be023416381d303b2443a0b2c35106be0234089803702220c94096c5af02ca1112088c35107360c94089835f011a04b42f28313215a00dc940845f250a017c088928f0efa00dc2da844510521e8c99c8272822316d42228829101a207c415870903ba0444a1481d50ada102c2bc86630eae1c7c22a41d38e0e16bc887903d0582493a096c35f06a2044c189808f0a461c6c192808d025a074c046927d24fe1c2432a80091c51074e2d781d2825b4a4c856928f0b5200dc0ee8111251a04b4940452386a2148c940835106be023429184e524f6044ca1a82c7221d148e089835106be0ddc19285230266386c3a3877d858e20723a3c08d0cca) (ReplayFast.packedGroup 6 0xe0486b835105925a4402780e90362248c4b5435180060ab416183df07ba418413b8061005e17f43259607096a12dc8658785219109c698082710cb60e7219cca791bb50c4e6168d18861339547ea42ff868e010cab242fb86da003c1b442d5801e5172162c63f29ee3b4a12fceb719d9088e2d895bf1195086e2d8845c842b19544f642138036168c15f86ed1b25073e16f947482c30cec193833d227d035620f81cf01aa0ef42c640d5883e164c20f81cf046a0bd4b5c9721102e229440887e3102a1e9c1748c2d0c6a16343ad80d50876069410982a705a20a4c0b086588427073c17a96b901aa10ec20f86a12c4229b40c281dd2d9105864298ece81ab1a8420f800101c20bd4b5c81cf046a0ba4616972110221f8ca3780d50c6a08140c082d305aa0584153826b18460faa0e7cbb907fe2dd20b0c161039e34f41ff8d40839f10041fd8d9482c3313461a83fd18a9057e027849e822f10547b04111a41a4f5491740c79cd60b22047c01b0586039c35a405d8afe0c12002c5ab2759000e0888003000a017404790411d56031c16382c11fde3b7c7c38e731f55031e001904105f6285408b8f3e811f0174002811100060bec1358419083a105c0478a15018a0b24ace9567212a08a4063815f05ee129408781cf1d063a84543871c82bf16ac0af90492e3e20a47768f330f22028c80b415f9d0639fc0af8ea0811f106c20b8fef02c2023c1e5416185820b1c0b082c105f6084c7498223021e073a109c2fb0cd63a241098e8c818f0bec757866b1fa501760028111000601749d98fef0cae031a109c3d70429031e16082c7018e3e1c76f90411e1e3eac020976a818f084c10d82c703e20b042d581610082031c17d8419082e097c77b8faf1f2a0764148903d0dee298a12fc3d7042a3f4cbb58efc842b0bec20c841b05221ec20b0c2fb0832106c7638ec31d960dcc1eb82911975031e17d841b1ed63bcc7b8837303b20a4460c405d8006044400295b3142a107420c80c50592567402e8527018d057e0ec904680bb1064252805d1e863ea47d7405d8832129420b8103150e01745438f5280bb010417e8f330c0a1822002c11100060bec02e878102c2001474e804702bd0586399873b0e2a0bec20c841b083a0b1c1608ec71dc63b9c761870707ae33520afc4371dbe3b1c7718ee705920d242e58667054e10cc76b405d8222000c20c841d00ba5674160815f02c23d0c459904a82c3000c0208161042a0bec1a490450be23aca10ac2fd000505867998f470c0a05820afc00300ba0b04088841702be040c20d84191926044443d8003042a1c1cb8f8f46842b000c20e84192b3a010417e93410c0a3cca0afc2fb20820c247a1405d818a044400183770e661cec38a82c900ba08540af900d1fa5085610a8f87203e41149ae8707112a28349898f0f2aa63cec7d542158082107420b82151f1e1c1c12f82f70c9a23cc315425f8836105c52983a51ee10856020844880bb0314164800302220ddc21782fb0492017410a825f1d563a2475989f90b96181c50693591cfe19942748ea484bf0104111901f02c24112111c04105f609ac3a18223082e20c432687d8842b0ddc399873b0e2a0bec20c841720823abc7c582930142298c089c1c9089901761bb82fb021e044c02e821520820a4c3ee421580820bec0e78f871a3e41120e7c29305fd044e0208e891d5e27e42d894a48223559c08882fb04d6107420b811305ee0596232822882bf105c0814117851616e4023825f0f8a209c220411388ca4e72088c0c5086e0b1c74e40efab063a3a063c417192202ba04fc4bf113102762ec8eac810701b400094108103450c8c3915508ca0a2c8364053924612ea009c037001e4b541608053013a004c1639491224e116c2b490a1079243141b8837f013e48d2009d31f058249941cd800f006e014c04e816500264a049ab811101060f6496c92cd0cca462409981c904964b54050803d2772073c3cc879d00ae1f24426878b09be031c08780ef20024314040811702260f346564083a5b24b340e49189058a14d46a3931f030a4ee420188070f39004e0b282c124ca003c1eb89e5195e0b0493283d7013a07240299189263e057c10a90c50112020c009421580a6462409882c124ca0f5c04e81c90cae040c96c841f0cce1efa0afc131263e028401e815f0f324c4c3f690250565027610a816501390446007811082cb014c8c4800f0662378c940811191b60064256409d813a431410a800f05824994029803725aa044461b8c1706060f5c1499281246a0ba47c1409d842a003c160926500a6462412580030cae01340818de305e2109c163809917ea2a242ae931f08b6027402b81c7007a059429081ce842b014c8c483d5042a195c0818de3083e2a0c98f4215801e014c8629189042a0d2c1e982f102220c0e5ba8c1701122b1210ac2c1001e4b64b3b93d707a61a9c09ec4f11001044e1b8837f11ed014e1609265001e093c02994b3276659dc10a81132c564a041eb813d01ee1ad209ec4f30589044e10a800f296659dc9d982c124ca092c0e48113250252441eb82c503de449c22d8caf13ca199c5d584ed259a04f428787bf0fe6107c08190c5006a020c3b942c5a5a21c6c3848d4a8227003ca59858900a60b04001803725aa2b7c08d9301058e06e491a83710702))) (q (ReplayFast.packedGroup 6 0x8145048445103e20a441587910546261c2508f6d096e026cb5384550562025c0bc84c70c1d0ac6a188d430c2e163c30d86bd00c10a8e876914503b255bc04b91f128625672102d77723da47ac04b86550f9650c474c809a83f740ec1468d5904c60bf496a87bd21f24b0c158882b258e25144c341a3864a068c3e581f903db1acc0f3c4f105f5068e0d182fd1426025a0d1d777187e48ca0ccd0ed03b245120bccca721e1053608182f1020606642328429029a4df423094f715122fd4064842700360e6c03e83cf03ce031402480ab08621a041638fc1124623b40d481090e7a28ec1cc8e3506be5c6478c962509f21a140f681790bce068a0f6c2e303da0e841168ad31706578c64541ed8bda1d4c36588c111861eac3cb87d7054a07b45c09609034e069437d815d040a047456741ed93d60d1c8cd41e7879e040c0cc8465085205349be846129ee2a240648427073601f40fc849f03da079c151884703f60b24b108657200213e478e818683f7567467d951b03f60e0423a42a3820610a45448461093e09c4232937d019207e400d895d054604247bc9001246253c42f6913125b64ba43c292e08547127c544944b2ba6375480082c884e3529c51d84b9143e11aa0f3ce211c4e38545f78d630eaa3614b0486850e3506662328103085205349be846129ee0324213801b073601f429a81e709ca13c41e7843b093259ec537847b0aa63c640cc81790347068c72d84011929068e1d08f5d0ade21d43d388bb034632342008e4c834751cc6089697182505e66bc8d771ae2311468d8b111b022ed40c1841502f1066623483cf29ee006c1cd807d034610cc02682c90b8256744bd827119ee4d8c0cc89f70bc609ac15186af1ade132458542718702148425a802e834753dc03e81a9042e086425f82710592095c0d185ed05c727dc4b484c9181a391c7a68c971a7208cc0c1815d05c5068e15287d50fa621e43d5880f117e12144fb8969099230340d18c96890b1d4c59b86cd0e461abc28d8e3e8877040c213846103ce119421494f7151210ec7958715090a156c246c6410f9512165448f2b0a4a1214219804d0592170467d899f070212d4138443b8206109c23081e708ca042425c84bb1fba4004b7782191ece17044a842e3882a53a20f3cbf5009210c4340821703ce042424984ee829b040c21484270036119417180ab0862085c10c848d012a05344eb82c7058613c41e785c11e1105360818429084e0b8c2188219091a0254232865f042e02ac0248461019210ec1e78399294e154427c8fed029a15722a8c21920222c244b58e1f0d5a06ec200809e891b0b8c064848d0aa1157624a84ee8aa31cf408184270862086410b80ab15122fd421483cf0732154424a87032dfa13e431985268aa33f340a6951b095a13e2246c103084e0b8c2188219042e123417984f12dde151658488990802387a001c0030cfd0e1600183848a83000c5cf453f800626c2298c0030af9149e0018eb88a47000c419416b800605aa04ac003012914860018a488a1f000c4de450980062912280c00312dd02e600180b889df000c78344eb80063eca25bc0031dc909f6001827c891b000c4a4447580061232237c0031cd90e9e00183a688d7000c663445d800629a222dc00312e11156001891288a7000c4e2443b800613aa21cc003132110de00189a08243000c09044358006166a219c0030ab910c600185448843000c2a0441d800614fa20dc0030a1110660018500882f000c2774413800611d21eec00308d509de0018276844f000c11341d78006075a0a4c003029106be00181ae830f000c0c34169800605a2032c00300c901860018060805f000c01742e382060b9c00182e30e6e040c21383dd0aba01340c38a89021a00bc1e7838107d25b1a171c0030206109c1ee855d009a0b240018103084e0f742ae846515120b8c01780030852197c1e7838912d627c403042e385b25aca138c2e305b609c21c3c38705ae02f21eeca8902060f744f084990b0e187416a82c887bb0bcc4b540c98006040c230804b07ba0f6417880c9282213d4004800b2cf619043b843dd8006040c0258001019213cc1b0871b08ca003c2e0821915120d4c1e3808308c2054c00d839b00fa13a40ba800919f20f74a3c82c3092a1cfc1f38e1f11322d4420992eb24621c1c4599200882708b43a5853d17ee1c241fc960918a636221eec49f12d50f66000944886830be4342815305f50ca6194834122e10f360018e2f004e2ea21e5c0030afa0afa1d2c331066607da03fc73500fd0db65eb808919ad0d7e54496fc86a31ac413a932b137109d6115962e84e3586430b41b180060d4c0a182751eee094c1ae827107020dfc2be82c32c460d7c1a8836d073a0ab433483df07ba26ec0308715035e00bcb43864b0b4a128449184b5096e126401983a50796268c572811903610f2e7bb835306ba09c41bf839d0cd20e94b1183cb03623c84222881f10564c5c6c6828b249a57d491e43cb89325b9427984e92a3617d46b4834923d248048f9878523f10e9624c83a52dca13cc274951b0bea416c877828b21f50e964d18cef21ea4184895856722010db6001865b1f5a089a1afc3532c461974214839d1fbe0bda138c35304e210a41e5435d884e0f4a1a8c003056a0b6c6c841b1828609d47bb801b04e2) (q (ReplayFast.packedGroup 6 0x15761be8feb07ca02ba228c5bb00ea1142210c5d900ea51d417593910a4a176403a828507160dc4041813f0a5218bc10f820f04a210844d9855d09d214ea210c04f1f1a0d9c210455d896a4cc48e9453b8a76474c8ec91c713b2111229dc26305fa1ef493a8849253914a62ec8075050a0e2c317852525ea4e4403a90648a4b01d42de84508a23011c7c84045808a010cadb4501a79609da218c7570ea2397a092c1250861118ea3f858108c50c7e18d8f41063d136e2148764899f32cc714445d86de0bec22e83810645125e1a3834903ed118eae9951b2b3a3a642964409899e1b3a10ad2272572476cb9290b6840b303c72495e31cb90746a7b8d7c82b7003c9e740c1886e06ec2804093911e2f1435b8c0080b7126401540079cf64d32002d1772302001432686550b6245fc003906b119e20a43c887c709b6450417e815b1516454c2dd941480b3187453e4007800e0b1c2b34007a282001432a917f0c9a543417e881f1056001c8a9805922be0b0c231917909fa261c8bd84a10c3a030453e877480b34504a86882326860c94002865522fe19345458b270dee50e2003d14105fa17649c88a8a800b001c8af80050586437a003c0072282011c1c79180800f14ec002c041000e41ac002915f0a5202847ab4005800e41ac08c800522fe14948a089dd2a1a454c41485d90f223ea445987b722d607dc48b917a800f0014232917e800b010400288232686001c8c084a9042a457c9a58fcb271618ac0fb85ff22f61bdc06082c105ae54bca3b82bf0a2238c2003c0411df641ac00382990a51001e2d5811913de0014410888910521e0c2b897bf0126001c02c805b092e08dc20481d1040908568bb9153042a45042ae8567a1be149602085248abb45dc8a98215058e45022a8c2df2ef514ee16390de8a534504292c2c70582460486f915f09f716c485444db858e0b0486f93bf22bd12de9b184f314f512d6020803b008e414a242c48506763b32242d07d1fee418a23ad45328e5115608c85b327b64dc43e2800726bd1126308802a8457006c34e86a50c7507b63ae8a7082cb0e6c0b2865d07363b1478882c505ea26540e141cb89e200220cec0890456205440c87a70f2e07b40e5819c805731ec6398449183e00ac17a8acb16fa022411994730f4e20547318454805731ec60f8c7918e600ac56595e316f900ae63c844918f631cc3578c1f187e26e4461881b08ea11240158b7c88932df42248c7a83030f0c358903f030209b43fc447585e2319222ac2f318c911261e18c1e8877006c4d24433ada61b32209c0392e290df6071805486f725dc2ef8b630a722da21afc4db12ce401c5659019168d0cde23f885e85c74d1459342b1804e0c5415f4123a12a048a0a2c55705c605140fc835b05610b8e33b82410ec24e4c400835529520c820a2c595094a252c33b814508de0904158c3d3040105161aa8200822f051408b42a3828a1d020b3c14502cd0a1e0a29588841705143104209828a4e52102c145299107ee0a2966883db051410541e7828a1dda0e3c1450f65068e0a288928333051443f41798b76104c2d1415b807208220a6c37d11a504e609c83c3177904e66cd8bf0825342c4b8f907c82230b0c6a181f08193117c1628164815b529c2f186de8137266478083371255026650381290b59025e04b8289052e492204bd205052246d2045c217086500ce5298103084e00cc2188219058605341e382e72a5e1194007903b064a032420f808b05fa020402182630f7a1f0c989880913fe025c9ea8403039207741af92310926239c0884097864a003c81d804304c61f049a187c3113e1f143d083d507ae025c1aa814f0a825dc433087b509f64ce49664097a4fe0a3490c408b94a6040c2138033086208640248099058605341e382e705e61194007903b08c22a245fa8325019210a404583d5012e03a40e39719096e24f405691bd227a47148e191b9008a04c404d82a109264702056c3d7207644fc8e791cd015a472204bd6fd1c6a1dc2045c0330586294c0818427086205341e382e72a5e0bcc2308a8917ea003c064842908ca0e6c03e8179011636dc5918bcb1b6a361c3a982330f9d022e10c83c7001e0e6c07481c72e3212dc49e82fb0d0a022c04b84930a521c645638b510fd608b44db86252c122c92045c1a30272022c022815b23da19545e8408ba29a44ec32a808a82f358840dc835f033205e42498a81008a451c8a2954f227905e60d1880102f219542f391e9008a45220d1d14b008a47aa0ccd6212076025c249880102f206648e191eb0b3a47fa0ccc6550bce47a422491c082f3480490285e70bda14ea04bd03b1502111440f9313012e026c8e293d523f9026e98a8608812f0a1c8e188d723f500ce081814d078e0b9ca9782f308ca294c007903b08c22fd419280c90036107c03e82c9012e127c24c959d07aa026c25081a302f2248c0198199083e0c94007903b2b3a0f540d18569078e0e6c0f382f903da405432a914b150643c20f6cc9b170a314464a95d506f6540a0ccd7771426111440f882b130e06620bcc499093e0f1c25f87370c8a07b40bc41a39ab2098c17e87c32eee32020bcc00f1e3e37a452b409b8cf63a0204bca53029a003c1648103078e0b9ca9782f308ca40ec2308a8917ea0c940648429084e0e6c03e81a303f6) (ReplayFast.packedGroup 6 0x1e440ec9017001a386a0adc05d2216181c2328a5d226d044e386943b256a0a44920405da5b20d0c904800108960b1c89c815b058249cc050805d06ee044ca24415b86864824225800f08f64b0202ec3432412112c1639139009a056ca2a82c125820c941ab9273011a0f5c02e837106e6513c926405d81420c149d6881f26261fb402e82b2860b15cc2ba82b3260e0c12225c1f725b211941bb834324120b04163927322720284228434388960d0c960444b86760bf496c434384ae0d0c055924d08ca4bb414692d9089607dc1a3977488974b6423292ed051a095c0009775064a51240d7834388ca4bb4904851b249a0a341a19139007e112c3e28827275a4b6228dc08303ee48244e692d888f7020c926846525da13cc16391390522172c96c849f11b219340008c70868716cc8d9431d9dde0c72196c001021e2344091432b8ec21c442ec86d90a6a117c25f832b07a60ecc2798a8b13a60b24733849886571d8438883199e6a13cc49d4309a1d20bf488b42758612323a109c553100108261d7827483eb181c604409b81360cac1a1832c83833a7c78d41bb877606620d4c241037624240d781f48213193448d822b021234242648ae8821319340d4891b132a006c0848c25132606b40e08553297a1254400871b033240a436886e3199e1a7c2088e55191e53dc0768ca90c6a34043578dbb041107064ca81a9021230940d6899315d634443a686d703820fe466782e70d1232a4661863501e22a8468041c1932a297a084c64d0352246c4ca84c915820c64578810903821262084c99515820c64578801b01b2039c2008add159a0b9c08481c188d251b4430887115a104260848fdd006226bc0e081bd062235fc10986a505f50c662a986ff10022b741fa8ae08353265418c8ac115c606a437f83fb15b90c66264899519be30941ff8d110dfe0fec65a422b8a8e53b20d4c995126101fe17a82f100fe309c670855303130ffc68a407f8aa61d6417881a900fe30745b88189184106a66728ba11a0e0626255819880ff03842a382f12d3a14d41ff8cdd0ade21c4430818880ef1a8c0cc96d300361a9434e85a304561a1430b807710ea21c445d88611f36540439186b11f7a006c531807f08620c6415e81a906162b9a0d4c4311afe17dc18581a908d2146c660407785ea5a742b7853513fa125423f847b00ed185e6128cdf07fe344210ec2ad043907be40995d2835f15ec06e82f303d207bca54801b03c6035c0d78f8d202603a40ba804f079e23b407a896a8c230b041b74609868e461a199c60903ee0ccc8b8460986620d2c04645ff8b2e272c22d45f78de2219a21dc63f0875022e107808a8beb16cc9a6407f8e5601fa1c2c2170709024612480908afb0cfc4e443918b0a0e42218c6f10af9104e3ad8430808f011c20940238042008a005c04f001517c62c8866e8217006c08545e38d123ee22efc68918790f8e10c83e28ba3107c35445c5861624e204bc09711d105ae0b595808b87006c52645b980361ad21c8c5911db10d161d988d106160e42196c32d068a44fa2dad2d728764b92195c1f7011a0cac04d45ad9516274a2d5cef914c5019e03391de8b3b14f401544d3841e087c23741999a1e134c0cc8d17185216741ff8ce28b3b0bc457784c905e6344a0ccc1991a262fec678855981c252e2299c2f107360ecc4688503ad625da435d86b90ddd06661798ce3033233c227fc6e70a921c5a269c99519e10666687875f05ea2bbc4da84c519fa26b431f937d0e32503c13b855902f230a423d83f10c3e0af46694189a06651b20b1c19902c606245eb8bf307fe00aa0b1cbed02c6311c0b18d7b025708fc08080dd0255061e0c3860a82570004095443383720c2c49a419983122f5c0b18bef172a2fc40cc8685047a2d820ccc1892e8e2f5c38d8535030a2fb20c4c16305e235ea0b1c2f32e8e2fb429982f5156613145f3863f209e2fb45eb94210eba205445d81630d0a2fc4a808be882c72fb45eb81850a6a508417a8ab30eba1314a7f8bf307fe205445d885b1022103c5f88be91d821abc1fe86f9086606645d785c502ea1abc27c800909a6001427f850302c60624ae487988a672f5c5ca82f515662fb45f88721102a22ecba385e5126e17e42fd859d2bae061429986850a6a1c4a2cecbf10ebe14ce21986af17d105666768cf302b214f4803802a8a5b163c22d85328a5714b4295821729c5123e7c286f3091d166e2fc8a428b2b11b42c0c2b5059115f615e83e6896b196c0bc40538036014a01ac4b5266241fc01a90ea80b3016482b90bb0586426c02c9057216216c4326934d1136209ca8682c5858e41f202cc2292162193406282eb1e2242eca3a90b3058a007c3c290b50afa01643ba457da13601041c790ba817f548c05f802e8af316f413b85fc8ae316442c48283137d15b62f085dd097d159e00d89ad2791157623d8df68237046ca0a45298002500219ec1f920de00aa193c32706620cf41a392772d6e4772193c00506760c9c8a596b722e11496173949e867f0cfc19e81f688a307642264127806a169c09344218d561b4c343874b033255121c5c8f12e2d0a165fc8bf6839f10842ec8075050a0e2c292947505ce402c10b81cf08ca15720e7c2510c5e01d429481cf28ea0bac17485d9050a06341c5842108a20da422f8fc11611))))) (q (q (q (ReplayFast.packedGroup 6 0x4f241738a1f0da21ce413a815101da084417c842b073605e401480810d9623043cb880f023a06540ee83f5118e370a0cacad3186630940b48b82823b1b2c460879710f20e843aa8b3703ba2b1c208811d15862b5456786350d5e082a08ec4c9023a36e407e402980520206040819507ea37320cacdcf09922cb2040cdcb07ea325a014c39b0d96230445b88b910f21eac3cb880f10061fdc1a78081032a08b41fa8ccf179e348c0148b28832b2b4c61288e1170502061cd83a1166e065404081b3821203f2040c04704b2020421f8829104a208c406886d2686101c2a181b307b63cf4839828b22b506563aa886507ea2f34a5b8dc082f327dc36588c110f21eac4078179032a35ac119819f188508ce58688e11761065665a8bb311c22c3a0bccc43045a0774bc888c71ae905961e982f7120e394417240b58122038404884f1093d024622f809102ca02d40bc8195038653dc06482f6832b059404880b502f213c42b3819482f3090cba340b582ca024422f85bb0d0a179405a82f52d0e11c431c824302f102d62788165003602d40ca8903279106563b0801b08be4e444b58391020a09c205ac09108ca016434285e502c608f40ca808906da02d40cc4195969602d4598416589e2139c048846502ca0bd42fc80c90036088482181630b761a142f283c300b21b2c04488c110f206520b2c16309ea0aac2dd968727220244232845f0d0a17940b284710c725d941e18059000a065c05a82f12d750596a788c7112d606fc4db83c307221abc3649667129623045a68b47005621e41bc409188be16ec34285e509ea006c04893912d0e0ab427885d502ca1db40b184db046653c4638896b037e26dca7b83911fba0f8cb338105129633ec2478b4d00560fe4591423387361794238863905e205e611e80b52d75059604893910baa0e7415685bb2d0e006c22f816505e222aa048c4f10cb617e400d865d02f202441aa84f508ca117c2dd85e509ce08cc25f84b908c6252c2ff85c3078e02ba119c2f509ea0884821868507361b2c460887905ea139cbcb8163032a022411980c5067906565a18b47032a1abc1af966084670e6c36588c10f2e0bd4aeb8169152a0bbc73e4195969a2d1c4b38237032905a6119802882cb25aca7b82f70972287c24440918cb6197429f8e4502d1016674881652176117c85890b30b620b1440f882310564d0c02c908f045213f44c390b50942129c3ba909b0c0e3cf404884210c7101662ec805927210b16220950d058a415a0b2c4f1093e0bb4249816485db13c424a4165a17642c404ec5b1216e0b1c83e950d10464d0c3858f3d0586426a03ad0bb0dba48aa012c02512420c72012c02505da01d2012c58902ca06d404e832126ae19a4012409d8b7a05942c48c9f2dde28b4195809d05d60ba41a1930329ee2c22176c2e90b120594b778a2d06560bb40da824485db18bc2de82d7059205942ec86d9036a0f5c0328149004b009417643d7882e00bc1bbd6a50e3501d62c481652dde28b4195947527da008403a832107a60e52195c5d9036a0b9c50f947527da13ac0108075084e534218ec31d0b7a0d9c19582e706e70f1c9f6432b86561c6a1a1c3950766073a18ec1650b7a54fc2c481b505da0c741908a4b2e810cae2de831885db16f400c8027004251d480582e901d60b220b2c5bd0bb206d4374902d2bd25bbc38d853502ca0b0c1f3832b05d20bb429980e109e64fb428185ac86571ba41f3871b0a6a40b4490957d09e60c64af58a8b0766274a0b2c5bd0655029e0b281ce80bf044ca39805f014d0d062238fa2834711a4a35402981e200a2053c751081e59fc2828e690d5e16a4ada85c90d0e221c444882b0f76029c462863703450c16213824485ab197425a414b84320834032814b05f501c613f80710ad908263b1937c83e72dec6f38b70837f38545a184c91c250256213809482b7090449681af27cd03fe3b0824102b503f65ce8d0d01fe345407e8ad110ea22ec3d381bf03321d3c2008cb707f233443448cc50d621ffc1d7820906821b220dfc0fd01fe34541ff8ce0831314dc4ea40fd984e03f44ca8c7081ff2e7407e8c710aa603fcbcb8a9881ff03f40c48d0d0dfe218c07f86ff196e062461383d304260fd466840ff800a512407f41898dfe08041e984270ec2056e17394a081fb03f40ad40ff83322a64a8f8d0281fb03f4613818901fa309c1fd8cb70dfe33ba07eccef01bf006c06f85550d8208fc10c80fd01fe395c0f9415b85e23382089c2351e46398a035c8ef0ec21c5202ec2f10a520b04163805d08ca01ac0df82d5073e0c9418281f7022606640ad9703197d044e71c8139093e139408983c30756367c58f84c91b41044e08985b482b707dc02e8465037e0b5457681d9225214640ad4305858e0b040358465037e017416a839f09e60d5c0ba871b093e28842b1813900560fe466642d5a57e4a948918beb24bd06fe00783ce80d70bc45448529009a0c14120806b120e1cb4762406b809a182c034806b17ea14a416a800f00661624293873d037d0c1618282f1009a182c034800f0066109c21a81f7133a0424431430588ca0b1c1788e39009a182c0358bf5151214a416082e7081a215c483962b0e5a1cd435c9393041a0fac1908325060a4a9491b92d7052206fa182c1f70a32056c006d4411052) (q (ReplayFast.packedGroup 6 0x5d8c16180c7015d01feba380e1055601fc03a42ab80020bd446880e12e2e0ab4155828900e90b9615582ad282a3afa144c267089e3afa11ec2f5047a0ecc00d974701c201d403f88d104ce0d3c156897a847b156411e82890402058c015815d000a080e279820285130bd46b18d4d1ac2058c4fb84ab1ab908f6100802b05ea08f47118ddb045e205445d8154847b5a8c0b182f510d25aec6ee8ddf08e21d646eb84470b9a17b466b40638002043c11e828900c6283c3098a28804b00a4012412994e6278a031c0010252188c22a8062828f5a240a342898002043c172414780020e4c1cb818f028e0e2a0d9d095005206cc85e8289211506cebac81b2876b01940d342e185823ca2141c427050502f616480a585ae029417b83c7084e10a417085dd01790ec6a9b827e868b0ec41da819886630d1c198907a80bf08d473188151176216c3d3881b28e6022402f432da0ae43a487b972522410aeea5c80ae85070f1c21b407580025c5ca37816b05ea0bc4174807507360b2415d8ee9065a16142c386d905020a0c1bf801f057e42140e283e90e6e12fc67a89f100b65aec1ff85991c490cb60008ee905ea505423342bb80ea0b2400082e905e25c5ca3783d10bbe5674000946f2e2e0f442ef83e280eb0f6c196802900ea16142c7801b00025c5c2ec8ebf1dde175cb67836f05920aec4d7432d80ea085400085850b1e006cb8b8ebf05e20cb210ac0011dd2119a03ac3db00020ba4a37801b07ca35fc2d1807505021a94aac40758b4a0bc40009717021e0c941a280752ec2425446a802914520dbc17e93ad23c220a441287070f22227c066972f03be4764276821480eb1694000810f0c4604a4031845500e9018e8d5806323a50f9600082e905925674178971728de0f8e0b59713015d0f6e00082e905e25c5ca37816b116a0f6c164959d093602ba1edc00128de22d42cb859105d20bc4b8b83db05920afc00f828312010f6eb5f86772e35049e00091172162488c09392a08777000495192bd245642ec14983ba863f38e474b8eb50c26496c32a925c80ff2344000824f058209941339747063e0004b8b839b2b2a119c17a9747059a2744261839b1dd2033c72a849f14e601fa1ebd1210caa447a1ddc001021e42ecaf3922a870b007c53e4375a972058a1a7c001058e5c5c2de82f511a250544f9431f80363bd44af8a3485df3c4423342e385ce08b20f8c2e3278d01b62418160805b0bd400d846117ea00b431f94bf097e1a047e082190422012c0f8402d85ea2a245fa846505d6080417989f500da0d3c02697b9058e0b04a2e8907063e161c01682ee869f265417a8bf504020bcc23289f500da0d3c0558f0b05860c7c177434f85ea119417582f300da0b24153847702c639f454a86c3069e088215ecea3288101b615e82f500da400404182eb01562a241b294772a5e0b242c7830b057d0af61ba82f508ca118451289f50c7a2fd479a817521260af41b2890506450dd62328a25058253e4163804d05ea022c4fa839703fa215480088d1132a5c14a5f8838857b006c9d494f903720b0c16082bd07d207e42d192ff0b81010e7928043068e193479285cf20ba3bfa1afc7070d2904960f481e3024907ce0f989db0b0502d69a780b50f8615fc36d40bd870a02f4017434f9cc620544088a190fc62d0c4a38e048687321c64b432b962a2c3c29b8b0c863b33fc688416182c200141a38331238d0bbe33894910b250bb6a7b807082cf009c00b8166816b1c1c05a4289851242620fac70703e905567108e1319da388c3ad815485cb01d48ef42d58e8a00ba162c5910bb258ca13bc71b09e60bea0b8c26502e109c679a979684b3141cbb9897f0a7230aa121c16302ba00aa11ec9b3005240ea119c5b304c508b61bf84270852285a10ed2a500524a82105d29f09e600120fbc04704c506cebab8e94834f06bcb484195832a07dc1a49062832b0d1c1a5908a82f30b9c213841c80b3016448d4167856e19e20b2c01f002e182a0a8c4f700090476607808916d102e616580b8816b16cc4c140918112066203bcb5116122264142815d07760012022c045228500a6014809109e23a12014c01b005216442cb82d50739016614283c316a100a601485bb0d4e13c4048849508ca01dc1aa8059055a08a4040c6190cba089c1c685fe80b313c4048849f00ee1ff42dd80290d4e0d54192801b0b46166c2ea85d909e2024424f8495016e13d423280b5132a3fac483808100b200147eb81dd113211e42f38b8106f6022408440818ac606ccbb0870b1d4e193a03bc0290b761a9c2788091093e13d403b82c706c901de01485bb0d4e117c2788091092a006c04093910b46157408e80b50d8616ec2e19391001e0e6c19284f509e2119404886850bca1da403b8da91642403c3d6867303da193cb0481a703ba131463f411d8ec60f1c2ff40818b76024405a84f1093e12542fc85d90ba6139c22f858f010204741e3839b0bca136c13b85010da217c40d4816505ce05420b2c3c7016a0a145a888991c3e0fe43f58b1705ce2bd45958919165105460cc80fd20522b341ba84c902ce330a08ec01b07a2087410f850c8103546c35683e48053024423284f509e2127c3518e871fd6265437b80c5092a02dc23484e7016a006c2dd86850bca41449c89687282a17540b2841f1002) (ReplayFast.packedGroup 6 0x2f2052c00101490cae000832a868700041a146258036263a0bcc00102f10476000811c80ef000403b45458002151202cc00100b101ce0008072837f00040df430580020c12035c01b00d5042600081088a5b006c296459b8036166a2b8c01b0ae10dee000837a84bf000412f433780360cda311c01b1f1902b600d80ac8117000404543cd80020f3213ac01b04e9070e00081c2813f000404f462180361b7a30fc01b137d187600087d88c1f0004307430380020c0a30dc00111791436000850c8c33006c79c40cf8036033a30bc0011e4d157e000855e8a1f000428745ff80021b0a2fbc00110dd17c6000900e8bbf000450841eb800207aa2eec0011665174e00089668b9f006c64145cd8036286a2e4c01b110917160008fd88b83000462145bb800225a212dc00104b513be00084ee8b6b006c7e045b38036248a2d8c0011ad10a1600082848b5b006c4d745a9800224c22d2c0011e190e8600083a08b47006c72a45998002380a2c8c00112a9163600088fc84430004110458980022d4a2c2c0011519160e0008b208aef006c2e245758002387a2b9c01b191d15b6000896a8acf0004584455d800235aa2acc0011131151e0008bf48a87006c603453f800231c2299c001152914c600d89e88a3700044e04439800210e228cc0011385140e000891a8a030004a3c44fd8002400226ec01b09b913de00d890e89db000444044eb800255f226cc001208512e600d88fe896b00045a744b1800257b2255c00129e1129e0008b5081d70004075410d8002043217bc00105ed091600082448937000455d449180022c52247c001160912260008b0a89070004587447b80022aaa018c01b006111c60008ada88c70004571445580022caa228c0011651112e0008b2e886f0004592443580022aba210c01b0b4510760008afc88230004561440780022bca1f3c00115ed0f960008afe87c7000457c43dd80022afa1edc00116cd0eee0008b568727000458d439180022d621c5c00116c90dde0008b3a869f00045a0434d80022c62196c001168d0c7e0008b4a86270004588430980022c7217ac00116850bc60008afa85d3000455442ab80022c0a12cc0011571094e0008aac84a3000455e424f80022dba11fc001159108f60008ad4846b0004552421580022b5a0ebc00115a507160008b1e82d700045b5415580022db20a5c0011601051e0008b4882770004558412b80022cd2093c001167104860008b3c822b0004567411380022b62080c001164503860008b3081bf00045b440dd80022d6a06dc001167d03560008b4c81a700045b140cd80022d7a03ac001161901c60008ab680c72d14000c00101ba01d2000c07501c2018c17883d300ea0f441cd82e901aa00042f080af038a13640aa400180ea006c03182f107a6033401480db01a627a4090814b11e20bd41e8839b00025b1407a84472d76312c31c811300e10356066807501a6036c031801b05e227a41e980290242052c16183d12ed20dda066c0750036018c17883d107a6038406d80d3058627a410a85e3015d031e4c08b2680eb018c178824d00ea0f4a03fc2591a1625fc684407185ea3d52031c2f100c60374070807f047a164a031c23d00fe018c3388593140208fc27993e680c701fc1d980d500020ba403f80df00c63ba47d3846680c7127c03880c7000201fc11e84f3000a0334236806309e216341ea834b1d2e045496040cd800251bc9e7801708da27c41f5407185d201fc080812b093e0ecc066807101aa093c1c8807f000203542798005018e08f417a84f1021e018c2c6813b06963a5c71c83bb022b42f469f925e821f16f42fe40d5818e0b22066c07f0002031c1d9849f0256040417482f5021e03541288ee90e520e44233805701ee13c4a0a81150b7a00144d984850246413499b882902ba1e440669123069a43a2091d1d3069a4a9206ac0c7000251bc03f823d028e1cd41f5846c818f0ba403f823d0582031c1d98127025600040878a6f093e048cb4e847109e613c43188a8b13ee0c4c53680d5082a356c6a88d530d5e1582091cfb708be048a093c9cf018f0004129946f2e2e01fc11e8593047e0f7477085311cad01fe09380c702d6037403f823d02a905ae063812700fe08f40b5815585ea5d94b5d8c4b046a124421288151176310431c81550bda59fc720416b800251bcb8b816a824f01fc192800101c2075c24f82ab08ce3ba4031c0630002043c27984e509e2001471c870106120c7c0938607001a297488f42ab81c2075c17480c700fe0c9417a82ab00c651d400f82ad14f90aae070823d00fe29bc1338029093e075c000832505ea043c3b285fd0a0213cc27283d5000a1c04184831f0556363c82b431fa2421d9c9594309885a1d9c92c42ab9a7e095630391230aee445a0ebc2c100e9031e03f823d05ea1d94063800101c204041928499093e13cc27883690c2209541c8811508ce3c1472a84b103ad045617a810f0bfa16942de82ab0612184c08a92a2855746ec17e9254822b0284309811523a5018e000810f00c60cb2063c23d00fe04ac063800105d20bd4087802b13fa3104155846719463ba41608eb51d2e0c7c751861303be076427884f522c90aae080801b07220bd42fe85bd00e9031e11e812b018e27f400082c705d2328a063c12b05ea117c23896d50c2a))) (q (ReplayFast.packedGroup 6 0x5d1c09a85e50082058c070805109b2097c110808928421d7440a88bb2cfe0bd2021c0510085029e27a8a848087029c3ba8042814f09cc053848b02ca029c1758a750451029e3ba962105e602bc10086710012152a04ec245030d020e01482eb045217649f6891f044e0e34053836880870b24004c00908ca00240fa802d00a2012403e8165002202ac075806f058e0bcc16181290106010c00284f307b213d41928a6505fa477480e91de8087002403e80830c9a0af402188291046124c3e39343013a38cc39891de83eb0b3c004410587061482004c00903d204120a8c41b078e1062004c46700a23c4416182f300120b1c51289f509b2237c08284d92e8619341e883d3185e0c9405781af008a0542004c2ef001105463038fcb134e5cca004c2f3020a0f441e9846700a2041451289f500120d5427384f10732125410b818f016e14bc8154105820a04d61778228820b04d417982c705d600a411480a7020a0eca09ac13509e601041148f11058e19340a881f513662994315889b113a209c3e388cf254a4f0c8e941f589ea04d20a8c0410c9a4a8c8ef92ab116608949608029257904d616182c704523c4409a802908cd04d6022864d151628bc09a91e123a607d48dd41358c9a0bf405a92a4825316144e884c50251048e6fd8e3b024102ee1f39637069d01ce05d8072813b476c515971e81070104232803f8082027409191d302a202ac1d492a32542195488b803f010600ac0ef81d90415020e88b8551039204d4003929b24aa1dd47db84bf01063d9a0a8d2a1254619548e983a9244602647f884091116445c9a182c30bea4952091d1d307524a8c0a880990156445c24f84990246495416b959d09e60f5400281d905fe1c1c27892a48247474c01f92a10caa269c041800509e2048a0a8d2a12546474c1d48409222e195416192550bea181c1f688972b560b2c44492991fe21784911409d80820b0492a92a30c0e0b1c88b80a102a2027432a92a128aa00a49528b7726ba49d444d83570f1e405c00241518b5e169c10e409d8582495430380a1269a225444d93130f1e0accaa9901707aa49d456f8004808342c485d8041013a13cc1f440418082054483e43e987d2010416383e9a0fa42c44e6800480830b0484d90572162010427d4151a16205441f48029116642f21f4c6552171054682b90b107d241f42188731269642dc85e82fd068e0542218d0b10be6226a1f4d0b100820b041c7909a875f0b0490543a7853248ca070c0e11bb6262c02885c486db0db46ab848f099235521b6cd55091e01442628d4e86a33dcc1f2417181c605c219bc24d12750bb61d7835084f70c94289421b8b2e15c2104c4cf01a9071e1b680e08313161c296416d8fd611420afcf5f06f5056613d82f6828311e42e64133a6060bb2082d74127d900be22e802e81cb53dc28140c9882a03c40e3405f906e46ea028c05103d20322028c2090c7e04140118051073600240e583d30206093427383550d3a1a9423384570842121c5c7805f01ca5424071862481cb10845c78431015d017e10485ff0c7e197c3a48a25209e0414011864d03f201540b1802b0b92255c02f4051841217fc31f865f0e92289482781050c9a014427384f101ca00140a0816300be0e9c0ac80890266057c01681dd0055057e2338d6d0452415c85d90b105963edc10d909a826718fc0118132828318fc011849f0267004419b40e5841218fc32f83b32e8e1a74352849f171e125421085a30b422a8a028c2090c7e28944fa904f02be05b4072805111a20eccb5785aa80a3057c0a0816d01ca18fc51286d5041217fc32f8749209e0414011805102660cdc03e8049093211a419c837928e62f745bd8be502762f7c76a818886f337cc6f68c691bd63b542b743398f4a1e9c43088750ade37f46fa8c6a80a3039429a8b8100fe0dec27c849f092a022427184dd00a2121485e8661216239bc4a741338c7e197c3a482090bfe109440a87a7020a00140af8e39094219340c284cb1082212c421884d0f46208421e929f254a139494e81330cca137c19b807d009a51cc8e981231f3905b631f865f0e92082482797470bfe19340b1805f0a6a0e9c1bc855f067205b40168e2c86f3205440c88790122385c7098e1919d20de4044802b005a3a2a048c7a714320244a3943a7863e0bd40708a191625017e1d38e2314aa376c5288e131c4a017c30d43a7830a15bc6ef8dd704b7286443a416d82c6377c1b68fdb1bad057e31f80230c160cda0a0c547066d041631f802304b61cac3af8763020a13cc0af843b0282050c0b6816f07d211b2082c25b0ec6041431f80230b5a0e9c3af8592820b096c3b183a70e560414239956d015d0e9e0ba825b0ec60f4c01683378c7e008c11482eb0e51096e31f80a70cbd07a60148008814f00a400480a683c70bf41318ebd1465029e2fc84650452096c0538337009e07a40f184170a46142219bc465045209ac06482f30bca17fc0e1425b85e65a74232822904d603242f283370387054c279849f02c614cc26c82210386096c3ab80890e4d0cde179824509d2119411485fb0bf20bac279828128ea063c07b84eb2b2a12542cd8337010210c41d342e1a11222cc86240ad878e0b9c13f4047947602b2022c511008e0112144c32f22d9006e00d82888003000417040bd8002) (q (ReplayFast.packedGroup 6 0x240ac40e580120392087c009021d02f600480bc814b002405242e580120b9200dc00900350006004800080ef002403b44538012151202cc00900b106fe00481be81fb002407e405d80120172228c0090af1104e004841284130024104444f8012136a21dc009089d027e004809e8863002430e44258012183a211c0090bcd106e004864a881f002430b4409801217721f6c0090b890fa60048d72879b00247af43c5801217021d9c0090bb50a160048284875300246a443a3801217421cec0090c8d047e004811e873300242ba4391801215b21c5c0090acd0b3600482cc870b00242ac437980120e721bbc0090a7d0d3e004860c855b0024156434380125d8a19ec0091b550ce6004968086630024aea432d801212d218ec00909550c6600484a686270024a0a430380124f6217fc0090bf90bde00482f685e700243b242ef8012126a175c00918890b3e0048454856700245e842818012373a13fc0091a3509ce0048ba684e3002460842618012325212dc009181508f60048d34845f00241c8422980120e2a113c00906ed089600483128443002411e421d801231b2105c009176907f60048d7083eb00246ff41f1801235e20f6c0091bf107a60048bfe83bb00245e141cf80122e120e5c0091a7505ae004816a82ab00240aa414b8012052a0a3c009028d070e0048d9883830024725419d801237220ccc0091a6d061e0048c0482a3002472c413580123682099c00917c104a60048dee824b002464641238012327208dc0091935040e0048d3081e7002471040ef8012304a075c0091c0103360048e4c818f002471440bf8012396a05bc0091cbd02c600480cc80df00246bb406d80123872023c69f0ec2011a028c009023500e601c80c680070b1c0018019009e039c028806d2f2e1a8c0588761063201ba058d6ef05f60b1c38a86e9283e0544ba0806f858600247a582f680db0144001804f00320b1c1e9876100da01bcb779363205a1062037c00900da000c07382c70092013c071805107a61d8400c86f7005213c451d88010832058c0158b070c1e0b0c03783f501123332036c0090006039c2d8405180120b1c001804f01ce038c00c979300a210ac161820d27d201b42d84091805203ca028d79307660014121802d801216c2001c02d09e20024001802d0aae154c163827b0b62000c1638270800700b4279802d0aae154c16182c7000613c40048051005a154c16393630b61014635182fa800703ac05980b109d60e8c18284ef00060e04351802f07a25bbc3b08452805b0024016871b294e5e5c34f802900a20f4c1e782e70ec2200421386210122011c05b8457079902de004861901b2115c2b6409187a60b9c0148a4080df0114198906d20c641cc0f8906680a3002401682010e3600a4bcb82c3058e014400f8027016602dc06c876f0746516425681612cae22a42ae4051858e00b4bcb871b00520804161805109ea1bdc03783b301070b9c520406f808a0104002806f068e46ec8e991df0c0e4d02037cfd703ba0c0a028c71b0d0a5e5ca5381b3120e394402884f502c10146004855c805b01444908029002202ac03780690059014602887610106155c48694a7212204944a595091d8a090434c80ab0a4e0f3a028c2c300a2155c041c4eb0c15014600482f7147602ac0b386790a1a03ac10894a8805b002449085530d3e28ec02387610a190026004802d29720bcc0284081864a1a9a028c02d00a204a40048a6f017e127c29a81332d3a02040e5808302ca39843a480910686048c2078185084a30341ed8e371c8e060c2b24091805a01440948009093e072c04084f3000a020c03e803f057a20844218a6f02ca39843a4864d01de024426840ef805a002424f8535093211a4099969d010201440c2979106f2096c1e24091805a02040048a6f093e072c04181651cc21d2403e8051025214d424c846902665a740818e6301de205460780911c91040eb4e8bdf06f20ce4a3940ef810204cc731881507fe2e0c0488c8a817f00b4004849f0a6a04cc02881290b520c741308c2507fe337a041c13501030bcc0f482eb005a002424c8051030e04cc122849f2d3a17ec2f28465045209ac08181cf0e5203bc0e184f109ca0dc405f801513c200143808083010209a44d9809b0a75061e0288128826700b4004967a817702ecba14103805a0024140827f0266163c1c240f389e222a205dc70700873c6c61c81c0805b0bcc05d802b02c6061c016839b00860384079825f00a2061426c853501122894a3885d303fa0f4a079c02d07a603cc07080bb0056061c51281fd2d1e38f40c381fd005a040c0708163073600240f68185084614d40a9833c81e70f4401640bb85e606740b1802d0736002412680e105d603cc05d82a7059103ce0ce80e1005a0f4c2508187044207f407983ff01a903ce0ce80f301c200b40b1839b0eae293c0ec8422817712840cc831f01764e7c117419981120664652822f273e251a0cec19d00a20bac696419d82c60bcc0708415005a0e6c028834f1c1a339c078822f033a060c702418783d200b6179974702c6061c016969d00fa03840fa832d08ea0bd20fad74702c6061c016969d00fa038402881f52842131440a93511c0907d6ba38163030e00b4b4e80090086016c02884d901c2103c7048e13030615947318220830f) (ReplayFast.packedGroup 6 0x13cc0b996e52932271cb6e8386837306dc10181bb002200b40ea82f704823b1427a872b25ea119c1bc8669037253e416196e483ab06dc10181bb29ee26541c841bb83760b9c27484f309ea004401692f5201209ec0a1804f0592127c0b6895d03de14ac1cf41bb89ea00b417b827b009e16520dbd3dd03370044233416d808229940b6418f84be058a0c6d1170a2a44820b2c2c105ae4252099c4971de104ae27693c8825308542648c96824f0464044911f224219541f4412189823c5208fc3d302ca3bac19b40c3999e2f3c044858c813b036c1a2802d02ea0e6c36388d101d60bcc17b809d072e09bc39e805708620ae403886a514d5027617b817501d60b7416b815901860e3417d809d058e029a061c2792b2a0e5418686230886099401884f70186099c22d842081f3003c01640eb831a063c3118b78804b009418940db81b607b41f68121043a03e4200805d01d503e606d81f503da0fb4113823b0812066c01681270266022411586ff0252047c07c412781b60b32090c0db03da26541f640db824e132409083ed132a08fc200805d01b504860db819b024e132409085ed07da00b40348fff0dfe1664b3086af025506de09384c90b09049e0938dfb03362f7caf18dec8337066c66f419f899203f20cdc0fd0992118a0b2c44305ed0256214809482c30044264892100d2090c17a9605063d04f609e902c81a7390c06995e31a1504ee0258d5f1fcd04d60089096820f15f404c40cb86ce4bd401640c98b5a00b2055c03f0a3201a204ec36502c200b204cc2fb0059025e01688dd037501ce2598072811725e41f5407195160dbc016406f8d1200b2034c16300de04ec034823500e20fec016407180de01c437f83dc80e304ec03483ff046901be045821307ba096403483a105de022c17382e90c6a10540378071046a0944200802d0d12094c3588560811710d404583dd00d20fe411a408b80d208d437f83f5005901be037828480fb1bfc016406f8456058a034c99502c5015e0838623121500b602b806913ee1d541c5802d044a08ec115899500de0bac0fe81ad127e21d443e885b041608940c185050192111ca7b827e80eb1b9c2a493c880d3015c0f8405f8022010202bc9f700ae00b41c5822b00ea120c02f8539132a0f1202fc02d00be154c37b805709121abc1c5822b00ea120c3a980690caa01f443a88bb0d8a1a14490407d805a067ca0d83c501fe0db2034c6af07161284968801108ba43440c18237007615bc21f8875103e209442d88bb1056227c28282a92be6032c362405f80ae1224357802d071608ac03a848309220cac36b806900be01f431886350046101ca7b84bd088e11a423e851709ae022c1e28a4715a1022e0e4855503ca24a48ce407d805a0e2c115832b092201d4241807d0aaa40e42b0823708b901f62488483078a08c42b0841500fa164202fc057005a0e2c115807509221b5c19584890d5e120c383805e80fb0b9c203406980ae00b41c5822b00ea124436b832b09121abc24180690e0e00b41c5822b00ae0cac24884890d5e01d424192d11ff200442aa84f308ba0e8486291890ac2066c32985f680d3017c96884f125b1017e3a986550ca21b140fd88c103fe1a3202ec0032971015e2648d6f08ba1324af18cb480a727dc1fa8db6809b0774264825280973f9c1e18696809304d41d58270807f09441d581c4802301f4232846100960ce410c85470022127c2798049009a0b04294808b0c16015c034805305ee017c25f872f0e6e10344ca94b909e24e4c71c805d041a0fac04b831b073e15f401f800513ee02742f683a8812f128419282670972198404b8099007e0af40ea881f10560274462870725550276006911e8133133404c870725aa003489a409985222a7c3839234812f0014266870723122a7c8d0405f8096004424f804908c20134160852900a60bdc02f858704d20ce4279846509e2017404b80590009025e71c832500fa016401f82bd104a208c44f9343001a1ed4890405f8022012c0b28a7c80a7182c034816529ee0b9c32181b713c20272024c3390432012c008849f09e601240028f3509e22374545845c80930864232903b0096004424f84f3067201f479a84f11516117446e803f05fa003487440118432151c19c804b08c2119402482c701d202ac008809700d2017c02985cf2e32124c51d8a2b06f6108c1e6870b0409017e19c821908ca0b1c0558097013240ec161804b01d2000c21e8059070a0e64411805f08024d0c9a682fd00cd0ce6019821981fa042402541d19cea47b2025c16306ee012c1e1831c80970f0402584f509e61c6c532820880970e4426a846106720f041bb804b064a01f4232803f05fa3a8c17b841f02ca0014a20881f1052208c426880d2686074416084fd04ce01a446680230ae6123439e872f0c2a1984224846b2062141c42c92b3256212a492c41d1859243a40e881d907aa100a025c2f70722058c01683b707b2012c0028475048612ec10c87ca87b30bdc2a385b500a61cbc23a8ec507b111d617b8005091a090a19cc339078300cc1bb4339863a0e4403e8339002213ac7b180228673058c07085ff06720f0451b81be88e7139c312446d811208a222ecbb308f6132410542b98572190a22ac2cb05ed05b60b180d5011233ca004c00902d9057e004815e82b3)))) (q (q (ReplayFast.packedGroup 6 0x10540cd81ab03ce1e4c0b480c50109001e0038063006600440348163050a1d540cd8109132a08ac0e781870a7224fc0d6887310fa1ebc40d872101b6021406282c703c202440a980708067001c0348163009a03c4142806305ee265402e822b039e03bc0f481870802062c01683c703b9001e0318109078600dc003805f0022021c14980330bca119c2f08a2324560e3c1d74033821200442f28ca2800f042401b85e50066290408480370bca018c003803305ee119c01e82c7001e00b4005806d044215a416783f71ed20552036c40107ea055409e82ce807b111c01985e5009a5d0c01e8fc7045d00f62f2829905265ccc314894d0c02181407d9451107e12ba003c04d00c600dc08480890786017c17b80d3030203c42f58755033601b4bc88a0310ea21c443b87a70fc61e540d288d305a605a40be817f04920a9c05080c5007a076416488e3000e004a036c53500ea01b40e18a3b019a167406340d38c621c9408483c30112017c0c08755033601b4bc88a0310ea21dc3d388bb0f2a0694a398169018a06fc069802d078e0cc2069c15d2ba22654a5c812280db14d403a81c3019a00ac29e8539018e01b4a538a1e819b14d412081a906061d8408c4075932a0334069853d00ea08ac1cc40d384560e12066c05d069d00de08483c300c61d5402682f70162599c01b87252cc21b3429a88c10f561e5c470816902a603140ed81f9024902c603180cd028e034c0aa85370a7a02c42a7822081a7051c07f812b0441033608483c300c65984357822e806f04241e1804d0336022407880372f2221d443888770fa21f8c3ca80cc806f018c08480890786017c026803301121d54b3380f1078600dc36588c1116e230c3cb87e30fae03360b482d3054a03141538257059100de29a86850e360334869803705c1033638280cc80c7013420a819b021218d403184c900d2246417b83c3099217b43aa80d301aa0e64104946501ba1abca42966102a614d4496815e81ab0f0c26485ed02ae0354bc88875117615ac345802d0d120e4a06ac5350a7a06fc0a2811481a7200481685350d0a5e445dd856a80c70bdc0a584c9009a18d43aa80d3212213fc37f802b00c604042f782f481a7042426480690786013431a85ed082a034c17a815701a9034e264804d0c6a1d5420a81a10732112c11580dd01a61abc3708286834313240268635082a055c21b899507f204520abc7550d5e228c14386fd2cc1052e01684c900d204241e185ed009a18d43aa84150336052c35794852cfe228c143966102ba055c46086fd10ba544c285866d109e13820a5c4c900d204240cd814b2f2221d445d856b0d0a0bd4490851a829714d419681bf0456265424f800302bd0516120949c823324342ab8003028a1a7c13e8620822f0b9c02640fd878e00b2042c011022e010408c912102960c940c680fd010a445c17e838f03450636020811922420684014911722460bf401d870721d24d04303842c8297010408c9121005a10040a581a10052445c0c691230c0e22cc0d1c42d21d1052e07e808906ea03ba08bc2e7009a052c08b810981fa04241bb411782761a2402c81cb02a2045c18e8dcb07f21bfc102411782a21a241e18163179e2ff411586af03561d4c0e48c030dc2045c37f8499101e303c5c081a282a305441e1825a839704ec34484c903960f0c159816309920fe437f80ee839704ec344831d05020fe437f80b6829700b404b814b077209c42648c0c827703dc264813a8343010408c83d6833f29f41c841998d4600b2095c5350a7204aa0c4c4c900d1052e07e806909922e6a026c04d0311040e0058004809b013469c8103009a13240e54103855601360268351009a052c0268199020606842f680690786130c1f1899504560dec0ea4199809a040c0d085ed05ee03fc0cf819900d20f0c26183e329de107429c81d5acc21abc1784199809a052e26481a0809b052c0268ba507ca578c699404d829613240cd814b0ea617b403483c3265e0bc2025c04b07860eb4026414b84e6052c2f2801103a9052e0cc87550296599c11e41d584e606640a5823d0682119a0dcc00b00e106de8a59159051641c20d8ca3905360a3c92541a182960224139419f882202245b9419b847608dc034410387ce040c2648d2e831332a40cf847082f3000c10341739b7e1f9a0b3c5d509a60b120a0c16705ed04fe385870724060bf496940f781fa012602483c3075a0772070c04101c20a4c95f92bd24ee2ddc92d40e1a456485c9058b772459028e75a844d0142028c92b4035806a26cc2c580e120fe429ca2690be81c30bf4845905306be422203fd60723de0a54952400b89e6038407b80e100fe00b427a8141058e013c2d280d9092a00c4005827b027e0c141da84b302f20f4a0a0c71b093e00ac200820881c353040a98163028208e42ff80e108ee0e8c40a87a70342060c0df4141a98201fc22c839080ff00b40db8011040606e427a817309e61dbc27483d306ba0f3c22782e70282085c10f838107120ed403f82c92a36062415f4141837205cc1e984e909e613d41018011036e00b40cd82ad028201fc0a181b103a901fe25b849d00fe2e04044837a828303dc3b7951b0a4a013c0058179028216920eac1a7059105ce0dc817303770b9c1e9417383720bdc2148241036e06bc1648011079e) (q (ReplayFast.packedGroup 6 0x7e429a818502f200b4227800f2e860bec05d80430706041408e80610a3e0192013c01f005a003c031974305ee17fc16580db07360e8c40a87d1005e0b0c46f903b2e66092c303842f004e0114987803b09d20d4c1b087e1210e0a742c585cb0f71009e00f802d001e018cba1802f0586237cb9982f70596088c4f3806d05860f4418580270ce900be1e882f7060a00b400782c9056a0b6402886a30e3613cc34d808f005d018e04882f7005a003c22180e301ae06bc1e88063023e14c41bf847281230bdc016800f08860b740318439016616b417b802d001e110c001833707a205641bf802d001e02940488050811f0bec38d977f0a9a02ba043c25b0bda303203fc01f240a1c1c90340738b060cf426380f502e501b6001805080cb007c83194352105014600f85f1073a421a013c0e701b214c41e8808f00c6178a010c0f30bda388a00fc1090042007c04b8325010d007e01382570042007c01480ca804f042401680a1004301440848021004e0b0c0324027805a004412b82c900fe00a499889b304c61f0c44f82fd004d0086028802d0042007c12b80a5059201b401485d90c5e026c17d86d90b8e0b9c12284170a0101b612b8051005a0294164801f002201b40d7817129220bec351807301ae06bc00f80630a6211ca036c25700a200b405282c90042007c275806d015a0f440ac80af01231a942e1406580fe00a400f801104ae0bf4032408585ee1924042407385ce109c21483c7018101b601084eb058600b400f82fb009e14042dc800301660bf46f2839d05ce0a0a013c0a5003e004412b8f51004e128c7904063ae9e0bda028c109064a002c00f936500a200a414c8b888043007c12b80210736024407482c3003e0424039832505fa018c2f2802900da09ac012809b05ce036c20983d12d3a09e4393808f0be1026e1b982f680db007c008825700cb03440138f5116ee3c82031c073064a0bf4084809101ce03a406c82c300da018c17382dd07a20dc413c8031048a095c81d82fd003e00440328149008a078c14c927f25aa498c18392ca80c70424039832505fa018c0364091803e095c0488021819600a40104087810e00b2048c073064a0bf40088257059202949988109004e01b411980290f861f04790889f025d01ce016801f04ae01cc014809080e701cc01640878016021a04bc011052e0a6402040738016007c0398b891efa0142048c00b26c5021e00f8257013600a40434051803e00441a3832f20d100e61de83bf1e89007e04b809104ae007c0288038803f02d404b801f005a06ec0088257069206ca05ac091003e117c0724097812200a404b832506a6042400f845f29ee02d41738336816b004412b82fd1e42009c383839112420e6204bc0910052095c1b784f3003e117ca7b80590e3629941cc40918042025c00f82e7021200b400f801104ae0f241bf834718fa02440a184a5034e1602048c01104ae024204bc0210212025c00f82e707a1025e010832506fe01fe17e806c804302dc03f401f8042002c00f406d80da0a2c1d3406d80223d3a00fc021005a007c0148496803f007c17b822d004200b40088257068e01b4b8f8091836e0a6452c406d80da0422013c011004d008600f832506aa0d4c17b841f078e08b4084809108be0de40088257136607dc3e093430f86202444f87bd10560bf4790802107aa10143838027a18a0a2c91a402185ee08b421383230a82009c010810d09421ed4b6540918022095c4d981f70f86202444f80452e8602ec021840507aa053c17e80b50d225cbc76e401f803e01fe00580cc803f007c0ba80c6807300a40dc401f818a002c192801f016e4fb406a401f85ee0314192835b0d12007c05b82c30212000c17e809728ea13ac12b80110212025c189807f136613cc048804114ca00e495140918212004414a8059218a4304115870708460dec0af8204803f0bdc12b82c901220ab4292801f2016035608482fd012d024612b89b300224cc413187c5104e0424a868090807300e492a40d3885628b4b7340c584ae01c406280cd805a0cec1a38004818f095c03880c5805202de08480a1a102024204bc01104ae28a49d88eda8123004412b8120810f095c1948334810b036c2c1833d098e05ca039c347051101b612b8608809707140038308807f03dc0258d5f099200fa009c109006e0bdc003849f099201b4135809100e617a432a8293051a021400882c10026428c309905e810b19542f281092e8643cc0e8850f194204da039c00705ee00dc24f84c900da024424c80852b3a021c0394091878e07aa043c029205a07ac1e3802d11d616ea042c00705ee00dc24f84c909320b24007802d00ea00a47bb85bd05fe0c6470894df02c216ea03ac00f00e700b40088467001601cc1d9809509e20cca036c49f0a6a0e6c01b87590336042403680850592095c14f80750fa9021624f85350336013401b86350eb20212036c1090336013401b84c90c6a1d642f285e90caa01b4042c2a705a21fa403ac8790add01b6164801300c643fc309921480c70044520405d831200da01ec21f0ae500de17b80370736001c026819b021205ac13881c1011251cc3d487a70f2a21d40b4831d018a52e403a89d5016d00de003804d021205ac13881c10112060c02f809701ee1a24140803302363ffc18e403381e2) (ReplayFast.packedGroup 6 0x34a01bc109006e010a035c109006e0542006c00f021a019c07380410266004403880b701ae04140a480c1019e01ac03a84e3001a119c2d1805880eb120423f854280d7003c03380c10292041403880d7016e033c008810900ea1474006813503621c1c104400d801e043403380e500820034035407582123a5c0b6802b03be3992006ce39001e0424038810500be0014043800d085a0954890400d8ece003494e406b806e02fc0ce83f904c1019e00f800f00e2035c086804102061d8403e902d0e2a01ac371806700ea042a081c00f0022042408280c11d2e044c71c81028227042409a85630e0e06c2081c005001a3ad2060c0410022023e7f18466810f02246e884c9010d01260848049006e010c02f4041822e007a016c1d70802037a013c6eb2cc20c2200fc02d013a003c016820100be009c00f82c7001607e429a810901b606141fe811c803f003c008802700be00b4059801f0016030c0228e71132a0ff40e3402d804e008401682c70022009c0078041001e040c08480db04860fec1fe94b9024e044a016c011004e003c08480db08aa00840ac83ef008202cc06083fb07fa02bc2d38607055e4c4c44a86270bda08540448b86804f009c016401585960c9400a4065864a023a031c2cb00c901361928062805f0134017802c81370b2c04d802c806f0b2c01b415982ca0132025c2cb009502c616580b0812b0c9404a4157864a059a005c3250015040e192810280270b2c009405d85960172003c2cb000d015e016805700990556221804c80cf0b2c1d8401b803600b200fc01f00cd053e13b802c80ef0c9403b414b864a114a0a4c6110059051616582b082230b2c088414385960f2a09ed559005904de00f8a1282670b2c187802c82630b2c20d412f9f3200b2095c01f0de9049600f8a80824726a40164121859628fa08dc2cb1f250466192839e822b0c949ee410d86d200b2082cbd50059040616586b281ff0c94808401d805a0b2c00e40fb84de00b207bc325083103ce192866881e353dc02640ef864a4cea073c30d00590396185802c81c70c4401640dd86b200b206cc3570059035e133802c81ab05bc01640d186a600b2066c01f236d031e00f91ac818b007c8d840c3803e474a060c01f23b902f600f907881770adc02640b784ca00b205ac177005902ce00f91de815f007c8dd40ad803e0a7a053c01f20f5029600f91b48143007c8454097803e4782048c01f2111023600f920080ff007c904406d856a0132029c3250641009e008810905ee036c007816500a602740134053801e0bdc084816501b6010402982c700da0804233807f0d06042408e83f3018501fe13282f7086606f4a7c93030e6e103a036c00f02120bdc0b2805304ca0b1c03684f306c6299424f871b041101b60208109064a00140368eb51d2e01e6751800c80db119c0848fe100f215dc15d85f080a7007c8dd91df00ce181c3148f14808711b412d402783e623441de83bf07e23d14bb48bd280430d1406d4015aa664ecc9e996b7002a03ac10d400f8022014c00783250016009c01082c703f215a40e482072d160b9c021805b07ee4d1c0038e2a80b736cc2648100808700dc0ce83f7017d008602d800f064a002c0138053004201fc0214021801e0c940058063160e042407482e7084a0084264803680b7003c0138053064a002c053936300c6010a029c053001e0c94005806d00b601fe2788109003e0b1c02297432e66584c9a086070141016e16383250016010a029c091004e10a4007806d00a616fc27882e70582016c0238621093e01d622b839080b716fc19286a727ae0192029c00f064a02440138429084e0f3c084800b00da01fc1c082e7058201d4a5c87150b3e40b437283e104ba016c1fa8053000e36ca03ac109064a002c0328317062a5884a6d855b0932004c04680748123003c192800b00da025c27880910211025e0078325001601b4021c0430211023e16a846e811b02342f68fa0811b02fc20082608107303c2008b8280ff0ccc1d2808d0696406c14990688087007c099819500860a4c1a5913a80db020c01340659932001c6304063845a0b7416f8094804f180c007c011004e018c0e4802d0212107c007806d09e60194278801f008a5ccc05d804308160dac40540658022009c03684f3005a13c4032406d803e00440138063039200b4084841f001e01b4ba196130816202c413807f035e40ecb998045088901fe00f88e508825cca036c011004e018c016807f035e01940ad83c70852109c17386a30181019617182fa80c7007c0168011004e04241e3800f00c613cc022846726065d0cb9993c710464d0c278974301764d9c0364063803e00b4008802702120f1c007808f06aa0d8404b903b008a119c031930300ca5ccc32a838f01430b0c46f4097802200b404783610212003c05e80919e5a127c0154063803e48048f6914d00c6473a047c01f005a00440138109078e003c23393032e86584cba880432e6600ec80e908680ff003c05e403b80762504382857f0a29019600f806523d501b600f914b240e01fc0e94065803e452c8e691ff00c704c41504051803e1ed48db4027804e0422017c30b056a07342f14027805a0bdc031802700a205d40174051858603a43248390805f00b417b8063004e029c00782c905b623941e880db0736))) (q (ReplayFast.packedGroup 5 0x7c044804b04da029406380cd0076031200ac00f01fa000c2138015009e06bc27784eb0962064200ac00d0052003c08b80fd0212109c00184f306f20ab42f282c902360054015401f8122028405e8b77014d007602e8a0b181e029438380cc802b03440a980b9002a04bcb18401582c602e41ea80350112051c1a682ed063d000e006800f06f20ab42138429022e00a400a9363048e0e041c1801d032a000c074831d000e063a001c00d002a003c0149363009a091c08b8429084e0ab41bc838107060074161841726c600340218379000613e40a580f5003e3fac018831500c5007e258855b2c42014a00ec00d059201540328145028616cc1ef813100c1005600e82c3002a003422f800f022e026c014810901fa01144d985e50246000c2498125088a2094411889f2686007c0118089009609b402880a4804702443da80a0803f01746078bc117fa096c0178c0c803b003400a8feb001e045c04d839b0052042404c80fd08521794164849900260404090801d0e2a273c07a802302f618c400f812b0452037c18483db077600be3a68692803f01a40498bc11416053200ac00d06f2005400681b5001e042407e8117073617940b18d97063a06fc09583010d26012a00ac00d001e045c04d839b0052042404c80fd0bca005416184b1064624f4816855b024500560158163026e09b46cb812b0699003e0068465002a15ec0074015801e002c22a801507a200bc00f82c30006021200fc00f001a115400a83d1005e3ddc16480bb01a20f4406d8029016a03242988619145a01ca00ac26b001a036c1cd85e52d3a04241d197850159003e126800d001e0df4014845508be047c30183d10132039c075805700f6188c01880bb0591003e30180db001a115422f80f107220e1403e83ff07310036008800d0016003427a800f003e01040068109212a036442b8015029e044a00ac00d001e0424020909501b20b04070400d8022003c00f800d02120904b0081170392011c033832701fe318c088808f212a0b1c00a87cb1d2e046402492fb0bd2028a033c047003e045c0478066808f007c0068047058e02dc7cf8b79008203d46318390808f003c00f81170212023c84a400d8022003c00f800d0212010484a80670b7e045c16084f100ea1d84023862108ae01da03ac109212a16fc04093d700c5019e084800f212a0b1c74b82c1067e001475a81d906964b04054925e80875894b1085b6801b004400f800f02120034021804110ae037484a4043801e04240068199008242541638e9709e2010c09a85630e163992021c00500f23ad2020c08f0081003600f8041001e0044033800d011e) (q (ReplayFast.packedGroup 4 0x54490968b000a01bc00d80fb043e173c04f83190b12001c1fc8008800b000c006800100e2043c2eb81070212045c02f8037058e02dc00a849f0a6a001417c83430bca2484b458a6f002e38442da80ed0422038c9c98749003a02240cb819300961bac1518dc502510076001818d00d1005e14283190112177c1808026802b017c2f2810902c6097c18e8089016100060088001001a005c08a8014802f00340148001000601c408385bd08760de441d8343003210c441e821f05c900060068001002e007405b834301aa103a00ec00d0052000c00980db0212027446881f3077a0efc09e9408802f00040068029000610ec01280db021211540aa90130072004e0618f31002500060068029000601c4082843b055a0d0c0008141033d0056001800d0052032c06d802106f2115405980c301e60ff4798806d2682181c0574013816604b404b4003801a1194001400f827e01fc384808c8007003c00680290736179408b8429055a0de40018f77058e03e42de883b0686043c228843b002e00642eb8109048e00544f8801304ea087c7b3951701ee40b4041802d0256060c64584011c9100562148015012a03dc0778f67205a156ca6d40158c3e00f41c840038006002c001800f022e003401480fd0212034404d84f30e36007400a849f0586) (ReplayFast.packedGroup 3 0x8800d00520014005800700060004002800d0212002421d80d910ae00fa004c001022e001c0358109000a13cc38d800f001201a41e1824e8013132410240078006004c163800509e61c6c24f816c800b0014001800d06f2000408380710b7a20ec08782c10032055c41e82e5042e083c0454005800a000c0068071087602dc1a18007001203ec2e78058801304ec0558108800f00140018001001a045c035810900e20ab409c816300de006c1e1805b02f603ac18f8e23006604a2002c00300be00040068071021e175c21d80b7058e0d0c1568117006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38809 : (runProg 6 (evenMask 217) (s38809,get4 s38809 0) p38809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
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
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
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
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h38 h40 h84 h86 h88 h94 h98 h100 h106 h108 h118
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38809 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,(R Z6566 u98 98),(R u1 Z4 1)⟩,⟨(R u15 Z730 15),(R Z4448 u107 107),(R Z7288 u118 118),(R u15 Z730 15)⟩,⟨(R u30 Z1519 30),(R (R (R Z5045 u76 76) u107 107) u124 124),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u49 Z2701 49),Z5751,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z147,Z3767,Z6756,Z147⟩,⟨(R Z965 u84 84),(R Z4692 u107 107),(R (R Z7595 u98 98) u118 118),(R Z965 u84 84)⟩,⟨Z1906,Z5167,Z1906,Z1906⟩,⟨(R u113 Z2958 113),Z5960,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4017,Z6931,(R u79 Z335 79)⟩,⟨Z1254,Z4810,Z1254,Z1254⟩,⟨(R Z2211 u44 44),(R (R (R Z5299 u84 84) u107 107) u112 112),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u30 Z3190 30),(R Z6130 u98 98),(R u30 Z3190 30),(R u30 Z3190 30)⟩⟩,⟨⟨(R u15 Z518 15),Z4180,(R Z7116 u118 118),(R u15 Z518 15)⟩,⟨Z1370,(R Z4916 u76 76),Z1370,Z1370⟩,⟨(R u49 Z2520 49),Z5585,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3357,Z6319,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3633,Z6620,(R u65 Z25 65)⟩,⟨(R u79 Z753 79),(R Z4508 u124 124),Z7331,(R u79 Z753 79)⟩,⟨(R u30 Z1618 30),(R (R Z5067 u84 84) u107 107),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨Z2755,(R (R Z5811 u38 38) u112 112),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z200 1),Z3826,Z6790,(R u1 Z200 1)⟩,⟨(R Z993 u24 24),Z4728,(R Z7649 u98 98),(R Z993 u24 24)⟩,⟨Z1977,(R Z5210 u84 84),Z1977,Z1977⟩,⟨Z3009,Z5998,Z3009,Z3009⟩⟩,⟨⟨(R u88 Z382 88),(R Z4052 u76 76),(R Z6980 u118 118),(R u88 Z382 88)⟩,⟨Z1286,Z4838,Z1286,Z1286⟩,⟨Z2328,Z5443,Z2328,Z2328⟩,⟨(R u63 Z3235 63),Z6176,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4220 u38 38) u84 84),(R Z7170 u118 118),(R Z588 u44 44)⟩,⟨Z1397,(R (R Z4936 u76 76) u84 84),Z1397,Z1397⟩,⟨(R u113 Z2539 113),(R Z5650 u124 124),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3418,Z6418,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,(R Z6702 u118 118),(R u1 Z42 1)⟩,⟨(R u79 Z787 79),(R Z4548 u124 124),Z7387,(R u79 Z787 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5110,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2846 127),(R Z5854 u107 107),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3863,(R Z6844 u98 98),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4751 u84 84),(R Z7687 u118 118),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2029,(R Z5242 u84 84),Z2029,Z2029⟩,⟨Z3082,Z6040,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z437 65),(R Z4104 u76 76),Z7041,(R u65 Z437 65)⟩,⟨Z1302,(R Z4868 u38 38),Z1302,Z1302⟩,⟨(R (R Z2370 u38 38) u42 42),Z5520,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3260 127),Z6224,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4318,Z7198,(R u79 Z658 79)⟩,⟨Z1413,(R (R Z4987 u76 76) u112 112),Z1413,Z1413⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z5693 u107 107),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3491,Z6460,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,Z6730,(R u1 Z100 1)⟩,⟨Z888,(R Z4620 u38 38),(R Z7445 u98 98),Z888⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5136 u124 124),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2912,Z5875,Z2912,Z2912⟩⟩,⟨⟨(R u86 Z289 86),(R Z3938 u38 38),(R Z6891 u98 98),(R u86 Z289 86)⟩,⟨Z1167,(R Z4772 u84 84),Z7812,Z1167⟩,⟨(R Z2108 u42 42),(R Z5265 u84 84),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3140 63),Z6092,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4140,(R Z7072 u98 98),(R Z481 u42 42)⟩,⟨Z1330,(R Z4896 u124 124),Z1330,Z1330⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5555 u38 38) u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3294 127),Z6280,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z693,Z4366,Z7237,Z693⟩,⟨Z1492,(R Z5009 u76 76),Z1492,Z1492⟩,⟨(R u113 Z2636 113),(R Z5724 u38 38),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3525,(R Z6537 u98 98),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3602,Z6580,(R u1 Z9 1)⟩,⟨(R u15 Z737 15),Z4466,(R Z7292 u118 118),(R u15 Z737 15)⟩,⟨(R u30 (R Z1525 u22 22) 30),(R Z5050 u76 76),(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨(R u49 Z2712 49),(R (R Z5792 u38 38) u112 112),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z158,Z3794,(R Z6762 u118 118),Z158⟩,⟨Z972,(R Z4704 u124 124),Z7611,Z972⟩,⟨Z1918,Z5171,Z1918,Z1918⟩,⟨Z2976,Z5970,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z344 79),(R Z4028 u107 107),Z6943,(R u79 Z344 79)⟩,⟨Z1260,Z4818,Z1260,Z1260⟩,⟨Z2300,(R (R Z5303 u84 84) u112 112),Z2300,Z2300⟩,⟨(R u30 Z3196 30),Z6148,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u15 Z530 15),Z4186,(R (R Z7135 u98 98) u118 118),(R u15 Z530 15)⟩,⟨Z1377,(R Z4920 u76 76),Z1377,Z1377⟩,⟨(R u113 Z2527 113),(R Z5592 u107 107),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3373,Z6340,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,Z6660,(R u65 Z29 65)⟩,⟨Z758,(R Z4520 u38 38),Z7340,Z758⟩,⟨(R u88 Z1650 88),(R (R Z5071 u84 84) u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z5815 u38 38),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3842,Z6812,(R u1 Z211 1)⟩,⟨Z1037,(R Z4736 u76 76),Z7657,Z1037⟩,⟨(R u40 Z1984 40),(R (R Z5218 u84 84) u112 112),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z3018,Z6016,Z3018,Z3018⟩⟩,⟨⟨(R u88 Z396 88),(R Z4068 u76 76),(R Z7000 u98 98),(R u88 Z396 88)⟩,⟨Z1290,(R Z4845 u112 112),Z1290,Z1290⟩,⟨Z2341,(R Z5455 u38 38),Z2341,Z2341⟩,⟨(R u63 Z3247 63),Z6188,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z618,(R Z4234 u84 84),Z7175,Z618⟩,⟨Z1401,(R Z4966 u76 76),Z1401,Z1401⟩,⟨(R u49 Z2543 49),(R Z5659 u112 112),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3436,Z6434,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,Z6708,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4592 u38 38),(R Z7395 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1782,Z5114,Z1782,Z1782⟩,⟨(R u127 Z2852 127),(R (R Z5859 u107 107) u112 112),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3873,Z6855,(R Z269 u38 38)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),Z4757,(R (R Z7746 u98 98) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨(R u40 Z2050 40),(R Z5246 u84 84),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R Z3094 u44 44),Z6052,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4112 u76 76),Z7049,(R u65 Z447 65)⟩,⟨(R u30 Z1306 30),(R Z4873 u38 38),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R u106 Z2380 106),Z5529,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3264,Z6231,Z3264,Z3264⟩⟩,⟨⟨Z671,Z4326,(R Z7217 u98 98),Z671⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z4991 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2597 49),(R Z5702 u112 112),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,Z6472,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,Z6735,(R u65 Z115 65)⟩,⟨(R Z914 u84 84),Z4637,Z7453,(R Z914 u84 84)⟩,⟨Z1871,(R Z5142 u107 107),Z1871,Z1871⟩,⟨(R u49 Z2926 49),Z5887,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u86 Z293 86),Z3980,Z6905,(R u86 Z293 86)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4779 u84 84),(R Z7849 u118 118),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R (R Z5279 u38 38) u84 84) u107 107),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3154 127),Z6099,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4148,Z7081,(R Z485 u42 42)⟩,⟨(R Z1337 u94 94),(R Z4900 u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5562 u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,Z6292,Z3318,Z3318⟩⟩,⟨⟨Z708,(R Z4388 u38 38),(R Z7253 u98 98),Z708⟩,⟨(R Z1496 u94 94),(R (R (R Z5023 u38 38) u76 76) u107 107),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2660,Z5731,Z2660,Z2660⟩,⟨Z3542,(R Z6546 u98 98),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R Z6594 u118 118),(R u1 Z15 1)⟩,⟨(R u79 Z744 79),(R Z4480 u38 38),Z7303,(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5054 u76 76) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2719 49),(R (R Z5802 u38 38) u107 107),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3800,(R Z6769 u98 98),(R Z165 u36 36)⟩,⟨Z979,(R Z4712 u112 112),Z7629,Z979⟩,⟨Z1923,Z5184,Z1923,Z1923⟩,⟨(R Z2988 u42 42),Z5981,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z354,(R Z4036 u112 112),Z6968,Z354⟩,⟨Z1267,Z4823,Z1267,Z1267⟩,⟨Z2312,(R (R Z5309 u84 84) u112 112),Z2312,Z2312⟩,⟨Z3215,Z6160,Z3215,Z3215⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4200 u84 84),Z7144,(R (R Z562 u76 76) u107 107)⟩,⟨Z1388,(R (R Z4925 u76 76) u84 84),Z1388,Z1388⟩,⟨(R u113 Z2531 113),(R Z5602 u107 107),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3380,Z6347,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,Z6670,(R u65 Z34 65)⟩,⟨(R u15 Z762 15),(R Z4532 u107 107),(R Z7358 u98 98),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5093 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2806,(R Z5828 u112 112),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z221 65),Z3848,(R Z6819 u98 98),(R u65 Z221 65)⟩,⟨(R Z1046 u22 22),(R Z4740 u76 76),Z7675,(R Z1046 u22 22)⟩,⟨Z2015,(R Z5224 u84 84),Z2015,Z2015⟩,⟨(R u63 Z3025 63),(R Z6024 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4078 u76 76),Z7031,(R u1 Z414 1)⟩,⟨(R u30 Z1294 30),(R Z4850 u38 38),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2345,(R Z5478 u38 38),Z2345,Z2345⟩,⟨(R u127 Z3251 127),Z6200,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4242 u84 84),Z7184,(R u15 Z633 15)⟩,⟨Z1405,(R Z4974 u76 76),Z1405,Z1405⟩,⟨(R u49 Z2547 49),(R (R Z5674 u38 38) u107 107),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3458,(R Z6443 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3703,Z6713,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4605 u38 38) u112 112),Z7415,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1787 u36 36),Z5124,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u40 Z2862 40),(R (R Z5864 u112 112) u124 124),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3881,(R Z6879 u118 118),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1151 u24 24),Z4763,(R (R Z7764 u98 98) u118 118),(R Z1151 u24 24)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R Z5255 u84 84),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨Z3124,(R Z6063 u98 98),Z3124,Z3124⟩⟩,⟨⟨Z455,(R Z4122 u84 84),Z7055,Z455⟩,⟨Z1316,(R Z4881 u124 124),Z1316,Z1316⟩,⟨Z2384,(R Z5536 u107 107),Z2384,Z2384⟩,⟨(R u63 Z3268 63),Z6244,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z680,Z4340,Z7226,Z680⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z4999 u76 76),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2610 49),Z5706,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3510,Z6484,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,Z6745,(R u65 Z126 65)⟩,⟨Z935,(R Z4674 u107 107),Z7467,Z935⟩,⟨(R Z1892 u38 38),Z5147,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2932 49),(R Z5914 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3992,Z6914,(R u15 Z308 15)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4783 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R (R Z5283 u38 38) u84 84) u124 124),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3165 127),Z6108,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z502,Z4160,Z7104,Z502⟩,⟨Z1341,(R (R Z4904 u76 76) u84 84),Z1341,Z1341⟩,⟨(R u49 Z2509 49),(R Z5574 u107 107),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,Z6302,Z3324,Z3324⟩⟩,⟨⟨(R Z718 u94 94),(R Z4406 u112 112),Z7257,(R Z718 u94 94)⟩,⟨(R u30 Z1503 30),(R (R (R Z5027 u38 38) u76 76) u124 124),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R Z2670 u36 36),(R (R Z5741 u107 107) u124 124),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3559,(R Z6555 u98 98),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,Z6600,(R u65 Z21 65)⟩,⟨(R u79 Z748 79),(R Z4498 u112 112),(R Z7322 u98 98),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5060 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2743 113),(R (R Z5806 u38 38) u107 107),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3813,Z6778,(R (R Z188 u76 76) u84 84)⟩,⟨Z986,(R Z4720 u112 112),(R Z7643 u98 98),Z986⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R Z5189 u112 112),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R u106 Z2997 106),(R Z5991 u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4044 u124 124),Z6973,(R u40 Z366 40)⟩,⟨Z1280,(R Z4829 u38 38),Z1280,Z1280⟩,⟨Z2318,Z5420,Z2318,Z2318⟩,⟨(R (R Z3227 u94 94) u118 118),Z6167,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z577,(R Z4210 u84 84),Z7159,Z577⟩,⟨Z1393,(R (R Z4932 u76 76) u84 84),Z1393,Z1393⟩,⟨(R u113 Z2535 113),(R Z5622 u38 38),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,(R Z6410 u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,(R Z6693 u118 118),(R u1 Z38 1)⟩,⟨(R u15 Z766 15),(R Z4540 u112 112),(R Z7368 u118 118),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5104,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2826 63),(R Z5834 u112 112),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3859,Z6826,(R u65 Z232 65)⟩,⟨(R u86 Z1053 86),(R (R Z4747 u76 76) u112 112),(R Z7683 u118 118),(R u86 Z1053 86)⟩,⟨(R Z2024 u104 104),(R Z5234 u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3057 127),Z6030,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4088 u38 38) u76 76),(R Z7036 u118 118),(R u1 Z423 1)⟩,⟨Z1298,(R Z4855 u112 112),Z1298,Z1298⟩,⟨Z2352,(R (R Z5504 u112 112) u124 124),Z2352,Z2352⟩,⟨(R u127 Z3255 127),Z6212,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4250 u84 84),Z7189,(R u79 Z647 79)⟩,⟨Z1409,(R Z4978 u76 76),Z1409,Z1409⟩,⟨(R u49 Z2551 49),(R Z5679 u38 38),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,Z6448,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,(R Z6721 u98 98),(R u1 Z89 1)⟩,⟨Z879,(R (R Z4614 u38 38) u124 124),Z7428,Z879⟩,⟨(R u100 Z1798 100),(R Z5129 u38 38),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2881 u24 24),(R (R Z5869 u112 112) u124 124),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u86 Z283 86),Z3885,Z6884,(R u86 Z283 86)⟩,⟨(R u88 Z1158 88),Z4767,(R (R Z7768 u98 98) u118 118),(R u88 Z1158 88)⟩,⟨Z2099,(R Z5260 u84 84),Z2099,Z2099⟩,⟨(R u63 Z3128 63),Z6078,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z465,Z4134,Z7065,Z465⟩,⟨Z1323,(R Z4891 u107 107),Z1323,Z1323⟩,⟨Z2394,(R Z5540 u124 124),Z2394,Z2394⟩,⟨(R u63 Z3272 63),(R Z6256 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4356 u112 112),Z7232,(R u30 Z688 30)⟩,⟨(R u30 Z1455 30),(R Z5004 u76 76),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u113 Z2624 113),(R Z5720 u38 38),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3517,Z6492,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,Z6749,(R u65 Z130 65)⟩,⟨Z960,(R Z4682 u107 107),Z7577,Z960⟩,⟨Z1899,(R Z5162 u38 38),Z1899,Z1899⟩,⟨(R u113 Z2952 113),Z5938,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4002,(R Z6922 u98 98),(R u15 Z318 15)⟩,⟨Z1235,Z4805,Z1235,Z1235⟩,⟨(R u106 (R Z2187 u98 98) 106),(R (R Z5288 u84 84) u112 112),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3183,Z6120,Z3183,Z3183⟩⟩,⟨⟨(R Z506 u76 76),Z4172,Z7109,(R Z506 u76 76)⟩,⟨Z1363,(R Z4909 u76 76),Z1363,Z1363⟩,⟨(R u49 Z2515 49),(R Z5581 u112 112),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3351,(R Z6312 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R Z722 u94 94),(R Z4416 u124 124),Z7268,(R Z722 u94 94)⟩,⟨(R u30 Z1510 30),(R Z5033 u76 76),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u100 Z2679 100),(R Z5747 u112 112),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3572,(R (R Z6561 u98 98) u118 118),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R Z6567 u98 98),(R u1 Z5 1)⟩,⟨(R u15 Z733 15),Z4452,Z7289,(R u15 Z733 15)⟩,⟨(R u30 (R Z1521 u22 22) 30),(R (R Z5047 u76 76) u112 112),(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨(R u49 Z2705 49),(R Z5752 u124 124),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z149,Z3773,Z6758,Z149⟩,⟨(R Z966 u84 84),(R Z4696 u112 112),(R Z7596 u98 98),(R Z966 u84 84)⟩,⟨Z1907,(R Z5168 u112 112),Z1907,Z1907⟩,⟨Z2961,Z5962,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z340 79),Z4018,Z6934,(R u79 Z340 79)⟩,⟨Z1256,(R Z4811 u124 124),Z1256,Z1256⟩,⟨(R Z2212 u44 44),(R (R Z5300 u84 84) u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3191,(R Z6132 u98 98),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z519 15),(R Z4182 u124 124),Z7117,(R u15 Z519 15)⟩,⟨Z1371,(R (R Z4917 u76 76) u112 112),Z1371,Z1371⟩,⟨(R u49 Z2524 49),(R Z5586 u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,Z6328,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,(R Z6624 u118 118),(R u65 Z26 65)⟩,⟨(R u79 Z754 79),Z4510,(R Z7333 u98 98),(R u79 Z754 79)⟩,⟨(R u30 Z1619 30),(R Z5068 u84 84),(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨Z2764,(R (R (R Z5812 u38 38) u112 112) u124 124),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z201 1),Z3828,(R Z6791 u118 118),(R u1 Z201 1)⟩,⟨(R Z995 u24 24),(R Z4732 u124 124),(R (R Z7650 u98 98) u118 118),(R Z995 u24 24)⟩,⟨(R u40 Z1978 40),(R Z5211 u84 84),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u106 Z3010 106),Z6000,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4056 u76 76) u84 84),Z6981,(R u88 Z385 88)⟩,⟨Z1287,(R Z4840 u38 38),Z1287,Z1287⟩,⟨Z2329,(R Z5450 u112 112),Z2329,Z2329⟩,⟨(R u63 Z3237 63),Z6182,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4230 u84 84) u107 107),Z7171,(R Z589 u44 44)⟩,⟨Z1398,(R Z4955 u76 76),Z1398,Z1398⟩,⟨(R u113 Z2540 113),(R Z5652 u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,Z6420,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3690,(R Z6704 u118 118),(R u1 Z43 1)⟩,⟨(R u79 Z792 79),Z4550,Z7392,(R u79 Z792 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5111 u112 112),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2847 127),(R Z5856 u107 107),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z244,Z3864,(R Z6845 u98 98),Z244⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4753,(R Z7738 u98 98),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 Z2038 40),(R (R Z5243 u84 84) u112 112),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3086,Z6042,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4106 u76 76) u112 112),(R Z7043 u98 98),(R u65 Z440 65)⟩,⟨Z1303,(R (R Z4870 u38 38) u107 107),Z1303,Z1303⟩,⟨(R (R Z2373 u38 38) u42 42),Z5521,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3261 127),(R Z6226 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4320,Z7199,(R u79 Z659 79)⟩,⟨Z1414,(R Z4988 u76 76),Z1414,Z1414⟩,⟨Z2594,(R Z5698 u112 112),Z2594,Z2594⟩,⟨Z3493,Z6462,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,Z6731,(R u1 Z101 1)⟩,⟨(R Z889 u22 22),(R Z4628 u107 107),(R Z7450 u98 98),(R Z889 u22 22)⟩,⟨(R u100 Z1854 100),Z5137,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2914 49),Z5879,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u86 Z290 86),(R Z3974 u76 76),(R Z6899 u118 118),(R u86 Z290 86)⟩,⟨Z1168,(R Z4773 u84 84),(R Z7817 u118 118),Z1168⟩,⟨(R Z2135 u107 107),(R (R Z5266 u84 84) u124 124),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3151 127),(R Z6094 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4142,Z7074,(R Z482 u42 42)⟩,⟨Z1334,Z4897,Z1334,Z1334⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5556 u38 38),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3299 127),Z6284,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z702,Z4368,(R Z7248 u98 98),Z702⟩,⟨Z1493,(R (R Z5010 u76 76) u124 124),Z1493,Z1493⟩,⟨Z2645,(R Z5728 u112 112),Z2645,Z2645⟩,⟨Z3536,(R Z6538 u98 98),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3603,Z6588,(R u1 Z10 1)⟩,⟨(R u15 Z741 15),Z4470,Z7295,(R u15 Z741 15)⟩,⟨(R u30 (R Z1526 u22 22) 30),(R (R Z5051 u76 76) u112 112),(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨(R u49 Z2713 49),(R Z5793 u38 38),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z162,Z3795,Z6763,Z162⟩,⟨Z973,Z4706,Z7620,Z973⟩,⟨Z1919,(R (R Z5179 u107 107) u112 112),Z1919,Z1919⟩,⟨Z2978,Z5972,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z346 79),Z4030,Z6945,(R u79 Z346 79)⟩,⟨Z1262,(R Z4820 u107 107),Z1262,Z1262⟩,⟨Z2301,(R Z5306 u84 84),Z2301,Z2301⟩,⟨(R u30 Z3197 30),Z6153,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u15 Z531 15),Z4188,(R Z7136 u98 98),(R u15 Z531 15)⟩,⟨Z1381,(R (R Z4922 u76 76) u84 84),Z1381,Z1381⟩,⟨(R u113 Z2528 113),Z5595,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,(R Z6342 u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,Z6664,(R u65 Z30 65)⟩,⟨(R u15 Z759 15),Z4522,(R Z7341 u118 118),(R u15 Z759 15)⟩,⟨(R Z1655 u94 94),(R Z5072 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z5816 u38 38) u124 124),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3843,Z6815,(R u1 Z212 1)⟩,⟨Z1038,(R Z4737 u76 76),(R Z7658 u118 118),Z1038⟩,⟨Z1989,(R (R Z5220 u84 84) u124 124),Z1989,Z1989⟩,⟨(R u63 Z3019 63),Z6018,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4074 u76 76),Z7008,(R Z401 u104 104)⟩,⟨Z1291,Z4846,Z1291,Z1291⟩,⟨Z2342,(R Z5462 u124 124),Z2342,Z2342⟩,⟨(R u127 Z3248 127),(R Z6194 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4236 u84 84),Z7176,(R u15 Z621 15)⟩,⟨Z1402,(R Z4967 u76 76),Z1402,Z1402⟩,⟨(R u49 Z2544 49),Z5660,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3437,Z6438,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R Z6710 u118 118),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4598 u38 38) u107 107),Z7396,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1783,Z5115,Z1783,Z1783⟩,⟨Z2855,(R (R Z5860 u107 107) u124 124),Z2855,Z2855⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3874,Z6862,(R (R Z270 u22 22) u38 38)⟩,⟨Z1129,(R Z4759 u38 38),(R Z7756 u98 98),Z1129⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5247 u84 84),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R Z3095 u44 44),Z6054,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4114 u76 76) u124 124),Z7050,(R u65 Z449 65)⟩,⟨(R u30 Z1307 30),(R (R Z4874 u38 38) u124 124),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u106 Z2381 106),Z5531,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3265 63),Z6232,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z676,Z4328,Z7223,Z676⟩,⟨(R (R Z1442 u84 84) u124 124),(R (R Z4993 u38 38) u76 76),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u49 Z2598 49),(R (R Z5703 u112 112) u124 124),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,Z6478,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3745,Z6736,(R u65 Z116 65)⟩,⟨Z917,Z4638,Z7462,Z917⟩,⟨Z1885,(R Z5144 u112 112),Z1885,Z1885⟩,⟨(R u49 Z2927 49),Z5890,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z295,(R Z3982 u84 84),(R Z6907 u98 98),Z295⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4780 u84 84) u112 112),Z7850,(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2168 106),(R (R Z5280 u38 38) u84 84),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3162 127),Z6100,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z491,(R Z4154 u38 38),Z7095,Z491⟩,⟨Z1338,(R Z4901 u124 124),Z1338,Z1338⟩,⟨(R u40 Z2468 40),Z5563,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3319,Z6298,Z3319,Z3319⟩⟩,⟨⟨Z710,Z4392,(R Z7254 u98 98),Z710⟩,⟨(R Z1497 u94 94),(R (R Z5024 u38 38) u76 76),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2662,(R Z5738 u107 107),Z2662,Z2662⟩,⟨Z3543,(R Z6547 u98 98),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R Z6596 u118 118),(R u1 Z18 1)⟩,⟨(R u79 Z745 79),(R Z4490 u107 107),Z7304,(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5055 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2724,(R (R (R Z5803 u38 38) u107 107) u112 112),Z2724,Z2724⟩⟩,⟨⟨(R Z167 u36 36),Z3803,Z6775,(R Z167 u36 36)⟩,⟨Z980,(R (R Z4714 u112 112) u124 124),(R Z7630 u118 118),Z980⟩,⟨Z1959,(R Z5185 u124 124),Z1959,Z1959⟩,⟨(R Z2989 u42 42),Z5982,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u40 Z357 40),Z4038,(R Z6969 u118 118),(R u40 Z357 40)⟩,⟨Z1268,(R Z4824 u124 124),Z1268,Z1268⟩,⟨Z2313,(R (R Z5310 u84 84) u124 124),Z2313,Z2313⟩,⟨(R Z3224 u118 118),(R Z6162 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z567,(R Z4206 u84 84),Z7148,Z567⟩,⟨Z1389,(R (R Z4926 u76 76) u84 84),Z1389,Z1389⟩,⟨(R u113 Z2532 113),(R Z5606 u124 124),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,Z6348,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z6671,Z35⟩,⟨(R u15 Z763 15),Z4534,(R Z7359 u98 98),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5098 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2814 63),Z5829,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3849,Z6820,(R u65 Z225 65)⟩,⟨(R Z1048 u22 22),(R (R Z4742 u38 38) u76 76),(R Z7676 u118 118),(R Z1048 u22 22)⟩,⟨Z2016,(R (R Z5226 u38 38) u84 84),Z2016,Z2016⟩,⟨(R u63 Z3030 63),Z6026,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4079 u76 76),(R Z7032 u118 118),(R u1 Z415 1)⟩,⟨(R u30 Z1295 30),Z4851,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2347,(R (R Z5495 u107 107) u112 112),Z2347,Z2347⟩,⟨(R u127 Z3252 127),Z6202,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4244 u84 84),Z7185,(R u15 Z634 15)⟩,⟨Z1406,(R (R Z4975 u76 76) u112 112),Z1406,Z1406⟩,⟨(R u49 Z2548 49),(R (R Z5676 u38 38) u112 112),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3460,(R Z6444 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3704,Z6714,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4606 u38 38) u112 112),Z7422,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1788 u36 36),(R Z5125 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u40 Z2865 40),(R Z5866 u124 124),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u86 Z276 86),Z3882,(R Z6881 u118 118),(R u86 Z276 86)⟩,⟨(R Z1153 u24 24),(R Z4764 u112 112),(R Z7765 u98 98),(R Z1153 u24 24)⟩,⟨Z2083,(R (R Z5256 u84 84) u124 124),Z2083,Z2083⟩,⟨(R u63 Z3125 63),(R Z6064 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z459,(R Z4124 u84 84),Z7056,Z459⟩,⟨Z1317,Z4882,Z1317,Z1317⟩,⟨(R u106 Z2391 106),Z5537,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3269 63),Z6246,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u30 Z683 30),(R Z4348 u107 107),(R Z7228 u98 98),(R u30 Z683 30)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R Z5000 u76 76) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2621 113),(R Z5707 u124 124),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3512,(R Z6486 u118 118),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R Z6746 u118 118),(R u65 Z127 65)⟩,⟨Z940,(R Z4676 u107 107),(R Z7488 u118 118),Z940⟩,⟨(R Z1893 u38 38),(R (R Z5159 u38 38) u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2940 113),(R Z5915 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3994,(R Z6915 u118 118),(R u15 Z309 15)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4799,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R Z5284 u38 38) u84 84),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3166 127),Z6110,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4166 u107 107),(R Z7105 u118 118),(R u106 Z503 106)⟩,⟨Z1343,(R Z4906 u76 76),Z1343,Z1343⟩,⟨(R u49 Z2510 49),(R Z5576 u107 107),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,Z6304,Z3325,Z3325⟩⟩,⟨⟨Z719,(R Z4408 u112 112),Z7261,Z719⟩,⟨(R u30 Z1504 30),(R (R Z5028 u38 38) u76 76),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2671 u36 36),(R Z5742 u107 107),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3560,(R Z6556 u98 98),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,Z6608,(R u65 Z22 65)⟩,⟨(R u79 Z749 79),Z4502,Z7324,(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5061 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2744 113),(R (R Z5807 u38 38) u112 112),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z194,Z3816,Z6781,Z194⟩,⟨Z990,(R Z4722 u124 124),(R Z7644 u98 98),Z990⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5190 u124 124),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2998,(R Z5992 u98 98),Z2998,Z2998⟩⟩,⟨⟨(R u40 Z368 40),Z4046,Z6974,(R u40 Z368 40)⟩,⟨Z1282,(R Z4832 u107 107),Z1282,Z1282⟩,⟨Z2319,Z5428,Z2319,Z2319⟩,⟨(R (R Z3228 u94 94) u118 118),Z6168,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨Z579,(R Z4211 u84 84),Z7167,Z579⟩,⟨Z1394,(R (R (R Z4933 u76 76) u84 84) u112 112),Z1394,Z1394⟩,⟨(R u113 Z2536 113),(R (R Z5623 u38 38) u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3413,(R Z6412 u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,(R Z6695 u118 118),(R u1 Z39 1)⟩,⟨(R u15 Z767 15),Z4542,(R Z7375 u118 118),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5106 u38 38),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2834 127),(R Z5835 u124 124),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R Z6827 u118 118),(R u65 Z233 65)⟩,⟨(R u86 Z1057 86),(R Z4748 u76 76),Z7684,(R u86 Z1057 86)⟩,⟨(R Z2025 u104 104),(R Z5235 u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3062 127),Z6032,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4092 u76 76),Z7037,(R u1 Z424 1)⟩,⟨(R u30 Z1299 30),Z4856,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2358,(R Z5506 u124 124),Z2358,Z2358⟩,⟨(R u127 Z3256 127),Z6218,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4252 u84 84),Z7190,(R u79 Z648 79)⟩,⟨Z1410,(R Z4980 u76 76),Z1410,Z1410⟩,⟨(R u113 Z2569 113),(R Z5683 u112 112),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3467,(R Z6454 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,Z6727,(R u1 Z90 1)⟩,⟨(R Z885 u22 22),(R (R Z4616 u38 38) u124 124),Z7431,(R Z885 u22 22)⟩,⟨(R u100 Z1801 100),Z5130,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u88 Z2892 88),(R Z5870 u112 112),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u86 Z285 86),Z3886,Z6886,(R u86 Z285 86)⟩,⟨(R u88 Z1159 88),(R Z4769 u84 84),Z7791,(R u88 Z1159 88)⟩,⟨(R Z2104 u42 42),(R (R Z5262 u84 84) u107 107),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3137 63),Z6080,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z470,Z4135,(R Z7066 u118 118),Z470⟩,⟨Z1324,(R Z4893 u107 107),Z1324,Z1324⟩,⟨(R Z2398 u112 112),Z5541,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3273 63),Z6260,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z689,Z4358,Z7234,Z689⟩,⟨Z1473,(R (R Z5006 u76 76) u107 107),Z1473,Z1473⟩,⟨(R u113 Z2632 113),(R (R Z5721 u38 38) u112 112),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,(R Z6534 u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z139,Z3763,Z6751,Z139⟩,⟨Z961,(R Z4684 u107 107),(R Z7591 u98 98),Z961⟩,⟨Z1900,(R (R Z5163 u38 38) u124 124),Z1900,Z1900⟩,⟨(R u113 Z2953 113),Z5942,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4006,Z6928,(R u15 Z320 15)⟩,⟨Z1239,(R Z4807 u107 107),Z1239,Z1239⟩,⟨Z2203,(R Z5289 u84 84),Z2203,Z2203⟩,⟨(R u30 Z3184 30),Z6121,(R u30 Z3184 30),(R u30 Z3184 30)⟩⟩,⟨⟨Z512,(R Z4174 u112 112),Z7110,Z512⟩,⟨Z1364,(R Z4910 u76 76),Z1364,Z1364⟩,⟨(R u49 Z2516 49),(R (R Z5582 u112 112) u124 124),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3352,Z6314,Z3352,Z3352⟩⟩,⟨⟨(R Z723 u94 94),Z4420,Z7269,(R Z723 u94 94)⟩,⟨(R u30 Z1512 30),(R (R Z5034 u76 76) u124 124),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u100 Z2685 100),(R (R Z5748 u112 112) u124 124),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3575,(R (R Z6562 u98 98) u118 118),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3598,(R Z6568 u98 98),(R u1 Z6 1)⟩,⟨(R u15 Z735 15),(R Z4454 u112 112),(R Z7290 u118 118),(R u15 Z735 15)⟩,⟨(R u30 (R Z1522 u22 22) 30),(R Z5048 u76 76),(R u30 (R Z1522 u22 22) 30),(R u30 (R Z1522 u22 22) 30)⟩,⟨(R u49 Z2706 49),(R (R Z5790 u38 38) u107 107),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z153,Z3774,Z6760,Z153⟩,⟨(R Z967 u84 84),Z4698,(R Z7603 u118 118),(R Z967 u84 84)⟩,⟨Z1911,Z5169,Z1911,Z1911⟩,⟨Z2965,Z5964,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z341 79),Z4020,(R Z6936 u98 98),(R u79 Z341 79)⟩,⟨Z1257,Z4815,Z1257,Z1257⟩,⟨(R Z2214 u44 44),(R (R (R Z5301 u84 84) u107 107) u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3194,Z6136,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z524 15),(R Z4184 u124 124),(R Z7133 u98 98),(R u15 Z524 15)⟩,⟨Z1375,(R Z4918 u76 76),Z1375,Z1375⟩,⟨(R u113 Z2525 113),Z5587,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3366,Z6336,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,Z6627,(R u65 Z27 65)⟩,⟨(R u79 Z755 79),Z4512,Z7335,(R u79 Z755 79)⟩,⟨(R Z1631 u24 24),(R (R Z5069 u84 84) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2774 u38 38),(R (R Z5813 u38 38) u112 112),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3829,Z6792,(R u1 Z206 1)⟩,⟨(R Z996 u24 24),(R Z4733 u76 76),(R Z7651 u98 98),(R Z996 u24 24)⟩,⟨(R u40 Z1980 40),(R (R Z5213 u38 38) u84 84),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u106 Z3011 106),Z6006,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4062 u76 76),(R Z6998 u98 98),(R u88 Z391 88)⟩,⟨Z1288,(R Z4843 u107 107),Z1288,Z1288⟩,⟨Z2330,Z5451,Z2330,Z2330⟩,⟨(R u63 Z3241 63),Z6184,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4231 u84 84) u107 107),(R Z7172 u118 118),(R Z590 u44 44)⟩,⟨Z1399,(R (R Z4962 u76 76) u112 112),Z1399,Z1399⟩,⟨Z2541,(R Z5654 u38 38),Z2541,Z2541⟩,⟨Z3432,Z6426,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,Z6706,(R u1 Z44 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z4552,(R Z7393 u118 118),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5112,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2849 127),(R (R Z5857 u107 107) u112 112),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z247,Z3866,(R (R Z6846 u98 98) u118 118),Z247⟩,⟨(R u86 Z1108 86),Z4754,(R (R Z7739 u98 98) u118 118),(R u86 Z1108 86)⟩,⟨(R u40 Z2039 40),(R Z5244 u84 84),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z3092 u44 44),Z6044,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4108 u76 76) u112 112),Z7044,(R u65 Z441 65)⟩,⟨Z1304,(R Z4871 u38 38),Z1304,Z1304⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5523 u38 38),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3262 127),(R Z6228 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4322,(R Z7200 u118 118),(R u79 Z660 79)⟩,⟨Z1416,(R (R Z4989 u76 76) u124 124),Z1416,Z1416⟩,⟨(R u49 Z2595 49),(R Z5700 u124 124),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3495,Z6464,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,Z6732,(R u1 Z103 1)⟩,⟨(R u86 Z907 86),(R Z4634 u112 112),(R (R Z7451 u98 98) u118 118),(R u86 Z907 86)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5139 u38 38),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u49 Z2920 49),Z5882,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z291,(R Z3976 u76 76),Z6900,Z291⟩,⟨Z1181,(R (R Z4775 u38 38) u84 84),Z7841,Z1181⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5267 u84 84),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3152 127),(R Z6096 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4144,Z7078,(R Z483 u42 42)⟩,⟨(R Z1335 u94 94),(R Z4898 u112 112),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5557 u38 38) u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z6288 u118 118),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨Z704,Z4375,(R Z7249 u98 98),Z704⟩,⟨(R Z1494 u94 94),(R Z5011 u76 76),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2647,Z5729,Z2647,Z2647⟩,⟨Z3539,(R Z6539 u98 98),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3604,Z6590,(R u1 Z12 1)⟩,⟨(R u79 Z742 79),Z4472,(R Z7297 u98 98),(R u79 Z742 79)⟩,⟨Z1553,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1553,Z1553⟩,⟨(R u49 Z2717 49),(R (R Z5794 u38 38) u124 124),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z163 u36 36),Z3797,Z6764,(R Z163 u36 36)⟩,⟨Z974,Z4708,(R Z7621 u118 118),Z974⟩,⟨Z1920,(R Z5180 u107 107),Z1920,Z1920⟩,⟨(R Z2986 u42 42),Z5978,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z349,Z4032,Z6959,Z349⟩,⟨Z1264,Z4821,Z1264,Z1264⟩,⟨Z2302,(R (R Z5307 u84 84) u112 112),Z2302,Z2302⟩,⟨Z3198,Z6156,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z550 79),(R Z4194 u84 84),Z7141,(R u79 Z550 79)⟩,⟨Z1382,(R (R Z4923 u76 76) u84 84),Z1382,Z1382⟩,⟨(R u113 Z2529 113),Z5597,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3376,(R Z6344 u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R Z6667 u118 118),(R u65 Z31 65)⟩,⟨(R u15 Z760 15),Z4524,Z7342,(R u15 Z760 15)⟩,⟨Z1659,Z5088,Z1659,Z1659⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z5823 u107 107),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3845,(R Z6816 u118 118),(R u1 Z213 1)⟩,⟨(R Z1044 u22 22),(R Z4738 u76 76),Z7664,(R Z1044 u22 22)⟩,⟨Z1990,(R Z5222 u84 84),Z1990,Z1990⟩,⟨(R u63 Z3023 63),Z6020,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z406,(R Z4076 u76 76),Z7015,Z406⟩,⟨Z1292,(R Z4847 u124 124),Z1292,Z1292⟩,⟨Z2343,(R Z5473 u38 38),Z2343,Z2343⟩,⟨(R u127 Z3249 127),(R Z6196 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4238 u84 84) u112 112),(R Z7178 u98 98),(R u15 Z622 15)⟩,⟨Z1403,(R Z4968 u76 76),Z1403,Z1403⟩,⟨(R u49 Z2545 49),(R Z5661 u124 124),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3439,Z6440,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3697,(R Z6711 u118 118),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4600 u38 38) u107 107),(R Z7397 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1785,Z5116,Z1785,Z1785⟩,⟨Z2859,(R Z5861 u107 107),Z2859,Z2859⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3875,Z6873,(R (R Z271 u22 22) u38 38)⟩,⟨Z1141,Z4760,(R (R Z7757 u98 98) u118 118),Z1141⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R Z5249 u38 38) u84 84),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R Z3096 u44 44),Z6056,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4116 u76 76) u124 124),(R Z7051 u118 118),(R u65 Z450 65)⟩,⟨Z1308,(R Z4875 u38 38),Z1308,Z1308⟩,⟨Z2382,(R Z5533 u38 38),Z2382,Z2382⟩,⟨(R u63 Z3266 63),Z6236,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u30 Z677 30),(R Z4334 u38 38),Z7224,(R u30 Z677 30)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z4997 u76 76),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u49 Z2606 49),(R Z5704 u112 112),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3505,Z6482,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3746,(R Z6738 u98 98),(R u65 Z117 65)⟩,⟨Z922,Z4640,Z7465,Z922⟩,⟨Z1886,Z5145,Z1886,Z1886⟩,⟨(R u49 Z2929 49),Z5906,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z300,(R Z3984 u84 84),Z6908,Z300⟩,⟨(R u88 Z1216 88),(R Z4781 u84 84),(R Z7852 u118 118),(R u88 Z1216 88)⟩,⟨(R u106 Z2169 106),(R (R (R Z5281 u38 38) u84 84) u112 112),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3163 127),Z6102,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4156 u38 38),(R Z7097 u98 98),(R u106 Z492 106)⟩,⟨(R Z1339 u94 94),Z4902,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u40 Z2469 40),(R Z5564 u124 124),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3320,Z6300,Z3320,Z3320⟩⟩,⟨⟨Z712,(R Z4400 u107 107),(R (R Z7255 u98 98) u118 118),Z712⟩,⟨Z1499,(R (R (R Z5025 u38 38) u76 76) u112 112),Z1499,Z1499⟩,⟨Z2665,(R (R Z5739 u107 107) u112 112),Z2665,Z2665⟩,⟨Z3553,(R Z6548 u98 98),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z6598,(R u65 Z19 65)⟩,⟨(R u79 Z746 79),(R Z4492 u107 107),(R Z7305 u118 118),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5056 u76 76) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2738 113),(R (R Z5804 u38 38) u107 107),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3810,Z6776,(R u100 Z174 100)⟩,⟨Z984,(R (R Z4716 u112 112) u124 124),Z7631,Z984⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z5187 u112 112),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R Z2990 u42 42),Z5984,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u40 Z360 40),Z4040,Z6970,(R u40 Z360 40)⟩,⟨Z1273,Z4825,Z1273,Z1273⟩,⟨Z2314,(R Z5311 u84 84),Z2314,Z2314⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6164 u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z568,(R Z4208 u84 84),(R Z7150 u118 118),Z568⟩,⟨Z1390,(R (R (R Z4928 u38 38) u76 76) u84 84),Z1390,Z1390⟩,⟨(R u113 Z2533 113),Z5607,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,Z6402,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z6672,(R u1 Z36 1)⟩,⟨(R u15 Z764 15),Z4536,(R (R Z7360 u98 98) u118 118),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5102,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2815 63),(R Z5830 u124 124),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,Z6821,(R u65 Z226 65)⟩,⟨(R u86 Z1051 86),(R Z4743 u76 76),Z7677,(R u86 Z1051 86)⟩,⟨Z2019,(R (R Z5231 u84 84) u112 112),Z2019,Z2019⟩,⟨(R u63 Z3035 63),Z6027,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4080 u76 76),(R Z7034 u118 118),(R u1 Z420 1)⟩,⟨Z1296,(R Z4853 u107 107),Z1296,Z1296⟩,⟨Z2348,(R Z5496 u107 107),Z2348,Z2348⟩,⟨(R u127 Z3253 127),Z6204,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4246 u84 84) u124 124),(R Z7186 u118 118),(R u79 Z645 79)⟩,⟨Z1407,(R Z4976 u76 76),Z1407,Z1407⟩,⟨(R u49 Z2549 49),(R Z5677 u38 38),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3463,Z6446,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3706,Z6715,(R Z87 u98 98)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4607 u38 38) u112 112),(R Z7424 u98 98),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1789 u36 36),Z5126,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u40 Z2871 40),Z5867,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z277,Z3883,Z6882,Z277⟩,⟨(R Z1154 u24 24),Z4765,(R (R Z7766 u98 98) u118 118),(R Z1154 u24 24)⟩,⟨Z2095,(R Z5257 u84 84),Z2095,Z2095⟩,⟨(R u63 Z3126 63),Z6068,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z460,Z4130,(R Z7058 u98 98),Z460⟩,⟨Z1318,(R Z4889 u107 107),Z1318,Z1318⟩,⟨(R u106 Z2392 106),(R Z5538 u112 112),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3270 63),Z6248,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u30 Z685 30),Z4350,Z7229,(R u30 Z685 30)⟩,⟨Z1447,(R Z5001 u76 76),Z1447,Z1447⟩,⟨(R u113 Z2622 113),(R Z5717 u38 38),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3514,(R Z6488 u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,Z6747,(R u65 Z128 65)⟩,⟨Z941,(R (R Z4678 u107 107) u112 112),(R Z7568 u98 98),Z941⟩,⟨(R Z1894 u38 38),(R Z5160 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2943 113),Z5918,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3996,Z6916,(R u15 Z314 15)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4801,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z5286 u84 84) u107 107),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3175,Z6112,Z3175,Z3175⟩⟩,⟨⟨(R u106 Z504 106),(R Z4168 u107 107),Z7106,(R u106 Z504 106)⟩,⟨Z1349,(R Z4907 u76 76),Z1349,Z1349⟩,⟨(R u49 Z2511 49),(R Z5577 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,(R Z6310 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R Z720 u94 94),Z4410,Z7262,(R Z720 u94 94)⟩,⟨(R u30 Z1506 30),(R (R Z5030 u76 76) u107 107),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R Z2672 u36 36),(R Z5743 u112 112),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3561,(R Z6558 u98 98),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,Z6616,(R u65 Z23 65)⟩,⟨(R u79 Z750 79),Z4504,Z7328,(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5062 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2745 113),(R Z5808 u38 38),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3817,(R Z6783 u98 98),(R u1 Z195 1)⟩,⟨(R Z991 u24 24),(R Z4724 u124 124),(R Z7646 u98 98),(R Z991 u24 24)⟩,⟨(R (R Z1975 u98 98) u118 118),Z5191,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u106 Z3001 106),Z5994,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z374 u24 24),Z4048,Z6978,(R Z374 u24 24)⟩,⟨Z1283,(R Z4834 u112 112),Z1283,Z1283⟩,⟨Z2326,Z5430,Z2326,Z2326⟩,⟨(R (R Z3229 u94 94) u118 118),Z6172,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z586,(R Z4212 u84 84),(R Z7168 u118 118),Z586⟩,⟨Z1395,(R (R Z4934 u76 76) u84 84),Z1395,Z1395⟩,⟨(R u113 Z2537 113),(R Z5640 u107 107),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3415,Z6414,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,(R Z6696 u118 118),(R u1 Z40 1)⟩,⟨(R u15 Z768 15),Z4544,Z7376,(R u15 Z768 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5107,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2837 127),Z5836,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,Z6828,(R u65 Z237 65)⟩,⟨(R u86 Z1058 86),(R (R Z4749 u76 76) u124 124),(R Z7685 u118 118),(R u86 Z1058 86)⟩,⟨(R Z2027 u104 104),(R Z5236 u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3068 u107 107) u124 124),Z6034,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4098 u76 76) u107 107),Z7038,(R u1 Z426 1)⟩,⟨(R u30 Z1300 30),(R Z4857 u124 124),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2364,Z5510,Z2364,Z2364⟩,⟨(R u127 Z3257 127),Z6220,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4314,(R Z7192 u98 98),(R u79 Z656 79)⟩,⟨Z1411,(R (R Z4982 u38 38) u76 76),Z1411,Z1411⟩,⟨(R u113 Z2571 113),Z5684,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3488,(R Z6456 u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,Z6728,(R u1 Z91 1)⟩,⟨(R Z886 u22 22),(R Z4617 u38 38),(R Z7432 u118 118),(R Z886 u22 22)⟩,⟨(R Z1817 u107 107),(R Z5134 u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u88 Z2903 88),(R (R Z5871 u112 112) u124 124),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u86 Z287 86),Z3914,Z6888,(R u86 Z287 86)⟩,⟨(R u88 Z1161 88),(R Z4770 u84 84),Z7793,(R u88 Z1161 88)⟩,⟨(R Z2105 u42 42),(R Z5263 u84 84),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3138 63),Z6088,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z471,Z4136,Z7067,Z471⟩,⟨Z1328,(R Z4894 u112 112),Z1328,Z1328⟩,⟨Z2401,(R (R Z5553 u38 38) u107 107),Z2401,Z2401⟩,⟨(R u63 Z3274 63),Z6264,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u30 Z690 30),(R Z4362 u124 124),Z7235,(R u30 Z690 30)⟩,⟨Z1490,(R Z5007 u76 76),Z1490,Z1490⟩,⟨(R u113 Z2633 113),(R Z5722 u38 38),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3522,(R Z6535 u98 98),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z141,Z3764,Z6752,Z141⟩,⟨Z963,(R (R Z4688 u107 107) u124 124),(R Z7593 u98 98),Z963⟩,⟨Z1901,(R Z5164 u38 38),Z1901,Z1901⟩,⟨(R u113 Z2955 113),Z5956,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4008,Z6929,(R u79 Z328 79)⟩,⟨Z1242,Z4808,Z1242,Z1242⟩,⟨Z2204,(R (R Z5290 u84 84) u124 124),Z2204,Z2204⟩,⟨Z3185,Z6122,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z513 15),(R Z4176 u112 112),Z7114,(R u15 Z513 15)⟩,⟨Z1366,(R (R Z4912 u38 38) u76 76),Z1366,Z1366⟩,⟨(R u49 Z2517 49),(R Z5583 u112 112),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3353,Z6316,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z727 15),Z4422,(R Z7270 u118 118),(R u15 Z727 15)⟩,⟨(R u30 Z1513 30),(R (R (R Z5043 u76 76) u107 107) u112 112),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z5749 u112 112),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3578,(R (R Z6563 u98 98) u118 118),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3601,Z6572,(R u1 Z8 1)⟩,⟨(R u15 Z736 15),Z4458,Z7291,(R u15 Z736 15)⟩,⟨(R u30 (R Z1524 u22 22) 30),(R (R Z5049 u76 76) u124 124),(R u30 (R Z1524 u22 22) 30),(R u30 (R Z1524 u22 22) 30)⟩,⟨(R u49 Z2707 49),(R Z5791 u38 38),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z155,Z3793,Z6761,Z155⟩,⟨Z969,Z4700,Z7604,Z969⟩,⟨Z1913,(R Z5170 u124 124),Z1913,Z1913⟩,⟨Z2966,Z5968,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z343 79),(R Z4026 u107 107),Z6938,(R u79 Z343 79)⟩,⟨Z1259,(R Z4817 u38 38),Z1259,Z1259⟩,⟨Z2295,(R (R Z5302 u84 84) u107 107),Z2295,Z2295⟩,⟨(R u30 Z3195 30),Z6140,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u15 Z525 15),Z4185,(R Z7134 u98 98),(R u15 Z525 15)⟩,⟨Z1376,(R (R Z4919 u76 76) u124 124),Z1376,Z1376⟩,⟨(R u113 Z2526 113),(R Z5589 u38 38),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,Z6338,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,Z6628,(R u65 Z28 65)⟩,⟨(R u79 Z757 79),(R Z4518 u38 38),Z7339,(R u79 Z757 79)⟩,⟨(R u88 Z1649 88),(R Z5070 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2775 u22 22),(R (R Z5814 u38 38) u124 124),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z207 1),Z3830,(R Z6808 u98 98),(R u1 Z207 1)⟩,⟨Z1023,(R (R Z4734 u76 76) u84 84),Z7652,Z1023⟩,⟨(R u40 Z1983 40),(R Z5214 u84 84),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R Z3013 u124 124),Z6008,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4064 u76 76),(R (R Z6999 u98 98) u118 118),(R u88 Z393 88)⟩,⟨(R u30 Z1289 30),Z4844,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2339,Z5453,Z2339,Z2339⟩,⟨(R u63 Z3242 63),Z6186,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4232 u84 84) u107 107),Z7173,(R Z591 u44 44)⟩,⟨Z1400,(R Z4963 u76 76),Z1400,Z1400⟩,⟨(R u49 Z2542 49),Z5655,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,Z6428,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3692,Z6707,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4590 u38 38),Z7394,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,(R Z5113 u124 124),Z1765,Z1765⟩,⟨(R u127 Z2850 127),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3868,(R Z6847 u98 98),(R Z268 u22 22)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z4756,(R Z7745 u98 98),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u40 Z2040 40),(R (R Z5245 u84 84) u124 124),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3093,Z6050,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z446 65),(R Z4110 u76 76),Z7045,(R u65 Z446 65)⟩,⟨(R u30 Z1305 30),(R (R Z4872 u38 38) u112 112),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u106 Z2379 106),(R Z5528 u112 112),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3263 127),Z6230,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z669,Z4324,Z7215,Z669⟩,⟨Z1421,(R Z4990 u76 76),Z1421,Z1421⟩,⟨(R u49 Z2596 49),Z5701,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3496,Z6470,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,Z6733,(R u1 Z104 1)⟩,⟨(R u86 Z908 86),(R Z4636 u112 112),(R Z7452 u98 98),(R u86 Z908 86)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),Z5140,(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨(R u49 Z2921 49),Z5886,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z292 86),Z3978,Z6901,(R u86 Z292 86)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4776 u84 84),(R Z7842 u118 118),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5277 u38 38) u84 84),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3153 127),Z6098,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4146,(R Z7080 u118 118),(R Z484 u42 42)⟩,⟨(R Z1336 u94 94),(R (R Z4899 u112 112) u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5558 u38 38),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,Z6291,Z3317,Z3317⟩⟩,⟨⟨Z706,Z4376,(R Z7251 u98 98),Z706⟩,⟨(R Z1495 u94 94),(R (R Z5021 u38 38) u76 76),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2656,(R Z5730 u124 124),Z2656,Z2656⟩,⟨Z3540,(R Z6540 u98 98),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,Z6592,(R u1 Z14 1)⟩,⟨(R u79 Z743 79),(R Z4478 u38 38),Z7299,(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5053 u76 76) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2718 49),(R Z5795 u38 38),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z164 u36 36),Z3799,Z6767,(R Z164 u36 36)⟩,⟨Z978,(R Z4710 u112 112),(R Z7628 u118 118),Z978⟩,⟨Z1922,(R (R Z5181 u107 107) u124 124),Z1922,Z1922⟩,⟨Z2987,Z5980,Z2987,Z2987⟩⟩,⟨⟨Z353,(R Z4034 u112 112),(R Z6961 u98 98),Z353⟩,⟨Z1265,(R Z4822 u112 112),Z1265,Z1265⟩,⟨Z2303,(R (R (R Z5308 u84 84) u112 112) u124 124),Z2303,Z2303⟩,⟨Z3209,Z6158,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z555 79),(R Z4196 u84 84),(R Z7143 u118 118),(R u79 Z555 79)⟩,⟨Z1383,(R (R Z4924 u76 76) u84 84),Z1383,Z1383⟩,⟨(R u113 Z2530 113),(R Z5599 u38 38),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3378,Z6346,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R Z6668 u118 118),(R u65 Z32 65)⟩,⟨(R u15 Z761 15),(R Z4530 u107 107),(R Z7354 u98 98),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5090,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z5824 u107 107) u112 112),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z218,Z3847,Z6817,Z218⟩,⟨(R Z1045 u22 22),(R Z4739 u76 76),(R Z7665 u118 118),(R Z1045 u22 22)⟩,⟨Z2003,(R Z5223 u84 84),Z2003,Z2003⟩,⟨(R u63 Z3024 63),(R Z6022 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4077 u76 76),(R Z7025 u118 118),(R u1 Z411 1)⟩,⟨(R u30 Z1293 30),Z4848,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2344,(R (R Z5477 u38 38) u112 112),Z2344,Z2344⟩,⟨(R u127 Z3250 127),Z6198,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4240 u84 84) u112 112),Z7180,(R u15 Z632 15)⟩,⟨Z1404,(R (R Z4970 u38 38) u76 76),Z1404,Z1404⟩,⟨(R u49 Z2546 49),Z5662,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3452,(R Z6442 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3701,(R Z6712 u118 118),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4604 u38 38),(R Z7413 u98 98),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1786 u36 36),(R Z5118 u38 38),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2860,(R Z5863 u112 112),Z2860,Z2860⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3880,Z6878,(R (R Z272 u22 22) u38 38)⟩,⟨Z1142,(R Z4762 u107 107),(R Z7763 u98 98),Z1142⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z5254 u84 84) u112 112),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R Z3097 u44 44),(R Z6062 u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4120 u76 76),Z7052,(R u65 Z452 65)⟩,⟨Z1312,(R Z4877 u107 107),Z1312,Z1312⟩,⟨Z2383,Z5534,Z2383,Z2383⟩,⟨(R u63 Z3267 63),Z6243,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z678,(R Z4336 u38 38),(R Z7225 u118 118),Z678⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z4998 u76 76) u112 112),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2608 49),(R Z5705 u124 124),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3508,Z6483,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,Z6744,(R u65 Z118 65)⟩,⟨Z934,Z4648,(R Z7466 u118 118),Z934⟩,⟨Z1887,(R Z5146 u124 124),Z1887,Z1887⟩,⟨(R u49 Z2930 49),Z5907,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3990,Z6913,(R u15 Z305 15)⟩,⟨(R u88 Z1217 88),(R (R Z4782 u84 84) u124 124),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2172 106),(R (R Z5282 u38 38) u84 84),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3164 127),Z6104,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4158,Z7103,(R u106 Z495 106)⟩,⟨(R Z1340 u94 94),(R Z4903 u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2477 u44 44),(R (R Z5573 u107 107) u112 112),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3322,Z6301,Z3322,Z3322⟩⟩,⟨⟨Z715,Z4404,(R Z7256 u98 98),Z715⟩,⟨(R u30 Z1501 30),(R (R Z5026 u38 38) u76 76),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2668 u36 36),(R Z5740 u107 107),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3557,(R Z6554 u98 98),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,Z6599,(R u65 Z20 65)⟩,⟨(R u79 Z747 79),Z4496,Z7320,(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5059 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2739 113),(R (R (R Z5805 u38 38) u107 107) u124 124),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3811,(R Z6777 u118 118),(R u100 Z180 100)⟩,⟨Z985,(R Z4718 u112 112),(R Z7632 u118 118),Z985⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5188 u112 112) u124 124),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R Z2991 u42 42),(R Z5990 u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z364,(R Z4042 u124 124),(R Z6972 u98 98),Z364⟩,⟨Z1274,Z4826,Z1274,Z1274⟩,⟨Z2316,(R (R Z5312 u84 84) u124 124),Z2316,Z2316⟩,⟨(R Z3226 u94 94),Z6166,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z576,(R Z4209 u84 84),Z7151,Z576⟩,⟨Z1392,(R (R Z4929 u76 76) u84 84),Z1392,Z1392⟩,⟨(R u113 Z2534 113),(R (R Z5619 u38 38) u107 107),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,Z6404,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,Z6692,(R u1 Z37 1)⟩,⟨(R u15 Z765 15),(R Z4538 u112 112),(R Z7361 u98 98),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5103,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2820 63),(R (R Z5833 u112 112) u124 124),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,Z6825,(R u65 Z227 65)⟩,⟨(R u86 Z1052 86),(R Z4746 u76 76),Z7682,(R u86 Z1052 86)⟩,⟨Z2022,(R Z5232 u84 84),Z2022,Z2022⟩,⟨(R u63 Z3037 63),Z6028,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4086 u38 38) u76 76),Z7035,(R u1 Z421 1)⟩,⟨Z1297,Z4854,Z1297,Z1297⟩,⟨Z2351,(R Z5503 u112 112),Z2351,Z2351⟩,⟨(R u127 Z3254 127),Z6210,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4248 u84 84) u124 124),Z7187,(R u79 Z646 79)⟩,⟨Z1408,(R (R Z4977 u76 76) u124 124),Z1408,Z1408⟩,⟨(R u49 Z2550 49),(R (R Z5678 u38 38) u124 124),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3464,Z6447,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z6719,Z88⟩,⟨Z864,(R (R Z4608 u38 38) u112 112),Z7426,Z864⟩,⟨(R u100 Z1797 100),Z5127,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u40 Z2873 40),(R Z5868 u124 124),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u86 Z281 86),Z3884,(R Z6883 u118 118),(R u86 Z281 86)⟩,⟨(R u88 Z1156 88),(R Z4766 u124 124),(R Z7767 u98 98),(R u88 Z1156 88)⟩,⟨Z2096,(R (R Z5259 u38 38) u84 84),Z2096,Z2096⟩,⟨(R u63 Z3127 63),Z6070,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z462,Z4132,Z7064,Z462⟩,⟨Z1322,(R (R Z4890 u107 107) u112 112),Z1322,Z1322⟩,⟨(R u106 Z2393 106),Z5539,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3271 63),(R Z6255 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z686,(R Z4354 u112 112),Z7230,Z686⟩,⟨(R u30 Z1452 30),(R (R Z5003 u38 38) u76 76),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2623 113),(R (R Z5719 u38 38) u107 107),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3515,Z6490,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,Z6748,(R u65 Z129 65)⟩,⟨Z943,(R (R Z4680 u107 107) u112 112),Z7575,Z943⟩,⟨(R Z1896 u38 38),(R (R Z5161 u38 38) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2947 113),Z5922,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3998,Z6920,(R u15 Z315 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4804 u38 38),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2181 106),(R Z5287 u84 84),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3177,Z6118,Z3177,Z3177⟩⟩,⟨⟨(R u106 Z505 106),Z4170,(R Z7108 u98 98),(R u106 Z505 106)⟩,⟨Z1350,(R Z4908 u76 76),Z1350,Z1350⟩,⟨(R u49 Z2514 49),Z5578,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3327,(R Z6311 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R Z721 u94 94),(R Z4414 u124 124),Z7264,(R Z721 u94 94)⟩,⟨(R u30 Z1507 30),(R (R Z5032 u76 76) u112 112),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2673 u36 36),Z5744,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3564,(R Z6560 u98 98),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,Z6618,(R u65 Z24 65)⟩,⟨(R u79 Z751 79),(R Z4506 u124 124),(R Z7330 u118 118),(R u79 Z751 79)⟩,⟨Z1606,(R (R Z5064 u38 38) u84 84),Z1606,Z1606⟩,⟨(R Z2750 u118 118),(R Z5810 u38 38),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z199 1),Z3823,Z6785,(R u1 Z199 1)⟩,⟨(R Z992 u24 24),Z4726,(R Z7648 u98 98),(R Z992 u24 24)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),(R Z5192 u124 124),(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨(R u106 Z3008 106),Z5996,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z380,(R Z4050 u76 76),Z6979,Z380⟩,⟨Z1285,(R Z4836 u124 124),Z1285,Z1285⟩,⟨Z2327,Z5431,Z2327,Z2327⟩,⟨(R u63 Z3233 63),Z6174,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4218 u38 38) u84 84),Z7169,(R Z587 u44 44)⟩,⟨Z1396,(R (R (R Z4935 u76 76) u84 84) u124 124),Z1396,Z1396⟩,⟨(R u113 Z2538 113),(R (R Z5648 u112 112) u124 124),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,Z6416,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3686,Z6700,(R u1 Z41 1)⟩,⟨(R u79 Z786 79),(R Z4546 u124 124),(R Z7386 u118 118),(R u79 Z786 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5109 u107 107),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2840 127),(R (R Z5853 u107 107) u112 112),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3862,(R Z6842 u98 98),(R u65 Z238 65)⟩,⟨Z1075,(R Z4750 u76 76),Z7686,Z1075⟩,⟨(R Z2028 u104 104),(R (R Z5238 u38 38) u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3073,Z6036,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4100 u76 76) u107 107),Z7040,(R u65 Z434 65)⟩,⟨(R u30 Z1301 30),Z4858,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5519 u124 124),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3258 127),Z6222,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4316,Z7194,(R u79 Z657 79)⟩,⟨Z1412,(R (R Z4985 u76 76) u107 107),Z1412,Z1412⟩,⟨(R u113 Z2576 113),Z5686,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3489,Z6458,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,(R Z6729 u118 118),(R u1 Z92 1)⟩,⟨(R Z887 u22 22),(R Z4618 u38 38),Z7433,(R Z887 u22 22)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5135,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z5872 u124 124),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z288,Z3918,Z6889,Z288⟩,⟨(R u88 Z1162 88),(R Z4771 u84 84),(R Z7796 u118 118),(R u88 Z1162 88)⟩,⟨(R Z2107 u42 42),(R (R Z5264 u84 84) u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3139 63),Z6090,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z480,Z4138,Z7070,Z480⟩,⟨Z1329,Z4895,Z1329,Z1329⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5554 u38 38),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),Z6272,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u30 Z691 30),(R Z4364 u124 124),(R Z7236 u118 118),(R u30 Z691 30)⟩,⟨Z1491,(R (R Z5008 u76 76) u112 112),Z1491,Z1491⟩,⟨(R u113 Z2635 113),(R (R Z5723 u38 38) u124 124),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3524,(R Z6536 u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z146,Z3765,(R Z6754 u98 98),Z146⟩,⟨(R Z964 u84 84),(R Z4690 u107 107),(R Z7594 u98 98),(R Z964 u84 84)⟩,⟨Z1905,(R Z5166 u107 107),Z1905,Z1905⟩,⟨(R u113 Z2956 113),Z5958,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4014 u38 38),(R Z6930 u118 118),(R u79 Z331 79)⟩,⟨Z1251,(R Z4809 u112 112),Z1251,Z1251⟩,⟨(R Z2210 u44 44),(R Z5291 u84 84),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u30 Z3186 30),Z6124,(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨(R u15 Z517 15),Z4178,Z7115,(R u15 Z517 15)⟩,⟨Z1369,(R Z4913 u76 76),Z1369,Z1369⟩,⟨(R u49 Z2518 49),(R Z5584 u124 124),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3355,Z6317,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z729 15),Z4426,Z7287,(R u15 Z729 15)⟩,⟨(R u30 Z1516 30),(R (R Z5044 u76 76) u107 107),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2700,(R Z5750 u124 124),Z2700,Z2700⟩,⟨Z3579,(R (R Z6564 u98 98) u118 118),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38809 ok38809)
