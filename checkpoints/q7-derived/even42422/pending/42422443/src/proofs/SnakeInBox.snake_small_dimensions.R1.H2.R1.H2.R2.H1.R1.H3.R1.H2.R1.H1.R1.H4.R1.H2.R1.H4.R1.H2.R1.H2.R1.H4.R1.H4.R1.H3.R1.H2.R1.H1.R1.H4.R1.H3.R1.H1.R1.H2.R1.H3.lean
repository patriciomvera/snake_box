import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s21306 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080971125838446656) (lf 155653) (lf 155653)) (node (lf 30239992635415) (lf 14965932095) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990819) (lf 8707628896098669903892) (lf 1990819) (lf 1990819)) (lf 3211559)) (node (node (lf 10134659219) (lf 14362001424) (lf 10134659219) (lf 10134659219)) (node (lf 1663171) (lf 105014367158308) (lf 1663171) (lf 1663171)) (node (lf 16175194343) (lf 90165322760228) (lf 16175194343) (lf 16175194343)) (lf 3260771)) (node (node (lf 8117288054694580748428) (lf 11677319212) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 133605361377491) (lf 12818366532) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 129749620490288) (lf 16577650871) (lf 16577650871)) (lf 131952334995472)) (node (node (lf 1400875) (lf 8043735274921919152174) (lf 1400875) (lf 1400875)) (node (lf 8389369947) (lf 9002749775282748817420) (lf 8389369947) (lf 8389369947)) (node (lf 1827007) (lf 1098999263142838352) (lf 1827007) (lf 1827007)) (lf 11678277678))) (node (node (node (lf 2617368583) (lf 1135023667417153620) (lf 2617368583) (lf 2617368583)) (node (lf 66524816023577) (lf 1004413776973873164) (lf 66524816023577) (lf 66524816023577)) (node (lf 134156258156708) (lf 990873288056537108) (lf 134156258156708) (lf 134156258156708)) (lf 3522871)) (node (node (lf 116558702747794) (lf 1080980466318344208) (lf 116558702747794) (lf 116558702747794)) (node (lf 5436432453) (lf 1062954526560845862) (lf 5436432453) (lf 5436432453)) (node (lf 16175186156) (lf 91264834371622) (lf 16175186156) (lf 16175186156)) (lf 3277173)) (node (node (lf 1826971) (lf 15033172012) (lf 1826971) (lf 1826971)) (node (lf 64327135043605) (lf 122609640030278) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615675) (lf 990893079265853496) (lf 8389615675) (lf 8389615675)) (lf 131952334995480)) (node (node (lf 59926403964965) (lf 138551351017536) (lf 59926403964965) (lf 59926403964965)) (node (lf 139103053766813) (lf 945832893065068556) (lf 139103053766813) (lf 139103053766813)) (lf 17249050817) (lf 12886237248))) (node (node (node (lf 1155085) (lf 2952986640) (lf 1155085) (lf 1155085)) (node (lf 16845856939) (lf 122605479165972) (lf 16845856939) (lf 16845856939)) (node (lf 8255266891) (lf 1062930883168501780) (lf 8255266891) (lf 8255266891)) (lf 3162439)) (node (node (lf 10330428900450345598996) (lf 131948911886360) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7315628101) (lf 12818350128) (lf 7315628101) (lf 7315628101)) (node (lf 16846315699) (lf 93465468338218) (lf 16846315699) (lf 16846315699)) (lf 3539325)) (node (node (lf 12953329821) (lf 1116998268757737516) (lf 12953329821) (lf 12953329821)) (node (lf 16577650899) (lf 14966128720) (lf 16577650899) (lf 16577650899)) (node (lf 14020102025499227553884) (lf 111057654333508) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 954870333855924252)) (node (node (lf 131403384971431) (lf 138553095848026) (lf 131403384971431) (lf 131403384971431)) (node (lf 1827035) (lf 990868890010025996) (lf 1827035) (lf 1827035)) (lf 3293453) (lf 878304194132918326))) (node (node (node (lf 5301985295) (lf 113254932512784) (lf 5301985295) (lf 5301985295)) (node (lf 516143) (lf 860280998322323492) (lf 516143) (lf 516143)) (node (lf 8389500973) (lf 90165322580004) (lf 8389500973) (lf 8389500973)) (lf 3539287)) (node (node (lf 51129505521685) (lf 1080981565829988376) (lf 51129505521685) (lf 51129505521685)) (node (lf 6510223439) (lf 122607492530226) (lf 6510223439) (lf 6510223439)) (node (lf 1135043461982863572) (lf 111055641018416) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 1335312)) (node (node (lf 10773348923200854310916) (lf 100067235512366) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 121510733439179) (lf 6051198665889813790732) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 129749620490310) (lf 1007727) (lf 1007727)) (lf 105564055535660)) (node (node (lf 62126769446929) (lf 9298276011418640646208) (lf 62126769446929) (lf 62126769446929)) (node (lf 843843) (lf 1098955282677628940) (lf 843843) (lf 843843)) (lf 3440925) (lf 981886984287633466)))) (node (node (node (node (lf 1204363) (lf 954876383787122766) (lf 1204363) (lf 1204363)) (node (lf 93696104730989123407757334) (lf 1004392886252634124) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852597349) (lf 81368558469140) (lf 7852597349) (lf 7852597349)) (lf 3375405)) (node (node (lf 12013723795) (lf 16643981328) (lf 12013723795) (lf 12013723795)) (node (lf 11953940565910645915652) (lf 1099000915631702052) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911023) (lf 1098968476817162276) (lf 16040911023) (lf 16040911023)) (lf 3211625)) (node (node (lf 221207) (lf 981880382318559276) (lf 221207) (lf 221207)) (node (lf 8929206032956583854226) (lf 14965932100) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528306077753) (lf 120953259130928) (lf 66528306077753) (lf 66528306077753)) (lf 138551552344080)) (node (node (lf 90068884478223274941366282) (lf 131953610063926) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 68725987057749) (lf 8707610877302113878028) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067569) (lf 9003002015344788996178) (lf 8658067569) (lf 8658067569)) (lf 878304193596047406))) (node (node (node (lf 2885787659) (lf 1135024766928781398) (lf 2885787659) (lf 2885787659)) (node (lf 16711688377) (lf 1004423672578670604) (lf 16711688377) (lf 16711688377)) (node (lf 7047274535) (lf 909808493958610964) (lf 7047274535) (lf 7047274535)) (lf 3350935)) (node (node (lf 1677910023) (lf 85764859985944) (lf 1677910023) (lf 1677910023)) (node (lf 6241738821) (lf 122606955397162) (lf 6241738821) (lf 6241738821)) (node (lf 1990771) (lf 1062940778772955174) (lf 1990771) (lf 1990771)) (lf 3375481)) (node (node (lf 8191210140627507527822) (lf 864791188308672556) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14295916693) (lf 129757338239046) (lf 14295916693) (lf 14295916693)) (node (lf 8255266875) (lf 101162049732664) (lf 8255266875) (lf 8255266875)) (lf 89620667007004)) (node (node (lf 59926672416781) (lf 131955220676686) (lf 59926672416781) (lf 59926672416781)) (node (lf 139103053717661) (lf 1098955282677366796) (lf 139103053717661) (lf 139103053717661)) (lf 17248952513) (lf 14228414548))) (node (node (node (lf 3020136461) (lf 113254932348944) (lf 3020136461) (lf 3020136461)) (node (lf 16980074653) (lf 122605479264276) (lf 16980074653) (lf 16980074653)) (node (lf 16846266603) (lf 747687702660694052) (lf 16846266603) (lf 16846266603)) (lf 3457357)) (node (node (lf 6107144219) (lf 864786790262095896) (lf 6107144219) (lf 6107144219)) (node (lf 12249124504285802479684) (lf 12818448432) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 66528306159701) (lf 828760191729549360) (lf 66528306159701) (lf 66528306159701)) (lf 3441023)) (node (node (lf 303139) (lf 1117005965339246636) (lf 303139) (lf 303139)) (node (lf 1843415) (lf 129757338239056) (lf 1843415) (lf 1843415)) (node (lf 141304224719085) (lf 6979977284) (lf 141304224719085) (lf 141304224719085)) (lf 1008895937198424092)) (node (node (lf 1071961176664260750) (lf 136355548954736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12987084341976450695248) (lf 76971183226892) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3457297) (lf 981891933365026870))) (node (node (node (lf 113261375774858) (lf 131948911886352) (lf 113261375774858) (lf 113261375774858)) (node (lf 1564847) (lf 860288694903832612) (lf 1564847) (lf 1564847)) (node (lf 1135039063399416036) (lf 1098968476816900132) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473755)) (node (node (lf 10478164980977407000588) (lf 1008892084880769052) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 53331750412305) (lf 1062954527366152242) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147479) (lf 6979878960) (lf 8121147479) (lf 8121147479)) (lf 107214597963792)) (node (node (lf 56628540203047) (lf 116559910174766) (lf 56628540203047) (lf 56628540203047)) (node (lf 8191345281055680184474) (lf 666609715362562060) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 111057654382666) (lf 2105583) (lf 2105583)) (lf 116561319460908)) (node (node (lf 32439284424723) (lf 9150593980134220103758) (lf 32439284424723) (lf 32439284424723)) (node (lf 1925349) (lf 1062926485121990668) (lf 1925349) (lf 1925349)) (lf 3359007) (lf 1080971125435793466)))) (node (node (node (node (lf 1597587) (lf 1008919579315667022) (lf 1597587) (lf 1597587)) (node (lf 9076653869361651925158) (lf 860285394758287372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7315693637) (lf 990873288056373268) (lf 7315693637) (lf 7315693637)) (lf 3506479)) (node (node (lf 1220629) (lf 954868679756480528) (lf 1220629) (lf 1220629)) (node (lf 1663051) (lf 122606687125542) (lf 1663051) (lf 1663051)) (node (lf 62129856913457) (lf 9003074047650059616292) (lf 62129856913457) (lf 62129856913457)) (lf 3285391)) (node (node (lf 1319067) (lf 1135002771930857516) (lf 1319067) (lf 1319067)) (node (lf 64327672045651) (lf 12818645060) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130805) (lf 1099008059235991600) (lf 16712130805) (lf 16712130805)) (lf 1335320)) (node (node (lf 1053944579064422562) (lf 136351925076026) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 68725987057693) (lf 765688907835981836) (lf 68725987057693) (lf 68725987057693)) (lf 8658034785) (lf 963877534318641198))) (node (node (node (lf 10403029131) (lf 1135026963804553306) (lf 10403029131) (lf 10403029131)) (node (lf 67623924949035) (lf 1098983321835044876) (lf 67623924949035) (lf 67623924949035)) (node (lf 16577781927) (lf 9002920916466635718676) (lf 16577781927) (lf 16577781927)) (lf 3506497)) (node (node (lf 12282159251) (lf 360472) (lf 12282159251) (lf 12282159251)) (node (lf 6241738765) (lf 990896932791222314) (lf 6241738765) (lf 6241738765)) (node (lf 7718199347) (lf 93463186374698) (lf 7718199347) (lf 7718199347)) (lf 3506553)) (node (node (lf 4362346525) (lf 1080963973643681836) (lf 4362346525) (lf 4362346525)) (node (lf 14832803989) (lf 1004423676739420234) (lf 14832803989) (lf 14832803989)) (node (lf 16980599003) (lf 8707854095871248138296) (lf 16980599003) (lf 16980599003)) (lf 13087506460)) (node (node (lf 1433647) (lf 131955623329876) (lf 1433647) (lf 1433647)) (node (lf 1135028616763703452) (lf 828739302619283468) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3219847) (lf 15033720928))) (node (node (node (lf 1155210) (lf 10469212176) (lf 1155210) (lf 1155210)) (node (lf 138551351525532) (lf 105013293416468) (lf 138551351525532) (lf 138551351525532)) (node (lf 16040943787) (lf 765702101975515172) (lf 16040943787) (lf 16040943787)) (lf 3457359)) (node (node (lf 12550643867) (lf 14227767320) (lf 12550643867) (lf 12550643867)) (node (lf 61028197556295) (lf 122610311200816) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250566740) (lf 101159633616944) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 10938941456)) (node (node (lf 1351843) (lf 1135023662652096556) (lf 1351843) (lf 1351843)) (node (lf 2040021) (lf 120959097700444) (lf 2040021) (lf 2040021)) (node (lf 16980549869) (lf 1098993765584617540) (lf 16980549869) (lf 16980549869)) (lf 1135014318951071772)) (node (node (lf 26941189365777) (lf 8855301946572114755638) (lf 26941189365777) (lf 26941189365777)) (node (lf 12987084341976450596896) (lf 7748542315054057996300) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3293461) (lf 1116999922186387510))) (node (node (node (lf 82209907429036952849072140) (lf 1008901980485435408) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11806492703664705503264) (lf 122606552924196) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 138554371817700) (lf 8707691955289546227748) (lf 138554371817700) (lf 138554371817700)) (lf 3375457)) (node (node (lf 88521223348365) (lf 116558702215196) (lf 88521223348365) (lf 88521223348365)) (node (lf 7583965201) (lf 105015709057080) (lf 7583965201) (lf 7583965201)) (node (lf 7986667575) (lf 6979895344) (lf 7986667575) (lf 7986667575)) (lf 107215269134352)) (node (node (lf 12282355879) (lf 138550143057966) (lf 12282355879) (lf 12282355879)) (node (lf 1810525) (lf 9002677717688710758412) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 8707809069770579001418) (lf 2056431) (lf 2056431)) (lf 119859854393388)) (node (node (lf 102816619585683) (lf 9298239996915272777818) (lf 102816619585683) (lf 102816619585683)) (node (lf 1925351) (lf 6789140490831622602772) (lf 1925351) (lf 1925351)) (lf 3522847) (lf 927848738507571264)))) (node (node (node (node (lf 4630618117) (lf 1135020368882270286) (lf 4630618117) (lf 4630618117)) (node (lf 1515577) (lf 105012756250636) (lf 1515577) (lf 1515577)) (node (lf 6778560549) (lf 828743700665794580) (lf 6778560549) (lf 6778560549)) (lf 3277107)) (node (node (lf 117108525670547) (lf 1135012667535654928) (lf 117108525670547) (lf 117108525670547)) (node (lf 981897982089117834) (lf 1004418176765280294) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 70926084153393) (lf 91266444820518) (lf 70926084153393) (lf 70926084153393)) (lf 3506545)) (node (node (lf 1826977) (lf 13825065004) (lf 1826977) (lf 1826977)) (node (lf 64327135158293) (lf 134153237332036) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249018041) (lf 101160439021624) (lf 17249018041) (lf 17249018041)) (lf 113262784528408)) (node (node (lf 26941055131685) (lf 119859653066816) (lf 26941055131685) (lf 26941055131685)) (node (lf 139103322218715) (lf 828739301008605196) (lf 139103322218715) (lf 139103322218715)) (lf 8657838145) (lf 12215148598))) (node (node (node (lf 13624270987) (lf 1135030262339436640) (lf 13624270987) (lf 13624270987)) (node (lf 11585104751532957843482) (lf 105013292957716) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1621361843598311524) (lf 1062930883168305172) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3195205)) (node (node (lf 31337759301653) (lf 116553870049304) (lf 31337759301653) (lf 31337759301653)) (node (lf 5436383245) (lf 105015306240048) (lf 5436383245) (lf 5436383245)) (node (lf 16443662515) (lf 828755794488393770) (lf 16443662515) (lf 16443662515)) (lf 3391869)) (node (node (lf 6509830169) (lf 927847081589604396) (lf 6509830169) (lf 6509830169)) (node (lf 1761367) (lf 1099000918181838922) (lf 1761367) (lf 1761367)) (node (lf 70926889558125) (lf 134148203790404) (lf 70926889558125) (lf 70926889558125)) (lf 864780749122306076)) (node (node (lf 91277957943850287122169870) (lf 136353804124246) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 778331) (lf 9002839847275296391180) (lf 778331) (lf 778331)) (lf 3326211) (lf 16107044931))) (node (node (node (lf 3154255887) (lf 95660598984720) (lf 3154255887) (lf 3154255887)) (node (lf 1564735) (lf 1098983322371915796) (lf 1564735) (lf 1564735)) (node (lf 7315742765) (lf 801730896981262372) (lf 7315742765) (lf 7315742765)) (lf 3359063)) (node (node (lf 12550627467) (lf 1080963973643681816) (lf 12550627467) (lf 12550627467)) (node (lf 130856783569098) (lf 134153237332016) (lf 130856783569098) (lf 130856783569098)) (node (lf 139104933028053) (lf 990893079265738800) (lf 139104933028053) (lf 139104933028053)) (lf 10939105296)) (node (node (lf 1351717) (lf 1080987063388209196) (lf 1351717) (lf 1351717)) (node (lf 51133398278219) (lf 129755190755432) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 134148204068932) (lf 1056891) (lf 1056891)) (lf 100066497314860)) (node (node (lf 62125695688721) (lf 8265096213702441074752) (lf 62125695688721) (lf 62125695688721)) (node (lf 843877) (lf 945832893065330700) (lf 843877) (lf 843877)) (lf 3424537) (lf 927843788759089210))) (node (node (node (lf 3422724115) (lf 12482723856) (lf 3422724115) (lf 3422724115)) (node (lf 1597507) (lf 122606553006116) (lf 1597507) (lf 1597507)) (node (lf 7584211023) (lf 990882084149559332) (lf 7584211023) (lf 7584211023)) (lf 3490145)) (node (node (lf 10537312397) (lf 8265096193911231774748) (lf 10537312397) (lf 10537312397)) (node (lf 102158438002440724053245970) (lf 1004423675531460664) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130743) (lf 1062960569982206000) (lf 16712130743) (lf 16712130743)) (lf 117660831105040)) (node (node (lf 1368229) (lf 8265006131814288850990) (lf 1368229) (lf 1368229)) (node (lf 53332555816989) (lf 738667309266403340) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023647) (lf 9003074068540780544074) (lf 2023647) (lf 2023647)) (lf 131948912074796)) (node (node (lf 1089971177395601554) (lf 9298276037806919712880) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990891) (lf 8117306064141126238228) (lf 1990891) (lf 1990891)) (lf 3260709) (lf 981891934036115520))))) (node (node (node (node (node (lf 90119) (lf 1116999922857476160) (lf 90119) (lf 90119)) (node (lf 65424633258023) (lf 860268902083624972) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929278100447367282850) (lf 9002776801278559600660) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309863)) (node (node (lf 10403094675) (lf 14630469648) (lf 10403094675) (lf 10403094675)) (node (lf 1728707) (lf 1062954526426628132) (lf 1728707) (lf 1728707)) (node (lf 16175194319) (lf 990882084149657636) (lf 16175194319) (lf 16175194319)) (lf 3309923)) (node (node (lf 270363) (lf 819750793317302316) (lf 270363) (lf 270363)) (node (lf 8929206034056162730178) (lf 14965850180) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9150697582724241866934) (lf 134148203872304) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 131954482479120)) (node (node (lf 32438747504683) (lf 105565330604086) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241869853) (lf 6789149493632830849036) (lf 6241869853) (lf 6241869853)) (node (lf 9445859000902036996286) (lf 129749620686928) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 11677491246))) (node (node (node (lf 4764852231) (lf 981902379597906006) (lf 4764852231) (lf 4764852231)) (node (lf 12953526455) (lf 122604942393356) (lf 12953526455) (lf 12953526455)) (node (lf 1892455) (lf 1098959680724041748) (lf 1892455) (lf 1892455)) (lf 3359035)) (node (node (lf 14228357269) (lf 1080987063388209168) (lf 14228357269) (lf 14228357269)) (node (lf 6241787979) (lf 1062972118746890278) (lf 6241787979) (lf 6241787979)) (node (lf 140753663541484) (lf 91266444984358) (lf 140753663541484) (lf 140753663541484)) (lf 3309941)) (node (node (lf 1237135) (lf 16107044908) (lf 1237135) (lf 1237135)) (node (lf 12544308438262509879316) (lf 122610311200838) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8255332443) (lf 909828285167910968) (lf 8255332443) (lf 8255332443)) (lf 131954482479128)) (node (node (lf 59926403964941) (lf 116562057658446) (lf 59926403964941) (lf 59926403964941)) (node (lf 139103322218709) (lf 990868890009862156) (lf 139103322218709) (lf 139103322218709)) (lf 17249018097) (lf 13087801408))) (node (node (node (lf 24740957921293) (lf 95660598820880) (lf 24740957921293) (lf 24740957921293)) (node (lf 9224227823600260169882) (lf 122605479182356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8255266859) (lf 1098959680724336660) (lf 8255266859) (lf 8255266859)) (lf 3293511)) (node (node (lf 1261038684137005078) (lf 136347495268376) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 6241689613) (lf 14965833776) (lf 6241689613) (lf 6241689613)) (node (lf 16309182643) (lf 1062942977796210730) (lf 16309182643) (lf 16309182643)) (lf 3359103)) (node (node (lf 15100813469) (lf 963883575726948396) (lf 15100813469) (lf 15100813469)) (node (lf 14430134423) (lf 129749620490303) (lf 14430134423) (lf 14430134423)) (node (lf 14020102025498824900700) (lf 1062960569982206020) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 963877533110681628)) (node (node (lf 131403384971407) (lf 131956428636256) (lf 131403384971407) (lf 131403384971407)) (node (lf 1827031) (lf 76972793823244) (lf 1827031) (lf 1827031)) (lf 3375377) (lf 878307492667850806))) (node (node (node (lf 11745222795) (lf 116553870049296) (lf 11745222795) (lf 11745222795)) (node (lf 1581247) (lf 105014366699556) (lf 1581247) (lf 1581247)) (node (lf 110016824881924623630630956) (lf 990882084149395492) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3359067)) (node (node (lf 10477894764999764770828) (lf 1080983764853276696) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 7583965263) (lf 1004418177570586674) (lf 7583965263) (lf 7583965263)) (node (lf 1117027414004498644) (lf 5369266224) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 548880)) (node (node (lf 15302172834) (lf 102266258800686) (lf 15302172834) (lf 15302172834)) (node (lf 121510733439131) (lf 666609713886167052) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138689183988937637950) (lf 1098999263142838342) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 107215269134380)) (node (node (lf 11215908654132681342992) (lf 8855392031758801862734) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 843811) (lf 8117513225325939146764) (lf 843811) (lf 843811)) (lf 3473693) (lf 981891933633462330)))) (node (node (node (node (lf 1335435) (lf 963883583041880142) (lf 1335435) (lf 1335435)) (node (lf 101717107957911) (lf 1004393985764278284) (lf 101717107957911) (lf 101717107957911)) (node (lf 7047258181) (lf 909808493555744788) (lf 7047258181) (lf 7047258181)) (lf 3457325)) (node (node (lf 14161207443) (lf 16912449552) (lf 14161207443) (lf 14161207443)) (node (lf 12027736550504854511682) (lf 105014500917286) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040714415) (lf 8117513238520078680100) (lf 16040714415) (lf 16040714415)) (lf 3309929)) (node (node (lf 221199) (lf 1008901980485435436) (lf 221199) (lf 221199)) (node (lf 8929206034056095482002) (lf 115461539381316) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515496) (lf 1062970465587003440) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 10939105304)) (node (node (lf 90068884532266470469812234) (lf 136351656640566) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53332555767837) (lf 765688905688498188) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067553) (lf 9003074078436385194076) (lf 8658067553) (lf 8658067553)) (lf 864786790463569966))) (node (node (node (lf 2885804043) (lf 1008926174237950042) (lf 2885804043) (lf 2885804043)) (node (lf 136352328261814) (lf 105012756545548) (lf 136352328261814) (lf 136352328261814)) (node (lf 7449927719) (lf 7748542319452104507412) (lf 7449927719) (lf 7449927719)) (lf 3408193)) (node (node (lf 3691192343) (lf 864776894657298456) (lf 3691192343) (lf 3691192343)) (node (lf 7315480645) (lf 860285396771553322) (lf 7315480645) (lf 7315480645)) (node (lf 7852679251) (lf 9003001991155533185062) (lf 7852679251) (lf 7852679251)) (lf 3408249)) (node (node (lf 1318945) (lf 927841584031383596) (lf 1318945) (lf 1318945)) (node (lf 134705007206611) (lf 134153237332038) (lf 134705007206611) (lf 134705007206611)) (node (lf 8255135803) (lf 1062950674377605176) (lf 8255135803) (lf 8255135803)) (lf 107212853051420)) (node (node (lf 59926403915789) (lf 136353267253326) (lf 59926403915789) (lf 59926403915789)) (node (lf 1135030266232520916) (lf 6789203536828359393292) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 17248821441) (lf 14228676692))) (node (node (node (lf 80999653353768227677749252) (lf 123151744958480) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16980123805) (lf 945860935041040404) (lf 16980123805) (lf 16980123805)) (node (lf 15906726091) (lf 765702099828031524) (lf 15906726091) (lf 15906726091)) (lf 3359055)) (node (node (lf 6107389979) (lf 12214255640) (lf 6107389979) (lf 6107389979)) (node (lf 12249124504285802479628) (lf 115461539381296) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 68727597867093) (lf 97861098684464) (lf 68727597867093) (lf 68727597867093)) (lf 3473791)) (node (node (lf 319523) (lf 981901273039798316) (lf 319523) (lf 319523)) (node (lf 2040023) (lf 134155384815696) (lf 2040023) (lf 2040023)) (node (lf 17249050861) (lf 129749620490308) (lf 17249050861) (lf 17249050861)) (lf 1008913529384468508)) (node (node (lf 1071961176664227982) (lf 138554572243056) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12986944728738600452128) (lf 1062926485121712140) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3490065) (lf 1008913531129298998))) (node (node (node (lf 26939175854093) (lf 136347495268368) (lf 26939175854093) (lf 26939175854093)) (node (lf 1581121) (lf 105014366863396) (lf 1581121) (lf 1581121)) (node (lf 1135039063399416036) (lf 828752495953510436) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490139)) (node (node (lf 10478164982626875768844) (lf 1134992876326191132) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 62127843434513) (lf 1062972119552196658) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147447) (lf 129749620391984) (lf 8121147447) (lf 8121147447)) (lf 102265520603152)) (node (node (lf 10847144912193109418018) (lf 123156980039726) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 9224371956933029675162) (lf 666609716033650700) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 1062960569982255178) (lf 2105567) (lf 2105567)) (lf 117658683621420)) (node (node (lf 63225878470707) (lf 9150666037728258162766) (lf 63225878470707) (lf 63225878470707)) (node (lf 1990885) (lf 9003074034455920082956) (lf 1990885) (lf 1990885)) (lf 3408159) (lf 1135009371618508858)))) (node (node (node (node (lf 106663500726410) (lf 1080977171206242382) (lf 106663500726410) (lf 106663500726410)) (node (lf 9076653869361651925142) (lf 1004400582834143244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315693605) (lf 1062930883168043028) (lf 7315693605) (lf 7315693605)) (lf 3244337)) (node (node (lf 46731190542357) (lf 1008911876090232848) (lf 46731190542357) (lf 46731190542357)) (node (lf 6107553867) (lf 105014501097510) (lf 6107553867) (lf 6107553867)) (node (lf 62129722695761) (lf 91264028901414) (lf 62129722695761) (lf 62129722695761)) (lf 3375473)) (node (node (lf 1319063) (lf 12214255660) (lf 1319063) (lf 1319063)) (node (lf 51132995624981) (lf 14966128708) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130745) (lf 9003001997752602951730) (lf 16712130745) (lf 16712130745)) (lf 1597464)) (node (node (lf 1053937981793255562) (lf 113262583201856) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8389369941) (lf 765688909446594572) (lf 8389369941) (lf 8389369941)) (lf 8658034753) (lf 981891932828155950))) (node (node (node (lf 11476770955) (lf 1135026965952036954) (lf 11476770955) (lf 11476770955)) (node (lf 67623924949019) (lf 1099000914021089292) (lf 67623924949019) (lf 67623924949019)) (node (lf 13282196226605860044900) (lf 945837291111841812) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522881)) (node (node (lf 14429642899) (lf 100059182366744) (lf 14429642899) (lf 14429642899)) (node (lf 7315480589) (lf 105014769811498) (lf 7315480589) (lf 7315480589)) (node (lf 16577896691) (lf 93463857463338) (lf 16577896691) (lf 16577896691)) (lf 3187075)) (node (node (lf 6509830173) (lf 1116992771199516716) (lf 6509830173) (lf 6509830173)) (node (lf 16443416725) (lf 122609103339594) (lf 16443416725) (lf 16443416725)) (node (lf 16980598971) (lf 1062950674377801784) (lf 16980598971) (lf 16980598971)) (lf 878301993364799516)) (node (node (lf 26941189349415) (lf 136353669906516) (lf 26941189349415) (lf 26941189349415)) (node (lf 1135030266232471708) (lf 8117396131735627300876) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3260675) (lf 15033983072))) (node (node (node (lf 10470137994) (lf 864776894657298448) (lf 10470137994) (lf 10470137994)) (node (lf 138551351525532) (lf 1062954525352886292) (lf 138551351525532) (lf 138551351525532)) (node (lf 15772246187) (lf 765702103586127908) (lf 15772246187) (lf 15772246187)) (lf 3490127)) (node (node (lf 14698127515) (lf 15033171992) (lf 14698127515) (lf 14698127515)) (node (lf 43435743043599) (lf 12818645040) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028083) (lf 909828284765110320) (lf 139104933028083) (lf 139104933028083)) (lf 13086425104)) (node (node (lf 1368227) (lf 1117010363385823276) (lf 1368227) (lf 1368227)) (node (lf 2040033) (lf 1062972122370768988) (lf 2040033) (lf 2040033)) (node (lf 16980549853) (lf 1062970465587003460) (lf 16980549853) (lf 16980549853)) (lf 107214061027372)) (node (node (lf 62125695688749) (lf 8043735281518988918842) (lf 62125695688749) (lf 62125695688749)) (node (lf 17248821469) (lf 8117477196528920117260) (lf 17248821469) (lf 17248821469)) (lf 3326229) (lf 1135014320695902262))) (node (node (node (lf 10035389090458612408334) (lf 1080959575597105168) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 96718788228421268019740704) (lf 909832139095752740) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 138554573168868) (lf 9002839860469435924516) (lf 138554573168868) (lf 138554573168868)) (lf 3408225)) (node (node (lf 10805813397) (lf 123155772080156) (lf 10805813397) (lf 10805813397)) (node (lf 62128917192721) (lf 122607895101496) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130803) (lf 111056043720752) (lf 16712130803) (lf 16712130803)) (lf 113260637044752)) (node (node (lf 15503581351) (lf 6863008546213539004462) (lf 15503581351) (lf 15503581351)) (node (lf 53332555817045) (lf 6272631652368769122316) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056415) (lf 9002956974950468698186) (lf 2056415) (lf 2056415)) (lf 123156241842220)) (node (node (lf 133603213631667) (lf 9298276025712291807322) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990887) (lf 738671707312914452) (lf 1990887) (lf 1990887)) (lf 3178789) (lf 954870336271843392)))) (node (node (node (node (lf 2483200005) (lf 981901280086278228) (lf 2483200005) (lf 2483200005)) (node (lf 35737953558553) (lf 122604942295052) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443613413) (lf 8117396136133673811988) (lf 16443613413) (lf 16443613413)) (lf 3326259)) (node (node (lf 10470203538) (lf 954876376337989648) (lf 10470203538) (lf 10470203538)) (node (lf 1053955576127045770) (lf 1004423674323501094) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129454063665) (lf 828753595465138214) (lf 62129454063665) (lf 62129454063665)) (lf 3539313)) (node (node (lf 1269911) (lf 14227767340) (lf 1269911) (lf 1269911)) (node (lf 64327672045637) (lf 122609103093830) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410315284664) (lf 990893079265837112) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 117658683621400)) (node (node (lf 26941055131661) (lf 123158187999296) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709890977949) (lf 76970377740300) (lf 123709890977949) (lf 123709890977949)) (lf 17249050873) (lf 13087719478))) (node (node (node (lf 11476885643) (lf 1135030264486920288) (lf 11476885643) (lf 11476885643)) (node (lf 12550824107) (lf 860285395295158292) (lf 12550824107) (lf 12550824107)) (node (lf 1925227) (lf 1098959680724140052) (lf 1925227) (lf 1925227)) (lf 3260741)) (node (node (lf 31338296188949) (lf 117653515894808) (lf 31338296188949) (lf 31338296188949)) (node (lf 7315628113) (lf 122607492284464) (lf 7315628113) (lf 7315628113)) (node (lf 16577880275) (lf 828755795293700138) (lf 16577880275) (lf 16577880275)) (lf 3416479)) (node (node (lf 4362346513) (lf 954868679756480556) (lf 4362346513) (lf 4362346513)) (node (lf 47834326425623) (lf 122609640030288) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329366109) (lf 111056043720772) (lf 68727329366109) (lf 68727329366109)) (lf 878307490923020316)) (node (node (lf 91277957943850287122137102) (lf 123159932829786) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 778327) (lf 909804095509397516) (lf 778327) (lf 778327)) (lf 3350935) (lf 16107724912))) (node (node (node (lf 5301739535) (lf 360464) (lf 5301739535) (lf 5301739535)) (node (lf 532543) (lf 1098959680724262932) (lf 532543) (lf 532543)) (node (lf 8389533805) (lf 828752495148138532) (lf 8389533805) (lf 8389533805)) (lf 3408215)) (node (node (lf 14698373275) (lf 1008911876090232856) (lf 14698373275) (lf 14698373275)) (node (lf 122059683872910) (lf 134155384815664) (lf 122059683872910) (lf 122059683872910)) (node (lf 139104664461525) (lf 1062950674377408560) (lf 139104664461525) (lf 139104664461525)) (lf 13086588944)) (node (node (lf 1315106069726666786) (lf 1117024657037197356) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 67626072629275) (lf 129757338239080) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056887) (lf 1099008059235991620) (lf 1056887) (lf 1056887)) (lf 107214597963820)) (node (node (lf 35737416605713) (lf 8855392024062220468288) (lf 35737416605713) (lf 35737416605713)) (node (lf 942181) (lf 990868890010124300) (lf 942181) (lf 942181)) (lf 3490073) (lf 927848738104918074))) (node (node (node (lf 5570207763) (lf 12885426192) (lf 5570207763) (lf 5570207763)) (node (lf 565315) (lf 945860936114782244) (lf 565315) (lf 565315)) (node (lf 7584210991) (lf 90166933356580) (lf 7584210991) (lf 7584210991)) (lf 3514795)) (node (node (lf 121506572181645) (lf 8855392004271011168284) (lf 121506572181645) (lf 121506572181645)) (node (lf 102158438020455122562727954) (lf 105015709335608) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 115454224498736) (lf 16577880279) (lf 16577880279)) (lf 119859854393360)) (node (node (lf 1515687) (lf 8855301942174068244526) (lf 1515687) (lf 1515687)) (node (lf 6241869909) (lf 738667310071709708) (lf 6241869909) (lf 6241869909)) (node (lf 2023615) (lf 990907372917112912) (lf 2023615) (lf 2023615)) (lf 136350381572140)) (node (node (lf 1089973376418857106) (lf 122606687084582) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1925315) (lf 8707601874500905631764) (lf 1925315) (lf 1925315)) (lf 3309861) (lf 1008911880586788928))))) (node (node (node (node (node (lf 155655) (lf 1135012670153392192) (lf 155655) (lf 155655)) (node (lf 93694038668630720082395158) (lf 1004384090159480844) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1876069) (lf 828743699055116308) (lf 1876069) (lf 1876069)) (lf 3326247)) (node (node (lf 12013707411) (lf 15033171984) (lf 12013707411) (lf 12013707411)) (node (lf 6778691653) (lf 1062972118612672548) (lf 6778691653) (lf 6778691653)) (node (lf 16175194287) (lf 90166933454884) (lf 16175194287) (lf 16175194287)) (lf 3342691)) (node (node (lf 270359) (lf 864786790262095916) (lf 270359) (lf 270359)) (node (lf 8043744303020015894674) (lf 111063492804676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039929) (lf 990907372917112880) (lf 2039929) (lf 2039929)) (lf 136350381572112)) (node (node (lf 32438747488267) (lf 116560447045686) (lf 32438747488267) (lf 32438747488267)) (node (lf 68725718605853) (lf 747674508521160716) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 1099008059235991632) (lf 2105473) (lf 2105473)) (lf 13087653934))) (node (node (node (lf 4765048839) (lf 1008923977362178134) (lf 4765048839) (lf 4765048839)) (node (lf 136902151184567) (lf 1004418175020449804) (lf 136902151184567) (lf 136902151184567)) (node (lf 7986815079) (lf 81369229738004) (lf 7986815079) (lf 7986815079)) (lf 3391803)) (node (node (lf 1237015) (lf 1117015860944044048) (lf 1237015) (lf 1237015)) (node (lf 7315529803) (lf 1099000915765919782) (lf 7315529803) (lf 7315529803)) (node (lf 17181843694) (lf 1062940778772856870) (lf 17181843694) (lf 17181843694)) (lf 3342709)) (node (node (lf 1826967) (lf 16643981356) (lf 1826967) (lf 1826967)) (node (lf 14832804051) (lf 12818645062) (lf 14832804051) (lf 14832804051)) (node (lf 8255332411) (lf 8707773031077955321912) (lf 8255332411) (lf 8255332411)) (lf 136352529055768)) (node (node (lf 26941055082509) (lf 117661569302606) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709890928797) (lf 76972793659404) (lf 123709890928797) (lf 123709890928797)) (lf 17249018049) (lf 13825761358))) (node (node (node (lf 1946296333) (lf 196624) (lf 1946296333) (lf 1946296333)) (node (lf 12953542813) (lf 909832138022010900) (lf 12953542813) (lf 12953542813)) (node (lf 7181262891) (lf 9003074038853966594068) (lf 7181262891) (lf 7181262891)) (lf 3375437)) (node (node (lf 1269787) (lf 138546786959384) (lf 1269787) (lf 1269787)) (node (lf 7315431437) (lf 14965850160) (lf 7315431437) (lf 7315431437)) (node (lf 9224480056519836713138) (lf 9003001993354556440618) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3383707)) (node (node (lf 15101075617) (lf 1008919572671741996) (lf 15101075617) (lf 15101075617)) (node (lf 1108007568553951382) (lf 129755190755408) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067245805) (lf 1098989367538040900) (lf 139105067245805) (lf 139105067245805)) (lf 981874339434151964)) (node (node (lf 855780147877691534) (lf 136354475212896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1827023) (lf 1062926485121695756) (lf 1827023) (lf 1827023)) (lf 3408145) (lf 927848737836482614))) (node (node (node (lf 13892706443) (lf 117653515894800) (lf 13892706443) (lf 13892706443)) (node (lf 1564859) (lf 122606552743972) (lf 1564859) (lf 1564859)) (node (lf 139104396091627) (lf 90166933192740) (lf 139104396091627) (lf 139104396091627)) (lf 3391835)) (node (node (lf 10478164982626875818004) (lf 10469343260) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5436465169) (lf 990896933328093234) (lf 5436465169) (lf 5436465169)) (node (lf 1135041812513980628) (lf 115454224400432) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1597456)) (node (node (lf 1368103) (lf 105564793733166) (lf 1368103) (lf 1368103)) (node (lf 138003542139035) (lf 6789068428839538032652) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105595) (lf 945866977925791818) (lf 2105595) (lf 2105595)) (lf 113260637044780)) (node (node (lf 11216124835161333678124) (lf 8265123242996786741326) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 106994141370981130044981282) (lf 8707854071681992327180) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490077) (lf 1008908582051905594)))) (node (node (node (node (lf 1597579) (lf 981897981551394894) (lf 1597579) (lf 1597579)) (node (lf 100617327796375) (lf 860280996711710732) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258149) (lf 81369229557780) (lf 7047258149) (lf 7047258149)) (lf 3359023)) (node (node (lf 14161240211) (lf 1080963973643681808) (lf 14161240211) (lf 14161240211)) (node (lf 12027736546106338197510) (lf 1004400584578973734) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8855513644349823500462) (lf 1062939679261524004) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342697)) (node (node (lf 188431) (lf 1080959575597105196) (lf 188431) (lf 188431)) (node (lf 1744981) (lf 120959097602116) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259515448) (lf 1098999263142838320) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 13086588952)) (node (node (lf 102816082649227) (lf 116560715481146) (lf 102816082649227) (lf 102816082649227)) (node (lf 8389402717) (lf 6789167508031340363788) (lf 8389402717) (lf 8389402717)) (node (lf 8658067521) (lf 1099008059235991656) (lf 8658067521) (lf 8658067521)) (lf 927848737299611694))) (node (node (node (lf 5033517067) (lf 1008926176385433690) (lf 5033517067) (lf 5033517067)) (node (lf 1531963) (lf 122604942589964) (lf 1531963) (lf 1531963)) (node (lf 6912794663) (lf 8117477200926966628372) (lf 6912794663) (lf 6912794663)) (lf 3440961)) (node (node (lf 5838675991) (lf 1080949679992307736) (lf 5838675991) (lf 5838675991)) (node (lf 5033730061) (lf 105014769516586) (lf 5033730061) (lf 5033730061)) (node (lf 7852679219) (lf 828755793683021866) (lf 7852679219) (lf 7852679219)) (lf 3424633)) (node (node (lf 2214830105) (lf 954863182198259756) (lf 2214830105) (lf 2214830105)) (node (lf 121510330785941) (lf 134155384815686) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599027) (lf 1098979471933440056) (lf 16980599027) (lf 16980599027)) (lf 878297595318222876)) (node (node (lf 11068532859376786292748) (lf 119860995244116) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1008927827197329564) (lf 828739301813977100) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3162371) (lf 14631067738))) (node (node (node (lf 10470137994) (lf 131948911722512) (lf 10470137994) (lf 10470137994)) (node (lf 12886425756) (lf 990896931314827284) (lf 12886425756) (lf 12886425756)) (node (lf 15906726059) (lf 6789167521225479897124) (lf 15906726059) (lf 15906726059)) (lf 3408207)) (node (node (lf 10537361555) (lf 12885426200) (lf 10537361555) (lf 10537361555)) (node (lf 1695823) (lf 122609640030256) (lf 1695823) (lf 1695823)) (node (lf 13724918087124272316500) (lf 97861903990832) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3506559)) (node (node (lf 352291) (lf 1008922871206674476) (lf 352291) (lf 352291)) (node (lf 1843413) (lf 1062972121699680338) (lf 1843413) (lf 1843413)) (node (lf 17249050845) (lf 134148203872324) (lf 17249050845) (lf 17249050845)) (lf 1080971123422527516)) (node (node (lf 8781505959233624260750) (lf 138555109113976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12987084341976450695200) (lf 1098955282677547020) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3522833) (lf 1080963977066709046))) (node (node (node (lf 44533509398541) (lf 138546786959376) (lf 44533509398541) (lf 44533509398541)) (node (lf 11806208975238511067168) (lf 122606552907812) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 131957302051044) (lf 828752496758816804) (lf 131957302051044) (lf 131957302051044)) (lf 3539291)) (node (node (lf 10537361557) (lf 95667980976156) (lf 10537361557) (lf 10537361557)) (node (lf 7584096337) (lf 1098983324385181746) (lf 7584096337) (lf 7584096337)) (node (lf 7986896951) (lf 134148203774000) (lf 7986896951) (lf 7986896951)) (lf 107214866432016)) (node (node (lf 10847144907794593103878) (lf 131953073193006) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9224371956933029609626) (lf 666609717644263436) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 1098989367538090058) (lf 2105535) (lf 2105535)) (lf 117660831105068)) (node (node (lf 11289920813158002606098) (lf 9298167936022699835476) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1876163) (lf 6272631656766815633428) (lf 1876163) (lf 1876163)) (lf 3440927) (lf 1135014320964337722)))) (node (node (node (node (lf 1409392645) (lf 1080977173353726030) (lf 1409392645) (lf 1409392645)) (node (lf 9076653869361651826838) (lf 860288693293219852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852564549) (lf 1098959680723877908) (lf 7852564549) (lf 7852564549)) (lf 3162419)) (node (node (lf 10182981044251920580612) (lf 1080969471201902608) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 120410416439435) (lf 122606687141926) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722695729) (lf 91264163119142) (lf 62129722695729) (lf 62129722695729)) (lf 3457393)) (node (node (lf 1319055) (lf 12482723884) (lf 1319055) (lf 1319055)) (node (lf 64327135158341) (lf 129755190755396) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249018101) (lf 101159767932984) (lf 17249018101) (lf 17249018101)) (lf 107214597963800)) (node (node (lf 1053944578863022218) (lf 116561118134336) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241820701) (lf 8707628891700623392780) (lf 6241820701) (lf 6241820701)) (lf 8657969249) (lf 1008913530592428078))) (node (node (node (lf 13624254603) (lf 1080987068958376032) (lf 13624254603) (lf 13624254603)) (node (lf 11584834533905444192282) (lf 860277698713649172) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 13282196226605860044900) (lf 990873288056635412) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3547567)) (node (node (lf 14429905047) (lf 105557411594264) (lf 14429905047) (lf 14429905047)) (node (lf 6241787973) (lf 1062972119015325738) (lf 6241787973) (lf 6241787973)) (node (lf 16846332147) (lf 93465468076074) (lf 16846332147) (lf 16846332147)) (lf 3219847)) (node (node (lf 2214797329) (lf 1135007169977434156) (lf 2214797329) (lf 2214797329)) (node (lf 134705007206549) (lf 1062960575552520266) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846119099) (lf 9003074058645175894072) (lf 16846119099) (lf 16846119099)) (lf 837759151358033948)) (node (node (lf 26941189316623) (lf 138552693194836) (lf 26941189316623) (lf 26941189316623)) (node (lf 1826911) (lf 828739304229896204) (lf 1826911) (lf 1826911)) (lf 3285391) (lf 16107044899))) (node (node (node (lf 1278093) (lf 954848888546885648) (lf 1278093) (lf 1278093)) (node (lf 16912957596) (lf 1062972117538930708) (lf 16912957596) (lf 16912957596)) (node (lf 1941613) (lf 8707628904894762926116) (lf 1941613) (lf 1941613)) (lf 3162451)) (node (node (lf 12550627475) (lf 16107044888) (lf 12550627475) (lf 12550627475)) (node (lf 100949364644900102929465358) (lf 129755190755376) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664576213) (lf 101160438923312) (lf 139104664576213) (lf 139104664576213)) (lf 89620666875920)) (node (node (lf 1400995) (lf 1117012562409111596) (lf 1400995) (lf 1400995)) (node (lf 136354475983060) (lf 1098999268176199772) (lf 136354475983060) (lf 136354475983060)) (node (lf 16980484317) (lf 1098999263142838340) (lf 16980484317) (lf 16980484317)) (lf 1335340)) (node (node (lf 35737416622097) (lf 7822347334334842257472) (lf 35737416622097) (lf 35737416622097)) (node (lf 15101304993) (lf 8707773006888699510796) (lf 15101304993) (lf 15101304993)) (lf 3375385) (lf 864793393975787578))) (node (node (node (lf 10035389090458612408332) (lf 1116988373152940048) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12953526433) (lf 1004413778584485924) (lf 12953526433) (lf 12953526433)) (node (lf 1957999) (lf 90165322743844) (lf 1957999) (lf 1957999)) (lf 3440993)) (node (node (lf 10805813389) (lf 131951865233436) (lf 10805813389) (lf 10805813389)) (node (lf 1728595) (lf 105015709139000) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 945866977925742640) (lf 16712130791) (lf 16712130791)) (lf 113262784528400)) (node (node (lf 1035927981531652258) (lf 7822239238048180518958) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6510321755) (lf 738667307924226060) (lf 6510321755) (lf 6510321755)) (node (lf 2056383) (lf 8707854105766852788298) (lf 2056383) (lf 2056383)) (lf 123158389325868)) (node (node (lf 837769598262853778) (lf 9298240000213807661152) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1892547) (lf 738671708118220820) (lf 1892547) (lf 1892547)) (lf 3195173) (lf 963877535526600768)))) (node (node (node (node (lf 4630683653) (lf 1008922877850550356) (lf 4630683653) (lf 4630683653)) (node (lf 66524816023607) (lf 105012756267020) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906676901) (lf 909808493555908628) (lf 15906676901) (lf 15906676901)) (lf 3359031)) (node (node (lf 116558702747794) (lf 1080977167783411728) (lf 116558702747794) (lf 116558702747794)) (node (lf 1053962173196812426) (lf 105014501376038) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 111225898279995991998988336) (lf 8707691956389057855526) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3178869)) (node (node (lf 1269903) (lf 14362001452) (lf 1269903) (lf 1269903)) (node (lf 51132995510293) (lf 12818448454) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056315) (lf 101162049634360) (lf 2056315) (lf 2056315)) (lf 117660831105048)) (node (node (lf 59926672416811) (lf 131954281152576) (lf 59926672416811) (lf 59926672416811)) (node (lf 139103053766869) (lf 909804095509233676) (lf 139103053766869) (lf 139103053766869)) (lf 17249050865) (lf 12483584058))) (node (node (node (lf 13624369291) (lf 1117024662070427760) (lf 13624369291) (lf 13624369291)) (node (lf 16845856947) (lf 860288693830090772) (lf 16845856947) (lf 16845856947)) (node (lf 7315742795) (lf 8117513229723985657876) (lf 7315742795) (lf 7315742795)) (lf 3293509)) (node (node (lf 10330428900450345598996) (lf 119852807585816) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 6241787917) (lf 105015708942384) (lf 6241787917) (lf 6241787917)) (node (lf 16577880243) (lf 8707691958588081111082) (lf 16577880243) (lf 16577880243)) (lf 3441021)) (node (node (lf 6509830161) (lf 1008911876090232876) (lf 6509830161) (lf 6509830161)) (node (lf 12618104422856248672278) (lf 122610311200848) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672658419804) (lf 945866977925742660) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 927831143905607708)) (node (node (lf 91277957943849737030778894) (lf 131956025983066) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 778319) (lf 76971183210508) (lf 778319) (lf 778319)) (lf 3482023) (lf 16912769148))) (node (node (node (lf 5301723147) (lf 100059182366736) (lf 5301723147) (lf 5301723147)) (node (lf 516155) (lf 860278799299035172) (lf 516155) (lf 516155)) (node (lf 68727060930605) (lf 90164517273636) (lf 68727060930605) (lf 68727060930605)) (lf 3424599)) (node (node (lf 1286173) (lf 1080969471201902616) (lf 1286173) (lf 1286173)) (node (lf 1071978770998050958) (lf 105015306387506) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9298276040563618513108) (lf 1098979471933243440) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 107214061027344)) (node (node (lf 10773348923200854310916) (lf 1135039055815114796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 104576584825608357357961242) (lf 134153237332072) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056879) (lf 111056043720774) (lf 1056879) (lf 1056879)) (lf 102265520603180)) (node (node (lf 62126769446957) (lf 8855446067257749012544) (lf 62126769446957) (lf 62126769446957)) (node (lf 876647) (lf 76972793921548) (lf 876647) (lf 876647)) (lf 3375389) (lf 954870335869190202))) (node (node (node (lf 3422773267) (lf 13825064976) (lf 3422773267) (lf 3422773267)) (node (lf 581699) (lf 1004418176631062564) (lf 581699) (lf 581699)) (node (lf 7449731119) (lf 1062939679261229092) (lf 7449731119) (lf 7449731119)) (lf 3539297)) (node (node (lf 14832345237) (lf 9298113862040845713436) (lf 14832345237) (lf 14832345237)) (node (lf 120410953392339) (lf 1062954527768805432) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880247) (lf 120952453726256) (lf 16577880247) (lf 16577880247)) (lf 123156241842192)) (node (node (lf 1515685) (lf 9150449847353957941294) (lf 1515685) (lf 1515685)) (node (lf 68725718605909) (lf 738667311682322444) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 1098993765584617552) (lf 1958111) (lf 1958111)) (lf 138549404860460)) (node (node (lf 8929061901273685835922) (lf 12818571332) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1925283) (lf 9002749779680795328532) (lf 1925283) (lf 1925283)) (lf 3326245) (lf 1008913531800387648))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135014321366990912) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93696104730989123407855638) (lf 860277698176778252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315726437) (lf 81368424251412) (lf 7315726437) (lf 7315726437)) (lf 3162411)) (node (node (lf 14161191059) (lf 16107044880) (lf 14161191059) (lf 14161191059)) (node (lf 5704818693) (lf 1098983323445657636) (lf 5704818693) (lf 5704818693)) (node (lf 16040943791) (lf 1062939679261327396) (lf 16040943791) (lf 16040943791)) (lf 3178857)) (node (node (lf 270351) (lf 954858784151683116) (lf 270351) (lf 270351)) (node (lf 8929188018558074372242) (lf 122609103093828) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528440295481) (lf 1098993765584617520) (lf 66528440295481) (lf 66528440295481)) (lf 138549404860432)) (node (node (lf 58827831894059) (lf 123157516910646) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510321749) (lf 747674509326467084) (lf 6510321749) (lf 6510321749)) (node (lf 8658067577) (lf 8707854110164899299410) (lf 8658067577) (lf 8658067577)) (lf 878301994572759086))) (node (node (node (lf 1138699) (lf 1080981571400237142) (lf 1138699) (lf 1138699)) (node (lf 16711622839) (lf 990896930777956364) (lf 16711622839) (lf 16711622839)) (node (lf 7047274567) (lf 1098959680724058132) (lf 7047274567) (lf 7047274567)) (lf 3522875)) (node (node (lf 1677910035) (lf 1117024657037197328) (lf 1677910035) (lf 1677910035)) (node (lf 5436432397) (lf 105014769352746) (lf 5436432397) (lf 5436432397)) (node (lf 17181843692) (lf 91266445082662) (lf 17181843692) (lf 17181843692)) (lf 3252619)) (node (node (lf 1826959) (lf 16912449580) (lf 1826959) (lf 1826959)) (node (lf 16443416787) (lf 129755190755398) (lf 16443416787) (lf 16443416787)) (node (lf 8255266907) (lf 990893079265935416) (lf 8255266907) (lf 8255266907)) (lf 138551552344088)) (node (node (lf 59926672416805) (lf 123159127523406) (lf 59926672416805) (lf 59926672416805)) (node (lf 139103322218653) (lf 1062926485121531916) (lf 139103322218653) (lf 139103322218653)) (lf 17248952545) (lf 13826023502))) (node (node (node (lf 3020038157) (lf 105557411430416) (lf 3020038157) (lf 3020038157)) (node (lf 16980123835) (lf 1004413777510744084) (lf 16980123835) (lf 16980123835)) (node (lf 16040960235) (lf 747687701318516772) (lf 16040960235) (lf 16040960235)) (lf 3391821)) (node (node (lf 3959660571) (lf 11677319192) (lf 3959660571) (lf 3959660571)) (node (lf 7315628045) (lf 111063492804656) (lf 7315628045) (lf 7315628045)) (node (lf 2007157) (lf 1062942977796407338) (lf 2007157) (lf 2007157)) (lf 3408255)) (node (node (lf 123158188531868) (lf 1080977167783411756) (lf 123158188531868) (lf 123158188531868)) (node (lf 1761493) (lf 129749620613200) (lf 1761493) (lf 1761493)) (node (lf 16980599021) (lf 120952453726276) (lf 16980599021) (lf 16980599021)) (lf 981891931620196380)) (node (node (lf 1071961176664260774) (lf 138553498501216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1843297) (lf 1098955282677530636) (lf 1843297) (lf 1843297)) (lf 3440913) (lf 963877534855512118))) (node (node (node (lf 13892968591) (lf 123151745122320) (lf 13892968591) (lf 13892968591)) (node (lf 1564855) (lf 860285396368900132) (lf 1564855) (lf 1564855)) (node (lf 139104396091621) (lf 1062939679261065252) (lf 139104396091621) (lf 139104396091621)) (lf 3440987)) (node (node (lf 10478164982626875817996) (lf 819740897712635932) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 62128917192783) (lf 105015306682418) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135043461982748884) (lf 120952453627952) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 100066497314832)) (node (node (lf 30239724199943) (lf 113261375242286) (lf 30239724199943) (lf 30239724199943)) (node (lf 9224371956933029675210) (lf 666609715228344332) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 990902974870585418) (lf 2105591) (lf 2105591)) (lf 113262784528428)) (node (node (lf 1466419) (lf 8855446074954330406990) (lf 1466419) (lf 1466419)) (node (lf 1892581) (lf 9003001976861882023948) (lf 1892581) (lf 1892581)) (lf 3522845) (lf 1008913531397734458)))) (node (node (node (node (lf 1335443) (lf 1008919577168183374) (lf 1335443) (lf 1335443)) (node (lf 135801968320663) (lf 105012756086796) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852630117) (lf 945837291111579668) (lf 7852630117) (lf 7852630117)) (lf 3408175)) (node (node (lf 14161436819) (lf 927847081589604368) (lf 14161436819) (lf 14161436819)) (node (lf 12027736550504384708614) (lf 105014501081126) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1974385) (lf 1098968476817358884) (lf 1974385) (lf 1974385)) (lf 3244397)) (node (node (lf 86441664369572614215221262) (lf 1116988373152940076) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132995625029) (lf 122610311200836) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259417144) (lf 129749620686896) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 107214061027352)) (node (node (lf 837765199679471754) (lf 131953878499386) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6510321693) (lf 765688907030675468) (lf 6510321693) (lf 6510321693)) (lf 8658034801) (lf 954870335063883822))) (node (node (node (lf 9597722763) (lf 1080983770423492698) (lf 9597722763) (lf 9597722763)) (node (lf 32439015923739) (lf 1062972117002059788) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040911015) (lf 8707773011286746021908) (lf 16040911015) (lf 16040911015)) (lf 3473729)) (node (node (lf 5838921751) (lf 95660598984728) (lf 5838921751) (lf 5838921751)) (node (lf 7315628107) (lf 122606955561002) (lf 7315628107) (lf 7315628107)) (node (lf 8255332403) (lf 93463052156970) (lf 8255332403) (lf 8255332403)) (lf 3449251)) (node (node (lf 2214830097) (lf 963870381587218476) (lf 2214830097) (lf 2214830097)) (node (lf 16443482325) (lf 122609103142986) (lf 16443482325) (lf 16443482325)) (node (lf 16980599019) (lf 990893080071340088) (lf 16980599019) (lf 16980599019)) (lf 10940022812)) (node (node (lf 11068532859376786243596) (lf 123159530176596) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1135030266232520860) (lf 7453313345080875483148) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3187075) (lf 14631329882))) (node (node (node (lf 10470137994) (lf 85764859985936) (lf 10470137994) (lf 10470137994)) (node (lf 16913006778) (lf 1004423673115541524) (lf 16913006778) (lf 16913006778)) (node (lf 16040943819) (lf 765702101170208804) (lf 16040943819) (lf 16040943819)) (lf 3440975)) (node (node (lf 10537361547) (lf 13825064984) (lf 10537361547) (lf 10537361547)) (node (lf 44535523139655) (lf 120959097602096) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936101522781798484) (lf 1062947375842476080) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 117660831105059)) (node (node (lf 417827) (lf 1080980466318344236) (lf 417827) (lf 417827)) (node (lf 16711950549) (lf 1098993770618060882) (lf 16711950549) (lf 16711950549)) (node (lf 139104664527069) (lf 990907372917112900) (lf 139104664527069) (lf 139104664527069)) (lf 1134996726765027356)) (node (node (lf 35737416622125) (lf 7822257256844736544822) (lf 35737416622125) (lf 35737416622125)) (node (lf 106390194929471084095471648) (lf 909804095912099852) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3277077) (lf 1080971125167358006))) (node (node (node (lf 10035389081661512728588) (lf 11677319184) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11806492703664705568800) (lf 105014366879780) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 138554573168874) (lf 8117396144929766834212) (lf 138554573168874) (lf 138554573168874)) (lf 3318163)) (node (node (lf 10537361549) (lf 105563585773596) (lf 10537361549) (lf 10537361549)) (node (lf 6510223377) (lf 105015709040696) (lf 6510223377) (lf 6510223377)) (node (lf 7986798647) (lf 5369282608) (lf 7986798647) (lf 7986798647)) (lf 105564055535632)) (node (node (lf 10847144912192639614982) (lf 136351119769646) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9224371956382669815962) (lf 8707529812508821061644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 8117513259410799607882) (lf 2056439) (lf 2056439)) (lf 119857706909740)) (node (node (lf 11289920815357025861650) (lf 8265123247394833252438) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1876131) (lf 738671705970737172) (lf 1876131) (lf 1876131)) (lf 3490079) (lf 927847087293972544)))) (node (node (node (node (lf 2483134469) (lf 1135020366734786638) (lf 2483134469) (lf 2483134469)) (node (lf 9076653868811560468630) (lf 1004403881369075724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852564517) (lf 828743699860488212) (lf 7852564517) (lf 7852564517)) (lf 3195187)) (node (node (lf 10182981046450943836164) (lf 1116998268757737488) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1053962173398212802) (lf 1004413778718703654) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129722499121) (lf 91264834207782) (lf 62129722499121) (lf 62129722499121)) (lf 3482023)) (node (node (lf 1564833) (lf 12885426220) (lf 1564833) (lf 1564833)) (node (lf 46734814781461) (lf 129757338239044) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114361) (lf 909828284765208632) (lf 16712114361) (lf 16712114361)) (lf 107215269134360)) (node (node (lf 8633913991695749628042) (lf 117660629778496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8389369885) (lf 9002776796880513089548) (lf 8389369885) (lf 8389369885)) (lf 8657969217) (lf 1080971124630487086))) (node (node (node (lf 11476787339) (lf 1117015865977405536) (lf 11476787339) (lf 11476787339)) (node (lf 11585104751532957909018) (lf 860280997248581652) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1621357445551800420) (lf 81370840432660) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3178821)) (node (node (lf 117659959222418) (lf 113254932512792) (lf 117659959222418) (lf 117659959222418)) (node (lf 7315529797) (lf 1098983323848310826) (lf 7315529797) (lf 7315529797)) (node (lf 16443662547) (lf 1062942977795948586) (lf 16443662547) (lf 16443662547)) (lf 3375485)) (node (node (lf 4362346521) (lf 954865381221548076) (lf 4362346521) (lf 4362346521)) (node (lf 1098999269653364884) (lf 1062972121162809418) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2072701) (lf 5369282628) (lf 2072701) (lf 2072701)) (lf 878304192388087836)) (node (node (lf 61026184060967) (lf 131955757547606) (lf 61026184060967) (lf 61026184060967)) (node (lf 794719) (lf 8707691942095406694412) (lf 794719) (lf 794719)) (lf 3293443) (lf 16107462768))) (node (node (node (lf 1171471) (lf 1080949679992307728) (lf 1171471) (lf 1171471)) (node (lf 16913006748) (lf 1098959680724000788) (lf 16913006748) (lf 16913006748)) (node (lf 7584194667) (lf 9002776810074652622884) (lf 7584194667) (lf 7584194667)) (lf 3391829)) (node (node (lf 14698111123) (lf 16643981336) (lf 14698111123) (lf 14698111123)) (node (lf 100949364644900102929432590) (lf 129757338239024) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028069) (lf 945857082320945200) (lf 139104933028069) (lf 139104933028069)) (lf 107212852920336)) (node (node (lf 1466531) (lf 1135026961187029036) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 1099000919389798492) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131228) (lf 129749620686916) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 1597484)) (node (node (lf 62126769446959) (lf 8855365002464456196160) (lf 62126769446959) (lf 62126769446959)) (node (lf 1153045214564941984) (lf 9002920912068589207564) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3408153) (lf 878307492936286266))) (node (node (node (lf 1204243) (lf 12214255632) (lf 1204243) (lf 1204243)) (node (lf 1153027620231119008) (lf 105014366961700) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584211047) (lf 945846087204765732) (lf 7584211047) (lf 7584211047)) (lf 3473761)) (node (node (lf 14832378013) (lf 136349911810076) (lf 14832378013) (lf 14832378013)) (node (lf 50033618231379) (lf 990896933730746424) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130775) (lf 990902974870536240) (lf 16712130775) (lf 16712130775)) (lf 116561319460880)) (node (node (lf 12416508069) (lf 9297978763947629002798) (lf 12416508069) (lf 12416508069)) (node (lf 68725987057755) (lf 6789140486433576091660) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 9003002010946742485066) (lf 2023663) (lf 2023663)) (lf 131952334995500)) (node (node (lf 1089973376620322978) (lf 9298276029010826690656) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1892515) (lf 7748371182666264117268) (lf 1892515) (lf 1892515)) (lf 3227941) (lf 981890282822516800)))) (node (node (node (node (lf 4630814725) (lf 1080980471888609364) (lf 4630814725) (lf 4630814725)) (node (lf 66524279136281) (lf 122604942311436) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443547813) (lf 81369229721620) (lf 16443547813) (lf 16443547813)) (lf 3424567)) (node (node (lf 14228299922) (lf 1117005965339246608) (lf 14228299922) (lf 14228299922)) (node (lf 8634058124478159274122) (lf 122606687420454) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541484) (lf 91264163282982) (lf 140753663541484) (lf 140753663541484)) (lf 3195253)) (node (node (lf 1564827) (lf 14630469676) (lf 1564827) (lf 1564827)) (node (lf 64327672045589) (lf 14965932102) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615707) (lf 1062950674377506872) (lf 8389615707) (lf 8389615707)) (lf 123158389325848)) (node (node (lf 24741897609229) (lf 136352327729216) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510733455517) (lf 76971183046668) (lf 121510733455517) (lf 121510733455517)) (lf 17249050849) (lf 13087752250))) (node (node (node (lf 13624500363) (lf 85763786211344) (lf 13624500363) (lf 13624500363)) (node (lf 12550758555) (lf 105013293121556) (lf 12550758555) (lf 12550758555)) (node (lf 7315742763) (lf 9003001981259928535060) (lf 7315742763) (lf 7315742763)) (lf 3342661)) (node (node (lf 1261025489527685140) (lf 123151745122328) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 7315529741) (lf 122607894986800) (lf 7315529741) (lf 7315529741)) (node (lf 16846315731) (lf 8117477213021594533930) (lf 16846315731) (lf 16846315731)) (lf 3506557)) (node (node (lf 6510092321) (lf 1080969471201902636) (lf 6510092321) (lf 6510092321)) (node (lf 12618104422856248573974) (lf 12818645072) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 14020102025499227619420) (lf 990902974870536260) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 927848736091652124)) (node (node (lf 96218744414351) (lf 136354072559706) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843423) (lf 945832893065232396) (lf 1843423) (lf 1843423)) (lf 3383707) (lf 16913031292))) (node (node (node (lf 5301723143) (lf 105557411594256) (lf 5301723143) (lf 5301723143)) (node (lf 516151) (lf 1004393987374891044) (lf 516151) (lf 516151)) (node (lf 7584194605) (lf 90164651491364) (lf 7584194605) (lf 7584194605)) (lf 3490135)) (node (node (lf 51129237069845) (lf 1080977167783411736) (lf 51129237069845) (lf 51129237069845)) (node (lf 130856783569038) (lf 105015306403890) (lf 130856783569038) (lf 130856783569038)) (node (lf 1135043461982863588) (lf 4698177584) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 286736)) (node (node (lf 1315106069256880132) (lf 1135043453861691436) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 104576584825608357357895706) (lf 1099008066416705644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 6979977286) (lf 1007735) (lf 1007735)) (lf 107214866432044)) (node (node (lf 62125695672337) (lf 9150666030031676768320) (lf 62125695672337) (lf 62125695672337)) (node (lf 942183) (lf 1062926485121794060) (lf 942183) (lf 942183)) (lf 3391773) (lf 963877535123947578))) (node (node (node (lf 5570453523) (lf 14227767312) (lf 5570453523) (lf 5570453523)) (node (lf 680003) (lf 990896932388569124) (lf 680003) (lf 680003)) (node (lf 16175194347) (lf 1098968476817063972) (lf 16175194347) (lf 16175194347)) (lf 3162467)) (node (node (lf 14832345229) (lf 9298167905236374257692) (lf 14832345229) (lf 14832345229)) (node (lf 133605361361107) (lf 1062972119954849848) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781943) (lf 6979977264) (lf 16577781943) (lf 16577781943)) (lf 123158389325840)) (node (node (lf 12349391012) (lf 8265069182209072152622) (lf 12349391012) (lf 12349391012)) (node (lf 51133398294557) (lf 8707601870102859120652) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 1062970465587003472) (lf 1958079) (lf 1958079)) (lf 138551552344108)) (node (node (lf 31339772796967) (lf 14965850175) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990851) (lf 9002758786880050085908) (lf 1990851) (lf 1990851)) (lf 3162407) (lf 1080969474624847936))))))
set_option maxRecDepth 524288 in
private def p21306 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x176a003c629000d17f631485fc8c3718a430d45b78cde16da2e0c66f0b811a5634b86948ca31a5c328460b8d2e182a32ec6af0cb91a8635d86b88ccb1aec33246578d76195a323c6bb0c8d189635d86248d031b1434045b98d8a16e2331c6c50cc5196636286588c971b1432546238d8a188a30ec6c50c391a4634886a08c271a9c309467f8d6619fa2d6c6b30b59195635986548ac71b2c2b146c38d8e158a342c6cd0ac51a0e36485628d031b0c2b143e58d020f9233fc67f07c917c634283e48bdf1a0c1f2410f8bde043a2f6c5f1021d17a62f6810e8b7317a408740078b72001a2dbc5b7000d16ce2d980068b5b16b4003423584ba08d211bc25d046d08e612e823886bb0ee41ae433d87760cf219fc3bb067d0b5e1de82d685f709fc17d4e43876e0f321e4c3b707910f2e1db83ca9c5304fc7144277828a09da6fec13d1bf9374e2cc8dd29be70a046f94df5898637d26eec2811bb9373e12e8dce9bdb0a046f6428f84fa0a3a6cac2691b29366e1d08d9a838f09a40e341cd84d207320c7c155031d064e0aa8192832305540c8436787820d9a14fc281053d0a661408298852f0a0414b44e782ae139a16dc3c505b50b661e282d885bf0f1416f421184ce084210ac2670429085e133821686070a0c181424384ca090a0bac15302e906560aa819483eb055c0fa41f982ae07e2185c28306150c161418304868b0f0c1a2421384ce084a0fec15703f907de0ab81f683f7055c0fd419782aa065a14dc28105350a76140829c86130a0c184436f87820dba1b5c3c106d50da61e0836886db0f041b643d7877e0f5a5fcc28317f1384e0aa8e129b97055c6e54db584ce36d2720c0c11c7f19d42ecc6af0bb117ae2f5810e9c7b0e2463c4e3b803a0a2271cc0971c060a2232fc67b0cbd187e357861e9c6f133471ac2890c7a1a8a719c0791c3938c619880a29c5f174435144318862146a716c46508ce100a715c06300250a2613d82889c530edc2cc83cc860f0a0c183465b871631e2082c591077631dc17b86630cca1b1435d86710cb60f34082833c9c3316441c58e23026619f407285e78c6a179a63cc13f1c3131de065852b05ee0d725fbcbf718ee2fcc1898c7887a30edc1e84e27890211fc2014e258cea1ab635786ac9c470edc099838b0799388615582c517ad30fe61f8d55062e362270fc5670ade155a70ec27b003a02547018288860f130c1834e1b99da305418b8d06860f023c1834e19876e16641e68dd504e1322e1e183bf06a92fe61e083c3060510be218842f0b0507b60a781ec97ef322c5fb830f17f1322e18e83171915385e1418306979b2f345eb82cf17c1385669c8d45059e3532709c453007e06520e5c2690395058e0a8841f02c5384620584389c1f1224243840283170534014818a84ef16ac13b4e0d9c1a383c5e082ab17c9383e7068e0f05522f12707c2af1c1b2f545e982c11775260e15e82b9054e34fa465c8cb1c1a260c110898a9c1b086c10f899e9197235c465821d1199382e15882ad1aa518f6337863c9c13107c26f45d18cde1742703c41b0aa2137a702c553065e1382701c63f0ba718a42e94e0188f609840ec8059037137fe2c6826e9bfb0edc2ca82f3079d37ee6f7859b0b0537e601681888c2b1acc30a4df79bee105c2098d5a9bef31f42078c7e9beb023c185420784be081a6e9c25b1ba537ce01a82988c1b1b143064df18ce6177e35d85de8c8319043254def8a5e14b42014ded806a0a6a6f5cd01055633ca6f4c2630b4a089413b4de79bce352c6ef8d3a9bcf379c15682ab17bd379e6b582c5179d379613182769bc7042c0384de181920d7a6efc2b305562ef216ec3c500ce0b726eec0350539376e6ed8d4b05862f7a6edc2c1058e2ef26eccbdb1afe0b146a34dd7876e04fc6e983cf1bab18c433cc67b0cf1374e09f82729ba3020c0094dcf8a56032c11b4dcd828a09da6e5c4c3011e07e26e4c32100f2025a6e3c40d02bd0a3e2168025051d371624284a29b8705242f9815e9b8316742ab4dbf8aaa11ba6dec19902b936ee29d831f099d05860a48017035605826dcc23f02511a3e353868e9b6f03d40264db58a0202d41094db3863201ec04b4db18266043c1e685e90d8a19c26d7c0970b9f17e434885ce9b5b176c33d86b09b570ccc0514da98906128a6d3c1150226072c2bb82149b2b12140e546b580660132253c2810d6912862508569094d1ad6229803f0535020e041808102511a7630a86b30d3917fe35a85fe85bb122c16e41c984d20722349c1571b2918161e282dc8b7716ec30246438cde190a320c6c50d2516be2d786408d6b1acc34346498d2e1922303c6b30c0d1a261578ce68c33109c1464617887216c62d886888b6b16d430c46018c021ad430b4da58d6a18020e2c2690389368e35985fe9b4305440b14d9f810e0ca405045c98cee11ce34b85c8816702cc009446f88e60fa42374d9d8162004a6cdc53101a60daa6ccc05903aa01ca2dfc461008e0b2a138c25b04e116f623d82ed0b2a0ee402c813d079e19c433b85bf0b7a198c2e4869506be01c4159849c89cf02140fc44e189ce0fac2704cb798ce2e2c0d58cb698cf069c0d2819917292dd65ba8c670346312a6cbc49b092e34ca6cac085097207e26c9c15307ea05d20aec14902b936460a983f303e605d26c7c13f04dd) (ReplayFast.packedGroup 6 0x7b42da85b2819b03340678012841b08340fc4eb98cca1932747c47b00b219c433b860d08e61a547008e8f00e13ade2c689909d6b192c16a4eb1855a33aa27dc4fb0b053a861498e9d88fa0b5225ec4bd0b053a6623e81b89d1f068c24e4e83887239ce2d885f49ccb17cc0ae4e5980b211ec2e64e0b88e619dc1e549cd8b72271633883ca937f0e442c583ce9357031c2908238933f169c1eb4925889a0642444c1a51721042e29081391c9501d603a8889021624944e285a71d392496705810a8ab716a4252410b911201d408589ab0b4e050c2ad899f02760f5c7398371073627344df858d0a3e24940ed8461139309c42a086a10c55264609d81db1cc9156e085814300ea169c1258245139a24944c883d706e20e6c1d2855a935722244e289ab1392267c0ed89249b6305c410a81231b2926ae4d58db1139926ae4e4899f0b3204f44928e591356016c732c0471d4d396603a859d1b9937e60c182389b6327244cf813d071a39a24e4c13d0216092c1228e8f139901d64e48e9900ea22224dcc59f1ce501d64e48db11392042c4dc824b133e249409d80471cee18c42e58074937327244e6845b021626e4492846f008e2e9c07f8df91a1536c60ef89249373272408589c50b2a0bb44dc824b0492267c492813f03ba39dc734862f06e21a5422f8375093a26fc23a847908f614c40698e8306d926e64e689c513920e344dc845b071a16540858245132214842a086bf0cf20f224dcc99f027e39a40ee892493670f4471f80c29317010c758496f871e012472d48f7838a072c2438194821726cc444810b138a167c47b898b1d3a272247bc9b3021627142cf89251112262c4e488f703b607444cf896f028a0f5c2aa8dc491ef23dc4928889008601545cf498b9366042c4e288f7124a222402181df00aa117c75085551cb22e8a085c88905de26cc44488f7124a010c097838f0216076c4cf82471322235e06380e70bbe19cc1e5410b91ee0e3c75a89c9124a010c09789b31cca235c734855900ae042c02d8059133e039c4d5896f048e17742418db11321235e4d983b711ee2494021812f00e2170c23986230cee18bc738899f048e264446b825d018e16e405280ad015626e44c583d10a02088c109855903ce08da75ac8f7124a26cc0ef82f30b2a3992759c5fd0c7d3ac60ef8059030601c47008eaf8c1a170a751c52b05260d7a74fc26f0bb6030a4d9c9cd11ee3a7c4e2892504ae3a8c4e485a91366222274dc53506dd26ce1c8858b13660ba474d49b3808604cc1e786730cee177c2398eaf13653a8e1c888891cdf04cc17981df008637f47378677021611cc03844ef85e6078473444778c2a19fc0f684ef08ee1a02733c4791ccd3a7e74f88f71d46169c4928049111201545cf8eaf83a225bc756c48509493aae5bd8b9103322e7a754c1d500b23a9e1388e7500e13a9602d806e9cfb11ec0eb8e7c9d4727344e4845b08de3a8647b89250092222402a81df174d39f673e869b093917ae2ef85ea8d8315042f3c5e70d813a7e74c89c90b4e222474ec2e51d3737344d54e9985e2222274bc1ab17213a56065852b04713a4e065835e9d23064c1214e8f924a2644746c5211c97162c1c684611bc7392c1e749b39bc6039a2adc9bf13661184290834911ae26e405682f70d92199c331865d0d6e0cf42ad85409d17034c1b64e8988f20b52743c0c9070a3a1628f835e9d07384c4d5896f00ce07226d8c1c90c4636c2737c1331cdd3a0609e84791cab395424e4e7f847206040e44e7d826239da73dce711cf318c433c83d09ccb04cc1c783cf1cd219cc4cf85df1cc939de2cb82709ceb172c3184e73874e050c1eb41af84e206bc305862e9ce316641384e6f9bfa39b66f880e69cd703240734e698b3209c46ea83ce9ccf016c16a4e65848e24944c880491cc7031c0734e6199ce0ae45d14e5f806a014a72ec2b71735396e0738df1079d1a6e319869a9cb30d341ca89b29caf177c2eb4e559ca20f422edc5db0c61394e2388dc49ca319e434c4e4f890a0722726c48b0391178e23985e29c971504724c6a10ce5391e2e4807284ef098c13b4e458c6219e471445ef8c7a17ba705c2ef111137fe2dc86709bf30d341c989b28b6f16dc2f74de1821e1a126efc04508b6162409785cd80e212742e6869a9bb7120c16f4dd9882a38da1f2c69107c9375e02d80729b9b120c2524dc998ba10546344dc7862a301a6dec485038d36ee11c86270cf936c60c082389b4f023c26181fa9b3310546e14d8f876e36c22dec3750b7904162748104879b16441e64c77881e36ea366c25b1bad1b2e6ed8dd88d930ee463b46c78566382a362c25b1bfd1aee2228df88d730ee46f046b3822e369a357c5a71b99186613e86188d4f05246e34697854a377a33dc01d1b9119be2068dbc84e7096c13941b984c206e20c4c14d031119ae09d8d98879f0edc1e7428b84fa0a2a104c25f041105be0a5816e82d7052c0b5416d829605b20ddc2610375081612f8204837b09840de415f8292057a0adc14902b507be0a781ee8c6b096c6c7426f84b609ba136c25b04d90be613f82f8851b09f4146435f87720d7a16ac3bd05a917b631a85ec8c6718d431946278c6a189a310c6350c41173631a85cc821f19ec08745e58cf61792329c67b0ca518a633d866a8b9719ec2e545db8cf6)) (q (ReplayFast.packedGroup 6 0x2c9e2478551164b106c26e8b1d87f211a2580cdad01812bd62258dec95e3106c2a784dc94df0d841814435886a2bc45378517086a29bc540857f0ada099c1318a6906a6298c53b84a509363bfc46a821b131129be1338263119629ba578ca8104ce098c5438b1d00ea1424537c22b14d110d62b6857b086a29bc5928b2b1602099c13180750a1208ac5784a6f94de2bd458e826704c6232c1158afa963b15b42bd8b0182f6146a57ec3211c652bd60bd8af49597007c565815e95eb109c2b6857b0a36007c0af85f50b6210dc57e8abd09362bd257ec26704c6232a537c56d0af62c4458c817b15de146c2e7c50900e910d621a845784ca098c78444358b9e115c5888a6b162a2c04213817b15822bbc0d384950a12056c739843488af173c22b8b1d164d115e53784571506007c0bd8afd02be1424565c5f50b623c4a22bca6f08ae0adc53b4aab862a132632c815e88af007c0a4842704f6057c6cc85fb0bea18f42d882891e2610dc26484570cfd173e2e78aab15952b7e18b8658955709941348adf15ce2cfc5338ae9003e2d141f88b5902ba06845554b59884e17d42d88437092a2ae25a2c26704d205d259fc26504ce09a40fb83f302e92b9e132826716323c6456e4adf84ca099c56f8f1916552b2e132826716ba3c6457345cf8b9e29bc5884ac78066065a537cb59056e2cfa2e7c26704d229bc79d8ac716322c540bd8ac115de05d40d3849507ce0fcc0ad85f30bea18542d884350a0a138c186832706662c2c51f84b100fe006c2e7821f03d92b1e79d801f158e2b5435385f50b6210dc24d8b44958f007c79d82ab158e3cd4565843b087e3cdc55384951e5a0572565c2ab158e3cbc2588aca958f007c79d8f39158d2b2e00f8f3b04ce09a40ba83f11e6e05742fa85b1086e125456582c1058a2b3c78f8a0e9e5f007c13d8f3b029e3cbc2f84f3b84ce09a421181749e73099c1348f251e6f099413481a7034206445534a6f94d629bc541842714c6125421b86871e6e0aac5394f3784f6053c79a8a61087e19fc2588f3714f52c7615b8b1c9e6f099c13482c1058a29fc5038361006a3c9414e4f3584ca09a4799c453007e065a563c15d0bea2b1c2d88f31892a10da797c5fd0d4d3cb673984369e5716b46e14f29881a3a0c35345bd819614ac2de4f27877a01840874aab83222aaa2e7c0790b9d228e45182e111393c961f881749bbb112c6ee4f2381f6397a790c65902b93c7e1b08ddc88c712542314f1d86420a2278dc4b709b93c561328267011e130c0fe4aa184ca09a478a4a9d9282086c4994a8f84ca09a44924a8b81f2093252eca8b14ba2a842bf856d04d2098c5478a9d093e12544ce81d512d92a3e52e8a8b154215fc2b68a9d093e12544434a5d951e3afc52e4f19897207da78bc26504c60932787c26704c62a4e28b822a951f3c3c54e8a8f003e1a9c2fa85b1151e099c131822b153a14147898a929e2b00cc0c745cf812a173c3534f13884e3842788c087013d3c3e0ac817e9e1b15b42bd851a9e1714dc06e82509e1315441274ee388f63b8a783c25d0a421a02753c597027607847534f0582aa054c0e34f0385ee0a4c1bd8d6e9e03168c24f44bd898212f277fc87b05de266a2a0c5210a8116f60ec85bc9d3b011409780e69c93018474e451f86ee147c2c581331c9226fa770c13d00b63b841e84efd81b614d41b54ed98b163b6273ace7504e508de0638521046d16ae0a285aa9df70dd414982e11acd396609e82e91cb13bde1148ef69df302b4274833c9def16946f2462187a23bcc310867c9ba300cc0aa8dd09deb04cc06483791cdb39b47214eeb843e3baa6ddc0c7026626fc2908dba9de7087c05584eb04112e965d281ab035231925d2cba5034e2df2778cef11732069c5bb4ef1835606a462d4c71976e06946384d0f991a343c0d28be89ddf02d41a24de38a3e378a776c4e90a1924be05580ad125d3bae0558ed0811b38343638d3f058a35d2045c08d011604a247ec38d071e0e1c47e4ed18b2226ce09c89b293d3099c11186ae914b27a445282e1113d27a617782e513d127262c6851f070227226c8c39b07ad08366c8820c9d9f122c03382de9d2b02bc7674e7183063a5211cc1830a56032c73882390c4a18aa305c0330c1311340c941b9827e39c20d6c183035a1824305860d0c5e06e42ae82709bff14ac76845b5825e162402285b48b93172403840e3876e02b46ff83d0817b031c12e812f1dd6038c03580bd0bd13bae2f080bd8bb202f2769c48b1da53ba60e28123042d3b9e0fb83eb1b413b9628f85409dc7076424e418d838a06346ce4e2b83e238aa770c2d51dbf194433b4edd871204e476c4edb810a07d276cce431c93392429f4de38b16378a76bce2b03953b56141828106d13b4e03381ca9da3060c7008ec904713b3e278820685bb0b747098e4c9d9b19c41e74e579cae038a2d5c5ab07ad3b2e1118de50ace15a476245e78bce039a764c6250c1d1b0606385210d82039a2f5c5eb01c93b1e2f3853e9d8705c40e381c50aee3b0a762c17103963b0e09182149c9b019c726499f8286267a760ce491c8539a609f8e689bd737ac6714ebf883a368275ec6650ce53aee13880e71d6717943184e5980b601c232cceb3051116d622d8e588b67169c25240cf8906156a054c6590ce20f42053c0a9014e) (q (ReplayFast.packedGroup 6 0x57c0b78da50be900ae0158167004205ac0c2c419161505ae20c801f061a1962015c167061a008403b843504ca099c1318add143228fc00d807902d607fc100820315de2a845568187030a2c540d0815d0bf6174404b80dd00562c6412884d9045500ae00d807715ba01e450c8aa1155a06840ae85fb0ba2025c04a812d0bee184c2fc86910be6185421f89fd086a052c12c826904c612b40f784cf18ee08bc11885390c36039c560802b0f16177423b81e4830b01e422b8b19095a06120c3c26504c6105c2098b191e122c520b5c01b00f210d40db816a82cf008403b843502ce2b7450c8a3f1542006c03c8aad030e3cbc0b541e9882e12b40af81ed0c2a17ca0b5c1e90be6057c1ed83d903da18040b541e99b4618542c041878042061c50c8aa1155a01dc56e801b13fa10d40a5826504b209a413181ff04062bbc0f4830f1632145c3c1896312ca138403a823103d615442c98b150a1a104c21f86a902be1a042f9842b0cfd0c3e18f8b0d01fe3c5a0f4c435143206de5508f34830f28640c3826912d1061e5508aad1e5e10d20c2c01b082e07a40af4167804201dc21a801f083206145088a0300f2059c0c38a1482cf059c18e8321144e28c42a981b682cf01dc5088167141a01e420c801f04f609941338269130a26344b481eb02be17cc2fe85f082cf01e4187843504ca099c1348985131a059c4b4430f80f2106400f831d0642289c518830f142a0d6628b8e04861f10d40c3c1ff02be17cc6d1861503da0f7c0b78025143906160c2818714760c741908ae513022bb20c3c185030e0c3c1ac831d14a10d660c28187061e29445a8832113022d72187c4350852252c1878a4d06b2260452c43598832007c13d8435029612b418a815f149617cc33f843b088a3c7c522430f886a10a420c801f06360c3c52c8a4b096e25d451e81ff02be17cc6d1835902d525d628b8e070582294a4a5c419003e099c131831d0642057c2f98da31e2e03fc5aa8a93086a10a457b81ff129605aa2f0c1311d75061e5508a37063a0c845588981156d06160c28aa1030d07a613282630bf617e42e88691012e3c2c267418784d2098c4ca89691236073c5534185830a2ae421a8269036625a20c2c419003e2d3c0c281e9030e106400f85e11e41186e0f681ef03fe08bc0738eb30d8917860cc8ad883d3106400f843502be12b403c85f30bf617e430a85d10d2207b40f7867b012a133c26681ff040608bc09683970b0e039c28786ad0bc106160c28199147106164ba843504ca09a449b890703d2059e0c28166830f061c30d89810552293230dc02d086a09a4155861b00f225d44b481678832007c13d814b02ce3caa4bac26504ce09a44e78975030624b230dc26504c63c245744187830e106400f8457166a0684790418793a6186c5748419003e061c0ae819915a9061e13d81868c37154430d4a358832007c0ae49d38342106400f827b1302274c0ae8187830e17ca4e9c2c115c92606132826301fe154c128494b83662b3a0c3c435029609941338269130a26344b481eb030d17c621a814b04ca09a40b481670be216b421d8027032d1a8e5508aac8c37106c225847086b306cc51c41b78a2e13820dac1ef0c3617c2015c43504b206d40db8de0804301dc5338a6b06b229a4503826504c600845458a348043281c4a5807900561a8c4c08a87095a00824c0c26504c62602015c26504c617440158a871303093c2a9855114fe0b04541402b84ca098c33d80dd0499008620a801d04ca098c267853704a6037471c4007829600ac01080069297252c18a8f0f150d252e53d826504c6252c53f80ff0499252e18e894b146925861f483f909b9252e07c8d9e86b30d6450345bb8b7618fa2c0c16b07be07b21acca6314ee0d6415b8a8286b3299c21a81ff04ce09a45638a610366258203bc07715ce281c78a826504ce09a413181f51db607dc00483f90972065c530824f14f629ac51a83170aea09942c0856d04d2098c12680ff1b3629fc19b85571bba29cc1ac89d31302060c4a54ae784ca099c773407783ce01dc20c841715cd2c4600480509617007c0af49098012013a03bc077003e3cdc78a826504c62c2c5258a031622296418a84ab02be17e451c8691099e14dc12984350aea047c13480ff15420dac5268a37070206cc0cc8908961701dc00f8f1504ca099c0af85fb0c7a3c7452e831716152c4613282671e3101de03b8b109e6f09941338eda830f05a40c3867e95bf116c2e6407784ca099c76d80768cdf1424266407780ee3c54132826715be292c33783151e322962337c01f04ca099c13481f503ee00241fc8197146e0a2431f85fd0cde28e25a7c6590d4d2b7e03b801f0d4e17ec31e8f1d003e1a9c78a826504ce2b7c585cf19169d01de78a8b0b04fe286421a842903ce052c132826704d207d476d81f715ce01dc0048a3f09520fe400d8319032e1a9c55685f30caa19fc17d843f088a0d5c58a8ddd16093cd65568f2f83662b02563c26504d211345634f2d884e124c21b4f25884e38ce24d84368473073c11c497b83a2076c4bd4dad884e10da52ec01f099110d652e8179086924a610f82211251366642d8b599202075448b4b4587e211c259fc26504ce09a47928190886b10d459f840d081629aa59fcb1108322a0221ac43514b92cae2bf856d0949) (ReplayFast.packedGroup 6 0xbd40bb89fb076a0c941938a9b154a12b4003417787860f0403d80791532115c5464127803a007c3138a5e81c30c34070801b081a057c09385051915049e2fa85b1081a017421c41198a0a0d52070c11901c229b41908a8881c3038419081791549046608c830d0a7229f40bc8a9882330c5c53680e182f22a4206fc6430bf5001e33d8e371c3a133c0f680df01c2001c1c889e4817710ec21e829f152d02e658180b9143e0ab41628b1b0ba22ca205cc3c1078a37cc08c8b1a812b10344af8e7302bd017630b8427012a01741868321062e2cb429c8b2080bb025400e80b9145a109c214805d02ee2a5205cc3d909910256213805d07b2189c3478a2d141a08c400f8b2115562cb202ec1271302109c57983d907be2c8404a8a21066a108c02e8b2d0a1238dc30b405d824e109c04a8a2115e6185c4c084271642108c19a807b13fe10941ec83df07c20f8c1da82891c3a18dc31f80bb017219542e982fb05f2025c19f80c90cc217b402e83bf078a268c4d3832f06f22872211c3170c2d0cd600e8616824f04942bc82130852109c54a84230afa049c0ba81c9139e1a7c30b811985422c7a04ac427012204645168027143e0cd404a85c10c2e0f041e282ab1be61a7a19ac091023228b42138af307b20f7c2b583bf078615e4596851b0a120d541868617003e38da000c149036a19fc0008dc286670fe41f584708463145c19941218d1e009c09080f91b5502561ae8783012a1414206841b0c2e2b0c21c868d0bfa056c0cc8231155d02563c185050d1e009c1ae83c1012a377400f840d02be17d42d884390d3e0cd41548a1c92eb0a8459e47838d1e0cce1998c8a8d1f009c502868f14aa29243c18a4092bf10347194783878237741508a468d1f009c50283c1078a1a3c1528a48853f0f041e28035053d1a3e6f98a468c4f04643138ebf14a9189e08c8a4102320f1431383c11be60aac52341198232189c07d83bf07820eb419881188c4f04640138a050ae70cc4273c0fd0145118e34385af051d048604a8a1a823315cc2b58ebf12ea118c75f80270c4e0464347857d0ae6049c09080f91b4205dc0e5825704aa0fa41f582230136139c0048e908d1f28a4517853b02c628ca08cc1630d1e15ac08c8a3301f2379412b468f8ad604646f287830a761a3c517478394521a3e07c825683f307e412146279d7e15f42b5849f06ba0efc2bc83c102c605f428d86270d1e2b6c55f850913ee0dd44f9468f823215ac6f2868f092a2d7c57f850912be07744f0468f8c4e0efc1e089f106ea27d2313cb5315a22d5c57c84950a1227e2231cebf004e0f041e28a0514aa293c6f982af148d009e3c185d1004d062e1958538804f009c16282bf1611009e3c18027150a0f041e2829707d23682013c78306ba118c347802714aa17040c589d3169917062138b288317189c4e785c1081a05241e083c5031610ec14b4627939e170400b840d1cc909fe004809a831709fc303867f031612c4255822d15d6189c5af4027804e0b14561468f8f06273c0138aa88b8306ac0cf8ab488c717443c140278f0617441ae8a170bea16c42068783004e28847988a54804f009c23182c5058e2c3a231cb5300970b0c58b402786ba0cc450b85f70d1e17ec2e081a5002e10341df83c1078a0a641d683ab052e009c06e85370876012c03684631691285e00b840d034a0572146c2cf05191e0e51b8a250f06285a51bca170662289223bc44d03290cb61968476945b109c5384a27827e16647228272944b291c1568a409443109c5214a17942e0ac415e8b2e8d3f109c58d4617884e2c0a266c4cd0c2e1a7a50bca17166128762138b22942f0ab458749ef9ca21272333c01702b9189e25c861b810a07ea118c551046116b61e083c51be50a36012842d05190f6e255894b1b650d76589861b16660a845a041ef878236cc26780dd0b59001e25685d3082a09ec33d8079099e133409680c907b607bc0f6838506ba02ac333866d0c3e189c2f68ef3000e26aa4f2c3bf07860ed41e083c513de27940578ef900ba19742f44a15895a133a509c33119152836194847694070efc1e080ff075927f61f38b448bf30efc1e085f8866b153c1df83c1066a0eaa4e9c3c307820f1414c829700120fe418549cf87820f1401f8453053d16b629b83ae80bf15741e7405d80ba017c2d6498187860f0422b497582c6155a4a5ce2f099d1e2e0308e988f070f041df80fd0759186e1e083c51be6174451682c516b518060d9816c812b025451645f98a9e0eaa23bc3c3078211da2f8c30d06420c5c5198a250a7312dc5fc4477810e0c1222bc2831be902562fc840b0be2174431b863f0c72115c30a85d30bfa16c451484770a72281404a8a1702fa057c50440958a0a142451985511c0e138425484b709720c345128a1300f607b410f80948a730cc429c45f9803e3afc50445f18ba2115c5148539061a0cc4144801d140917461e083c50b03112c14b4539877e0f042aa83aa88ef3c4c50f445785520b0c510442b8b16150a1edc4af0a4207ba1e6c15302a205fa187c3b70712132c1e68e250a190966012816c84a314c41b34231889a11c2101c44d08d90806225829a83d7114c14e41e5880e3cb4739815c836f0eac06983b2830f034c1b7416b8a023bba0b3ca110832007c21a8f0f142a28740ff842d004a)))) (q (q (ReplayFast.packedGroup 6 0x170c498861f0c9602ac10d820905aa16e41028d2919761094276843d045e000254bc86903aa2434245894710d2075448688c100a20b94451817b02e234ac10d893084b310b412c4a8781fe0c9a2f3c0c90bce3b92539c033198503ae539836c81d303a408180ea947b006c0ae4a0d821203924f8c3910d1a37c4075418d8ad228340c68a991bca044c5438a3d0f7205fc070c3e907ce15dc0e089f101c205d2543c5691bca045408982770aee107c0bc851b042a28f454d8a8707d20f9c5278a97154612340c9803f05b52a8e2458a9f9352221c17489c295372a440ef8a82947b15a451e4a99951a283254bcbb1035234aa54ac1dd03be2242549c0ff04ad10862c98420952301d4422821f10ed2a365318a70950f2a1c5db819b19792a265dc81a91a692a1e0d4819d171928f651e8de4950701d44c4821f11a9294e03a8885110602e4428487390e607740e98964949f365c69584951a511ee63dc8a52884304dc74f42d7804a115a0c6c17d141a0fa40c682d713f206340bd842107d20f9c2468a4f00ca0142527c2db13af00d4028442187d206d454381c4836b2a0c19a418d941a05f40c689f914fd0636506817d13f621cc0bd8a4f151223dc24583ed07d215a42bb8421045624240da818d09b6154c4eb833507ae11040e288a102462fdc6d38216951305f452a4a8780c6014216bc2d713ae29fc541c033144927e64fc8c7d05722dfa53fcc8703522dea53ec3910c2d29ee06d824294a731540cd8b7e93af321c16b81a9066a2dea451c06314a51ee60d4819d16e51ed6451844183b6275c17489dc85af321c0ce8c50836b23dc115818d049d01f610c84750f72267403a87b5138626a411183b7027a164402d88d51312273c1e882d704be02ac27586750ce2187c2dc86811de6081c03e844103690b5e03a89c31352164409e82e905ad29de0ed89dd13ae277c09e805b05d2164416bc2d71dbe0f4247bc11d11ee0712539c0db01a609524bdc97b110d06365398123031929ce2bf857d0aee04a4715821694e326740ed888692f707444b6487392f622540e7887294db21dc422888514d33bac03a4a67892a352a531c1df03ba21ea530ca610936125c6204a619872125461b4a5f8b2204e41e84a0d941a248a2ddc5bb0e35296678386a88c07180c321828e94ab145c2104a0d941a27ea523c353045527ee52389fb1919291e24b84951909079606381e4947f087445948f7847e00ec47b4a3b847e0652506ca0d124528de09b8a3a941b291c51b841f0ad215dc0be851b14aa379408984970aee28b46948a0d147d29560be8a37148e107c2bb85690a36125c5228d28895f116c49341b5895e10b411981b494a700cc0e24a4f822a03d435a81c4949b39041e84a4b848e07ea523ca37092a248a520c13f147528de51b892302fa2902522c0751487245c11088b09483107c2bb85690a3634cc50e8de5022628fc10a8171145928fe03a88b1043e244a51ec14100a928de51b89228c2f38a46ea86169477166473c8616946f05f42b4841f0aee146c24d80751a5614246c24a3383b2243a516c90103b2216a512c24500a5242607c890901352886054891c90b321640ec81d710bd216648281e110b1287e07f8054943b245c0f0885a942f02d4506c1710429143e275850e94170ba44a349ff9c4a0f424fdc49b190d27e615b82bf16f127de019805093eb356c6bc82ad17d5052605689b280f301e40a449f38d5214324f8c1c1032106b60e781ac81c704e407149e583be3a3a337c4090cdd059e03b81668233005c08c430f8b0e0c3a4f0c4071e61274e1bb8de2939f0ba477049bf88162b2a4afcba51a1d20fe2c58edc8b6b0bc42da47838b2e39f238ec13b1d510f6e09e83da84630de4118471b881638ea366c4071e591aee1308f268d5f0184750469f81963a8a277c13d09dd17260d185c88d2716a46f2468f82863642346c133137d19860a686ba8c6b098c35746178b3218d22fdc3c11b35001e0038a9e81a3095c0688242829f0c640a745c9805210fc0c445c186e638a2103c4eb040d15e61cd899e8a7300cc01781c8899315dc2b884c51c4d046e08d81130201048603c812088af10a40b6443b90b62464174892082cf059c50c4423826e03021f1c71b0e3a100a1f0c131027604dc41f437f85ee0dfc61e43df9d7e12821edc1d900b20bcc2e48dfc87b31664366433f80b60bac23c82d6866b00cc0ca43278ad215c42ab429f86ea37f213ec0c5023a39fa118c0c903c907be09980e483cb04cc07341778b223bb20a7c01b07b5052625681ec8153164409c80a91df1049e356850c824b1a047664121803636bc0af411983560792070c23b042502ee20d8e070aa22c7205cc5911de9001e05c827d00ba04942bc8007004e189c3478a0b14be28340a4840d1532038408c8231042a1a4c54684b11522049c090815f154617cc05d867e82332a9418a8a9081c3001c3138a5f081a2a4409384c8800f001c07080b91522049c20582890c7216c464585051e25001e0708a91024e102c144863b0d2218fc2e980071532046454d832f154a12ac1df81ee82332a441e083c505522a5c2e88df315460b1c505400795220f0c07080b904fa0efc2058127000e14e45fc8aa50952046471b4007851218ec348863f0ba618dc30a83c307820a0c6fa8a8d029e) (q (ReplayFast.packedGroup 6 0x5c4359433f869601d4245833f07bb22344a282eb10cd0cfe49088b10b1e04e41e886710c960f742bb8a1709163bac42e833f12550f7619c81b104b215dc50b88b10b1e0f72553c70b0e1a100a3bac7730eea100a50bc223142d294e27880af0ae215dc32e861f14a52a9609c80931c82388a551c48512452a5e4d988b094e70c041d64a53867a3a5417a81e7098925e6000846c921f21ac0ea890e824b0494433487190e207444bc493d8b1624f24f9c96513e3074443d49738a42132c29f410b878e042a4b8c4eb13e524f61c683c882170bbc085490b806e064a441c69f1d721aba362c2210d8920fe76085408f731a8407046358996246a215c38d027210aa2afc347123903862c384cb01c102a663387b88003000424286350152216c0e7886e815302a431a887a861f04e418784cb0abe20fa438c89310c3073c43848439086073c42346358152000424286350d83076c0e889648c6b02a4000848516b107961d08e8a824f22bc0ea88b4824b24f40ea890a8153000409280a9094211542338a9703ca27a431a85ab04320dc443b8075111613ac2c3834d10fe132c09341e5890621f417088848217218417088668153000454b807512e625c413081250002120c2b88475015227a443e8877077a13ac0858245049621e444585210b0e118434085630d6e19442a08e490d5e0dc414880eb1105042e09280a912e60154428804910a221145398093069a21fa054c973024a02a4122824b10f2222c422810b110902a64b98971024a00044228851110a2a5c2418571015204e454c8049071e222c33985df03ca091c43c40a988c2161c43e888510a204e41c6868d00921b043388a5313e221e432580db0126392443f829106de0bd417e80a911012a0e580850c92ef08ec0c84973824a216a4b8c125000212144374125824a07440008483090a25c4172896692e304940e88001090a25c446341278a86049c35e4971824a0744000848512e625c403a8a8312d525c64b9812503a20004242896b0c6a16ac02384a1143e0d341ac846712d22f84265897092e700044b98a9700e925ce09a812503a200042418485153219dc239897311da259c0218ea492e72a643388591076e12142b48475048a092c0a08de5044625cc27589631e0e25c24b9c9731d1a25da54cc59107a104960008483024a0b9448c49f39e0e27ca51bc9d100e9049609288b08c27002403441258c260004241856908ea04d451b8245049605046f28ef70446049448c8921122a249c03a8913077a161c27584a10b563c1c22a83710d6e1502092c261076e24544938075122614842c5838d09d6049251bc61300aa28dc4724a978c42106c2504a37946e2484022834d136629ca541c2290c6929ce2d58e3116d528de02c838f008a04d4037ce0b00dd184e0008485120102d605a821688573b0421540018002184c46a48f7815e0cf2309c61303be000442246139162000600084430c2623da516c5550b55277e47a8093136126ce4728093123523de4d988f70886000420d848b13be2a7c4e189890c4202ac5418ed100e9277e24588f70886000420d862113be22140ef892093bf01d44ee81df10fa0b9c53649dd887627467758912911b0bcc44648f791ee26ce4a3897b1245251e516893183a6077c43748f78002110c20e822302e205fa460c2250a35228e62b819b17012236173886087bb24841ee891280fb01f4443485997ba14245f047798ef22ddc0cc8b8c8ef306940cd8c4c8cc3066c5bc46218ad215dc114851a8c2736fc2d545f78bee077c0ec890a8bef21c40e9886684b3180c12c45c9815608ba221c44314e2110c49145c7844228da283c5091da113b610e850e8933024419b444394c6287221ec0ab040d035e1b6836701ae385a212c88d03b627421f2c9df11ba27742c883dd8272188216bc59507a108be0968e57018108261c78e5a840b0f9426741e387320db20dac87310b2248a000c3ef0001063647b812882b3109c79440e18726150a035c599136500060c681590ad200040da8c6700d605fc07081c102263794439406b834e0694035815912be10140bd8b89085210dc3438da303c606c44bd41e3834a069c12c8bca836b0634000806b1245058601483dd031101b605a821480d701ac0d381a5040901ae035848b145901ae1f4840507ce12340d8806b092e125403681c117ba05842f986070b923302036c40517ba05842f98da3194e09646af406b87d20f9c24681b10ad206d41358159080a11d4104817f04ee37940e0812b040a005c0ae85f30bee17d430386130b62078c036806b1b06293c5a38b4319861264014866103120f7422184390a0e1a1433c865307a20b544a24209836209ac202817b040a005c0ae85f70c26078c036840502ba17cc6d181b11b0632a416b8d60836b056450e81a7034a06d44af420597d206d624d8bde800300040da8923040a25ea0dac18d00020fa410481a7033208bc0da8cc2845f126c0da8cc6841328b4102c56900aa01440a088a302f63792000c18d0ad200040d3819910e6122c102805500a200cc50f80f519860f5c3da4205800221cc245818d0332069c0ee81df111e01441718a728003063450e893f10d2075454b8869121a122c4a3805b077a04ec12d88c10ef20104202847500a20b9401988a300de05940bd81710b8e) (ReplayFast.packedGroup 6 0x6f4287850d0a4a14a40b4840904091726087807d0002197c1f2455f86f203246c744e180fa25ac212824b00fa23b403e810f084a164409c80bd048e25b4241896712c6031c170896e88832fb40ce8bfa884b01f4087896d08fe00042af43e592f602f205cc59101710c062288190821f251c03ec485021e01f431a422f8c9e1ee4355410f80fa298c05e407d80fa121446a807d017a077c422407d80ea01f4117830107ca092c2b48485139609144c7852104ba161c24589a9077a11d442e8887131204d402d84eb01561a1408780cb0d1e26f2180c22f00fa121405e8301138609dc1a68247043221744c78887131223d44ef80c700861722180c22f00fa12141f2885d069a09dc10c898911ea272c4d8858706010f9624289c2867b069c0d28b6e860304b404984cb115108be24280bd10ba2a6c0ef807d091611d4117824b048a22141a6858f03be21dc43e888b10fe21e427583bd14b2193a117c07d0602121442e80bd15360cf40ef8851015602f40ef83e5069a091c43f88790126031c024822e87cb02f40ef80011166222c22e834d111621fc05184e10126132c622433d817a077c43b4301817a077c44241f39de231c2084c1a70332300205ccaa50212024c70c407d80ea1a0c03e833d090a122c05e85710ad211d42c881f307ca213446c88df03b613ac46e8de5022205044568043017e273c05c86750522238c32e836f05ea0c0447b88e087cb07cc34183c7090a122c4c48a9f1dd507ce3418485017a2174538407d80ea1a0c32b8219067a0f1c242848b017a01f4212861d0b220f1c242848b036211d40ed813d08820f9454c867503e629da03ec683090a221c3418657078e12142458a9f027a09ac2c88219078e12142458a990cea1ab44c484eb0a1e1434204807c8d0702f432b81df09161a0c3dac2e710f91a0e0ef83c714d9195e42e80bd14c6121431aca710179187644a87b51481175e38b821f0f850cf624280bd00020cf470780bd090a1eec1e6c1df0dc90cf63db81df0dc1042e0aa815302ae3ba205ec001067a02f40858d99090211fc1a882291dee044c2bb8621079a175c109822902ea147a2ebc4b909ca100c0088a4a867f153c23840bf827a0ba41e840bd916201d419e8d99017a042c000847f0496157a05ec0bf069a02f2191c3bd0d3e14ac3414207825a081c137430f83aa1d4a05ec0bd11c9030648c8293123d02f605e8a43025a26cc19e830f122e164c137862d0c6217642f280c102120e54072430f9276241c0ea8862840f18b431885d90bca219205ec0bd069a02fa05ec8e5017e09dc11182071366042c123848304322464489891510b60ef405580bc840f02fc12a863509c226cc051810b04ee086419e80010446081c42788eb11ce04d445b420794ae296c23f85710aee04b4187833f10da24444a8893500b202ac06085d50bae18742dc8657040e031406481e70486255c2628193007e0db417a837106450cfe09685871152244a187c48108fe0c3c19f88b78b0e22a605584eb15051d6e141816b0ed9197e23f855f88e2128219fc75b0eb2389a187c77d0efe100a085c65f124502fe32f833d017e049412c830f021602fc19e8b58861f049c4204259921e2502085c86910be120c08585c683e712bc12c40bf80ea2484458885b017e197c2b48de50256248c2418113022200044ee8481090611fc2bb821303ce0cfc0f985910ae211d448c843b122a273c54c82910ce20dbc3118dcf123d07ce0f988a8817f02fc32f8001116204e410c85910446244c49187570eaa120c713843b153219d4257855e817f01d42b480bf02823794122824b08ea248445885910432088c18740bf80ea248445b88b111ca16442b48de50256246c0498e231c3219d408485d9017d22de10c8223124201d4458891b11ca244c2c880ab154918d631a89269167111c235430f924e0edc31a830f125a25c449b488d82a6055c1084865941a0302354c5210d6e14fa341c6650d85197e19e89468c9f161c265850c867b0cf455145e98716024c1e58e3f017d0d6e0068052867b0cf41a988b1111a287419e848b000215c42b4857710ba09dc0a2892f043201d42c788b306b6126c1eb83591226143c35886a90cbe187410381e7098a0bd477c886505d6250a1adc34d04ee086449789131236216c48c84eb04be163c09a805b123a0d6c257c6ad14a6131c776435b877a163c2b884750c9e1af434185e905aa03141ad8291123e0db41cc8927095e0382459c487091222a63ab8755080522361a4833c8a3f36840bf44f192522a7219ec33d14390cfe0ab82830986100a19ec485090e1224245800107ba0cfc19e8ef7028213c445f877511d20d44310894d09a636ac049846b14c113c677b81410222121c244848b000215c423a859509e222dc55388411152188426384d3096e23144e7851f052222f2278c85d125e3bdc0a0812b07a219d42ec8351136602fa19ec921067e122c1ee885d08ea0edc2ca888d12a6230c4a48933015a04e412f84f107a219d4338865d0d020cf417a886b076e15c423a805b139e16e4148835b018a0dbc4aa488d8b2a0cfc24583dd10ba22341db857108ea22dc45988411176097c05784eb027a016c1e889cf0cea19c4148865d0d0216e419e835b018a0bd445ec36f1179223624583dd13a221761118ecb0d67))) (q (ReplayFast.packedGroup 6 0x286446e4a3f857a0aec5e2496d80fe25b2503ca0705720b146c14a079aae0afc6a4429d88960a72139c13704e5059e0b38a0692eb0ff41f784708dbf1b7c5d68bb105422eba36fc6df1a320a9c68b46df85721b7a432c2b712e913c643284f08823104420584151b1922d620588b494530ae41628c86943b0ff41f7846894330fec1f68468839b05540e64a0d84d2169c24285828d47287458a8ac1141a06a40ce86a3143128365608a1d162a28341328e1315422c141598a18943b2b045478aad143a066475f8a6a943b2b045478a0d941a285e1348900941b10d40d98aac90cb09ac43249758d960ae415a8be4909704dc09d884a83db10a40ff84390d0e368c30a816f000a07b2364cb0f078a1b241e089751be62cc2364cb0f14520ab459882c50ba22d4a17dc4ab05f5108e4948dd5084517061b985c11d7a1b221bec37d0d9127fe71384a493e304cc73649ef9c4e239a4eec55108e1263e1aa898f05bd274610e86bd0d5a193a4decec71d3926ce16c82db0aee263e091834492ff14c41b7497d81b63a6a30ec59f073218740f1403d807a0a724b8c0fb1c610fc61f8846c92df00d40094087810e004a4b6c4b103d925ae17982eb134d259e1808f330c09258e13384f90b05255624288e683d700fc0f5495389ee146a4a8c5a709060f5c08a82de929f000425248a3914606940cc8b96929b002c028494b87f60fb42384949808a011c47249399272071a25ec4bd03ed251e3df87ab097f132c03a44bb897e12ec2c149458402129c4a1c063039125062d48eac9273018c0ca450388aa371225ac2230a0512ce25a84b30b0524de26f834f09c924d6097804301cd24ce299824284e304ec0ed8270925b13d427984029257168c71684f309a6146a427c47905d61272286c13b1cea01ca211c1e1109d09ce05684e90b2609cc31685d90cba1ab42118ef906321432494c595027a0bcc1e84927882a19ec256894a921f1e8c0f087ba839b054c0e6490782761a6a482c13b04e123de25b830291eb338c67e831d1819224644888f503c2076c4a74891912222840ee886291eb24ec54a89da917722ec6738d0d06423042476c2eb1d4d23ae2b88565093d1f4609f87d091d31e2c72486530c21239e2d184a4916f0c8432c414f882e053a106c089041908e609f82388b6b07642da410586e60412054c0a9116d21e622a88788d0704d434141e38a62078a21ec21f0879079629881e480db140403648e385d63a02053c0ab014d238666d8cd1058a2e6246ecde7117f22fc15b82bf054a2eea46cc8d911ba0adc15f8bac91bb2ec41628d1891b334ac68f82b9176d176e24582810bb60f92464c2a51a2d231e16182b5176106b603080490359231615a82a319c122de5ba8843196e067c5d341a1834222dc5ef819f190d113e2278296917f22fc15382b91a8522fe5e282a117a9176e0058e0e84db030c2ed826c90fb0aa45e744d1882a00741908e3509a120fe43e883f1c3522f615e82c319c522ee45d8c150636301a45dc31f063a33b245bc1a119851c962ca8724834322dc0d08e96916f2dec0d18c50840f024c103484396ea068465b469b9cee1a6c4214659946a106400f8658916b105464748ad990236b464248a980f60c5c70e4897882e344244ac01f1e5116de6e48417083233b2016c025029600b42db487d9c360c641908ce4899f12ac26744c3803a0c846ec408f8986023a43cc4111bed214e0998852834f29fc0d38bdf034a29fa0d5cc6103562e7a43bc2a5056e338243accaf03423172278c4f1116921be4828e49127121962788a3f1185214e2ca82ed08be3952287c5250a1d213e2cb82728baf0e3c5d145258a4a08842eb48438b2e127241fcdc7181d1f4673c8dd28f73165472a472593de0f2a38ac13f0dc7166473d450f8a1e1c9236fc2ad1a4505de2c889ff02ed082609e82088d8f132c1c48ed88d77383404686c7058e0b0c6a14209808a0822358c293179d1aae012816e8d1f016c02c897e86470dec1914683826e04b4429465f827a2a6225cc4b9065e138a184c6a10a79023e04783088caf01d443d8221108918d633c80be8c3b04441eb45c98e02075c37740e98bca03a22a1c00b009d14a6739815a8a4b175c10e87148a1f200c10d87d089c30e4441f448d842605ec10b43f787ee0ff424644af88b6362a212c7a300ea088438943e5889e0a6a0e0c4b91c1100c6018802f025106362bf857d0382070c0c642358afe15f4180890b1b71081623f847083cf002404e41bd8aaa128205cc15502ae1fdc53d87d480fb02e405e807d03a2211203ec07d0172231a0b4c84303a2076c46440b980fa02f405c8169037a076c4b241bd82d201f44374169817a02e40e789f0821f043c43a81db12f9043e0e881cf112d02e603a8169017201f405e810f12f628b425041698172043c03e80bd000210940e8897b04ee088c10c8349069a16ac1b884a111161b843728877110221fc22a85871c4e12bc26586bd0a8502e605e84e103a2221410284830b92092c29b80bd09c2074423a83b7027216440de824710a22a4405c86df0dc621f443c88770306031c0558168837b120c12580bd03a215a423a8577048e088c6f281130426085443e885110f2079c0b280610306031c0de8ec904690816087807d07c905a6275826100c21aec30886b10d0a) (q (ReplayFast.packedGroup 6 0xa44be87af1b42064c3ab823113a605360d48041014f115442140298f3e162c09683cb0ce61a842ef86710c4609ac02f827904ba031c46b85410a4226ac11b81ef002a14fc0a681a3005212b40538d8f00ae2abc3b380610ea51ac61ba88828cd30a04141897e8ca30a0455641878732094202fc05f030e194439886e50f762ad43d382eb07da0fec12587bf0eae11ac0ef845d1a01194639885a907da0fec1258e528c93050477b418780be061c3ab86490b520fb41fd8e528c931b9406e800d009a19222f3c7bf0f5e162422e85e68c930fb41fd846b00861eec0ef8ba708ba1efa0c3c05f030e0374006804d0c91178e2f182308c930fb400683fb048e15540ca8da10c8f02a43ab40ab850602ac05686418f9605ac41245dd850223722dfc2931011140e374816b0df113de1c5837305a31b5c55586fa830f017c1688186879f0f3c41b859510790f3e2c7859110690b56140881910663bec41d42d184960fb400683fb00a211c455442cb8556359a0c3c05f001a013c0c342c985d20bcc40a427d8e6605ac3a1425185020a0c128422588f21ee20c3c2810d760fb41fd894108d9060614987ae80bf017c242864080bf2ad43f886f105020a0c172805f0fae25f43fc8293044a238c1408bce815f267c027405f80be1ff43788ab50fe20b9405786b1100d02be057805f0ffa1bc455a87f10c8200341408521133e1cec027812f008a0e5c27b8bd30bba0a4c311827d1daa1fe2057c05f0ffa1bc455a87f10c8206044038acb015d060637882e50d6102be1b8825d156a1fc402d83bd05020a0c29080af0e76031c27b85dd0c46198c2dc869f014a1fe413e836f0ade0d143fa80ad0e2d02be29083710b4e2ad43f882e500b6213c1d287f90fe60a4c34f86690cc6192432886b705aa157428182c880bf1bc455a87f105ca0ffc1f68281050604f40c083710b7e1fe44be87d700be02bc403858b0a420f3c33985df0d42061c16882cb100613dc39d839f0fe61374265853d055634e227bc0451cc50b2e3208ab50fe206041b886f105ca04f405788070b160f3c33986a105060a042df87f912fa0b2c3eb418783020dc43788ab50fe20b9409e80af100e162c1e786730d4219c414182810b7e1fe44be87d70c820ef4783818710060b2e2d185030a81061e14184eb09d21f0c0b587f4815f0a0c14085bf0ff225f43eb825d078206041b886f1027a2ad43f882e50c82016c1de82690b3a17ec298873b0b06031c05788030b220e3c3b140af92c613dc3e187f5015e273202fc18106e21bc409e8ab50fe20b9402d805f0aba0b5432589c480bf1bc455a87f105ca06041b8805b027a017c32382cb08aa16fc3fc8641079e19cc2ef8283050225f43eb83711cc61cec0c385651b89191e55a87f10de2016c172813d03020dc402f85bf0ff20a041418041008a1cec0f2839f030e201c3f9851d0b160f3c33986a10592115446e42c985020a0c164853d0c8b0c546b245bf83020dc4378813d156a1fc4172805b052616fc22a805f11c60b2a02fc6450c92192c33b805f05a916fe55a87f1052606041b886f1027a0b94320805b156e0f3c33886730c96198c32382d50d3e1d8c2df85610fae201c35c82490e752ade2c28dc483031bc4320800d00a22ad43f882e5050206043fc837505262f4c471c0470ec50606140828312fa2aac76a83670fae1cec08e85311c9e201c0c08dba900303e419b464190021bc432081df0ec51ac6378800d050226e430e873b009e1fe402286b08c83238c55a87f1100211e437882eb05022adc3208acb15821a6424e845b100e338456383a70d112b1e378800d0e76013c0228b9a95830bac02d85cb0ca601c4744804505262b1c39d464185d6016c560864100e22b2e09a8716958f1fe4427c39b15551906175805b055a0b147448641109d2b0623c85c30b96192c34c8e890556127255bc58f06a6200a471c6f1156a1fc440082eb05021ff42ca88e308aa37aa55ac48b0502019c3024ab186323082557c28109061812556c48305b12aae0698ed4861f0e4c1bd8832839f0c3c36d81cf0db90c3e0ed830e95530a0435d4aa79cb23abc3c54225801a0142089c22509f2084c0898de8954b0bb422d87249417106c50549f18a8e27f21c7c0c7071e01244f84aa39a9a30ec18b8d7c953b151c2374a99888e11242c14a67890a29fa505ce0f080611340e449df93be23524c4c8691416256229cc2ab1a45135e4c488d504362672269c4d309ae100a22bc9c305de221a21fc43f0936299a21fcd49092e355a0cec5390099062676984a6800706740d9843f08ae000c0c44a95857e2e12548c35100f9281e5038be9140e2a445ee4a8f856e2a3a548ca07056e2f0a547c2a51a8129c62268a70951714e40284a83894201f42388a7f8b3a129253bc5670aee1292538c477032200dc0e54a5d88322972536cedf125107b625681ec816b140405a408f86c2023a0f5c1eb1c9a0a624b3c1710395179e1c285e6831f063c032896694d709941318a8a89f70f0c27d4a5b861a028c45d4a598b122b7a1afc41b08d9041e149852b01961a7c1af8669020e194416a45ed84be02ac2f648ed80b623b252bc37505260d7e1e78ebd06bd1a26155868894a7074402c807084130bbc10449e58b2a24a417989e4931704bc4c54a4b99da2ea415c8d029487) (ReplayFast.packedGroup 6 0x1eba1bfc4cb0b0e1aa21bec3930996161c1be880b0d3e198c35b897286fb0e4c290828105060bdc1be8d511ae6198c15586b70a79081e290813f0d8d03a61b88aab061d0386103852101ca037402980e1076208241ff83ed09ba01d400680e910360dfc02782810ec62f4c32885be86ff011437b40e98b0e0a0414184cb1aee36246aa853f055a0c5c07486be840f039406e805301c20ec4419852b040e014c410883301ba0044141809d0e4e024c1bf826f869220a2104c397072a2082070c20905020a0c1c7826f0ade03841b3438f85020a0c2b283d306cd09be13780e11da90d9607287be81c303741ff83ed00a6039426e8075001a0a0402787630ca2038437b87090dea132c5e68e15055a0ae46b640e181ca1d8c328804506e2031c1ff83ed00a6039426e80750502237422a8e9d0bca1afc07088210b0e1502070c28111ba115414180e110320b945e68bd9062a2ef2137c20902220f5c00680dd009e047c1e083ff07da014c07284dd06ca160c4a3807d149508260728053036e1474103c00d01ba013c1038455018e039403a80530412207441d86ff072a161c26589bc8413031c2c8813304121384384420780a6039406e83b31551039607282830bf61cc4072818700ea081c2c887b2840f039433480c5030e1ecc10486e482ef014c3d5410585020a0c69f8d6f062e30b2072c7af020a167c029800d050226e41c783d7022a013c16d80e50e821cfc36b837b05260b946b340e58b56014c1c180e50dee202402282e517b503963d1838300ea0ffc1f683fb07ea039410383e302ee1c62103c5930442081a072c7a3026201d42c980cb050605ac287826f0c62179431480e50d3e024c38c439d850211d423c82d90e7d0e3e08289b905020d6c0834271977a0e745ec41078aaa2372082c075020a20b43b885910df60bbc09e83cf07a21e4c33e805f0c6609c2082c10700ea0ee42c881050f46092c3ab838f0e610f3e177813d0cbe011c33b847314a504161ba8e290ce2198c34f865100ea014c40481050e76087430b43b9820e014c1dc80750b26014c40e837b07fe0fb41fd83f50ca2204434f866d0c661dd413886fe877320741bd822d07fe0fb400683fb07ea0a0402f87a3032e1e5432888110526092c3ba83ad030632fa083c07500a60a0c0838491156a0ee440f8835105e1e5c3818105076e032c02c82ef027a209c32f816b0cfa1f3c2f687228773041c2488ab5079e097403a805309320ee429584ed0c8220743ca86e90dfe158c361837b00b2076417884730d2a199424e8e93056601c409a871e89db032c29583b9156a0f3c12e807500a60a041ba82ed079219f433c84ed0d0a11d423d86050f1e1b7402b8105027a1ccc2f6870e89db13a427587330b7a140a24cc053103620b43c986fb070e0bb41e4805903b204f47234107879e014c24c805f0a0e11e41718107103620b43c986fb070e076409e89cf07b61c94020869689330f3c02984ed020e206c416882f0df60e1c17083c9027e07844e786770e4a11cc24c4507906a20bc3cb82e10d610c8e14184e909d61c5a083c32306ea0b84083432384ba01d4029864106462072276c56108f220d4417813f05c2032c52b4491879e097403a80531012204440a880d076e041417683730a561cec1e484eb0cea19e434286ad08f61e3402f821d09da12441ec41b785020a0c1b781b706cd12661598e5887970c845e880fb18550e7618a8be082ef0a041418f02821b361c6a983151b15014e03a834702ee148c413834d09320fec1fa83ed07fe0f8c09c8053073a208c14082ed14be3bac33b8473021a1cec16d82d90df2015c1e5410d85da297c338864b1df60a4c744832f1ad204342838d6c8a470d3424c83fb07ea05dc1f683ff07c604e4029839d10461b3c2c8830d04f20a04328880b06ea3bec17082931c860ea46ae8d3b0ce21d0c19886630d7235a461485270a46102c38d84270bdd12660bb877e884b0ea419b417782ee1c4a210c2210841096e12e82610f1105de056817700a60e7412d87310f5e1b941a687b30b221aec2af439d873a09420bbc0530e2610940bb89b90f660bbc372417780a60ea432380ad0506164409c8177149a131c24c442584961092029c0530f7d0b4614184e905a11b163bc879e834704f44f2405380a61e8c21280750e2604dc36286310cf2068c323c34d0f65068e714837714fa1ebc3c3873080a71d5c1f686471b4200341fd826b00be064c1f6847100a602a2014c7b30e62068c014479f995a316c0cf8b988c8f0fb46d0800d07f609ac02f819307fe137c3cf894b0c8d1e7e14180ff10011e1e1cf8aaa8eff0d1c4124641850613a427586408ec70a04521475386b6237239dc2830f8a05ac40545038506140a168c4eb05a11cce141878702d61e4213ec28309d213ac13e4717904605ac3e44309861219ca378c47505b11ba623c847b10222ad43ca44698ca211a212dc25b04c2017c3c245e183b6010c2f0406f85de04f403746bb80b61aac3d38ab50f091aae02c86e48c4710b43554237827a166417783d10cee11cc11b43cb80fa01ca168c7d302d620a211bc2ef027a19ac328823714ce073c6eb878c846f20643bf805b03b601ca0f7c37107220ddc16841a38ca21e9c17486e480531efc09683cb0ce6177c135805f07da00341fd82810506))))) (q (q (q (ReplayFast.packedGroup 6 0x1aac3c2407f8dba018437a405389f20852014c283050225f43d180e1048a1cc402987bf0f5e1d5c0a283850f6600a43728e6f0f75014e09682190eae1a4c37287bb0086179a016c02d00ea014c1ff801107da0a04141817701ca01fc32880af09ba039c046897d109e1fb43ed84cb1c2a0a841038317013a30c2046c17701ca01fc1ff83ed00a602bc26e80e901ce023403a828105060ec40c080fb057204146b980a117ad04161408283062a0f2a07dc281050634f46a284cb10660bdc137408d801a0a044c1808d133e0a840278bc081cf014c0bb80af01d20ffc1f684dd01ca01fc328802d00ea0a0414180fb12fa0eac16a808d09960a846aa40af81ca01fc328802d00a60a0414180af01ce03ec4be827c81f71f9c17087da81cf02bc03f817700a60ffc140828301ce03ec15c8105117e2f44578831517ad04164dc835a81f7039c072859d050203ec670807d094503ee14080e7050634f44dc80af02ee014c1ff801115e2351418c809d1839039e03f89b9015e05dc02983ff00220a0414182a1054e06dc45f8bbf15e22f1c18c809d16cd02be073807f001a0a044c180af1372013c5e982a1178102be03f82811306039c0728651005a03ec17087db015e0a845e0824906b502be072807f0ca203ec170802d0fb6039c0bb8053002202ba07dc0e50ca209440738177005a014c00887e7041202be08282490139028618b80fb1861023614082831a7e35bc18a8d7680ff01fc0bb805307fe0fb405084e30119028614082830c8a34ea046c2811ad901fe0bb802d00ea014c1ff801107da0a04141807f011a25f40c3884f09ba1fb42658d4d1afa0c5c04e8c3a811b01fc072865102ee01d402983ff07da023426e80a10996043400680af05060ec407d8aa2821b07740cb40a190660a4c40c408d80fe05dc02983ff011a0e9c0db85dd021a2bc4149874701421dc20dbc3a706b504360728651074e1cfc0bb805307fe17745788767014301240cb408d81ca039c0bb805300220034140899f009e043404685510142087418a8ab081cf05dc016805306e20dec1ca80e904a21f8c124874680ff05dc029807f06e207f412880e880ff00b41408283030225f43f3807f05060a044be802d0bf61cdc0998669018a01d42c883c90ce6177c141828112fa1cdc3af804901cd01fe03a802d05060a040c0897d0fce16440bb805307fe0fb426e81b70fda1474265807f1a9906060728651030108766aa82ad17cd06060c087a6841320b41498810840f0a041418d73054235f2072c0e50f7507761568d4c832f0a0c13840e984120e4c0748750821b0a041418d6f1a9e0ab45f140e582ee00b408680e5032e077412887e306f6081c2a8825c832f03940868177005a01d402983ff07da137450c81970fd907761b880e5021a05dc01680750506154c41f8279050a092c1d3822f0f461f9c0ee821d144d0a160298011013909e60298011050617ec04e40e5821a039413c427d84920eb213cc27905060a044be817700a60ffc1f684dd076220fc07d876284f30a0c140897d02ee014c1ff83ed01ca1374187825d85063434682831519cd08be0bb8281050603ec3d782f719ca33d41568ba0840f0a04685868919ed065e265845b1a2104360bb802d00ea014c1ff83ed05020a0c08684e909d607744be8323032e137450c82d10996116c6bc838f1ab5077614187df02d61f02086c02d021a1d5c0ee81d300be1e8c123878883fb0e1c1bd882c821b07f403a858f02ee014c1ff83ed05020a0c26e8a19040e25f418783ab045e20ec17683c90cea1ab40868495128e142a086c283021908be26584ae840f0ffc1f6805309ba01d42c78177005a0a043f387ed071a132c22d8d791ab6362c03f83ab0a3a06da0fec19714321d8c0fe87a303c20ffc1f6805309ba05dc03a82810e12132c22d8d791ab60a846c241fd82ee00b403a800d04ee08640fe8a250fd907f622d822e832f00b4072819700be1e240e9875e832f00b40f086ec81cb0fb41fd8281049211b43a940e1848e1e8a016c02d02ed01fe1c682a105560c2449e402d86ca0ffc1f6805301ca13741168075002200341fd827907ea0a0414184cb072609740fe807f040e017c0cb817501c200b2103c2070c82161c103897313a21f2a070c05300fe03941d9836500ea132c1ff83ed09ba0a0407f894b13ea38846a282b3178d01fe03a80e501c20d9412e8731109e08b400883ff03fa0e4c26583ed00a6137400683fb04f20fd4140828306fa09f402f819702ea0dfc016cd771b1235546b18d13198a32ac258807f050a0a1c216844500590dfe1f683fb050203fc23888dc86fb0e4c26585870a420a0414184e909d60c8c3e380cb077238544d9873a84fb0e4c2c3826b12e61af435685250c9d09761b2839300ea132c1ff83ed00a6039426e801105060df412e8aab014230fa12ec27d06fa0a0c0b58365072601d42c3852101c209741e7884f0e860eec1bf868108ea0f4c1ce84a50e990f3e141816b00a60d5213ec37d050605ac03a80e100a609f4427835487730a041c78e850cc61adc6b682b70a790e3e1f683fb05260aac150873b08d236121bec365072601d426583ff07da014c07284dd07f60a041be8d771aaa0aac2388d8a86fb0a0c0b5836500ea0ffc1f6805301ca13741d8837d01fe1d8a1bec65106fa) (ReplayFast.packedGroup 6 0x55c1fe815508aa151c2aa829b07ae16ac30e812b0222090c3aa805704de1b5437986eb035a1bba137c05702aa011c5c881830fb21f5413687e0831b002c02685a700ae05440aa81cd0db202f40ea84a3145a1d82072c0af0e5e1ef4007809b0e2203941a98075069a1ea42658093187502be0a88155129a06344dc80ae831b0ff4005829b04de1b643b28761031a26e43be418d80ae07542c6871d120a18c431586530d421abc724876f05660ac402f818d0eb909be4a6824b032725d446e403f807e114c0c9426d80b6076c09d804713220a4c038855d1d6a170a12fc58908b63b9212ec5770ad2146a12dc38d154909463018622801b00344f74239801a282a11bc00d09a508d60068ed6810f00340434233801a25ba117c00d13fd033600680cc843b00344954215801a24b2104c00d0991081e0068dd083fb003470741fb801a38b20f7c00d1c4d07ae0068dfa83c300346f741dd801a3672059c00d0165004e0068012839f003420141cd839a066444441cd98a2066c5bd41c5894e07ac227894280d702b40354137826e09b20ddc571094906362c68540830306340c041b7883222d20d1c13f1095065e1df8a0c830f162c215418188a208d20bbc0570f3a04760c187548197032c6ff411380ae044c0ea81d90ffd044e2e48056821b1dac33e80b50bda1d62085c2f1008e117c2e640e782160e44073410b8e8a0ddc3a440e7870a20aa070ca5f0cea187c33e8671076e097c275843d0bda1e74119868080af1e0402b810b01ce0384174810d0e01042e37087811e0a15dc08587990f02015c08987a102aa054c0e281151dee29a4388411380ae04f43c08113021a3c142bb810b0f9a290410d872081c303840a981551b7a204a089c1e10dc5015e02b87b0821b054c0aa8dbc820f1f9402f882a820b016c28640e780ae1e04070810501ce1bf2082c0570f02038417982eb101d03ee2778e6901cf0b9c37940e588020fbc49b40e180ce122c0e6405782aa054c3c081c51e0a045402b856908ea36f4200815107de176c070854307ae03941d18a1d01521ddc39486d9017a1df4022812f05e22962072c78102a605546de8f050ad2071408a840107de176c07083d70a86015c23a815101ca0e6450e80a9117e1ddc39486d9017a377c3be40e587de1e040a981551b7a3c142b481c5022a10042ed80e107ae150c08383b081c315a44dc83d7143a03fc46e40db87fa0fbc236815102aa253405440af92ea02a202fc0db00bd02ae28885150b05027620c840b18c902364d782f310fd01fe03f88c519ee0a84673407f99e633f41548ce280bf055c0aa8535048500b65ce8ce1058a33e2008c2f105c62122006c7570dca003402f8011015e068c3c2400d813a00b41a9800d011a01fc38f400d805a0d4c09b8011001a1b9421187b281431054144409d879a0042046c0110da60bcc38f4053845205fa008c7bb011a00441fa809d02ea00b41a9835107da1ecc02987a30452147a029c00d144e0dc402984f70ded02764aa802c811b00b43dd8955039e00b43dd801107ea017c3d18175045205fc47381630c4101fe006807e802300b4113801080ff16643e84011802201fc01684f91b6202340e7809d01420d4c37f40a1801a00b4513837103de13dc38484d90ded027601684f91b6204ec0e7800d005a0d4c1a880530e3e02ac13640538ca204ec0068599046e014c5138389101101fe03f8011005a0a0c0b5800d0e46209c09b80ad01861c0c2ec81db06a618b46e9883480ff1eec008802d09f236c43ad870d015a04dc00680c30bb218b4006802d07fe0fb41fd83f5039e374c1a98774802300b43d185a509f20ffc00883510a3601fc1ff83ed01c21392006c00d0e2502362d1851a80ff07ec089405380b60ba472380be805331844df8ce2801b00a410c800d07f60654029805f1d86086c3cd4053805a00a410c800d0502014c3d185a51bca09dc0958115028236dc04e834b06a201fc16d80a080ff096c016828106960d4416d80e5011a1bb437c86ff0dae01fc06383bb015a0e2c04985ea811b07443ca87910e5a02343c640e58f1e074437b409d801a0fec0ca802d00220a041a58351013a0b6c05080e701ca1e3c37b87dd01d3010c0c18b8a81cf1cb439b86d70e7e060c65982e90e95039614080931812302c5b18c0d059e010c37a40a187fe0fb41fd83f50db61db43ba87690e561d9c046c0ad05d217a2029c02d005200341fd819504320ffc1f683f5039e014c0bf8d9306a602841a8808d0ebe1d6c3ba87690b82196c3b8872b15560dc463c408d805a0d44046878f03061f72046c13701ca1bb404687e681cb04dc0c186dd0f2a023604686e2814300b42828cb1195e312c4df8cb4811b0a0414182f3011a0b243cb87e905b60b6411c811d0ae20dbc417408d9c7a08da029c3ed1b4100a6014821b0f361b940468029026e086402980a1005a13e41358db10f76243c2cb82eb00e60d4c23987b30cee02fa050c053005200b43c280a10b32039a057c0af0f65028601680e50cee0282072c473015e1ecc174866a815f0d4c01640a1817e039a029c08d0052086405087850f4e00b4057812300a605940ea802d01ca184433c86510f7624a4073c3530f65039614086f1037502be14082da81432ad43d3408d8052086c3cd808d04320fb40b8851e811b)) (q (ReplayFast.packedGroup 6 0x126c282804b0d9205f40bc8ad715b62afc003854f0316070456680c51575029e31c85b100c20d7402e8e10812f01ec31c85b1012e018420a802306ba01747928e110a1229940be8abe812f018420a86390b62008c1ae805d086e126c562407b80c2008c15b82b900f628bc15085ad166d01ee1e283c100961b242c08061004629741868321054217e459c402380c2012c36480230a0a0d4403d8b3b03160cb44c08b4b014e292203dc0230a0a0d7402e8b1f00c226fc7088a790d16189c31e83170e35008e030835d08162c7c500804b0d920efc1e183b51426292400e80e106aa0c34197832505122d2c59d86370c7e18ec255807b0b5e19542e9869105f20bec04b866f099e0cec064812d0186175433185b91d0e008c169861881d32974030c06116062c240748b07059e0efc1e28ac3020603ec4f3410396122c0c0748b07059e01841e282ef05da227207dc49b06b903a658485d10b5a2c5c15f8a1a81cf0c3407340a7814e130a073c04b14061b22070c04b0d9222a459d818b13022d2c0708ae081cb17d42d88dac80f312b40ff80790d3a19ba070c41515f9036e2dd8622819f0cc404f40c583fe25b2057c4171429029e25484ab095a2fe4571407187120dcc4ab40538cee11cc02940618afa15ac252405f87f20fac236404b8096017c15482a31611012e2e8804a80bf2c1c15a8b2e80970f041e28df300960aec1638a228097012c517404d81ea1ad2007c38d070226ea005c6e1001e002c0aa80610eaa1ef402f87a1048e092c0bb872f009a010c5c5405f80be164c2cc807506a61ec202fc26b0eaa055c0aa89050c621794038872f049a010c02f89330f5a031408882310bc21ec41b8859f07ad01c63aa805700b226e43d882ef132101860308056801f003c02b86e100c307540ec87b7015e1e82007c6e10a6e003c4a680cf014e036c03882f100c1036e4ba85a71b51029e29b897500ae055407082ef0ee6029c3fd8461172a04ec4e48183020d033e29b8975001e033c2d48da8819f14dc4ba894d02a2055403882f103421d52030c05708f6036c030876081730b1c67540af819e003a053c0470ee501c606d877680a704f4038400f8dc2003c17287a4801f015c029800f0172076453687150172014c05780e51cce003c02b8595014e1a6477182af05660f6a072c057102e1fbc12582470eca1cf44c587d8817302bc029800f00ae1bcc38380b90dde092c12386d50db21bac09981d303061e2c308867905ad02e6379800f00ae014c23d81d701f606e409f869b0c62194c1578e48815f1b84029800f00ae076423d813d04b5029e33c892880c3116c483400f801e002c1fe829b129a064a007c0570dc2014c0ec80610362123c1fb8401001e029c131824b048e16843a4873d0e521cd41df80cb03061d14474853107320a442c1836706820d3470b40a780ae1b8402c805303b211ec0a88155014e1fbc4838ea7029a1d92053c0570dc2016402981d900c211ec05780a70e7102be29b805700b2014c0ec847b01ca029e2cb89071d4e241431886530566399a030c6e100a60184097805700b2076402280710b8618340bb8e0080c3015c0298061014e0164057877d048e1d840228ea6815f014c03080a7025e015c02c805f0086294c75385c30c9602bc40b86af106102be12387a0814f0374247805702a2002c0aa8707048e013436c81130dde029c3c140618dc2015c2da805380ae1b8402c805300c202bc073810301721ca439c8599132102e609e805701d204340e8804314a611cc33b862f0d1a06e440287d50a6602e2074c05706f203a43b081d51cd1040e40787730fca1fec02f826d1055039e370805300c202bc02b81030ee61f943a4804300be091c0978a53105620e42e280c901ce177c49a41038016018402680570dc2014c0a88155027a040c394873503a2017c12387450e9e029c4e94103827a015c081810d03a2010c52984730cee1a3408e87d902ee2a9a08ec05f048e20c2086c75d00be1dba081c75501d304f402b80430bc6294a029c061015e05440058155009a03a402981cd0db1014e02b826102ae05440a9805903a2075439487650ee61d8409780c7077a014c3bd870b0b22297c071810c81d303a403080af00ae1b5437986fd0db204cc06381830f16184430786790c4a37e42ac83d081d30184057805701d2203c3b98749030604bc021878b1d5e294a074c00b00c20134116805701d21cbc0bb875500862a9a074c05702aa1cf4074876480c302bc02b80610256091412581030e0e1df43f588171072060c0238aa6820704ac1228061015e040c3d882450f3a04f4290811d1c961d9208ec057031a184408e878a831b162c31a410380ae1bcc37e86d90dd6162c29081830f16184430786790c4a37e408183d082570184057812b0dfa1c54377412b80ae038407287151072203c12487e50ee6060c474878b0522183c0f286251ce220aa072c0570fde201412487d50ec2060c474878b0522183c0f286251ce21fda070c05701c21fec2c689050c62172c33540e18e2a1e82030c05700c21b840ea87a080c31edc057805702a2054c0a08245049616a46f2805304461d540e886f30e0e1bf436887050dce018423e858b02720382057c7b7015e03940aa81510016013409581a10e521b640c68045173d04ae005804d0b4e) (q (ReplayFast.packedGroup 6 0x69e1ca839713d902de0d38983016d0756233859d03f6078427d41d18b3a1294250855104b90736199822e83770ccc00641b99d7e05fa0d5c23d03ed06a64908075144222c206ac0cd01a9026e77e8307013501ee21a807a826f24bc09b41a79a8e260c5e041a5883613720d0c009040100362d18a77001a106c28d419d857a0a8c15a8bba833708841394199803a2d820cac8c71a4e0ae45d940d581aa094a0c6c001031a33aa0c9cd0919b2142468641918bfe188a0c6c00110e9061e2ce8467045d047e0b2843502ea27c408f416982060ae41508b9c82af102c2038cea828300745f7413f8826225a031c0631bc900ee01d8a3a82770504349410f882a106443c8c908213030c23640d19a3214246a640b785422f4a055c4310a3613e40ba409b8a6a29ea031c5a108dd00c62ce849e8003000425080aa800300c42a8854b00020344031822901363afc28d817f09ea05d2031c0d1006215442a5800b000221cc23384651b9a0d2c10a851b06a608640be8227094a064c2bf80a500c60c0405b8249028d018e083806305de0b8415a8617111d0296052805481a301f4018854b094a02ae00080aa814b03d409d403188de055c237807d0b661154000814b094a156c2b6810f032605a40528ebf02fe06340188109007e1b7a018c24f04ae182c02880f500620342084c1950d8a041c263822105de061c44c40a5800211bc03e855b021e16cc0c98169094a15b40a5800b043205f412b824f045603340c882ef05c204fc0528063056a185c43d40a5807e11344bb890b021218140528421111d04fe30580f500a204fc12141578b46055a0c8c5c713e506363608656816f06343048977121606440048027009602dc1a18208832b228c0ca85090d89018e0318199034a2e3a0c8c241032106560cd8199034a2e4a0c9c87103b621820abc4a5129e08120a5c565037502ae498897a80630834018409b8b4a02aa04bc4650b3a119c2a38097009501361d983af064a25f2000c04d090a156c00040638cc2313a000c04d013636f40b8817b0002393c03180510d8a2554465409b8136299c026409b809a12142ad804d07be0134250814b02fe06fc4fb817f02e201344aa88cb009a12146ed809a82970134242824f047605ec6ca8123094a04262b385a3091a08aa02bc139108d01360268057000305e40e380011b41015e0268a8d021209140bc805682132a3442e8109009a064c0ca81571b42015c08a8405083e091c11d8ef70d6a2a6c54481a1029606a464e8d1f1a6610a400c82890c7216c4527843682972e0c5d58bad176a2edc0a58429095a09ec24a84370d0e116433f419582f201320c9c17d009904366c285091b05015e0d880571b420fa4000810d0329055e0bc81571b41020e0418e16831703dc1ea814682133afc02640f1883a080a04bc4ff09fa073a026ca8d012e0134084864906a203c2084c193012e01340f98a8d10ba2a6a026ca8d012e074477b8649009a067454880a3031604220c9c097151a08a403e817b038e06ac769895f034e126c0c982451c2623720c9c1a701e20d340c941ab80fa27dc0e340f18316028c0784193839a270a084c109088104ee5888051016e00c2078c33d16c206a45fd40a794e2071a04bc1b9012e14140c9817f02e2029c09d864906a2062c05180f1034a2d9c5b489bf16d903c65fa8b6105722fca053c1b100ae03c4767809b928a1b7a04bc1b90362015c134807d03aa05fc0b98171151a2a6c362844d037e063404b81d7035611bc2a3854b0aaa091c125804b08ee384c004836d01360cdc0538341061506ae0d5824b0316028c5f881a516c9075e5dc81a518e5066e629819b16f9075603e817b038e29c4546824708dd074e2aa8256837306c402b81d1037203c454541d180fa2a2a0e6c1cd13520ba444341cd83be1ed20dcc229151906b617688848357068443f81df1361068625f89cb03be222a0c9c2690a2614640618a9d12f2012a0c6c23f007611da0c5c11703be277a0c1c5470a96012a0bbc5130a32012a0abc001039500de01b806882ab11c429681ce82a7085428d415190b22ec20a6c509081207b209fc20b006103c624480f08277298c26b41338ade159428d408b8066022c027408d811a26c2078c5770ad2000403e8447116608dc28d409784d2106c11c809708d5022e078808a825702dc013412988360cfa04bc549012d047e03d8174823b106c238411790fe211404988508227069c0d58d008223047c08b8100821b002411a41079d5601040e68c61033e32ca06ac0d901aa004a081cb9b19c60a9c67040fb9bd621dc67c82a119d503a62048f1c81cf0cac47b40a1864219ec70180a081c3002404f40c980ce376a055c4f91181001e00380aa818b001c25e40c3800e2a62018c0070061029e00384ba812f001c259408b800e081a041c007011501ee003842e80c3001c0f5405d800e020a025c0070b05009e0038128804710242664007800e009c003806100961b2401180e7140a284c282835d0c4e017444a8a08804703a4003862700f5001e030801d0046012c36483bf0782001c15b835d08160ae414482a10be20c3419083ab0b5a2cdc2a78b3880f7008c03082a1056e0f041e28a850b0229d2003c0a7012e18e42d886370c2a01ec011806106ba0174205843709362994011835d0926) (ReplayFast.packedGroup 6 0x5f40bd835300a614140d6802999fe00a467740538a32144c035400f808e08a4113800f0432002c0a58a770b46239c6e6857f017a0d4c28b8053030e027c0348371018501a6135833b0656340c67183211819014e023835311ce02f42d18dcd12aa08a40078219062a014c19d833d144e0cac3478eb7138d011e023800f06aa01a44dc859f0aaa16ac1eb8115148e0db402a821680d311bc023c047001e0d544dc80550b6601f41b34047801e0d542d9847f023a003c1aa85b3090601f42bf8333029629dc0cb817b0432002c03a804713d2077406a8273107e0322023c22b014a16ac0a284e7008e20fc0348e16808f268c48d887f05ca011c5cf40d5860e385c058848c8193268c4da899505ca03a2007c35101920d34007817d061a0d72007c00f019202f4082805f0886098c1ad40c9801e002c0c3859d08ca119c26a8dcd150615542528365066e0bfc227807e8187029410b400f86a20d34007846e80d702f40da824104d1003e100800e809b10dc6d6823c801f002c02680d502fa06dc0a5830d043201ac061833106520dac00740c384ae03741158267049e0c340058231041607c4061800f1d1608cc10b40c3943e062c1cf803d020501360be81b714ee052c0058263044616a42ad82751b9a030c03e826306660c3402680cd01920a6c19880ea809b0ccc12a804d01b203ae075800e8193037412281f704610136199825501b20132035c0010686248442d88b1123a245c064832b00d50db605e896703690d9e2aa821686cb242410b435d835a0a0a09ec13d10d509a605e81b504d2012a1adc4b5030504f60008a3312b5014e77f89a1133621ec4b289170b16011c02c805280af04f402b433f9232240448f88831229003e007833f19cd0d0e0008d98868325140ba4231846231746038121199508c652e823118d10cfe52e8c62809b013412a433d922e289c490433b90f6289c44242a393460a8c43f432d80be186a120c0a70482071a100c41b0666137a06cc44b094e0a5c100853501b108c652e823117dd0b261f088aa82bb03940ae400f801e0b2214dc03905360024095432b85ca0bbc4d3432382fe01ee03d8174801f003c1ba89c0862b0c544d78393138d0c561c3838d13690c3e20685290871072e00581ca838711440e1400d801a12820d7c001035d061e0c384a08613000448d422593aa276c11289d885f70f744c442f98002244443681d912b9026604c801285630114431429d817a071c0da4189831200fa0e1c1c3121500f601e82b105390bde17b82ed05de21a217bc86705e22562156c2ad05de195a153cc31054e2dc20a7c14f19f50b3e167831f062230ca11bc23719f90b8e17182f105ca27aa171c8a705c6227a173c2cf1af60c6461a42e19a0a304418c8d0c859f30ec6be83131b0106de16781b718fe102463d409f813e3c4404284c485a70b4c11982da84e709cc43f42d786563c6a143c28711420b944f1405380a60f2216acda7066d085e10b8e6119f9085e45e8b9b056a2e7a01cc03904010776070809f03ba021410b42d380ca004a168c6591905068616f80650539035e1818e170342035a139c84510f609cc44042cf836e105c2068d588593003c4e3401980322dea01ec44b007906b60d68456858f080405b41278002049a0f6c5a3017a1292041c71503d901a6004806901050af652e8ce28567217c435822110810ac601c8026855b01d44cd822111a5073e26a84db039d0836242820c85470ba44d741f383e6347c4648d18850b0124023885484b70a1466841d7800233520cac1d7032a34620d6c2f10359067636580f590ca28fc6a982bf178102de05b819d01ea096a143c2e305e2226a13cc9f904f103d6161887c81df03d40778026816702cc1a24109821211ba142ca5d18b50a0e6718a5d18c10a064908a37116109f620d80c30a8a11aa13dc40d1d06057211ec429192902e611e8b9b0172339a11ec23d05820b0c5d3423d9a160b145d1402d894e08f4016427998ea28a45bd42718b36146a137cd4902b3056469b41698d8a05a2136c8fb10aa0bcc47c426b935e289c4ca425f9ada0ab45f0425b977a0ac469d4247953e25ac0d64243844201d211dc23b007d08fe5cf8cf3056233f211cc01f0471054e2cd815281bf037c147423d847a3ac45d3423d85560acc5cd418f831e02a2047c3551b6a023c0b5423b9d9e129a0ccc019033108e600b801b16cd08de606831f1a0508d666e8c05064233420feccd1180a0c5c66b41cb83fa072a084c41b0a920422118c0a118b108be1d988ba820b0f9c1f840e98b1a0412045cb3f0115007600e80e881430074050422d8702097a10ac00110a50836782823484130c8449341ab898206aa0efc2eb1ccd01ee0b2807a8217077c0854169980a334462d88b719b902f600080bc820705a40818cf3055a2e7a0f9c1f3056e14e20f9cd25054234aa0f5c1f303d5081e68c8c19064234b2102c2c119f9080e109888d03b9067605b8d6717b60ab46a340b7833a02da0fdc1fb174e39745cf41fb83f6338c1628d0083f70afc15c8cea83e707cc15a82bb1a3d07e663686591a3107ce6958d190582349a0ebc19503ae0af45d641ed91a6086c4c341a7834e23fc1c988f883d734c468d82b71a4d078656a82c5141d036600480d903f1076e66a8cd105722e620ebc1951a35)))) (q (q (ReplayFast.packedGroup 6 0x3742128da702ee0234023408998c233346068237027e0482030c17d0136018407f800f01ba012a030c02d0496110a004c00f01fe00b40be80090136092c06e80ef0456082c1b6804b81b203aa016c00f0b3a2a1c24f4009801e144c124800b049605f452a8009034602f404f80610a5a14bc096400982fa144c2cd8249044e026c10c800b049600b40fa80c50356369c0048089064e03dc212883f009602cc45c8137127500b60be80c90b36026c10c824b1372037407580a106e20cf422f80ab1b9a03fc01640ab835a02d204dc00f01f2013607e819c8097155c02580ff0099021e4dc892106e20bbc734404798c230340a78d02807b15a40e58168807300f44eb8169001604cc0d480d300720a5416f81150202021c77e855b049d00e60b4844b007a026c11d89d7001e11c420e81bf052200e42ad8e4f00ae070c05584a50b0a073c0838217032a049402382b307a2049c33885c70c9621ba0e7c43b0002085a0e1c44b001e11c420e817e813708ec4a8809a835305a40d4409b81360a5a01ec169007a06a62ad8256807b112c0078471083a27f40b480f7007a15e41b0839f14ee239c0bf898f011e0d020b4c44b09060a5c1f284a71bda070c1b081bf08e21074007825d017a05a407e81a882d320fc035806900ea14240b441c38896070a04dc5ab0af20d341a4809b04a5072e2258555094a070e05e84831bda085a01ec03d0b0106fe20d89dc836f2f7424a8bde800b15140024129801604a20c0c49502b9059e0b38180831301f4252408399aa062404180011171062610d89848307000422e872482ef0b840bb8c0f06220622096c173025905de1708313063e341a0b7c87f1362265447689a282cf059c15c82c51951059e5c482b7170d0016002816e8253001409440e5800a039201ec0050079025e00280968187001406140ef800a03ba084c0050211055600281d4829300140c1412b800a04aa003c005000d031600280c480c30014030405d800a0172025c0050095009e0028026825b24e40e541118352013a04fc00502ed01e604f8d6b055235fa01fcecf007e0552001c6870c0e368c0014077850a0ac4472404199fe33542e78d02805733fc2138cee804704b434182c8804312ac18c8022800b10d435180210222010455e802b00ee283c0028ab914d628e403c816315b100ae35181110055010608886a302fa059c020814882cf003c0f041118aea15b42bd8263165609a2015c2b915910086351802b00420b0c2b98b5080572b4c00086a314a200ac5408111116e2d72088c02b086a0594131817f00420994126804106b20442015cad30002099c131817d15f6058c78684f080432b4c000843514562a8455981b3142d001621a84290d4601dc0b380210056007c3538a6b0be628c45088da303fe001203cc32100f1059e0a4816682df106c0f78006800b07a4002816e8247048c15582a51a91048e5478d68813f0adc0914057813e0f1c02b4131856e0ad41508d74825b04b40978131108d06c60d88c85081631d20d8c40d083235220aec01f081a00040ae41899846310c0c48bfd003e30ec6138427036106260bc81b7031227dc1538c3a836f05e460a80bd1806071c75f8c1502f22ffc0d980011886311424a84a1121906c604a8c1480a71194233835100a62a0c1b3405380aa11940058a7f090202f40e780f91d7e0ea406e8053036e03aa055c5a3015506a619881e6834303e472f415585b2070c16d414994d600aa02cc0751242016448e41398aa609c2094c54f065e04a419989fd088e2bc4072c41b01ca001a099c1a10b010396224815481c706c401f40cb881a039451e40c789f209c205fc8d100ea08844ca403b866a00ec08040ad923621fc4b489ad1362032c4c640738266155a02cc8b10b2202b4491805905da052202cc0ad12460164179885a80b302b44918505148a22c410f891310ba240452f867708e6216c09c81d900b201ca056c5910a0a02fc10c80ad148902fe0638a41017e245a063c2ef10b502fe2c888b10a0a216c2d48dcd12320ba40568219029102b642d88b1015a16a46e68919017e19c432583c706720ba40d482f500b604ec14088e510ba24041308e4901c6157c14880c7123e25f448a41b7884a09246d341a3817a3c040da41998526077a0cbc44b06bd062e1948f108303328454a8ca482d708e40cc41459a9634ec1578d4682470b04165403d85b20b7c091803c823b06fc045410f8206085c1cc858081d722ec11840e9859e0b9a049c8f30126234a06fc8d900721b7a06cc10f1bed032620880c91ab2103c6ab40c9880e10246ad40c38ade159413e40b5933a0f644e140578346015a04fc1a3013e04d444940a199d6344466780a11825029621d833e813f068c02b88da813b0ad4675404d830202a2016c001005a02a2007c00f06920274026833902fa05ec0d680a4813b0134007834b0692000422182f704460a02026c00f013e05f4029848f067205ec0264053813a31742068ce8809b02d402981850be617d42d785b1009a33c41478c9880a7014c63240b599be324c14786430d1636b467440a5992e338c6308cef01be061204fc0bd02f6003c2ad88e7045605ac05a8da703e208341a1405398be014c623406b98ca2974674406999da2974634405388c636b2023c00104b1003e00780470452) (q (ReplayFast.packedGroup 6 0x27e031817f1946126c1ef806c813b05ec0be8c931946312464f80010037109c00d827a8077024401d8f2918b9024e04989ae80f306dc0104063814e05e40318079001a352a031cc75004201e460f801b00c60274282826e813b00046a5800f148a3462031c09d00f2352c007869300c502760558021000202f403c8d4b001e352404f855b124609dc05488e50a0a034404e8551164a217419782f90bee0e446a340ab9a9231d460f801b02b1027601080791a96003c68c80010139027e08a80a900f2352c0078d19004202f400081470b660d4c04f40a980f2352c0078d1900c2002403c846f1a95029e03c8d4b001e06e203cc45500423524250805e80af01e402b40a599b231bc690815d1a5d028649185f70032216c17981d9115e3bac481409f86da13c204ec8cb04ee0a0204dc001092e248a04cc0a3022e01ea04bcdcd0545021623c8595139d020602f812280f30bc432b405f892a01b202eca5d035d016602a80b6809f23f40d34041826201e200ac16b0029004e0008124801b004c02080e112120032020c013001e0cc4484802b0329004e051827f1c620d441a68347009e085c0008058801b003c02e800b002602040c580090132002c237833314ee0034020834500bd0176005801300ba03cc7188217017a0b7c163407f8016106c4fe847101ca258202bc99d0486235200cc0010279005e00c801f002e2ef200cc01918e9005611c8b79002a2fca020c4850906184a003c0c3017615444598006806b217c178893e806300040104029884e09ea010c0211a06058c014402199fe00a40bc817d192e33540a68021199900a6014803101f200c401481111cbe01fa018c0290ae6085a015c00900c211ba014c029181900866718021181a02140678cfd058624245cf402998c2338c0c280311a0617cc2d780910052141415e830d11ea0c5c67d84b719de00ac57880fb03f629bc1b0803506720a64166828a8063338c1908282804300c40be809b02c614140bc8c9719fe10a40be8d0300ae008467d403182fa33f4018850502c6340c04b84d119c500c602080310381026e020841f0971015e1928056812f14ec75f8d00810f081c043408d814601ea044c46f09f20424063408783ae07e2041cc5b19a207f452e407d9362267446a819b136d004600888df05ca213203dcc1900f6305a016c02d08dd01ee15c8b65056a287c60d4073800218040d9816080db00044914067955a00e425040658b4e002c0e684a080c3018410c813b0012291425080010072040c549807e80c30024250833300160864006405f8b660d52002c21d08ca119c1f9800502a5015e183806d1b95014e0298332809701e40a2404783221b32018c5510aa60674016c00900a9009e00581ee801300242a88047006200b41258443004d011e05e803c807700ec0a08c5c8077007c00d8c06805b154c0044027804e340404e8d0a804f009c67182bb19cd009e15b82048013009c07e8027049200b4125803b036a0ea41d08009137202b42a680470272254c2798303107d011e0d68040807b03ec4eb81fa807706f4013c02d0012002c4dc8027007600f4023859d03a2014c0bf811f012e01f4241804111760a8a023c027005a092c0da82491176011c6d385fb084a02b2023c027005a092c0da803b0b6e0374075403d8076009c016824b01ba0c9c1248031036a00f46d3804a807b009c016824b064e00c40da82490bf605dc19b80ac8077009c0168009049614dc06e803b1d7e0c9c033824900623b9c0da88cb19a233746028209199100ee75f8027005a00241258e1f064e019c1248031036a22ec01d8da107d600f46688cd913ae0aa4669403d807a36d41098203017e02c401a833703ca0c2a01ecda7084a02fa01dc8bb0236238405f82d50425009e01380f9005a092c01d81b50171009e016803b001200f42a580ed01f203cc2a38ebf02fe01ec0638061001626e4280820f004e019404c8354807b09240168925049600ec0da89b90a6e017c1238d03007a0c3475f861b18c2333420b80af0d4a17f40ad80f9020d00f64dc803b005a092c0da824719fa24946598d0319c60c6c75f8c6102de067c48d403b94fe00240e889b900fa0c9c01e848301f2073c11f402d805a00240238577064e1214243824900ae3b0c359817100760cb41084057808e002405e848b090a092c4dc825d1196091c66a4047805a015c023807311d63702039c00900ae011c12481d1001626e402980a702e605541aa4057805a002476281711c3e09240534047805a0024023805700cf166c03940578496092400489b905ba091c2218040808f092c02388cb001226e47678945048e07946918cd500020302023c1490a8e152c22a8249001200b412589b912a613cc1a882dd128a091c06b804701d203e405b404780ae22440418224805b155407f824907420b740e288dc8013002412482dd005a092c4dc82470886011a004c02d049606d40078249001205f44dc8067008f003c124800902fa026c125853701ba044c0238da70112216c043891680cf0bdc0c7824680c3151c125854b04d20d9a016c00f049200240be89b900620c9c241848506e20e8418080a90149002604d824b137200b412480ff001201846d3808d000206d403382fb066e03a4448408d849201846d380ff005a05f404d89b90a6e) (ReplayFast.packedGroup 6 0x5e464d8d1d0852000a00bc06307be00cc00b40038006278201fc03f11de011c4ca804d13360e2c024887b00b60114037404d86a601d400f899d0b1e21ec01f88ef025e012400f899d08f2016c0264047869a00fc4778049003e267423c899b042a245a01fc049059a00c443d801f133a0bac02789950012268401f8047069e266c22d838d1afd011e03a803f008e013c1a68994807f013c4ca8049059a007c1cf803e808f21ec00f899d00920bac466899b14be19d432e80850522013c4ca82cd007e034c0238368809f21ec46681350092007c4ce847900b6013c4dc89a10b120132027c04f1332233443d8135003e2674024847905d6266c042829103ca26841c48183122d013e02482cd003e0d5c01f4049803e267443d82f10091013608589168093264c00f80211d9e06d2023c2f505fa3be44cb403f90f626744cc899303321934350803f045a268201fc87b133226744c981990c9619c414f899b0c9a177c4dc88ef025e01141c18e6a8077007c0d6402d800a00b201cca2d005500de1a9802a806700140784031801a00c4002800f048e26e4516835306920d34221807500fa00cc17588cf132626940cd89a28067195c04c4031800a003c015802104ee110a003c41b000a001a015c0051b7e00340048055042e000475f800d001200ac186800500aa36fc17b801300c60b0c168402b801a00c4004802b00aa1554019803700720e2c0248ba28073015401580770bad00de019855500120154002802b006e09b40104037800a0e1c5d1894910ae0bb401040338aaa002402a802b0aa2296c051809300ee2d8a018c00505ee0084015c0050002248c184802b001a0024472892105e60e2c54b80090aaa028c61a402b8002216a014c0051b7d002e00582d2804f002c066401d8002126c49140179a3e026c6684013803e005c5d880270026007200bcbbd00262dec20c8017004e057c2fa85b104322f740a88f131791009e013846f032e153c05b4027806201e4491401f800a1282009c02102fa0004009801b1186058c0a84013803e15cc0098026803f009c00f8bbd16d600a45ed831d00562ec410f8179170e2f7406d8bc88057003c0ce4029804e05f40148bdd004e107c197801f0a0a2ef45d8821f02f22e1c5e480db04a20c5c19c8bd901ce0d5416b836306c2078a014c027003e05f40a84027804e2dec00f850500422f745de8a5d17920c340c0815d164e2f7a013c01f02a2007400783590339007600e8be1001e2dec5de8b6b022622da00fc021003601d200ec00f0ae60672009cebf033900362378005803a004c00f800d006e00a4007800500563344004847108960a84669401d8026007c006803700520014015830d001e107412d400d800a003c00e8027083a00cc00680bd005608d412d4027800a002419980270067004c00f8029003a001400785b3054600340158234803b001400483330836009c03f400580aa004c00780330aee15a42b8847f090a02f401b8005007209dc1a4800d037e00ec1998065083a0c8c06a8083107e007201dc01f021d00e601c80058016003c00281ba8073004c019800d0ad200dc04b80bd06aa00e41998551107e29cc45d4039802600cc0068569006e025c05e800b030e06941174037817a007c009800f061a0d441a688a500a6009c20e841b00d601a4284825a8067015400f8013001e239c014855b00660c340ed801d002500ce00984a50b3a007c47385b3114a00a4007807f0766013c0c94029800216cc21d401f89062ab4252859d0071004e0098483094a167403340139d7e003400f80170362018c2478013061a0a2431c8a5d0b6222b2009c013001e008405e81ed031204a42d9859d07660184043401f943e004e007801f027600a457a8051006600bc7278021133e018c24780010026052c030800903f23a2c03880a48053007c00780610329007e01081ed0312167401c8058803b02fc1a682ac8037006c0bc817d037207b4000892306a2007c00e8a60803f0004054401d92120134051401b83da00dc000801b0a0a248c00e89fb146a17d42d8801f058a017c04089d717b9007e6b08f131b05007605e81ed006e002c000801b0a0a003c006817f003e00a46408c851e261a2c31e8105003a03946444029801e02f40f6800b0002006c45b846f020a022400480e502ea015412f8ecf1289007e61b8bf5184a007c014403786a606b200dc047003607ec75f80368037011c0488909003500de0238505012233a466f84270076301c10c8c5d00c605fc0068ceb02322e6c187818d0116047401f80368123011c6688091008e05f46684091808e33a4007815719be109c282806319d6124c21986871b4616bc62e8091180e31740078ceb0926109c0bd8c9301960094146816d031a038c6704091808e33a4007815719be109c282806319d6124c21986870b5e05ec6498119051a2e6c0d08ce08037006c603404783da018c1a98001017a0bec16f8ecf022a3bdc0da401b803605941a8821902fe011c00080a700da3afc21f40478036059410c817f06960d4404883df19be33a40b2821902fe018c04e8493008e26c40ff8ccb060e058c41f409d9d7e33aa00dc505003633a466f8c93084e05e401d401b8a0a0274000809f02f202ac68a8d1d003631aa055c00106a2029c054ca970c92110a053c061152d))) (q (ReplayFast.packedGroup 4 0x1c001801300c6008446e819d017a006c11d82c5000209e40bc817d038e23640028019065e0432000c021140e018c00982c51ac2102c46e823b1986006c0ce80010cce19642f9830d001232a40bd8277011e0a02004cda30c0e009403940078006001c01083431d9e00c2003c0010042237405e8343003608ec76781c7039229140bd80de8007000c01689d7143e012a001c007005a01540288b1113ae27dc013802f001600741a4814302560024001817b0446011c43b8cea80132c44005801d06a601140088221143e16ac0008034800f0a8415b802d00aa2c444eb800b008200741d2897107360d240198c2f060a0c5c6b84001800e0004006803c800f001c004800100aa07ea003c007002e0004015800f04ee00240148a5b0056003c01b834d017e023200bc02b001e09dc01f80010012008c22a8017022e01242cb803703a6296c47880bf0086017466840178002005c010401f803e015a00cc01f003100d600f80348093007c4ef4047803e0a72008c01f0021011600f82e28067007c143401d803e091a00bc01f069a06b2002c01f000209dc04780a08007000c668800503e6347400280631a3e31ac15f8bad092a00040f58f2300f6032c68a4005800a347400e80628007018c66880031a3e0014036849b1a39000e66880171972) (q (ReplayFast.packedGroup 1 0x140bd817d001e03d4503816703f609e421480950ae60052002c001007600141a9800104ee007a002c003032a00a446c4001800e000401c800c8003) (ReplayFast.packedGroup 0 0x30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21306 : (runProg 6 (evenMask 217) (s21306,get4 s21306 0) p21306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h68 h84 h86 h88 h90 h94 h100 h102 h104 h108
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u100 (R u84 (R u68 Z177 68) 84) 100)
  have u66 := (R u100 (R u84 (R u68 Z183 68) 84) 100)
  have u72 := (R u100 (R u84 (R u68 Z186 68) 84) 100)
  have u76 := (R u100 (R u84 (R u68 Z187 68) 84) 100)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u68 Z1853 68) 100) 108)
  have u98 := (R u108 (R u100 (R u68 Z1859 68) 100) 108)
  have u116 := (R u108 (R u100 (R u68 Z1864 68) 100) 108)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21306 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4544,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1355,(R Z5926 u104 104),Z1355,Z1355⟩,⟨(R u113 Z2538 113),Z7080,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3500⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4820 u26 26) u72 72) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6222 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2837 127),(R (R Z7258 u99 99) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3771⟩,⟨⟨Z719,(R (R (R Z5313 u26 26) u86 86) u90 90),Z719,Z719⟩,⟨Z2121,(R (R Z6534 u98 98) u99 99),Z2121,Z2121⟩,⟨(R u127 Z3063 127),(R (R Z7550 u88 88) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4038 u72 72)⟩,⟨⟨Z1023,Z5489,Z1023,Z1023⟩,⟨(R u38 Z2356 38),Z6916,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3262 127),(R Z7829 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩,(R (R Z4314 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4672,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1413,Z6072,Z1413,Z1413⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z7133 u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3579⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z4886 u72 72),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R u38 Z1925 38),Z6286,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z7355 u98 98) u104 104),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,Z3847⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5336 u26 26) u86 86) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2156,(R Z6580 u99 99),Z2156,Z2156⟩,⟨(R u63 Z3128 63),(R Z7656 u99 99),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4110 u76 76)⟩,⟨⟨Z1083,(R (R Z5541 u26 26) u90 90),Z1083,Z1083⟩,⟨Z2384,(R Z6953 u88 88),Z2384,Z2384⟩,(R u127 Z3294 127),(R (R Z4378 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4735 u72 72) u76 76) u86 86),Z247,Z247⟩,⟨(R u94 Z1482 94),(R Z6132 u98 98),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2717 49),(R Z7170 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3642⟩,⟨⟨(R Z588 u44 44),(R (R Z4949 u76 76) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u38 Z1941 38),(R (R Z6362 u88 88) u98 98),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2956 113),(R (R Z7471 u104 104) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3879⟩,⟨⟨(R u79 Z787 79),(R Z5371 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u108 Z2218 108),(R (R Z6644 u104 104) u116 116),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3201 u30 30),(R (R Z7745 u98 98) u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩,Z4164⟩,⟨⟨Z1168,(R (R Z5580 u26 26) u90 90),Z1168,Z1168⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6997 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3378,Z4424⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z4791 u72 72) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6174,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u38 Z2773 38),(R (R Z7208 u88 88) u104 104),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3724⟩,⟨⟨Z684,(R Z5044 u76 76),Z684,Z684⟩,⟨(R u38 Z2032 38),(R Z6424 u104 104),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R Z3014 u90 90),(R (R Z7523 u88 88) u98 98),(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R (R (R Z3994 u26 26) u72 72) u90 90)⟩,⟨⟨(R Z889 u26 26),(R (R Z5418 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2326,Z6884,Z2326,Z2326⟩,⟨(R u63 Z3238 63),(R (R Z7780 u99 99) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4270 u86 86)⟩,⟨⟨Z1202,Z5752,Z1202,Z1202⟩,⟨(R u49 Z2516 49),(R Z7021 u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3454,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4624,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1366,Z6036,Z1366,Z1366⟩,⟨(R u49 Z2543 49),(R (R Z7086 u88 88) u99 99),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3527⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1736 u36 36),Z6232,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2850 127),(R Z7277 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3794⟩,⟨⟨(R u15 Z731 15),(R Z5322 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2134,(R (R Z6544 u98 98) u104 104),Z2134,Z2134⟩,⟨Z3086,(R (R Z7561 u88 88) u116 116),Z3086,Z3086⟩,(R Z4048 u72 72)⟩,⟨⟨Z1046,(R (R Z5518 u26 26) u90 90),Z1046,Z1046⟩,⟨Z2360,Z6930,Z2360,Z2360⟩,⟨(R u63 Z3266 63),Z7839,(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4324⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4692,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1438 84),Z6088,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2598 49),(R Z7145 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3613⟩,⟨⟨(R u15 Z517 15),(R (R Z4905 u76 76) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u38 Z1929 38),(R Z6296 u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2912,(R Z7381 u104 104),Z2912,Z2912⟩,Z3858⟩,⟨⟨(R u79 Z757 79),(R Z5341 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 Z2166 108),(R Z6596 u99 99),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3139 63),(R (R Z7670 u104 104) u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R Z4126 u86 86)⟩,⟨⟨Z1092,(R (R Z5563 u26 26) u90 90),Z1092,Z1092⟩,⟨Z2393,(R Z6958 u88 88),Z2393,Z2393⟩,(R u127 Z3299 127),(R (R Z4394 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R Z4743 u72 72) u76 76),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u94 Z1536 94),(R Z6144 u104 104),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2731 113),(R Z7178 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3675⟩,⟨⟨(R u15 Z622 15),(R Z4955 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1945 38),(R (R Z6374 u88 88) u104 104),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2968,(R Z7489 u88 88),Z2968,Z2968⟩,Z3883⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5395 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6648 u104 104),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3214,(R (R (R Z7751 u98 98) u104 104) u116 116),Z3214,Z3214⟩,Z4174⟩,⟨⟨(R Z1179 u88 88),(R (R Z5584 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2475 u44 44),(R (R Z7002 u99 99) u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3395,Z4452⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u72 72),(R (R Z4796 u72 72) u86 86),(R (R Z349 u67 67) u72 72),(R (R Z349 u67 67) u72 72)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6186,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2800 u102 102),(R Z7214 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3738⟩,⟨⟨(R Z696 u30 30),(R Z5084 u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2039,Z6442,Z2039,Z2039⟩,⟨(R u63 Z3024 63),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4000 u72 72)⟩,⟨⟨Z935,(R (R Z5424 u26 26) u90 90),Z935,Z935⟩,⟨Z2343,(R Z6892 u99 99),Z2343,Z2343⟩,⟨(R u127 Z3250 127),(R (R Z7800 u104 104) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4288 u86 86)⟩,⟨⟨Z1247,Z5833,Z1247,Z1247⟩,⟨(R u113 Z2526 113),(R Z7034 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3460,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4636,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1389,Z6050,Z1389,Z1389⟩,⟨(R u49 Z2547 49),(R Z7091 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3542⟩,⟨⟨Z459,(R Z4852 u72 72),Z459,Z459⟩,⟨Z1871,(R Z6256 u98 98),Z1871,Z1871⟩,⟨Z2866,Z7292,Z2866,Z2866⟩,Z3823⟩,⟨⟨(R u79 Z742 79),(R Z5326 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2142,(R (R Z6558 u98 98) u116 116),Z2142,Z2142⟩,⟨(R u108 Z3100 108),(R Z7566 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩,(R (R (R Z4066 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z1071 u86 86),(R (R Z5530 u26 26) u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2364,(R Z6939 u104 104),Z2364,Z2364⟩,(R u63 Z3270 63),Z4348⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4706,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1465,Z6098,Z1465,Z1465⟩,⟨(R u113 Z2635 113),Z7151,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3618⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z4938 u26 26) u76 76) u86 86) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u38 Z1933 38),Z6334,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2932 49),(R (R Z7402 u88 88) u99 99),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3863⟩,⟨⟨(R u15 Z761 15),(R Z5349 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 Z2175 108),Z6616,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3153 127),Z7683,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4136 u26 26) u90 90)⟩,⟨⟨Z1129,(R (R Z5569 u26 26) u90 90),Z1129,Z1129⟩,⟨(R Z2399 u102 102),(R Z6975 u104 104),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3320,(R (R Z4406 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R (R Z296 u66 66) u72 72) u86 86) u102 102),(R (R (R Z4754 u26 26) u72 72) u90 90),(R (R (R (R Z296 u66 66) u72 72) u86 86) u102 102),(R (R (R (R Z296 u66 66) u72 72) u86 86) u102 102)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z6158 u116 116),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2739 113),(R Z7195 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3684⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1989,(R Z6388 u88 88),Z1989,Z1989⟩,⟨(R Z2991 u26 26),(R (R Z7502 u88 88) u98 98),(R Z2991 u26 26),(R Z2991 u26 26)⟩,(R (R Z3974 u72 72) u76 76)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5402 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6690 u116 116),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u94 Z3221 94),(R Z7758 u98 98),(R u94 Z3221 94),(R u94 Z3221 94)⟩,Z4188⟩,⟨⟨Z1185,Z5605,Z1185,Z1185⟩,⟨(R Z2479 u44 44),Z7010,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3418,Z4464⟩⟩,⟨⟨⟨Z377,(R Z4809 u72 72),Z377,Z377⟩,⟨(R Z1630 u30 30),(R Z6200 u99 99),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7236,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3758⟩,⟨⟨Z708,(R (R Z5108 u26 26) u90 90),Z708,Z708⟩,⟨(R u38 Z2046 38),(R Z6458 u99 99),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3037 63),(R (R (R Z7536 u88 88) u99 99) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4008 u72 72)⟩,⟨⟨(R u84 Z948 84),(R (R Z5430 u26 26) u90 90),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2348,Z6900,Z2348,Z2348⟩,⟨(R u127 Z3254 127),Z7806,(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4296 u86 86)⟩,⟨⟨Z1273,Z5867,Z1273,Z1273⟩,⟨(R u113 Z2530 113),Z7041,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3467,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4648,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1394,(R Z6062 u98 98),Z1394,Z1394⟩,⟨(R u49 Z2551 49),(R Z7111 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3559⟩,⟨⟨Z492,(R Z4858 u72 72),Z492,Z492⟩,⟨(R Z1919 u102 102),Z6272,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2877,(R (R Z7317 u88 88) u116 116),Z2877,Z2877⟩,Z3831⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5332 u26 26) u86 86) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2146,(R Z6566 u98 98),Z2146,Z2146⟩,⟨(R u108 Z3116 108),(R (R Z7645 u98 98) u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4092 u76 76)⟩,⟨⟨Z1077,(R (R Z5537 u26 26) u90 90),Z1077,Z1077⟩,⟨Z2377,(R Z6947 u88 88),Z2377,Z2377⟩,(R u63 Z3274 63),(R (R Z4370 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4718,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1471 u30 30),(R Z6114 u88 88),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7156 u104 104),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3633⟩,⟨⟨Z568,(R (R Z4945 u76 76) u86 86),Z568,Z568⟩,⟨(R u38 Z1937 38),(R Z6350 u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2947 113),(R Z7424 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3874⟩,⟨⟨(R u15 Z765 15),(R Z5365 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2189,Z6628,Z2189,Z2189⟩,⟨Z3188,(R (R Z7740 u98 98) u99 99),Z3188,Z3188⟩,Z4146⟩,⟨⟨Z1153,(R (R Z5575 u26 26) u90 90),Z1153,Z1153⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6981,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3327,(R (R Z4411 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z4784 u72 72) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1553,Z6166,Z1553,Z1553⟩,⟨(R u38 Z2763 38),(R Z7202 u88 88),(R u38 Z2763 38),(R u38 Z2763 38)⟩,Z3716⟩,⟨⟨(R u79 Z658 79),(R Z4988 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6398 u88 88),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z3003,(R Z7508 u88 88),Z3003,Z3003⟩,(R (R Z3986 u72 72) u86 86)⟩,⟨⟨Z864,(R Z5412 u86 86),Z864,Z864⟩,⟨Z2300,(R Z6702 u116 116),Z2300,Z2300⟩,⟨(R u63 Z3232 63),(R (R Z7767 u98 98) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4262 u86 86)⟩,⟨⟨Z1192,Z5734,Z1192,Z1192⟩,⟨(R u49 Z2509 49),(R Z7016 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3434,Z4482⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R (R Z4814 u26 26) u72 72) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1659,(R Z6208 u104 104),Z1659,Z1659⟩,⟨(R u63 Z2814 63),(R Z7253 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3762⟩,⟨⟨(R u94 Z714 94),Z5174,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2107,Z6480,Z2107,Z2107⟩,⟨(R u127 Z3051 127),(R Z7544 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4028 u72 72)⟩,⟨⟨(R u84 (R u68 Z999 68) 84),Z5460,(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨Z2352,(R Z6907 u98 98),Z2352,Z2352⟩,⟨(R u127 Z3258 127),Z7817,(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4303 u86 86)⟩,⟨⟨(R Z1285 u90 90),Z5872,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2534 113),Z7049,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3493,Z4536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4548,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1356,Z6030,Z1356,Z1356⟩,⟨(R u113 Z2540 113),Z7081,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3505⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4821 u26 26) u72 72) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6226,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2840 127),(R Z7274 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3773⟩,⟨⟨(R u15 Z726 15),(R Z5314 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2130,(R (R Z6536 u98 98) u99 99),Z2130,Z2130⟩,⟨Z3068,(R (R Z7551 u88 88) u104 104),Z3068,Z3068⟩,(R Z4040 u72 72)⟩,⟨⟨Z1025,(R (R Z5510 u26 26) u90 90),Z1025,Z1025⟩,⟨(R u38 Z2357 38),Z6920,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3263 127),(R (R Z7830 u104 104) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R (R Z4315 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4676,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1425 84),(R Z6076 u104 104),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2594,(R Z7136 u98 98),Z2594,Z2594⟩,Z3589⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u90 90),(R Z4898 u72 72),(R (R (R Z511 u66 66) u76 76) u90 90),(R (R (R Z511 u66 66) u76 76) u90 90)⟩,⟨(R u38 Z1926 38),Z6288,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7359 u98 98) u116 116),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3848⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5337 u26 26) u86 86) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2159 u44 44),(R Z6588 u99 99),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3136 63),(R Z7660 u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4112 u76 76)⟩,⟨⟨Z1086,(R (R Z5559 u26 26) u90 90),Z1086,Z1086⟩,⟨Z2386,(R Z6955 u88 88),Z2386,Z2386⟩,(R u127 Z3295 127),(R (R Z4380 u26 26) u90 90)⟩⟩,⟨⟨⟨Z261,(R (R Z4736 u72 72) u76 76),Z261,Z261⟩,⟨Z1499,(R Z6136 u99 99),Z1499,Z1499⟩,⟨(R u49 Z2718 49),(R Z7171 u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3649⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z4950 u76 76) u86 86),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u38 Z1942 38),(R (R Z6364 u88 88) u98 98),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2958 113),(R Z7472 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3880⟩,⟨⟨(R u79 Z788 79),(R Z5391 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 Z2219 108),(R Z6645 u104 104),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3203 u30 30),(R Z7746 u98 98),(R Z3203 u30 30),(R Z3203 u30 30)⟩,Z4168⟩,⟨⟨Z1171,(R (R Z5581 u26 26) u90 90),Z1171,Z1171⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6998 u98 98) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3392,Z4428⟩⟩,⟨⟨⟨(R u79 Z340 79),(R (R Z4792 u72 72) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6178 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2775,(R Z7211 u88 88),Z2775,Z2775⟩,Z3733⟩,⟨⟨(R Z692 u30 30),(R Z5048 u76 76),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u38 Z2033 38),Z6428,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z3015 u90 90),(R (R (R Z7524 u88 88) u98 98) u104 104),(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R (R (R Z3995 u26 26) u72 72) u90 90)⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),(R (R Z5419 u26 26) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,⟨Z2328,(R Z6887 u88 88),Z2328,Z2328⟩,⟨(R u63 Z3247 63),(R Z7793 u99 99),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4272 u86 86)⟩,⟨⟨(R Z1203 u20 20),Z5820,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u49 Z2517 49),Z7023,(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3455,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4628,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1370,Z6040,Z1370,Z1370⟩,⟨(R u49 Z2544 49),(R Z7087 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3531⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4825 u26 26) u72 72) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1786 u36 36),(R Z6238 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2852 127),Z7279,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3799⟩,⟨⟨(R u15 Z732 15),(R Z5323 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2135,(R Z6546 u98 98),Z2135,Z2135⟩,⟨(R Z3092 u44 44),(R Z7562 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R (R Z4058 u76 76) u86 86)⟩,⟨⟨Z1048,(R (R Z5519 u26 26) u90 90),Z1048,Z1048⟩,⟨Z2361,(R Z6932 u88 88),Z2361,Z2361⟩,⟨(R u63 Z3267 63),Z7851,(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4327⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4694,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6090 u116 116),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2607 49),Z7146,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3615⟩,⟨⟨(R u15 Z518 15),(R Z4910 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u38 Z1930 38),Z6298,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2920 49),Z7394,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3859⟩,⟨⟨Z758,(R Z5344 u86 86),Z758,Z758⟩,⟨Z2168,(R Z6598 u99 99),Z2168,Z2168⟩,⟨(R u63 Z3140 63),(R Z7671 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4128 u86 86)⟩,⟨⟨Z1095,(R (R Z5564 u26 26) u90 90),Z1095,Z1095⟩,⟨(R Z2395 u102 102),Z6959,(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3300 127),(R (R Z4396 u26 26) u90 90)⟩⟩,⟨⟨⟨Z268,(R (R Z4747 u72 72) u76 76),Z268,Z268⟩,⟨(R u94 Z1542 94),Z6146,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2732 113),(R Z7188 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3680⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1948 38),(R Z6378 u88 88),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2977,(R (R Z7491 u88 88) u98 98),Z2977,Z2977⟩,Z3884⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5398 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6652 u104 104),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u94 Z3218 94),(R (R Z7752 u98 98) u104 104),(R u94 Z3218 94),(R u94 Z3218 94)⟩,Z4176⟩,⟨⟨(R Z1180 u88 88),(R (R Z5585 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2476 u44 44),(R Z7007 u99 99),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3397,Z4456⟩⟩,⟨⟨⟨Z356,(R (R Z4797 u72 72) u86 86),Z356,Z356⟩,⟨Z1606,(R Z6194 u98 98),Z1606,Z1606⟩,⟨(R Z2801 u86 86),(R Z7228 u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3739⟩,⟨⟨(R Z697 u30 30),(R Z5087 u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2040,Z6444,Z2040,Z2040⟩,⟨(R u63 Z3025 63),(R (R Z7529 u88 88) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4002 u72 72)⟩,⟨⟨(R Z939 u20 20),(R (R Z5427 u26 26) u90 90),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2344,(R Z6894 u104 104),Z2344,Z2344⟩,⟨(R u127 Z3251 127),(R Z7801 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4290 u86 86)⟩,⟨⟨Z1248,Z5835,Z1248,Z1248⟩,⟨(R u113 Z2527 113),Z7036,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3462,Z4510⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4638,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1390,Z6052,Z1390,Z1390⟩,⟨(R u49 Z2548 49),(R Z7093 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3547⟩,⟨⟨Z472,(R Z4855 u72 72),Z472,Z472⟩,⟨(R u38 Z1873 38),(R Z6258 u99 99),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2871,(R (R Z7310 u88 88) u98 98),Z2871,Z2871⟩,Z3826⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5327 u26 26) u86 86) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2143,(R (R Z6560 u98 98) u116 116),Z2143,Z2143⟩,⟨(R u108 Z3107 108),Z7629,(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R (R (R Z4068 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z1072 u86 86),(R (R Z5534 u26 26) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 Z2365 38),(R Z6943 u116 116),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u63 Z3271 63),Z4352⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4708,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1466,Z6100,Z1466,Z1466⟩,⟨(R Z2668 u36 36),(R Z7152 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3619⟩,⟨⟨(R u79 Z551 79),(R (R Z4939 u76 76) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u38 Z1934 38),(R Z6338 u116 116),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2940 113),(R (R Z7404 u88 88) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3866⟩,⟨⟨(R u15 Z762 15),(R Z5350 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 Z2178 108),(R Z6620 u116 116),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3154 127),(R Z7685 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4140⟩,⟨⟨Z1130,(R (R Z5570 u26 26) u90 90),Z1130,Z1130⟩,⟨(R Z2400 u102 102),Z6978,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3323,(R (R Z4408 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),(R Z4757 u72 72),(R (R (R Z298 u66 66) u86 86) u102 102),(R (R (R Z298 u66 66) u86 86) u102 102)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6162,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2745 113),(R Z7199 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3686⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4975 u26 26) u76 76) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1990,(R (R Z6390 u88 88) u116 116),Z1990,Z1990⟩,⟨Z2992,(R Z7504 u88 88),Z2992,Z2992⟩,(R (R Z3976 u72 72) u76 76)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5406 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6696,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u94 Z3222 94),(R Z7764 u98 98),(R u94 Z3222 94),(R u94 Z3222 94)⟩,(R Z4256 u86 86)⟩,⟨⟨Z1186,Z5688,Z1186,Z1186⟩,⟨(R u108 Z2492 108),Z7012,(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3420,Z4468⟩⟩,⟨⟨⟨(R Z378 u4 4),(R Z4810 u72 72),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1631,Z6202,Z1631,Z1631⟩,⟨(R (R Z2805 u86 86) u102 102),Z7237,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3759⟩,⟨⟨(R u94 Z709 94),(R (R Z5111 u26 26) u90 90),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z2050,(R Z6460 u99 99),Z2050,Z2050⟩,⟨(R u127 Z3045 127),(R (R Z7539 u88 88) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4018 u72 72)⟩,⟨⟨(R u84 Z950 84),Z5431,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2349,Z6902,Z2349,Z2349⟩,⟨(R u127 Z3255 127),Z7807,(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4298 u86 86)⟩,⟨⟨Z1274,Z5868,Z1274,Z1274⟩,⟨(R u113 Z2531 113),(R Z7043 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3488,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4656,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1400,(R Z6064 u98 98),Z1400,Z1400⟩,⟨(R u113 Z2572 113),Z7114,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3561⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u90 90),(R Z4876 u72 72),(R (R (R Z506 u66 66) u76 76) u90 90),(R (R (R Z506 u66 66) u76 76) u90 90)⟩,⟨(R Z1920 u102 102),Z6280,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2878,(R Z7333 u98 98),Z2878,Z2878⟩,Z3832⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5333 u26 26) u86 86) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2153,(R Z6572 u99 99),Z2153,Z2153⟩,⟨(R Z3119 u116 116),(R Z7648 u98 98),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4098 u76 76)⟩,⟨⟨Z1079,(R (R Z5538 u26 26) u90 90),Z1079,Z1079⟩,⟨Z2378,(R (R Z6949 u88 88) u98 98),Z2378,Z2378⟩,(R u127 Z3291 127),(R (R Z4372 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4720,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1478 94),Z6118,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2700,(R Z7157 u104 104),Z2700,Z2700⟩,Z3637⟩,⟨⟨Z577,(R (R Z4946 u76 76) u86 86),Z577,Z577⟩,⟨(R u38 Z1938 38),(R Z6352 u88 88),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2952 113),(R Z7427 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3875⟩,⟨⟨(R u15 Z766 15),(R Z5366 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2204,(R Z6632 u104 104),Z2204,Z2204⟩,⟨Z3194,(R (R Z7741 u98 98) u104 104),Z3194,Z3194⟩,Z4148⟩,⟨⟨Z1154,(R (R Z5577 u26 26) u90 90),Z1154,Z1154⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6993 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3328,(R (R Z4412 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R (R (R Z4785 u26 26) u72 72) u86 86) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6167,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u38 Z2767 38),(R Z7203 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3718⟩,⟨⟨(R u79 Z660 79),(R Z5008 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z2025 u99 99) u104 104),(R Z6400 u88 88),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨Z3008,(R Z7510 u88 88),Z3008,Z3008⟩,(R (R Z3988 u72 72) u86 86)⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R Z5415 u86 86),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2315,(R Z6704 u116 116),Z2315,Z2315⟩,⟨(R u63 Z3233 63),(R Z7768 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4264 u86 86)⟩,⟨⟨Z1196,Z5735,Z1196,Z1196⟩,⟨(R u49 Z2511 49),(R Z7018 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3437,Z4484⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R (R Z4815 u26 26) u72 72) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6210,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2815 63),(R (R Z7254 u98 98) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3763⟩,⟨⟨Z715,Z5175,Z715,Z715⟩,⟨Z2108,(R Z6482 u116 116),Z2108,Z2108⟩,⟨(R u127 Z3056 127),(R (R Z7546 u88 88) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4032 u72 72)⟩,⟨⟨(R u84 (R u68 Z1004 68) 84),Z5461,(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨(R u38 Z2353 38),(R Z6910 u104 104),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3259 127),(R Z7819 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4306 u86 86)⟩,⟨⟨(R Z1286 u90 90),Z5890,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2535 113),Z7051,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3495,Z4538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4550,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1362,Z6032,Z1362,Z1362⟩,⟨Z2541,(R Z7083 u88 88),Z2541,Z2541⟩,Z3506⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4822 u26 26) u72 72) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u38 Z1729 38),Z6228,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u127 Z2841 127),(R (R Z7275 u104 104) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3774⟩,⟨⟨(R u15 Z727 15),(R Z5316 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2131,(R Z6538 u98 98),Z2131,Z2131⟩,⟨Z3071,(R Z7553 u88 88),Z3071,Z3071⟩,(R Z4042 u72 72)⟩,⟨⟨Z1037,(R (R Z5514 u26 26) u90 90),Z1037,Z1037⟩,⟨Z2358,(R Z6922 u98 98),Z2358,Z2358⟩,⟨Z3264,(R Z7832 u104 104),Z3264,Z3264⟩,(R (R Z4316 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4680,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1427,Z6080,Z1427,Z1427⟩,⟨(R u49 Z2596 49),(R (R Z7138 u99 99) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3591⟩,⟨⟨Z512,(R Z4899 u72 72),Z512,Z512⟩,⟨(R u38 Z1927 38),Z6292,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z7360 u98 98),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,Z3849⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5338 u26 26) u86 86) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u108 Z2163 108),(R (R Z6590 u99 99) u116 116),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3137 63),Z7665,(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4116 u76 76)⟩,⟨⟨Z1088,(R (R Z5560 u26 26) u90 90),Z1088,Z1088⟩,⟨Z2387,(R (R Z6956 u88 88) u116 116),Z2387,Z2387⟩,(R u127 Z3297 127),(R (R Z4390 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R (R (R (R Z4737 u26 26) u72 72) u76 76) u90 90),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u94 Z1529 94),Z6138,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2719 49),Z7172,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3671⟩,⟨⟨Z618,(R (R Z4951 u76 76) u86 86),Z618,Z618⟩,⟨(R u38 Z1943 38),(R (R Z6368 u88 88) u99 99),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2961,Z7485,Z2961,Z2961⟩,Z3881⟩,⟨⟨(R u79 Z794 79),(R Z5393 u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2241 u99 99),(R Z6646 u104 104),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3208,(R Z7747 u98 98),Z3208,Z3208⟩,Z4170⟩,⟨⟨(R Z1176 u88 88),(R (R Z5582 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6999 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3393,Z4440⟩⟩,⟨⟨⟨(R u79 Z341 79),(R (R Z4793 u72 72) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6180 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2781,(R (R Z7212 u88 88) u116 116),Z2781,Z2781⟩,Z3735⟩,⟨⟨(R Z694 u30 30),(R (R (R Z5074 u26 26) u86 86) u90 90),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u38 Z2034 38),Z6434,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z3016 u90 90),(R (R Z7525 u88 88) u98 98),(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R (R (R Z3996 u26 26) u72 72) u90 90)⟩,⟨⟨Z917,(R (R Z5420 u26 26) u90 90),Z917,Z917⟩,⟨Z2331,Z6889,Z2331,Z2331⟩,⟨(R u127 Z3248 127),(R Z7797 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4282 u86 86)⟩,⟨⟨(R Z1204 u20 20),Z5828,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u49 Z2524 49),Z7032,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3456,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1381,Z6042,Z1381,Z1381⟩,⟨(R u49 Z2545 49),(R (R Z7088 u88 88) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3536⟩,⟨⟨(R u65 Z450 65),(R Z4835 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1788 u36 36),Z6244,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2855,(R Z7290 u116 116),Z2855,Z2855⟩,Z3800⟩,⟨⟨(R u15 Z735 15),(R Z5324 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2136,(R Z6554 u98 98),Z2136,Z2136⟩,⟨(R Z3094 u44 44),(R Z7563 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4060 u76 76) u86 86)⟩,⟨⟨Z1063,(R (R Z5525 u26 26) u90 90),Z1063,Z1063⟩,⟨(R u38 Z2362 38),Z6934,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3268 63),(R Z7852 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z4340⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4696,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1447,(R Z6092 u116 116),Z1447,Z1447⟩,⟨(R u49 Z2610 49),Z7148,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3616⟩,⟨⟨(R u15 Z519 15),(R Z4918 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u38 Z1931 38),(R Z6310 u98 98),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2921 49),(R Z7399 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3860⟩,⟨⟨(R u15 Z759 15),(R Z5345 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2169,(R Z6600 u99 99),Z2169,Z2169⟩,⟨(R u127 Z3151 127),(R Z7672 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4132⟩,⟨⟨(R Z1100 u30 30),(R (R Z5567 u26 26) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2396 u102 102),(R Z6972 u98 98),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3317,(R (R Z4402 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u86 86),(R (R Z4748 u72 72) u76 76),(R (R (R Z294 u66 66) u72 72) u86 86),(R (R (R Z294 u66 66) u72 72) u86 86)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z6154,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2733 113),Z7190,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3682⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1977,(R Z6380 u88 88),Z1977,Z1977⟩,⟨(R Z2989 u26 26),(R (R Z7494 u88 88) u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3885⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5399 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6668,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u94 Z3219 94),(R (R Z7753 u98 98) u104 104),(R u94 Z3219 94),(R u94 Z3219 94)⟩,Z4180⟩,⟨⟨Z1181,(R (R Z5586 u26 26) u90 90),Z1181,Z1181⟩,⟨(R Z2477 u44 44),(R Z7008 u99 99),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3399,Z4458⟩⟩,⟨⟨⟨Z369,(R (R Z4798 u72 72) u86 86),Z369,Z369⟩,⟨(R Z1627 u30 30),(R Z6196 u98 98),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7231 u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3741⟩,⟨⟨(R u94 Z703 94),(R (R Z5088 u26 26) u90 90),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u38 Z2044 38),Z6446,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z3031 63),(R (R Z7530 u88 88) u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4004 u72 72)⟩,⟨⟨(R Z940 u20 20),(R (R Z5428 u26 26) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2345,(R Z6898 u116 116),Z2345,Z2345⟩,⟨(R u127 Z3252 127),(R Z7802 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4292 u86 86)⟩,⟨⟨(R Z1259 u26 26),Z5849,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2528 113),Z7038,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3463,Z4512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4640,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1392,Z6054,Z1392,Z1392⟩,⟨(R u49 Z2549 49),(R Z7094 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3553⟩,⟨⟨(R Z483 u26 26),(R Z4856 u72 72),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1912,(R Z6260 u99 99),Z1912,Z1912⟩,⟨Z2872,(R (R Z7311 u88 88) u99 99),Z2872,Z2872⟩,Z3829⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5328 u26 26) u86 86) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2144,(R Z6562 u98 98),Z2144,Z2144⟩,⟨(R u108 Z3109 108),(R (R Z7643 u98 98) u99 99),(R u108 Z3109 108),(R u108 Z3109 108)⟩,(R Z4072 u76 76)⟩,⟨⟨(R Z1074 u86 86),(R (R Z5535 u26 26) u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u38 Z2366 38),Z6944,(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u63 Z3272 63),Z4356⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4712,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1468 u30 30),Z6102,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R Z2669 u20 20),(R Z7154 u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3620⟩,⟨⟨(R u79 Z557 79),(R (R Z4941 u76 76) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u38 Z1935 38),Z6344,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2943 113),(R (R Z7408 u88 88) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3868⟩,⟨⟨(R u15 Z763 15),(R Z5351 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2181,Z6622,Z2181,Z2181⟩,⟨(R u127 Z3166 127),Z7687,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4142⟩,⟨⟨Z1135,(R (R Z5571 u26 26) u90 90),Z1135,Z1135⟩,⟨Z2401,(R Z6979 u116 116),Z2401,Z2401⟩,Z3324,(R (R Z4409 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R (R Z299 u66 66) u72 72) u86 86) u102 102),(R Z4761 u72 72),(R (R (R (R Z299 u66 66) u72 72) u86 86) u102 102),(R (R (R (R Z299 u66 66) u72 72) u86 86) u102 102)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z6164,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨Z2753,Z7200,Z2753,Z2753⟩,Z3697⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2001,(R Z6394 u88 88),Z2001,Z2001⟩,⟨Z2997,(R (R Z7505 u88 88) u104 104),Z2997,Z2997⟩,(R Z3978 u72 72)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5410 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6698,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u94 Z3223 94),(R Z7765 u98 98),(R u94 Z3223 94),(R u94 Z3223 94)⟩,(R (R (R Z4258 u26 26) u86 86) u90 90)⟩,⟨⟨Z1190,Z5725,Z1190,Z1190⟩,⟨(R u108 Z2493 108),Z7014,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3432,Z4470⟩⟩,⟨⟨⟨(R Z379 u4 4),(R Z4811 u72 72),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u94 Z1644 94),Z6204,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2806,(R (R Z7250 u98 98) u104 104),Z2806,Z2806⟩,Z3760⟩,⟨⟨(R u94 Z711 94),(R (R Z5112 u26 26) u90 90),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z2083,(R Z6466 u104 104),Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R Z7540 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4020 u72 72)⟩,⟨⟨(R Z969 u67 67),Z5436,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u38 Z2350 38),(R Z6903 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3256 127),Z7813,(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4300 u86 86)⟩,⟨⟨(R Z1282 u90 90),Z5870,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2532 113),(R Z7046 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3489,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4660,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1401,(R Z6066 u99 99),Z1401,Z1401⟩,⟨(R u113 Z2574 113),(R Z7129 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3572⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R Z4880 u72 72),(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨(R Z1922 u102 102),(R Z6282 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2883,Z7341,Z2883,Z2883⟩,Z3842⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5334 u26 26) u86 86) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2154,(R (R Z6574 u99 99) u104 104),Z2154,Z2154⟩,⟨Z3124,(R (R Z7649 u98 98) u116 116),Z3124,Z3124⟩,(R Z4100 u76 76)⟩,⟨⟨Z1080,(R (R Z5539 u26 26) u90 90),Z1080,Z1080⟩,⟨Z2380,(R Z6951 u88 88),Z2380,Z2380⟩,(R u127 Z3292 127),(R (R Z4374 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4724,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 Z1480 94),Z6122,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2706 49),Z7159,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3639⟩,⟨⟨(R Z586 u4 4),(R (R Z4947 u76 76) u86 86),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u38 Z1939 38),(R Z6354 u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2953 113),Z7432,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3876⟩,⟨⟨(R u15 Z767 15),(R Z5369 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2212 u44 44),(R Z6640 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3198,(R Z7742 u98 98),Z3198,Z3198⟩,Z4158⟩,⟨⟨Z1155,(R (R Z5578 u26 26) u90 90),Z1155,Z1155⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6994 u98 98) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3335,(R (R Z4418 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R (R Z4786 u72 72) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6170,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2768,(R (R Z7205 u88 88) u98 98),Z2768,Z2768⟩,Z3719⟩,⟨⟨Z671,(R Z5009 u76 76),Z671,Z671⟩,⟨(R Z2027 u104 104),(R Z6410 u98 98),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3012,(R Z7511 u88 88),Z3012,Z3012⟩,(R Z3992 u72 72)⟩,⟨⟨(R Z887 u20 20),(R Z5416 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2318,(R Z6706 u116 116),Z2318,Z2318⟩,⟨(R u63 Z3234 63),(R (R Z7769 u99 99) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4266 u86 86)⟩,⟨⟨Z1197,Z5747,Z1197,Z1197⟩,⟨(R u49 Z2514 49),(R (R Z7019 u104 104) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3451,Z4488⟩⟩,⟨⟨⟨(R u1 Z423 1),(R (R (R Z4818 u26 26) u72 72) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6212,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2826 63),(R Z7255 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3764⟩,⟨⟨(R u94 Z716 94),Z5177,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2110,Z6486,Z2110,Z2110⟩,⟨(R u127 Z3057 127),(R (R Z7548 u88 88) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4034 u72 72)⟩,⟨⟨(R u84 (R u68 Z1010 68) 84),Z5462,(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,⟨Z2354,(R Z6914 u116 116),Z2354,Z2354⟩,⟨(R u127 Z3260 127),(R Z7822 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4310 u86 86)⟩,⟨⟨Z1287,(R Z5915 u98 98),Z1287,Z1287⟩,⟨(R u113 Z2536 113),Z7052,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3496,Z4540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4552,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1364,Z6034,Z1364,Z1364⟩,⟨(R u49 Z2542 49),(R (R Z7085 u88 88) u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3517⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4823 u26 26) u72 72) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u38 Z1730 38),Z6230,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u127 Z2847 127),(R Z7276 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3793⟩,⟨⟨(R u15 Z728 15),(R Z5320 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2133,(R Z6540 u98 98),Z2133,Z2133⟩,⟨Z3080,(R Z7556 u88 88),Z3080,Z3080⟩,(R Z4046 u72 72)⟩,⟨⟨Z1038,(R (R Z5517 u26 26) u90 90),Z1038,Z1038⟩,⟨(R u38 Z2359 38),(R Z6925 u104 104),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3265 63),Z7838,(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4320⟩⟩,⟨⟨⟨Z194,Z4684,Z194,Z194⟩,⟨(R u84 Z1429 84),Z6086,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2597 49),(R Z7144 u99 99),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3596⟩,⟨⟨(R u15 Z513 15),(R Z4901 u72 72),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u38 Z1928 38),(R Z6294 u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R Z7380 u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,Z3854⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5339 u26 26) u86 86) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 Z2165 108),(R Z6594 u99 99),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3138 63),(R Z7669 u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R Z4120 u76 76)⟩,⟨⟨Z1089,(R (R Z5562 u26 26) u90 90),Z1089,Z1089⟩,⟨Z2390,(R Z6957 u88 88),Z2390,Z2390⟩,(R u127 Z3298 127),(R (R Z4392 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u38 Z263 38),(R (R Z4740 u72 72) u76 76),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u94 Z1530 94),Z6140,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2727 113),(R Z7174 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3672⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4952 u26 26) u76 76) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1944 38),(R Z6370 u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2965,(R Z7486 u116 116),Z2965,Z2965⟩,Z3882⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z5394 u86 86),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6647 u104 104),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u94 Z3212 94),(R (R Z7750 u98 98) u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩,Z4172⟩,⟨⟨(R Z1177 u88 88),(R (R Z5583 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2454,(R Z7000 u98 98),Z2454,Z2454⟩,Z3394,Z4448⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z4795 u72 72) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6182,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2790,(R Z7213 u88 88),Z2790,Z2790⟩,Z3737⟩,⟨⟨(R Z695 u30 30),(R Z5075 u86 86),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2038,(R Z6438 u116 116),Z2038,Z2038⟩,⟨(R Z3017 u90 90),(R (R Z7527 u88 88) u98 98),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z3998 u72 72)⟩,⟨⟨Z934,(R (R Z5423 u26 26) u90 90),Z934,Z934⟩,⟨Z2342,(R Z6891 u98 98),Z2342,Z2342⟩,⟨(R u127 Z3249 127),(R Z7799 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4284 u86 86)⟩,⟨⟨Z1235,Z5832,Z1235,Z1235⟩,⟨(R u113 Z2525 113),Z7033,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3458,Z4500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4634,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1387,(R Z6046 u88 88),Z1387,Z1387⟩,⟨(R u49 Z2546 49),(R Z7089 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3538⟩,⟨⟨(R u65 Z452 65),(R Z4851 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1789 u36 36),(R Z6254 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2859,(R Z7291 u116 116),Z2859,Z2859⟩,Z3813⟩,⟨⟨(R u15 Z741 15),(R Z5325 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2141,(R Z6556 u98 98),Z2141,Z2141⟩,⟨(R Z3096 u44 44),(R (R Z7564 u88 88) u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4064 u76 76)⟩,⟨⟨(R Z1070 u86 86),(R (R Z5529 u26 26) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z2363 38),(R Z6936 u98 98),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 Z3269 63),Z4344⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4700,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1464,Z6096,Z1464,Z1464⟩,⟨(R u113 Z2633 113),Z7150,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3617⟩,⟨⟨(R u15 Z531 15),(R (R Z4937 u76 76) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u38 Z1932 38),(R Z6312 u98 98),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2930 49),(R (R Z7401 u88 88) u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3861⟩,⟨⟨(R u15 Z760 15),(R Z5346 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 Z2174 108),(R Z6604 u104 104),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3152 127),(R Z7682 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4134 u26 26) u90 90)⟩,⟨⟨(R Z1102 u30 30),(R (R Z5568 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2398 u102 102),Z6974,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3318,(R (R Z4404 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),(R (R Z4752 u72 72) u86 86),(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z6156,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2738 113),(R Z7192 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3683⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1978,(R Z6386 u88 88),Z1978,Z1978⟩,⟨(R Z2990 u26 26),(R Z7499 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3950⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5400 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z2280 108),Z6670,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3220,(R Z7755 u98 98),Z3220,Z3220⟩,Z4186⟩,⟨⟨Z1184,Z5591,Z1184,Z1184⟩,⟨Z2478,(R Z7009 u104 104),Z2478,Z2478⟩,Z3417,Z4460⟩⟩,⟨⟨⟨(R Z375 u4 4),(R (R (R Z4799 u26 26) u72 72) u90 90),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R Z1629 u30 30),(R Z6198 u99 99),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7234,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3756⟩,⟨⟨(R u94 Z705 94),(R (R Z5104 u26 26) u90 90),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u38 Z2045 38),(R Z6454 u98 98),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3036 63),(R (R (R Z7532 u88 88) u99 99) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4006 u72 72)⟩,⟨⟨(R Z941 u20 20),(R (R Z5429 u26 26) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2347,Z6899,Z2347,Z2347⟩,⟨(R u127 Z3253 127),Z7804,(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4294 u86 86)⟩,⟨⟨(R Z1260 u26 26),Z5853,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2529 113),(R Z7039 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3465,Z4522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4646,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1393,Z6056,Z1393,Z1393⟩,⟨(R u49 Z2550 49),(R Z7108 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3555⟩,⟨⟨(R Z484 u26 26),(R Z4857 u72 72),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1918 u102 102),Z6264,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2875,(R (R Z7313 u88 88) u104 104),Z2875,Z2875⟩,Z3830⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5329 u26 26) u86 86) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2145,(R Z6564 u98 98),Z2145,Z2145⟩,⟨(R u108 Z3113 108),(R Z7644 u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩,(R Z4080 u76 76)⟩,⟨⟨Z1075,(R (R Z5536 u26 26) u90 90),Z1075,Z1075⟩,⟨(R u38 Z2368 38),Z6945,(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 Z3273 63),Z4360⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4716,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1470 u30 30),Z6110,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z7155 u104 104) u116 116),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3632⟩,⟨⟨(R (R Z562 u67 67) u76 76),(R (R Z4944 u76 76) u86 86),(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨(R u38 Z1936 38),Z6346,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2946 113),(R Z7409 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3873⟩,⟨⟨(R u15 Z764 15),(R Z5356 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2187 u98 98),Z6624,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3177,(R (R (R Z7734 u98 98) u99 99) u104 104),Z3177,Z3177⟩,Z4144⟩,⟨⟨Z1136,(R (R Z5574 u26 26) u90 90),Z1136,Z1136⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6980,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3325,(R (R Z4410 u26 26) u90 90)⟩⟩,⟨⟨⟨Z300,(R Z4765 u72 72),Z300,Z300⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z6165,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u38 Z2756 38),Z7201,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3708⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2002,(R Z6396 u88 88),Z2002,Z2002⟩,⟨Z3002,(R Z7506 u88 88),Z3002,Z3002⟩,(R Z3980 u72 72)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5411 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2295,Z6700,Z2295,Z2295⟩,⟨Z3224,(R (R Z7766 u98 98) u116 116),Z3224,Z3224⟩,(R (R (R Z4260 u26 26) u86 86) u90 90)⟩,⟨⟨Z1191,Z5729,Z1191,Z1191⟩,⟨(R Z2504 u104 104),Z7015,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3433,Z4472⟩⟩,⟨⟨⟨Z406,(R (R (R Z4813 u26 26) u72 72) u90 90),Z406,Z406⟩,⟨(R Z1657 u88 88),(R Z6206 u104 104),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2811 63),(R Z7251 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3761⟩,⟨⟨(R u94 Z713 94),(R (R Z5113 u26 26) u90 90),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z2084,Z6478,Z2084,Z2084⟩,⟨(R u127 Z3050 127),(R Z7542 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4024 u72 72)⟩,⟨⟨(R u84 Z998 84),Z5442,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2351,Z6905,Z2351,Z2351⟩,⟨(R u127 Z3257 127),Z7814,(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4302 u86 86)⟩,⟨⟨(R Z1283 u90 90),Z5871,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2533 113),Z7047,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3491,Z4534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4664,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1404,(R Z6068 u99 99),Z1404,Z1404⟩,⟨(R u113 Z2576 113),(R (R Z7130 u98 98) u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3575⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R Z4881 u72 72),(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨Z1923,(R Z6284 u116 116),Z1923,Z1923⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z7353 u98 98) u99 99),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3843⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5335 u26 26) u86 86) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2155,(R (R Z6576 u99 99) u104 104),Z2155,Z2155⟩,⟨(R u63 Z3127 63),(R Z7650 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4108 u76 76)⟩,⟨⟨Z1082,(R (R Z5540 u26 26) u90 90),Z1082,Z1082⟩,⟨Z2381,(R (R Z6952 u88 88) u104 104),Z2381,Z2381⟩,(R u127 Z3293 127),(R (R Z4376 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4733 u72 72) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1481 94),(R Z6130 u98 98),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2707 49),Z7169,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3641⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R Z4948 u76 76) u86 86),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u38 Z1940 38),(R Z6356 u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2955 113),Z7464,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3878⟩,⟨⟨(R u15 Z768 15),(R Z5370 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2214 u44 44),(R (R Z6642 u104 104) u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3200 u30 30),(R Z7744 u98 98),(R Z3200 u30 30),(R Z3200 u30 30)⟩,Z4160⟩,⟨⟨Z1167,(R (R Z5579 u26 26) u90 90),Z1167,Z1167⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6995 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3341,(R (R Z4420 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R (R Z4788 u72 72) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6172,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u38 Z2769 38),(R (R Z7206 u88 88) u99 99),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3722⟩,⟨⟨Z678,(R Z5033 u76 76),Z678,Z678⟩,⟨(R (R Z2028 u99 99) u104 104),(R Z6414 u99 99),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨(R Z3013 u90 90),(R (R (R Z7522 u88 88) u98 98) u99 99),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R (R Z3993 u26 26) u72 72) u90 90)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5417 u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2319,Z6712,Z2319,Z2319⟩,⟨(R u63 Z3237 63),(R (R (R Z7779 u99 99) u104 104) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4268 u86 86)⟩,⟨⟨Z1198,Z5750,Z1198,Z1198⟩,⟨(R u49 Z2515 49),(R Z7020 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3452,Z4492⟩⟩,⟨⟨⟨(R u1 Z426 1),(R (R (R Z4819 u26 26) u72 72) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6218,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2834 127),(R Z7256 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3765⟩,⟨⟨(R u94 Z717 94),Z5189,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2115,Z6488,Z2115,Z2115⟩,⟨(R u127 Z3062 127),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4036 u72 72)⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z5484,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨Z2355,Z6915,Z2355,Z2355⟩,⟨(R u127 Z3261 127),(R Z7828 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4312 u86 86)⟩,⟨⟨Z1343,(R Z5918 u99 99),Z1343,Z1343⟩,⟨(R u113 Z2537 113),Z7067,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3498,Z4542⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21306 ok21306)
