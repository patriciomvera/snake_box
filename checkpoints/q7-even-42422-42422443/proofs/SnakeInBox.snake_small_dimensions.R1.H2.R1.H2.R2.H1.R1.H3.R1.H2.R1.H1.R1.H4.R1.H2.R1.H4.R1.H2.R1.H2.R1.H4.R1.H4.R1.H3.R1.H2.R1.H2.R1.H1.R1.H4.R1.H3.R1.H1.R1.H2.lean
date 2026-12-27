import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s32098 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 6567788577942053109796) (lf 57349)) (node (lf 860217) (lf 16107462768) (lf 860217) (lf 860217)) (node (lf 14832722117) (lf 1080959575597154350) (lf 14832722117) (lf 14832722117)) (node (lf 16577781959) (lf 1004400584847409194) (lf 16577781959) (lf 16577781959))) (node (node (lf 10403029131) (lf 3490145) (lf 7969930278730879074340) (lf 10403029131)) (node (lf 532525) (lf 6715389541134645952528) (lf 532525) (lf 532525)) (node (lf 51133264076883) (lf 105565599039546) (lf 51133264076883) (lf 51133264076883)) (node (lf 17248952553) (lf 1004421477447696454) (lf 17248952553) (lf 17248952553))) (node (node (lf 3422773267) (lf 819744752848519196) (lf 8560118010396182773810) (lf 3422773267)) (node (lf 3825655861) (lf 6862963500321660567580) (lf 3825655861) (lf 3825655861)) (node (lf 136903762043093) (lf 9298140915524447191126) (lf 136903762043093) (lf 136903762043093)) (node (lf 113643491687329514818043960) (lf 8560262102494514708488) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 120956816408716) (lf 116561319460916) (lf 8117459212916736180292) (lf 120956816408716)) (node (lf 139100905906333) (lf 7822203208151649861676) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010313305) (lf 122606686879764) (lf 70925010313305) (lf 70925010313305)) (node (lf 2105595) (lf 936838887815544852) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597575) (lf 3424565) (lf 7453250307880231714852) (lf 1597575)) (node (lf 8633859947400709554314) (lf 1135020366734786638) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523139655) (lf 8043735274921919152174) (lf 44535523139655) (lf 44535523139655)) (node (lf 136355549880548) (lf 1004411580500721714) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 86321394720907) (lf 3449251) (lf 6936777503711955402790) (lf 86321394720907)) (node (lf 133602945163411) (lf 9150368766067990708240) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327672045637) (lf 8265096213702441074752) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315731) (lf 1004421478253002834) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838659603) (lf 1080971123422527516) (lf 8560262125584258891826) (lf 5838659603)) (node (lf 67623924949035) (lf 954848888547082268) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357895706) (lf 1004392885984198664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812229816) (lf 7453223273088327909388) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1564815) (lf 927841589735833654) (lf 9002947965552190685254) (lf 1564815)) (node (lf 4362575929) (lf 6863008545114027376684) (lf 4362575929) (lf 4362575929)) (node (lf 876645) (lf 134155384815636) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 846774590507466772) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 6936804524210208047140) (lf 4630814725)) (node (lf 11611234469) (lf 1117010368419266646) (lf 11611234469) (lf 11611234469)) (node (lf 62128917192721) (lf 1080969471201902644) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980467885) (lf 972882535221231672) (lf 16980467885) (lf 16980467885))) (node (node (lf 5301723147) (lf 3539327) (lf 7969840207837843128358) (lf 5301723147)) (node (lf 64324987412501) (lf 7822284257551779889168) (lf 64324987412501) (lf 64324987412501)) (node (lf 990910679573217476) (lf 131955623329876) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 139104933028069) (lf 6936606350433440595976) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14496743560) (lf 954870334929666092) (lf 8560226100085774745656) (lf 14496743560)) (node (lf 9224227824150619963546) (lf 113260167282716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555767837) (lf 1004421473286946824) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250203) (lf 8560054939110678544396) (lf 16846250203) (lf 16846250203))) (node (node (lf 1466531) (lf 954865386523361338) (lf 9002983999846767853648) (lf 1466531)) (node (lf 1613893) (lf 8043645201829859950636) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1004417077119418404) (lf 1925315) (lf 1925315)) (node (lf 17249018049) (lf 891816085010481172) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13355786375) (lf 3490133) (lf 9002857874867945439268) (lf 13355786375)) (node (lf 131403384938639) (lf 1135039058432458864) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438002440724053245970) (lf 1080980466318344244) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194347) (lf 1099000917242314812) (lf 16175194347) (lf 16175194347))) (node (node (lf 5435957261) (lf 927831143100301328) (lf 9003056034351061729318) (lf 5435957261)) (node (lf 93696104730989123407855638) (lf 8265096187314162008080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 138554572243056) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130775) (lf 6936723444023752441864) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698373275) (lf 11678277678) (lf 7969903270327254335548) (lf 14698373275)) (node (lf 35738221912093) (lf 8043744272225569259548) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218653) (lf 891817738975625228) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050869) (lf 9002893890470824935436) (lf 17249050869) (lf 17249050869))) (node (node (lf 319525) (lf 1008911880586788928) (lf 319525) (lf 319525)) (node (lf 1035941177349128326) (lf 8043735273822407524396) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007269) (lf 1004403883113906214) (lf 2007269) (lf 2007269)) (node (lf 3244301) (lf 972888576092618772) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155655) (lf 3227941) (lf 7305658340891777351716) (lf 155655)) (node (lf 32438747504683) (lf 16912769148) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663117) (lf 7822284274044454305838) (lf 1663117) (lf 1663117)) (node (lf 1908841) (lf 1004410480452206634) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3260771) (lf 7969939285930133831716) (lf 11476885643)) (node (lf 7583834157) (lf 7600833256674315042832) (lf 7583834157) (lf 7583834157)) (node (lf 51132995625029) (lf 138550948364346) (lf 51132995625029) (lf 51132995625029)) (node (lf 1990771) (lf 1004417079669555274) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 864780749122306076) (lf 8117414167024857743410) (lf 12013756563)) (node (lf 8120639543) (lf 8043555121041219354652) (lf 8120639543) (lf 8120639543)) (node (lf 136904298930389) (lf 8855446081551400173658) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775456473) (lf 882782497342128140) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 270363) (lf 119859854393396) (lf 9002920942854914785348) (lf 270363)) (node (lf 9298023808194401632412) (lf 9297942734051098345516) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 106390194929471084095537232) (lf 122608163454996) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105535) (lf 1044925280483049492) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1335443) (lf 3522871) (lf 8560054952304818077732) (lf 1335443)) (node (lf 3020251173) (lf 981901280086278228) (lf 3020251173) (lf 3020251173)) (node (lf 61028197556295) (lf 837769590141796404) (lf 61028197556295) (lf 61028197556295)) (node (lf 7181262891) (lf 972882534818578482) (lf 7181262891) (lf 7181262891))) (node (node (lf 95117487743109) (lf 3219847) (lf 7305739406784581795878) (lf 95117487743109)) (node (lf 1089971177395601554) (lf 954842291477315600) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632852) (lf 9298140903429819285568) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 1099000918718709842) (lf 2007157) (lf 2007157))) (node (node (lf 1499287) (lf 783720904101576748) (lf 9003056040948131495986) (lf 1499287)) (node (lf 103916399648939) (lf 1080949679992504348) (lf 103916399648939) (lf 103916399648939)) (node (lf 8191345281055680184474) (lf 860285394489851912) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056315) (lf 8117306059743079727116) (lf 2056315) (lf 2056315))) (node (node (lf 4362346525) (lf 981891933365026870) (lf 9002983994349209714758) (lf 4362346525)) (node (lf 1153027620231151800) (lf 8264961094718503436332) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876579) (lf 860285396368900132) (lf 876579) (lf 876579)) (node (lf 8658067521) (lf 945853783786012692) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 7748461263454904713252) (lf 11074117765)) (node (lf 103915460010125) (lf 1008926176385433690) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206735) (lf 14362001460) (lf 15101206735) (lf 15101206735)) (node (lf 2072817) (lf 1044957721445335096) (lf 2072817) (lf 2072817))) (node (node (lf 9731956871) (lf 774708755769425936) (lf 7748515307749944885286) (lf 9731956871)) (node (lf 31339638464533) (lf 9298023783451228373008) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269854716100) (lf 123159664394326) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9298276040563618513108) (lf 945830694041583624) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1269787) (lf 1008900885470511148) (lf 8560280143281303289912) (lf 1269787)) (node (lf 35738222026797) (lf 123155772080156) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101305051) (lf 1099000913752653832) (lf 15101305051) (lf 15101305051)) (node (lf 2072701) (lf 7748461250260765179916) (lf 2072701) (lf 2072701))) (node (node (lf 94569074278532) (lf 981891933633462330) (lf 8560262143176444936274) (lf 94569074278532)) (node (lf 11953940565910645915652) (lf 9298023798844391161900) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1597603) (lf 1004421475165995044) (lf 1597603) (lf 1597603)) (node (lf 9482761497348356702400) (lf 990895278289027092) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13355901063) (lf 3539287) (lf 8117450188125295378468) (lf 13355901063)) (node (lf 1071961176664227982) (lf 6346382602065745772560) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211795902611) (lf 1008926169741606964) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040943791) (lf 1004413780731969604) (lf 16040943791) (lf 16040943791))) (node (node (lf 79724190736521) (lf 963877532305375248) (lf 7305757423382114566186) (lf 79724190736521)) (node (lf 135802102669491) (lf 8043744265628499492880) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 8265105228598277226574) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 9002776794681489833992) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129505521685) (lf 963877534318641198) (lf 8560226102284798001212) (lf 51129505521685)) (node (lf 68723570810925) (lf 8265123215508996046876) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980353181) (lf 936853735249412108) (lf 16980353181) (lf 16980353181)) (node (lf 16980549821) (lf 8117513225325939146764) (lf 16980549821) (lf 16980549821))) (node (node (lf 466983) (lf 1135012670153392192) (lf 466983) (lf 466983)) (node (lf 58829979639883) (lf 8043744281021662281772) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443547813) (lf 1004411579695415334) (lf 16443547813) (lf 16443547813)) (node (lf 3490065) (lf 1098992666072973332) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 7969741127546529169444) (lf 1106053)) (node (lf 96218878664843) (lf 963883580894396494) (lf 96218878664843) (lf 96218878664843)) (node (lf 1810641) (lf 116559910174766) (lf 1810641) (lf 1810641)) (node (lf 13282196226605860044900) (lf 1004421475568648234) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1155085) (lf 3482023) (lf 8117540260117842952228) (lf 1155085)) (node (lf 925713) (lf 9150359758868735950864) (lf 925713) (lf 925713)) (node (lf 46734814781461) (lf 116561118134336) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255332435) (lf 1044957722653294666) (lf 8255332435) (lf 8255332435))) (node (node (lf 46732801187861) (lf 954852741669879836) (lf 9002893911361545863218) (lf 46732801187861)) (node (lf 8120705081) (lf 783712100559470620) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867454570708) (lf 122606552866852) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905641238745) (lf 972854491231715340) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 86441664369572614215221262) (lf 131954482479156) (lf 8117513256112264724548) (lf 86441664369572614215221262)) (node (lf 516155) (lf 11543150636) (lf 516155) (lf 516155)) (node (lf 106390194929471083827036192) (lf 122609103093780) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056383) (lf 936839987327189012) (lf 2056383) (lf 2056383)))) (node (node (node (lf 872488965) (lf 3506491) (lf 7231925407792333471780) (lf 872488965)) (node (lf 24741897609229) (lf 1117009268907638868) (lf 24741897609229) (lf 24741897609229)) (node (lf 8191291231262545068174) (lf 12482723892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1925291) (lf 1044957721042681906) (lf 1925291) (lf 1925291))) (node (node (lf 11611021453) (lf 3441021) (lf 7969822193439333613606) (lf 11611021453)) (node (lf 31339638579237) (lf 1080943082922737680) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330785989) (lf 117661569302606) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329169461) (lf 1098997064119550015) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159239) (lf 819749701120606252) (lf 9002857885863061717048) (lf 12282159239)) (node (lf 138001394393259) (lf 102265050841116) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810525) (lf 882810539452432392) (lf 1810525) (lf 1810525)) (node (lf 8255266907) (lf 6936723446222775697420) (lf 8255266907) (lf 8255266907))) (node (node (lf 6510092321) (lf 1116992774085738550) (lf 9002956974950468698186) (lf 6510092321)) (node (lf 565315) (lf 7084387488397454164012) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 860290893927120932) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 846777889042399252) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2617319431) (lf 3293515) (lf 9002839860469435924516) (lf 2617319431)) (node (lf 846771849111306380) (lf 1135026963804553306) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16175079633) (lf 16643981364) (lf 16175079633) (lf 16175079633)) (node (lf 16980418733) (lf 1004411581171810364) (lf 16980418733) (lf 16980418733))) (node (node (lf 13892706443) (lf 107212047810576) (lf 8560226090190170095654) (lf 13892706443)) (node (lf 64325524299813) (lf 119856431841296) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106587159) (lf 123159932829786) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135041812513980628) (lf 6567779555349635563528) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10537361555) (lf 1116987276527599660) (lf 7748515319844572790844) (lf 10537361555)) (node (lf 33539064504349) (lf 7896134290838605381660) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353243) (lf 1004393985764278284) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658288700) (lf 7674692288364302270476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368103) (lf 1135009371618508858) (lf 9003056058540317540434) (lf 1368103)) (node (lf 1026937276495052932) (lf 119858310889516) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258149) (lf 1044957720103157796) (lf 7047258149) (lf 7047258149)) (node (lf 3260675) (lf 945863679390810132) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9731907719) (lf 3490139) (lf 7674737337554715590692) (lf 9731907719)) (node (lf 3154485265) (lf 6862891436130552741904) (lf 3154485265) (lf 3154485265)) (node (lf 120410953375891) (lf 1135039055815114804) (lf 120410953375891) (lf 120410953375891)) (node (lf 8855513644349823500462) (lf 1004421477313478724) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 79724123619464) (lf 1008913528579162128) (lf 8117414162626811232298) (lf 79724123619464)) (node (lf 100617327796375) (lf 9298140877041540218896) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 8855419056655101018196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 7674692286165279014920) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569877) (lf 1135014320159031342) (lf 9002956967253887303740) (lf 51131384569877)) (node (lf 106115557187741) (lf 8855446047466539712540) (lf 106115557187741) (lf 106115557187741)) (node (lf 778331) (lf 1004421473555382284) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 747687700647411732) (lf 1056891) (lf 1056891))) (node (node (lf 7046750217) (lf 14228676692) (lf 7046750217) (lf 7046750217)) (node (lf 12175328513094792527882) (lf 8855446056262632734764) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7047274535) (lf 1004418176765280294) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 1098993765584617492) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3162419) (lf 6567806592340562624548) (lf 1597573)) (node (lf 102816082649227) (lf 1008919577168183374) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832672909) (lf 131953073193006) (lf 14832672909) (lf 14832672909)) (node (lf 1117024664621465828) (lf 1004403883919212594) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9887652990688889487364) (lf 3252619) (lf 9003001990056021557284) (lf 9887652990688889487364)) (node (lf 92487031301390908245950482) (lf 95667175669776) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133264076821) (lf 136352327729216) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443662547) (lf 1004423677142073424) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981059645083369476) (lf 981874339434151964) (lf 7969930286427460468786) (lf 10182981059645083369476)) (node (lf 16711688377) (lf 8855220867485170778140) (lf 16711688377) (lf 16711688377)) (node (lf 51133398212635) (lf 1004379691844468744) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956185273) (lf 6567779557548658819084) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1826971) (lf 878304194132918326) (lf 9002983993249698086980) (lf 1826971)) (node (lf 1564859) (lf 981879282806980652) (lf 1564859) (lf 1564859)) (node (lf 1153045214564942040) (lf 122610042732564) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1958111) (lf 1098969576328445972) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 7969795170742057713700) (lf 2483134469)) (node (lf 4094009357) (lf 981902379597906006) (lf 4094009357) (lf 4094009357)) (node (lf 1712209) (lf 12885426228) (lf 1712209) (lf 1712209)) (node (lf 15772246187) (lf 1004411580903374904) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3383707) (lf 7231970444888118886438) (lf 1171471)) (node (lf 33538661834773) (lf 7822257235954015617040) (lf 33538661834773) (lf 33538661834773)) (node (lf 134705007239381) (lf 136353267253326) (lf 134705007239381) (lf 134705007239381)) (node (lf 112434676557187076642734132) (lf 1098999263142838335) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14563860617) (lf 864785697394393132) (lf 9002893914660080746552) (lf 14563860617)) (node (lf 138001260044443) (lf 105563585773596) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718605909) (lf 909832137216704520) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599003) (lf 7305676342096147333132) (lf 16980599003) (lf 16980599003))) (node (node (lf 417827) (lf 12483584058) (lf 9003002010946742485066) (lf 417827)) (node (lf 1614019) (lf 8855274919476792344620) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 891817740586237988) (lf 1990887) (lf 1990887)) (node (lf 17249050849) (lf 972878680487821332) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4765048839) (lf 3293521) (lf 7674692301558441803812) (lf 4765048839)) (node (lf 91277957943849737030778894) (lf 1117015865977405536) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1080987069898670224) (lf 1080977167783411764) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1957999) (lf 1004421476776607804) (lf 1957999) (lf 1957999))) (node (node (lf 7600842263877932630150) (lf 864780748316999696) (lf 8560262118987189125158) (lf 7600842263877932630150)) (node (lf 1499191) (lf 138548129792016) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 131956428636256) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 7969732104954111623176) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627475) (lf 878301994572759086) (lf 7453376421863937851452) (lf 12550627475)) (node (lf 68723570860061) (lf 8265096193911231774748) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218709) (lf 860290892316508172) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599029) (lf 9002857861673805905932) (lf 16980599029) (lf 16980599029))) (node (node (lf 1035927981531652258) (lf 927847087293972544) (lf 9003056064037875679324) (lf 1035927981531652258)) (node (lf 12027736546106338197510) (lf 138550008840236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908965) (lf 1004396186532397094) (lf 1908965) (lf 1908965)) (node (lf 3227913) (lf 1098986069003108372) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2885787659) (lf 3375457) (lf 7748542328248197529636) (lf 2885787659)) (node (lf 925743) (lf 9150287701274697891856) (lf 925743) (lf 925743)) (node (lf 8929188018558074372242) (lf 123157516910646) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584161873) (lf 1098986074036666436) (lf 7584161873) (lf 7584161873))) (node (node (lf 114358941221000) (lf 1135014318145765392) (lf 7305739413381651562546) (lf 114358941221000)) (node (lf 9076653869361651826838) (lf 9298275985030361579536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 9298167936022699835476) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077753) (lf 7748515291257270468616) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 103914386186381) (lf 105564055535668) (lf 8560280145480326545468) (lf 103914386186381)) (node (lf 139100906021021) (lf 6715398563727063498796) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827035) (lf 1099000914021089292) (lf 1827035) (lf 1827035)) (node (lf 1007679) (lf 846766893925957652) (lf 1007679) (lf 1007679))) (node (node (lf 3825508361) (lf 14631067738) (lf 3825508361) (lf 3825508361)) (node (lf 14698504331) (lf 837765192095268910) (lf 14698504331) (lf 14698504331)) (node (lf 15638257863) (lf 1044940128051331110) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 1044956066809085972) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90117) (lf 3490079) (lf 6789149506826970382372) (lf 90117)) (node (lf 860169) (lf 16107724912) (lf 860169) (lf 860169)) (node (lf 1663173) (lf 1135002771930906670) (lf 1663173) (lf 1663173)) (node (lf 16577781927) (lf 1004403883382341674) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3514795) (lf 8117504231320823922724) (lf 11476770955)) (node (lf 368657) (lf 6862963493724590800912) (lf 368657) (lf 368657)) (node (lf 48933972369477) (lf 8855301948771138011194) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175145169) (lf 1004423676470984774) (lf 16175145169) (lf 16175145169))) (node (node (lf 5570453523) (lf 878301993364799516) (lf 9002839868166017318962) (lf 5570453523)) (node (lf 66524279136309) (lf 7084324429206577840156) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564384981) (lf 8855446079352376918102) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955258445145505848) (lf 9003056017858387312648) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120958896808090) (lf 117658683621428) (lf 9002902928456405270596) (lf 120958896808090)) (node (lf 864795044787617948) (lf 8264925065921484406828) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332555800609) (lf 122606955347988) (lf 53332555800609) (lf 53332555800609)) (node (lf 2105591) (lf 945846087204503572) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1204363) (lf 3359031) (lf 7674611236765148987428) (lf 1204363)) (node (lf 8633913990596238000266) (lf 1135020368882270286) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 61028331806795) (lf 8855392014166615818286) (lf 61028331806795) (lf 61028331806795)) (node (lf 1925227) (lf 1004413779524010034) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743115) (lf 3506553) (lf 7969795171841569341478) (lf 95117487743115)) (node (lf 133603213598867) (lf 864770297587728400) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995510293) (lf 8855392024062220468288) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315699) (lf 1004423677276291154) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838921751) (lf 1116999920441557020) (lf 9002983983354093436978) (lf 5838921751)) (node (lf 94902964506261946789871642) (lf 963856087936040988) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003542139091) (lf 860278797419986952) (lf 138003542139091) (lf 138003542139091)) (node (lf 9187586568371679461560) (lf 7674584201973245181964) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1826959) (lf 927848737836482614) (lf 7969939304621831503942) (lf 1826959)) (node (lf 96718788228421268288241696) (lf 7084369473998944649260) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876647) (lf 860278799299035172) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 882803388063301652) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 7305739405685070168100) (lf 9463472261)) (node (lf 103915460059277) (lf 1135024764781297750) (lf 103915460059277) (lf 103915460059277)) (node (lf 1513271053890756686) (lf 1135012667535654964) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1925293) (lf 1004421476508172344) (lf 1925293) (lf 1925293))) (node (node (lf 5301723143) (lf 123158389325859) (lf 8117414160427787976742) (lf 5301723143)) (node (lf 33538930286629) (lf 8043645186436697161744) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098999269854716114) (lf 136353669906516) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104933028053) (lf 738665108095533064) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14497022102) (lf 963864889196724268) (lf 8560235107285029503032) (lf 14497022102)) (node (lf 9224227823600260169882) (lf 116558702215196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057693) (lf 1004423672310235144) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 9002776796880513089548) (lf 16846250171) (lf 16846250171))) (node (node (lf 1351717) (lf 963872585778118714) (lf 8560280156475442823248) (lf 1351717)) (node (lf 1459221260487139394) (lf 8265006130714777223212) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1925283) (lf 945860936114782244) (lf 1925283) (lf 1925283)) (node (lf 17248952545) (lf 936852081955274772) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 7305793448880598712356) (lf 11208351879)) (node (lf 855780147877691534) (lf 1135039060579942512) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438020455122562727954) (lf 1135023662652096564) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194343) (lf 891820491177246788) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957257) (lf 954852740864573456) (lf 7305739408983605051434) (lf 5435957257)) (node (lf 93696104730989123407757334) (lf 8855391997673941401616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 138555109113976) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130743) (lf 7969741112153366380552) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618171440365453450) (lf 13087653934) (lf 8560199080687033729084) (lf 8043618171440365453450)) (node (lf 68723839311917) (lf 8265105201110486532124) (lf 68723839311917) (lf 68723839311917)) (node (lf 16980353237) (lf 1004411577950584844) (lf 16980353237) (lf 16980353237)) (node (lf 141304224719037) (lf 7748569336651822268428) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3825524773) (lf 1080969474624847936) (lf 3825524773) (lf 3825524773)) (node (lf 1035945575395639430) (lf 8855392013067104190508) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876165) (lf 1004406082137194534) (lf 1876165) (lf 1876165)) (node (lf 3260685) (lf 1098989367538040852) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155659) (lf 3260709) (lf 7453232293481722200100) (lf 155659)) (node (lf 90068884478223274941366282) (lf 16913031292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832771269) (lf 8265006131814288850990) (lf 14832771269) (lf 14832771269)) (node (lf 7584161895) (lf 1004413778987139114) (lf 7584161895) (lf 7584161895))) (node (node (lf 13624369291) (lf 3211625) (lf 8117513238520078680100) (lf 13624369291)) (node (lf 7583670289) (lf 7822194185559232315408) (lf 7583670289) (lf 7583670289)) (node (lf 64327672045651) (lf 8043735281518988918842) (lf 64327672045651) (lf 64327672045651)) (node (lf 7852679251) (lf 1004418179181199434) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161240211) (lf 10940022812) (lf 8560136024794692288562) (lf 14161240211)) (node (lf 4362543157) (lf 8264916049926136627228) (lf 4362543157) (lf 4362543157)) (node (lf 15101272277) (lf 9298167939321234718810) (lf 15101272277) (lf 15101272277)) (node (lf 136905775456441) (lf 891789696731086860) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270359) (lf 123156241842228) (lf 8117504248913009967172) (lf 270359)) (node (lf 1135011022429847708) (lf 819749693805723692) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 106389051217826615441096736) (lf 107764957872148) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2056439) (lf 1098968476816801812) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 3359035) (lf 9002776810074652622884) (lf 1597587)) (node (lf 4094009387) (lf 1008922877850550356) (lf 4094009387) (lf 4094009387)) (node (lf 43435743043599) (lf 864791188308672564) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958123) (lf 1004421476105519154) (lf 1958123) (lf 1958123))) (node (node (lf 9731940485) (lf 3375485) (lf 7453313359374526644262) (lf 9731940485)) (node (lf 1089973376418857106) (lf 963849490866274320) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510599237843) (lf 8855446067257749012544) (lf 121510599237843) (lf 121510599237843)) (node (lf 68727597867093) (lf 990910678095855704) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1761431) (lf 878297596391964716) (lf 7969840217733447778360) (lf 1761431)) (node (lf 103916399648923) (lf 1134992876326256668) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675162) (lf 1004400582565707784) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 8560027917512914272268) (lf 8389615707) (lf 8389615707))) (node (node (lf 6509830173) (lf 1008913531129298998) (lf 9003002008747719229510) (lf 6509830173)) (node (lf 140750441922748) (lf 8855256905078282829868) (lf 140750441922748) (lf 140750441922748)) (node (lf 106994141370981130044981282) (lf 1004400584444756004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 972875381952888852) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 7969822192339821985828) (lf 13221601413)) (node (lf 12684992677) (lf 1080983768276009050) (lf 12684992677) (lf 12684992677)) (node (lf 16174948559) (lf 14630469684) (lf 16174948559) (lf 16174948559)) (node (lf 16980517037) (lf 1099000916973879352) (lf 16980517037) (lf 16980517037))) (node (node (lf 11745239183) (lf 878296495001272336) (lf 8560172046994641551398) (lf 11745239183)) (node (lf 64325255864357) (lf 113259361976336) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 131955757547606) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863588) (lf 1098953083653881864) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3959660571) (lf 1008913530458210348) (lf 9003056044246666379320) (lf 3959660571)) (node (lf 35738222026781) (lf 131951865233436) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832853205) (lf 122604941901836) (lf 14832853205) (lf 14832853205)) (node (lf 68727329235005) (lf 8560117989505461846028) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 125355869642914) (lf 1008913531397734458) (lf 9002984000946279481426) (lf 125355869642914)) (node (lf 11953940565910645915652) (lf 113261241024556) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8929278100447367282850) (lf 990896932388569124) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 1044938474622779412) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3277145) (lf 8560172045895129923620) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 6420169578360718196752) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361361107) (lf 1135026961187029044) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040911055) (lf 936856487451033668) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697059469) (lf 981874338628845584) (lf 7453331375972059414570) (lf 114908697059469)) (node (lf 101717107859607) (lf 8265105194513416765456) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 8265123242996786741326) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 9002812823478508863496) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129505521677) (lf 981891932828155950) (lf 9002947960054632546364) (lf 51129505521677)) (node (lf 68723570810909) (lf 8855419025868775440412) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344028) (lf 1004417075508805644) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104664395965) (lf 9002956940865608237068) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 319497) (lf 13825761358) (lf 319497) (lf 319497)) (node (lf 58829174300683) (lf 8265105209906579554348) (lf 58829174300683) (lf 58829174300683)) (node (lf 15369543845) (lf 1004413778718703654) (lf 15369543845) (lf 15369543845)) (node (lf 3178773) (lf 972892974139195412) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 8117315080136474017828) (lf 1138821)) (node (lf 129204361732267) (lf 963883583041880142) (lf 129204361732267) (lf 129204361732267)) (node (lf 14832771213) (lf 117659421818926) (lf 14832771213) (lf 14832771213)) (node (lf 136905372803303) (lf 1004423674591936554) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 24740957921293) (lf 3178869) (lf 8560262117887677497380) (lf 24740957921293)) (node (lf 7583834129) (lf 9297933711458680799248) (lf 7583834129) (lf 7583834129)) (node (lf 64327135158293) (lf 117660629778496) (lf 64327135158293) (lf 64327135158293)) (node (lf 7718199347) (lf 1099000918181838922) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182836931262867980292) (lf 954870333855924252) (lf 9002902918560800620594) (lf 10182836931262867980292)) (node (lf 12953526455) (lf 6862972507520915324956) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 122606687084582) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 1098955282677137420) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269911) (lf 138549404860468) (lf 8560235113882099269700) (lf 1269911)) (node (lf 516151) (lf 927836086473228332) (lf 516151) (lf 516151)) (node (lf 123709890961617) (lf 122609505796116) (lf 123709890961617) (lf 123709890961617)) (node (lf 2023663) (lf 945847186716147732) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 7305712384087305895972) (lf 1409359877)) (node (lf 33538124898317) (lf 1135023665269669972) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092566125297806) (lf 954865381221548084) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943819) (lf 1099000916571226162) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246853) (lf 3506557) (lf 8117396146029278461990) (lf 10537246853)) (node (lf 31339638579221) (lf 100065222246416) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206611) (lf 119860592590926) (lf 134705007206611) (lf 134705007206611)) (node (lf 112434676557187077582389332) (lf 1098997069152944216) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642887) (lf 878301994438541356) (lf 7305793459875714990136) (lf 14429642887)) (node (lf 138001394393243) (lf 8043618171436002656284) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555817045) (lf 1004410478170505224) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255135803) (lf 8560036924712169029644) (lf 8255135803) (lf 8255135803))) (node (node (lf 303139) (lf 1116999922186387510) (lf 8117540281008563880010) (lf 303139)) (node (lf 581699) (lf 102266124582956) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 1004406082002976804) (lf 1876163) (lf 1876163)) (node (lf 8657838145) (lf 882806686598234132) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764803079) (lf 3342667) (lf 7231970443788607258660) (lf 4764803079)) (node (lf 1433647) (lf 1135026965952036954) (lf 1433647) (lf 1433647)) (node (lf 15101206673) (lf 16912449588) (lf 15101206673) (lf 15101206673)) (node (lf 1876141) (lf 1004413780195098684) (lf 1876141) (lf 1876141))) (node (node (lf 11745222791) (lf 819744752043212816) (lf 8560235097389424853030) (lf 11745222791)) (node (lf 64325524299797) (lf 123154966773776) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426915254343) (lf 131956025983066) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135043461982748884) (lf 6789140484234552836104) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10537361547) (lf 1116999921515298860) (lf 7969876248729490063420) (lf 10537361547)) (node (lf 68723570860085) (lf 8043708243428550230044) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853149) (lf 860280996711710732) (lf 14832853149) (lf 14832853149)) (node (lf 14020102025499227422780) (lf 7748479264659274694668) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3691372583) (lf 1135014320964337722) (lf 8560280160873489334360) (lf 3691372583)) (node (lf 1630279) (lf 123156845821996) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1098983323445657636) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 972885277557686292) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9731907717) (lf 3539291) (lf 7969885242734605287460) (lf 9731907717)) (node (lf 7583686701) (lf 85771570872336) (lf 7583686701) (lf 7583686701)) (node (lf 133605092909203) (lf 105565330604086) (lf 133605092909203) (lf 133605092909203)) (node (lf 1974385) (lf 1004423676336767044) (lf 1974385) (lf 1974385))) (node (node (lf 936828446616682632) (lf 1080953530431176720) (lf 8560136020396645777450) (lf 936828446616682632)) (node (lf 7010591510958326464662) (lf 8855446040869469945872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 9150566961834990714964) (lf 1777753) (lf 1777753)) (node (lf 66528440393833) (lf 7969840191345168711688) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 51131384569869) (lf 107214597963828) (lf 8117540273311982485564) (lf 51131384569869)) (node (lf 139101174472891) (lf 9150593952646429409308) (lf 139101174472891) (lf 139101174472891)) (node (lf 778327) (lf 1004423672578670604) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 765702099425329172) (lf 1056887) (lf 1056887))) (node (node (lf 466981) (lf 14362001443) (lf 466981) (lf 466981)) (node (lf 12175328519691862294538) (lf 9298167914032467279916) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 6912794663) (lf 972882534013272102) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 990910671452045332) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138823) (lf 3277107) (lf 6789167521225479897124) (lf 1138823)) (node (lf 129204361715851) (lf 1008919579315667022) (lf 129204361715851) (lf 129204361715851)) (node (lf 1613965) (lf 136351119769646) (lf 1613965) (lf 1613965)) (node (lf 131957033582820) (lf 1004406082942500914) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9887652997286160605194) (lf 3375481) (lf 9003056033251550101540) (lf 9887652997286160605194)) (node (lf 92487031319405306755432466) (lf 7822203192758487072784) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327403610181) (lf 138551351017536) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662515) (lf 1044957723055947856) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371454885892) (lf 981891931620196380) (lf 9002947954557074407474) (lf 83418980840616371454885892)) (node (lf 136352328261814) (lf 837755296490618908) (lf 136352328261814) (lf 136352328261814)) (node (lf 67626072694859) (lf 105012487421960) (lf 67626072694859) (lf 67626072694859)) (node (lf 136904835801273) (lf 6789140486433576091660) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1237135) (lf 864791194952532022) (lf 8560280149878373056580) (lf 1237135)) (node (lf 1564855) (lf 1008900880973856812) (lf 1564855) (lf 1564855)) (node (lf 1153045214564942032) (lf 122610311200788) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1958079) (lf 891806189405683732) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 8117369123332002562084) (lf 4630618117)) (node (lf 33538124849165) (lf 1008923977362178134) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192783) (lf 954868679756480564) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974507) (lf 1004413779926663224) (lf 1974507) (lf 1974507))) (node (node (lf 3154255887) (lf 3408255) (lf 7305757421183091310630) (lf 3154255887)) (node (lf 64325524299827) (lf 7896044212248988041232) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704738771141) (lf 117661971955796) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104933028083) (lf 1099000919389798492) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14564139159) (lf 878307491996762156) (lf 7453376419664914595896) (lf 14564139159)) (node (lf 7010609527555859234970) (lf 8043645193033766928412) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398294557) (lf 936853734980976648) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598971) (lf 7674611223571009454092) (lf 16980598971) (lf 16980598971))) (node (node (lf 1351843) (lf 13087752250) (lf 9003056054142271029322) (lf 1351843)) (node (lf 1630403) (lf 9297996777246626889772) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 1004411579561197604) (lf 1892547) (lf 1892547)) (node (lf 17249050817) (lf 1044936275599491092) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9597689991) (lf 3162451) (lf 7969840206738331500580) (lf 9597689991)) (node (lf 96218744414351) (lf 1135030264486920288) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 963886874261880884) (lf 1728595) (lf 1728595)) (node (lf 7584211023) (lf 990896933999181884) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187857) (lf 878307490117713936) (lf 9002983976757023670310) (lf 1187857)) (node (lf 31339772796967) (lf 7896134284241535614992) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 136354475212896) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 8117306057544056471560) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 878304193596047406) (lf 7748524327043827548220) (lf 14698111123)) (node (lf 35738221977645) (lf 8855392004271011168284) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890928797) (lf 1004406080392364044) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067245757) (lf 7305793435686459179020) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1035923583015338118) (lf 954868685058244672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736550504384708614) (lf 8265069181109560524844) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443580645) (lf 860285396503117862) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 909835981346619412) (lf 3326217) (lf 3326217)))) (node (node (node (lf 5033271307) (lf 3408225) (lf 7969903257133114802212) (lf 5033271307)) (node (lf 4362461201) (lf 9297861653864642740240) (lf 4362461201) (lf 4362461201)) (node (lf 8929206032956583854226) (lf 131953610063926) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13577380161132323209296) (lf 1099000917779185732) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1204243) (lf 878296495806578716) (lf 7748461271151486107698) (lf 1204243)) (node (lf 9076653868811560468630) (lf 6420241642551826022428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 9150666041026793046100) (lf 66526963769429) (lf 66526963769429)) (node (lf 70926621024345) (lf 9002893888271801679880) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 121508719730843) (lf 1335348) (lf 9003002003250161090620) (lf 121508719730843)) (node (lf 106115557073053) (lf 6862972516317008347180) (lf 106115557073053) (lf 106115557073053)) (node (lf 1827031) (lf 105014366601236) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 882795691481792532) (lf 974959) (lf 974959))) (node (node (lf 7046897701) (lf 14631329882) (lf 7046897701) (lf 7046897701)) (node (lf 8634058124478159274122) (lf 864786790262145070) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638257831) (lf 1044957720237375526) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 1098999263142838292) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3522847) (lf 6936723459416915230756) (lf 155653)) (node (lf 7046897673) (lf 16644333688) (lf 7046897673) (lf 7046897673)) (node (lf 13624713357) (lf 102266258800686) (lf 13624713357) (lf 13624713357)) (node (lf 15503777959) (lf 1004406082405629994) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3539297) (lf 8560226089090658467876) (lf 13624254603)) (node (lf 925741) (lf 7084324422609508073488) (lf 925741) (lf 925741)) (node (lf 64327403610195) (lf 123157785346106) (lf 64327403610195) (lf 64327403610195)) (node (lf 17248952529) (lf 1044957722384859206) (lf 17248952529) (lf 17248952529))) (node (node (lf 12013723795) (lf 837759151358033948) (lf 7674692309255023198258) (lf 12013723795)) (node (lf 4362543159) (lf 94568469331996) (lf 4362543159) (lf 4362543159)) (node (lf 15101272279) (lf 9150593984532266614870) (lf 15101272279) (lf 15101272279)) (node (lf 113643749955257345633878072) (lf 738667307118788620) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 990895282651873420) (lf 117660831105076) (lf 7969903274725300846660) (lf 990895282651873420)) (node (lf 1135012671898730668) (lf 8855220876281263800364) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 70925010313297) (lf 122607492284436) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105583) (lf 972867685371379732) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335435) (lf 3408183) (lf 7748398213060121411620) (lf 1335435)) (node (lf 8633913991695749628042) (lf 963886879429279828) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535523139599) (lf 8855446057362144362542) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449960523) (lf 1004417078058942514) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731940491) (lf 3539321) (lf 9002812839971183280166) (lf 9731940491)) (node (lf 837769598262853778) (lf 9664102416) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045589) (lf 9150539929242110165056) (lf 64327672045589) (lf 64327672045589)) (node (lf 16309182643) (lf 1044957723190165586) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237139) (lf 1134996726765027356) (lf 8560280139982768406578) (lf 1237139)) (node (lf 94905178124558541550665754) (lf 981870486713958428) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855771) (lf 1004393985495842824) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302006923448) (lf 7748371178268217606156) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 999903581216882830) (lf 954870335600754742) (lf 8117513257211776352326) (lf 999903581216882830)) (node (lf 141300197728441) (lf 100067101294636) (lf 141300197728441) (lf 141300197728441)) (node (lf 942183) (lf 1004393987374891044) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 891810587452260372) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 7453313358275015016484) (lf 11074084997)) (node (lf 12684992683) (lf 1135024766928781398) (lf 12684992683) (lf 12684992683)) (node (lf 1513271052884099088) (lf 13825065012) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1974501) (lf 1004423675531460664) (lf 1974501) (lf 1974501))) (node (node (lf 5301985295) (lf 734172510832263184) (lf 8560136018197622521894) (lf 5301985295)) (node (lf 33538930286613) (lf 8855301925681393827856) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098997070630109380) (lf 138552693194836) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905641205973) (lf 801715503818244104) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 118759605059720) (lf 963877534184423468) (lf 9002956965054864048184) (lf 118759605059720)) (node (lf 1548349) (lf 117658213859356) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 1044940126038065160) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 6936777489418304241676) (lf 16846119099) (lf 16846119099))) (node (node (lf 3557138469) (lf 963877535123947578) (lf 9003056057440805912656) (lf 3557138469)) (node (lf 1459212463387459588) (lf 8855301941074556616748) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1990851) (lf 1004418176631062564) (lf 1990851) (lf 1990851)) (node (lf 17248952513) (lf 945859281344233492) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 7748515306650433257508) (lf 13355835527)) (node (lf 1071961176664260774) (lf 1135043456478969976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410953392339) (lf 981902372551442484) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194319) (lf 1004411581708681284) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436088337) (lf 954870333050617872) (lf 7748461266753439596586) (lf 5436088337)) (node (lf 101717107957927) (lf 9150539902853831098384) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415315) (lf 8043735292514105196622) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880279) (lf 8560036922513145774088) (lf 16577880279) (lf 16577880279))) (node (node (lf 1286173) (lf 927848737299611694) (lf 7748569363040101335100) (lf 1286173)) (node (lf 68723839311901) (lf 8855401011470265925660) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832803997) (lf 909832137485139980) (lf 14832803997) (lf 14832803997)) (node (lf 17249050813) (lf 8117504218126684389388) (lf 17249050813) (lf 17249050813))) (node (node (lf 2617548809) (lf 1080971125838446656) (lf 2617548809) (lf 2617548809)) (node (lf 8486466157489704943750) (lf 9150539918246993887276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876133) (lf 882810541465698342) (lf 1876133) (lf 1876133)) (node (lf 3293453) (lf 972891874627551252) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 7674593222366639472676) (lf 286739)) (node (lf 90068884532266470469812234) (lf 954876381639639118) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1712325) (lf 8855301942174068244526) (lf 1712325) (lf 1712325)) (node (lf 8121032807) (lf 1004418177033715754) (lf 8121032807) (lf 8121032807))) (node (node (lf 13624500363) (lf 3285391) (lf 8560235096289913225252) (lf 13624500363)) (node (lf 532497) (lf 8264916043329066860560) (lf 532497) (lf 532497)) (node (lf 51132995624981) (lf 8265105217603160948794) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679219) (lf 1004421477716131914) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161436819) (lf 13087506460) (lf 9002857882564526833714) (lf 14161436819)) (node (lf 66524816023605) (lf 8855211860285916020764) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711885013) (lf 122604673818632) (lf 16711885013) (lf 16711885013)) (node (lf 141303956283625) (lf 936825693675880460) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 221207) (lf 123158389325876) (lf 9002947964452679057476) (lf 221207)) (node (lf 1135012671898615964) (lf 837764092583641132) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 106390194929471084095537184) (lf 122608700391444) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056431) (lf 846767993437601812) (lf 2056431) (lf 2056431)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 6789203550022498926628) (lf 7158066364012550996100)) (node (lf 3020251149) (lf 1080980469741125716) (lf 3020251149) (lf 3020251149)) (node (lf 100949364644900102929432590) (lf 954863182198259764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056427) (lf 1004423675128807474) (lf 2056427) (lf 2056427))) (node (node (lf 95118293082253) (lf 3391869) (lf 7674674288259443916838) (lf 95118293082253)) (node (lf 8929061901273685835922) (lf 981863889644191760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311307530437) (lf 9150666030031676768320) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727597867061) (lf 1004423677678944344) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282159251) (lf 94568939159596) (lf 8117414170323392626744) (lf 12282159251)) (node (lf 138001394393267) (lf 100066027552796) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029609626) (lf 1004403881100640264) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 9002749775282748817420) (lf 8389615675) (lf 8389615675))) (node (node (lf 4362346513) (lf 1080963977066709046) (lf 9002947967751213940810) (lf 4362346513)) (node (lf 140750441922744) (lf 9150404810258172526636) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892581) (lf 860288694903832612) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 1044932977064558612) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 8117396144929766834212) (lf 13221798021)) (node (lf 11611185293) (lf 1080983770423492698) (lf 11611185293) (lf 11611185293)) (node (lf 14027448465) (lf 15033172020) (lf 14027448465) (lf 14027448465)) (node (lf 1974445) (lf 882810542942093372) (lf 1974445) (lf 1974445))) (node (node (lf 13892722831) (lf 878297594512916496) (lf 9002893904764476096550) (lf 13892722831)) (node (lf 64325255864341) (lf 116557896908816) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 136353804124246) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135043461982863572) (lf 6125057697579801018376) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 6107144219) (lf 1080958479508570156) (lf 7305793462074738245692) (lf 6107144219)) (node (lf 68723839311931) (lf 136349911810076) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766869) (lf 860277698176778252) (lf 139103053766869) (lf 139103053766869)) (node (lf 14020102025499227619420) (lf 7305757406889440149516) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 125355399856260) (lf 1080966176089964602) (lf 8560280157574954451026) (lf 125355399856260)) (node (lf 15369674949) (lf 116559775957036) (lf 15369674949) (lf 15369674949)) (node (lf 7852597349) (lf 1004423674189283364) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 1098981670956531732) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3359067) (lf 9002893903664964468772) (lf 1122313)) (node (lf 385069) (lf 702640710196887568) (lf 385069) (lf 385069)) (node (lf 120410819158163) (lf 1080987063388209204) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040911023) (lf 1004417079266902084) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697059465) (lf 981891930814890000) (lf 7674692304856976687146) (lf 114908697059465)) (node (lf 135802102669479) (lf 9150548910053085855760) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 9298140911126400680014) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 7969822176946659196936) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537050976269) (lf 1008913530592428078) (lf 7969939299124273365052) (lf 33537050976269)) (node (lf 68723570745373) (lf 9150566931048665137180) (lf 68723570745373) (lf 68723570745373)) (node (lf 1826911) (lf 1004418175020449804) (lf 1826911) (lf 1826911)) (node (lf 16980353213) (lf 8560262104693537964044) (lf 16980353213) (lf 16980353213))) (node (node (lf 860199) (lf 13826023502) (lf 860199) (lf 860199)) (node (lf 12175328519692063694914) (lf 8265123224305089069100) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1892455) (lf 1004417077253636134) (lf 1892455) (lf 1892455)) (node (lf 3227925) (lf 990907372917112852) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 8560036937906308562980) (lf 1204357)) (node (lf 102815948431499) (lf 981897979403911246) (lf 102815948431499) (lf 102815948431499)) (node (lf 1712269) (lf 119858445107246) (lf 1712269) (lf 1712269)) (node (lf 136905372803301) (lf 1044957720505810986) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 80999653353768227677749252) (lf 3277173) (lf 9002983975657512042532) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 783705503489703952) (lf 1466419) (lf 1466419)) (node (lf 51133264076869) (lf 123158187999296) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577896691) (lf 1004418179583852624) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981046450943836164) (lf 963859940924637212) (lf 7969903264829696196658) (lf 10182981046450943836164)) (node (lf 136902151184567) (lf 7084333436405832597532) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398278219) (lf 127558314950719) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641107641) (lf 6125057699778824273932) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1269903) (lf 138551552344116) (lf 9002956971651933814852) (lf 1269903)) (node (lf 516143) (lf 954857684640104492) (lf 516143) (lf 516143)) (node (lf 9445746397716005191888) (lf 122609640030228) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 2023647) (lf 972868784883023892) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 7674647265562168016932) (lf 4630585349)) (node (lf 4094009381) (lf 1135023667417153620) (lf 4094009381) (lf 4094009381)) (node (lf 8781650092566125265038) (lf 1080966172666970164) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943787) (lf 1004406083345154104) (lf 16040943787) (lf 16040943787))) (node (node (lf 11611119757) (lf 3539325) (lf 8560118003799113007142) (lf 11611119757)) (node (lf 64325255864371) (lf 7896026197850478526480) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470319301) (lf 123159127523406) (lf 134704470319301) (lf 134704470319301)) (node (lf 112434528969722038816768052) (lf 1099000919121363032) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429905047) (lf 837764099630121004) (lf 7748515317645549535288) (lf 14429905047)) (node (lf 102816351084699) (lf 8855274910680699322396) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057755) (lf 891817738707189768) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 6789167508031340363788) (lf 16980599027) (lf 16980599027))) (node (node (lf 319523) (lf 1135014320695902262) (lf 8560262138778398425162) (lf 319523)) (node (lf 614467) (lf 7822257251347178405932) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 882810541331480612) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 891813885987192852) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4764852231) (lf 3490127) (lf 7305757420083579682852) (lf 4764852231)) (node (lf 3154468903) (lf 1080987066810892384) (lf 3154468903) (lf 3154468903)) (node (lf 16174948497) (lf 954876376337989684) (lf 16174948497) (lf 16174948497)) (node (lf 2072749) (lf 1004418178241675324) (lf 2072749) (lf 2072749))) (node (node (lf 13892706439) (lf 837759150552727568) (lf 9002956955159259398182) (lf 13892706439)) (node (lf 64324987297813) (lf 131951059927056) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106488855) (lf 136354072559706) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 6936714436824497684488) (lf 2023543) (lf 2023543))) (node (node (lf 12550643867) (lf 1135001675037114412) (lf 8560172059089269456956) (lf 12550643867)) (node (lf 33539064438813) (lf 8265069172313467502620) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053766813) (lf 1004400582834143244) (lf 139103053766813) (lf 139103053766813)) (node (lf 14020088513050675216444) (lf 7969840193544191967244) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 100617059360903) (lf 12886237248) (lf 9003002018643323879512) (lf 100617059360903)) (node (lf 56630687948871) (lf 131952938975276) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564517) (lf 1099000915631702052) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 990899676335603732) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79174032212100) (lf 3277149) (lf 8117459195324550135844) (lf 79174032212100)) (node (lf 532527) (lf 7600761199080276983824) (lf 532527) (lf 532527)) (node (lf 8929206034056162730178) (lf 7822284278442500816950) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 62129856913489) (lf 1044942878508122180) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114358941237388) (lf 1080971122617221136) (lf 8117540263416377835562) (lf 114358941237388)) (node (lf 9076653869361651925158) (lf 9150666003643397701648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 9298140914424935563348) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926621122665) (lf 8117414143935113560072) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85837127663781805736280084) (lf 102265520603188) (lf 8560262131081817030716) (lf 85837127663781805736280084)) (node (lf 103916399599773) (lf 9298167905236374257692) (lf 103916399599773) (lf 103916399599773)) (node (lf 778319) (lf 1044940126306500620) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 801730896981164052) (lf 1007735) (lf 1007735))) (node (node (lf 303113) (lf 14362632278) (lf 303113) (lf 303113)) (node (lf 13893197963) (lf 9150666019036560490540) (lf 13893197963) (lf 13893197963)) (node (lf 16040927463) (lf 1004421475300212774) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 1044953867785797652) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3309875) (lf 6936741473815424745508) (lf 1204359)) (node (lf 6862972516324592599178) (lf 1080977171206242382) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1810573) (lf 138550143057966) (lf 1810573) (lf 1810573)) (node (lf 136355080093924) (lf 882810542271004722) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9887652997285959254020) (lf 3408249) (lf 6789167522324991524902) (lf 9887652997285959254020)) (node (lf 102816619585683) (lf 7895990169053459496976) (lf 102816619585683) (lf 102816619585683)) (node (lf 48933972254741) (lf 8855365002464456196160) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880275) (lf 1098992666072973375) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981059645553156100) (lf 1008913529384468508) (lf 7969939293626715226162) (lf 10182981059645553156100)) (node (lf 1531963) (lf 864776894657495068) (lf 1531963) (lf 1531963)) (node (lf 104575551798932480008470554) (lf 122604673466376) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445854497302812360920) (lf 6936714439023520940044) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1564823) (lf 12215148598) (lf 9003002007648207601732) (lf 1564823)) (node (lf 1564847) (lf 1080958476085526572) (lf 1564847) (lf 1564847)) (node (lf 1153045214564909264) (lf 127556167467028) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 1827007) (lf 945849385739436052) (lf 1827007) (lf 1827007)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 8560090981101837107236) (lf 2483200005)) (node (lf 103915460059301) (lf 1080981569252753494) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412305) (lf 981890277923356724) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175161517) (lf 1004417078461595704) (lf 16175161517) (lf 16175161517))) (node (node (lf 5301739535) (lf 3441023) (lf 7453331373773036159014) (lf 5301739535)) (node (lf 29140480991253) (lf 8855274904083629555728) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206597) (lf 119860995244116) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641320661) (lf 1099005867393450088) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14564139145) (lf 11544059948) (lf 7748542339243313807416) (lf 14564139145)) (node (lf 9224227824150620029098) (lf 8855301932278463594524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605853) (lf 1004417075240370184) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 7748398199865981878284) (lf 16846315739) (lf 16846315739))) (node (node (lf 1368227) (lf 927843788759089210) (lf 9002956978249003581520) (lf 1368227)) (node (lf 1663171) (lf 105564659515436) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 909832139095752740) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 1098979471933243412) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10134560903) (lf 3227987) (lf 8117414159328276348964) (lf 10134560903)) (node (lf 131403384971431) (lf 1117024659922944112) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033618231379) (lf 981901273039798324) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584210991) (lf 1004423675799896124) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140957193) (lf 10939924496) (lf 8560280133385698639910) (lf 1140957193)) (node (lf 65424633258023) (lf 8855364976076177129488) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151174) (lf 138553498501216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130803) (lf 8560027915313891016712) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627467) (lf 864786796906020910) (lf 8560181066288524214332) (lf 12550627467)) (node (lf 35738221977629) (lf 9150539909450900865052) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980386013) (lf 882810539720867852) (lf 16980386013) (lf 16980386013)) (node (lf 16980598973) (lf 7674728317161321299980) (lf 16980598973) (lf 16980598973))) (node (node (lf 1035927981061849222) (lf 954870336271843392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575865442498) (lf 8855364991469339918380) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638241477) (lf 1004400584578973734) (lf 15638241477) (lf 15638241477)) (node (lf 3178765) (lf 1098987168514752532) (lf 3178765) (lf 3178765)))) (node (node (node (lf 5033517067) (lf 3440993) (lf 9002920925262728740900) (lf 5033517067)) (node (lf 7583834159) (lf 6420241635954756255760) (lf 7583834159) (lf 7583834159)) (node (lf 8929206034056095482002) (lf 136351656640566) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194345) (lf 1004417079401119814) (lf 16175194345) (lf 16175194345))) (node (node (lf 3422724115) (lf 89620667072540) (lf 7969822200036403380274) (lf 3422724115)) (node (lf 1515577) (lf 774704901304713244) (lf 1515577) (lf 1515577)) (node (lf 1549304248486510676) (lf 8265123247394833252438) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 113643749955258445950943320) (lf 8560226073697495678984) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 121508719730829) (lf 1597492) (lf 9003056046445689634876) (lf 121508719730829)) (node (lf 139101174472877) (lf 7084333445201925619756) (lf 139101174472877) (lf 139101174472877)) (node (lf 1827023) (lf 122606552645652) (lf 1827023) (lf 1827023)) (node (lf 909375) (lf 891802890870751252) (lf 909375) (lf 909375))) (node (node (lf 7046733833) (lf 15033720928) (lf 7046733833) (lf 7046733833)) (node (lf 14027415749) (lf 11677368366) (lf 14027415749) (lf 14027415749)) (node (lf 16040911047) (lf 1098983323579875366) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 1099005860212703252) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 7231871364596804927524) (lf 90119)) (node (lf 1400875) (lf 16644595832) (lf 1400875) (lf 1400875)) (node (lf 1810635) (lf 105564793733166) (lf 1810635) (lf 1810635)) (node (lf 9076870068535266164902) (lf 882810541734133802) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 3162467) (lf 9002947946860493013028) (lf 11476787339)) (node (lf 4362444817) (lf 94567664025616) (lf 4362444817) (lf 4362444817)) (node (lf 48933972369429) (lf 131953878499386) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153054011731804368) (lf 1099000917913403462) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14161207443) (lf 878304192388087836) (lf 7969840214434912895026) (lf 14161207443)) (node (lf 66524816023607) (lf 7822194192156302082076) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885015) (lf 9298167937122211463254) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554793) (lf 765688905285664780) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 120958896808076) (lf 119857706909748) (lf 8117477227315245695044) (lf 120958896808076)) (node (lf 1135012671898730652) (lf 9150368781461153497132) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 70925010313249) (lf 122607894986772) (lf 70925010313249) (lf 70925010313249)) (node (lf 2105567) (lf 990882084149297172) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597579) (lf 3424567) (lf 7969759141945038684196) (lf 1597579)) (node (lf 1417261) (lf 963886881576763476) (lf 1417261) (lf 1417261)) (node (lf 61028331806791) (lf 9150666020136072118318) (lf 61028331806791) (lf 61028331806791)) (node (lf 8255266891) (lf 1004418177570586674) (lf 8255266891) (lf 8255266891))) (node (node (lf 10537246859) (lf 3187075) (lf 6936804525309719674918) (lf 10537246859)) (node (lf 1089973376620322978) (lf 927820693310439440) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135043605) (lf 8265105220901695832128) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 1098993765584617535) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237127) (lf 1135014318951071772) (lf 9003001997752602951730) (lf 1237127)) (node (lf 94905178124558541550600218) (lf 1008892084880834588) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675210) (lf 860280996443275272) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854496202495295672) (lf 7969732107153134878732) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 2214830097) (lf 963877534855512118) (lf 9002956972751445442630) (lf 2214830097)) (node (lf 106115624304824) (lf 7822239236948668891180) (lf 106115624304824) (lf 106115624304824)) (node (lf 942187) (lf 860280998322323492) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 936846584397053972) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 7674674287159932289060) (lf 13221568645)) (node (lf 11611234445) (lf 1008926174237950042) (lf 11611234445) (lf 11611234445)) (node (lf 1513271053890756624) (lf 14227767348) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175112365) (lf 1044940129259290680) (lf 16175112365) (lf 16175112365))) (node (node (lf 9731956875) (lf 878287698908119056) (lf 9002857875967457067046) (lf 9731956875)) (node (lf 64325524332597) (lf 9150449830861283524624) (lf 64325524332597) (lf 64325524332597)) (node (lf 1098999269653364932) (lf 119861129461846) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664461525) (lf 882780298318872584) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14497022088) (lf 981891932693938220) (lf 8560262128882793775160) (lf 14497022088)) (node (lf 35738222026805) (lf 119857237147676) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839366271999406669852) (lf 1044957718224109576) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9298289549712696230074) (lf 7305739392490930634764) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88255274414894044026257412) (lf 981886984287633466) (lf 8117540285406610391122) (lf 88255274414894044026257412)) (node (lf 1459221259480481796) (lf 9150449846254446313516) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1990819) (lf 972882533879054372) (lf 1990819) (lf 1990819)) (node (lf 17248821441) (lf 972880879511109652) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 7969876235535350530084) (lf 11208417415)) (node (lf 1071961176664260750) (lf 1135043458626453624) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605092925651) (lf 1008923970718318644) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175194287) (lf 909834889686761540) (lf 16175194287) (lf 16175194287))) (node (node (lf 82209907356971112272592904) (lf 963859940119330832) (lf 7969822195638356869162) (lf 82209907356971112272592904)) (node (lf 101717107957911) (lf 9298113855443775946768) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 9298113889528636407886) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880247) (lf 9002758780282980319240) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237069845) (lf 954870335063883822) (lf 8117504244514963456060) (lf 51129237069845)) (node (lf 33538661785629) (lf 9298122869240100470812) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103053717661) (lf 1004413776973873164) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980549853) (lf 9002947933666353479692) (lf 16980549853) (lf 16980549853))) (node (node (lf 7046750245) (lf 1116998271643877440) (lf 7046750245) (lf 7046750245)) (node (lf 1663051) (lf 9298113870836938735660) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 1004410480183771174) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 990906273405468692) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 7748380198661611896868) (lf 77978150488493595035746308)) (node (lf 102816082665643) (lf 954876383787122766) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027366541) (lf 113261375242286) (lf 14027366541) (lf 14027366541)) (node (lf 8121098345) (lf 972882534281707562) (lf 8121098345) (lf 8121098345))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 9002956954059747770404) (lf 7453250302387237781643)) (node (lf 925761) (lf 8855211853688846254096) (lf 925761) (lf 925761)) (node (lf 64327135158341) (lf 113262583201856) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896979) (lf 1004423676739420234) (lf 7986896979) (lf 7986896979))) (node (node (lf 945853788618670227) (lf 927848736091652124) (lf 7969876243231931924530) (lf 945853788618670227)) (node (lf 8120639541) (lf 9297933718055750565916) (lf 8120639541) (lf 8120639541)) (node (lf 16711950553) (lf 14965792788) (lf 16711950553) (lf 16711950553)) (node (lf 141303956283577) (lf 945832893064839180) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 188431) (lf 131952334995508) (lf 7969939303522319876164) (lf 188431)) (node (lf 532543) (lf 864785690750517292) (lf 532543) (lf 532543)) (node (lf 106390194929471084095471648) (lf 122608834625556) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056415) (lf 882796790993436692) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1089541) (lf 3440955) (lf 6936777502612443775012) (lf 1089541)) (node (lf 33538124898341) (lf 1080980471888609364) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092566125297862) (lf 864793387331960884) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1925323) (lf 1044940128856637490) (lf 1925323) (lf 1925323))) (node (node (lf 10537279629) (lf 3416479) (lf 7748461264554416341030) (lf 10537279629)) (node (lf 33538930286643) (lf 1008885487811067920) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704738771155) (lf 116562057658446) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528305913909) (lf 1044957723592818776) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429642899) (lf 107213926858796) (lf 8560136028093227171896) (lf 14429642899)) (node (lf 103916399583387) (lf 7084387479601361141788) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956382669815962) (lf 1004406080123928584) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332443) (lf 6789149493632830849036) (lf 8255332443) (lf 8255332443))) (node (node (lf 6509830161) (lf 1080971125167358006) (lf 8117513259410799607882) (lf 6509830161)) (node (lf 1597507) (lf 9297978762848117375020) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 1004403882979688484) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 1098976173398310932) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1105927) (lf 3244363) (lf 8560118002699601379364) (lf 1105927)) (node (lf 12684992653) (lf 1117012567442522202) (lf 12684992653) (lf 12684992653)) (node (lf 132505178595473) (lf 16107044916) (lf 132505178595473) (lf 132505178595473)) (node (lf 2072805) (lf 1004410481660166204) (lf 2072805) (lf 2072805))) (node (node (lf 11745222795) (lf 89619861766160) (lf 8117504232420335550502) (lf 11745222795)) (node (lf 33538661720085) (lf 117657408552976) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426915254355) (lf 138552827412566) (lf 65426915254355) (lf 65426915254355)) (node (lf 1117027414004498644) (lf 6272631650169745866760) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 6107389979) (lf 1080971124496269356) (lf 7674728343549600366652) (lf 6107389979)) (node (lf 33539064504365) (lf 138548935098396) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733455517) (lf 1004392886252634124) (lf 121510733455517) (lf 121510733455517)) (node (lf 14020102025499227619388) (lf 7453331359479384997900) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1026915284114751620) (lf 1080971125435793466) (lf 9003002015344788996178) (lf 1026915284114751620)) (node (lf 14295801989) (lf 117659287601196) (lf 14295801989) (lf 14295801989)) (node (lf 7047258181) (lf 1044940127917113380) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 891820483057057812) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188959098322862084) (lf 3391835) (lf 7453376408669798318116) (lf 1188959098322862084)) (node (lf 4362461229) (lf 6715317483540607893520) (lf 4362461229) (lf 4362461229)) (node (lf 133604958691475) (lf 1135030259721961524) (lf 133604958691475) (lf 133604958691475)) (node (lf 16040714415) (lf 1004418178778546244) (lf 16040714415) (lf 16040714415))) (node (node (lf 114908697043081) (lf 1008895936393117712) (lf 7969840210036866383914) (lf 114908697043081)) (node (lf 135802102669463) (lf 9150566924451595370512) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 8265123246295321624660) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9150697582724241866934) (lf 8560117987306438590472) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51129237020685) (lf 1080971124630487086) (lf 8560235109484052758588) (lf 51129237020685)) (node (lf 106115557187757) (lf 9298140883638609985564) (lf 106115557187757) (lf 106115557187757)) (node (lf 794719) (lf 972882532268441612) (lf 794719) (lf 794719)) (node (lf 9445872513900345000124) (lf 8560280119092047478796) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7046897703) (lf 14228414548) (lf 7046897703) (lf 7046897703)) (node (lf 12175256455500754599946) (lf 9298140892434703007788) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7047274567) (lf 945860936248999974) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 1044950569250865172) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 9002758795676143108132) (lf 1335429)) (node (lf 129205167038635) (lf 981897981551394894) (lf 129205167038635) (lf 129205167038635)) (node (lf 1810629) (lf 123156980039726) (lf 1810629) (lf 1810629)) (node (lf 1117024664621465828) (lf 1099000916034355242) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9887580933094851559428) (lf 3309941) (lf 8560280132286187012132) (lf 9887580933094851559428)) (node (lf 32439284441139) (lf 7084333429808762830864) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672078421) (lf 131954281152576) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846332147) (lf 1004421478118785104) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981059645553156114) (lf 963877533110681628) (lf 9002920932959310135346) (lf 10182981059645553156114)) (node (lf 16711622839) (lf 95667980976156) (lf 16711622839) (lf 16711622839)) (node (lf 67626206978123) (lf 860264503768612872) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956185305) (lf 6272631652368769122316) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1564827) (lf 837769597188259894) (lf 8117540277710028996676) (lf 1564827)) (node (lf 1581247) (lf 963864884029063212) (lf 1581247) (lf 1581247)) (node (lf 1013431976714764496) (lf 118760074313748) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2023615) (lf 1044926379994693652) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 7748434241857140441124) (lf 1409392645)) (node (lf 3020201997) (lf 981902377450422358) (lf 3020201997) (lf 3020201997)) (node (lf 8781650092016033906830) (lf 1135009369000722484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250155) (lf 1004410481391730744) (lf 16846250155) (lf 16846250155))) (node (node (lf 6346382602072256233604) (lf 3359103) (lf 9002839861568947552294) (lf 6346382602072256233604)) (node (lf 33538661834789) (lf 102264245534736) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510599237829) (lf 131955220676686) (lf 121510599237829) (lf 121510599237829)) (node (lf 112434676543674628493180980) (lf 1044957723861254236) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12416376969) (lf 878304193461829676) (lf 7969876246530466807864) (lf 12416376969)) (node (lf 138001260109979) (lf 9297996768450533867548) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555816989) (lf 1004411577682149384) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 6936741460621285212172) (lf 16980599019) (lf 16980599019))) (node (node (lf 352291) (lf 864793393975787578) (lf 9002983996548232970314) (lf 352291)) (node (lf 680003) (lf 8264979109117012951084) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 1004410480049553444) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 945857082320945172) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4764917767) (lf 3211601) (lf 7453331372673524531236) (lf 4764917767)) (node (lf 61026049810471) (lf 1080987068958376032) (lf 61026049810471) (lf 61026049810471)) (node (lf 132506252353681) (lf 1008919572671742004) (lf 132506252353681) (lf 132506252353681)) (node (lf 1135039063198040236) (lf 972882535489667132) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 13892968591) (lf 878304191582781456) (lf 8117540261217354580006) (lf 13892968591)) (node (lf 93091568025198314593337364) (lf 136349106503696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003847) (lf 138553095848026) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147479) (lf 7674584199774221926408) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698127515) (lf 1135014320024813612) (lf 9002893916859104002108) (lf 14698127515)) (node (lf 68723570860077) (lf 8043735265026314502172) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101305045) (lf 1004403881369075724) (lf 15101305045) (lf 15101305045)) (node (lf 14020102025498824769596) (lf 8560136003903971360780) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 819750800901554310) (lf 13087801408) (lf 9003056061838852423768) (lf 819750800901554310)) (node (lf 47834057990151) (lf 136350985551916) (lf 47834057990151) (lf 47834057990151)) (node (lf 6778560549) (lf 860280998456541222) (lf 6778560549) (lf 6778560549)) (node (lf 3211529) (lf 1044942872669356052) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138699) (lf 3318163) (lf 9002902910864219226148) (lf 1138699)) (node (lf 385041) (lf 8855139796094808195088) (lf 385041) (lf 385041)) (node (lf 8043744303020015894674) (lf 9150449851752004452406) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584211049) (lf 1044957722250641476) (lf 7584211049) (lf 7584211049))) (node (node (lf 114358941237384) (lf 1134996725959720976) (lf 6936804531906789441586) (lf 114358941237384)) (node (lf 9076653869361651925142) (lf 9298239956233342550032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 9150593983432754987092) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306077785) (lf 8560136001704948105224) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736280076) (lf 107214866432052) (lf 9002983988851651575868) (lf 85837127663781805736280076)) (node (lf 139100906021037) (lf 783720896652492844) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843423) (lf 1044957718492545036) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 828752495148040212) (lf 1007727) (lf 1007727))) (node (node (lf 860197) (lf 14362894422) (lf 860197) (lf 860197)) (node (lf 15772377291) (lf 819750793317351470) (lf 15772377291) (lf 15772377291)) (node (lf 16577798375) (lf 1004423674323501094) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 1098997064119549972) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 7305676355290286866468) (lf 1335431)) (node (lf 8633913991695816810658) (lf 1080977173353726030) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 990906280788394124) (lf 8855364992568851546158) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 136355549880550) (lf 1004410480989077554) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 9887652997286160605188) (lf 3424633) (lf 6936741474914936373286) (lf 9887652997286160605188)) (node (lf 133603213631667) (lf 8855220860888101011472) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610133) (lf 8043735284817523802176) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880243) (lf 1099000918584492112) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 1080953531236483100) (lf 8117540267814424346674) (lf 1237015)) (node (lf 33539064487979) (lf 10469408796) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357961242) (lf 860277697908342792) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812360888) (lf 7305649320498383061004) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1826967) (lf 13087719478) (lf 9003056050843736145988) (lf 1826967)) (node (lf 1581121) (lf 1135001672419278892) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 127558314950676) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 972870983906312212) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 9002812838871671652388) (lf 4630683653)) (node (lf 95119232770189) (lf 1080981571400237142) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434513) (lf 1008911876090232884) (lf 62127843434513) (lf 62127843434513)) (node (lf 2072811) (lf 1004418177973239864) (lf 2072811) (lf 2072811))) (node (node (lf 3154239499) (lf 3506559) (lf 7674692302657953431590) (lf 3154239499)) (node (lf 64324987412517) (lf 105562780467216) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 123159530176596) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576213) (lf 6051162634893771505672) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12349259912) (lf 13087637548) (lf 7969903268128231079992) (lf 12349259912)) (node (lf 9224227824150620029082) (lf 9298023790048298139676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057749) (lf 1004418174752014344) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315707) (lf 7969759128750899150860) (lf 16846315707) (lf 16846315707))) (node (node (lf 1400995) (lf 927848738104918074) (lf 8560262142076933308496) (lf 1400995)) (node (lf 1728707) (lf 7822284272944942678060) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1004413778584485924) (lf 1990891) (lf 1990891)) (node (lf 17249018081) (lf 882808885621522452) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11208302727) (lf 3277139) (lf 8560136017098110894116) (lf 11208302727)) (node (lf 131403384971407) (lf 1117024662070427760) (lf 131403384971407) (lf 131403384971407)) (node (lf 102157552558725185994768402) (lf 1008922871206674484) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7449731119) (lf 1044957721713770556) (lf 7449731119) (lf 7449731119))) (node (node (lf 44531361882121) (lf 13087408144) (lf 9003001991155533185062) (lf 44531361882121)) (node (lf 93696104730989123407855654) (lf 8043735258429244735504) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 136355548954736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 9002749773083725561864) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111115) (lf 878307492130979886) (lf 7748542341442337062972) (lf 14698111115)) (node (lf 68723839311925) (lf 9298113862040845713436) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101304989) (lf 1004410478438940684) (lf 15101304989) (lf 15101304989)) (node (lf 139105067049149) (lf 7748515293456293724172) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8486322024707295297670) (lf 981890282822516800) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 963883583311200390) (lf 7896161321232462676012) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638241445) (lf 860288695038050342) (lf 15638241445) (lf 15638241445)) (node (lf 3195149) (lf 945866977925742612) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597722763) (lf 3473761) (lf 7748569349845961801764) (lf 9597722763)) (node (lf 7583686673) (lf 774698304234946576) (lf 7583686673) (lf 7583686673)) (node (lf 1744981) (lf 8265105215404137693238) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 1004418178912763974) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5570207763) (lf 107212853116956) (lf 8117396152626348228658) (lf 5570207763)) (node (lf 35737953558581) (lf 6715389547731715719196) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549304248956297300) (lf 8855419057754612645974) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 113643749955258445950812216) (lf 9002956938666584981512) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103364630364300) (lf 113262784528436) (lf 7969885260326791331908) (lf 103364630364300)) (node (lf 139101174472861) (lf 95669054717996) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332555800657) (lf 105014500835348) (lf 53332555800657) (lf 53332555800657)) (node (lf 115457138689183988937637950) (lf 909817289648668692) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 466953) (lf 15033983072) (lf 466953) (lf 466953)) (node (lf 1712331) (lf 954858784151732270) (lf 1712331) (lf 1712331)) (node (lf 16040911015) (lf 1099000915765919782) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 6272640672762163413028) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p32098 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13aa1d4c397075116662bb85988a5f15e4297452b8af214aa294c5790a5114b62bc852c8b2f15dc2cb45958aee16522cdc5770b354bbe1dd92f6a57b0c5c97752bb8bca4af2958c3bf25614a760df929c8b93172495d528583764a1290cc57b243148c60e09230a44f0e6c9135203837a480a989c6670d0d4c4607b930f80c6076a133c1d703ba17fc13347ff8ffe0642986c03f07914c2e93b83c8a61303fc96247f190ee1fc408c53078bb61864982c5b90d954c0e09590d50281219e4418866904f22844135301a3fe0a6297fc1d703b200442d681cca5fb1ad41e492fb908a225a866c0fd25893e3e7c790cca5f34a0444b42618f3e09840d252f780d618141f252f581a6033c01643c987620f22979c0190b6647ba978c5bb0042076a977c39b0dc604a417b50c98ade1ecc2c64ac585060a145624f939f26121424f849b1fa13e4e7c98493091e3f4a7c9cfeb094e463a23cc3bf08f13e3e7c78f93094e43227c7c493091e3e3a976c39d0196482a975c1bb008a4acc2d691eea5d3124c8c85193894e124c8c952e782be031c0d252e58f5a15cc96e845d10da21bc45c88af10f2218c937818b09bd4b8e2ec861ca5c31eb427d854125a24b7e0d5888502ea1fee41e87faa5bb053c399845d0a3d422e39d833ca0d3422c8328f7b091a41a22c8c56f0b210f4602383d0a5b715ec2bb8510a5b317ec30e52d78cc619842e552d5873604a417952d390fa227e450889ea5a315bc0d585410b194b3e0568186a59b17ec30c52cb8bd649d2964cfd92332121c8ca52c79ff6467424891cea58b0ec401f811924ee0f2223cc6a508f14b0e1df83b9098943562bd91e725661ba427750cd9f32435424890cca583368475484911cf54afe7e691710922455a23cc10d08f14af6024824d23dd4aee2dd802103b90cfe1cc833ea573064c09f48159066205295bc19f027d4ad695792b380be0772958c5790af611d2957c6030bfe1e7a14cc1b905314ab639d833ea117422c7c184891f0d422e251849121154aae3dd83a8a5530efc23c52a782520be28c6c3bb0bf20f828c1d183231210848c652a5837a17ec0ec52a386f215a494f434187320d02950c3990e760d0294fc15503094a7631c808d04454a6e3d186ad0ea14a6605680f484d30e7413443a7872e0e9a0e7c1bb0bd2073a94bc265252b19b433485caa527133427e43c587620f121d6c7c707594a462e783c8a51f1e2c3c08724a51b04ac276528b83260502944c1b700fa083293fc1bb049249fa943c6cd0d321302422c87710894a162f5804d03994a0e2f486caa42703fc01e82d50926486c9098118a50321dc3f841c98092072293fc049039d49f62f087690d9549ee3b584b90d9949e61d8816f079648b493bc8470fe720cc3f95275809a47ba939c5b70b721d1a8f3c60523cd49c60888174a4df13ec2c6526d872e1f1c1d4526b8f8e114c2cd52698f8e0eaa933c0cb01e949961bf92638f760eaa930c7a90745497e2b787b10882163a403d1f5100d497640c87eaa4b71cd43da879ea4b30eec2be857b07c9495e3e3859ca4ab1c2c38c879ea4a701f41054819914e2062928c279051e2a5a927c10d08f90b861c982e08faf00d41e3806f0fae2102926c5df23dd492e01a83c6a4930b948f342a1805a04c415082f6a48f01248f748179172205a922c1a101e5490e43d8737915e1fda39ac7370e6a172a920c0cb01ed076e0de81daa3cf06f48f3523f872e1f0418a83aca47b0e5c1d6523b8bb61c4c30c44338afa035c219446b8e7a11ac2955239907222064418880a46f1ccc0a78324a46b15dc2ad8598a4671b0c3b752318d4a0434154522f819603c2916c2c1094e03f408d522b8be601641ed5229811216f42dd85b7044a48960ac802c8faf22a43eb522381de01d23f7c7ef24491c9e39d879e8e471c9c3c187228fdf17940fb904a8fa7210c3e987ef022920469118810a44f1bb409a82f6a44b17648a3484d909a488e453883e8797174c01f84a707954886340867d0f3d487e35187450555487624980ff0235486e2ea82d5038d4866376813509d9485e0d581910b1a1ff445c8878a42b046c909c80b242322343f7520f909a229c3ee520d8e0e1c343cf520b8cce09a2904c703104622e444d52078e7214aa902c5df039516762bb859c8e2f1c2438b879ea40717ec175806703b948060dd81c8a3ff20644538892886719bc21951fd873a099a8fdc57d0cde10da8fcc57d086547de4498849914e21323e6c7cd109147d64538810a3e704ac0d2485f8fa6217a445c5ef07b11f3e3e7888a90371f4c40d48518bb617748364263873a098a3eac7d510a147c61dc83d0a3df06ec0e74133825e04cc0164131826204b401651ed824e049401643ab872e0eaa8f5c73902ae14aa8f4c5d90d0d479e03581dca3cb0dc41d546d3905622e445546cd8da616c43664c7786160c3c1808c76a3c706f412d821ca207173437c86b291b706540c242af855e236c8f1495f9e8a3c7415f8f5891b7236c83082b122190abe88182c7055e0b0c81f48f58f121e040aa833e91b70ad4165902e919b23344f288db04fe257a466c8cd12de09ec47a51e3a3c6440e88182bb05a240b2881d051056e440a8f1d04121ee0afc89848cd84fa0a4c46651e18f121e1c8efc06300ce06928eec3b1093a0f128edc1b10745) (ReplayFast.packedGroup 6 0x15940c98127024a06049bb80a6a7971b6c17053c990f2163a9e3c15b03494f163e3859aa7871fe441853c18f8e155c2cd536582961cb49b28176a64b155c99253bf8b9e0f1a3fbc5430fed4ef610891fca777065429653b98c0a01ac1f1538b86de4e2a993c0d7264d4ede04c87e7108d4e561cc9394a76b45dc7e384a722a54ece973858ca763065407b53af90660534395819109a2147a9d6c12902854eae06380f4a75321bc43d53a7862649b29d2d37307914d4e3dc9352a74701cc016881b82a205fa007c81b001d0c9e0a58326a74305440a9802ca73f05640d2432786b20c9a9cec07100594e6e0ab8184a733055495053978dca1e7a9cac73f067e1a7e34f879ea7271f141d55391907222042c852f786b24bda9c7c79304d54e362a187a70b1d4e2e1d5820f0f021e141a0819526d10c9e3968326a7131f0c2cd53878c62087a9c2c2371e7547ce2bd91f2a7071f0c96e53818f8a1a1a9bfc75326fb225441b537b84120c9a9bcc7810f0a14b4295929d08da4bd48fe53778166060299ac7b90aba4cd29bac26304d219a41115373901e211a9b8c19b027d4d5e3db9356a6df04c417c46478e8a14ba054c6470b95028e05480a300594bde39685430f4e4bda9b6c12905ed0a8e39f815905460d0a073c0bd01cd4dae0659369841e47f29b3c86d0fe94d963a993638ff622d29b0c14f0e660c9a9afc19b02814d7602f81daa6b7199406680f5081247e29acd2f70b1d4d5e2289350a6ab17ec0ed53538ac2166a9a8c55d0b354c6e33280cd0d0e47a498d8434a69f17940e5534d82ae14b2290c72b0a414d2e3b484c8a69304f491e534782c21d1429653458f2613ba9a1c0b101e94d0606591fca67f01140e65243a48605da99ec0cb26514cee91c858ea673176c30e52fba5f61ae299bc7cb107d4cd6229859aa66701149645331a54e01d2997c14d0e56117428f532d8b62152423a532b8196083c994c66723f94c9e33791fca64b142c2cc5323808a4c862f281cca63f17ec959531d8bba4c6e2fc861ca6331cb43a9531788a6167298ac36f05554c0e44a88b6a5ef1d4c973c89510f50eb61cb83aca5cb02bc0c052dd8abe166a964c5df03994ad64028878a54f016c02e81a4a52f176430c52918322222293cc665086949be2e992fc8b5722342d540a7814e00b2935c045240149863338264a4a720ac192524b821a1a941554261873a0982150c39b0541485e2b7921684cf06f41335233837a4c0a916c6d725c9486e1cd92a6a4270e7494b51dd837a4ad23ebc3b10fad43560de90d4a3b73e4c9644ac58f5a49ba460c281158922fe2bc92e6917b15c496e48bb806a4a4245cc57724d522be1c79260915b06cc90948a98762492a453c03f24f12286314925291170ecc4454899807a486a448c03f2459220e021922290ef1ed4919420d836e0832105c1b70415163e2b7858e87b70ecc1ed42e387260b8a1f8c3b507e10b7e1c982de84b30e5412c41c78366071a14dc1b9053521c61c791da87470e3c1d143c787620f1a41ec03f23b90f0e1d883c288c30edc23043d987660f6222fc3b708bd14762b8851c8a4315c42904801907a200241dc83d107520a641e88288323220c0c84861910621823fcc8830ff1215644188549067220c43847e991061fa2407c833101d1f9e41987e68fb720cc3ed485990ee21623f2c8770fc9223e448888e9043228441048659142219244ac8af115921be457886e905b22bc416481f915e207a402c8b910091f4645c87d090db22e4436482b917220aa411c8b910452236446889490eb223443a486b911a21aa427c899109d1f8644c87e090af22a442b4803914e200a3e5c8a70f95216e453885a8eff23043bf48b791761dfa444c8bf0efd221e45e877e900b22dc3bf45ab911216aa401c8870b5506464018190900320140c847fd900206423e8c7fd0321003e3e8800e8f971f2c00747f7835615bc2c7887b115e1fdc0a58175115a1cb43a88879117220ac160832486470e44191432587220c92193c391064d147e2b8851e89bb15cc26e44df8ae6137a270c57309c110b62ba842c87df0ed41f743f3876a0fca1f6c3b507d9118e1db84628b1b15bc2c645898ade16222c5c56f0b1543260d890c8a1170e6484543d187720f42903c579240d4aae1cb92aaa56706f4959528d8af64a32956c39925594a8e05792a2a493181492441c98376072292fc1af24bd4a263149288a49f1a9492743cb87620f2a90fc1c1243d48de1c89236a40b06ec902522b876648aa235c57908d5482e1ce920aa3d715548f548518bbe2142132c39d04c909ae1ce826a839b06ec0e641cb8376072a21bc57d086d08760df821c844306fc110421f837e087a293c5790a4d0fee1de83fa886315f4218442f8afa10ba21ac57d08690bd61cd82f485f30e6c17c42fb87360bea23ac3bf08e90d0e1cc8342867b0e6419e433b87320cea0eec1bd03b907660de81d883bf06f40ef4223837e088a8f1c08723c50a960e082a485530704154447d877e11f223bc3bf08ed075e0de81d687c70eec1f144f18af613c2277c57b09dd13b62bd84ec85e70e6c17942f787360bda8f2c39923c90ab60e082ac854f070415342ab83820aaa112c1bf04490f961dd83e487c30eec1f043dd87760f721efc3bb07bd11ee1df847a89d315ec27444eb8af6)) (q (ReplayFast.packedGroup 6 0x105469c8d3b00fa18a421083f09a8b1fc4a3e92fe9a371fc4a20947f1a8a345e0fa92fe80631fc4a208d1b1cc6345c01a80311ab9345e698803b1a2d398e3f8944128fe51a43cd8789081a100c92286871cc6351456e8d169cc751fc3f894690062521a68dc41b0fe251047318035007e346a731c7f128fe51a43cd81a10f12398c73a8409082a10dc7338e6b08421a1c33c8cb6a9131f7442483f0a90f35a40718d7495bb06843cd84351a6a34ec69c867901c2108456e54838d0e03d433c80e115b94bfe3f8944125fe520aa42c27f0526301a97fd2ff0fe1520ea3f8dcf0406347aa40c5db097647c2a3fc39b0fe20e74952547d844e08a4a338e06a8f709443188224a8f347d4106546787320e6c1ce821f28ce0872a3bc241270d4bfe0de839b073a4bfaa3ac5e10ece1b22717c4a7219936e637c8c509b3b16fc3654d29a8ea34a46da8e1d057a362a694d4751a5236a46ce8dd3058235ea6ced4691a5236e4a3a8da92882347c029803503720ec41cc83971af603f415c8db10ed20e1c1c28165044e09141278da71a9a01e406e87cb0fba0252694cd29057a07dc6ce4d29a8ea38bc0fe94411a5151d61cc839b073a0a9c15285b9003a077aa39c083044951c603c8098a8df18a41f8546d8b9a0b04a36484b90be212aa36c68d28c535d63cd878908721a1c0d084351aea35846b284210cf22b72a35c791032e12d425e852aa8d30e6c1ce860500d6077aa33c5b70036077a9d2d3a5038d519603083e2a8c71bdc24f86b4a8c305fc20c8182a8bb0e641cd810d0d4a0ab2614c399073a30a22f5c04d0bd647c2a2dc04d23e14e1e1cc839d270d511e22a80f4a88b067409f54438d360a9a61bc34b186d37f603c809c9be717a46f7c24b23dd20263f088089bcb176c3674ddb901a21141e34dd78ece1b326d1c6990ece1b426bfc17f02da2cae58e8b1b069a2caa615c6f718a130a6041821c980b1a4c081846097ef179c25d83d08fe30e641cd87f11b4630146ed82a72462510c34d8def1afe2fdc6fe82271159202e0e386b5111a202a602c7f11b4630ac15e8d7e97ef0e6c1ce8c0517ee0e646148b8b04124e1c6eb4c2b873630141cb8c2b073a37ca3f8cc0507360e741cb944528b2376c9428de5180a37f46bf945b007e129ca23868d05321fc440e545987320e6c15382a5289f16c4a26c0150399511ea2182c11bb55116a268c2b1be709d45fb4ddf8b724b8a691c4f302813016a2794451b46377c6918df328b235fca2e8c050ba21754a23545d88fe127424f8de51bfa37e62f383d0980b35fca2d94451b4600f4a2786f1180a0464940889728ba376c6fc8dfd0d1a1ad26fccddf288a368ca27871303ee37e2a2fc769070951761cc839b054e1a2434d86b51bf9516e1cc839b01f603f41528ddaa8b3348ca2bc19d0281348e6ef94451b46513c38d813d1bf207f46915455860a30eaa29c5dd07a1377e6ef944503e6368aa22d44f033a514c2f481cd008a04fc0ce9444a8a74a146f2944f180a1e243cb8dfd1afe129ca2994550e3a14346235455833a1c6c2ef933f0281514ea27819d0f121e5c38f94518bbe0734022813ea89f30141cd839718a20c6c1848ddea89b510c6ed819d07360e5c2f48d7f039a0acc0228ddf0636511638a8140980b51141cc839d072e320413a8c04a8970114a24c5e90399510e1cc839b2885511e6fc87131bf951161cc839b052e376ca21c2a7054a16c434d80151afe07346fe82d51b4551061cd839d287f017c0eb5279889e49e2a1ec35f115d50ee1c8872d100950e6a1c8c39069a30c2a1cc35306be3202a1bd437287232d421f8ad2a873110421d8acaa86f2b5465b843d19b150d658f8c5306b230c2239c5b907c211caa19c1bf037a0992239c47309e11a7e351869ea8631b6414b830305bd4ef601692f5277950be3e184570b3550b622b942b8f861672a14c7eb0231509e0958140a7ab14d439587a703564e341b593d4830b02bc0c2542582c21d1429553d78f4e4f5aa11c0c7019200b2a10c15302a24e76039939ca6a31ee49a8541f82961cb4192541d86ee4a82a0dc6eb05f550663d385350b1d505e3df85570b3150561bd83aaa3c31e148f08268a8271b6c09182e2a82309a49ba878523c9503e2a18176a81b114c920482d905a22daa05c5d707914b9e9738756a6cb1f0491e4eef86b24d92769ced3040607d48274ed39dde07dc769477b90fa21fc44f888f0e061dec33d53f9a7f2337aa04c43b1695490e0d5814d0a6e490c2c654078a6a150c5844ccf999e13e466a853519c5333e5a28543199d501609a84f0a8071cac9ac54018dae1bfa085c10b020e06929ffc39902aa06929fec15506814fee3c0873f0e8647a42e553f9887632e29fbc66f01ae10d29e5c12327954fd604193f38c6208829ccc37927314fc656b843d19714fbe0aa92aca7db1a6c3674621829a14ec938461f8c3e16b431053eb81a6075413453dfa7be056c15253e98bc21b2a9e6c66f27994f9e131819b05f54f7e91893df054d4f962d8927ea7c718dc11153e18e561d4a9e1d3c302e94f7e351852aa43f1e2c90f82f6a53f02d41ba929ea7bb0a5c91b53db826a13ba9ecc12b09dd4f5e2c693d5a5ce1d4291ac50b246920a6414877ea6b31e9c9ac53d3a5ea09a29e8c3bf077a14a29e7c0b5030d4f3606b8268814f) (ReplayFast.packedGroup 6 0x211c72f841708221fcc3f3876d1cee3a6c04c856b0ba6037c6a38cfd098a4b0c92780c315d64b1267ec4ab027a3a9472480ff059a0462667c3cb101b105c73b47e5806e18e4748807b013a1f8c908811d022a0b0407f8cfc801b3af431c8e9100f6341c6818d9f02de129404e87e30fce1f949088847101a04540068cce9a0f00dc6cf4d039a063af2682c5791979340e1138d9f1a0639dc2f19275046e3742681c4a502de229c1e58e31108e2d8c3f98ea519ff03fc08a4cfd9c622d8c7524ccf806e05bc1e584a5023a226473b82d31ba2178c72f804d1bdd18e631c8d9e994f1934a1b4639881235dc2bd8579077a18e4752924f1c6215f43178403080e0fec73b8eb70046229c23e86991d7932366a288468c7318e42048d7696bf15dc2bc8b5f19ea14dc67c4639991a367a046c5790afa023431c83fa99271a6c1554c8d81fe00dc20184071cee3adc2488c7f82de0454633d21110860f12061c57b0af2493c71882c11b3d030606080c30f95319644f870296cf066495d818096cb17a49234b638af615e4a3e4b618af615f475784cd07ba3a1255dd2f90d6d20b695d8dd08d8f1b1c4168411080e3a6c7488adb1d36068c2bd857d01e601c41ef8e85084232c2416c41d0d8f20b472485770af615e475b8d9f0d8e33f455d8b6302de14f40b88d771a0e397c327927f18ce0b246e84abb83322aea575c0fd1c611b1e0cc86c7157706040578adb16c11b1e55d882d256e367c3638eb695d351f426346c795d2392457582cd05923af46e886c7267d2c8e5a28537198d2bae2bd857918ca14dc5914ae995d215ec2bc8aea957720b45558abb1d6e367c95b84a509463af46fc8e7696c3105474d4aed81e2116255dcaab082e39dc54e8d9e955715ec65d482d955620b42bd81990af22aec20a84110c92060475b8ae915d7340429b8b6695d315ec2bc85350a862d8255dc82d15562aec2bb857b15d615dc2bd81990c9a10542088beb1aee06040498b6295572aac4164adb8aee15f42bd8acf199210f46584abb905a1e643c38ab588aa1a1a555c7990f0e1a1a54ec4a709223af4a438ea48fb301bc04b87e10fb120b62bd8b6519960a4468a882d15561e1c1d5941506fa09e418c83130f62068c2bd8579153a4d0c05880f1027a3abc66784111d6d2aae147857b19252a763cc81a30af615b42bc857d15b62aac5748a9d156a2bb432d826926d21b640e88abb28621ccc414482d8aee15ec416828f194d20b62be85770af633a432d857919fa1e1c2b6831306320eac1b78c6718fe34141a28c8d0db21eac399882d27b92d962bb857b16ca2fac1428d0296cb523ca468e9b082a15ec2bc8cff033210440c08eb70a6e2d92a46c4392919523e142857b179d523674d857b0afa52342bd8cca8faf01443eb548d887632c2a45c1b10f661cac29a835f287a4df43a8547fa8fe35daa43c699256151fe0fb82031a9e4c8c68c547d877e493aa39c24b269d358e6b192ef1aa151a603083dea8cf1e9c3ab45618f7215842cc54638a6a2d5aa2fc74502c20d029c1c4512705516618c923ca81315bc29f86ab158a4b4c37f5405a8122d0297fc4b507a149763de87248e4f1edc393524581fa1a34160811924ba0a6a90ac5cd28c53b462fd8da89d8b038404c4ec39d8a0afc1608ec29d8b3b1416a8ed0a3d7169c2314e678c62399a6e9c23b1ba539ae08d92110fc5214e160829a902b18a403c823107e6214c40a87e7041609dc04c4e678652088a731c2d302da48726edc7390a4d374e167816d242a071a6e5c2210b6e076a6e1c0dd1b7b01ec04c4db1827606926d4c2e503b9369e17282a89b471bb4a024d758082071a6b4c399072e517a6b2ce0704aa00c26b0c71524f53536081869308c52b7668b8adc9a770e641cb8b8d171e0d2c57e4c218ece2ffe2f086d097f317846d148a59076229256ecbff1b5235346108d7b1b620ae40188399073a2b746d3831f04aa2fe2610cbff1b5236d46bd8d4d1a760e641cb8d611842374a6b0c2c11aa7174c8664d458fe6046269dc399072e34ec6e5817d070e1dac6e984a71af534ee2518d7a991714542314c218ed230825ffcd1728b22ffc6a64c038f961faa5ffd45d07320e6c1ce8397054a0a9c01185bf0d3608946d38bff1806308612783849807370c6da8d7b09220e643ce839d072e093c1c1817d23d6372c26384091b7a14546458c2104122f825ffc3990b7e0e741128da71ba6370c6da8d7b092200c46d882d304aa0e641ce839717fe2fe45fd84c7069a0d2c6018567162134e69088843079534d635a92f9023534a60b281149a4f21141e54d1b87320e6ca214d1783c200c264ec6f90d69307e24883c895bb0e641ce863128e51fc603d851507e500c6018841b0062346ca3f87f128d21e6c0d08789073a0e5c2068403086a03d43438add1ac235a46b28d750cf2108464e827b183d2b763f894410f3651fc3c48031081a1a1c0d080f508064bfc68d87f128d207f456e4031a5fe1fc468b8031044e519c69382291aa5349e11b92fe80634bfc68d81fd006234a401892ff1a3617444068845078e34d43f84d178fe2349c68b8d35a88234c2693cd2700624bfc68d85d11bb634a697f8d1b0ba2070ca3f87f11a52071a693c7f1288200c46a287f1044e519c97f8d1b0ba251a41e3883f1092345c69a8d270812))) (q (q (ReplayFast.packedGroup 6 0x4046c881210822364c2108d93012200343cc81a30f0e15f4a414121820204840808d8f001a173c2be857b25de360420880c31b26347406f87d68243105c6c64101812200342bd81990afa20546cd8d910302160c5ae81011b1e4bbc0618d8103e23472080cda11b36363425085cd00760f2441f884900f602440cc818109e613741f986270c4a16a42d383ef076a15ec2bc842b0242331c25085cd00760f2441f83d702021f2a090cda11b363634250857908b6131c65e4101824212842e6803b0792210c43a888d1a1e15ec2b685791b2a0efc9278d85020205ac36b8cf682d7137c43488651002221c0b585870a8d13766a684a10b9a00ec1e48843111a20fc3e683b51a1e15ec2b685790a2a145c6ca83bf249e36140dc868d1a8a1bcc37a88030c4a0fa4444886716a2137426f805707b12d462bb857b0afa33a429b8b509a9b15ec2be85f10bde36049778d8e9a8b1a3467bc6b30d6a1d2c15f8d8919e751cc6be4b5d9b42366c6c684a1001a1e1c2bb87950af2366438e84c90dee2d7467945839b4200343c385770f2a160c6cc871d0dee351c6a24b5d99ee14dc5ae4d47969a14dc66d4d458af233522c1c6fd1b2a14542068091034615e46c98d391b1e030c2c18d1c9a7315e42be842119651bf62bd8579095a1bf265cc01523e1160e07980df15a116062bd857d0be217bc28ccde725de3992269c5770af615b42bc857d1972336c66a8ccd085610a42c185810a32145c26a84d325212dae2bd857d1bea4bbc7404b578af615f46ff92ef1d0d2cee2f191f090bb15ec2be85f10bde37dc9778e82902b205442e4b33809e15ec2be83de961318c432b485f8aee32fa42ed487012206642bc8d9b1b2206046ca851510be21745ab485f9b22366ca438d950a2a15dc2bc81731b12217c67785430ed233d242fd4871b2a217624484811b1a3664348c5e707a21a4240ac091001a066423f8d9b1b22060403d8d39102a12d46c685cf00760f2441f88470fce02740b98d891a8a092c427c1f71af920566cd8091033206042f0847f0aee15e42be8d950a2a213c6c2869b10be21746be88151b1205cc5a98b69164a195432682c30d962dac6c3843b0e2a364c20684c0902b00e412288151b05217e2bb857916122fb40b994071b121da45f7485d8f1e1e1c0cc8579049609046c48341075605cc5998b3b068e2c92427c5e11a8e217442f884f10861fc42d086291b0607dc6be82411ba134e66c8800d1aee20fc6cd8091033206040068d9f0ed2089c2f0847f071634e46ca8d4d1b0a0ca41168d829a9b14541138d4d10ba213c3f885a11aea37468f7802f009a0f246c64d779aee367e11c8d889aef089c0488199030236446a28d9a9aeb08dc6be4d478a2a35326a2c76910b6212423f838b1a72365428a87f11a9a18a46c283291b0534e63b485e108fe1e3c2bd81990af20efc92784b50d320d0c6c6927d037e18c42e7803b07921bc42e58657108217b433987cf0c2134562eb8d749a0f15dc2bd8cc90876332a682c0590be60f62349c69308c12aee3458abb2439340e28a8b4699fb15e42be84210a2a2d4a667c477256200742dc925896cb4b4c3814b6184922d92416c5af0445203603092588dfb11dc95880150b6247c2363c4b5290d1a4695b86398e2a4b6a061c57b0afa51a2006c00d1aee030c5b086a9101a11fc0068d770c723a443638d150aee15b42bc857d105a3abc28684af09723a946cf8eb701fe00fc28a83c519aa3344659883f082a1b5c3d6885b1d361bf4231842311361a44402482d8782203423f800d1aee15ec2bc8d9f007e333c1df924f1c6203f441e88470fe6046415e882c999f13cc20e84c096c300346bb8b610a6220340068d77083639dc75e847f0af615e46cf84c7007e0f2c1df924f108e38c43f980fd05820462406c00d1aee15ec2bc880d1d4a0efc9278477290e38c46cf80fb1d7a0b0420e8eb7094a106c73b8c7f8ba64b125b0c41d1d6d20360068d77083a3adc0068d770c723a4428a8d050912030e20d8e76801b18e4748800d01863adc4068e7716c2521c7528515091234125b0c80d1cee00ec0618eb70af615e423f8b611d4a0efc9278e311b3e03f463f4b6181863adc31c8e910a2a02440cc81810af2367c0b78b46901b1b1c0cf857b0afa203425a84bb1d4a3abc0a084cd28d23a12406c0c31d6e18e474894871d4a367c04881990af205bc0c08515091a2d5a061c80d1b3e1d9c36380c3199e1b3461085b90d321a6c7528e3116c20acc38a8e48999f367c01b87670bc218e474886c7033e11fc25984b91d4a3abc0a1814101fe13347428061078a496441f88470b7247d43f986cb022a0c640b2816d1cbe0e341c38227048a0c749448e148187367c01b8767018611fc2598ea515d703fc54ecc670231030e01b85770af215ac54e816518ce0472006c00d01863ada3f2c71f25b5030e75e857b0af2367c01b8aeb199e1f941df924f0962030c7188e7701fa32341e547e59d7a367c57587e5044e00dc75280ff082e39dc1e588470fe6046416a934f1ba1333e6cf803719fa3a9468192111086333a681c0ff15d600dc2bb8579022a398c0b28e5f0eda15aa67ecaeb0af615e41df924f08ee38c407d82c1082e046469c8e7695d7129c40647e59b3e00dc75e86391d2201ec2bb857b0af21f94667816502da) (ReplayFast.packedGroup 6 0x13cc2138de70ff612c40a044278c121fec3048b5d0b9e05ac68983b3009a15dc2bd856d0afa2d441e4883f108e210c3e6885b0fe6223443584d31bee2dac5a18df1099a118422f89f3196233241ed868f0e5e030402b811525261bec0a681ab03221f444448879084e163a5a1c57b0af20efc927858716852dae2bd857901fe03f46f8947d1bb9134e3048b5d02d6173c5a883c9108e1fcc41f87cd009a15dc2bd857909a6331c66483db0a6e002408a44d38a6218245ae816b0b9e2d441e48843111a211c3f983c109e615ec2bc84cd1be20efc92784d31bba132407e8b6b199e05c46f192c5057a2d846d24ccf81fa04525b5cd5102de04525aec03f008218946d244d38af615e430483bf249e521c6ee84d30ff52d0e6ee84d3a8da37fa258c4f3008e2d443c385770af606643ca85790c1212c46fb84d31bd610146a8818102de2d0c5a28b49168e13e429a8d47169e1b0c38e44b182d613cc3c3857b0f2a18245ae871d16d6330c66684b1099a37c25aec5e7097a47c2269c16b1a2615ec0cc8df709a637fc2f38b5d25fe35440c08df102de13345a244d389e61e1c3ca86090d521bdc38e84d296bb10146f5857b0af210642f38df725fe2d746f84cb981fa1a34980946c96d737fc37b8df48b3f1e1c02f82e51b520c6c2dc82a707560b943ce81a30b3d17b602f82e51b5216e42f64b5d899a14546634b5183ee2d445b58b5d197236dc2538dd4997311fc2bd8579199e129c65c92c0999f11fc2bd85791cde32e623b944f25612d765b58b5108fe521c7378dc516ba512c95b4b5d88fe521c2518ea3093a2d747504b6b96a211fc248848d0926121c6db8e7b1ce639c4a2592b716bb1c546eb4b518bc611fc1e8847f0af615e45a88b5d08fe2dac69f8493090e35243488d4096d711fc0fe8dc50926121c6ea86911b912d7665c847696af129424c8eb496a311fca2d488789321234750485d833e348a406c2c1258905ae0b5820319d91f962bd8579199d04862bd857d024114662bd857d0a31182e25794868be30b9418d45ed854e167e194826682d7030c0b581f71b7505ae0b585ad267d05ae3c387950c1220340b5859f1aea2d442f68dbb0c4a512c5ab871f0bdf0b346dc45ed82d6167c6ba81fb16a1160607f8487023105ae4068de900be067c3ca829502d60bdc0ee416b901a37a49598cf703ee36eca258b5705820a5409e92bd16d6512c62886f716ad013630485ed0be217bc2c08ced101a1fec2f885ef0b0233b402685ed1bd21f940b5933f289616c45ab82cd05a60b045a8860b0b3d1f9615e82c90b3e221c5a845818b0213cc036860d833e0502305c799034637a472882e505520a9c00e832923fa077a2c0c6090ff617bc2f8858116ae2d7402685ed05aa0b040b5859f0c160044990460ba4b236a46f4459f8af615f469c45818be217bc5b5860b095e343c25c885d0b4a11fc5ae8d4d01fe1f942c080350b3e0f2441f885b08c6211c3f987150aee04540b2860d1a8d182e2f785f116d62d746a687150fca1604a4386cd1a1e12440fe860b0c1a05ac67d85e90c96072a5aec06d256d1f9603692b70c121fec2f68b5d009a17bc2f88ce916ae12ec38a85e70d9e1a6c71082bd0fc933a602682d50fcb4a140b5404d8bde17c43f2804d16d604f46768ce903fa05aa674cce9250a1602674c5ef0be233dc674847f094e12445ab94871a1d33a667b85ef0be2167c2bd857d19d24bbc8668ddd16c64c246874ce999ee00fc2cf87e50bde17c46748b57079220fc40c85a50bda37a46bb90cd1c421a6c154801d03b935de16c82e51c4203f414c4ce999ee00fc2cf85a50c1a4bf2026c5ef0be201345ab84f319d135d60618de9110f017c6d4404d910e17bc2f8859f0af615e40268d0f290e12d434c8d4d0b0211f407d92c49a8b1b0c1c6404d9a8a179c4438d751aee05ac02681cc9aef17c42f781fd19d935d63f285ef0be216942f68609018637a4959805f1b520b649428e2102d6040c14c881d25021fec6b1c03d02313516443859f0b024c246a648878bde17c423f8d4516ae521c4438d0f090616026a2c609093e1fea443c47f0bde17c430494871a1e121c240810110ba10644434d399c424bbc6ee47e5833e050c3f292b69a1f15ec2be8df125de39fa67bc6090ff51f9667b8b630bde030c73f8d4d1a8a34e407f85f116a2167c304811924224a0442188971ac62d5c68784bb0fc9358e2cf85a519391f963c387951bf21f926a2c5ef0be211fc24884930b0237e45ab4d399a7200f40b54d39805e17c42f780c31bd2017c3048625006e00fc4438581259602c403a4d0f8792160267bc19f0f2a0bdc2f785f10bda4adc06192b31bd133b62bd857d1a6e4bbc6924ce98d5217bc2f887870f2a182438e8c2b16d52d762bd857d07b92d462bd857d1c724bbc6f048878af615f46b1487583ce07f4692416b8af615f40b5486981060882432cce50a7e33b2427c5151a7120560fb800c8ff71894427800c8faf01041e3477f8af215f404283fa8deb3654a3e8d848de7108465b4627882a3a22312c1012576352a080c00d020202341ff84031b06364c6c685cf00760f1c42387e7045a16a607094708b0f12cca4345838ff61dfa2a3c6490719145e2108d0489bb104434343d7818636ea1dac631044505ae2f885ef024336949778dba8203)) (q (ReplayFast.packedGroup 6 0x44a6022924ca227091c9fa50cd819a49e26fdc4271bf53b4e11a822921e53af60ca80f49d6f3adc75e89d10696249275ec34d06ca241275bc9b713d20d644844eaf846a08a48764ea584ea09b449c4ea184da232274dc1c1037e0e141c6815506851a4e24986929d233b4c0f982011db908769ba821c9d1b1bb49ed4e858bb61c4496c4e778bea17dc3cf4e7189f65022170c6d905c1397e041807f23f932ce20d80f895a33344568843d196539268da91d30a2a4722718c5bb0b66185a034c06907bd38560c9818088e7007409784728c6718cc1fd4e118aca154c23d4def8bfa0f820ffc1ff1da5378e29f8acc9bb337647d582b71f09376616782b92071375e1498bbc9ba312842538ff89b7336e415e82d5223536e67f482bf1f4d367e6cf82bf057a3f726cfcfa505aa444a6bbcd7722520b547d64d77857e0af47fe4d75a55e477c0ee4d4d8332065c34f82aa9a8315f406681a49a7314dc2c6484f89f2213a694c29705ad348e1be9262885b02f421f865b0859344e3e385989a1f01049d24d038106088a67bc7b50e3933b645f939d0af24f1a674c7c128b1322e22680cd26852d16243849f093a39eca438e6e93e705344f9458b89ea22f49d4858a968706ac0ba4abb835e10f4a0c49f3835605da450c1a3288d213e3d694008d2700f416a8aba8c171a3414c459f8aee15e46688b470a86335a223c2d5058236aa1f6c16b03320fb422386c70b3e182c6b88ea1082e060430481011d5a05bc2bc869307fa340c74646939d2e33f42018e8c8c17111c363860b0d26105c75146938c1205ac22384cd0af61fec5a88693097a32ea349c3ed0c161834a2581f71b99182e0b5859f0c161334298857b03321a4c0c08b448d2713342bb857b0af2331c29b8cc88c17111c3639285109d167e20d844689ff03fc64544478c121fec30583ed13e62284223944b16c62d442e7803f0792210c435842702d633dc0cf859e888f27cc3058b510b9e13fc96281f72896111a27fc0fb16d6333a223c16b11422d0c21389f300be182c5a885cf007e0f244208857108621ac41f885b1b8236ac07e86930b0e2dac6e680150afe01d427f80db0c1e111a450c9f316a2182c2e783ed114238ac07e92c5057a512c6e448a1884e27cc02f860b16a20fb42e7803f079220fc8fa85790afa2d8c34d944b1d42372407f81b3258a0b241678e431cb20b946d481d705520a9c2db825300460ca41fd81c51c2222847464b4393e62d4430585cf19d24b1407d80ff16d62d0a674c9f30c162d441f6816b0b9e00fc1e4884310d6211c3f9883f10b6109c0cf944b19da33a45b18cf70b3f1bc42cf814299ef4a4c4274ceda896017c07e82bd022a1a4c2c38b6b101a00549114ce983ee36aa349c2bd1b8a13343494ccf81fe03f471347798a3e1de43e84c2d8626050a5b5c57b0af22d7634c847c9687512c42749f387da1832305c3ed033e0504a25860a90a715ec62446918d361b2a1f6c3ed0d224a14a2582031a651a461f685f10c1707dc6db45f189761a421f6c2010c12214c3fd8b51007e173c1e488470fe6182c07f87150be204541f6927b03ee51cc406cd4f02de37322f8c60b0c12214c3fd80ff16a21c541f684270f0e0eac2f8803f0b9e0f2442387f303ee2034a2592c5022a27cc1018d2e93e705b415c8d54901b353c6d984b11019214e0fb8daf2896080c696480d82da046a305c60b101a213e0fb8dc4901b512c1018d3e87db08041f6860b1c7e080c09e8d3e87db18243fd803f02d6173c5a883c9107e216c42480ff257607dc1f6841d1b990fb62048dbf0a2a118c2d383ed08421cbe20a8dc08df71eb4921468f9b9a05c46d944b1896236ac1678e1a89630af415c8db2884f182421387fa88bf5154616442796a212c46f3860916ba173c1e48b6b084e211c3f985770af204540b2868f08be15ac6fb445f88be37fc34787671bed1a3e22f868f1bfd117e5a884b11bce18245ae85cf079220fc42d845f1be22dac3458463258a0b54169872f1b4a378c37d8deb0a2a1db46fb472f88be37c42588de70b9e109c3458b510c122d741e4883f10b62dac23188470fe615dc2bc82d505a636946f186fb1bd614546fb8d290ad51bee5a8816b0962379c3048b5d0b9e0f2441f83b3009a15e42be808d1bb206dc40186230bca092c1fd801323dd109e5a8816b0962379c3048b5d0b9e0f2441f86fb1bee117c6f884271bea12e46ff868b080e37ac42387f3109220643cc81a3083a10446a88ded1cc601ec2108de307e2188c3148dd9048a1cbc134821e8e5f2dac18e832910a6377237dc4b108be14c4263868f96a205ac2588de70c122d742e783c9108e1f9c41f885b1092117c6f88b6b0d1e1bec6f5851508c6169c1f68421082a37b237dcb5108be37c425886091bce2d742e783c9107e212442d88470fce1024347cb6b0af215f46a8816f0bc2134c6f5808d0c5e37641fd8dfd0026089c11891ef1b49134e28a91eb0fe112c6206845f1be2109c6fa84b1096e37dc0b58ded109e100c6f544b1884e37d434884271bea1e1c2bb857b0f2a1824288871f027a4a1443a8da488bf2d442138df50c121bf46f385cf16ba1bf46f3857b0af20efc9278ddd16d6117c257880d1bfd117e37e8de70af615e41df924f1bba15dc288948725621bc46ff868905824bf2213c19f0c12) (ReplayFast.packedGroup 6 0x27c0d28bcf1136513c41181d1282553aea75853f0a822f649328b04a93f06fc0de887ea9071e343cc87852906477486cd49f03ee078486c54f18cce53c23b9d1d703ee4252382c46725191c0638287730e0153ce3b586cca9e3516c5ea4e91919623242e541ff83fe3a42a77d321284e0f72a76c4552621494e3558750958b1ab43d68ac4831322ac0c49252a74b1abc9d254eb8f5a13ec2c4887d113e53ac3578b90a9d71bfc36c8ba4958b53a42c44a9195224f743d68a93172a2e2427d853f29d22b140d78a86a9d321f443d889f112a1bfc3ba929a971309dc5454b878ade1e1432c8b81170e2de45bb84fb0d5e1eb41c986d90dfe228c44d8881100a4b4457d91e524ca2dec3968b88a9cf021c1104cc599c633143578c52a6c71d449b18174a9831ac462853e1a6064f82a54c28104da301a60dc26d183552561af923890d321a4110808701e1520e76c81f71e014d360fb81e11dc940365de827516fd3ba68068ee8972b1ab43558b9490531cb441450d184ea2dda774d08503c24342773c0f91dce21a412a8ee8a6234d74988500d83ee07b48065015840607ac0fa90148aab15549a652fda8764bf254bc329043d2a163d6859094fb520c53e828104da2a5a53eca8504ea29f2a41c283051a09dc5be546784da2a62a0cc13505f531963228c64952b0a0c1368a94a7674ecca3353dd94fe09dc5bb4a91952209dc5c353db94d209dc57d4a93952609dc5c44efd8f5a1ab49734c659dfa506432785af0b5a31943388785247a0eac2da85b30f3611349ee93db026e02bc0528d4129820e2aa0cd41929462f5226fc12309bd4b9e2a191b506d64b9aa0cc7851dfa516c1d5923d0bca17642f085b10b5e16b41898c650ce25254066844d283252a2632c785075648f4a418c64a81f503c9ba52dfa5be163aa71c44129c540ae815822d1e59538e21d8a88a06b080c0fa9034a95336e433c90779aee40d683b94e3213536e66dc90871f020b0481a5495850a5252761cec32951539644a94669e6b539478d82291e69539611b822d2035516e142945aa9c70b0416a903ca9c30a1413c8b7e90530e4c36d882928253196632841527b93bf6a588efca9bf1e9c29f858c9dfb2f54142946c9daf3bf410181f71dad53760c982fa9dfb42140fa8efca6771ecc99d8870a0ef35dc7c44d9f9b3e41da2d5c5ab0d6d4f1e28585590b312f1660693c7178a09d45c254db882a03daa6cd44f0349535e02083c8a9ab0cd40d254d382120692a68c35d2471533e09a82f8a4134824a0954c78f0a531aa66cff5057a4482a52c1092949532e0d488af86ca22baa64c56503013bae22980f49d87070c7618ecb057a3baaa63c3ab290648f2a62d4a70a59530e38d861ea98305649ce45838ade160c93c5497905250c2970c11125c112a622d84a88e9f22ac3a754178a16505a97fca9f292e2a3c13b8b849baf23046eb92ff151d1fde3d387f6a97f0f840698262a61b52bc035930c98b33164558843d18d952f610081e9202952ee03381dca7b716bc2d6926727b603d27b9c2c11ee541de83b8f7d058240caa4cc081293152e692582faa96f054c0ae838a953f0a1454f4c0d850a3032a5ac285296709b460c54b1850a0a0464b54af80d6076a76ececd03da3b72175c06705d552b676c81eb202152ae40f8824a81f033ca0754a99d863b7a381c3a3114a1c0aa27c195289e098aa53c16102ae0e2a54fc28304da2a7aa52c32b0555528e1418ad4981b0a041368c0ca9433f5c6e88ffca91f1e8c35686fea907032ca479482a93f424c0f69010a93b480c0d2549ba02e3dc41609000a93305e405b549784f20a4453e549584f22dda9eec5af0b5a4f72a49c5490aae11eaa48c3190c3d520e3cd879910fe04dc0d280892905523e3c687990f0a0c4c8ee5483a90621fa175c2eb03b9523609e813709dd4e460d89390a9070cbc9ba546d851e2ef2a2dc291150d515628293d887b720fc3e683daa89f0cbc0449374a83f0c0c1868ba2a8331e6c3cc82a9054e0cac08281a4a82f155c689540f8106098aa04c17d0991500e1b982aaa7f71b6437f4c6598ca4fd60cd80f0a7bb490407b93db819a19c291cd0c9247221c29c8c7b3272221c29e3cbbd04fa2dfa9dec73325694e965ca8be70d5a2f929c6c10b08f92d965b2859098cb16bc2d6879b265e03c46a080cb0ce1027e36c870281371b646324003813e000c04d52d380c246325eec43d17b9375e6eb828f1509349e9698590911f01dc04c487f8196098a33dc87f111e19ea14dc31d0536349c40e5377a6ee0d7c1a38bbaa6ef2ec41a98bc8a687208c97e532f832a03c2990c06107c14c363378deea60303f430552ff851a2f1297ec89b0dfd4be613c8bd4a5631424a0b5293a8664ef2948c78d27f50a862e282a0993b173464e458b8a66162a60fc03f183d374e01c8dd29ce31e8c738527b8a6a500a93cc1ab281d49d622a935aa45b13e491647f786a61fda8eed44123b93a8613b8ea09a9b04246a64d39835634e292cc5d71a1d27ce29b89f289ff123427f524f8b9e4c3265cc2c119711c9e1cc87269cc700dc731524d80760f228f0c0d323c1488e2b29376a43b14ec9974ac58ade2b123ebc5d70fad2fe62598bf8a3d71f1491e4b4588fe2d128e4c359283d46d60d5938c91770ec445d489983662262438c7b310e1)))) (q (q (q (ReplayFast.packedGroup 6 0x2b407845fd8bfa0f7259ac5ad16692cde1a3835d06be2cda5c4ca0713fe13e44fb4b8789f2304a5c2c0b101f12de62ec94fa966b16bc3384b2984aa3e3a587cb0f16520d2c61a4b0f86ba0d1c59a4b018d364a0a03fc08100fe0692062c0c5161e2c0212fc79b0f32097412f94d8961f027c3338b0da8b6528a06cc01100260362580c0c510d2027a49dc10906560a92032c06507c121a649d827128cd031604f8c650f361e343cc87850f260314434807300e22c0433380cb293e531c40b92951dd603bc2ce813d02720694040802d054205648ee9374960321a4062878516022f1491e813d262d2c0643480c5013e50b409e83ad295121a6062940d013e52d44348afb883a50ba434c45301f103160628285013d18d631a8220818b027c0628afb10d2531ca584afb818a53ac434d4b3013d198e07882d781962f12062cc650cc61874333809f1836198c33287850f262bec91e82d7018a1986990948c818b0b5c333939318ca1984434845501ee03e406280af0c920e2a57fc45501ed0b5e3c2923d062631940e58667013e2c0409e8aff161613e416b4b018cce1e1491e9393068a0bf404f878d15fe2c2c27c845501f202440578b010df6192420e8409298a335ca748c4a961709b460b4b0184da2c5a57fc26d18252bee33394a9013d2a4e66f8a9189f2332a541c4c109921a6436542a3805600a415192d6818b198433186650f1a1e4c0ca819b019203141a14a819d5e4164115902293cb1b4c98c493b85062a62494c56f277a34e244dc537029a485a430c3bf284a294a40fc78d0f0a10743b74817850a0a044f246a7837e06f40e093e6818b37bca3684f0813f031404f8ce9201912a6287942c85c717d430d40c5818a2f5a12cc01f07c1031617180c5282e0314632879304b2198433184a917a624fc49e84f90b961c145e744a984b2198c3c28c65247a072c18984a90c3a0b5a254c09f0f0a48f418982590cc6076463281cb027a18745d28b7f03a6405477281f71d990b5ea278203290503165eb80c504b20b5c279942d013e2e2427b84a9179d0b5e16b82e28953198c33287930a0a53bca2a42e3813e403216bc0c504b20eb416b942f285a115c09e94f085af031412c9383013e096406283ad06260b8c36c8bcd27ba1abc49482fd27b60b5ca7c935715250b5e04f80c5075a4f74088831305c649a41a282fd0f1a1e4c451889d10c2207c69482d715060a541b986cd15261a9c2a284a885c72de413b8a8084b353845ea40c597ae2f3412c80c4831354140a340c597a6031404f82e3161a03145e686630cc231943c9881705fa0c34a0f82f526da24ec14a85cb053e19245d886af17924ddc29f872d253606249eb4817961a03145e68bbd177219245ec4321835e10f42c842e3a1a22e3a062c0c517ad0b7e0fa8ee2818b1e1491e8313161a199404f8659179a031493291e505be13ec5c18bdb17522e6c5f98bb7072a15d436c81d30f462e1216fc785247a03149328b9523ca2c345e683ab068a0c4c17e8665013e196417182df173e14fc98142e397b62ea45f98bb70aea1b643d192fc85bf1e1491e809f0cc2479493286cd172a198c18981d918ca072c86d813d07560d1417e87ad170e2a4416f8baf17761b640e9934328610b7e1a2853f158a10e407c8ee702fa07ac86f40c5961a2f346328785247a072c04f8663062607641d586650cb2031412cc4fb17a5031618982fd018a2c2c57d8aff15fa1eb40e986d90d5e1bfc44d882328620b8c580818b06e639c458740c586260bf45d08b9b16ee2e4c5c5856f0f5a4b440d58395018a074c36c887d10f239c44138817100a542416f825906422e325d0c34506260bf4357811117c60dcc5d08b8317522edc0e98d29295650c25d0c6af0f5a4b44970887d0296227c9fd8ba097c7044435786cd1f312e163969496961b538404f8785170a2fd45f88be3161a2f125dcc53f29292eae18694d0961b13ec3d6923d05fa0c4c5d58b9d03a61b6435786ff1146226c440882325a250c458691e517714c0e3d18b7717262e345c583950aea1cb436c93030ea13a462dc85bf0ce124a663286610cc63a4404f950712512a0e541827716f554566f784f09253198c330809f18ca3a4449492d6aa27491c8f7804501f154460ae8220aa1f066c07b4f999f1607847cc550d833603d286dd09503c2436aa85c45501f154261b98b9eaa0f09dc495492984ee24a29b1c54526c52e265c48b80a9d31e8ca74550582561442a81cc6529fd538604f94e0a9d306aca74550182960d4493853a5889a03d25cacb95274a2e7aa7fc62b0cad0bd60de81c105e953a61b585430d5a53a42c654fd8ae6487439588b790de22da9e1d1c906b2052c9e154fb8bea185a382c5030e0953e63d186ab0dfd53de5e78bd709ee2f324a2c3bf077625146d18932a9eb0efc1dd84e8a9e3107407c546d83820efc35285ca92a72f4c21d8bca929725444a985ca929325244a585caa06b40d47615039858240e204fc66717aa027ca3654eba4821054917409fa9e2027c5e994eb08a6495aa75c785247a04f4a06409f8cce53c43368c6519d218645ea8bd70c1e527c49f92950f0a48f41898ba50cde2f2c1d582fd0396032c3c9843b29d62f3404f8705179e13e4a27d483282707d4849409f8cce2f543d582fd0f361e64279813b0a06) (ReplayFast.packedGroup 6 0x1db48f483ad0e3615dc1cb94d10c3a4e0c3268e7706620e2aa7dc45127895276a4e920aa9e309948fe80d303b953be00d80cf03ba482aa60c6ab29811a76350869d0f3d1b96372879f0d4213c2a70c0cf044501968c685f900ca01ac90554d98bf60772a68c26523fa018ca67c5fb25b20c540ee54cd8f461cb419386d38da61d42a61c4510d0d1a5634b86950f3d521639d83429c871cac29c874c9c83390c72081a48dbf1b7c36e85ca8c83190432852dd862e486a91ac7c30d0d47463d881af0882164280ccf0505823c627b9cf73203146ee3b68180a2971aec67b514381222b725bcc6e109dd18ce31783fa82a318cca428b791dd605449c192fe8c6718cc67dc7c7282918cea428b791dd618ca665d43923a13296945818096f3157ca428195030118ce0a89383179117f659d841e84bf4ee4134866f0bf9054e3df850f0b310546652866f0abe52140c0815302ae18cc5bc928b0a0a142c70a813f0a1e4e0c12f8151018906b6307907682a3061ca39815102ae0dec1c0928b032a098ca618477265e0c6c17281ac84bf32942af94851c2a061c122825e994b157ca42818102a605540ca818723fa0ed41bd83810abe52146528180835b06b4665829115ad332e3668ccb20ee46ec6294b79a90a157c5bc9235282e06043c287b9194b061c0ca815523fa09141c24c61a86600b497a805f04d12de6a42855f270605940c38181032a055c0a88eeb299a4b742cc850f0a0a04f4a67838116f209148fe4b79a47a11dc206824b16f21b34a6894d918c2450c652828f19f5450e187914b1f76413c8a186ad0d255366a6c8ffc98c32aa41488c60a9b3464ca5054d183ee332c8348cc2a16b07840f990b4a99f054c0aa8195076a03148fe54cda90a157c0c0819502a605540c3878523fa09141da426b837a09aa8ddcc4f188e312c30786ab2375531e00b801f00e94e3e9c782fa9997183c0d6ccdf1982332c27b81ac96bb13245ae84c0a3a3326c1a38c88a37746ec8ec851523a1531629c845d239d52e6094813e835b325c6658ad5189e06b467054b38b721b3aa57c5c10b66195aa55c69908e93ff67fe919e84b316f412c435b86b630e41b18c5286b70d6c1b48c9aa94724f449f802ca92f16e40324c91959a33041498c90a92b16b42db8656a91b01d402d8061086952169c180b5015e157c6eb841527892e7653f82911739520e29c86ab258d51be0308074a8db04d47469219274652e239ac6150c261cd2a33c12905f504761f6800c822f143c3df859c800b04740028116a8b717e430d54558bb216dc31692550c31513e12e8ef8a7df47b467646938baa1a4a916c533245911ce37284728aab1ce42aa47058dca1c129d7c6ed299d4e8e30294aea6f30de49f74ccda7a24de265fc571275d31f603893a2974f2e9c65f8cdb09ea3332639cc7d06120c44639530d8bfe4c3263ecc7d060a3262655c67d195550c63078cd919a614dc5a5528383de07ec80950b3a16645240f3904c997f2e9c27d9282997717d42ee861a974f32fc66184f919752e065d381d31701507e51f8a4d08ba28baa06c0611bdd4fee8ed8f93093a120c7f850c1a2ea43040f3905aa7f34fe460c8275192d4fe613c828f180d3be602f8ef8a7cf08c487653db89263d7a7fed1d109223ff29e1d17d218e079c83052fb8ba600fc25392fa984709d41478c229823330413c8c10a77b215c3ef4c258bfe0762605cc0b04ea0a3c612467b8f6219ec2c7495392a62f529bbc49d1f15138e271810ea6e710443b7534da7ea05029a1c07d28dd43be9b98d14976b2efc583834b17693d567aa905b046243ba97dd2fb078d4b867c781e525c140568f6813e9dbb40549a68edca613174c984514581fe174c24792c4a273174c84d495d84f20a3c4ae4fb39f663ef42478fb697470c441848ba29df703fc24892c49df317fc0ed4ecb806a49ba764cec9094e12448a24ec9a272124c89a4ec79df23b1c764848f1d953be677c84a709223bfa77ccefb09263be298bc68d0d6d4c0e34586b6a5fb4bf477b8ed503ce3b8297ed2fd20be07c480252fd83ca07f4862484d909a0fc2970cf8f03e2426c8c98f888e0706a436b83110e0532ae2fa85d90c35302e655827918154a0e27b8cc8a4a3144490bc12b09e118d612e8634986b00fc253926e8d4b1a9461a4c8197662ce45de835519012ece90b836106962eca90bcb0506922cc20c4c189027d3fb608584769fab3fb42478fd49687053429b8b42a1ef14544fd50df992a325c21d8c8ea1b7422ca8892aca1a302441284f9981623baa694d3f919b5349e2f086909043208469443258f5a13e4693884e85c3064c0cd808f23d90636170818d06493b9e2b193ec9dcb1aac27d853f27ad2296452948e9dc706fc0dd82509d9b492c6d149e593ca0c9a59fc35106a62cfa0d6c6ad0f4606b4186943d114a5002757c2cf1fd139c67d890f7057a4102641c1b10b21194632885ca96cb1eb436b84f916c930d6086847a983723cc13e88d8982753a46704b798cfa2de25e4cc13290a2f22609d25115a92fd62a5847d09892f8e1a98b309793306413d8c9697770a5c9e14bb1821a368a5d7cff9212e0af48924ba5842a023a414c57310512e8634d82a8961f033421847af961e3104641835116791c0e3d78702972b314c626853518952e4ea669092971b)) (q (ReplayFast.packedGroup 6 0x5fc5994e739cce4aec6b74e679a2e371a72ec11d0d2939362bd93969c5b032c05794469c3b0d6498c42ad86560ab2709c5d72499347e01881eb1a3d381e22586869b9b0df49554db5a92a4a5a6cdcd7d088e37526c5cc25254a1a1a6b9c0cb10fe47f40d2866d297535a62d685b90da135961a9818c8e631e343cc87851cee48ea28ec51f0a3a1cc41f84d5d8a4611d26a6cec91f65350e3528da29a631e4c77c82f8994f18cc20f480983863dec88882bd1fb1071e2e79138812b00e40e3880901291d3e3a7917e96fb16f42da861896f716dc2d7861684d706fc135412d873604b4a6986e305ed2dde9d0817e96670ae40b68b1a962700dc0b6809c96230e641ce8397194e2c449c38e071aca08ac5be8b7b068e2dda588cca7068a065c1ce8b33048209347038d651aba2c4c70e8d1b1cf2362c0bf82d302da2c42589cd5d068a0e640cb839d063e362c0bf816d1625329e0188ca703d634c2653ce4d0062329c6a691291a853536018824b1a8707846da4ca79c9a39d4653824b03ee36d2653cd4324d639346538d65073a381c1168db51ad239e46c582d516ed350e9358adc994f09149c34b339a2e36d2454c71126710cde094839b0f3e0bec19b8d4c853722a414d8dcd194e49ac6a148a9966622a400686790f321e1c21c8687053637343c781991ae608fc1248e5d06820eac0c187ae9ae72ccc45487990f0e10e434381a30aee15f407a9436994f3914454ce2d166610e414d8dcd034615dc2be80f51152350c653912891532ccc7168d7301c2384c739803b0536373445488470fce51c411392049153384c7398e2d1ae600ec45483c50ba611fc75d94871b3538b614d92bb1b99384e2018e8f0836223c7418b330842068c599843901ea35cc2be80e115952cce74c840d1ce638b400685cf05363734312803f078e20fc7338d4307fe3a3c8d18d732352384c03e8b32a3530a6c6e6823f24d5468e2068e731c5a00342e7829b1b9a189401f83c7107e0ffc747804500f62ccc7098ead84824802599c40d1ce60a6c6e68e2d0c4a00fc8d1800d009a173c1d881b70c521f2c4018b3323523a0c75d805902393a8e0db80790f95399e74c8e2d1c8b080c0064e2d881a39cc14d8dcd2666350c01a8e45078a211c73382271c5939162068e7307fe3a3c14d8dcd257635cc03d8e450ba63aec2bb857b08fe521c75184831d5a4ede38885109ccf0a6c6e692bb1ae64ccc6a187e701ba51c2722c29b1b9a4aec6b993331a8600d471682271bed38b614d92051b9937de06e93b69b37366c2488ea2911f15ec2be952e85370a6c739841b111d0a6e7338815111e15dc2be9533111e0a6c2048e8e85373a642be92d31d06175c020829b08420f1c41f88470f9a203c6828d151bee017c2fd81f31c8a36a47168d9aa8e30264a38807b1c260234747488f9ae607d46a195371ce654d42eb857d00720a6c40a92d31d06223ca98953b0c36176c75d925905aa366aa9dd53b102954c60d18a898d0603d2447c5770afa54c47398d730af215f474c8a890792211c31980e10fce223aa9bc57d03ea350c14d881525a63a0c2018a892a6d54ee2fd81e11bed2a266b98e8f034610e421080e101ea15dc2be94370c9a2a22a9cc421099a32c2a9bc40d1d3154d62bb87950afa11fca9a8ebb290e3a8c248848302023ab4969871124a154d62538d9aa76f4edc454429b8536399e0fa8d42853715f414d8e830af651a214dc29b1cce4ece08e81e70019399e11b8d7327663a6414d85db1cce39cc02184091d1e10843eb883f10821f3442b8d051bee17ec02f861b00ea19cc06d8444a76715dc2be93b31ae654ce07795318d0611629d9c29b0bb6089c118823b1c2639743b48683161138b615e8e2c9ccf106c733429b853608a4709484d909a1f5a14dc29b1ccf08dc6b9429b8836020c9d982271ce60a6c7338e2c8537366c75d91a32352089c16a829b07694ece11a8e5ca34703fc07e91a2a3531a3434591a39c5a2d8c751482f8f4e4eca3a7d1a9091e468a0adc15b021d063618182970e5a1e8c356874f104620ac0c64821852e47240888821105d4f5e9d180d700d54d9e2a181ab27ad21be29c88bc8c4314ec31093671179218e43788628d8b1b1435e85caa5af4b5c343552f8bf20f729bfc15f26fd54660219518aa5b0dec9c9552b8aae165aa94c3190751549e2fc9464aa4b16d42e386c88c5f0ef42f0862ea6ff056c016473d8f7a1e7ca63873c87474dfc1d147358cca1cd43cf5523885e10c43c9819b09e154860ca852ea77710bc218878d2775191e0b086468aa31544293473d8e7a1d042e5551f819a10d2a8ec04b23e118be31785ca993b0b3464e551b8f7a1b8438e5519810a00b2a8bc04700e954460388144aa13141c5bc55078f62163a62bc441087e315a99dc1b12675500e1be9403018a1a7aa82c04500be01d231ec39b0dc61e7a054c63d01514f8e22780cb241601ae03593e2a3bf185430985caa05740ac11b82291e853e8e8ef81de9ef73dec16a82bf1f4553463e2866729a2530a9f1c60507c113be37484eea0630cc49f14f7b9ef60b0481854e18cce482ca708264a9f716dc2d7861ca9a353442289256998b1a7c1534cc3998a530462386ad1985202e2ea880a94cf53ec51a8a670d5e2652a7dd4c114621ab44c054d1a4d253ec33387c50b26) (ReplayFast.packedGroup 6 0x84c924831726ee328c35787730d3219443664773a0ee1dcc404459785220a3c06c93b923ce04d489c84ed015201ac99393d7037a0e7406183bb034a042c044939d157d0366054839d018601849e690b528d20f846f785ad0b721804134819501964cc400a8047027a4a3406c84590b2e156495885570d96132239ed05f03da40122cbd3cd01b2116423d85490b321e041ff852c81b33ba4a1b94930b2d02a603093a304b201d40218047008a02a497f8bc919d24d6c79990b5027a036477480e10e6b2b5413c8a9881b32f246748d2317f21044329879109923042054c06104b201d445780a90e6a4e0432680d88e6b09643268a7c815302a412c92d30bf222bca6380c307764b8c34185d90d02444439a92210e7a18b494892dc8153018412c8075008a011ca6383bb072e00c45888a7d179207a40f681e11b5a373c6bd813d0bf20c7ca32849d15361c1405452dda4e61d1ca3286a11d554b5634e847a81b31f141d5839701860184225946907c2036430091f30c921e7c91ad4a7066649ca914d35b0d0d48961869238a2731804376946486eb11549c04259a27209641ba828516fd0dd61ba8c19227309b413c837504b22f52603d0b5027a436212ccc8b04b12e9618992d48d0b05745d24259a746511c1ba946900c20f842d686010d0a0eec12c807328464cfc85a813d251a11a41e88bf918211a1603083e10c0237bca34825906ea511c9d180c307764fe42d68073072e4cfc8f990b524521a1460394948d0b0e5c0958073027a4a34085802d00fe348c12883a50d0931f60d5853725bd301e3dd92630eba1e7a1bac45506e91a1609580730f3e47cc6769273281a48921bac8af288e4e041ba8c070c9a09b48064375a88e0dd434288af0f6f115c91a4685873e4fe21bac39f06ea4fe4a2388af156917f6281928c86eb0e7c1ba91390f924e8c32a940886eb511c9d1947106ea0964271c0cd089e03d21bad3a3288e51c43db878300e601841dd868501ea0334063942328d20f842db83750c9a49aca30847108d20fec2b585fc86eb4e8c89c944728e21a1407a80cd28d20eec039942308e6031ca868ebd0f060e7c63e947706ea4b7490d8143054e138a96ec13d25ba0c6aa3bc39f05024032a38d2bb01d21e243c18073018601841dd84091d660964a34812b00fe00b40859461a51a04f485a53ef80e64fbaa23d13926b717e4971513999d244e29acc54303564d6289cd13927f1444630086e128c942d685a94bd222144e622a935a9e673ccc0f091389e673ccc0fb8f14a81b47cc3cf815d24e54d6e9ad8ce927f14d6e3de88af0d0e4d6c96948af8cca503241bc543115e0d94a7288368c5b18ac316879ea81350245e25419821200b2a04cdd7018a3aeaa01c7bb05ca500c1d4510d8cce44329dac6450b954dde9bb8c41051a2ac29d4cff71f0a0afc7d55377851e0a44551477383ee4ddc3b9539f8ca6190c2e553978ad6329a99cc25b273e0ed298cc78324794c2e94a85cb0c6247f27f2c40709810bc617894d49e233f940708f1097bb18ac318934093cb1e9c2a189e4951f2a3c5ee8bf09b3b16bc6ce4669a0620e943cf421b843619a49a052dd9cce043490c52d78f6a1b428abc7930f0a1c92360c6bb0d82172a656c37b074d328e6518291051e2b1a651caf5051a32b2571cca315c5127e9da849f1f7e126c7e6449f893a127c8ab4ca3851a328a943c785268148ee23484c4a1a72d84a04508d8dc60bea5fcd0d92196120c24a849b21a607b40f0908d212e2fe484d50d3984607dc86990dd17f24382611d017201e2fe48094c099846302413c8ca295831ef496b4a9b953609dc13a8ac0953730241468a9aa35308b48d451bb84d2482ca8151a9807616a28d1c2cf1f2d3ebe3188faea2ff09149f950cba196401c0f6906aa19707dc0f090caa27307b47955111a16a400c0f6904ea21b1edc3434bf597ea132285ac1f7216943be11c8b129f671e0c3c986869f5f0ed410f808704d13dee20e81829d9b1f5c14290ee9d9300ec03c80990fba1f9c8fa8847041616841e34ebb819609a2759c0cd0cca113c8fc4eab82561b8428384ec9d3306ac29b858e9d1f158c1c64e838c62091c68147358f6a1cd2542c1af150939e628585969ceb04a4a5d4e73a6160012733c6ed28312026404906c8ab315643dc85989caf185436f4e2983ba4a9403191fc9c1f4a040024dc7857e0b4416a8fa09b2f365c15e82cf2219365e7e682b71f5d35fe37192dc9adf0dac35687569a77052c1ac8176967f1f04a944b339d9a489a58dc1ab0a6e541c9d4851e8f234a1c365431f8f22395c18f8b111a2e371c12592ca8f230c7c5888197068a365ca30879102da05c45998d6e8f231e4459f8399072e2c6c58e83490caa34ea3c8c7911b2e0ae468d8e28967f365c1a2831f16220e640cb8397167e10646b7817f02da2caa59fcd97068a0e640cb83971d56060c0b88b2b96562cdc59f8b2e8f23365c75982d30f22383c6bf47918f220d143c48e670edd35fe6cb83450732065c1cb8d7f1add399e18f84171621383e18f841b16212cce20c8eaa863f365c73980911cce0f040cb8e751cae05fc18f816d1c52346ca2e8eb3098a3e4c1698b20863f399c73980911cea395ca3b8e0f063e2cca73ac399032e0e5c125838323760e12599cd971ce602441cc81971cae))) (q (q (ReplayFast.packedGroup 6 0xac2e0926929a2090c124837d1e32058c3a387c69eeb19347ba8a57087e286a7bac43d0882287a777c0270032373c77780b69ee3240c6d189169b9f373c777828311f53bbe3268e11852224826e7c3bd0772107c01085bb0032373c326868325e601d476e8c2d03b9373e6e783bd0772107c21c85c5005616cc01385c10cae4e2c777824504963c643a381631c221f1e01085b30b7600642bb83ad0f8e01d430d8edd03ba0bac1304f19877a0efc9e88527032a1e348fe4eefa4d238461488a631322273c3fb8a569bdf0ef41df85270f020eaa4f2c35913c9376e29b8a529b9f195432482831af70a444a74d778056008401385c10b765384111816303ba4ca40d1819b247a0986176826099730ef41df8dda99471cb49ac4c37a5ee46d2611c7bb06e60eaa5fccbf90a7a150c5244bf9923a14d448d4b03960615142a18a2a9607244c29f891c95e704ac2754ae382221ac49b14abd8f4a15147774551877a0efc39c8550953719bc1dd83bd01ae10da53fc3b9077e2772534c3bb077a199421b49dda38e465c24791d491eb1994217415782ae4f42457c3bb077a196432d8437141d13f627e818690d7499432b44fd90d6277427e80b5050e2502435d393015e239405a86af945e0a2c4a04669a706165e05a94ae89fb02bc472433981ae47ea191c8f507550a7e4d28da3144d084e0a581ab0f5a13e469c887d10f221ec44f882b0e6e48dc0ba82b30582500209ac317275903668f393cc81532a1c1468bbc805f02a406c88af06462bcc54d839d018601849358213005e18c414f91110f7a07843cf8135279a4bb47d792d300ea0cc48628507008e08d48d190cb17f2496209ac8af06462a6ca19839d018604d2191d26127ae47f214fc0d9115e02a41ce80c3042644443de879f0c5a2bcc54d9433053e04d69eb91e7026a2b8c111833903490a7e01780d9115e02a41ce80c3042644443de879f15e649ac03093cd0da64bb47d792d3032a033c03a8331216a010c0bf829f1e6500be06c88af01520e74061821322221ef43cf8af324d62a6c030860903da07dc34393e300ea141c7558013005e010c023951b24ba116c354831723ce48c461192611ee2401c78a8bf9200205bc81885cf1ce60ae4802421395e649ac0548a9b099603644579433073a030c03083bb042616b42db85b90bf21804302921329c21b4c97690b504321c9c0ca819b00ea04f46038015005e010c02384ed1e66432c5fc8abd064607b40fb85cf0792210c43584fd0dee4fa480b43238e4e42d414f81e1046e3e5c92c82d50d96438214fc7271f120a7c9c9905f047205b4581828d14d10a7e334832284272bcc0548a9b01b222bca19839d01864c849e680d7264e479c3189139026a2b8c1118c370152036445793210d5e2bcc9e691e722722a6c06b9433026a0b6493583bb053e07dc1008a7f0b2e3c6c924813d1e0a3c642768f27042632e47964a7f95364c849e691e7026a44e416c80d7115e50cc1dd9041249204f47bc902f09da416c1098cb920c1165e06c80c3115e02a499093cd23ce44e457993270c622a6c06b943315c6088c09a926b073a01841dd82390b2e30b417882f7027a13b41098809171e0a3453f429f95e64b8c9358ca3053e35dc82f429f846e0a7a6bbc0c30152036445794332642035c54d93cd23ce44e49938af30c622b8c111813525c649ac1ce8239053e3e240b68d7705e2489a6bbd249207a4ffc15c8afc994702a406c88af26421abc9718af324d63cac7ab8235053d1abe9e691e722724c9c06b8a9b2866030c03083bb00861aba61bc32f03490a7e0fb8af301524c8499393cd23ce44e454d80d701b222bca198ae3026a4b8c1dd829f249204f427682131aee30dc1468c2d171d0a7e31882230776489c14f93b4986f4c8499393cd23ce44e454d80d7115e50cc09a92e3018601841dd9249027a13b41098d770b2e29fa595c36516552cde5958b37186d30b63e28c11862648f2588c34d1dc92bce32680d8957b38440c04a9ba7724f34a3440d98152036430f85f925a651949e680d70cde4c7c54d936915792a6e06c861f153633a46eb4a9b81b2187c2fc946501524b4c9e6931f2222035c993866f28b616d454d4ae3818601841dd80130d5f165ca3740d981521abc06c4abd9d56492c95e4a9b818601841dd859690131dcc1688d968ee71dcc7c582bb1ee91dce15c82d3207d165e09a839d0b2e01cc90c91f3027a0224a0c936c8da74f346f782688d5f0114a3780cb24d64cfc2d69321264e08fc9d24323848a0e32109c6990bc24c2a06cc0a901b201ac99382072772479c09a913927ae06f41ce80c30776084c09e936d034a0bc40a4810901124e7419186518ca20a3c1488abe8ca32b541468c9686470a5428185050a0e04f42799349074e500c3d083450ca21abc3698cd9035e321c19188311102537c67046d395e62bd455e8af706461cb4355853f0da51abe142829115a60d145438ad7156e2b641bd86ab0a7e5334539465199820a44566421381b24ee48f38135227202a40359327261a4f5c06183bb09da165c61682128b2f0e7403981a50216022463042138426165c06c93b90c0a06f41dd8dd715c61c149cf421381b24ee48f38135227213b4054806b264e4c3430293d7037a0e7406183bb08fe0694085808918c24e740238dd70286) (ReplayFast.packedGroup 6 0x1c4c7ca81e71fe91f562e285b30fa926463b38ff691371e9c44d45a192fa168410585c50b66009c2e085bb077a0b3c7f587d7107e47d47c488fb13220d441ae855104c2275c4a382211a26252429b91b3251243d27c4c6551f1224327f5c3b91fa5255e18b82a88fe30ef41df911f223a145488a45a184160ee41de87f10b4246143eb8847101e34541678fe08fe30ee41df918f0fae211c4078d15059e3faa2d0c20b0b4225f416882cf0b8a16cc2b285690fab1b447fb45a182ae43dc1dc91970fae211c4078d15059e3fca105c0270b820ef41df907b2112082c81387d520b61684497822104460984323835f06ba251c4ab88fb0a2a15a484845a18faa40f482d83bb20e60efc84483bd20f60ee4833903f1e4e168486243a187420e9c4eb45a18fba1f9c4248847078e168403d83f10fe2401a862c3bd20f601ec5898f84a07f082c1239026a07b0ee4833803f1f091f561059027048a24fa105c3bd20f601f431487d51026082c129825525e240423eac3bd20f618a403e83bb20e60efc84487d507e60fc428a90078842424420890809de7098411042df85be09844b1802b0042009c00c8ef304da528a779c2df13ae3bcc1b7837b06fa25f44dd890d1416401c80088dea00f02c407c843908a61fdc4ff4ef385be09844b189d727262e3613c8a0286970a1c46f42df9bb60b7c146828f05024bc446f8a03127e4cf4065932b171a26ec486834b048a416c0fa8ef2a0030a3413b826112c53e261b58a0a9e3327b458788de9c6335dc4f847bf8f7e1662708c76b0da1376e2d9801903990b7ea5681e105bd365e3c587810e4135de1dc83bf1f26466467dcff70922472a608c9b51b4629125fcc439087a2b1647a89ec9577154401383b90ad202bc653490789e64fea225c44b11eb0eec1de88f4904304ac78c4747889a2c3a2e4c451022d1376058825084c3172413084dd0e8e275a3afc907124e359448147478b8a00ac3a3938b0556032c1ce80210b66009c1dc85bb00320ef41df8ce91f2e1b2c0e681dd25da21fc13482070f0a1e643c683ab247a0d1412182fd245e04dc09e81a5098a058c53385270a621d7c55d8c508ebf38c483b875f1376267c486882114152aee47f8995299a25da3a3c86b2682032c1348747004216ec0ee8a5f86263e5c19483a693672fe46ed892693230dac1b3895690d733a4062475f945e183c5184747804e17041c58223250e0eaa2e4c4dd04c2275c2a8926306e6009c2e08d2304464d043cc80cb26ea1eec91e839d005616ec0b182eb034914be1b3927089bb09844eb80cb004e1374a0885c909ba009c2e0923f0a5e0dc411180c5268114be065802709ba504401085c10b760eac1d387851b524d04191822289bb16ec6568313019650545c68785256609a2130c9d704c2237c26e852f0e8e1d7c435829113210c8e1b8832290d70b642d985c500560aa446f886b038a35ec1bd94150f82499436589339b8e365a435c2d90b6600640e685c500560aa4435817d0ad215943688773055e0c64533906090d7008416c85bb03ba16cc00c81cd11be17142b485650da221aca0a87c108224a5c5338ee901c23cb2435c569295d1d7e46f8e110e8f0b643e280210b8216ec0ee8a5f004216ec0ee920b29a2237c54d890f11fe247421e94d1123a4e4c1a291eb05fa066c2988ce912461d1c56289271a461d7a3a3c3bb077e13cc27c84eb122d14be26e89d704c2237c298839d0b8a00842d980270b8216ec2978abb10d624cc1b8837b0446195c208866729c24ca42a9938103461d1c91082ed85da0772499c5b3003230448f78933062617142d989b512e60da459f86cb13661ab40e2906098231714015938b07560aac60887c119f654b47c48d77062626ba7c4c313135535de92f887b112a0c4c4da899913661cb41a9929a98233e5c4b94933862624ca55dc5c50056240c18991eb15764e2c1558f969577248414588fa8a5f1eec9328c11120513764eb82611aee2a6c26e938b11be3e240d385310b8a00ac67482ab0a5e3e5c4d189b3136a25cc4cc87a30d5a1cb41ac8ae30ea2269445988810a96155c4d48abb13553e5e189812926320bda297c02b077a0efc0a4814d029627244cc852f062604a490f4f8980420b642dd81dd004216cc2dd801919d2073403a8f758c3a3b7278cc3bb077e141427544dda95e199c3e285b30b7633a430e84dc9ddf0ef41df89bb0c8e27ea6bbc9d704c21eec6bb4ecd8f7648f26bbc76d07551d7e3dd80270b820ef41df83ab06e61d7c1118d772a424ca26f7cd2313ad373e4d58da31475297ea9691e529c1098613088de8f8f426415e912684c3275c13087c691b7236c52c87b114bd236e3d587ad14ad21ae1d391eb0b6617041bd865684c3236c0ab85c50042009c2e085bb24ca21ac33387c523ca48f4111874729c20bac8fe81dd032a068c130486b91b616cc2e0886a91b702d4a0a878506f60e9c01085bb11b609a418981dc8f8f275c6e78027003202dc6f787c71dde024478c8ecd0caa376e6ed8a5a9d9b275c6e78091004e006405b8eef0f8e37bc78c8a9b1eea4e2c32684590772462c127824d0caa459c84189d314c60d447664f1995363dd49c58bf90c9a3e226f7cdef04863c627c4c1a71f1234ec14889ce9f131cdc43d91b50522295a3e3cdcf004e006405b938b0b8a)) (q (ReplayFast.packedGroup 6 0x191c2a689c5148a1cb48e487a706b220ac45592c30d521d420bac09908fe08341dd83bf02ea0ebc0bb818f099a3c7c1678f0a831f3c941678f0e82ef009c2e083b9077e05dc2668f251ebe49641138361045e09841108f3c82ef009c2e083b907763d6c78f9259045e089c1b08ef31e7105d60ba816d08fe171401583b907760ef41df818f099a2cdc7be8fcf0476175c687835d05860aa415589d702ee3ed20c7c47f02da171401583b9077a0efc59b8fd11f0608ec92c835d05860aa415589d71f6e05de3238315149d05d623f83bb077e156c03d80bf00760f1441f884910b60fcc1f785a702ea456c210841122c905d623f84cd08c603fc7e040bf87720eec1df9151099a453204cc20d02ea026452c8a1b153625b459f89d7089609f452b409982ea0bfc10684250132284c54d8969077a02fc4748eb304fa28fa05fca9b04f625a204cc20d05fe05d42128b89013227b454d8962813306ac29884f304f602641ae818f12fe02fc06688d0817f1b0c1dd83bd086229a421b84390f26196467b86090cf6280a04cc177017202fc1d787b30356053429883bb077a09bc13e842b10da026496f8439086227b204cc47f0a620ee404c43af87760efc7a684cd1ea502660a6803701321f743f187df0fce21249088857108e147422283c5075e414a215c8790fea3a644f9842b168505de0bb855b0f660e3c0d5814d0ae209bc13e87ff0fa21cdc43c89f316863a6403d842b806e02649de844482ef0eec1df84d109aa456a0bac47f05fe0834298856302ea05dc212c9d7167e2e220bbc17713ed108e1b287b30356163c43d92c3112a1aa42a743af8f6606ac96f933b059216020bbc7b3071e06ac0a6857107760efc0c7855b02ee0ebc8ad84d10a361f4421193c8875f1de421093c882ef156c1dd83bf02ee10ac28d915a831f0d941ae899482ef063c3d9838f035605342b883bb0ab6108c215933b03e641520bac14d075e0ee41dd8a591476230c52d872b10220e3c0d483650ab610943fc8833197e05d40bb851f085600dc07f9055229a030441f8e12884b0d943d488b30ea5108e2ad83bb077e1084211842522b60644267888890232cfc4eb455b87760ef41df9159099a457a17fc4f3132108c632e8a1e841b13cc4c8897313e213cc2e285b3041a1bc4961876b0d95083610682fd09e617142d992c30ed61b2c11892bd10220c641a289d705fe28e452989a92796208c41a8871299629242ad891a902325f410684f325861aa43b585c50b661b2c11892bd05fa0d1418c89d710262094522881127952096298948b0a9e22c445a882710764f2ca658a3b0ab6245a409c531136a522c2a789ab116a156c41d94cb1205204629888251046225441a88710a9e155c52d454f8e561ea43a842ff877a0efc323854f070d08c627992c30b8a16cc3b586cb0056255a106c97d12e613cc2e2802b05fe0aa41068135148108362e2802b05560ca418e83bb102208344098837107a08c47a382c91e1520f61dd83bd1fb60b2489d4837a1c60b247cd481387720eec89982c91f9d08361dc83bb077a3df4831906f203e3c7c01f807b0c5208b41068813108a0f12408c3b9077a0efc2668811165641947c19079204a20dc41e4b2b87720ef41df82c91e1e3f447ef8f9d046301ec01c85d7046218a41e49479107d20de41f884926861084208907e90230ee41de83bf227a41247a490e5226a01ec1188629041a20443eb42ff92fa38c4279897d0aca290459592c30ed6291435492bd134e245c0d58ce913ae0bfc41b4e3187760efc59b8e11059243e426690fa9c230eec1df9037099a40ca59bc3bb077e3ea42668fa49657155c51d477990da15cc26684d50ef126461dd83bf15e525ce1dc83bf120e11fc2e285b31c21251e1058947047608bc79f49478faa082c7938233204d250611482371e7d22660cc879e905f25cc6d189848fe307cc0f490108fab082c11392f28417376c10545a182aa0cea1d0c345074115865958b368aab33a44eb420b8b420d1410585c5005616cc2e083b90b760ef41df87d5113215841bc838106fe15542b482ab125e25244a389d70fe20ac491c8533105e250244cc5c50b660ee41df889913221b4244cc3b9077e226471847d58b42082c2e285b30faa3e243688e309f13168410587d51c621da42d047d587720efc3ea8563105f1da425f47d58b8a16cc1dc83bf0faa12fc35486cb2562282c4ff8345121a06ac2a1882e8fab17142d983b9077e1f5436584c48fab155c2a583450b8a00ac1dc83bd077e1f548c2918f25861aa47e98f89057a0b248878957226d3e2647f89951312263428d93668fab11fc1dc83bf0fae496441f91f5098a0b7c2dd87d51f120ac415e8fb90e260c5c7fa92b303ce3e527c4c2df0b763eac16490fd0e260c5c89092b303ce428a3eac5c500560ef415582a9063a0ca418b87d505923f849448f9e8fab44fc94490e68b43082c2e280210b660ee42dd85a122a61f5c423880f1a2a1f547c48ff70d963f1c15e82c9220e44ac6d4871321813fde1df916d077a45842a8856322e614547f5c655128d3e261df916d0772454c2e285b30da23f1c2488655128126462b284c08fab1f548bb48998aca12fa3eac8991f8d168610585a112fa0b441678991059e0b443ea82cf058600842d985bb1bb24b0c7dc86911b52) (q (ReplayFast.packedGroup 6 0x84c1dd83bf013628bc52b8a4d245a14cc51f8da3135e02ec1308b8d12dd02ee04c830724720d2432a894e8137236c109809b1452292404c80bb123606ac2a092d110f61cdca8089888177048c1448fea8137026c4ff409d88ba137a04dc8db140e084c04c809d11be10ac05d865b0cba283c4b2922d0a6609842128307219221f433b809a8177236c04e88df140e084c1dd83bf017610ec05e811f053f1b5c36c829e823f1ccc2b883910132201449488791226320c2b484fd06fe275a05ec8db013a237c05d843b0e6615c41c88a07013248b4299858910f2201436a821307760efc92894f513ed02ee21587330ae20e4450382130132283c9168533084a1b64402892910f2243c2c48439157502760a787330ae20e445038213013206bc22091d110f2027436b858b0175027604e8a068177201432d865d07e6283a04ec571013a02648e8888510f206bc1dd83bf0b0219c440286d509e2047c40080bb017a163a338c65b0cba163e2128a9b05fd160604c91d110f21b64402865d12c60a4c13045738cb6197c4b74563891e3d9a2a6c02700324d4c99a84d18caa02da109ca07042613444fb433790b63012192c28b12410c8632a86491af5084e109832100560084013801911be09f432a94a284fb09f4138896284fb0a1c130421386420c94109864913fe09f4501421386420c9410989fe864b1ee49e3421386421eb42a680990b8a00ac01385c1077216ec4be89fb064a243429b8bab04c2275c3dd8d23127e08841b39243042602444dd85630856329c1b990db25420a6c22a92ab05520ba41728671066d0c964be83b9077e159c26386a9024606c418683248ab71eb469c454f90b6224c981454d8a9a32e2190ca0b0642281c26886d713ed146e189851e875f0d7c186887086430ebc4be8099044e082c28589ff0f4e17142d986cb140e153c451889d1102225428d84390ab6237c19091d1158a280a2adc4390f4e0ee41dd83bd161e02c420f864d0a6215946b794048a371e9c04c83b9077e146c2c4454f8132523c17e830d0606275c4cf851f8b8a00ac28f420d877a0efc402943b0e56083228fcf97262a0e9a28ec3bd077e1cb439589770c8e262227bc3bb077e1b5c36c882e875f16cc2e286cb07720efc27b851d06d60da41d788fa8a3b009c2e0851d04c208844eb83450b8a00ac497835706da25dc47f815527fa0cec3c082a906260ea228ec35f06c624ba27bc4f713ae09842d9801923de171436580210b764b0c28e8313027a077c7ba451d93ae17042d991eb0cad13de2e285b30d9613dc28e8281013217142d985c10b7625244979225129514761dc83bf0a3714c426344f787720efc2858557097d13560658afe884717142d985c10b76252c211894e89a3140c4c844cf87760efc36b86d91b9d12762b98571147110ae1dd83bd0e8d10961dd83bf1346368c509442392560e5432e88890dae1b644a243af8aca131a1c7c64713a50d863d6809907760efc37f884f0db2304217fc3bb077e25646d1896882ef0eec1df86d70db23dc204cc4f313220262091d26513ad026609184f3013205dc3df89fe82ef0bfc0bb89f68247026427983b9077e130409142ff97120efc2798099077212fc2e285b302a615643654099883a026213ec3bb077a10e421d8b0f13d905de50384f713e105d60c98142824727dc27a89f08133376c0bb80990246132c0158021004e00645c4864d19d2528c14089d68133048c501809913fd02fe1c7839504c225b204cc12302ee026414a827d0f6213d42b984cb171227c495e85630aca152c4cf8a0b121a27ec1c986db236a06ac3958879017e05d4402427d87760ef421c843b08823c62106ca490c8e272a0c7c65b0cba286c54d896c82eb197432c877d0eee13d42b9853109e60eec1de814d163613443e880b9115e10dc2b18a2312ca108c13040bf8f6210ec32d80be824705dc04c82950ae615742ab855f0a92282c4f8890d13f6487427b814d10e6281c95e8117133e114c22483930246237c4f681a7017a200205fc88911023a6204ec29304fe05d204cc2ff13ee02641068425031e02742b28563124d027604c820d084a027405f891d04fa13e449140bf841a02642128565031d027605f83af0076156c03d818f08fe159448e84f912460f1459f884713ae1f9c04e8287012d063e2e285b3077e0d84215818f017e27c424d84830da245c21b0c36109ea15a448943618ad224720c7c361031e13d427b8a58831f0d843a4818f146110ae52d84f514690d8659f89d706be263427a8360831f13cc2e285b30de213e40c78a2a884b157c4864361967e275c1af898084fb2cfc4eb835f11fd026604c817709ee27c42ab809902ee13e427b8a2b0de2158c27985c50b66063e36592c282ef0bfc4fb417584c225a204cc2ff041a02640c78a4102ea155c513417582ea09f44084175877205d40bb8fbe84fb0d942ae8a44831f0264106818f04fa0d844eb43f39536259a1b0c3650aba282a13ec5c5005649b413e836106260aa21b0cb37059e384213ecb3f18a1063e04c820d0aae02fc4f88177877e063a04cc2ff041a0efc04c89f702ee02fc4f8818f82ea120c7e2417782ee28c459f89d706ba26020bbc4f514b22cfc4eb835d131905d61dc83bf090e12748a8409985fe14c427983bd077e02640ba8a3b1472) (ReplayFast.packedGroup 6 0x10bc36b865929f9048e1098a67022617142d982130d9208c40ab83bf0246473a0abc09b04260ef41df89b316060e3a091c43902460a7c2e285b304261b240ab8421046202642448a7f04260eec1de83bf069a1442118c5c50b66084c364809b077e20840be8a0b1dde53144fb417d8462281a0abc3bb077e055c250848f2349055e1dd83bf060d044e091829f087217142d982130d920eec1de83bf02260a240ab93890b361e14217817d08420c1e8d38489235505f604d8307137d055e089817d02ae17142d982130d92281c1dc83bf0692520c524434daa4627b21a4c11302fa0a240ab829f087217142d982130d92026c1dd83bd077e14fc8d591cf084227b447a8b0f2a46507c22088d7060f4a7ca57417d88720ee41de841f015e0c1a089c21314ce048c14f85c50b66084c3648349069a00fc1dd83bf234e108404c91cb02ca16cc2e083b907e63bfc09e8d4d02fa3dac03d8113211e03841d0809722e21f7c12588570cae19cc2224113807e10843eb884d059220fc42385a30f9a1fcc1ec8009022505f61df817d074245c21f9c3bb077e469c02983f3083a3daa1f9c07b01be1f621a6c5c50b66084c36483bf1fe20d262a9855f02460a7c2e285b304261b24248834907e611741a64349877610847ee412382460d242a9821314ce17142d982130d920ee41df919502460d241de84390776460c1f9845d0abe0d361a6844b13d90d3610989ed08720eec1de83bf0856548c474834d14750fce21c821307760ef41df8a170abe10ac2259523149223b41a6c441283d0d26091829f087217142d982130d920ee41dd83bd077e055c144919d2306465428a8a17083e112c2cb4307816a19a447c94af17f2296a091c29f087217142d982130d92281c1dc83bb077a0efc091830706920d34355892710c214ec8c8918108ba1084522952314450d361dc83bf233a465428a891b0a8a21821a4c5c50b66084c364809b140e0ee44e989c90d5614e48ce43078b8a16cc10986c90136281c1dc83bb077a0efc32393bb13a626fc3559182824717142d982130d92281c1dc83bf024608c48ca4123887217142d982130d92026c1dc83bb077a0efc091918303be15ac32389bf139610ac22582ff91ae11044e741df8136077a091c2130136281c1de83bf0d56274c3238a530ad61174091429f8b8a16cc10986c907720ef414f8a6723110a7e2e285b304261b241de8289077e46c42488fe28513084c53342318d56282a0efc821035f27dc22e8eee831f144c777418d87720ef41df9187235e123c8dc414f8f5a162208fc099077a46b48dc8593236d02f62e2802b05524de205dc3b9077e02f204dc09b02a2047a04dc18d140e084c05d89130d5617142d9809b0d920c7401583b9077e0aac47f83530ebe4afc7cb8386823f063405d809b063a281c10985c50056047c48e8913035e275c15588ff1f2e1d7a08fc18d0426047c0ab818f1456292429c814e831f047c0ab818d140e084c0ef8a290a6a063c4d28d651301077e503818d0b8a16cc109809b0d920ee41df86ab0a7e4b1a08fc21313e214c42a9811f140e06341dd83bf029e077c36a921683bf14c40ef856f0d561e8c3968391100a22ac3a641df835e275c13086ab0a621e8c396809907760ef41df865903be08c4a9184370872066c2c484f110fa21ec3c1889f112a53e43a882fd068a0ea2118c573046225920efc1af13ae14c439681df068a4e4a0efc7c50d561e8c04c87511162227ca7c82fd247906be39681b11621053e0c68a07031e26ac6b2898c823f063c0c68a070132047c0a78a3b099e29244d5818b813a218c437414f831a281c0c7811f035e269c6b28984823f1274503818d0f461cb41c882130132047c5158a29144e2694144814f141e062c41c88890cbe259c130834d03bd063e503818d0f461cb41c8821301320eec1df8da3093a063c08f8a2b1452289c0a78289141e062c41c88890cbe259c130834d062221c20c5c88110ce20cc2c685890a42062c21084e08513026454d842b0896259c4728a2f23a2197495a418f87760efc6d1849d140e06343d1872d0b8a16cc109809b0d920e441de86ab051228ec2678a4910de117441991b1234e2224214818f1436112c52b4289831a281c35583bb077e368c16c87a30e5a06bc51c814f05120d5c7728751036222ac130882b26f60bfa144c2130132144410541af893a0634503922d035e0d4c4c441afa45a1b5c35587a30e5a3b943a881af036222ac4768261287610ac4b5865f142d077e1838870831b026c50541239042291205dc09b1416084c05d854513e102ee1ac8a070f461cb404d831d042602642e2802b0176047c53382ab13021d440c688b1134a227c37f830d1f2e275a05dc2130b8a16cc04d86c90e5a281c3d183590d5653343a888b1113e02649b38165063a00841dc85bb077e4afc1c3838b073e098405d851f075a077c594896c81770e7c13080991aee16cc1dc8019077e0bf409e87011d8e0734978860925c1026e2a88213013602ec99a84510246239451786af052637ba091c09b017627ec0918a070512114429d88210e6615c41c88a0313ee1eac32d86d7116e22f2144c09b02a22432091c9ed0176112404d40bb8176026a08fca0704260eec1df829e817b3d742b18f6281770ee41de855d0a9a107a04dc649140e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dc55e86551485062e4b0949f286606f49e681bf24c2098c05c87930d4e0c0c0e081950f1a0d0c0cd87850cb2171c014801f0a620c1c279859326a2152423d83210646062c20e8190831723dc46988d511d6238c0c588e6864728844d08a0d142226f40c58a1483230c8c0c88901120a2464488818b124906460c889c7132e27044e689d107261b6c3d294fc832306ec2da85c3037e195c1288345032226b45258a61031628b20c8c1a7032228cc5288621132506460a58391034e15d439687a51c3a22cc45588550322201426d842c83171b6c0c54323944a290c4e18915147a28dc39583590f4a052c0d38ae313050c863c99514860f10442ce43038f0a4c9217fd3e71ea10b7e0dd81bf05120a7e78e822d20390a2611482371e6d09f60e081bf06ee422a130c0911dc508c605a8ee282c306ec0df84dc804f0584013421386321b32106c019041a01c49ce80a32755083600c80f901ee0324051420b87024b3a0efc7570ee21d520d7c29d0685063e2808b78831b541405892ca82fb33745a4853d19a105de3c987850e39055e01f80ff0fa60f220a7cf9323b6241c67d412380321cfc3a191de823f23f44c58537130d044e15f880a8223126c2429190817f125c24a84812329026629d85450a82342a049cf5122ce05bc7e14027838206fc3a28342804306a40d388d88033006414780be803340040138111004216ec0ee85b30032186c04981cd2169024e04c8027200204440498817041604f40139001022200842dd81dd0b66186c0894111823e044405f411f804216ec0ee92ed0126275c13a8962812733a404941138032073476e40bd8f7a5162015c2432061009e04980bd0132008401385c100320c5c95e8d7f0252280c01582df041601d411392f1267a032c11183351c8100ae04986e3062e4af46bf80bf07760efc6d180bd01321714015850f0a1a4bc433389ff13e20aac4be831d177206bc5058e3f0e4d0446140864d119502fe2aa8092817b024c05e826125e235fc4cf830112f902f6185897c8177114c5c2409b8f1a1dba049c093121a02fc04d8655127d026e04c8a07022227fc04d8eef0ab621ec39b81ab042627c429d814d0a5e25f2049c093017e026c95189ba81270444109809907760efc04980bb041614446d180bf0136195405e8936817709f446f40938126231c05f8321118e02fc32483248127044405f8213012614443248099041602ec1a582608177009c00c80990416089c05b87d5017e17040c78221128e3d541b988cc8127044c208811f0226044410985c5004e00641dd83bd077e548ca1b8123016e51d40158021004e00644f888df2946024c05d41238caa02fa08fc649017d044e05f811f0c92044a08fc027077200641de84d1083d044e08884591536237c501827f12c5044641081110136084c0d789f0822302fc04d8213005600840138019077e4cd42ae89f11dde237c0a88655016e2434a51853b01263da205fca0b0462281c0ab85750f461cac04c85c50b66084c364811302461aac05f853902ee390c4558289023e10a440286d90222053c8ea81df133d053e50381570aea1e8c39580990b8a16cc10986c90226048c35580bf0a7205dc72188ab0512047c21488050db21b5c08884112382077c41089a6817f048c50386ab0f46053c0ab8575022617142d982130d92026c1dd83bd077e272c05f84cf0c8e292429c8e4302fa22ac1068429031a10448d6411184621cac088423181363bba088c231013217142d982130d92044c0918a070d5605dc08f8157051210a43d185750ea222ac088880482ef3ac475c85931d39044609181130b8a16cc10986c9140e02641dc83bf02a213dc0bb8d77258e04442c98fe8851302641dc83bb077e1d3c8d58593234108c60918a070d561e8c0a781570aea026c04c83bd077e272c05f84cf0c8e29243958751116222ac44f820d29f2197c4b68261061a26320efc1df068a08c49d389d684630d7c1b2815111fd077e1dd83bf1b46084c288417da35610448d0414f83be02645038113024605f429f814f10f6225414487ad0a3a1d320efc099140e044c091817d0a7e053c442883b10fa227c144809b0b8a00ac1de83bf075e275c0ef82a90462266432389a927aa0c8c48142318db20c0ca7c41df8132281c089812302fa14fc0a7888510760ebc4eb826110f6225443e889f11020a243d681570aea077c3ba830f29f1077e1898751068a0da41d487c50a36108a0bec2890246044c04d8a0701320ef41df89d30c8e294c299814f10fa227c1b0830f1329055e0918a0702ae1aac0ef8a2282af055c0be8a9b046225b4215844b11e209fc52b423182fa048c089809b140e02643d681df0a7e053c43d88951c863bba0efca9b12e210ac22588f904fe298a0c7c09b139e256c13f88d682fb055c09181130136281c04c83bd077e288c4df8a1b0f46191c29f814f142e21ec44a8e4282af055c22489ec82af208409181130b8a16cc10986c90136281c1df8a0b035e1aac8de4123842627c2089c21313e2055c0ef81230226084c04d818f0ad5055e0be812302260a7c21c85c50b66084c364809b07760ef41df91a70842055c2b58647139626fc47a8b0f05fd055e5038a0b0f460eec0be85c50b66084c36483bf234e0a7c2108ea7022610e404d83bd10423bbc4f6890d13ee) (ReplayFast.packedGroup 6 0x10cc03540018002002408c446381fe118a28ec5bd0b6a187228dc45527610cce19983868a131e4c3c2871e8a0317ec30d430d861a2294a1e401980322b0227ec01927dd13de00c930a89c3006436044df80324e7a26ec01927a5136e00c8e5689a3006436244cf8032546224ec0190c81126e00c937e892b00645bb445d8032318222bc0192741112e00c86de885b00649b7442b8032477a214c01920290b8600c82e0884b0064676442380324e721f9c01928410efe00c9292877b0064a1143bb80324a521dcc0192521029e00c80a68147006405143af8032484a1d0c01924b504c600c8130872b00648f64133803204ca016c01900590e4e00c85ca83bf0d94a65937d03bd0e461c8822927090e46811822d1e450e3e78382d51e850dde80c8f2c86db1a84291847c86d316d42e386cb19d2027413a89d4822700f4346811286c7155c73c4361940a27f427c89f486b3207442c844486af009c23e434d90ae11121a5c1bb069306f485a43218f1a1a1a183c19711310b7e0e081bd2119044624b811085bb0e7c2b042ad868a2022150c0311cb90a2e3cd873084f73a6c00b41ad8b8e06b20d7c159035d09ce3508d5c84df345c68f426182120ab20e3c5d7038d096618994b8824f049ca8842578dba452a015c0830055095600c8253013a4bd2118c227161908263d392e6835b1b9c15041618b8e00a4954814f13dd052604e814904f609fc4f141499836027208bc0cd23f1008613d809c802f005c931809d1d4a195400bc025002e00841138117035a0a2c0a4853102c250bc2da85c30042089c32b4161835a05241398161041224242a189e084130084137809c835b045c0108349004205840c5c09d04de09c446c4149829200840b0809d031609bc4db418b822e008404e81bf041243c420e82de8293008404e826f031607040df833b02aa02440b0890904e6009c4ef853d0696266c0a4833d0f021ca408b809d072a06f420e84150b36442487890c313c20b7412b87a70b05062e08b82df0041045e1398021044e05840e081bf06c60db40c585a1121100860b081ad00420c1c4f48939136e045c1a98978822f3b8c0b083e7013a094c00f81bb037a09e413b89e311b23acc4ec8117200a07d47708259110642ec21090be822f02740dd81bf04aa078480e402182c20274752802102c20c1c1188908804306b40b0802102960c1c4db402182c206b40b28eb704e600840de8117106222cc18389b713c21cb48e487a70356150c3a8826112f22eec356899b1afe279a130c2c112f1045e3fc8161035a059475b8273004206440dd81bf060e278486892788043058404e8ea504e605840d6802101af0c1c4f1809d04a62572010c16102ca3adc04e802104ea26da010c7c302c206ec2da81bd0b7a0c1c0108261022e14c42a2942f13b6531c22892fd01ae187208bc321069900860b081bb037a16f40108457285a142c08b89db13ce549497186ab27850d360dd81bd21864174a1781e5298e3bd2190c14b1a761fd443685210a92277a183c275013906b60d68273813a058413a89e8835b07040df833b02aa05840d6827312120d7c47e4297807637f2139c161037e06b40dd83651272094449c809d04ee02c446c41ad82c2027413981d3035909ce1a5809d04ea266a0d6c1bd037640140e090a1035a0af47c641ad82c207040df833b02aa02740d68275121106b60de81bb200a06fc84f831d035a430c2038417217a42e494488071a2906b60de81bb200a07040df833d0f02009c29885430a8a14f452392590b36103485c41919d4a02720b0c1c1037e06b40b0827303220cf43c08306832306b40b08273013a0c840e981c1037a24d40c8892d052e4282190c1ad27260584191832084e709cc0d6939302c20274136894c869707040de81bf067a0cec3c594dc869302bc16f427384e60272190c09d135a09cc49841ad864a193459f832316fa16d42e386cb038206ec1a4832114ca06b45304321813a07040dd81bd10124f0c3568dc7064226c21a4c09d04f2263a192cea101390c8e0e081bd17490c860e99004860f02742e381c1037616d40de8955167e0ea44a886cb125a0c4c356893103a6429486382b7202d0c0e2da85bd0c350a2e05b82de813b25840de81bf10fe02720c8c191125a25d41ab8992832306441a98369126906464aa834f13a102e60959508813b258405c809d032211640de81bf24c106464b081bd037e49840c8426ba90a0e0a0c8c9610172527c135828b032223cc21e8a1c851716d42de81bb037a186c774426b92c2527c04e8a55052223ba0c8c09d12c202e4135819111dd09ae04e89610172110421f8a18832310ec470418b927227a41ab89b681af155c28485948173035c337826a813b05444b09433037e06f413181950f1a1e149e685c7005200942e18303013a0fec2a4852b0b321414954409d92c2527c46e896128661e140df81bd04c6062c3c681950b3213cc29687930d4e0c0c0e083430172242c4ce86db13f227bc4dc809d0a76218c45e40b992c250cc0de93cd037e498413180b90f261a9c181878503161e340ca801f033616642e380290a5a11ec19084f303820d0c32c8a11144a245451e8a370a760c1c0c886550516250a183c915034e25840de81bf24c228f40e08263032a50cc3c683431386527c01280170122)) (q (ReplayFast.packedGroup 6 0x266324809889034adc1f4c3790e26176c36783790e26377a1f3c1d110ea0f560f88d2085270de42bb857b0526123424083d5276e36621eac293091a1fea1bfce231c4a1084710429386f2521c1498e6f09463652149c379290e36541bc94870be2221a059c80d1af90266059809905262d7a04cc5770af202641bf85330a722dd21bfc5790aee02645b7853f16d10de605985770af20de41bf83d507ce02642a086491a110f9e2bc8b4687ab14cc29c853b16ea19245b8437f86f215dc2bc837f0a761504668437f86f20dfc059857707aa10ec5a443d58aee15e42be8b550a662d4a1bfc37f094a125a1bfcda11d3e128c2068e7a86f302cc1498b5f0caa19241bc8b5b050a2c1a1bcc0b305262d7c32486550af2217c29b8be1050a33c2149c0b30aee15e4149946316b10a4e2bb85790a8614f467740b38a6215dc0cc857d030202bc059829309320fa41bc8c5f18aa2aa421e862686f302cc14983e91d260f5429882d516ce36fa149c0b307aa14c40cc8181290e0a4c24684a31d16101473742938a6206640c0856f16c202cc0578577082a10243b48bff1d1236fc34d85710ac6317a059c37f06f215cc2988199030202bc0598293044e15bc2bd85790afa0f9c23a855d0b62315455491ef0b010f9e1bf83790ae60f9c2988199030202bc2bc857d0aea15846728adf0b0310f439745758a622d9a1bfc3790ae60f542988199030215bc2bb857918be33bc28a837f0aba2d9c192455d8af615e423a93e50ab915ce1ea8531033206042b7848d0932521c5b08dc489330f542b98b5686ff0de41f38531033206042b7948716c215821bcc2930aee15e41bc837f0a7e14e40e28c6886ff14c40cc8181015e0a4c2b78577093215d41bf81c518dd0dfe2bb837f038a30fa2bac577050e071455744f5a8fa38fa24cc3d506f212642988199030202bc2b783450aee15e42be853309ea2bc4556837f05922b0c568939089eb0a4c1438533052615bc2bc81c518d60dfc61e43798a6206640c080af052615bc2ba84f50aea0f542988199030202bc149856f0aee16041bc858306fe07146314583838a30ea1bcc379050e2aa21bcc34505920af44388835105648dc1438ae706f22ae22c0cae119f20dfc2c04575852615dc2ba81c518bd16061438ca08aeb0a4c2bc8535038a317227ac57915be33d41bf8287193d0f561ea8d9509ea14c40cc8181015e15dc2bc857d07d2364428a8cef19ca2b7c21e84151b250fa62988199081206021eac4f50a6206640c080b30526089c2bb857b0af215f45b194ab08ea1f946c28da10d1216fc2d88d8f03721dfc8f783b31b2209fc6be8c5b18be317462a85d50a6a0f541f485aa89eb14c40cc8181016615ec2bc85751b2a52ac6d0849789ea125a2bac7fb091612042448da11b3252046c6457389ea129424684a31d521bf473d44f59b42122c2508d950dfa363224bc4971b310e0675a8dc91c5612942ea803d01fa1a3469a430d8e224b6a149c30d09ea14e41c0856f0a6215dc0cc8181015e02d45468bf306fe2f0c149864917e113d61c085310aee06642bc858117d90e06186856f0af214fc29985730aea13d41c08bef06f632a21c0c38106fe2f022bac57b0af234041c08be88ae731ac1c08b9889eb0c34299856f09ea0e042bc8bd089eb0c3427a85330a7e15bc1a2857917de15cc18593908ae7068c21c92990ae10c362bc8573197906c60d884f90dae0c322b9c531033215cc2ba8be70b0302d40c045758ade14c40cc838106fe2efc0c080af051a2a2a2b9c53510bd15c62be85710a6614d4673843d15cd15c62bc857d0ae210f4432457195be14fc578456f8a6206640c145698aee15f4a1b45639c460af46c845619b7e14546e2455f9b0e1fec38d8d988abb15ec2bc8b632956366a2a4c19f0e221c4c0a14451803601d2223ce2b057a3722192cea905aa371213fc27d1b4235f415f8d8484fb111c71982bd1ba909c60b88e5480a30144029816a831717342e88dd482eb18ec3228392829b176c389869082932c9c29e8c68803f02742ae801f029219940a681750a3a381a0bac1490f8a15a20a6cce90ad1052646e814d013a052413f8323135905360a68017013a052413f827114ba25341be836f14c235944e6414d99d20522012c0b5299100860ba8180803f05340c588dd12f60084500827d003e16f41f084390b8e07040dd85b5004a170c4ea89eb278a4f049ab854913de1b4450483fb1b3e1ac421081c103763f8c88b82bd20f909f64f5843d13f9008601088dc8317053446e843f13d505360a68279013905362af83250ac6114400b8345118a23bc46a81ab004e23ac0a688c903160dcc93d88f6829b009c4758537029a005c1a2836f04fa236447b88cf0f664cec9ea82cd18f90c9604e8277064a158c2b08451118a23bc32588cf0fee23da2b1c5630ad3157c04e827511b1158e00b837b0649158600b809d11e6158448f814904e20dec4a6456188a229544798017013a0524138894d06fa0dbc530898f0fee2732228c09d08a209dc4794451a6ae11422afc2770139114604e84510abb09dc46744518b6a171c22885c90d9511460e081bb08a236e22adc3950281155e2ec86568aab02bc2b2855188ae06022a6c1d1255e17ec08e452fa0c20b04817452381aa00b2290c343034a096c987451fa746) (ReplayFast.packedGroup 6 0x11fc6e28aeb1af900162b0800507861c442ed80c10ade36bc6be82b30ad236aa2b7c3c30e22176c060856f05920af42b48e188adf0f0c38885db0182361c1588d850ad31da43484005818200140c1c1830ad2361c1618d888ad30b241678e34830736bc6be82c51b6500162988199030600146be868f163d00161e18099095e030423f85d729ae211c3f980051b0e078c7428d8084e3361c0f18d80800b026423f8d63000a03fc13845618182067ca2841f98786223c0fc8dbb0ac21c4406092b72252193430f4561911e39940608e39013211fc2988e87098e363c5b182cd1aa638820fcc0c10786223c71c80990a62067c2bd87950af2078c0fc8de91a6e3a1498f8ae905ed0f962bd857d07c91536894864d0c310f962fc83e4892f13342c5884b18090f0e06081c3833e050a0d9cdc9059236620b3d47d1cfd03060b3819f028206cc0e18167018207440de80990a621e1c2bb87950af2017c1e1800d023a1c7426184c908b60f3ca8b85730aaa2e54628864928610f0e1e184c90bb61c4c96c43c3a63e0f3409a92d883670f0c24b9285036514e6965879903461e1c20d840d09b303d4756864d075612fe8fe8bc8836706cc1e1849702ce37242bb8571081a37021e1c0c103fb07443ce878f0f0e07f20d9c0c103a21e743c78787078612fc354854d023a21440d944bf82ce02642988497250a130c22d8572892f059c04c853109910f0e0b380990a620f041e184c887d716c42dc861a87870f041e180c103a206f43ce878f0f0e153408e86990bb61c4c1c9863b25990f0e0b380c103a20264298879d0f1e1e1c25f81fd8a9a04742ed81b38e2618720b4d30123fe15720b3c13d018205a40b38099036612b43fd841b0a62068c2bb81990afa06042c0840d0c9203cca1b8e9f1d2a35ac0b785310f1e1e1c2bc85810e921dbc5a38693080651cc2b041b3818205a40068167013214c40d985cf078635241f581fd098e2d8c69543eb82d21fea1e1c1691c890e0605a924683fb026423f83c31086223442387f305821a3444886b702ca1d242c041b382d2003406081d102d6059c04c847f1cf634cc2e68053036636dc31285390066387c0dc82c101fa1a34a1483b3009a15e42be87cd0f96200c44580770c460fac1fd8e68836707f4006416981821c6c2fd92e282cf07443ce878f0f0e1534454811c8183059c09e84970182369414980c1092e059c6e481b3070215dc2bd871306c205a20d9c0c1092e059c0618dbb07021b1c6e284cd0aee15ec2bc8cc7199215842bf83fd1b81059e24b856881830e0404c80c102ce06cc25d8de703ca34ca0d9c60d02cf059c2c9800d111e0e0438985770af613cc1b0885d02d21b1c2b785970aee15ec2bc84cd198e332428a857f0b2903061c08593001a1c4c0cf85770af60f0406084f306c205040b4c0990a6215ec2bc861f16ba005400e80750aaa19242c040c18182059e09e8166818316641c08593001a1c4c17e80c102cf07846fa40c181321aa425780c103ea3492060c09908fe175c1e188470fe620fc3e68041076206cc2bb856d0af248ac68281e51a1a347469f859f01fe13640b2816702d203043fe889f0e02163a2ccc593001a223c6f485991d0204f42d04599813211fc2eb83c3108e1fcc1e084f30b3116860f28d368b33026423f85310af615e42608b5d1b1e2d8c07d85991ac5167e68e8cff1a7d16666c782bd1c41165e0f08df08b2b16541fe81e11bd516562018e888b270e040f383ec8b1f351c66a458d807e319c08d458b899a48aa2c1c6310ed2091432b45818aee15e40be859f0a6e14d45a745698ad234840f08d248ad307ac0fa8da48a7b162c5cc4381870214f429880990992160c2c084c7092e116c2b985690c9215dc2bc8b948ad3068c29880990992160c09e80f70ad1162e5cd8535173d160e0d185770afa105409e868315d9160624b8dc103c237b21c0c497013214c40d185770af615e42be841b080610341c0827f28fa130c09e80f30b022b4474f8dc105aa364a2c0c5730af215ec13f947d0ac2145474982d51b2115ce2bc857b04fe51f41928d948ac710842bf8cb487031034201841b0ac6125c29881990afa06041c08d7d1b8236fc40685728aeb05bc2b9c42116810e061c0841b0346103407985770af215f42b994370c922e522b9cd3d03ca37b21c0c40d0806026420d85630a7a176424b85310f32068c2bd8579027a130c1c0864d04d203d4a8b801d08fa377c18c8a7c8703026429884c303660ecc23f85770af615e430f861b0de216e423e80fb070215c46b58d931bda3a2401c807b1ac601646014381813214c42618b631b3235c40b783808ae315fc6264563892e158c6dd856f83c237a22b1c88f0a7915762ea82bf262d14fe345868d0a7e37122a0c57b0af2388ca3e8e8a8a7f2d8c6d5453d852637ea29dc50d063514e604c85310af615e4a3e9285098d125e24b85df013214c42bd85790afa4a140e68013002a01245ae8ca70e3614ce341861e892f37ec04c85310af615e4942849709922d7424cc5e92899125e9a7813d001a068c2bb857d0c9a120422c943703e234f2240c0b101e10de632a81ca813302641bc83e9823a0a4e0f6800c813302641f481d105260de43cc81a30f0e187c389923d04d230221f4c3790bb612041f4933f013214046f081f31b49))) (q (q (ReplayFast.packedGroup 6 0x3714243849707ae0f9a0e1d473052a00140e1829a81830a540128005053636246c387fb0182070e13f876b03671c4c2ed8ddf0d9503063fd9333240a34740f580c0831b00143b6829a8167001420e829a804b0bf40cf802528a202ca060c5df0f32068c6c08d890bf608f40e691fd0022076a059c025001a189416682c501660474730824b24d608146a4406d800a0a6ca7986cf0d36386a012c02500da00340f7811c80db0094002829b013206cc279806c813312e4186406d85fa070a012c0251baa0b346be402585920b2c6d04005800a01b408e800d03ce0092036c005001a00940fd80050ff6001400680250ba2026423f80c100da38dca6b88470fe6010429882b3098e2d8c70c406d800a030429881990ff60c74002800d03f60096060819f027e0014036811d001a030401281e303de38da036c00500da1894012800d01821e1c3ca871f031a38dc2f78e7a831b06341e180050f2a03043c3871f042e106c6bc4217800a085a0c6c3c3031a0264002879501821e1c38f8625001a11fc2988577033215e4048816f0302103415a85cd0df20b345b68b730a6a1ae215ac2b51d3d0f0e0028625018214c40cc831d8836355c0c0816f056a103471e42b58aee15f45a485810c9250120c6c0c3000a18940608893112e1f34940831d056a38e41e18d57031a103c2028de11c7a145c71d43c38182026423f857b0af205bc01b8115056603fc27a8e18863b225c94088930f9a0014312809908fe15ec2bc831d1af205bc01b8115056603fc719947d1d510c760618e87031a103c2028dff1d3e145c74942b5800a1e5406087870e3e085e31285ef001901b6012806d000a0034060809908fe34846d78db703c6375420d853f1a9e04040b78c9d059a383c44b41e38182067c5fb8142804b009401f80050ff50096002800d0b9e026423f83c910862234012821703c6047210bc0c11b5e0014006809908fe1e1c2bb87950af21c7c6ea86f90a7e335466d853522050096002800d0b9e026423f83c9108e1fcc1e0806d018214c40cf87870aee06643ca85790c4a085c213811d0e3e131c1598b631c66386469582f70df24bac66a80251a8d085e0028625001a173c04c847f0792211c3f983c1018214c40e88217098e2d8c15981ef1c310ace060809908fe03f408c82b30582392a10bc0c10f2a067c17c80050c4a00342e7809908fe0f2442387f307820c740b78171042e0ad41e14217813214c42bd857928fa085c26043c39c362d846aa42178bd203043ca819f05f206ec00280990f3215ec0cc857d0d360aa41538015003a073c1ef86070726085ca0e850d0d210c7608a80fb01fa03fc5b58ba11c4d0ad60028625001a173c04c847f0792211c3f980c101fa4b1408a82b3057205bc71a8b611aad09c61608e2e83c703046d78005016707bc006406d833e01b418e40058182067c09f83c30132001425681e3016607e69998dc483c702641e18005079a07e444780c104e238e40f18de884e309c404c83c3000a12b429881990afa106c201840d016606046b68e8b0aea3a52138c0990786001425682711b2907e628692d8816702cc00280c10f32068c3c3841b080610340fc83cb056a36fc1a2912901ea0ea43268241097d0f2e05981f90796001420d840d01821e640d187871b8244a407a864d048248f425f43cb8a2a001420d840d034615dc2bc857d01ea2b42138c0b303f2001404c83cf09a635f20fcc005081a100c20d83c3013212ec44780c108fe07e46c38d8f1b42352c6c98d9105961754210851500f64c0c8fb83ee83f314c40cc83c30132001420d8181081a100c25d888f03f205bc3498e871d2633f474f41f9813211fc6bc8d670d16175416a854f09fd02ce002841b04e21d2c0fc8099000a0f3c4478531033206041e582b5081a134c6dd80b319fa3702269d129049614e21e5c40300090ad66df8e53049644a2138c1f90786026400284bb0ad107e60fc841b000907e61e18099000a12ec1e680c10a1a07e472581e325b237fa0fcc531033202640028181079a03040fc82711aae078c96c8d5083f3001444785770af215f46c78403081a36446c98515084207e467e4271846e22b20a4c84910b6134a01ec1490a8614d45924005813214c400284c716c600f42b08271056a4ccc13e42b584e200fc5b1809908fe0ad471983cb0792175c2b4d3331ba90f2e07e8c8c856b026423f857b0af2174c1e58843111a0ad407d847d0b721a242d886b50de2187215ac09908fe31fa138c19f01821e545b182f7263e026423f8d871b4236146c085d3056a0b6c2b494d704e115a6346857b0af220fc4218819111a182c35a80fb0de2377c23e4561833e0c76060813e83f3150c675403d833e03043ca80990a6200142638b6305ee07e41d9847f0af215f471b8d8d1cf6387c16681b901fa00f42b08d3300a6491408c831d0fd61f2c03b86331cd201ec03e8d5f1d0638222b0c0c11c6e4c7c0f48de6807b363401a803d266636da002c005006a15a46c6803d0ac115a601f804104e34ccc6be403584e200fc01a8d1c84e336340198d32800b001413885618ac236da138c0050786030471b8e8503c6379a002c09908fe158400285690bae535c42387f307861c442ed8099095e030423f819f0f2a4b646ef82f904e2358c07d82a9199d15a61e18099095e) (ReplayFast.packedGroup 6 0x5fa01ac0251df5002e30680410c4a00340128005053651cc95d8417006a51fc024805108fe12e425580531176211c3f987e7001639849848e54801700940b6811b001643ba029cd2f1a9234fc731927703f50146a3992bb000a0a6c0cc817f0bca15e42bb83790ad501260cc817f0afa001414d8407001a068ca3f8e4f1a6639a40b6841101e639b406f8a7503e2108428c4041a8e6067c0a087870756177c0e6819900820054902878f033e1e5438d831b05f6377c1558241068101062ef860d0e364b62019cb631c010096012947300650096020805100660d14012857300fa01e46ea8d7d00921bc438d800d0316014c6e0806f800a104414d4053809a03fc2498d110a7e01bc6db924f107e210c420885b111a1f3c23184610d66184426b805280df001414d857d096e100465784211b7d014e3d2872b000a15b433a93e0809301442b980791afa3754249807d07a601040248025000a0a6c2bb879524a212dc09e80351b6e34842e980530792211c3ed806f000a0a6c07180dd1b82104c6a740798082009409e81f500f101f62bd857d011a01f4977888f018637ec0f28078811b36ec090888f01860f54006407d80a2363c16a8e8680f301446a482d51a390106306807d1b32023403e8051004a15f413f85731b4235f43fd848525a601e46c78d8100b217cc04c8d8d00820f6ca054099800a105c14d408d80fa3664028857d0ae61fec26692d31b1d01f602480510afa0c9404c807d25a6023426280c1099a3a1c16a8dba818301440248325090e2aaa046c57d25a601440248325000a0a6c2bd84190816023406084cd19622b6c4508d068183014474382d507ad0236028808c8133014475a82d51b91023674f82d51b8101f6028827d006600943ce81a3052617b46fd405180660094002829b0ed601440a683e880a303040198051000a0a6c0128d61033e070c6d5405180a24eca036c5e10b050146019800505361dac0d98024806700cc028807d276500ce019802500a201b409e8dc900fa04740248dc5001a001414d808d097a36dc2e787fb007e121c1e4883f0f9a162c1eb408d806601440608dab0d360014610829a80fb0144002829b004a00cc03e84b10ece053203ec051000a0a6c03e84bd08fe15f403692d3004a04f40198049018235f46cc8d8f1b2a36146c680410bae0f2441f87cd0b1601e46c0407d80a2176c0128713006603049f684b11b0901b60288033000a0a6c036885d00fa12e472c8dc9059e1fea03ec07d0ff6014401282cf0c72396203ec0510066009431c8dc880db014401980250182001414d87130bb601b46d58ee7029901b642e8051000a0a6c03684b91cb20b3c6cc406d8bb6009438980c100da4fb41678d8480a300cc0288dd51cc20b3c6d04051806601446d982d51b1101e602f8ed080a300cc16882d31af90126002829b08b6161c2b940338182001414d807d0066161c5b18e32806701f406080511c66389c70d944b0bd234ac0c180c11b0a00cc07f83b7250a48140e68e1f044e004402483e51aaa38840b6805300f20904700405180fa1e3c0cc818d011a0d0402893330bbe4a1490281cd006a089c008801500920f946498e871b423aa46bc8e171a9239ec1d9805301fe05b403ccea30fba0a5a028c78f033202341a0807d000a0a6c0ab84170c4a00dc991800d01323aa470b8d491cf64b041db80ff036e01e402893371175055e3c78199011a0d0403e8099257635e204cc5e9013102360c6807d03c60034312808d0bd2055a0fdc5cf183d055e12081ca811b02346bc816d1d524a1473d92c10b9e055a0f1c2412409063603e8025000a0a6c0cf8e610d36512c0c687131bca12e40a0418d80fa3984a258d2f030700340f8811c81335134649408d847e072203ec5790af60234a3e807d0c4a0b4c04c93231a5d02662bc857b011a51f403e8e44811b030470d82d31b0901f62ef81cd00220f940249205044e4ccc942803500fa0b4c72a8d2f1c9e356c72883b701fe124c2e98053079220fc42387e71d4638140468dc31ca501f62ef81cd009248141139333250a00d4002829b1a3a36346a585d3080e09046c88d8300fa37da012c0250132392c0c18e3505a6361a0c1c0250132392c0c18daf05aa361a0c1c183049648120c1c0250af215ec0608e1928fa38fc04c8e4b0d160edc002829b001a01342e681e3031a060c6d7862524fe124c6ab81fb1c0606dc203824b1c764b2c3148e37100620fc92641fb8f0e08f4194923d0709060e01280990306392a0f1c5e5004a02647258daf03070b5408080b31aad026601280c11c32001414d809903c6060c3b585e10d36001414d87870f2a1a4436884b90e49078e01280c11c321a6c3ca819f013204740e882f909320aa204cc19f0132050a060c0c105720adc01282bb1b42361c002829b0ff61c4c0f184b925b5078e0cf8d7d0387512c0a040c1852a00940cf80c10582070c71a84b11cc2512c0a08005053612e431c41c381820af41608295004a001414d81a3033e06643ca81c305ee392c6d785870bd238fc0f1800d0132390424381fb1bc2536400881cc83f70094002829b0b0e38fc44784971c71026600280990535078e01282c11c960af46d783ed03c601146f941e3804a07c469641c381820af414a80050536070c006947304fe35842c3811d088e)) (q (ReplayFast.packedGroup 6 0x2c074818083f7074c184920883f30e6c094800a83e3032c00541e5926614bc7bc41e3aa3e52320e7c5dd0c39070e23e82550936002a0dcc1f503ee3c0a004c5450011019e0338063001506de02281ce836706cc0db8ff109423f420dbc48909163f620d9cfd51ff5069639d83730edd068e2fd931f0d020ee41c986e7001905360768129062e4af40058425023205341f9808902c5067e33387c5072e47ac065819f01be2ad20cfd33d272606661978089076906360aa837102fd060e3c98601022e0f82000c0010a4105ae0008cc482cf000499c4165800218b20abc00125a9053600082f0825b000438b411d800236c208dc0011ae50466000812c821700047f6410180021b9206fc001293901fe000807e8187000434e40b380021a5204cc0011f450236000933080df0004a2a4059800218f202bc0011ae901560008e7680a7000434f405180024ffa026c00102150126000939480830004953403f80024aba01dc00123b900d60009254806700041d0402580024832007c00124410036000879e801700040d240098f46494a003c0010d3a4e32002c001037a1d643b0863f255e0e4a000c009000e002c00080050202003c04884390f32068c3c38d7d008a13648944009800e00046794007800a055c01d80250bae05341e340058166352c000c02502ae00fc00080ff09222a72000c009000a0a6c000840700190006004800102ae002c01a8ea916c638cc003883f0fae15a2003c0fd001e00242be800b00024b4c7438421004a1f3440c88490a2e001c6ff8033053100d62be800b00024b4c00780050536161c73f8421008220fc3e68849000e013401a8e26800f169c2d280068083001414d87670002176c2c38157007e002c3eb83c51b8a11fc0228df3008100d607e857d001600049698e7f001e00943e688190a2e0a646f8803385b24c7a006c0050536014c2c38e8a801300340ab85d3007e129c1e4884110ae211c407883f10921f342be800b00024b4c0078439004a001414d804d0066388420385d90a8200d41bf8517001237740df86310bf60e4c3448c350de24b3402486731b5611141418d14809b1f342be800b00024b4c0078005053615ec2bc829528fa39fc20385410a2e37c402f8ed11c7e07cc0fc4035801e10e42bd85790a824d0c1bf842102cd00ce0288156800f0fc400383d8801b055c2e98034801300cc7064001800a0a6c203800f02ae00fc00693bf108e1f9c005805900024aec935947f044e01ec7624001800200340f68d11001e055c01f800d277e210442b8843111a20fc42487cd0b9e0134012816b023a2d442108dd507b214fc003800900ae015490a8c350d6e0fbc2c6860f1136110a000c00f02ae00fc00693bf108e1fcc41f87cd009a00940f3816b16a2108400083d880b3055c01f800d277e211c3f38059102a36fa02cc00f02ae002c02292bb1d5a51fc8d48e0a80a7001414d84071d25012600585df0a99003e02981570782001414d85770af6003c0378e970a2211fc25c84ab0091003e029800b004a00142bb8199001e0bf409e83190abe3a5c6268c39023648e46b8834502da05fc58f400f8de2055c1e080050536030c007845b00b21244208804880b3055c0128da11b26123c04c400f80161e543c380c30e42143438f86f10afa15eca34805302ae0ec4012819f0af2037c5b1847708ea0bdc07d80230d1216fc98f83fb023236842af8d8f1b2602346c08d91023606e416d80591a96182c01d800e823315f42bd800b28d2055c1d88025007e30d47438e9f1c9638cc6ff8e93023606e416d80591af20a64007c07b001d037e0ab8025000a0a6c2bb85791d5236542e992fb007e129c3a480df1ce5030e0ab8025000a0a6c2c38549001a04742e787fb1df607bc71f409982361a2c6a5803b24dd014e04c879509e61e1c002829b01860594266811900a6161c2998721004a1e640d181350632060c61c827504d22ff2029cd95001613cc0cf8053028607f4a258df103c23712029c15707822d1427984c500a504660618165099a3a540ab80050536161c5b18e9f1c4a01446c940998ff6055c0618165099a04640c6800d004a07dc6ea86f70131063600680050536161c08e81e71b89046600680c302ca13340ab83c1001618945a2924f108e1fcca258157078218945a2803f001a13cc01287870f2a1c740c68ea916c638cc07e8118831b009461540c3831a002c061800d02d6079c6dd800d09e6002c01287870f2a512c38e8c2b1d0d06360058005053615f496984111cf9062e02f93548307002c3c3879503a24c7c08e871c82cb00944294157800a0a6c20b8156812b05b411d809482af002c0618e65004a001414d857d188a01bc7368421080e39a2090cc4d09f2312206fc1650ad5026629f8c348017002c06f8121013236da090c0b30016037c6a78d210c1a4adc01281210de21c6c38a81011baa14fc2538eca8243183496d800b01be18346be8025000a0a6c25c84ab1baa45146e240df83ea037c68e80b31a3200940908e13029b211c40782371a290486002829b094e12446a485871a7d046e00284130535037e04c8d3281830cdc3f5408d8af615e437a407d9892313403cc4f918a1014e0128c4680a3174c1384049804a364c74f8e95261239b2005c00b256d0106002829b0aee06642bc856b0702) (q (ReplayFast.packedGroup 6 0xe69ec827c804b068407a4003812e000a003d36523d6187a001c007004a02f402d831d00ba000ca2980390a1a187c12a8a7c80730bf40a14037a502358a003c64d004a011c00e801b195611740388324800700940388003017a009402d831d0c9a0c92001c4170836514c001840d012e04f42ee80bd004a016c18e801b27e644a4969805d031e00740038391006e2a1a003c00328a6103401280bd00b60c7404b8363195650dc324868114fa04f401285dd072e0c64020861d1bbe1b2c2fb8006806f32ac1b1803725fe29f43248681072e30b418c81491bbe09f408a86cb057d00de1838bca8007106c00192d3004a01740c780bd00b60c7400e801b081a07eca29847f0bba105c201804f266601ec01b8631044208948bf864d268e186c2dc847d036a078479790ad214e00e485741b59e36411c82090490073038410b403780723c6c8239045203600dc21081b50b5100e60f090ab1e5e42b484e84210c5200e20dad20f268501ee82181e12151013e1139129009d000e05e802500b60c7400d93330006089c027d3f31e69000e99992d3004a01740c7804f081a02f40fd9453008e105c20182052006410c78d9047056641140da83b3006e0384001842100f61f743e5884901fe03f414683ee840b0b5419b9481096a08140f090a9215642b4a9c90ae866f078485b4307887a2f4a146c513209251f481640bd80be17ec05e403981c201eca4480391b7907eea298025081a016c02f831d066e025c1b1943703f60954146830684ab1f149a441fb812e0cdca29840d06c64b4c012805d031e016c02f831d0bba105c1c0825503f50a36146843d06fd0a361468c9484ab106c78841fb95a650dc3048acf15320c1c99f8ce9185a095456b8ab30b0a1b640fd4381a8a6103404b836325a6009402e818f066e016c02f831d06fe0e045678ad3060e13e467493f0870310f413b8c1686ff2b2c13b8c0e86f3412c102c1e12161063ea2985dd031e081430e84ad0bee13c219bc02500be103419b42bfa102470415f9118866f0cdc9428f80866f07847c843258c3e33a45e4431da41632ec1344307953209d455f421781fe05b401b8e6b0005070e16a8fc28293014c1544007832e009402e805b25a6514c10284c3000e04862928306822b2a549ee41078732048c00640fba68e0e1a04bc071004b103420b9453008e070c99980bd0b7a545c06d847f0836100c07a80c701960ef407d802521063c8c04b8f80804b4ccc01281c3082e085ca298149095a011c73c9517017a16f420d80f5077a043407d80cb018e100c2fb92d327b2036c23f831d020e184c62881211e4e0454848431d86ee045484c8f87058240ea08ac0971efe158c7c2409782de00dc08a87ed0fc2000c04b8227045a01ec9f990208293052499981c3017a17ec807841728a60094261813d03d241220a4c4170386009499980bd0bf6514c0a49013063a04f40f4904c863b116c2614149881a052215ac03d18860a3c63841498292514c05e85f708b617f410b81c3266617ec20d84031e2a3c8c79095391e4e07a409e8f1a8293105ca2980471cf2116c0e19517017a16f42aa8025266617dc2fd85b708fe024420180f51d7a031c06583bd0a5203ec261850d027a187c90d91eb0c92193418e8149056a088428a807b0fba0c9463b803d18d50c960488f7720823cd4589431da01607a48224217882e070c05e85bd004a17ec9699333201241d402394532a2e1554206841b1cf23c7c10b84c3027a07a48214217a0e212b47be907302de15fc5a441c3aa2e02f40e182170bf64bb4326830d97220a661368bfc8387105c083c047017a0094a2995170bee187c286829925a602e42de85b9020e04dc26193f9073a032c02681c285e30ef4016847d014a126c1fc808e85330c643e08720842f105c10b4295872e1f1402a4217808e514ca8b80bd0b7a15542068e79004a4ccc05e85f70bf64b4ca298295027a0bc49ec84c31b72085c6bf9230852b009405e85f70bf616f42dc804725a6514c90d82950532187c8f58c7685e3009405e85f70bf617d4a8b92d328a604f49ec84c3042e184c6bf83192462071449989530caa0e1c9b593f8842f04dc09e93332a2e187c10b92310c9a0b6c0e2827c85b74ea416a82bd2245085e2fd85bd28a6011c1cd941b021a0ef410b4295804a4ccc05e85f70bf616f42dc85b72a2e011c969945324360a6430f92ed23d60a541ca802d0286140c32482b512660a9c0848399001603a432682211e6a06c65eb8bd9179e2ef40d88bd2856b19341c642998172041e2868d97020d0a5605293aa820f130c0a1810708fa064c1ca83f90a59009605e85fb0bea16f4a8b804728a61774a4084b5097a0a5430f87130d86050c0c9819b033a04941ca8025014a0a6414d927308061a12159cf1b209a05bc7bb429b87f214a214cc5bd26ca13745e24297989e311421d8c4c852b16e430986490d950a4e07a8ebd021e0ef213fd50d028509f65eb8bcf09f22f4a138c5430a6a2d1a12ad0d703c2424210bc0f508320294261804d0059078e0ae81cf82b200b205ec1cf2a2e177430d8455017a106c07a40bd817a514c2868047032a03a4a6484170c9218ec326838d002e0ef40ba84d108de130a06ac5dd042e011c0f183fd089a10dc06a8074842f1994171420589de2de40e741fd87e6) (ReplayFast.packedGroup 6 0x3afc1168ece869b0a1c00642cd8066089c0e587bb0eba0e7413291fd00c60c720e5d4952a0653c208bc06303b9012600d8048819f414481682c11eed029e01980a70eba1d9411386310c9e045c1b983b50036033c4358253013a0e740068269050e180c0ee4117814e1924019876d044e06646eb92e5014e19241138dd7019600cc0cc8253013a0e0c10c8117015601cc07840a7814e089c0198199069a199c9c08411082a06041a680a719d2199c9c08439059a072c1418ad915ae2b4c5528efd14e50d360e582308503495c2088d128397029c11380cb237609741ba8227019646ec0198199073a002ca4a8e74814f00cc113838506620ca41c681990c62094c04e839d069a199c32281cb1c5a0d641408283158e2a8c564830f0d5a07141b1878323c2029c1ad831a814f029c366905086c700341438057063642d21adc1f90252096c17d40a7814e488c03a813e86b3199c129809d073a1ef4225800c869b375c06580af01ea0cde2088180864b39d40f8431d807e0772183c4a303650bb60d984a7258d0126008804885cf3934374839285b74ea416d903921290b566b28cda859b1f0ca6142a1a6821e1491e429f8922129c7b5428d9e123c4c2478f0e8513103ca8742878dd61b9c1c9428584a602741ce8219065e08e61ca800a846b3ebc132422ba05208b4795422592823c9c116902683f7103407c41b5845208dc1c741a1854249f20c3c00d0686014c3774167865e0e0a0aac75d0eca0032019c227269e00ca08bc39d072a07c2081c1a101ed02f67a880e101ba3bc205bc5e5161101ee30182ec80cb05640054049803a1172019c155082a01ec019806500921a0411a4065806601ec024866727024bb40d140498066055403d8227030e08c2019c155082a055403d82270066012402f86671cbe01940b3933c809300cc02f815500f6089c08b8e5f009201960218017017a02da024ce5f008611741ce8017044e0b349a0403382aa040c03d81b50bb217ec019868100921024219806503f63b5482c82e701c62b2a0fdc68100f6199c1ce85fb002e05d405980530186055420e841b03f500ce0da815500f6005c1138033022e4c9c5409341044906d6081830700f606d4113815500f610242199241044a3b5a024c0170196012427b41fb820641a426382ad05062aa2024c667267a4ec40248e82830f032c1154117802e3194062862b022d059e3338e5f008611741ce80171d06059c0ac8131020a4c7c19f87810d0d05560aa828508aa01ec0aa80cb01e2089c03d8103053e18c40aa80cb050a0a2402f81fb1e3a104479494b1074e498c58494951e0a061c2f08da902e21dcc58f41fb844e040c14f8631050a005c03d815501960a24019828d04720a1c0fd4289802e46ec13487850f1a031433684e126e50a1e0818239053e0a1402f840d20a6089ca5883a724c62c24a4a8f79082217846d4905d20c2229c817428580f6499c0aa421780c201ac36941b58cce44349c0835a80671764318803282ab0a041418285157e4e4c56a410380f6089c10b8289020606d43408155046b4bb41d581a385020a0c55f41558d061a042ec80831d06199c318839d002e17ec0d183b90726003c02486e72762055405b801103b906d608184150369081689882d51f6106d614481030ce6102420d8235050607dc143915522d2458c01787d722ba2104210834c820708dc11a810303c23cc2081c07b0512199c10b8631046e08d41ce8017040a176434085fb072602cc029895f0cce0e7411b82350d02176431880170bf60e4c0618f5300a63d1408180b31eb21a0c7a88673044e0a0c0fa8ec1263e068c01782d9253a06d41ac860a851301ec113823101960a2418e822a806700cc32b422b802e08aa18ec289082a01ec10b823105120974041839d002e089c920804308ba0b361ca8166851301ec11880cb042e18c400b8227040a176432b8033195609a2019c39d04ba17ec01941c3838645aa143c1f703ea3bda115d1bb04d2193c06283bb0d76207a019c617089600ca10bc229046a01ec9938289081243ac10b933d24c201ac9c990e903ee3b4c3418a8108422b2c1438c8e842f08d4144807b002e089c10b8235051201ec9938227082a2a04112d43724d2375a10bcbdd268221fc63280c5022f53fc2ff84e1103d01ee03d9393295101ee08b807b044e30342ec8224822f085c1669113022e0c1c115902904063b3a183d05f03f7080c76a4117842e0b3488981fb044e03bc54094a92726498c1d594950f0a102408b932126ba1cf411590292042407c33c86f285cf415c2109054859b07ec10b829f044e4fcc04380f1044e085c14f93f30112021c9c382bf00f50a7e14f822b04723c5a15fc13700150a3682f82391e55085e10b807b044e1764a549393044b498c1d594950e32185a10bc225082a085a112c237046a01ec1138d5905124fcc3188023010e022410f94a92726498c1d5800b0cae1e042d8833f05ce0aa210bc229046a0814a54926903f64e4c9319113150243cc33c80af083a2d2c8788cd90a8633820fdc1fb2951081611b823503ee3d5a0fdd393153d06d67a78f4d08423d420c7c2cd20c102f622b8f7a812f04e4005407b874e52a202ec4550c8a544a00cc4550c8a18ec215801880b702c40578d44809f01fc0164047893614aa020c75d00a9))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc00c800121b209f4029802f025d014e00c8001027a436413e92750cc211547d940198002027c22a835b225205d4048841b15ba35fc00084a925da1ef493a835b0c2601c41f080b917b218ec0ba841d014a02bc20d80e9225218546748123002e006408384fd0166014c0618065055e2e42032c4c705fa04f4032814f280e2e045da90c282eb1ef41ad86130c2a0094a868ebd01ea031c31d8123002e05d2091c61519d21ef4091838504f6041a1adc7bd1569064610181f71db1048e1c2819102450d663f8837880a30e340288384818b1ef40de8d8b267a199c5ee931323d2041c06243558fde4b648a3820303ee3bb4975904a864b42d42f2951286432c141ae8b90862b2f345e984fb17ad0c46185831118a106c60d88b90861b013423d430582b2108a01cc4f3007109ae135838c811707e40458422859b2e8c5e383051759078e1cc81e2807f00c401f4079973601e45cb42998f2e515c18f92d30071074e5de939117a501965c18bdb0cbe2fcc5e18b8317d62ea45db87a903a620a2021c04300ca00b2138c1d7053a00b20bec17d04e22d3c29b8cd683c7078c04b426d86aa2c72134c479029d04c61cd8131005a002c08482fa84ab5434149422d8e3e04f467b422181661b22080c10109de0e4a097c6e90c0d0106097804083d7199c77c416582ca2bcc8f9804d296e108a0b2c07304aa059404b41078896041a0bac63b089605d4211800d0d461a8408741d58732002a0d1c04d0989059603883f303c60e22099c08b09360fea06fc1f12621029e053800281a70e540a140a7a63a0352043c7090f7a06fc6148107025a18dc681403586da1312019c1d50059003e044822304420564333845c8003089c01980a70002003c54f88c1006a021c069831519560b32069c001001e089c01980a7006a4d9446040878002003c1138033014e00d446087c1153e0e742ec801f0c622c242258320801f003c05381a30d0248f42ec800110d24ca493080d3299d003e0d18397014e00cc1138199001e07ac06f808720620a54318816525c640c491f94ee801f18c4113803303460e5c0538001003e04cc007829509b64b8a0f5c1a3014e1a0491e41b5850e4db20d1c001034505961ce86810bb20d6402a92e2818b088ca7085fb29dd026695c94b9013100060538033044e00042ec8035018a30341ce81b4818b17641cb93650f821c2c0b280c50cad06d65ee86570eca03163ae80550c3500d62ec8db5259a1d94a0483970069000600080a7018a032c544419f8112088a062c19f0002029c3418033018a543407c80250d024b8c28e94a900aa07f432483710aa649ca062c0c5033f33a4a5440c58002029c34182270bb2544ca8680250d0200cc11692e31bbe0154324927d07160c3419681b4808311a4275402ba6e203c2000c0a7000233a4015861e806b01046da402b8002089c0cf80a704d2000418992a5044e33a4019839706ee4b8c28e8ddf052a49f405580af014a1024324841d072a0e2c91a88b9268e0cb400580e9161609b414c8ec3182a307429a81f503d6404a000c269044e029c019835b181a00d41ce80c516f650249a08d030bf6480c015832f0652000201ac37f073a4d04015803486431d74655800c8083010494b4269814e001c0538033044e0dd41ce8269267a4bb40cc85fb064909a61ce838101de09a42fd8e75028a187c1bf8321268109a6065837f04d10e0606580f70086187c1bf82691cbe11742fd811925650dfe63282e286ef177c9234375981a029405780ab044e01740c88091014e00cc1ca8373028603a40178423219a000c56e809702b219241c443738156029421443638bb602cc36540998bf602621adc227006602bc2a343218056020c31a812c84731e4c3c287208453114ca9541c58bf213ba053c033044e029c0e2822900860c8453e9499072e0232032c39500c90286074804307e6028411c4321814e52d40e2822901de089c1908ce9018a4e02190c0a7295108a60538869014e52d411380a729520714038926b006647ac616813703ae08a4116d3f303324e1c063800a843f1da42f081650cad04ce31b821e810b010c04284cf0266013427641b5a05606d41bb822d1ee50bbe2f08d9d0cad0a0e327863f050d08c605993e8845308a479981f703da08b47ff422b8b8616d432b41c5814e0a0c1138a7d19d2029c141822714fa08c43e2923d044e031411880a7050629f401994732702105411581c5152908ae11880a70506089c53e80c50c7600cc3e29473072e4fcc115801b046f075c76e422b8332539c10f800b05de003210fc331043d08a61158229046e3d0216ac3f523f10a8e6428c7905aa3132141c2312a1602bc118950b046219241188321014e444c01982270716115432280a501564ec4141938101ee0d0c15180c9038200b2190c0330462089c2a342838f020c82118c0a72969089603381d6834303ac00540a78066029c14182310cce498499e804903a2541403a9517002a010c1ad87c529a230b46748255256648cc11281a10b722fd45d342318506029c11394b104624d0443f80c50cda48fc959428385061924a75823086b7029ca58933d03450a0e053803306b6199c99e81a327021054a398283038a2a921adc23106b6029c113934105420c64062435b814e089c6eb9503268107160e2822b0406) (ReplayFast.packedGroup 6 0x15949e741c383860ddc1e2c07d237d0f0658b827916950d961e284c681a30344291409b8f0a026a166d467063500fe01f849c83b7071c2ea85d1233d044616681da817f044405f836509420f021b2c0bf06ca46621e7ceab24320c6a088c9dd0222467424191ce8187030c26f427b8c1e09ea027c78b0f26013a1e5c6a528be492a0b5c2a71d2205aa1e4c5e10caa10443c843c7898a0f1691881e48783122c8c7426984d20792156d05d1ef205bc78e41c383860ab484382d31f010a7e7fe91931fde123c7eb428d802a008c41691ee81c70a3414f93db1ec102f605e80e101c63b02184c19508690b461e08c5106122e2a043c2d1010d0f0e3b6934a80d301ac03442a9820a0aa2188c31119320c3c61c41078622041c5c743c1861e0c045d642f980f6002a034d3af07ba01a430082f8877717ec714401b8036058c0334335866a058a1d4d21923ce13a4275860329750816102904086bf0414155433d8f820ea20e7c33d067e08640e742d185a2326c1b58b3886ab447c7f982bd21210b762df835485a30d7c1ae8b4e83ab50e46658c528263075409842ad85a23aba0e1c1c320b1079e8e190cf03ce420a0eac02303aa002a0abcc3b1866318c62f8b2105ba1cb42a1815683cb0ab40f2429b8536417a04ac5d501290ee63b08759069905ee0bd800a830f00040c343b7801e2f1404f8eba876b2b740bc41e98f2e1e2438e417982f2002a0d9c5ad2609061e04e8279129904160828186818b03140d984a503d10ece2d685b925ad0ec683b81f703da526a1d7c7970f121c7a1d1c3eb17e90e865eb860f17a90e4e7dd904f057a44021c8c00117390bee32a82830eb2027c00641d585f605746494121855e21fa03dc12100f504265d0869b021204140ea82a686ef31443078c4e84eb09d4147827917f50b9ea50837705cd0e3e12280d4808b0114964933f0bd21c8a059ce9101650e161bd939a8703033407a437f813e4d045e242738e2a0bba087c273021d0de662c8c57154e10ec55741f3840207cc8424275988209d460041d383a6411a158c2b11f4104069a2810086ef52846e884a323b10d361cd834c85eb459c7b2816d1fcd036606c93f685db0bd414782ec86eb16dc2d7861a86e31e2c3c0871c85eb0bd459e436d877a03d21b2c48923950d8ea028b4886b741740fb917886ab16c432b432d80024be45bf4325864a09e41488aa0864b309c13b8af48643453c7a88ec921d90c1e9f583be85eb09d458c42ed84f22c52173d19f094a466a166d273007d0abea20805f287e032c13342a39d7a0cfa134c47f04d10a6e14d82cf056e3eb214dd10b057a3f2a002c64f0009025616780948533005c24a4175a866137206ac1d1075d01760ba805c810b1a8c042400381aa000a05bc241016d057e0af829a83e30e740f841a58f7606920ccc24503310746a4f801e807f074401f427b8f561dea08dc39d023509c6376946c80df18ac037409f8002027a137c2cf05a23ef2046c0150119004e009845084c30b74a1c8c9a83d7504c78041e9891a0c1c8ca40f7884a03da0e9c1f7228106c677a820322f106a617a842c830f0424005417583d200c202ec05d0061037e58f80df1699055e0d4815682cb0a9423982a682af1ea41d141459bb204be7e3905b057a441a091c2a319b9037e5988b4f1aca2cb2062d2c705da4ba40d940b9898201345ae4035806a1322007c64d001d021e58f8c3906ca314a03dc04d02ad0196076800a80a72ef419081d2809f0b9c0064041877a47ca007c00f009e01042fd8e7500a5016673a806703e2076a029c45503a200c49d880de8083013c902800f04de4bb4027805300021a0c2ec867d0d0203e404884090a3a53ec914804127260d143248afb083a02bc00c838b268e2f5c5e98bd10df62c12027c00f09aa013c6168040809f003c26a804f03a200c4007851b0449014e02980650c260164333867f26210166007805300ca184c73a8059028a01ec99e80cb010e03c203dc0650c2653b40294065801e01640ff92bb00550166029831708aa0312029c00119d24bb4806404f801e4d3c76e400f8c92003a01cd1430049006613e80390f160b9a007c07300e2006402c804f031653eca6c933d0196003c0fc404f803251040de807300e2014c09480b9009e4cf406581f10112078c1da404f88aa014c00c81bd00f64d742db85ad036a04a40f587b700e201cca20806500b247ac000812303f203d4084804e824706f40638271166606c2083c30f06222f1a05cc053025201ec0a14053803207ac3db807100ca016403d91eb0002077416680530c0604e401c835480b300640f5944100e601c43de835b0c26062ca6c8e75267a07c402c8637001d01ee00c813700a60c5c0008019026e014c09e942d185a01c403d806527b206c2032d27500d5014ea20807300e207740eb85b7267a003c0f840198002027c00c942d027a014a00cc01900a501760f08dac80a747ac97680418002403200cc01900a653ec28e8ddf22524bb40388001027a01748c6829900ca1f149c9831306c601045c882db24620a9c1308a97010a2bcc14a8186810b0cb4153404180e6000418a827d00820ef40b240658002006402981b1027a04dc0e292e280bb14740668eb3219a113c271952726361e0c3c4808480a7000404f805308aa0c92029c05d027a)) (q (ReplayFast.packedGroup 6 0x5fe0e88ccc829b05346bf4099a88a02620b8c7b5045905ae6a6829f03de3e3a0a7ca8f29c62a3421f8bda82470d9c5d9834f165d017e02f82f48203040409182fe82672ecc617826d171d048e11d822f1e75040679190230466416206cc10101b2048c0c78f7882470b1c1628f8a82030814137905105a63dda06cc2c905860b2c7e640c39a620d32049c26122cd02368fc84310cd60f8a03dc7c71ff5018e20b801080bf01ec049401180be17640088cab0a02524475d93f88023017ca48801f00be1764008871305160c6c5bd83b9260d0046008805f266604f409b85d928b6187c1f5850101b20c5c5e4838f26ee09a41e38c9080bf004432a8137027a04cc18c805f00e6018c69393e901620f242e386990525018e008805f02664c8c1898319027a05c432a8063068a09141d2836f06f60abc0908281072e322c0b5808d07620a5a046c3b10185018e03880732646089c00b926907561e0c3c0878527b2075415781b903ae061412381e5039e053c14c835107a9017e008813326460c4c18c8397027a04dc0b88655003e018c1d2836f00be17841098d9d03660404a0b83c92566048c774943727ee301c1928a9104f22e1a02fc01102660e5c189806306de02341bd83a5048a0d1400f9323063204f409b81710caa017c3298643050204041d881cc811b24ec04682a480bf4c8c189813d00be07140eb9327050205fca1b8db90185018e008813326460c4c18c813d02e2195493483ab0f0a018c2f081b30f220f249598407085e50dc7744063802205c409e813307561e0c9ec926926460c4c18c806303ab07540edc07d21b107561e38ba721b1073603e8c0680c74c8c02f81c503ae018c0f293f706f2070a099c0110caa19440e68137048a4fe406b8133024107360088655026e4c8c328801727f20e7406581f1084a3e641f980b102fa021c07a841106b5038e071831a838f0e6c0f4831a82670914127807100e6032c5ee81f1264e0fcc1998133070e06bc3428422838b017c03a80151b4e16e46d441b980e201cca2081d7289e096c082821108b906c60ed81c720da1734835418d89ce139417c4185a882075c12d804d077d05ce1cc82a481a300b406882d482e300bc008411d870e0e6408e40b3816649f208ec00b0666003206ad32701aa01ac2d694be817b0c4c22c80632799004605e80b10022524432840d9838a2de494b40bd8022524405e865080f705c40b98f0c8023004403d941724d20df412583190426330c0dc407b80220e5c03d824b049e0c4c06c922f265e037e1128edc81b30044189807b048a092c1cb80d9087250dc9938edd27460894612830881b30044189807b04963b7476b8063a3ce11640bf83ff00c5030e6298c4d163e328c618407b8022195403d83ab090202c43c081950192032c07c841107fe0614296817d0626075c76e81b104820d041a8407b802201ec126841508120eac3c28ed7286e10cc21793a31db901ee008831300f610e4a1b80d901771cd41488277183101ee1898b3f0caa01ec27980bb01860f4ca138ba681872cfc06f81cd023a030c77e818c81bf037c9c583c0831b0a4467040c38522313a05dcad915a62b5c55286ad09f607541e98acc80f70c4c59f865505fa01ec06183d30426330c9e7818d1036104415291c501760dda061c0c3039b0a4466f40c3818604761488cd881872a14061811d0d5a0732061ca85023a09ec0e68209169501ee1d587a1167e2b5456c8ad315ae09ec03d858907a6378a03dc07b0186083c0d58a7914de29dc6b2827914e24e2c535420f8b2208841078a7684433bf42a1836b041249ec0d894c115de152c572420f84f629e2061c0c318a101ee57c8a7b15ee09ec03d41d594e62b641048aa4839b09ec627411d84f63382061cab104f629b403d8aae8177099c7e1916b0582441203dc1ab0b21013e10181f71db5004600880bb0ca100460088247017a2f240088241009e01ec1ed831701b101ee0088241009e01ec0bf831723cd013e0088241037e19543e4807b04ba096c02781cd04be140c061407ba79a0f6a027c6530caa1f24008820f073a18c41208245037e097412d822104c61444648811d009e01ec0ea8cc3257d098e06181cd82fe4fdc1ec417f88b20ffc19c40c3873a097c30280c30751004600880b1049a0f72071c2870599004600880bda7ea4cbc0f893f88023038c05e80110e2a195436640e382fe02f400884f305fa07341e58c91018a038c763853101ba2b4c55f8aa524722ee41a3835d15b22adc9cc8a72839b2f249938459286e4ddc13381cc81ab4c9c03580d5292e098a133c2671f4e0b4c88d426785720aec7f441cd9de2080c8b440bd8caa02f40bfc24b07b902f611383d3010e2f24129932708b202f2088c19502fd004632a928b26be03c41ef824b02fe04442f2935f2516515c0e6801107c2099c18b82e50d9a0cec130849f192104461ef824b0caa089c2f2935f01e2515c0e680110222099c1904111a51605fc9af80f1062e1f24541811106430f5c5e44111880e0b9419d82610822152c28f81110862094c05ed437017a0c821f0c26317910f7e9af80f107bb2f2499383db88b20f66a1b8ed6837306e476f820321350f5e9af826286a350d41a88be3169d0d461b5835119110f561bb905f24b24552031d3a303ae3094031843687a7) (ReplayFast.packedGroup 6 0x10203dc07308d23a341de842323e6057404480d504e1010600284c3002e021c942804b03ca08a400782b500f5009e01480a7250a0014261807308fe003c01387490ab201041cb81a506260df4925803702e61194234923301c60ec408f83bd084647cc040840d1d7900de16d837723ae3fd484991210aba03f401b88968083009c01480a7000a130c03981370636071c16c809308ce11a474686ed0082399c986815480830704155832b0081024e2ac8749014e4a1400284c308fe003c025807b01260ddc03e91d71fea424c0b491208127012c00782db20ee0d8407f808703c101ee0539285001e018403e8baf00f603fc37b8a93051e3262013c029014e4a1400284c3026e003c04983131a2648c40138465246605f4071c3b106ee03060e79096804f130c9188d1300e601c4013838b01820ec40ed40c1a56617fc0c282ae804f344c1cb84c3001e009c1b7817300c20b6c000853c81270e34058840d00b7003c04980f4804f009c043404b8382021ca3e4029879a00142618317026e0c64014801702a61bc4038847f001e000c0f4837110ee021c0259231250a079400782b500b5012e07480a5057e012c026816280b748c4942840d05460984000805a810f11b445f842280b745ec82e8fc902264422014c5e30051012e074807f008500a600284c3001e000c025817104ae195431f86e108960e0c0148356809700140078003071a0e1c0bb936b008b003c9fc4005897a12ec0028045015e0082022c00f0bce12ec0028147000612f425a80450096051c0398143002e0e540af8229025204ac092800f28962e8404392ab18e6016c1c981cd028a078407f408d843e5254377404b8096011400785e7097600140a38003097a3b34043c143024a04a45d08147289608a4095819d0326003c0d986cb00b211ac0be8061216601f49418bae8097011400785e7097600140a38003028604a40ce814700e6049ca25804b0ec61d6c18e90b480b70ddc03e9146809704940948ba10d961a5c0234045801e179c25d8005028e000c1148143025204940cd819300e6049c25e84b50d861af4022928f22ae2e84295804b067a0cfc130840d002e03440be9167025e0a5a025d28f00e633a4023c193071a0e1c1a181bf042a0e52001d45b0005001625d84bd008e038c0238005097a01c403980af06d21542023c005097a011c18c86bd062e054c0258137011a016c00b80c1250a021a097ce5b1f920aa40c5408782fa04bc04381b8825f003c68d82a90127032c9fc405b809601c409b8047250a12f40a984b5062e1af438787130632001417e86a9001e0e1c02d8399081a024c09794a5010a350418e81e706c6437c0ef828f19c104be039836904a9024e1c3942502f902360258071026e011c25e8153096a3aac18b86bd0632001400783690262030415a812f081e03a420280a5011a010c14b8092825f103409740c1897a12d4a1293df018104be1b4800f0306346c09782a8830701cc12a415b82ba0c12098c00f00b6103407a812f819609d2025c4bb000a4d7c1b4804a818312d4a3588bf02b6108a03cc07904fa04ba023c0050bce1b2c38284bb097a12d41149285001e179c0d986170d961a5c2e386910d5203040388073008e04c403e817d175e03fc54981730c1e322c6718cd5169a34a49ea413182fa0182060c5e70d96171c9af804b809603c2002c4bb097a12d4361855901820012071c0af19490306932820b06360f3c094814101820e6c1b081fc8183003c18f818703f9012e02580a50ab500160c180e30976156436184bd096a003c30f9285000a030418d83cf025205040388073026201f407f8baf212e0b940e741318636003c101806081830014942800f0d86187c0c180e30976156435f84bd096a11fc0f9806101822ebc07fccd90c1e336a060c61f06ee01f47fc91cd212e449426580ff0182358a030c61f06aa0ddc8e94005a50a003c361818301c612ec2ac86bf096a018418d83cf02520504038807303de0d84098836106360e6c0028283059907be18d800f03ea07bc101c1c102630b9417481310196302a0facc6d051e30fa030c4bb096a018425a84bb0d8615640c180e3001e12f469186bf03e605cc94281ef0c3e0ddc5938c691fea05bc72484051ed9060e25e84b50e72481c293840507fa3af2071c4bb0ab21afc36184bd096a11fc00780e31a460c4ca4892cb03ea080c0f9835502e601862fe8af3284e1ba49908061089a100c0c141f3862607ca101c00f06ee31447fc91cd212e474c07f8d6309f21fac42d81f3180a44920fac1f5189614dc58f41f5896a12ec36186bf0ab2038c69192cb06260e5c079813700e207cc0f781e10bfa2bcc37493211a8211340c184051d7907ce61182a683df37643b4812e83c307842c740e383de179c07141ef86360e6c0e0876105f504c61cd813081c70c6c1cd8769000a18fc00b80e283c313e459140f3a6be03ca0b9c00104f903ce20d840d01e5023e317808e829305cc0a44117a652045c1324079971e01e49c88b9a83a707cc0e941d58f2647f20e7c1e121b9013e0278bae839b44b482682b721fd03760fa820301ba3caa0e2cfcb20be22b48b7418f83160ab40b7818e8373062c7e4418f857a3d120c5d05d057a442201fc6bf0eb21d8401f40998316026200fc01f001e2532021c3990085))) (q (q (ReplayFast.packedGroup 6 0xf0c263813b246207c403f917f04d5012e0ca94db000900de0588004806b00045c84005801e001401b8017006a066c06380cb027e03b421183a70096023414e932328f62f12025c00f006a066c00281430a1a04fc065943f0c3e00fe99190b4806b00dc00b8005009603c40398035007e07e406980892646094201fc005006e0e9c002804b007e017e0958142807f03c4991803500e6012c01b8017000a000c0078143024a0e5401f805f0422085404780f5054a1b0c208826104ea01ec176818f05620ab203dce7104e9017e0a18125024e000c00782e1011e1af41788fe4807f00dc00b80f100e6012c0028143072a4c8c01a800f04a2085401f403581e2012c01b8017006a017c1cd807a80bf001401b83a7009600d4095807d01e100d60258005275a001401b83a701e2003c0018005006e012c03992010286064c0928081098a00d4918833f00be023e1d18722810304940c99201002e17845d080810d861af4a4a8b090c5e0b82040c2ef255a017a03dc07b243101f686a83b680db003c5e2404b809603c40398037002e01c40f181390a1a00140079323074e0944318803f073610940408653036900fe639806d01b2510c06c861f002e39c4130803f216901b630f83771f763d2c897816d0f5e0a3c58e405f8c3e31cc03683931ce2017c1d0406d8c3e0ddc099912e8097003c28680f10c3e01cc01b801700e2078c0029201074e00041d081071f7644bc82782cf026500de03e8036807b07e4142811a806f03cc002803d0096066c0a180cd01da032c063819b049601cc0388003001e13cc281850d0c3e01b40d6808d006e49f4263876d03a634a41b18297061e032413c8c1729d23072046c2f305ee180c988406d801e187c122824b01b5012e01e8245049603cc0258005000607e407a82af00da001c85a406d849601b404687970f121e6c0ce8655023902368f983c308220ffc07d80b880db017404b403d81e601cc02580050006003c01e81430336049409583c3292a0b741158bf5072a01b4047403d807a0e5c079807300e2012c002800f0a1a04e404b861f03e23b3491e87830f0202340eb80c3a4d642d2046c0c70646486c1de8dcb035e0e2a01ec0f300960014001803d073604a40fc81f100ca35040638e8f194e107c1fb838d02521d943ae864f0136030a01ec00301fa03fc208803d1a8a132201ec0fd01fe003c20880f300e6012c00183ff007a0674092812b16ba13241e18bc5268e11ac0bf808c807b003c01e40ff800a09fa07ec0f30096003c09c803c81e70014015407d8a1608a2025c04b26464cba025c07d265e00140cc8ebd032610440a18ecd19d2001c150804b03664d7485a404b800e065c0c980030a06131c0258f9701b70abc85a40b3801e08ac06d407da65e003c03e8655016501f6007807d070501e61c180d703c5001600293230006003c008807881670e1c03ec0d702b501e6059807d000a003c03c83190626498c1d581b30f0a4acc75d832c8167003c0c38079074a01f40078319072e03cc9338381016503ce0028137027a000c032815b07860e2a03ec07900fa49a400280790632003c09e8313000601f41e3801709925244039841106da0e0491d8297038501f603c8005027a003c1cb8137030e01f492b855900ca036e0ad838a80fb01e41898005000604f426292310992003ca48831900e60f0ca4a841125660db41c083b124760ddc14b83c480f3001409e8229000a01c400780790c3e0c5ca6c83b680f3001409b800f007a036c00b80f3000a04f409b831700fa01cc03882fd032a056c24d8ebd01fa10e425983cf000209f41db82e500f2051409940fd8736000c260807b017101f61cd8017000611fc00784c5036201ec02581e506ee01f47fa91751eda448484980fd1ba503ce00280db026e003c01e801701c7056c01483b681b7000c00280d5827a0f0c1c640058006003c00880048193337c5a58c1319b100169a7800480a7000402940c198a22d946244005a69a00140078003002100ce1c1832f02b205741958033271d02560cb8195020a2e8202fc12302650016286800f01e2032406580050c3e08da002c31300bd000e00180af00060014007809500e201cc14c80c106f6008425b80d181ae1542060c00500060304010c565004103060078005000602540398071096e061c2a84095827e051c25b8e148007106c04a83cd267e03040028095096e142c286840d001e000c07a80cd03a60a5c1b18d29061e0acc0fb91491f7605bc7a54081873607e40828080819f41dc10081f7019d0306206800504fd029e0c381e2812b02540028289027d026e0df81c104d6005a04ac02b000b0014057840d000a024e75e94c8810f06440f5408181120cd203bd425253a088c3a08526800b1034002813d1965018600792411789017e0078662808307148be4005800a03ca01ec1f11789000e2ee8002800b105c0024037a8ba012a013c027005350fc95982af03e216dc0cf4027818207dc0f69012800b0014261807300e204dc23f800f01b64a1401480a7004e005c02083970626344c043923103ca0ddc01b807d08d20ef421191f300ee0204044803d02fa026c691840d01a20a5c02f810115f900f68bc8ff9212e476404a8f6e806f018401e80368083009c00b8029014e001426181370636071c16c807b0126) (ReplayFast.packedGroup 6 0xc6007861f003602c401080f5018e03e4039950d007a000c2888051275e42d40dd85eb041a00c4238865504aa2c040b58c09074e0dbc0b2403399d20112018c655272d00860188021007a00cc01d933300b900ee1d7944b00b900ce018802101da04e403980710036003c01981d103c6109401d83eb007d00ee0108507006203b40018139003600cc0e88425021601cc03881e30a1e00f4206804102324af401d830680830744076807319d2000c09082110846041432a84111d5a42d49598d69018a033c02081568067003c0198303004200cc00783eb006204e4076807300e2006c0f18425007f195465584df24e604b2019c03d069600c4076807300e200840f180330042141c01880ed000604e4212810b19d200f4007943f081a42d4a25816b181100ee649850880674af46bf935d0b720d7a018c03d003602c40154021807a000c22684530a2204ac018839b004201a49138da3037a00cc08688bf08460622018c01b007a02c4226800308a6144401d800f0c3e00c4a1f803e806300f4018403b8256000c1ce922f019607442128217006604841088423009a13c43c1878b0f2600ec75d404188be0c2c1808c74807b04f400d800f0022106c0fd401b803649ac020800f007a032c6748bc4807b003c0258303007a03d400d807300960104007837519d201c40f18d030085012e01e80f50122010400d8139027a01cc038834b03c6012c56e807f0846046401490b48097006c0398071027a0d2c0f1803d01ea010467480032a3a02942d782230085010600d813d001e014c1d682d7003604f4007861f00020d2c1d08053075a141401e807300e213cc00181e3008201ac0db92cb2a260a7c99682e68083014c01e80f5003601cc09c809100822b749a8800f00020e8409e83ad0a0a187c03884f30006078c07b806b02161b3414f404180a600f407a801b001e00041d0813d075a187c09c807300e2000c20c951d26a2166c2d885b50f12012c0f1838917ee0364099804080d72f945da8bbf160e1c0c5ef4053801e006c30f803d027204f400185110186014603981bd00a2032c1de93d7287e2ec40464051a88206f4038842500a207748f385b90c06012c2784051a88206f4001922700660414045851e807b006c935803c8097000c212830c807b006c09e800f007a187c00383b7037a5104025931e807b006c076813900e601c401e8ce9076e06f4a2081e30052012e0a68043801e0dfa01ec01b01da03bc775801b007a0e5ca2083b6807b113400d80030a2204e409e90b500ca03b400181bd00d6056c21280290067350c913401b803633a401980608037006c01e950f027d00f6229801b0063000c0c4401b80620724007861f00364ec49208103007a0c4c06f403d80c2006e01881c908a60004018813b007a0e5c03f8313001e187c0758003081e104c28883a11dba027c5e682e7000a1b340ee81d90f76308c00e801b23fa063403b403d88720bf4279845300a500ce20a803181e2032c007832c805b2cd41714021a75e35fc28840058b5a52ca001c005000600cc0568021000a00cc0568093001e00b4286861f02720014019807100e602b414c837b000603b4018803781ae0fca018c1f9001631cc01881ed1c8d00ce0078187005a01c400280730aa9000e001800f002200b409b813d000a000c007803301d200dc00b83f3014207c41cb8bc4806f024486983b480670014049802d00e20014039829901da00cc0168137027a00140018397063249940bd81fd0b6a2a0a019c005005a04dc076807100e60a6400780510ace0342016c02d015e0012016c005265e5322002c003001e001401b839b025201fc01e807100e603a4077804b0c3e00cc0dd802d0086041403c807b027a512c0d1407b85ee07540464079847e0a32025c1290a1a0c5c16f80d28067001401e803702520e6c03f8033009601cc1a480d28097001401e803701d201c4094839b00fe003c18b8313009606f41728043016200d601a838319020a6c00083a0809702c418983b6806700f409e90b5037a001401e80e900e200dc094839b00fe010c09e80ef00e600b4082808d1f2e14340fc80b1190200cc1888e71006900f600280b1006e04a40a0850b09e652e417e825900a610e40304037800a02c4002803d01d201cc0388037002e012c0418043072a00a410e404b807a003c090832c807b0014058803d0096543c0a0404f814a02ac1ca404b882a001201ec03d2576001201ec037002e00141b9850d000600142858503006e04ec29d926307561e1401e93b100f900f617e800f087200f41bb8c4d163e06ac060403d801e187c0488add034203ac03f803d1dba079425c84af036607648fe807702fa013a01ec09508260d9201bc0050162012c01b800500f23b3403d8143032603a4039800f071600f4196407b809600dc00280791d9a03a40398071001e029c1c540798096001403d804b028e1434007861f03fd00de01b807880f706ec1b94079800a003c1c1807b00e603a403c803d178901e603d800501d201cc038804b001e064c03c814280f7012c00292b901360dca025c00f00060044002807b072e012c09e80e9078602cc15f404b800a003c0018011009601f49af94da80fb003c09d81f1065901ee007800300220354025800f00060044002809125760e3456e876d0ed2)) (q (ReplayFast.packedGroup 6 0x4f3a007c3130ca1002e326800580020014148800a800b003c002800117a9003e001800e802314c49e2400f800202a2006c553016a0e12002c64923d61934002400b80062a1a003c39f0ca10016003800f013e1f140058015001a00140a4400d872e001c3e2809f002a33a4118813d026e00bc005934f000219cc00f800f00264e042068645000a00449598c0707620454a68800d003100462dc84ef08222fd40088bcc802733a49c9813d005e1f141cb934f000219cc00f800f013e1a0c2ec931f2856004c30e94fb00320a5416d903104ca045200ac015000e027c005801707760994007800116fe09dc543401799d2001c9c985d90f8a0e5c04f8199002e3ebc19880550c39005e03394d8802b0e5c00387c5013e002c9a78edd002a33a4118934f000240d45c840158f8a0e5c04f8149003a0c740429392801b16dc3188116801730b4003c00325fe375c00381cb247e36d4005934f062607fa005c00325fe001c6eb81cb247e36d4993800d000249ac18983ad029e074a003c0031bae4bfc0069495013e000431880b70aae001c017804927ee002c52f81dd180e3ba42798281029d002e318809f046a478c0cf81f92565001e3188557016e3b74a4a86310aae02dc001800d25fe096c1ce8dd703fe3b5c175800724d2066400540078002001a006c0031bae33a400b934f001a0ffc6da81ff002a116200bc00d25fe02f46eb400da5fe375c93483ad05020e440a8838b062609cca39839d001a072c09e83292069005697f802f0671004623f92a9017d00360378556800f2f54543844117a5001600a801d00e9000e00280af000a000c0cb818108220092001c005015e006c001801104fd000e002800f001a0c0c00b83f3000601cc30f813d0272025c283870903fa07c46a081110132031c1de81a9005a001c096401b801a001400783030c3e005c07683f319d201940fc8137263e0edc002800d001e0c0c1f981f9012e187c6748020802f4d34007800d0c3e1c6c015400d800a02bc006802324d6006c00b950d028603d4001803d19d20eb428880512169008e0028017195a016c00dc00d00e20014039829901da005c001800f0036061c1f98551012e07e48f9804b29e61dac6b48ce925660eda00dc00d000a005c0078cad0036050c0948021808e4fe200dc005001a005c65680ed001e00dc04b4017801a001409b801101d202840bc80168023003400880f50196003c1968071000a01cc14c800f06f64fe2008c00d026e0014001800f00ca0fcc2da83d10022061a006c005015e03e40068005265e0cda006c0af0009001e042810e800b003401080070006514c00293330071003601080730036001c0028003001a07a4a248df900710036002801b000e1e242ce831f00060034003800501620092010c0050206001e0028021000e009c00d8253013a003c30f802300e604d4014803101a500a600380270036003c30f81350042094c04e8375004604dc0f8815b033e0482013c021000a4902011c021000a02c49334021800e003c019861e800f00140038071004e01cc00d802104a6027406980230052050c09480318196048407a821b0432340a014c253013a028c9334027801e0cb401980070042006c0018027028604a4a1f812b000a01141d683a7174e03d41248358804f00840cd801b028500860108007026e009c12980cb03e202740ad8035062e00c4014940e806b001c09b802703e2094c04e815b01960084935800f007601fca0784230052041418980348077009c018c0cb000a03d2013c00f065a00860038003004201cc59d40078062001c00280f90392006c00180270632495c01d4027800e00140304007970a00160038005073a0e5c036400d80020c52003c01b000a06740a1840d0041001600d800f004e00fc03980050606001c069800d076e010c2fd808900b1003600280030082003c30f87070bb60b8c386800d07d61d643684041807e003c002861f0036009c09380730606034c011800704720efc9fc4005804e006c02f802700364eb4013803f008249ac00d8143024a064c0398003001e012c0029157251e33a45e2817500b20ecc02b4005801e0014025c72300020e84a7b82d1228d010600d802700be0102023c07303a2012a020c041007e01cc013801b0006050c094804723e216b40274047804e006c01f80ed00e601040778047002e0e9c12880d304220112023c003003601340238d2319d21b32023c01b000601cc0a18129021200149478769008d0016002804fa97642d2026c143025204940398127009a48f43c283bf287e42d2026c143025201cc001800f02c24fe4025c0d304220482020d323007f009c018c01b028d009e206801b001e0084018813700ca009c30f9491007d009e018813700ca03b40108026807f04d40204027826e000c01f831324d6012c00b926924c610940ad856b02fa009a025d26b06320c4c00d8003001e24ec000893d07422e44025815b20ee344c3b5838a80970e845c88315172500fe935803e8083003c0c380e2807f04dc00d800f007e005c0ad8c81076e00a4172813500020e8414d8b90807f059c021403d801e0b5a01dc001062a021a018c01b004200c40a0800f030e013a018c01b2699008600780108037008400d80b124ce0094019801b01620084a868ebd1a8200f401883ad0089) (q (ReplayFast.packedGroup 3 0x348c670800d075a32b466c9437186e2d2a006ccdf189e35941898c7a8013001c64b800117aa00246918ce08013001c64b800117aa02ec9c58c8700120d4c6274009800e325c0008bd501764e2c643872d040e33a466f8ad5001a20c44158011115603840098b4b186e002466c941719810036193936116960034669401195aa001c64b800117aa02ec9c58c8719d2187c3fc87e9002e004c5a581a7186e004466c92690892090c11e8cb701ba039a00bc007192e00045ea80bb2716321c56a843901ca00440098b4a8023052c93c8d3b0022336200acab315ae2a9455b8d6515b1004e1bd93930026018c656401386f6) (ReplayFast.packedGroup 2 0x6002c3288005000233a405d8291000e4e2c6918014800f003c0008291000a02ec9c58ab7075a37346568ad315b229cc003820713c9001e6568a731b9a2b641d68ad327162adc99394370fee2a92000c00700022f5464b8ce901764e2c6438009264e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32098 : (runProg 6 (evenMask 217) (s32098,get4 s32098 0) p32098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h24 h36 h74 h76 h80 h84 h88 h90 h100 h102 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32098 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,Z7175,(R u1 Z3 1)⟩,⟨(R u24 (R u20 Z988 20) 24),(R (R Z4578 u36 36) u100 100),(R u24 (R u20 Z988 20) 24),(R u24 (R u20 Z988 20) 24)⟩,⟨(R u102 Z1955 102),(R Z5428 u90 90),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2634 113),Z6300,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3762,Z7273,(R u65 Z225 65)⟩,⟨(R u24 (R u20 Z1193 20) 24),Z4786,(R u24 (R u20 Z1193 20) 24),(R u24 (R u20 Z1193 20) 24)⟩,⟨Z2137,(R (R Z5653 u36 36) u100 100),Z2137,Z2137⟩,⟨(R u118 Z2896 118),Z6584,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u1 Z423 1),Z4138,Z7575,(R u1 Z423 1)⟩,⟨(R u20 Z1396 20),Z5076,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2271,Z5856,Z2271,Z2271⟩,⟨Z3095,Z6875,Z3095,Z3095⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z4396 u90 90),Z7737,(R (R Z719 u74 74) u80 80)⟩,⟨Z1546,Z5320,Z1546,Z1546⟩,⟨Z2466,(R Z6108 u74 74),Z2466,Z2466⟩,⟨(R u127 Z3248 127),(R Z7046 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3566,Z7194,(R u65 Z27 65)⟩,⟨Z1072,Z4646,Z1072,Z1072⟩,⟨Z1978,Z5489,Z1978,Z1978⟩,⟨(R (R Z2699 u84 84) u100 100),Z6416,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨Z275,Z3861,Z7321,Z275⟩,⟨Z1277,Z4811,Z1277,Z1277⟩,⟨Z2153,Z5734,Z2153,Z2153⟩,⟨(R u113 Z2955 113),Z6656,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z525 15),Z4180,Z7624,(R u15 Z525 15)⟩,⟨Z1465,(R Z5108 u90 90),Z1465,Z1465⟩,⟨Z2319,Z5964,Z2319,Z2319⟩,⟨Z3120,Z6909,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z754 79),Z4438,Z7781,(R u79 Z754 79)⟩,⟨(R u24 Z1617 24),Z5340,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2510 49),(R Z6168 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3264,(R Z7096 u74 74),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,Z7227,(R u1 Z45 1)⟩,⟨(R u118 Z1109 118),Z4688,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2050,(R Z5539 u90 90),Z2050,Z2050⟩,⟨(R u118 Z2788 118),Z6474,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3886,Z7348,(R u15 Z315 15)⟩,⟨Z1298,Z4852,Z1298,Z1298⟩,⟨(R Z2184 u74 74),(R (R Z5771 u36 36) u100 100),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3002,Z6720,Z3002,Z3002⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u80 80),Z4288,Z7670,(R (R u76 (R Z613 u74 74) 76) u80 80)⟩,⟨Z1497,(R (R Z5149 u36 36) u100 100),Z1497,Z1497⟩,⟨Z2361,Z6012,Z2361,Z2361⟩,⟨(R u127 Z3164 127),Z6943,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4486,Z7826,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1712,Z5368,Z1712,Z1712⟩,⟨(R u113 Z2535 113),Z6208,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3297 127),(R Z7119 u74 74),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,Z7247,(R u65 Z118 65)⟩,⟨Z1174,Z4726,Z1174,Z1174⟩,⟨Z2107,(R Z5569 u90 90),Z2107,Z2107⟩,⟨(R u127 Z2834 127),Z6532,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4018,Z7396,(R u24 Z369 24)⟩,⟨Z1364,Z4885,Z1364,Z1364⟩,⟨Z2214,(R (R Z5787 u36 36) u100 100),Z2214,Z2214⟩,⟨(R u127 Z3050 127),Z6768,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4330 u36 36) u100 100),Z7707,(R u79 Z660 79)⟩,⟨Z1514,Z5178,Z1514,Z1514⟩,⟨Z2390,Z6066,Z2390,Z2390⟩,⟨(R u118 Z3214 118),Z7000,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u24 (R u20 Z971 20) 24),Z4538,(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R Z1814 u100 100),Z5398,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6248,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3375,(R Z7147 u74 74),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,Z7179,(R u1 Z9 1)⟩,⟨Z1025,(R (R Z4586 u36 36) u100 100),Z1025,Z1025⟩,⟨(R u118 (R u102 Z1960 102) 118),Z5457,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨Z2647,Z6312,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z237 65),Z3771,Z7278,(R u65 Z237 65)⟩,⟨(R u24 Z1197 24),Z4791,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2141,(R (R Z5671 u36 36) u100 100),Z2141,Z2141⟩,⟨Z2912,Z6604,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z449 65),Z4146,Z7584,(R u65 Z449 65)⟩,⟨(R u20 Z1403 20),Z5083,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2280,Z5863,Z2280,Z2280⟩,⟨Z3105,(R Z6891 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z726 15),(R Z4404 u90 90),Z7747,(R u15 Z726 15)⟩,⟨Z1550,Z5326,Z1550,Z1550⟩,⟨Z2475,(R Z6128 u74 74),Z2475,Z2475⟩,⟨(R u127 Z3252 127),(R Z7050 u74 74),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,Z7199,(R u65 Z31 65)⟩,⟨(R u24 Z1077 24),Z4656,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1989,(R Z5509 u90 90),Z1989,Z1989⟩,⟨(R u49 Z2719 49),Z6430,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z285,Z3868,Z7334,Z285⟩,⟨(R Z1285 u90 90),(R Z4819 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2159,Z5746,Z2159,Z2159⟩,⟨Z2965,Z6672,Z2965,Z2965⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4254,Z7631,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1478,(R Z5112 u90 90),Z1478,Z1478⟩,⟨Z2343,Z5978,Z2343,Z2343⟩,⟨Z3124,Z6913,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z761 15),Z4452,Z7790,(R u15 Z761 15)⟩,⟨(R Z1655 u80 80),Z5348,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2520 49),Z6182,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3268 63),(R Z7101 u74 74),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,Z7232,(R u65 Z67 65)⟩,⟨Z1119,Z4696,Z1119,Z1119⟩,⟨(R u102 Z2058 102),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u118 (R u102 Z2793 102) 118),Z6484,(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3986,Z7356,(R u79 Z331 79)⟩,⟨Z1302,Z4858,Z1302,Z1302⟩,⟨(R Z2188 u74 74),(R (R Z5775 u36 36) u100 100),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3012,(R Z6742 u74 74),Z3012,Z3012⟩⟩,⟨⟨Z618,Z4298,Z7682,Z618⟩,⟨Z1502,(R (R Z5153 u36 36) u100 100),Z1502,Z1502⟩,⟨(R u102 Z2376 102),Z6028,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3177,Z6976,Z3177,Z3177⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4496,Z7834,(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1736 u36 36),Z5372,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2539 113),Z6216,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3316,(R Z7124 u74 74),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3724,Z7253,(R u65 Z129 65)⟩,⟨(R Z1180 u88 88),Z4752,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2113,(R Z5577 u90 90),Z2113,Z2113⟩,⟨(R u127 Z2847 127),Z6540,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z380,Z4028,Z7435,Z380⟩,⟨Z1371,Z4889,Z1371,Z1371⟩,⟨Z2236,Z5824,Z2236,Z2236⟩,⟨(R u127 Z3061 127),Z6792,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z684,Z4348,Z7715,Z684⟩,⟨Z1518,Z5183,Z1518,Z1518⟩,⟨(R u102 Z2394 102),Z6074,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u118 Z3221 118),Z7023,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u24 (R u20 Z975 20) 24),Z4550,(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,⟨Z1885,Z5403,Z1885,Z1885⟩,⟨(R u113 Z2576 113),Z6260,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3397,(R Z7157 u74 74),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,Z7183,(R u65 Z19 65)⟩,⟨Z1052,Z4626,Z1052,Z1052⟩,⟨(R u118 (R u102 Z1964 102) 118),(R (R Z5466 u36 36) u100 100),(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R Z2668 u36 36),Z6332,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z247,Z3830,Z7283,Z247⟩,⟨(R u24 (R u20 Z1201 20) 24),Z4797,(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨Z2145,(R (R Z5710 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u49 Z2929 49),Z6620,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z478,Z4162,Z7596,Z478⟩,⟨(R u20 Z1412 20),(R Z5088 u90 90),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2289 u100 100),Z5886,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3111,(R Z6896 u74 74),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z741 15),(R Z4412 u90 90),Z7755,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5330 u36 36) u90 90) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2479,(R Z6140 u74 74),Z2479,Z2479⟩,⟨(R u127 Z3256 127),(R Z7061 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,Z7217,(R u1 Z36 1)⟩,⟨Z1082,Z4668,Z1082,Z1082⟩,⟨Z2025,(R (R (R Z5522 u36 36) u90 90) u100 100),Z2025,Z2025⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6440,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u102 Z289 102),Z3876,Z7338,(R u102 Z289 102)⟩,⟨Z1290,(R Z4823 u90 90),Z1290,Z1290⟩,⟨Z2167,(R (R Z5762 u36 36) u100 100),Z2167,Z2167⟩,⟨Z2984,Z6685,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z555 79),Z4262,Z7642,(R u79 Z555 79)⟩,⟨Z1482,(R (R Z5128 u36 36) u100 100),Z1482,Z1482⟩,⟨Z2348,Z5990,Z2348,Z2348⟩,⟨(R u63 Z3138 63),Z6921,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4462,Z7807,(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5352,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2527 113),Z6190,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),(R Z7107 u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3668,Z7237,(R u1 Z91 1)⟩,⟨(R Z1123 u88 88),Z4706,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u102 Z2070 102),(R (R (R Z5549 u36 36) u90 90) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u118 Z2797 118),Z6500,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3996 u90 90),Z7380,(R u79 Z341 79)⟩,⟨Z1306,(R (R Z4863 u36 36) u100 100),Z1306,Z1306⟩,⟨Z2193,(R (R Z5779 u36 36) u100 100),Z2193,Z2193⟩,⟨(R Z3016 u90 90),Z6751,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z645 79),Z4306,Z7691,(R u79 Z645 79)⟩,⟨Z1506,Z5166,Z1506,Z1506⟩,⟨(R u102 Z2382 102),Z6040,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3200,Z6985,Z3200,Z3200⟩⟩,⟨⟨Z917,Z4510,Z7841,Z917⟩,⟨(R Z1762 u100 100),(R (R Z5377 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2545 49),Z6224,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3323,(R Z7131 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3739,Z7258,(R u76 Z172 76)⟩,⟨(R u24 Z1185 24),Z4756,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2122,(R Z5585 u90 90),Z2122,Z2122⟩,⟨Z2855,Z6552,Z2855,Z2855⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4036,Z7440,(R (R Z400 u80 80) u88 88)⟩,⟨Z1381,Z4897,Z1381,Z1381⟩,⟨Z2241,Z5844,Z2241,Z2241⟩,⟨Z3071,Z6832,Z3071,Z3071⟩⟩,⟨⟨Z690,Z4368,Z7722,Z690⟩,⟨Z1529,Z5187,Z1529,Z1529⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6084,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),(R Z7037 u74 74),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u20 Z980 20),(R (R Z4564 u36 36) u100 100),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1894 u38 38),Z5412,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2598 49),Z6272,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,(R Z7162 u74 74),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3553,Z7189,(R u65 Z23 65)⟩,⟨Z1063,Z4634,Z1063,Z1063⟩,⟨(R u102 Z1968 102),(R (R Z5470 u36 36) u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2695 u84 84),Z6404,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R Z270 u38 38),Z3854,Z7289,(R Z270 u38 38)⟩,⟨Z1259,(R (R Z4803 u36 36) u100 100),Z1259,Z1259⟩,⟨Z2149,(R (R Z5715 u36 36) u100 100),Z2149,Z2149⟩,⟨(R u113 Z2946 113),Z6640,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4170,Z7613,(R Z483 u12 12)⟩,⟨(R u76 Z1439 76),Z5099,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2304,Z5956,Z2304,Z2304⟩,⟨Z3115,Z6904,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z750 79),Z4424,Z7762,(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5335 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2503 u80 80),(R Z6152 u74 74),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨(R u127 Z3260 127),(R Z7067 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,Z7222,(R u1 Z41 1)⟩,⟨(R u24 Z1090 24),Z4676,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2030,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2030,Z2030⟩,⟨(R u113 Z2745 113),Z6460,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z300,Z3881,Z7343,Z300⟩,⟨Z1294,Z4842,Z1294,Z1294⟩,⟨Z2174,(R (R Z5766 u36 36) u100 100),Z2174,Z2174⟩,⟨Z2991,Z6697,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z600 76),Z4270,Z7651,(R u76 Z600 76)⟩,⟨Z1493,(R (R Z5138 u36 36) u100 100),Z1493,Z1493⟩,⟨Z2354,Z5998,Z2354,Z2354⟩,⟨(R u127 Z3153 127),Z6937,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4474 u36 36) u100 100),Z7814,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5360,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),Z6198,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3293 127),(R Z7113 u74 74),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3694,Z7241,(R u1 Z104 1)⟩,⟨Z1155,Z4716,Z1155,Z1155⟩,⟨(R Z2081 u100 100),(R Z5563 u90 90),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2806,Z6516,Z2806,Z2806⟩⟩,⟨⟨Z349,Z4006,Z7389,Z349⟩,⟨Z1341,(R (R Z4867 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2204,(R (R Z5783 u36 36) u100 100),Z2204,Z2204⟩,⟨(R u63 Z3025 63),Z6759,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4320,Z7697,(R u79 Z656 79)⟩,⟨Z1510,Z5174,Z1510,Z1510⟩,⟨Z2386,Z6058,Z2386,Z2386⟩,⟨(R u118 Z3208 118),Z6991,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R Z965 u84 84),Z4522,Z7850,(R Z965 u84 84)⟩,⟨(R Z1788 u36 36),(R (R Z5381 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6236,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3353,(R Z7136 u74 74),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3758,Z7266,(R u1 Z200 1)⟩,⟨(R u24 (R u20 Z1189 20) 24),Z4766,(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨Z2133,(R (R Z5613 u36 36) u100 100),Z2133,Z2133⟩,⟨(R u24 Z2878 24),Z6566,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4048,Z7569,(R (R Z405 u80 80) u88 88)⟩,⟨Z1392,Z4903,Z1392,Z1392⟩,⟨Z2248,Z5849,Z2248,Z2248⟩,⟨Z3086,Z6842,Z3086,Z3086⟩⟩,⟨⟨Z705,(R Z4378 u90 90),Z7727,Z705⟩,⟨Z1536,Z5314,Z1536,Z1536⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6100,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3240 63),(R Z7042 u74 74),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u20 Z984 20),(R (R Z4570 u36 36) u100 100),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u102 Z1906 102),(R Z5419 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2623 113),Z6282,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,(R Z7167 u74 74),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,Z7176,(R u1 Z4 1)⟩,⟨(R u24 (R u20 Z989 20) 24),(R (R Z4580 u36 36) u100 100),(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨(R u118 (R u102 Z1956 102) 118),(R Z5430 u90 90),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u113 Z2635 113),Z6304,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,Z7274,(R u65 Z226 65)⟩,⟨(R u24 (R u20 Z1194 20) 24),Z4787,(R u24 (R u20 Z1194 20) 24),(R u24 (R u20 Z1194 20) 24)⟩,⟨Z2138,Z5660,Z2138,Z2138⟩,⟨(R u118 Z2897 118),Z6588,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u1 Z426 1),Z4140,Z7577,(R u1 Z426 1)⟩,⟨Z1398,Z5077,Z1398,Z1398⟩,⟨(R u76 Z2272 76),Z5857,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3096,Z6882,Z3096,Z3096⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4398 u90 90),Z7740,(R (R Z720 u74 74) u80 80)⟩,⟨(R Z1547 u90 90),Z5323,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2467,(R Z6112 u74 74),Z2467,Z2467⟩,⟨(R u127 Z3249 127),(R Z7047 u74 74),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,Z7195,(R u65 Z28 65)⟩,⟨Z1074,Z4648,Z1074,Z1074⟩,⟨Z1980,Z5491,Z1980,Z1980⟩,⟨Z2700,Z6420,Z2700,Z2700⟩⟩,⟨⟨Z276,Z3863,Z7327,Z276⟩,⟨Z1280,(R Z4815 u90 90),Z1280,Z1280⟩,⟨Z2154,Z5735,Z2154,Z2154⟩,⟨(R u113 Z2956 113),Z6660,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4184,Z7626,(R u15 Z531 15)⟩,⟨Z1468,(R Z5109 u90 90),Z1468,Z1468⟩,⟨Z2327,Z5966,Z2327,Z2327⟩,⟨Z3121,Z6910,Z3121,Z3121⟩⟩,⟨⟨(R u79 Z755 79),Z4440,Z7782,(R u79 Z755 79)⟩,⟨Z1629,Z5341,Z1629,Z1629⟩,⟨(R u49 Z2514 49),Z6170,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),(R Z7097 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,Z7229,(R u65 Z62 65)⟩,⟨Z1110,Z4690,Z1110,Z1110⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5541 u90 90),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u118 (R u102 Z2789 102) 118),Z6476,(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3958,Z7349,(R u15 Z318 15)⟩,⟨Z1299,Z4854,Z1299,Z1299⟩,⟨(R Z2185 u74 74),(R (R Z5772 u36 36) u100 100),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3003,(R Z6731 u74 74),Z3003,Z3003⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u80 80),Z4290,Z7675,(R (R u76 (R Z614 u74 74) 76) u80 80)⟩,⟨Z1499,(R (R Z5150 u36 36) u100 100),Z1499,Z1499⟩,⟨Z2364,Z6016,Z2364,Z2364⟩,⟨(R u127 Z3165 127),Z6945,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z864,Z4490,Z7827,Z864⟩,⟨(R (R Z1733 u36 36) u38 38),Z5369,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2536 113),Z6210,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3298 127),(R Z7121 u74 74),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,Z7248,(R u65 Z126 65)⟩,⟨(R Z1176 u88 88),Z4728,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2108,(R Z5571 u90 90),Z2108,Z2108⟩,⟨(R u127 Z2837 127),Z6534,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u24 Z372 24),Z4022,Z7425,(R u24 Z372 24)⟩,⟨Z1366,Z4886,Z1366,Z1366⟩,⟨Z2217,(R (R Z5788 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u127 Z3051 127),Z6774,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z669,(R (R Z4332 u36 36) u100 100),Z7709,Z669⟩,⟨Z1515,Z5179,Z1515,Z1515⟩,⟨(R u102 Z2391 102),Z6068,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3216,Z7016,Z3216,Z3216⟩⟩,⟨⟨(R u20 Z972 20),Z4542,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z1815 u100 100),Z5400,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6252,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3376,(R Z7151 u74 74),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,Z7180,(R u1 Z12 1)⟩,⟨Z1046,(R (R Z4588 u36 36) u100 100),Z1046,Z1046⟩,⟨(R u102 Z1961 102),Z5460,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u20 Z2654 20),Z6320,(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R u65 Z238 65),Z3794,Z7279,(R u65 Z238 65)⟩,⟨(R u24 Z1198 24),Z4792,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2142,Z5688,Z2142,Z2142⟩,⟨(R u49 Z2920 49),Z6608,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4150 u36 36) u100 100),Z7585,(R u65 Z450 65)⟩,⟨(R u20 Z1405 20),Z5084,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u76 Z2281 76),Z5865,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3106,(R Z6892 u74 74),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z727 15),(R Z4406 u90 90),Z7750,(R u15 Z727 15)⟩,⟨(R Z1551 u90 90),(R Z5327 u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2476,(R Z6130 u74 74),Z2476,Z2476⟩,⟨(R u127 Z3253 127),(R Z7052 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z7201,(R u65 Z32 65)⟩,⟨(R u24 Z1078 24),Z4660,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z1990,(R Z5510 u90 90),Z1990,Z1990⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6432,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u102 Z286 102),Z3873,Z7335,(R u102 Z286 102)⟩,⟨(R Z1286 u90 90),(R Z4820 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2163,Z5747,Z2163,Z2163⟩,⟨Z2977,Z6674,Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4256,Z7638,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1479,(R Z5114 u90 90),Z1479,Z1479⟩,⟨Z2344,Z5980,Z2344,Z2344⟩,⟨(R u63 Z3127 63),Z6914,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4456,Z7793,(R u15 Z762 15)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5349,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),Z6184,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),(R Z7102 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,Z7233,(R u65 Z68 65)⟩,⟨(R u118 Z1120 118),Z4698,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨(R u102 Z2059 102),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u118 Z2794 118),Z6492,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3988,Z7359,(R u79 Z334 79)⟩,⟨Z1303,(R (R Z4860 u36 36) u100 100),Z1303,Z1303⟩,⟨Z2189,(R (R Z5776 u36 36) u100 100),Z2189,Z2189⟩,⟨(R Z3013 u90 90),(R Z6747 u74 74),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4300,Z7686,(R u15 Z621 15)⟩,⟨Z1503,(R (R Z5154 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u102 Z2379 102),(R Z6032 u74 74),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3196,Z6979,Z3196,Z3196⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4500,Z7836,(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1737 u38 38),(R (R Z5374 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2540 113),Z6218,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,(R Z7125 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3729,Z7254,(R u65 Z130 65)⟩,⟨Z1181,Z4753,Z1181,Z1181⟩,⟨Z2115,(R Z5580 u90 90),Z2115,Z2115⟩,⟨(R u127 Z2849 127),Z6542,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z383,Z4030,Z7436,Z383⟩,⟨Z1375,Z4890,Z1375,Z1375⟩,⟨Z2237,Z5828,Z2237,Z2237⟩,⟨(R u127 Z3062 127),Z6817,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z686,Z4352,Z7717,Z686⟩,⟨Z1519,Z5184,Z1519,Z1519⟩,⟨Z2397,Z6076,Z2397,Z2397⟩,⟨Z3222,Z7026,Z3222,Z3222⟩⟩,⟨⟨(R u24 (R u20 Z976 20) 24),(R (R Z4558 u36 36) u100 100),(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨Z1887,Z5404,Z1887,Z1887⟩,⟨(R u113 Z2577 113),Z6264,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3412,(R Z7158 u74 74),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,Z7184,(R u65 Z20 65)⟩,⟨Z1053,Z4628,Z1053,Z1053⟩,⟨(R u102 Z1965 102),(R (R Z5467 u36 36) u100 100),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2678,Z6336,Z2678,Z2678⟩⟩,⟨⟨Z261,Z3842,Z7284,Z261⟩,⟨(R u24 Z1202 24),Z4798,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2146,(R (R Z5711 u36 36) u100 100),Z2146,Z2146⟩,⟨(R u49 Z2932 49),Z6628,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z480 u12 12),Z4164,Z7604,(R Z480 u12 12)⟩,⟨(R u76 Z1426 76),Z5090,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2295,Z5890,Z2295,Z2295⟩,⟨Z3112,(R Z6900 u74 74),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z747 79),(R Z4418 u90 90),Z7756,(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5332 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2491,(R Z6144 u74 74),Z2491,Z2491⟩,⟨(R u127 Z3257 127),(R Z7062 u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7218,(R u1 Z37 1)⟩,⟨Z1084,Z4670,Z1084,Z1084⟩,⟨Z2027,(R Z5525 u90 90),Z2027,Z2027⟩,⟨(R u113 Z2738 113),Z6448,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3878,Z7339,(R u102 Z291 102)⟩,⟨Z1291,(R (R Z4828 u36 36) u100 100),Z1291,Z1291⟩,⟨Z2168,(R (R Z5763 u36 36) u100 100),Z2168,Z2168⟩,⟨Z2986,Z6686,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z556 79),Z4264,Z7643,(R u79 Z556 79)⟩,⟨Z1483,Z5133,Z1483,Z1483⟩,⟨Z2349,Z5992,Z2349,Z2349⟩,⟨(R u63 Z3140 63),Z6929,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4464,Z7808,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5353 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2528 113),Z6192,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3274 63),(R Z7108 u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3670,Z7238,(R u1 Z92 1)⟩,⟨Z1129,Z4708,Z1129,Z1129⟩,⟨(R u102 Z2071 102),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u118 (R u102 Z2798 102) 118),Z6504,(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3998,Z7385,(R u79 Z343 79)⟩,⟨Z1307,(R (R Z4864 u36 36) u100 100),Z1307,Z1307⟩,⟨Z2197,(R (R Z5780 u36 36) u100 100),Z2197,Z2197⟩,⟨(R Z3017 u90 90),Z6752,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z646 79),Z4308,Z7692,(R u79 Z646 79)⟩,⟨Z1507,Z5167,Z1507,Z1507⟩,⟨(R u102 Z2383 102),Z6042,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3201 u54 54),Z6986,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u20 Z922 20),Z4512,Z7843,(R u20 Z922 20)⟩,⟨Z1765,(R (R Z5378 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u49 Z2549 49),Z6230,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,(R Z7132 u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3741,Z7260,(R u76 Z178 76)⟩,⟨(R u24 Z1186 24),(R (R Z4758 u36 36) u100 100),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2125,(R (R Z5598 u36 36) u100 100),Z2125,Z2125⟩,⟨Z2859,Z6556,Z2859,Z2859⟩⟩,⟨⟨(R Z401 u80 80),Z4038,Z7441,(R Z401 u80 80)⟩,⟨Z1388,Z4898,Z1388,Z1388⟩,⟨Z2242,Z5845,Z2242,Z2242⟩,⟨Z3073,Z6834,Z3073,Z3073⟩⟩,⟨⟨Z691,(R Z4372 u90 90),Z7723,Z691⟩,⟨Z1530,Z5188,Z1530,Z1530⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6088,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7038 u74 74),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u24 (R u20 Z981 20) 24),(R (R Z4565 u36 36) u100 100),(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,⟨(R Z1896 u38 38),Z5414,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2610 49),Z6274,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,(R Z7163 u74 74),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3559,Z7190,(R u65 Z24 65)⟩,⟨Z1065,Z4636,Z1065,Z1065⟩,⟨(R u118 (R u102 Z1969 102) 118),(R (R Z5471 u36 36) u100 100),(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6408,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R Z271 u38 38),Z3858,Z7291,(R Z271 u38 38)⟩,⟨Z1260,Z4806,Z1260,Z1260⟩,⟨Z2150,(R (R Z5716 u36 36) u100 100),Z2150,Z2150⟩,⟨(R u113 Z2947 113),Z6644,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z484,Z4172,Z7617,Z484⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5103 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2312,(R Z5958 u74 74),Z2312,Z2312⟩,⟨Z3117,Z6905,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z751 79),Z4426,Z7763,(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5336 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2504 u80 80),(R Z6156 u74 74),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R u127 Z3261 127),(R Z7073 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,Z7223,(R u1 Z42 1)⟩,⟨Z1093,Z4680,Z1093,Z1093⟩,⟨Z2038,(R Z5535 u90 90),Z2038,Z2038⟩,⟨(R u118 (R u102 Z2782 102) 118),Z6464,(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3882,Z7344,(R u15 Z308 15)⟩,⟨Z1295,Z4843,Z1295,Z1295⟩,⟨Z2176,(R (R Z5768 u36 36) u100 100),Z2176,Z2176⟩,⟨Z2992,Z6700,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z601 76),Z4272,Z7652,(R u76 Z601 76)⟩,⟨Z1494,Z5143,Z1494,Z1494⟩,⟨Z2355,Z6002,Z2355,Z2355⟩,⟨(R u127 Z3154 127),Z6939,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4476 u36 36) u100 100),Z7816,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5362,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2532 113),Z6200,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3294 127),(R Z7115 u74 74),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3697,Z7243,(R u65 Z115 65)⟩,⟨Z1167,Z4720,Z1167,Z1167⟩,⟨Z2083,(R Z5566 u90 90),Z2083,Z2083⟩,⟨(R u63 Z2814 63),Z6518,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z353,Z4008,Z7391,Z353⟩,⟨Z1343,Z4877,Z1343,Z1343⟩,⟨Z2209,(R (R Z5784 u36 36) u100 100),Z2209,Z2209⟩,⟨(R u63 Z3037 63),Z6760,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4324,Z7699,(R u79 Z657 79)⟩,⟨Z1511,Z5175,Z1511,Z1511⟩,⟨Z2387,Z6060,Z2387,Z2387⟩,⟨Z3210,Z6992,Z3210,Z3210⟩⟩,⟨⟨(R Z966 u84 84),Z4526,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1789 u36 36),Z5393,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2569 113),Z6242,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3359,(R Z7137 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3759,Z7267,(R u1 Z201 1)⟩,⟨(R u24 Z1190 24),Z4767,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2134,(R (R Z5614 u36 36) u100 100),Z2134,Z2134⟩,⟨(R Z2880 u54 54),Z6568,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z406,Z4128,Z7572,Z406⟩,⟨Z1393,Z5073,Z1393,Z1393⟩,⟨Z2254,Z5850,Z2254,Z2254⟩,⟨Z3088,Z6847,Z3088,Z3088⟩⟩,⟨⟨Z707,(R (R (R Z4382 u36 36) u90 90) u100 100),Z7729,Z707⟩,⟨Z1540,Z5315,Z1540,Z1540⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6102 u74 74),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),(R Z7043 u74 74),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u20 Z985 20),(R (R Z4572 u36 36) u100 100),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1923,(R Z5420 u90 90),Z1923,Z1923⟩,⟨(R u113 Z2624 113),Z6284,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,(R Z7169 u74 74),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3467,Z7177,(R u1 Z5 1)⟩,⟨(R u20 Z990 20),(R (R Z4582 u36 36) u100 100),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u102 Z1957 102),(R (R Z5444 u36 36) u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2636 113),Z6308,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,Z7275,(R u65 Z227 65)⟩,⟨(R u24 (R u20 Z1195 20) 24),Z4788,(R u24 (R u20 Z1195 20) 24),(R u24 (R u20 Z1195 20) 24)⟩,⟨Z2139,(R (R Z5668 u36 36) u100 100),Z2139,Z2139⟩,⟨(R u118 Z2899 118),Z6592,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u65 Z446 65),Z4142,Z7581,(R u65 Z446 65)⟩,⟨(R u20 Z1399 20),(R (R Z5078 u36 36) u100 100),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u76 Z2275 76),Z5858,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3097,(R Z6884 u74 74),Z3097,Z3097⟩⟩,⟨⟨(R Z721 u80 80),(R Z4400 u90 90),Z7743,(R Z721 u80 80)⟩,⟨(R Z1548 u90 90),Z5324,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2468,(R Z6120 u74 74),Z2468,Z2468⟩,⟨(R u127 Z3250 127),(R Z7048 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,Z7196,(R u65 Z29 65)⟩,⟨Z1075,Z4650,Z1075,Z1075⟩,⟨Z1981,Z5503,Z1981,Z1981⟩,⟨(R u49 Z2712 49),Z6424,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3864,Z7331,(R u102 Z277 102)⟩,⟨(R Z1282 u90 90),(R (R (R Z4816 u36 36) u90 90) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2155,Z5736,Z2155,Z2155⟩,⟨(R u113 Z2958 113),Z6664,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4186,Z7627,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1470,(R Z5110 u90 90),Z1470,Z1470⟩,⟨Z2340,Z5968,Z2340,Z2340⟩,⟨Z3122,Z6911,Z3122,Z3122⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z4444,Z7783,(R (R u79 Z757 79) u80 80)⟩,⟨Z1645,(R (R Z5342 u36 36) u100 100),Z1645,Z1645⟩,⟨(R u49 Z2515 49),Z6172,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R Z7098 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,Z7230,(R u65 Z64 65)⟩,⟨(R u118 Z1111 118),Z4692,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z5543 u36 36) u90 90) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u118 (R u102 Z2791 102) 118),Z6480,(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3978,Z7350,(R u15 Z320 15)⟩,⟨Z1300,Z4856,Z1300,Z1300⟩,⟨(R Z2186 u74 74),(R (R Z5773 u36 36) u100 100),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3005,(R Z6735 u74 74),Z3005,Z3005⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4292,Z7677,(R (R u76 Z616 76) u80 80)⟩,⟨Z1500,(R (R Z5151 u36 36) u100 100),Z1500,Z1500⟩,⟨Z2367,Z6018,Z2367,Z2367⟩,⟨(R u127 Z3166 127),Z6960,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u20 Z875 20),Z4492,Z7831,(R u20 Z875 20)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5370,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2537 113),Z6212,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3299 127),(R Z7122 u74 74),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,Z7251,(R u65 Z127 65)⟩,⟨(R Z1177 u88 88),Z4730,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2110,(R Z5572 u90 90),Z2110,Z2110⟩,⟨(R u127 Z2840 127),Z6536,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u24 Z373 24),Z4024,Z7428,(R u24 Z373 24)⟩,⟨Z1369,Z4887,Z1369,Z1369⟩,⟨Z2218,Z5818,Z2218,Z2218⟩,⟨(R u127 Z3056 127),Z6776,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z671,Z4340,Z7712,Z671⟩,⟨Z1516,Z5180,Z1516,Z1516⟩,⟨(R u102 Z2392 102),Z6070,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u118 Z3218 118),Z7018,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u20 Z973 20),Z4544,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1817,Z5401,Z1817,Z1817⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6254,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3378,(R Z7153 u74 74),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,Z7181,(R u1 Z15 1)⟩,⟨Z1048,Z4622,Z1048,Z1048⟩,⟨(R u118 (R u102 Z1962 102) 118),Z5461,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R u20 Z2656 20),Z6328,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,Z7280,(R u65 Z239 65)⟩,⟨(R u24 (R u20 Z1199 20) 24),Z4795,(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨Z2143,Z5694,Z2143,Z2143⟩,⟨(R u49 Z2921 49),Z6612,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4152 u36 36) u100 100),Z7587,(R u65 Z452 65)⟩,⟨Z1407,Z5085,Z1407,Z1407⟩,⟨(R u76 Z2284 76),Z5874,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3108,(R Z6894 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z731 15),(R Z4408 u90 90),Z7753,(R u15 Z731 15)⟩,⟨(R Z1552 u90 90),(R Z5328 u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2477,(R Z6132 u74 74),Z2477,Z2477⟩,⟨(R u127 Z3254 127),(R Z7057 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,Z7215,(R u65 Z34 65)⟩,⟨(R u24 Z1079 24),Z4662,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2002,(R Z5514 u90 90),Z2002,Z2002⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6436,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z287,Z3874,Z7336,Z287⟩,⟨Z1287,(R Z4821 u90 90),Z1287,Z1287⟩,⟨Z2164,Z5750,Z2164,Z2164⟩,⟨Z2978,Z6676,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z550 79),(R Z4258 u90 90),Z7639,(R u79 Z550 79)⟩,⟨Z1480,(R (R Z5117 u36 36) u100 100),Z1480,Z1480⟩,⟨Z2345,Z5984,Z2345,Z2345⟩,⟨(R u63 Z3128 63),Z6916,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4458,Z7802,(R u15 Z766 15)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5350,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2525 113),Z6186,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),(R Z7104 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,Z7234,(R u65 Z71 65)⟩,⟨(R u118 Z1121 118),Z4700,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u102 Z2060 102),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u118 (R u102 Z2795 102) 118),Z6494,(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3992,Z7361,(R u79 Z335 79)⟩,⟨Z1304,(R (R Z4861 u36 36) u100 100),Z1304,Z1304⟩,⟨Z2191,(R (R Z5777 u36 36) u100 100),Z2191,Z2191⟩,⟨(R Z3014 u90 90),Z6748,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),Z4302,Z7688,(R u15 Z622 15)⟩,⟨Z1504,(R (R Z5155 u36 36) u100 100),Z1504,Z1504⟩,⟨Z2380,Z6034,Z2380,Z2380⟩,⟨(R Z3198 u54 54),Z6983,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4502,Z7837,(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1755 102),(R (R Z5375 u36 36) u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2543 49),Z6220,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,(R Z7127 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3733,Z7256,Z141⟩,⟨(R u24 (R u20 Z1183 20) 24),(R Z4754 u90 90),(R u24 (R u20 Z1183 20) 24),(R u24 (R u20 Z1183 20) 24)⟩,⟨Z2116,(R Z5581 u90 90),Z2116,Z2116⟩,⟨(R u127 Z2850 127),Z6544,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z386,Z4032,Z7437,Z386⟩,⟨Z1376,Z4892,Z1376,Z1376⟩,⟨Z2238,Z5831,Z2238,Z2238⟩,⟨(R u127 Z3063 127),Z6824,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z688,Z4356,Z7718,Z688⟩,⟨Z1520,Z5185,Z1520,Z1520⟩,⟨Z2401,Z6080,Z2401,Z2401⟩,⟨(R u118 Z3223 118),Z7028,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u24 (R u20 Z977 20) 24),(R (R Z4560 u36 36) u100 100),(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨(R Z1892 u38 38),Z5408,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2594,Z6268,Z2594,Z2594⟩,⟨Z3415,(R Z7159 u74 74),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,Z7185,(R u65 Z21 65)⟩,⟨Z1057,Z4630,Z1057,Z1057⟩,⟨(R u118 (R u102 Z1966 102) 118),(R (R Z5468 u36 36) u100 100),(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨Z2684,Z6340,Z2684,Z2684⟩⟩,⟨⟨Z268,Z3847,Z7286,Z268⟩,⟨Z1235,(R Z4799 u90 90),Z1235,Z1235⟩,⟨Z2147,(R (R Z5713 u36 36) u100 100),Z2147,Z2147⟩,⟨(R u113 Z2940 113),Z6632,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z481 u12 12),Z4166,Z7607,(R Z481 u12 12)⟩,⟨Z1427,Z5091,Z1427,Z1427⟩,⟨Z2300,Z5942,Z2300,Z2300⟩,⟨Z3113,Z6901,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z748 79),(R Z4420 u90 90),Z7758,(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5333 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2501,(R Z6148 u74 74),Z2501,Z2501⟩,⟨(R u127 Z3258 127),(R Z7063 u74 74),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,Z7220,(R u1 Z39 1)⟩,⟨(R u24 Z1087 24),Z4672,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2028,(R Z5529 u90 90),Z2028,Z2028⟩,⟨(R u113 Z2739 113),Z6452,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3879,Z7340,(R u102 Z293 102)⟩,⟨Z1292,Z4832,Z1292,Z1292⟩,⟨Z2170,(R (R Z5764 u36 36) u100 100),Z2170,Z2170⟩,⟨Z2989,Z6688,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z557 79),Z4266,Z7646,(R u79 Z557 79)⟩,⟨Z1490,Z5135,Z1490,Z1490⟩,⟨Z2351,Z5994,Z2351,Z2351⟩,⟨(R u127 Z3151 127),Z6934,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4468,Z7809,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5356,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2529 113),Z6194,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),(R Z7109 u74 74),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3686,Z7239,(R u1 Z101 1)⟩,⟨(R u24 Z1130 24),Z4710,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u102 Z2072 102),(R Z5559 u90 90),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u118 (R u102 Z2799 102) 118),Z6512,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩⟩,⟨⟨(R u79 Z344 79),Z4002,Z7387,(R u79 Z344 79)⟩,⟨Z1308,(R (R Z4865 u36 36) u100 100),Z1308,Z1308⟩,⟨Z2198,(R (R Z5781 u36 36) u100 100),Z2198,Z2198⟩,⟨Z3018,Z6753,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z647 79),Z4310,Z7694,(R u79 Z647 79)⟩,⟨Z1508,Z5168,Z1508,Z1508⟩,⟨Z2384,Z6052,Z2384,Z2384⟩,⟨(R Z3202 u54 54),Z6987,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z960,(R (R Z4514 u36 36) u100 100),Z7845,Z960⟩,⟨Z1782,(R (R Z5379 u36 36) u100 100),Z1782,Z1782⟩,⟨(R u49 Z2550 49),Z6232,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,(R Z7133 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3746,Z7261,(R (R Z190 u84 84) u100 100)⟩,⟨(R u24 (R u20 Z1187 20) 24),Z4760,(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨Z2130,Z5601,Z2130,Z2130⟩,⟨Z2865,Z6558,Z2865,Z2865⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4040,Z7479,(R (R Z403 u80 80) u88 88)⟩,⟨Z1389,Z4901,Z1389,Z1389⟩,⟨Z2243,Z5846,Z2243,Z2243⟩,⟨Z3082,Z6835,Z3082,Z3082⟩⟩,⟨⟨Z694,(R Z4374 u90 90),Z7724,Z694⟩,⟨Z1534,Z5189,Z1534,Z1534⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6090,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),(R Z7040 u74 74),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u24 (R u20 Z982 20) 24),(R (R Z4566 u36 36) u100 100),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R u102 Z1901 102),Z5415,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2621 113),Z6276,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3451,(R Z7164 u74 74),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3560,Z7191,(R u65 Z25 65)⟩,⟨Z1070,Z4638,Z1070,Z1070⟩,⟨(R u118 (R u102 Z1970 102) 118),(R (R Z5472 u36 36) u100 100),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6410,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R Z272 u38 38),Z3859,Z7295,(R Z272 u38 38)⟩,⟨Z1273,Z4807,Z1273,Z1273⟩,⟨Z2151,Z5729,Z2151,Z2151⟩,⟨(R u113 Z2952 113),Z6649,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z485 u12 12),Z4176,Z7618,(R Z485 u12 12)⟩,⟨Z1447,(R Z5104 u90 90),Z1447,Z1447⟩,⟨Z2317,(R Z5960 u74 74),Z2317,Z2317⟩,⟨Z3118,Z6906,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4430 u36 36) u100 100),Z7765,(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5337 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2505 u80 80),(R Z6158 u74 74),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨(R u127 Z3262 127),(R Z7076 u74 74),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,Z7224,(R u1 Z43 1)⟩,⟨Z1107,Z4682,Z1107,Z1107⟩,⟨Z2039,(R Z5537 u90 90),Z2039,Z2039⟩,⟨(R u118 Z2783 118),Z6468,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3883,Z7345,(R u15 Z309 15)⟩,⟨Z1296,Z4846,Z1296,Z1296⟩,⟨Z2179,(R (R Z5769 u36 36) u100 100),Z2179,Z2179⟩,⟨Z2994,Z6708,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4274 u36 36) u100 100),Z7661,(R u76 Z611 76)⟩,⟨Z1495,Z5145,Z1495,Z1495⟩,⟨Z2358,Z6004,Z2358,Z2358⟩,⟨(R u127 Z3162 127),Z6940,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4482,Z7822,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5363 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2533 113),Z6202,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),(R Z7117 u74 74),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3701,Z7244,(R u65 Z116 65)⟩,⟨Z1168,Z4722,Z1168,Z1168⟩,⟨Z2084,(R Z5567 u90 90),Z2084,Z2084⟩,⟨(R u63 Z2815 63),Z6520,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4010 u36 36) u100 100),Z7392,(R u24 Z365 24)⟩,⟨Z1356,Z4880,Z1356,Z1356⟩,⟨Z2210,(R (R Z5785 u36 36) u100 100),Z2210,Z2210⟩,⟨(R u127 Z3045 127),Z6761,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4326,Z7702,(R u79 Z658 79)⟩,⟨Z1512,Z5176,Z1512,Z1512⟩,⟨(R u102 Z2388 102),Z6062,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u118 Z3212 118),Z6994,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R Z967 u84 84),Z4528,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1812 u100 100),Z5394,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2570 113),Z6244,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3372,(R Z7144 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3760,Z7271,(R u1 Z213 1)⟩,⟨(R u24 Z1191 24),Z4784,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2135,(R (R Z5615 u36 36) u100 100),Z2135,Z2135⟩,⟨(R u118 Z2886 118),Z6576,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4134 u90 90),Z7573,(R u1 Z414 1)⟩,⟨Z1394,(R Z5074 u90 90),Z1394,Z1394⟩,⟨(R (R Z2266 u12 12) u36 36),Z5853,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3092,Z6866,Z3092,Z3092⟩⟩,⟨⟨Z717,(R (R (R Z4384 u36 36) u90 90) u100 100),Z7731,Z717⟩,⟨Z1541,Z5316,Z1541,Z1541⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6104 u74 74),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3245 63),(R Z7044 u74 74),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u20 Z986 20),(R (R Z4574 u36 36) u100 100),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u102 Z1951 102),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2632 113),Z6290,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R Z7171 u74 74),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,Z7178,(R u1 Z8 1)⟩,⟨Z1023,(R (R Z4584 u36 36) u100 100),Z1023,Z1023⟩,⟨(R u118 (R u102 Z1958 102) 118),(R (R Z5454 u36 36) u100 100),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨Z2645,Z6310,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z232 65),Z3765,Z7277,(R u65 Z232 65)⟩,⟨(R u24 Z1196 24),(R (R Z4789 u36 36) u100 100),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2140,(R (R Z5669 u36 36) u100 100),Z2140,Z2140⟩,⟨(R Z2910 u88 88),Z6600,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),Z4144,Z7583,(R u65 Z447 65)⟩,⟨Z1401,Z5081,Z1401,Z1401⟩,⟨(R u76 Z2278 76),Z5859,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3099,(R Z6886 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z4402 u90 90),Z7744,(R (R Z723 u74 74) u80 80)⟩,⟨(R Z1549 u90 90),Z5325,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2470,(R Z6124 u74 74),Z2470,Z2470⟩,⟨(R u127 Z3251 127),(R Z7049 u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,Z7197,(R u65 Z30 65)⟩,⟨Z1076,Z4652,Z1076,Z1076⟩,⟨Z1983,Z5506,Z1983,Z1983⟩,⟨(R u49 Z2717 49),Z6428,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3866,Z7332,(R u102 Z282 102)⟩,⟨(R Z1283 u90 90),(R Z4818 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2156,Z5739,Z2156,Z2156⟩,⟨Z2961,Z6669,Z2961,Z2961⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4188,Z7629,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1471,(R Z5111 u90 90),Z1471,Z1471⟩,⟨Z2342,Z5970,Z2342,Z2342⟩,⟨Z3123,Z6912,Z3123,Z3123⟩⟩,⟨⟨(R u15 Z760 15),Z4448,Z7786,(R u15 Z760 15)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5345,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2518 49),Z6174,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),(R Z7100 u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,Z7231,(R u65 Z65 65)⟩,⟨(R u118 Z1112 118),Z4694,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R (R Z5544 u36 36) u90 90) u100 100),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u118 Z2792 118),Z6482,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3980,Z7352,(R u79 Z328 79)⟩,⟨Z1301,Z4857,Z1301,Z1301⟩,⟨(R Z2187 u74 74),(R (R Z5774 u36 36) u100 100),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3008,(R Z6738 u74 74),Z3008,Z3008⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u80 80),Z4296,Z7679,(R (R u76 (R Z617 u74 74) 76) u80 80)⟩,⟨Z1501,(R (R Z5152 u36 36) u100 100),Z1501,Z1501⟩,⟨(R Z2370 u38 38),Z6020,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3175,Z6973,Z3175,Z3175⟩⟩,⟨⟨Z889,Z4494,Z7833,Z889⟩,⟨(R (R Z1735 u36 36) u38 38),Z5371,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2538 113),Z6214,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3300 127),(R Z7123 u74 74),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,Z7252,(R u65 Z128 65)⟩,⟨(R Z1179 u88 88),Z4732,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2112,(R Z5573 u90 90),Z2112,Z2112⟩,⟨(R u127 Z2841 127),Z6538,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z375,Z4026,Z7429,Z375⟩,⟨Z1370,Z4888,Z1370,Z1370⟩,⟨Z2219,Z5822,Z2219,Z2219⟩,⟨(R u127 Z3057 127),Z6778,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z678,Z4344,Z7714,Z678⟩,⟨Z1517,Z5182,Z1517,Z1517⟩,⟨Z2393,Z6072,Z2393,Z2393⟩,⟨(R u118 Z3220 118),Z7021,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u20 Z974 20),Z4546,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1871,Z5402,Z1871,Z1871⟩,⟨(R u113 Z2575 113),Z6256,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,(R Z7154 u74 74),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,Z7182,(R u1 Z18 1)⟩,⟨Z1051,Z4624,Z1051,Z1051⟩,⟨(R u102 Z1963 102),(R (R Z5465 u36 36) u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u20 Z2665 20),Z6330,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨Z244,Z3829,Z7282,Z244⟩,⟨(R u24 (R u20 Z1200 20) 24),Z4796,(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨Z2144,(R (R Z5709 u36 36) u100 100),Z2144,Z2144⟩,⟨(R u49 Z2926 49),Z6616,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z455 u74 74),Z4160,Z7592,(R Z455 u74 74)⟩,⟨(R u20 Z1409 20),Z5087,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u76 Z2287 76),(R Z5882 u74 74),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3110,(R Z6895 u74 74),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z735 15),(R Z4410 u90 90),Z7754,(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5329 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2478,(R Z6136 u74 74),Z2478,Z2478⟩,⟨(R u127 Z3255 127),(R Z7058 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z7216,Z35⟩,⟨Z1081,Z4664,Z1081,Z1081⟩,⟨Z2024,(R Z5521 u90 90),Z2024,Z2024⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6438,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u102 Z288 102),Z3875,Z7337,(R u102 Z288 102)⟩,⟨Z1289,(R Z4822 u90 90),Z1289,Z1289⟩,⟨Z2165,(R (R Z5761 u36 36) u100 100),Z2165,Z2165⟩,⟨Z2981,Z6680,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z551 79),(R Z4260 u90 90),Z7640,(R u79 Z551 79)⟩,⟨Z1481,Z5127,Z1481,Z1481⟩,⟨Z2347,Z5988,Z2347,Z2347⟩,⟨(R u63 Z3136 63),Z6920,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4460,Z7804,(R u15 Z767 15)⟩,⟨Z1659,Z5351,Z1659,Z1659⟩,⟨(R u113 Z2526 113),Z6188,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),(R Z7106 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z88,Z3665,Z7235,Z88⟩,⟨(R u118 Z1122 118),Z4704,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2066,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2066,Z2066⟩,⟨(R u118 (R u102 Z2796 102) 118),Z6496,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3994 u90 90),Z7379,(R u79 Z340 79)⟩,⟨Z1305,(R (R Z4862 u36 36) u100 100),Z1305,Z1305⟩,⟨Z2192,(R (R Z5778 u36 36) u100 100),Z2192,Z2192⟩,⟨(R Z3015 u90 90),Z6749,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z634 15),Z4304,Z7690,(R u15 Z634 15)⟩,⟨Z1505,(R (R Z5156 u36 36) u100 100),Z1505,Z1505⟩,⟨Z2381,Z6036,Z2381,Z2381⟩,⟨(R Z3199 u54 54),Z6984,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R Z915 u90 90),Z4504,Z7839,(R Z915 u90 90)⟩,⟨(R u102 Z1756 102),(R (R Z5376 u36 36) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2544 49),Z6222,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3320,(R Z7128 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3735,Z7257,(R (R Z163 u12 12) u36 36)⟩,⟨(R u24 Z1184 24),Z4755,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2119,(R Z5583 u90 90),Z2119,Z2119⟩,⟨(R u127 Z2852 127),Z6548,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z392,Z4034,Z7439,Z392⟩,⟨Z1377,Z4896,Z1377,Z1377⟩,⟨Z2240,Z5843,Z2240,Z2240⟩,⟨Z3068,Z6826,Z3068,Z3068⟩⟩,⟨⟨Z689,Z4360,Z7720,Z689⟩,⟨Z1528,Z5186,Z1528,Z1528⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6082,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3226,Z7031,Z3226,Z3226⟩⟩,⟨⟨(R u20 Z979 20),(R (R Z4562 u36 36) u100 100),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z1893 u38 38),Z5411,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2597 49),Z6270,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,(R Z7160 u74 74),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,Z7187,(R u65 Z22 65)⟩,⟨Z1058,Z4632,Z1058,Z1058⟩,⟨(R u118 (R u102 Z1967 102) 118),(R (R Z5469 u36 36) u100 100),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R Z2694 u100 100),Z6348,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z269 u38 38),Z3848,Z7287,(R Z269 u38 38)⟩,⟨Z1236,Z4802,Z1236,Z1236⟩,⟨Z2148,(R (R Z5714 u36 36) u100 100),Z2148,Z2148⟩,⟨(R u113 Z2943 113),Z6636,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z482 u12 12),Z4168,Z7611,(R Z482 u12 12)⟩,⟨(R u76 Z1430 76),(R (R Z5092 u36 36) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2303,Z5954,Z2303,Z2303⟩,⟨Z3114,Z6902,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z749 79),Z4422,Z7759,(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5334 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2502 u80 80),(R Z6150 u74 74),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨(R u127 Z3259 127),(R Z7065 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,Z7221,(R u1 Z40 1)⟩,⟨(R u24 Z1088 24),Z4674,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2029,(R Z5531 u90 90),Z2029,Z2029⟩,⟨(R u113 Z2744 113),Z6456,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z294,Z3880,Z7342,Z294⟩,⟨Z1293,(R (R Z4839 u36 36) u100 100),Z1293,Z1293⟩,⟨Z2173,(R (R Z5765 u36 36) u100 100),Z2173,Z2173⟩,⟨Z2990,Z6692,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z599 76),Z4268,Z7647,(R u76 Z599 76)⟩,⟨Z1492,Z5137,Z1492,Z1492⟩,⟨Z2352,Z5996,Z2352,Z2352⟩,⟨(R u127 Z3152 127),Z6935,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4470,Z7811,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5359,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),Z6196,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),(R Z7112 u74 74),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3690,Z7240,(R u1 Z103 1)⟩,⟨Z1142,Z4712,Z1142,Z1142⟩,⟨Z2076,(R Z5562 u90 90),Z2076,Z2076⟩,⟨(R u118 Z2801 118),Z6514,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨(R u79 Z346 79),Z4004,Z7388,(R u79 Z346 79)⟩,⟨Z1311,(R (R Z4866 u36 36) u100 100),Z1311,Z1311⟩,⟨Z2203,(R (R Z5782 u36 36) u100 100),Z2203,Z2203⟩,⟨(R u63 Z3024 63),Z6757,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4312,Z7696,(R u79 Z648 79)⟩,⟨Z1509,Z5173,Z1509,Z1509⟩,⟨(R u102 Z2385 102),Z6056,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R Z3203 u54 54),Z6989,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4516 u36 36) u100 100),Z7847,(R Z964 u84 84)⟩,⟨Z1783,(R (R Z5380 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u49 Z2551 49),Z6234,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3352,(R Z7134 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z194,Z3756,Z7264,Z194⟩,⟨(R u24 (R u20 Z1188 20) 24),Z4765,(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨Z2131,Z5606,Z2131,Z2131⟩,⟨(R u24 Z2866 24),Z6560,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4046,Z7567,(R (R Z404 u80 80) u88 88)⟩,⟨Z1390,Z4902,Z1390,Z1390⟩,⟨Z2245,Z5848,Z2245,Z2245⟩,⟨Z3085,Z6836,Z3085,Z3085⟩⟩,⟨⟨Z695,(R Z4376 u90 90),Z7726,Z695⟩,⟨Z1535,(R Z5313 u90 90),Z1535,Z1535⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6092,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),(R Z7041 u74 74),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u24 (R u20 Z983 20) 24),(R (R Z4568 u36 36) u100 100),(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨(R u102 Z1905 102),(R Z5418 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2622 113),Z6280,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,(R Z7166 u74 74),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,Z7193,(R u65 Z26 65)⟩,⟨Z1071,Z4640,Z1071,Z1071⟩,⟨(R u102 Z1972 102),Z5485,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6412,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R Z273 u38 38),Z3860,Z7296,(R Z273 u38 38)⟩,⟨Z1274,Z4810,Z1274,Z1274⟩,⟨Z2152,Z5733,Z2152,Z2152⟩,⟨(R u113 Z2953 113),Z6652,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z512,Z4178,Z7623,Z512⟩,⟨Z1452,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1452,Z1452⟩,⟨Z2318,Z5962,Z2318,Z2318⟩,⟨Z3119,Z6908,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4432 u36 36) u100 100),Z7767,(R u79 Z753 79)⟩,⟨Z1606,(R Z5339 u90 90),Z1606,Z1606⟩,⟨(R u49 Z2509 49),(R Z6160 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),(R Z7077 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,Z7226,(R u1 Z44 1)⟩,⟨Z1108,Z4684,Z1108,Z1108⟩,⟨Z2040,(R Z5538 u90 90),Z2040,Z2040⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6472,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨(R u15 Z314 15),Z3885,Z7346,(R u15 Z314 15)⟩,⟨Z1297,(R (R Z4849 u36 36) u100 100),Z1297,Z1297⟩,⟨Z2183,(R (R Z5770 u36 36) u100 100),Z2183,Z2183⟩,⟨Z2997,Z6714,Z2997,Z2997⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u80 80),(R (R Z4276 u36 36) u100 100),Z7662,(R (R u76 (R Z612 u74 74) 76) u80 80)⟩,⟨Z1496,Z5147,Z1496,Z1496⟩,⟨Z2360,Z6008,Z2360,Z2360⟩,⟨(R u127 Z3163 127),Z6941,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4484,Z7824,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5366,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),Z6204,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3296 127),(R Z7118 u74 74),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3703,Z7245,(R u65 Z117 65)⟩,⟨Z1171,Z4724,Z1171,Z1171⟩,⟨Z2105,(R Z5568 u90 90),Z2105,Z2105⟩,⟨(R u63 Z2826 63),Z6524,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z366,(R (R Z4012 u36 36) u100 100),Z7394,Z366⟩,⟨Z1363,Z4884,Z1363,Z1363⟩,⟨Z2212,(R (R Z5786 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u127 Z3049 127),Z6763,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4328,Z7706,(R u79 Z659 79)⟩,⟨Z1513,Z5177,Z1513,Z1513⟩,⟨(R u102 Z2389 102),Z6064,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3213,Z6995,Z3213,Z3213⟩⟩,⟨⟨Z969,Z4534,Z969,Z969⟩,⟨(R Z1813 u100 100),Z5397,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2571 113),Z6246,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3373,(R Z7146 u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3761,Z7272,(R u65 Z221 65)⟩,⟨(R u24 Z1192 24),(R Z4785 u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2136,Z5639,Z2136,Z2136⟩,⟨Z2891,Z6580,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z415 1),(R Z4136 u90 90),Z7574,(R u1 Z415 1)⟩,⟨Z1395,Z5075,Z1395,Z1395⟩,⟨(R (R Z2268 u12 12) u36 36),Z5854,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3094,Z6873,Z3094,Z3094⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z4392 u90 90),Z7736,(R (R Z718 u74 74) u80 80)⟩,⟨Z1542,(R (R Z5317 u36 36) u100 100),Z1542,Z1542⟩,⟨Z2465,(R Z6106 u74 74),Z2465,Z2465⟩,⟨(R u63 Z3247 63),(R Z7045 u74 74),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u24 (R u20 Z987 20) 24),(R (R Z4576 u36 36) u100 100),(R u24 (R u20 Z987 20) 24),(R u24 (R u20 Z987 20) 24)⟩,⟨(R u118 (R u102 Z1953 102) 118),(R Z5424 u90 90),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R u113 Z2633 113),Z6292,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3462,Z7173,Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32098 ok32098)
