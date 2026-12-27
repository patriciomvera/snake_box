import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s13058 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6789203550022498926628) (lf 90117) (lf 90117)) (lf 68723570860085) (lf 2056383) (lf 95663149187118)) (node (node (lf 95667109314694) (lf 846777889579302968) (lf 95667109314694) (lf 95667109314694)) (lf 102158438020456222141603906) (lf 3227975) (lf 81370236354580)) (node (lf 778273) (lf 7315726437) (lf 426000) (lf 828760191729549320)) (node (lf 1089973376620322978) (lf 16577880243) (lf 138548935098396) (lf 9002956940865608237068))) (node (node (node (lf 872488965) (lf 846766896878944292) (lf 872488965) (lf 872488965)) (lf 516143) (lf 3326217) (lf 7516880948)) (node (node (lf 12013756563) (lf 1098979471933538360) (lf 12013756563) (lf 12013756563)) (lf 51132995510293) (lf 3359067) (lf 103360468910140)) (node (lf 303139) (lf 6912794663) (lf 119852807913488) (lf 115454895603720)) (node (lf 64325524332597) (lf 8121147479) (lf 138550143057966) (lf 747678906567671828))) (node (node (node (lf 91269532598407) (lf 1098968476817358884) (lf 91269532598407) (lf 91269532598407)) (lf 1663171) (lf 3490077) (lf 1135026961187029068)) (node (node (lf 12282159251) (lf 1062960569982206020) (lf 12282159251) (lf 12282159251)) (lf 68725718605901) (lf 3408241) (lf 945866978798223434)) (node (lf 10847144912192639614982) (lf 16040943787) (lf 917528) (lf 6936714439023520940044)) (node (lf 7010591510958326464662) (lf 16980599019) (lf 12482887738) (lf 7748461254658811691028))) (node (node (node (lf 1155085) (lf 828760192669122610) (lf 1155085) (lf 1155085)) (lf 119860392116362) (lf 3162419) (lf 6376095752)) (node (lf 14698373275) (lf 942181) (lf 3441021) (lf 76971988058120)) (node (lf 1433647) (lf 7449731119) (lf 105560632983576) (lf 8707691942095406694412)) (node (lf 12886417590) (lf 139105067245805) (lf 983116) (lf 1062930883168206868)))) (node (node (node (node (lf 1106053) (lf 801730899799851044) (lf 1106053) (lf 1106053)) (lf 68723839311901) (lf 8658067569) (lf 105558217064500)) (node (node (lf 1224996691971784716) (lf 8707709980683172020280) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 133055538421954) (lf 3244363) (lf 81370840555540)) (node (lf 778263) (lf 7852630117) (lf 688144) (lf 101159767834632)) (node (lf 33538930286643) (lf 9224480056519836713138) (lf 864776895999770652) (lf 6125057704176870785044))) (node (node (node (lf 2483134469) (lf 90166128050212) (lf 2483134469) (lf 2483134469)) (lf 1564847) (lf 3440913) (lf 105558888316992)) (node (node (lf 29139004497941) (lf 103360267583548) (lf 29139004497941) (lf 29139004497941)) (lf 12618104422856248573974) (lf 3244381) (lf 6375915588)) (node (lf 1351843) (lf 66528037642343) (lf 864776894657298456) (lf 6051198665889813790732)) (node (lf 33538661720085) (lf 16577781943) (lf 622644) (lf 6789167512429386874900))) (node (node (node (lf 2885787659) (lf 91265639677990) (lf 2885787659) (lf 2885787659)) (lf 11953940565910645915652) (lf 3178789) (lf 8053981262)) (node (node (lf 31337759285257) (lf 6980075588) (lf 31337759285257) (lf 31337759285257)) (lf 51132995575837) (lf 3309941) (lf 115455701016658)) (node (lf 127005875364007) (lf 9224444023324234301610) (lf 100059182432280) (lf 738667310877016076)) (node (lf 1515577) (lf 16846119099) (lf 138550948364346) (lf 9002839851673342902292))) (node (node (node (lf 9887797112474035109892) (lf 7453331380370105925682) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 59928551710789) (lf 3473729) (lf 666609717040283660)) (node (lf 33537050976269) (lf 1892581) (lf 3408255) (lf 828743699054886920)) (node (lf 11745452175) (lf 62129856946281) (lf 5637767192) (lf 8707709956493916209164)) (node (lf 138001394393267) (lf 139105000128748) (lf 704596) (lf 8707773011286746021908)))) (node (node (node (node (lf 1597573) (lf 6936804524210208047140) (lf 1597573) (lf 1597573)) (lf 139100906021021) (lf 8657969217) (lf 105561169854516)) (node (node (lf 5570207763) (lf 101161244327992) (lf 5570207763) (lf 5570207763)) (lf 1089990970752647314) (lf 3195219) (lf 945846088077295652)) (node (lf 1564827) (lf 7852564517) (lf 983056) (lf 101162049536008)) (node (lf 33538661834789) (lf 66528305913909) (lf 85769423847452) (lf 738671707312914452))) (node (node (node (lf 4630814725) (lf 1098968476817080356) (lf 4630814725) (lf 4630814725)) (lf 11806492703664705601568) (lf 3195157) (lf 1135012667535818816)) (node (node (lf 83418980840616371454885892) (lf 8707773033276978577468) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 104576584825608357357961242) (lf 3514795) (lf 6980100164)) (node (lf 1351717) (lf 7315742763) (lf 426008) (lf 6936642381429482881036)) (node (lf 1499191) (lf 13872528070710259515448) (lf 14630469684) (lf 801722102230433812))) (node (node (node (lf 10403029131) (lf 945847187387596838) (lf 10403029131) (lf 10403029131)) (lf 12027736546106338197510) (lf 3162407) (lf 138546787516500)) (node (node (lf 6107144219) (lf 134148204068932) (lf 6107144219) (lf 6107144219)) (lf 12839352759550854397980) (lf 3424633) (lf 134148203995228)) (node (lf 12349391012) (lf 13429788191944845590604) (lf 8053489688) (lf 7453232280287582666764)) (node (lf 35737953558553) (lf 68727329235005) (lf 12885819456) (lf 846758099980615700))) (node (node (node (lf 10470137988) (lf 909824986230325298) (lf 10470137988) (lf 10470137988)) (lf 59928551710733) (lf 3178821) (lf 76972189859852)) (node (lf 103914386186389) (lf 1876131) (lf 1335372) (lf 1098959680723648520)) (node (lf 16040452239) (lf 7852679251) (lf 102265050841116) (lf 76971988516876)) (node (lf 9224227824150620029082) (lf 139104597409980) (lf 16912449620) (lf 1062930883168403476)))) (node (node (node (node (lf 1204363) (lf 9002839860469435924516) (lf 1204363) (lf 1204363)) (lf 138551351550108) (lf 3318163) (lf 7516815412)) (node (node (lf 12013707411) (lf 8707773031077955321912) (lf 12013707411) (lf 12013707411)) (lf 64327135158341) (lf 3408215) (lf 97862910771250)) (node (lf 4362346525) (lf 16443547813) (lf 5637570576) (lf 115454224400392)) (node (lf 64324987412517) (lf 16913441010) (lf 11677564974) (lf 8707601874500905631764))) (node (node (node (lf 90169886736517) (lf 9002956954059747770404) (lf 90169886736517) (lf 90169886736517)) (lf 565315) (lf 3490073) (lf 119852807913548)) (node (node (lf 10470203524) (lf 1098981670956793916) (lf 10470203524) (lf 10470203524)) (lf 137453651968154) (lf 3211625) (lf 6376095814)) (node (lf 125355399856260) (lf 16846266603) (lf 622616) (lf 666609717644263436)) (node (lf 135802102669463) (lf 8389615675) (lf 105565330604086) (lf 9002812830075578630164))) (node (node (node (lf 13624270987) (lf 9002920928561263624234) (lf 13624270987) (lf 13624270987)) (lf 99740291233317385855918146) (lf 3162411) (lf 101159298072584)) (node (node (lf 12550643867) (lf 1098993765584699474) (lf 12550643867) (lf 12550643867)) (lf 778327) (lf 3187075) (lf 666609712007053320)) (node (lf 837765199679471754) (lf 138554371817700) (lf 105558351282200) (lf 9002812825677532119052)) (node (lf 66524816023605) (lf 114852675792889672658288700) (lf 688204) (lf 909808493555908628))) (node (node (node (lf 5301739535) (lf 9002920932959310135346) (lf 5301739535) (lf 5301739535)) (lf 59929625468941) (lf 3293509) (lf 76972794044428)) (node (lf 103364630364308) (lf 1925315) (lf 3489857552) (lf 1062939679260966920)) (node (lf 63225878470707) (lf 16846332147) (lf 10469687324) (lf 909804096717406220)) (node (lf 35738222026805) (lf 974943) (lf 14630715482) (lf 9003074038853966594068))))) (node (node (node (node (node (lf 155653) (lf 6936777502612443775012) (lf 155653) (lf 155653)) (lf 68723570860061) (lf 2023663) (lf 95665565368366)) (node (node (lf 9346855575561) (lf 7453331383668640809016) (lf 9346855575561) (lf 9346855575561)) (lf 102157552558725185994768402) (lf 3293511) (lf 81370236370964)) (node (lf 221207) (lf 7852597349) (lf 12482723856) (lf 1062947375842476040)) (node (lf 1089971177395601554) (lf 16846315731) (lf 864776894657495068) (lf 76972794019852))) (node (node (node (lf 1409359877) (lf 9002857874867945439268) (lf 1409359877) (lf 1409359877)) (lf 1581247) (lf 3326221) (lf 864791192066850870)) (node (node (lf 14161240211) (lf 9003074058645175894072) (lf 14161240211) (lf 14161240211)) (lf 64327672045589) (lf 3391835) (lf 103360468926524)) (node (lf 319523) (lf 16040911015) (lf 138546787287056) (lf 1098993765584617480)) (node (lf 31339638464533) (lf 8121147447) (lf 12214255668) (lf 7453232284685629177876))) (node (node (node (lf 13745036271621) (lf 9003074047650059616292) (lf 13745036271621) (lf 13745036271621)) (lf 1728707) (lf 3440927) (lf 119852807913550)) (node (node (lf 12282159239) (lf 1098989367538040900) (lf 12282159239) (lf 12282159239)) (lf 51133398229021) (lf 3457393) (lf 111057050501194)) (node (lf 12282355879) (lf 16846250187) (lf 983064) (lf 738667309266403340)) (node (lf 9076653869361651925158) (lf 16980599003) (lf 12482936890) (lf 828743701471100948))) (node (node (node (lf 42333143965709) (lf 828760194950823986) (lf 42333143965709) (lf 42333143965709)) (lf 128656485138570) (lf 3350935) (lf 6980100104)) (node (lf 1286173) (lf 876647) (lf 3506557) (lf 1098955282677071880)) (node (lf 11142328850567594852366) (lf 16040943791) (lf 105561169854488) (lf 9002839847275296391180)) (node (lf 1531963) (lf 139105067245757) (lf 688206) (lf 1098959680724041748)))) (node (node (node (node (lf 1138821) (lf 801730900605157412) (lf 1138821) (lf 1138821)) (lf 68723570810909) (lf 8658067521) (lf 105558351282228)) (node (node (lf 1224996691971784712) (lf 9002857885863061717048) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 119860928987282) (lf 3359055) (lf 1062930883168428052)) (node (lf 86441664369572614215221262) (lf 7315693637) (lf 704528) (lf 909828284765110280)) (node (lf 31339638579237) (lf 2007157) (lf 85767544733724) (lf 6567779561946705330196))) (node (node (node (lf 4630618117) (lf 90166933356580) (lf 4630618117) (lf 4630618117)) (lf 11806208975238779568160) (lf 3457297) (lf 981890277923520576)) (node (node (lf 46731190542357) (lf 1062952873400762428) (lf 46731190542357) (lf 46731190542357)) (lf 51133398278219) (lf 3277149) (lf 111057050353732)) (node (lf 1368227) (lf 1621357445551800420) (lf 85767007469592) (lf 6124985642184786214924)) (node (lf 64325524299813) (lf 135805928259766) (lf 639028) (lf 6789203541226405904404))) (node (node (node (lf 5033271307) (lf 1098969576328691750) (lf 5033271307) (lf 5033271307)) (lf 97926681115943859833552900) (lf 3195173) (lf 119854284357716)) (node (node (lf 10330428900450345598996) (lf 129749620588612) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 68725718556701) (lf 3252619) (lf 1062964968028889170)) (node (lf 1368229) (lf 1941613) (lf 105557411659800) (lf 738667311682322444)) (node (lf 35737953558581) (lf 2072701) (lf 12885524544) (lf 846758098370002964))) (node (node (node (lf 85771370446980) (lf 846774592655032370) (lf 85771370446980) (lf 85771370446980)) (lf 42336231399437) (lf 3506497) (lf 738667311078342668)) (node (lf 51129237020685) (lf 1925349) (lf 3441023) (lf 846758097832804360)) (node (lf 16040452267) (lf 70926084186217) (lf 5772001304) (lf 9002857861673805905932)) (node (lf 103916399583387) (lf 1139548161054703804) (lf 14630469716) (lf 9002920916466635718676)))) (node (node (node (node (lf 1138823) (lf 828752495953510436) (lf 1138823) (lf 1138823)) (lf 139101174472861) (lf 3187075) (lf 5235114036)) (node (node (lf 5570453523) (lf 1062950674377506872) (lf 5570453523) (lf 5570453523)) (lf 51132995625029) (lf 3227987) (lf 90166329573412)) (node (lf 1237135) (lf 6778560549) (lf 16912449552) (lf 1062950674377408520)) (node (lf 33538661834773) (lf 68727329169461) (lf 1134992876326518812) (lf 738671707447132180))) (node (node (node (lf 10000375941) (lf 909817290856939556) (lf 10000375941) (lf 10000375941)) (lf 11806492703664705568800) (lf 3326229) (lf 5637783628)) (node (node (lf 85771907383428) (lf 9002920938456868274236) (lf 85771907383428) (lf 85771907383428)) (lf 104576584825608357357895706) (lf 3162467) (lf 129749620613188)) (node (lf 1315106069256880132) (lf 8255266891) (lf 12214255640) (lf 666609715228344332)) (node (lf 31339772796967) (lf 13872528070710259417144) (lf 917556) (lf 7453286327881157722132))) (node (node (node (lf 11476770955) (lf 1098969576328888358) (lf 11476770955) (lf 11476770955)) (lf 12027736550504384708614) (lf 3211559) (lf 76972189384712)) (node (node (lf 6107389979) (lf 1099008059235991620) (lf 6107389979) (lf 6107389979)) (lf 12839492372788973043740) (lf 3449251) (lf 129749620686943)) (node (lf 1400875) (lf 138554371817700) (lf 864791188308672536) (lf 6936777489418304241676)) (node (lf 66524816023607) (lf 68726792364093) (lf 12885884992) (lf 846758100785922068))) (node (node (node (lf 1171471) (lf 97862709444658) (lf 1171471) (lf 1171471)) (lf 59929625468997) (lf 3195205) (lf 909804096918732812)) (node (lf 103914386186381) (lf 1925351) (lf 1597516) (lf 801730896981164040)) (node (lf 8781505959233624260750) (lf 7852679219) (lf 105563585773596) (lf 76972793823244)) (node (lf 9224227824150619963546) (lf 1056891) (lf 917590) (lf 1098959680724238356)))) (node (node (node (node (lf 1335435) (lf 846766894463025188) (lf 1335435) (lf 1335435)) (lf 532543) (lf 3350935) (lf 5637783604)) (node (node (lf 14161191059) (lf 945857082992246840) (lf 14161191059) (lf 14161191059)) (lf 46734814781461) (lf 3424599) (lf 97862910967858)) (node (lf 2214797329) (lf 134156258156708) (lf 5771788304) (lf 6174572552)) (node (lf 64324987412501) (lf 16443654372) (lf 11677630510) (lf 9002749779680795328532))) (node (node (node (lf 2617319431) (lf 1062939679261425700) (lf 2617319431) (lf 2617319431)) (lf 581699) (lf 3522841) (lf 7516880972)) (node (node (lf 3691192343) (lf 134148203790404) (lf 3691192343) (lf 3691192343)) (lf 51133398294605) (lf 3244397) (lf 6980100166)) (node (lf 1368103) (lf 15906726091) (lf 639000) (lf 9002677717688710758412)) (node (lf 135801968418983) (lf 8255332443) (lf 12214435894) (lf 6936804515414115024916))) (node (node (node (lf 11476885643) (lf 1098971775352143914) (lf 11476885643) (lf 11476885643)) (lf 99739700883462732043010058) (lf 3195179) (lf 6375899144)) (node (node (lf 14698127515) (lf 9003074072938827055186) (lf 14698127515) (lf 14698127515)) (lf 778319) (lf 3219847) (lf 738667307118723080)) (node (lf 1053944579064422562) (lf 16913375460) (lf 105558753935384) (lf 828739301813977100)) (node (lf 66524279119897) (lf 114852675792889672121417788) (lf 704588) (lf 945837291111743508))) (node (node (node (lf 5301985295) (lf 1098976173398655026) (lf 5301985295) (lf 5301985295)) (lf 12322920488879339945998) (lf 3342661) (lf 1062926485121916940)) (node (lf 103364630364300) (lf 1925283) (lf 105557411430416) (lf 1098968476816801800)) (node (lf 92487031301390908245950482) (lf 16443662547) (lf 119857237147676) (lf 909804097522712588)) (node (lf 35738222026781) (lf 115457138689183988937637950) (lf 983152) (lf 6936723459416915230756))))) (node (node (node (node (node (lf 90119) (lf 801730898189238308) (lf 90119) (lf 90119)) (lf 35738221977629) (lf 137455464202430) (lf 864791188308672564)) (node (node (lf 18143082815497) (lf 7748479288848530505784) (lf 18143082815497) (lf 18143082815497)) (lf 102158438020455122562727954) (lf 3342663) (lf 945837291984273428)) (node (lf 221199) (lf 7047258181) (lf 12885426192) (lf 1098976173398310920)) (node (lf 1089973376418857106) (lf 16846315699) (lf 85767544537116) (lf 1062926485121892364))) (node (node (node (lf 2483101701) (lf 909817289648930852) (lf 2483101701) (lf 2483101701)) (lf 1564859) (lf 3375377) (lf 105558754033728)) (node (node (lf 14161436819) (lf 909830483788464188) (lf 14161436819) (lf 14161436819)) (lf 64327135043605) (lf 3490139) (lf 103360469106748)) (node (lf 352291) (lf 16577781927) (lf 10469212184) (lf 134148203970568)) (node (lf 64325255864357) (lf 7986667575) (lf 12482723892) (lf 8707610881700160389140))) (node (node (node (lf 1188959098322862084) (lf 9002812839971183280166) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11953868503918561476612) (lf 3473695) (lf 8053751886)) (node (node (lf 100065692762246) (lf 115454895603780) (lf 100065692762246) (lf 100065692762246)) (lf 68725718605853) (lf 3482023) (lf 1062960569982378058)) (node (lf 12282290311) (lf 16846250155) (lf 16912449560) (lf 7453223273088327909388)) (node (lf 9076653869361651925142) (lf 16980598971) (lf 12483166266) (lf 828743702276407316))) (node (node (node (lf 81000833945388945089052676) (lf 9002839868166017318962) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1053962173196812426) (lf 3408193) (lf 129749620613128)) (node (lf 18143888187405) (lf 942183) (lf 3359103) (lf 738671705165299720)) (node (lf 11142328850567594819598) (lf 16040911023) (lf 1135012667535654936) (lf 846753700323491852)) (node (lf 103916399648939) (lf 139105067180221) (lf 704590) (lf 1098959680724058132)))) (node (node (node (node (lf 1204357) (lf 8707664933691781955620) (lf 1204357) (lf 1204357)) (lf 106115557187741) (lf 8658034801) (lf 105558753935412)) (node (node (lf 1224996691971768328) (lf 909828284765208632) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 133055068520594) (lf 3490127) (lf 90166329376804)) (node (lf 1269911) (lf 7315693605) (lf 14630469648) (lf 945857082320945160)) (node (lf 31339638579221) (lf 68727597867093) (lf 85767544750108) (lf 6789140490831622602772))) (node (node (node (lf 2483200005) (lf 1062939679261229092) (lf 2483200005) (lf 2483200005)) (lf 11806492703664705601592) (lf 3490065) (lf 105560633147456)) (node (node (lf 46732801155093) (lf 1098981670956597308) (lf 46732801155093) (lf 46732801155093)) (lf 67626206978123) (lf 3342685) (lf 115455096930372)) (node (lf 1400995) (lf 1621361843598311524) (lf 1134992876326060056) (lf 6567707499954620760076)) (node (lf 64325524299797) (lf 66528306077753) (lf 688180) (lf 6936777493816350752788))) (node (node (node (lf 5033517067) (lf 91265639694374) (lf 5033517067) (lf 5033517067)) (lf 12027736550504854511682) (lf 3309861) (lf 119854821228628)) (node (node (lf 10330428900450345598984) (lf 134148203970628) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 68725718491165) (lf 3375481) (lf 6980100188)) (node (lf 1515687) (lf 68727060930637) (lf 5100699672) (lf 747674508521160716)) (node (lf 31339772813337) (lf 68727329366109) (lf 12885540928) (lf 846758098504220692))) (node (node (node (lf 9463480452) (lf 9002857882564526833714) (lf 9463480452) (lf 9463480452)) (lf 59929625469003) (lf 3522881) (lf 828739303625916428)) (node (lf 85837127663781805736280084) (lf 1990885) (lf 3473791) (lf 81368424022024)) (node (lf 11745419407) (lf 1657395039200723052) (lf 8053702680) (lf 909804095509397516)) (node (lf 7010609527555859234970) (lf 139105000128700) (lf 917588) (lf 945837291782946836)))) (node (node (node (node (lf 1204359) (lf 828752498369429540) (lf 1204359) (lf 1204359)) (lf 105565801365660) (lf 3219847) (lf 5637767220)) (node (node (lf 10134659219) (lf 1098979471933341752) (lf 10134659219) (lf 10134659219)) (lf 64327672045651) (lf 3277139) (lf 1098968476817285156)) (node (lf 104463940632718) (lf 16443613413) (lf 105557411659792) (lf 1098979471933243400)) (node (lf 64325524299827) (lf 112434676543674628493180980) (lf 9298140883638609985564) (lf 7748371182666264117268))) (node (node (node (lf 11074117765) (lf 8707773020082839044132) (lf 11074117765) (lf 11074117765)) (lf 12953559225) (lf 3424537) (lf 5772001356)) (node (node (lf 10470203538) (lf 9002956967253887303740) (lf 10470203538) (lf 10470203538)) (lf 137453652033738) (lf 3309923) (lf 134148203995204)) (node (lf 10773348927598900822020) (lf 7181262891) (lf 12482723864) (lf 7748299120674179547148)) (node (lf 101717107957911) (lf 2056315) (lf 983092) (lf 801722104512135188))) (node (node (node (lf 13624254603) (lf 801734198334734378) (lf 13624254603) (lf 13624254603)) (lf 98531217821735768159698950) (lf 3309863) (lf 81370235961352)) (node (node (lf 10537361555) (lf 111057654480970) (lf 10537361555) (lf 10537361555)) (lf 105181121517887267174711324) (lf 3506553) (lf 134148204068959)) (node (lf 10994736874783047434250) (lf 15906717924) (lf 100063611633688) (lf 801717704049704972)) (node (lf 66524279136281) (lf 114852675792889672658419804) (lf 138551351017536) (lf 8707709960891962720276))) (node (node (node (lf 1140973575) (lf 1098976173398458418) (lf 1140973575) (lf 1140973575)) (lf 51132458639373) (lf 3227973) (lf 945832893937762316)) (node (lf 103914386137229) (lf 1990887) (lf 85763786211344) (lf 828752495148040200)) (node (lf 1581231) (lf 7718199347) (lf 10469605404) (lf 1062926485121695756)) (node (lf 9224227823600260169882) (lf 1056863) (lf 16912449622) (lf 1062930883168501780)))) (node (node (node (node (lf 1597579) (lf 7453331372673524531236) (lf 1597579) (lf 1597579)) (lf 516155) (lf 3211529) (lf 7516831796)) (node (node (lf 12013723795) (lf 9002956965054864048184) (lf 12013723795) (lf 12013723795)) (lf 64327135158293) (lf 3490135) (lf 101161445654584)) (node (lf 4362346521) (lf 7047274567) (lf 105558753935376) (lf 129749620391944)) (node (lf 33538930286629) (lf 138554908754148) (lf 11677646894) (lf 6789149498030877360148))) (node (node (node (lf 4764803079) (lf 1098968476817260580) (lf 4764803079) (lf 4764803079)) (lf 614467) (lf 3375389) (lf 8053751884)) (node (node (lf 5838675991) (lf 111056849027140) (lf 5838675991) (lf 5838675991)) (lf 68725718605909) (lf 3285391) (lf 129749620613190)) (node (lf 10846928735012479320070) (lf 15906726059) (lf 688152) (lf 6125057699778824273932)) (node (lf 135801968418967) (lf 8255135803) (lf 105565599039546) (lf 828743699860488212))) (node (node (node (lf 13624369291) (lf 6936804531906789441586) (lf 13624369291) (lf 13624369291)) (lf 99740291233316286277107722) (lf 3457327) (lf 6375915528)) (node (node (lf 14698111123) (lf 1099008059235991644) (lf 14698111123) (lf 14698111123)) (lf 843877) (lf 3391869) (lf 801717702841434120)) (node (lf 1053937981793255562) (lf 7584211023) (lf 105558888153112) (lf 7453313345080875483148)) (node (lf 66524816023577) (lf 114852565098911132447113276) (lf 14630469708) (lf 81370035027988))) (node (node (node (lf 11745222795) (lf 1098976173398753330) (lf 11745222795) (lf 11745222795)) (lf 1728595) (lf 3162439) (lf 1098955282677751820)) (node (lf 103364630315148) (lf 8929278100447367282850) (lf 10469212176) (lf 828753594659684360)) (node (lf 102816619585683) (lf 16443662515) (lf 10469900316) (lf 8707773006888699510796)) (node (lf 68723839311931) (lf 2056439) (lf 16912449648) (lf 7453232293481722200100))))) (node (node (node (node (node (lf 155655) (lf 801730898323456036) (lf 155655) (lf 155655)) (lf 68723839311925) (lf 8658067577) (lf 100063611633716)) (node (node (lf 1224988445433233416) (lf 846777891189915704) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 102158438020456222074355730) (lf 3162443) (lf 81370236551188)) (node (lf 516123) (lf 7047258149) (lf 622608) (lf 101159633616904)) (node (lf 8929061901273685835922) (lf 16309182643) (lf 85767678754844) (lf 1098955282677727244))) (node (node (node (lf 4630585349) (lf 945846087204765732) (lf 4630585349) (lf 4630585349)) (lf 1564855) (lf 3408145) (lf 105558754050112)) (node (node (lf 1220629) (lf 945859281344299068) (lf 1220629) (lf 1220629)) (lf 12618104422856248672278) (lf 3178845) (lf 1062952873400983612)) (node (lf 417827) (lf 135255904018598) (lf 85765396856856) (lf 1099008059235991560)) (node (lf 64325255864341) (lf 16577880247) (lf 12885426228) (lf 9002758786880050085908))) (node (node (node (lf 1188963496369373188) (lf 909818389160558630) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 11953940561512599404548) (lf 3490079) (lf 7516897358)) (node (node (lf 18143619751945) (lf 1098993765584617540) (lf 18143619751945) (lf 18143619751945)) (lf 68725718556749) (lf 3539313) (lf 1098989367538212938)) (node (lf 15503646887) (lf 15772246187) (lf 1135002771930857496) (lf 7748371178268217606156)) (node (lf 9076653868811560468630) (lf 16846250171) (lf 12483231802) (lf 8707691946493453205524))) (node (node (node (lf 9887797105876965343236) (lf 846774591044419634) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 51132458688581) (lf 3440961) (lf 134148203995144)) (node (lf 51129505521677) (lf 106994141370981130044981282) (lf 3383707) (lf 801722100888010760)) (node (lf 11745452199) (lf 131407344877742) (lf 5235114008) (lf 846753701934104588)) (node (lf 103916399648923) (lf 139104664527037) (lf 16912449614) (lf 909808494763917332)))) (node (node (node (node (lf 1335429) (lf 9002812838871671652388) (lf 1335429) (lf 1335429)) (lf 139101174472891) (lf 8658034753) (lf 105560632983604)) (node (node (lf 3422724115) (lf 945857082321043512) (lf 3422724115) (lf 3422724115)) (lf 1089990970752647314) (lf 3162451) (lf 90166329393188)) (node (lf 1269903) (lf 7852564549) (lf 917520) (lf 101161244229640)) (node (lf 64325255864371) (lf 68727597867061) (lf 981870486714220572) (lf 6936714443421567451156))) (node (node (node (lf 4630683653) (lf 1098968476817063972) (lf 4630683653) (lf 4630683653)) (lf 96718788228421268288241696) (lf 3522833) (lf 105561170018368)) (node (node (lf 46732801187861) (lf 909830484996472892) (lf 46732801187861) (lf 46732801187861)) (lf 51133398212635) (lf 3318163) (lf 6376095812)) (node (lf 1466531) (lf 7315742795) (lf 11677319192) (lf 6789068428839538032652)) (node (lf 64324987297813) (lf 13872528070710259515496) (lf 704564) (lf 801722102096216084))) (node (node (node (lf 9597722763) (lf 909818390368567334) (lf 9597722763) (lf 9597722763)) (lf 12027664488512300269574) (lf 3326245) (lf 1135026961187029076)) (node (node (lf 1269787) (lf 129749620686916) (lf 1269787) (lf 1269787)) (lf 12839492372788973043788) (lf 3408249) (lf 129749620613212)) (node (lf 1515685) (lf 13429734148749317144652) (lf 5637570584) (lf 747674508655378444)) (node (lf 66524279136309) (lf 68727329366077) (lf 12885590080) (lf 7453331363877431509012))) (node (node (node (lf 10470137994) (lf 97861233049650) (lf 10470137994) (lf 10470137994)) (lf 51132458688525) (lf 3547567) (lf 76972189843468)) (node (lf 85837127663781805736280076) (lf 1876163) (lf 3506559) (lf 1062930883167813640)) (node (lf 16040452263) (lf 1990771) (lf 10469408796) (lf 945832893065232396)) (node (lf 9224227824150620029098) (lf 139105000063164) (lf 983124) (lf 9002956945263654748180)))) (node (node (node (node (lf 1335431) (lf 8707691955289546227748) (lf 1335431) (lf 1335431)) (lf 138551351550138) (lf 3285391) (lf 5771984948)) (node (node (lf 10403094675) (lf 909828285973217336) (lf 10403094675) (lf 10403094675)) (lf 51132995624981) (lf 3359063) (lf 91265841004582)) (node (lf 2214830097) (lf 15906676901) (lf 5100699664) (lf 111055641018376)) (node (lf 29140480991253) (lf 138554908754148) (lf 102266258800686) (lf 738671709728833556))) (node (node (node (lf 11074183301) (lf 945846087875969060) (lf 11074183301) (lf 11074183301)) (lf 106115624304824) (lf 3473689) (lf 5772050508)) (node (node (lf 10000416900) (lf 1062952873400959036) (lf 10000416900) (lf 10000416900)) (lf 137453652033690) (lf 3178857) (lf 115455096930374)) (node (lf 10773348927598900822020) (lf 16040960235) (lf 12885426200) (lf 666609716838957068)) (node (lf 135802102669491) (lf 8389615707) (lf 16912449588) (lf 8707664924895688933396))) (node (node (node (lf 11476787339) (lf 1098971775351947306) (lf 11476787339) (lf 11476787339)) (lf 50033081294923) (lf 3326247) (lf 90166329114632)) (node (node (lf 10537361547) (lf 1062960569982353482) (lf 10537361547) (lf 10537361547)) (lf 778331) (lf 3539321) (lf 1099008059235991647)) (node (lf 10994736881380117200906) (lf 16913375466) (lf 864793387331960856) (lf 801717705660317708)) (node (lf 35737953542169) (lf 114852675792889672658419772) (lf 639052) (lf 9002857866071852417044))) (node (node (node (lf 3154255887) (lf 1098976173398474802) (lf 3154255887) (lf 3154255887)) (lf 59928551661581) (lf 3260741) (lf 76972190040076)) (node (lf 86321998758028) (lf 1990891) (lf 196624) (lf 90164517175304)) (node (lf 1573038) (lf 16577896691) (lf 10469670940) (lf 1098955282677530636)) (node (lf 1548349) (lf 1007727) (lf 14630649946) (lf 1098959680724336660)))) (node (node (node (node (lf 7158066364012550996100) (lf 846766896073637924) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 516151) (lf 3293449) (lf 119852807913524)) (node (node (lf 14161207443) (lf 1062950674377703480) (lf 14161207443) (lf 14161207443)) (lf 64327672045637) (lf 3539287) (lf 1098979471933562936)) (node (lf 4362346513) (lf 7047274535) (lf 5637767184) (lf 134148203773960)) (node (lf 33538930286613) (lf 16913440996) (lf 11677925422) (lf 6936723450620822208532))) (node (node (node (lf 4765048839) (lf 1062939679261524004) (lf 4765048839) (lf 4765048839)) (lf 680003) (lf 3391773) (lf 138546787287116)) (node (node (lf 5838921751) (lf 111057654333508) (lf 5838921751) (lf 5838921751)) (lf 51133398294557) (lf 3375473) (lf 134148203995206)) (node (lf 10847144907794593103878) (lf 16040943819) (lf 14630469656) (lf 6272631652368769122316)) (node (lf 135801968320663) (lf 16980599027) (lf 12482871354) (lf 7453313349478921994260))) (node (node (node (lf 13624500363) (lf 828760192534904882) (lf 13624500363) (lf 13624500363)) (lf 128657491845314) (lf 3506479) (lf 115455096930312)) (node (node (lf 14698111115) (lf 1099008059235991656) (lf 14698111115) (lf 14698111115)) (lf 876645) (lf 3416479) (lf 828739301008310280)) (node (lf 1053944578863022218) (lf 7584210991) (lf 981890277923356696) (lf 828739303424589836)) (node (lf 12953526455) (lf 114852675792886373586534460) (lf 917580) (lf 81370840334356))) (node (node (node (lf 11745222791) (lf 9003074055346641010738) (lf 11745222791) (lf 11745222791)) (lf 50033618231379) (lf 3211591) (lf 828743699524943892)) (node (lf 270351) (lf 1876069) (lf 85767544340496) (lf 828755793682972680)) (node (lf 837769598262853778) (lf 16577880275) (lf 10469965852) (lf 9002920912068589207564)) (node (lf 33539064504349) (lf 2056431) (lf 16912449656) (lf 7453250307880231714852))))))
set_option maxRecDepth 524288 in
private def p13058 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8c4077844108d5134e269824881ab035406b801e8ef3036c07d461186f61842221c35b088512fe25f836c8e4b0364302462387fa0fba2a4c36104f50e061c0840482ab0d840aa44ef806e10aa276c415089513ae015806889d30f141f744e780ee0d7c21744df821e1812212c4250111137625e846489b30f0c2634429886a10a2082c1050961134e227847a85670ef412b82b2896308c425880888943122c1b6443d894210f2265c8f301dd033605e80cc898f036c15c44c581c20f2415c44b5882208c2258c42d08d5122e23684c6887310e423544258916109220bc41708ed0aa61db82a8888b11e4222410b821612d2217c08906da10bc26340a5814a0e1c0c244a5861e239a23fc3090c4511be16b8778881709c4480428184ee23fa11dc0270a91086e10d840a846708e43924135847223e2096c23b08fd04860908134811f00bc0474097825a025a0b1c21b046505561108162824b04940aa424d84760932129c23b04a505060918140827f048c09f413d824604f20b2c22102c904de0908136845f086c117422d843608b2115c21b0455091e11c8246849708e4125424f8476093a128c23b04a1095611d8254847f08fc1404287847e0a1a141c23f05050ace16b82b284f70b6c13d446d88de11b221dc46f087510be237842e821712c4085444189621102246c4b10919118e25884a4885b12c42164439896210e2227c463089d108e23184228843118c21044c3898a130a22ec4c508b9126e269849a897b137c26e44a389be128a223c4e7088d128627384a0892f139c24b448b89ce122a255c4bd095512a626584a88913132c24442e789b20b9a247c4d9091d0fee27683fa89cb13a41fd44b589de0fea259c4eb07f5111e27283fa85cf12cc1734445896a0b9a085c4470215110e222810a8563110c08542a985ae0ac2153c2d9054d096e16c82a8847b08f412d425d847a097212cc23d04b10a1611f828480af04b402b4607844a181a47ac24111ed0a461c3829091df090447743c7825e0f1a476c24111e9238e11d88ec82cf08940b34173845205ca0acc12d02b10576096815c82b704b40ad42618482098212fc24104bd0e6609783988387089c0e141c7844e071a144c243051107d611281f483db08940f6415f825a057a0bfc12f02fd060e09781828517090c14541c1844e07020e2c2270389061e0978186830304bc0c04185825e0612131c24104c509961208264851f090c14748d98482238a058c12f016110d62698434918b00bc124449d89621272264c24908f2132202bc16900ae057205cc0df017101f603f807d003d092611c8248916b0f0c1f6428d84860a323bec29d11891de606983bd04fe0ac2268c4d309a11dd63f988cd053623623b8c3fd07d10a361c3828c8b8f171c2bf476d8fae22d414d88ac851b029414645c78ba607ec2e341f1844a07c2192c10d01f105ee19283230809049e093817a8c23090c04d828c8c0f0f140f844af84860a3220fc4af083d07ce11281f28c0b08941e281f28aa3036407d413982520c6409c4363860a0cb2122c36506c60bf20e9c2390489055e092804902ad07460e881d30ee209a43c241d383a2074c13387748a930c1412441d384da07463be877904e61db20e6c1cd03a6074430281dd0c0d07460e881d50c21074e0e685510a92074c2a5490184de09ac46548ff80561c92390c1290e411c96185824a884f09dc185833104720494024802b02ae109c1254479895e11e2390c035027110ce23d846308651c6e390872505321c6a076c0af01d9052620083ff07fa05240e3811302e508de111823691fb0d7c110807702c50f6e20483b7069a0b041ed836d0983137426f84c08817102c11748e986120094474446189b2118247dc8fb06220c3446948fb905a0c244174291814a0a4220ec41d08e523e6013824691ef0154130443f89be10fa038c3c1077e0bf2037c06f001601c247ac05504c523ce082808891e30f0c1f748ef80aa0992058c387014a060a047c19b054a023c0584135860e04d2476c321007e094a475c04509b7112c20ec4db083923a609081ab026d239e090844908e212dc09a824907220cb2311c3cd04f20d4225dc41308e1121e23a8459899612ea213c42708b1106623c8419089a04ca22bc487084f136423843c7870a0f240c24347853a0244058408b87b2022c26e84df084d07be21c84b109a902e61e182b6816b02e400680b480bf09041a3805f04c5059e1e381ee812f014c0b3815c812b025c04a81148837106c22b455588aa120e257848288fb13642434413882611f225cc47d09b212da24ac4d908b1105e20b849488ff0c741284415882a12e222dc41508fd114e22984db08b5114626c8450885704a409c435b898a10aa1abc35b05d60d5a061c0c30182007a2a9c3c3073f036c15b4231843608c21ccc0990305073e1cf82ed073107362aa81cd03b6073c2a941cd8aaa188c0e685628aab07640e581d70aa92396472889104d6225a472c26f04ea2232471c0d701b60992470c10f01f51da614f829311391d9e3b3876904ea22da3b3c27704e61d9a099c121026506260c488e311c11d4e3a9874103321daa471c8e51046062c436418991c606840c4819d101d23960c781a51005238647088e391c606540d5880091c720640c8886491c3204442e81991115) (ReplayFast.packedGroup 6 0x746208836c81470744051840b04f209d4460403f807e0502327c2cd05860b2432749ad877a26b41cd421b871e101c08f81d9043611b623688bc866b0cd402349a7881a269a3bdc26704ea1dea4d9c39b07d120363cc819b10191ede0cc87b6935b0ba44d64017802e004c0048145018601024d8c19310c926be44587bb033621724d6c2eb06cd0146028804f022926ae004800b010101ae019806a9353127423549a7817a0e844d0c1db1341139610280d0877b0bd417b836681a70b6c06983bd09c9269605d83a303dd24660eb85b48ae315c448c856e8ae308140fc8570856302f415841f5838e04340fa434186822572272c4a309c9268e19b8354845f075c117420b841615ca117c11d045d2686056839103dd08be0548205045d14c640585310a7a02bc292499f81b603da4c6c3930b6922be45781dd03b214c2457c53703b6169a25ec4bd076107be0f783b090ef006400a8080817f02fc153480b901626342b7480b815202ac2d646fb915e21dc40588408de71bcc37d480b833606bc405499d841e06124bcc27f054d035e00c80d712f10ae615c82b501ba12ba267c4390925096e1d0825a897b12f42674877915e1e5a3c9c8770f25266e018824a932b025406242b18562032a1e9c0a102290f3e1e983cf11412586134823291d700944c1803d11d524ee49d8448846300c4118483186422582403c0a113291bce09886f30de2065c382479390621e4c0cd8806906b262c41a882d04ce20ea4ccc03b13111bee37986fa932f0e3c45e499583ce061228ec0ad0a39114e203838f0761042e1d180bb021509ee1348134827f114c09f427184e209ea37bc5ef03ba173a011c0230ded264e0f5815e932316dc1a685a8816716b42f8838f0bdd01ae03580b2931f027c147498d815a15da4c5c98b105209b4412498b84d209cc4194989804e011420ec41d0269261e06c81f08b93261c10381f90b91261e2de82010ba926161c983910bfd0cae1958246894b08e4252428585260a12096c30b0259241e0d18906822302840884967860a2312159c02b12cd034e06982b293030c4c4c04983804a2562140c239050108ee11c823a930300c4123497f860a04d24bec049066204924bdc10d01ed25e605b80f691770c7c09f487790ee06640cb87e490ef1ec40d78876915f22bc43e81af0f6922be0cc81970fed21be45d819910dd044608884f587020612249c11d01950b5608c811f023a13d2142c26705560a1416a84a909252296452827304d222ba452c8a904da22922adc97912f61834054855a92f702bc055854a92f314a42c180ad0b11014e029815e92ef0ffc1f4497586320e6a4b9c0f5016925c604c896f806602da4aec05302b9025e19e809691e70a4c133895c890f075c117c0cb087208ba23fc8f306c50e7611c829f08fe121c14042af862a0f9c1ce40e7867a057a032c2750056039c0428064855b0abc156810a850b0aac142496d8132061247bc91511ee08ca4b5c03f064209424b4c3c9123603da390c3190e4107960f28214928b00c44a2496784ea092a4b2c099016d0e761be839c82ab01ec0aa4291882208b2121c24305210f2618b84ee820b0cec12f40ef859a018c08b84090412041407740e1879203840f9434f86160d3a195c8f30655258e04f84ae92c300fc09f46f38de606640cd86e48de71b9c0d786f292bf0f0c15a495d855618e24adc33d06a92566183813292af0cec1314955863e00ec09f4953842206124a8c31d007a09420abc33102ad253e18f88fe929b0c74196494b84ee091a4a4c2110aa1134e189803109a50a160498284928f0c4c0188132928b1064125428586ea0a124a1c31506760d6226bc1fd0b4d11b623684d69283103c1d884d708da058a49fc40f02c524f610485c8872f0bac1cb441b883611ea49dc451027d24e6009806c926f038c037434f8496121c1a7493580320034036492785da249a217c34d085d01ae00c806a88ff0cc423f4933863a0caa498c37b095d24be013847b08e6108420a804703aa0d8a2dcc1d503ba16e2496c2e905e60d52495c0bd117a07be0f780ca92530cec476492785ee0d62492c03d008d241e01680c9120d0e5e17b839692470f9c0e749218012005405b44d389a604da48fc031026e113423c824684631064123412d804e113423c813504ee09a418e803d089211342258413083e10540968047008a0cac08d807906d208c226dc199026d0cd626d8132849b0c74126404d809a0cd412e4203840616f248ec37d0301246e18b8720923307ec2d24917806e04e248ac04900d1244e18e803d04a5244618e8362921f08a41118176921b026c05b490b86be0db210dc2070435242620884b1823e12c21c0c3850701152603d8548920f011c26d8136920b03841e482b6920702f41d082a691af0c4c12448bd87420ec2051c1d1081622f413b88d6813f028c04f811492030d342ff4725844a036408a460781b207ca265c053067a057225fc2110e4903b606c860681a3034415f80ec888f111c25f4441822e10b422084ca8887110c04443c7878e03740bf48ff807605021e3c0b111fe06021c3c185078e0e1c15b48ff870a0ada060c0c1038123e606c80f8856310d4158406780ce23de211847a91e71054239440188020fba473c2eb05ee0e6a212c317085508c6212827a81df)) (q (ReplayFast.packedGroup 6 0xdfc4b147338e661cec14c8734932b265415082a31129265644882a51141263e14f87c292bb0ea41d382fc80a324d403680c500a10d0e1a1840490b70eac20241eb83d6016c073485987ca1012093c3ad0606049a1c0c90f070206ec19c82fc90af215c42c826710b5251644581af0f75208e0d388229273014403649138132007a485c0d901ed0ade03883e88023004415b49018702060a262c0a5098a090a462c05d04c90d963dc83650f1d0f761c682cb07b91fbe189899a80fb01f40b94433861e2312047c2a5011e10cc1d247db803202da026c2670099102e20589010fde0a7c3ed490185260a543f1440b88161fca46fc3c5041e0fb221cc1af13810bee131826106860ada08cc119040a10e417d486b86fe263a1cac3710729112e225841512650bd617a839a901b09dc118480383aa2492243c11d090d1ede17b82ed06a9002600489388207138c23184e10936040a278c80d035e1eda25cc4b912250e56189803105320e52272c1af0f551376204834d1215133e4c1844908a2253c0d881e0890f02f42434453846a05da220c3a103b6114a148c06308810766204838f03b20f5c26e829081ab035407b43659046066c40141d78f0e05da06ec0ad03ae02f4267822a817f0d9405f40118022037206ac01101a9005e0088016848b00441224071802201c2061c0110185007e008801e85fb004417e419383ee064a252c26b139510be187842e85c70c4c171407d8022003c03e410b843e042a245c03109490fce1bd896285f7046427242f1858e2372007c00f09e1006e08f848a801f0bec1788355001e006c13180a286cb0d9423743df9172207c0cc886a87bb0f7c1f983dc917f084c1f741f183e207b41a2895c83e7036446f81f3070a060c0ef823689270a8414d889a86db04741b68492874b0c3c12440bf874a02fa45bc3ff07d922c6106823689e70e44155c1d9087d0a9e01382aa80230044279410384fe0a9c08182a8914b23943af42f987fa0fb2177c8c90ee609bc45f4241914a22c44558267116d007620684e680230bbc00e82f9002209041aa8900817f09fc05f44b989722532480c06d0145237e106841c90ab21540cc885a916709ac459487990f21d641358874883b03640f6428785b20b5c143413f86262512014c029027d0c860b2897e84f70c2c13d42ab883a011a026c2ab009900fe190803e8f73237c3dc4787842608da3abc7570f0d20fe0ba815c87070e0c144482d862a0d523f4c82f112a068c3f14193832606ac3dc419383261e6c0ca878a8327064c0d6880e88c31fa42304339866e0ce4202441986261062264c9bb107e20b4180882a883300c420c824880cf0a040158066872b13241ca432b860a0c7c195412786e6063c093447f88fe25fa230c461105d237e0cc81ab035e1eb23dcc7b9032e06a443647b98fae06443dc44e7822e018c273442f853e0aca07fc409085d023604a80b6810f021c07f808c913b036c26c80f9139203ea3e0c89d0f8121064ca811488c304c43f48875032e1f8a1a8c30b060a0c3c46f42e3860a210216fc9010bf506ce1988350824f0c7c0d9832d096e11442308141000e049a09fc049024b0b8c16f82dd027e0492171c133127611241718495024913b6183898309da253249dc93b026525c606d80f8887b03b406c855112e203e2068c2bf01a210f4237444380ee110a1b2c4a30931037e11483650809037606f80dc86b30c541ac40dd81ba007a20bc30f082d000616d82d70001272e01588ff08ae091a4e4c055006601b24d9c05500d908f616c863680031204209848908e208f4000824691ff0b6c16b88fe931b0a7c497c2d7125d105e14c8249082e0b5c16c8371047d24be1e682ce84b30b6c16b832f04b1093616d82d9049923fe025823c81230b5c16c8091050523de01e824e91e70cbc12e483780420112413c485100b113c4c14165863e00ec238892f08a223fa03dc07b02c9003e007801b00d91fa63f481af03321eba3abc74903321d5a3f4c791033620123f0c7f10fc2099c3f4477f871a26321bfc38306fe10122e1c295104d11b614c883688cb1dfc3c3877711e61e021bcc27512fd0dde1bc8377080910fe08f840f08da058a1eac3b7057a0f5221cc43f08ca08aa1d9c3a107650ec605e83a1081e058c2338435093613442498903053a0ec212dc0bd04b50db621c836c8a9309dc47b436185d60bdc1b0445f8aa60f0c30883e886c30f044d9416586c2152422f816483f3173c2d681f90b85122e1ae848a938f0d7411649c580f2242226bc5a509ae16da4e1c34304bd12860aa854908bf123422f422d8822128411649c1854a134a41fc313107d26961a589a48243009409049bf867e23b2076c21101d90ab616b82ac9373092c48fc2cf095312a423a481d8626247a3b7c29d0edd1d0640e87408f2b1e544dc879a8f2b0a641528794937b103449541d183a20db2245c4b503a3122c0e8481d903609ac40e40b98172255a391c29f05261c8a420c30f10811f063de87c905321f0241fc30b060a20fa4ddc307061a0c4c467489d93760a9414d889c9377225414e888e93730a6c41c49b7904e1e4414e882e8e9f00f401d874e936b00b437649a5861623ea069c21d01a523060ea89a48fdb04740ee836c813f027c145440b8fda0a643ee436d8822058a118c3130461) (q (ReplayFast.packedGroup 6 0x2252085c399070a05fa050c0630a11025e2f685e30b9e0d7416a401d803a025c05a401d81420d5c08580970f6e0d2c0ba801d116a0a2420540a186ae24b400780a1062e1632050c10b0f6e0d5c0c9819d03be060c0c080190142181419e883e8217025c08585ad06ae1edc0b4410b82160c5c1aa842b001a256c04b87b702ce053c18b842b001a256c3db8357029605dc08988a509be06120b3c1cd03c2060c4d781670b8e07e42b883910ab5044e0a181c1022622920b9c14302ed042e04b87b706ae042c0b485ac82e315c42d34169916a16d40b881c9051201bc0b4873282e30a2426b87c082d30b8c27c80630b51042e04b83570696064c1f683c3078a090c20581f9045e160c29082c309fd02fe0b88176812f02fc04b80b7806624d405b4097817e246c04b8193126a1edc4b8828f01db102c2d64097817e24d448d87b706ae060c0c284bf0996025c0b48151036a1c9205fc0fd07920d5c3db81730f0e077c0ba889d073203b407d83ed019e1dbc1da810b0b4a16bc2d485ad0b6202fc2d1410b87be06b40c485990bae14e42ef85bb0a0e01dc1af82db021506b62c486430e8506262fc85ef05761782085c40d021505ce07e83c90f6e0d5c0bb82290ef22524470855501f622dc17c83390c0e1dbc0af8173029a050c0c481cd0b6a1d741fb8614833b06b40ce860910461e3a304c1a1033e1e6a0d6c795118e20640d6878c833b068c0ce81a50fad162e38c871a8b0f1eb44d7455b8ab61f22117c63b0c7a15a4312858b0c6e103405e822e87ef161c30b422d87ee08b22c3c54d076218222c1c7d1103e06bc45c45278db61b640d786e28a3f201c07b446d8a3e18ec319862485c7161c29383b10b050afe15f864083d311b4171882f060620aa0dbc1b703d210123a0c7cb035e22b2325c22502fd190e0d5819110f113e627c85188c331d5413788708c27046c495410b8236042a28bc6130c32145c00d86088c57009c01786e48837106c4a745218c861484315801b0c95187e02c89568b131d043a9858904d6187c0cc88688b231644202474581d21e5a16ac2d503a102e605c81048e470a2425789d70571187e459876a8a3706a40d587e289f313e428a83b10a35181e00587da8c03046c4de459182f60d9a2c2c31f127500762da85850a321804310801d0c29163603883ec8b13206c433819911590e161c2860689ff16442c484ff003616322e1c5850c2a0b0c30f438387860e0a236c2e306220c1c46840bf857602fa221c46d0886170a12dc9a904b5170e2e1882e8b2b0b1c16482bb0b2911b641e846d10511c663918719052a1c7a319c01b0c651cfe464878304d623522aac0fd0aa225b21efc78107bd110e14f829310710886110844281ff0d7407f41178e6209ac3e7406985120ef408b403f8aaa00fa026c1d308e211ec23e842300d21d143a38749009a1cfa034c91500d2012c3ff4781901220f40c8887a8edf0cec46245cd908e060a2e0c5e70b9a07f42e047338e661e043b787768eb71d6c1f847ad90da069c0c787ac90db1f5c0c6886c8efb01c41f544f38b52178428385db0b9613cc2ec4775813213d23b3c01501020272036c8ef09990146036801300a10f3e1e788a307a2227a1a1c34311dd0d3e13b834e8ecb26543de898f0f911d863ba86de869f00ac1a745758aea1d8413a8277113d1d863b082730ebd1d6e1f483c5042909e63b38765115609e44544195832a06b43d546f78dee14f2266c4cd0eb609cc3be432787fa0c9a266c893113e099c44c43af899a0eba020c10f00811d6e448826d111915d6449889104f21d6a08bc37f0511034628385db0aea17742ec85a90b7e045c068493d813a060a472c3e3119b274420248a592b6268c0b9489792ba070a439c027005e1ba2408c3150f6e0e6a3cac94510211e2604e81848e7b1cf40748788886f117421b452b8f2a26da1f0c24502e50d9641488cd033221ca057c0af015a14aa0c9c19306c9089e1f0822690c703cc08a45c9880627521e9c185077a13d204ec09d07a5102e2e4840b0546225a419c197035e21123aec8e5114a20cc133875c902b1f1440a819710c5211e050809d132606021bbc3bd06ed0d0e19f8342906723943ad4825908e2124137874c844f089c4e04743904a20cc414826f0e8520ce133826b0e9120963a2882504ea20ca26dc02509b5040e15e8102876304741d8408f805e023a2a4c02b0a9124661c2893c91af00c446b443d842210f20f9c20d03e503460ff80d0918f06a40d587c8901306ac0ca8808912f0a5c4cd88c68efb09a444b47758e0e09dc38945c98eea25a43be840a89af22bc2a189190ba508262db82090b4d082e2e484d6840b081410585d4927b07a40c0426180ba0982453c8a70a6d07ee0fd893c841308242b749d987fe0fba453c54504121492102c207040a160214ec2a5053a229a0bdc90f02f5037608e80dc93af00644ab4993844a04520dcc1b9018901ee12b807a80b7016c4c9434986920bf24d2c30f0626269442149d587fa27521a9c33906a527561a4895c93a70dfc257415b82b2056c00582eb085527461bb839b05d20eaa4e7c3c31386028a4e6c2fb0145272e15c8288938325742024801903220040cd878c937706bc450499b8542102a4b4c40b054a1dd225cc10f12d10eb61d684b88f030a6c15287808e6b) (ReplayFast.packedGroup 6 0x219206ec27310f5034e43e87050296053c4328875108a0c8413a887a819f0c840a58844818f06544d887c8810f146c164407b80760c9a03ac6030c7a191403d864c80e3016c49a818480b7147c07e4053821a033c114810f0aa604a415a805301ee0434120804d001e01c441a81a901a5014e07b810d019e08a40878553056a04a4051800f0422084c49a805b00a6057c03a897707d213d41df814905fa0c6c01a816680eb084c07b810d019e08a40878553056a04a40268075027a031c03c860b0c4e02b42ac4075819e03dc0868229021e154c15a812901461c8441a84c9071607dc030804d0322031c08f807900ea075c25a846b085a021c06e89070ada10fc2b540dd821a07dc06985e301ba17920ebc6490c3a0aac323419189ee07dc08680d30a160374284413d8a2a147427d40c7819e084c07b810d0452043c2a982b50252028c3908835071608440fb8061009a04f40c881d7081a031c26a81eb043a068c05688bd0c51087608680d283d7152c2ae81a31179031e21684630112021c063853d0aba157c2ab82bb08dd075e2da862f015a158a0c8c62d0c1e02b42b0415f83c20734266413d823e0224258835b081e11a42da81a30455043e07b810d07060fa41f98931021e0c42038c3f107de088418c807080a70434029405b85e60bac47382b680a7014c02d4129819e04460ba84f2809b1f8402687dd04da1f62067c0cf029a075a067c0f7019e0ff445f8176819f10f407b810d02ee088c10988bf01fa0c9407c83f113b2057c1df8061019e043c088830904e204a4120883501a606a40c887e10f6609a43d741298a0e175c2dd85390b320b6c05d813c81ef1edc0e3810d043a246c07b81eb062e12e4109812902ee052c1f0421d838e084c01487b7125a05dc0a881430756095a02dc05b01ed071e408801c821b04340e3890f0f6e187c4b180b8838f043448781c7067e117c12f41c788be04340e3877111ce097a0e3c9c30809057e44e840107de188c1a183c111b203ea0aec4a9049504361a2802902be04340ae80b701f5057607a80a302b9057e0af8811068a136405b80a3016e08940e480a702ba03ec06785390b7e177428385d70bb6087416b811b00f20ac20aec0a703ee084c0ae415f868a248430382250672243c007822f07fe0f043ba815f00520fc410980f1022a0784040831b0286071a117c02907d10896112822f12910d161a2878706722044490801d01e205dc0a88143121e05b4420415d8bb614e42d485cb02ba177a1a2c787016e0cf605184f286730ce407a83c90146084c27943398672245c07d891b07e10ce648b80f107920fc215ac8f504c203da069c5ad0b6616ac21e85a90b5e16d41ae85a50742103406985b10aa6036c15a8931062324d407b40d38576034a0e8c35d03a10ad606d83c309b20fa449480f6814302842ec427d816224141e342718e4a0c420f7c52509fa15fc13e85790afe0e8408d8271071602f42be840d101607ba154c11d074207744a0427f91ca073a138c57f04e209f60ed856e84e315e42bb857f09fa046c1d080bd04e2240c13e827f0af60aa42c08407134215ba154c3c307d202e415a42718af213f408d80bd093e10ec40580ca820f0e841db827f1206126424d84a30966041c15441d180f2046c0ee87ed03a211ac216848d04e2022219ac33b10590c9e012833482bb1044243415982ba05641a28986838f17240e342c18582193c2c742c98e82206a0d6c57d059217b20b8c571035a05c2188c789038d080e10185d4824b04941ff83ea85df1cfc3bd82ee86130ddc4ba42f98efe26142db42f589e221fc42181970ff10ba64d288fa85c72214445829911010b5644884930f85049e3a681270ea9017602e826284af243c19c83e510b205bc2c8422185d20bd2104c3c3057107a604e81e8840b0d4410288d10612233a102c3010606234a0ffc205041104fe139813e83d324f41de82c2835b16f40ff8572827b046c110412587d60c9c3be40e788b610c206fc7f504ee1ce204bc7a504ee1caa026c27304d21f9a020c723017100a640880df003a04f41ab83e502ee05840a7814d03921edc39180b9056a01042058607016a02dc4a480e712da13cc2c58443004a0134014803d0e9e00ec13a884c809b0d9441286190332049442b4029888600a414f827508c900a63ab885504d600a4427404181720f9415a87b703ee0d2c290846d008201bc49a80b70422061437986fb0f26118401e831d047611c4209845104a2255412b87fd10661e8a020c34b0a4202e43db87430082181c05a80e31292039c4b6804d051e025c20c886e812f20c422a8451090611e4224896b11ae095c43888c3035a1c5a020c00f0082025a09ec357003a0f940fb80df02ee05840a781e9029a07840d8834b05aa0f2c3db85170e46110c205858b017202dc01281370892114409e828f1092214c1ca885085ab188428c860d0036186a092c8c30eee1c7c417804b0076049209ec03b02790b0e3258900851f209413382750ea108be019893881bf08d400e40d58752037a020c03912f603dc02080d483f30a5c447404d86ca1d5c20c802b0e8601320ecc60704c5045e08b87ca835b0c4426d419d83ba0ec20c9c20d0aa10626097891283030f944e7417f825e0e020b4c20703b1059e0a1807c8217026408541138ed2)))) (q (q (ReplayFast.packedGroup 6 0xa2433980b912860372144c2670ced09ee06e82050cd21fbc48b866a849f0cd406e4205840a19e2125c2d7054200bc18582731371081633b86710cde0a840aec29d12cd03761028289049e0aac06e815d0cde1acc35782a30d02005c346824b089223a44b986a0849711f44e486ab04da09620aec0dd05560814144824f053e0a643678677002e1a4c0ae8449082609fc35c415d91d225cc35240dd85560a2412782b1004e0a9406e827b02ba27243628267049509ee15882ab004e0a9406e803305121b3c13d89b30d85092e127830f049611dc255828905ae057416783d112e61a9a06ec2b10556009c12782bb01ba0a2412786b902ba1af215dc289049e1a1c0ae868a85630814144824f05ae19bc35986af079a0ac4253893705a50ac620982ab0d520b6c4a886b08557196c12782ab053e1982155c6610512093c155802f05610aae15582bb0062195c00b865485770a2412782b182ba1992155c2050ca50576187815c81bb09fc25d80dc854b093c1878205051219ec33b815d84e60574497427b84f6115c4b042058512093c16c82a50d520814358865b049a0eb4242869d089e260c0a7868c854b0aac127802b05120ac435e82a5053e1b3a158c02b04ee0a142388477082612ac126898d0d710aae01582890d761b4c3318285097609fa144c24f02520ac41878289055600ac25284170d820cec1aa86c9062e1a4435b831d049a104c24542ab8cea105c01386528513093c09482b105560c3c16c80290cda19e433883ad0ca5080e101820905110aae15587b70407187c10142ab849e0ac418784a506ae0f2c15586c28563093c16c86b10d52196c18183ad00521a72137c8ff04de1aba155c2d7085e09d414f891e854b0e9414ec4bb04990a6614f82a50d0d0a5618b8148849f199c35f86d5049e1a54413824c849f093c36b83170292246c33e86c70cce0b6c1e4814f0da201ac34f826f0192159a127c24f0d7d09c60158284849f199c138869505b60b6401e824f0902122414a867d0d6a09ec04a86c6852b0b6c16c803d049e104c23880210d6a0a16185894a84e3199c138844908261afc13fc2db05b223da13dc26904b109c63338133804a0c340994265932216ca12bc3ff137e131a129c5d90bd617c41ed85ec82df05bc0bb422f831606940674229900208a4035822b832e033a114c19909c9089e02980b4844b1464310860d138a186a111c74b0e8a2082110c90f10b5087e487827e843b243c46641e9921e07a2034c90f00d106de48781b680a3243c0284213921e274a105c90f06a5080e487896283f7243c43141ed921e21620f5c90f10d5027e487809e83af243c2024115921e04520cdc90f0e6906461508190832b12bc48783bd06fd06260c581a30f6906160d2806a82cb243c1e980190ecd04b625d897e81c30384478877903de07ec101408d921e2484040808c815f0c1c2c240a981c602a42b480af0a9902a605480ab0c29045e3e586eb0fa6045c3ea81650e6209dc09681890f1d0596096878f022e1f540ca812d0f1e1f4c0a5879f02ca06120cac27b012a1f3a096c7d3022e1f544c1812d0f99064614f806a830b053c3dd41178dd6045c0948730822f1f4c3e581850f1e0c5c0308149022e06260a7814b0f760c843cf41858f961f4413a823082cf076c4cb40a1814207ba04ec90f0139057e14e876c82930cec1aa408f8dde1c0c393808f0e3905061828932827b083c2744113862a089a01fc03f12d5043e1e183e881fb087c20383a307f5034e36c86dd03361b8a03ec33706cd01ce0d788d080d71f8c03987f900d601f204ac035136501f603e879b01a61f8c03987f90de21fdc03fc03b004e0c2c4bf831f08e20cac4c482a708fe11441b5811b1182253a03ec6f10fc601cc3fc830b13021fdc3f28473063a01fc01e8415103a0d8c3e481db054d01ce039807d12361cea03ec7f7012a1f8c03986f112fe01f4069c14b0f4d025603983170fc609ac1aa833b0fd501ce03981290e7501ce3cd86f10fee02540e4835700e61e1c3f187f7130608c40f7844d00c61f9420f80fc80e71bc43cd8073012a05cc3f280d30b7213b204ac6f1012a1fda07bc3570f6e24d44a9806e812b1f240a7814d00e61e6a03fc14d00e501f60b2814f0f9101ce3d3831f007600944ac844908a20504226841f08261f9406984ed01ee094c47588030c0101ae13987f280af014c037401f803e044c450401f803e226c14c8890803f1da414a888e802f13bc1758017121e25bc02b8094802f01ac07a8017029e08da00bc14f122e246c27782ed00d6052c0bb813d01ea0fc407182eb0066243400f801500fe01f400b83ff0732042c1cf81cd041609940878148803f00cc4868917123601ac0a5813d01ea0fc4007890f00c2007c0c4808d01821074039820b039a0fc408782e30ca2148c48486308293221c442888110ba0a14441413d921e00cc027808c8113022421480ca821f0f3c4458887079a2222069c6f101a61f92085c0d9021607b2086c73d0ff503761528432819f033c40788750062043c43f830d021a113423c80dd048d043e0878759025301bc0298356821f21d4086844d08f221ec067880f04ea2602086c0cf101e251c43a40fd807a20da07bc3070896260a069c307007a0c9a067c70510ea034c3ac891b10fe037443e814f019e) (q (ReplayFast.packedGroup 6 0x32011c0230f2102362a486fe807f00fc04640d782e20f140ff409d80fa027200dc53709ee006c29d40cb823a096c49f40ab8c9e032a042c0850a8217b405580e3016a035a042c5fb0be6150408381ef00a617f42ef80fd010a0b1c2f640fd81fa1502042c1ef00a617f42f983a10212031c0fb820d0b6617141c783b9010904262fb81ef00a617f420385f30a820e842d9816709aa127402b85ec820f17440ce85ec82030b3414840fd83b616ca06bc50f0bbe01bc06b81ad0e6d035e03185de819f08a406781a501ad00c6018858681f30b7c2f040db8bda17c41a685d8818f036c3bc80b701f101fe13b807e808b1ddc09387728063011406340158062005206ec00f0249009e15e802681af063c0d3878a819f01ac067818d045103562d480630a01032e2ca82c10b2502e60f780b9057e18fa058c0b103dd02a60f780b5015102c605a80b080e325b403840a98152003205dc1a7034a1e6205cc2cb058a18e2059c75b043102c60548116813b14c404e4089881e10342e84085880e12f41ec4083877213041eb407d85f202ca03ac41b047501960ba8065064601f2032c17500ca01d41f281ed02f61edc1d54075829a08da032c14d0296051c03a82eb02fe08dc0a5814d028e01d419d82f707ce05343c3814b0276080c104806480eb01f4095811300ea0f9400e40758256044c3c3813b03ae0e9c0dd82030172257c032c0b5081601d42d6853d03b608a2031c06303dd011e29880b5001901160d0819f00d500be16a849303f100b600f822f088500ae018862a804700bc0168022804306a40d5806a801b1ba401087c7008a1cbc3de802b01121f14142847b084211c4228830b0f8609d411c814b01ae1e740428123063e0cac01d894f12aa011c05d816102ee01940358139001a073c058813d02b61ea2032c39d11fa10dc06540218f8a022418b81490f7e1ba41a580450e5e1ef43e1867f01aa012c1bc847b08460194238847d08a20c140158275063e00ec1958999129e22ec23f82a7081a020c05d83a306be0084156833304b902263e180450e5e1ef413a80890f7902c60d884950662055c17381e302f20dbc0c387aa808b1ef43e181290f8e09cc02280898f1a260423d844f011101163de81290f8e21cc058847108f6114421080450dd1035e0a589990f3903560a5879c81131e344a387bc808b01840a587c50f3a00ec4aa894f008a011c08d807701760222058c30b048e1ef413987c2813b02d40354099872601aa049c11f023614da02bc0bd12f100960c8813e802b00944da400b83460612001c00307ce014c00a821502fa07941be880707c604bc04983190856002c0bb893101aa024402b409381260054001817302a1024e0298015042a000c1be8807036a06dc05f8114802b08d41be899d002a0064006809d012605b404040938272054202bc2fb0691000e1be8183123a0064107821104fa02c440383e700ae27340f785cb0bba16a42ec8003023102460078244807f002c06b4001800203f2013c001020d00860008446800f00041fd400587c6075a001c5cb039616ea000c0010d52001c000868f0d76008400280270d0600cc35c890d0005009e00380010d1e037435c82a109a606a40e786a307960f9c12586bc80071adc14980028043000432e400781ba1c840024003860a009c124880508f5000600180070d5a0084360803f061609a4000827f0cbd00fe00281290d95008600180070cbe000c00386ad000a02543488031062609fc24284130842113c23888d7124a04dc056893512de1a12003c005000e196c13f8485089e008401f86b301221aac04a81330d19024613686ae807f04a40024021800a04a4003865b04fe1204244823d082612dc242844f084200141fc810102120fd435982590d5602543468025061a1ac4090892513422532003c00701ba0dec1cd400781ba0bfc18c8007025a104c2388981026a195a003c0dd062a008401f80070d8900fe13386ce804309a413986c3000f0bac47680048007000c00380210d01001e01f8007012100fe00180210d020a5c357402180060084049849108b609fc32d4021814e1a6404c800512de1a02001c00305260a6c01080070125008634380050066259434d4003800611c4209812c80070b5c16c8007050608fc00182e10491001e248845b0259001601f8007004200ac16b815d04ea00140ea80eb03a507560ea8682800b001c010827503aa08143448007004209d416d82d705b203ac16884a7095a12ac209842308ee0acc16e8255000a13aa0aec1d50d0e00fc01086cd02ba1ae201fc1d90042093415086b90d9a0814127803e849b075401080070d0e09d43418689040b0084182800700560a7412341d385a212ac23b81d283ab07540ecc2db05b218d4010800704d609d436141d5816a0374029839703b100fe010800704ee09d43674021800e1aa416d86b1063a093424284130842113c25b82050d660c0432d802113061a340a5814f124a0cb434b869d03aa00fa102c6b1049a037418a820502921aaa102c481091209ba096c24d04fe198a003c66f000e19ec09682730ced024e1ba8093050d04b633886790ca604b41264007840a19a406e80070cee0a4c3088674800f037410286690c220b6c16b82d90cea0a2413d84710826123c11f828305ca001c12a86708513) (ReplayFast.packedGroup 6 0x179a013c085058e0d34025400f801e00141ab8175000a13cc051827900be009c13080fb03fd003e002800f072e0d641c5817500720184042806f09e600ac05b897111de090447c80330b82024c01885d50bfe0aa42fa400f80de038c0ba8061000a00f42ec8085011200d401585cf0dee17bc2f485f10a120744103800e807b01bc01c8935016e25c4145840a8047142c28880230a1900e60ba806f0072001407a84d7039e00243b2403983ee0184002806f01c600d604286f70bde17a42e7853d0be21424044821b138a003a011c38d0045006600c8817002e228a008c0110f0e004c05b8039019e0294205803506ae036c00c4035846e02dc01c80130022033c052840b01e61e1c49a835700e217641c382f700d9004648d80350e42052c01c842b05da01c4028878701c602dc02081c30182013c02a83fd0806131c0f5840b0022036c2ec853d009a032404740218a560084083403980720834037403980de036401c81df02ea07c449a82c3068207ca01cc8b100dd00be0e7809c805714e4000c0850a860014017802b000213dc0f780ef0a8900be1a680050a8900ae01c8005081a13dc000802f0a5a139c015402f8a7a00141ab84f70002018c037802e8073000427b8529000a1594453810109c60f7429e402f858e1e1200dc005039d00062a180050a8a0d340178013003605d411b80c70a5e077c29f835f09ba14cc1db84c30001006e00285450a6e081c00d402f802600142a2834d071e00bc29b88af020900be0fb80050a8a0d342048175041a14bc29a808309b900ae0ba85468027004c2d6401f800a0d5c46e88d303220a4c04d88da8027001403e85b7039e0d5c2d4826505e1003e08f816308ce134424d8435017a03341d982a90056240c1b6803d00860ca412880e7068d001600e800f000a014c0ba80d7016201bc13c400f800a13a40bb8237000a00a41b088f100a601bc02d4005803a003c0a6800f046a003c0f0805300de0d8405983e300060854229801f000a004c19e401f880605ac0fa4011805e13342ec400f844e014c00783e900ae17640378180801f004400783e300060d8401c801f043a05d44d64039839a007e092831902a100460298046801f003c0298011003e07340ba89ad043d00461f483c5001e04240878053016a052c067821502ea01a4076400f802206fc0a18147001e26b4002400f8072003a008c011038a000c1f483c50286059201cc14b0635007e47380a9099a23b407e401187fa100c0a1814500b20bac3b8831902ee014c09e80b500a601bc01c801f0022016e12f80a301a101663b883a70735015e1f483830815012e0e7877f11b9012603987de808b267c00489708083030c0e04019801602ec421401384c60174009801900b206e408a40338a26140c0fe8504802f06bc00640078e0e001c00e8712800f001c020870f008a005c37a8033027d001e0a58006808b001c0a586f50e0e0034089870e80671c3c1508293001a1c34019890c800f1bf4388831f02461c1c185823902a2001c00b8873012a1c2c134832f008a08cc23882e70e421c541b983710e021314386404580920032003c1510e0e001c02b800d122e1c5414f870e800f1c1c38886fd0dbe01140a9834b0ec20c7c091830b0cb20a0423884730826114423e84150e12238c4b58141122220c41d0835d06d60554250845d00960cbc47980070776046202bc0490e0d01163838057008a0126150870e808b015c38386df0dfe0cc4022871100920c2c1a5876105020d3c213808d00ce11c423a836b01d20394075849508b225f40d980770772022a02bc00d008a1c5448b804180821bd2022c6df0dfe1c1c1ce870e80831b7c40687068047101c1d080570046040c1ea849706d20eba018c07901fd00ae0ee80ca804f07dc0704023880e009a00fc19b10ee084a00ec1c700560abc00e8029003e054200ec031005601041e4891b10220d5c3db8023003a0f9439187330ded01061e4891b10220d5c3db8041003a0f94391840b014100c601583c9123600c4020c053124e016a018c029008d008e2128317005208dc0ba892302ca26ac0f388df124e17340118114805700ac408801f80520d5c00e83e500a61edc02089cb00de02d400f840b00ca1bda015c81106ae042c01482950792246c18b802b00620f9404882ef01fa24b43db89a300a6088439181b10816028429e80d3022e011403a828e8123042c1e4802912360a54015803107ca1edc391811c805700a400e805307ca1edc06a82b91396102c2a785c3022d008e0de820a803f03f400f85d8802b00ac00a8022801301bc02981cf00de053c014831b08a624d400482350252100c1ff80bf04ae02440fd809f018a06d41c441298052053c49a8235016e07dc03082130816036c10b822503c206dc17a412790761fc421c88dc801f003c15b4125801e225a008c00f0021030e00780c281af07fc06b83ee8243204c0d78894823b102c2ec41198472111413841178e6e1d7c06486e082270a8409f402f8eca24c4017410b80520542084c3e912320fc2083c15f022d04160b48207045902363898707011a1b7a044c4110112174a04dc09b032902e6106810a815702ac05c406784ee019a07ec5750eba0a540a8857506ae01942ba875d125a1edc1ab817302de04141e18220813302b404c402f805e))) (q (ReplayFast.packedGroup 4 0x2400a80f7002e04c4009800b0032003401289ba802f005c0094015803a08d400a814d0052004c013813105d210641188037099e01ec05680de806f064404b81af10a5009e0988027101a149a00ac01d002601240988015006e053401d81af0072212a01dc013029a012401b87a10262005401cc03b015e058422940378dda06bc38f40178262002c00b87e8803b04c4009800b003a003400c81af024220343b14035835e08aa016c131010d008e0988189102900062cc8001000a16840bb8023002600142cd81cf013202d43038921041a22c40ef8081017207a40ac40238a5e00142d080850b3e008c1a685988047166c2cb802d0772008a016c2010025008e1c6840907ae1384268859d0882004a00fc0b5005a072400980a7000a006c007807d08a6031c0028085004617a42ed85f5069a007a011c0050056021401185f10a1217bc20486128047001401580850046046c00f89a701f100b60168033801e05da016c0b50f0e073c05b86070026064c0ba823706ae03c401f8165013600dc01689cd0bb100c6002801300320bd41468165120a00c405588f90012242a018c1271195009e39386ef035e1be2011c0850a26008c27b400f801e00ac04281f7000a0d5c088817500620d3401385cf0dee271c2f14031810a144c2ea85ff03a2) (q (ReplayFast.packedGroup 3 0x1c001801f001e01140188069023a0ad44c5400780de053c0018033046a007c0a68007071607bc298810d04461b943cc872900fe1e42003c033046a053418d80dd005d000e009800900320024009801f002e001c015800303b60052001c01700060034005885e8033007c0018022800f005c001800703461b9a00ac4ed0029005e0c581970019005600187b103462182005c0ad0831002600d800b016e004c00180090f71002e0098029003e000c01a813105ea01ac2308199101a1cb2001c01f0262000c0058013000a073c017802112e2090a005c0050026000c00f81cf083200b2001c01f0016000c0e7400b802a) (ReplayFast.packedGroup 1 0xc0198013003e08dc0fb8005010a00041af81cf00fa00bc015801100d6267c0568252800700a40014001801e0002001c01b029e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13058 : (runProg 6 (evenMask 217) (s13058,get4 s13058 0) p13058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h84 h86 h88 h90 h100 h102 h104 h106 h108 h112
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u100 Z2061 100) 104) 112)
  have u120 := (R u112 (R u104 (R u100 Z2073 100) 104) 112)
  have u72 := (R u112 (R u104 (R u100 Z2074 100) 104) 112)
  have u107 := (R u112 (R u108 (R u100 Z2273 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2285 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2286 100) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s13058 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z7215,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1507,(R u127 Z3256 127),(R (R Z5424 u90 90) u106 106)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z7633 u98 98),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z2104,Z3645,(R Z6131 u98 98)⟩,⟨(R u15 Z730 15),(R u49 Z2542 49),(R (R (R (R Z4785 u22 22) u72 72) u86 86) u90 90),(R Z6806 u68 68)⟩,⟨(R Z1283 u90 90),(R u113 Z2953 113),(R (R Z5087 u22 22) u86 86),Z7026⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7245 u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u63 (R u15 Z1573 15) 63),Z3359,(R (R (R Z5569 u90 90) u106 106) u120 120)⟩,⟨⟨(R u65 Z449 65),(R Z7684 u110 110),(R u65 Z449 65),(R u65 Z449 65)⟩,Z2154,Z3733,(R Z6495 u98 98)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u49 Z2610 49),(R (R Z4884 u72 72) u106 106),(R (R Z6870 u68 68) u110 110)⟩,⟨Z1301,(R u63 Z3024 63),(R (R Z5326 u22 22) u86 86),(R Z7058 u98 98)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R Z7291 u116 116),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,(R u113 (R u65 Z1704 65) 113),Z3456,(R Z5810 u102 102)⟩,⟨⟨(R u79 Z550 79),(R Z7746 u98 98),(R u79 Z550 79),(R u79 Z550 79)⟩,Z2356,Z3827,Z6607⟩,⟨(R Z941 u20 20),(R u113 Z2739 113),(R (R (R (R Z4949 u22 22) u76 76) u86 86) u120 120),Z6906⟩,⟨Z1388,(R u127 Z3152 127),(R (R (R Z5355 u22 22) u86 86) u103 103),Z7112⟩⟩,⟨⟨⟨Z247,(R Z7569 u99 99),Z247,Z247⟩,(R (R Z1919 u102 102) u103 103),Z3553,(R (R Z6015 u68 68) u110 110)⟩,⟨(R u79 Z660 79),(R u49 Z2511 49),Z3876,(R (R Z6727 u68 68) u110 110)⟩,⟨Z1129,(R u63 Z2826 63),(R (R Z5009 u76 76) u120 120),Z6980⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z3208,(R (R (R (R Z5388 u22 22) u86 86) u102 102) u124 124),(R Z7135 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7223 u110 110),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1516,(R u63 Z3266 63),(R (R Z5533 u90 90) u102 102)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z7641,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,(R (R Z2130 u106 106) u107 107),Z3665,(R Z6159 u116 116)⟩,⟨(R u15 Z737 15),(R u49 Z2546 49),(R (R (R (R Z4792 u22 22) u72 72) u86 86) u106 106),(R (R Z6820 u68 68) u99 99)⟩,⟨Z1289,Z2961,(R Z5141 u106 106),Z7037⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7253 u98 98) u110 110),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u127 (R u79 Z1599 79) 127),Z3394,(R (R Z5732 u106 106) u107 107)⟩,⟨⟨Z471,(R (R Z7693 u98 98) u110 110),Z471,Z471⟩,(R Z2214 u44 44),Z3745,(R (R Z6535 u98 98) u99 99)⟩,⟨(R u113 (R u65 Z847 65) 113),Z2652,(R Z4910 u76 76),Z6884⟩,⟨Z1305,(R u127 Z3062 127),(R (R (R (R Z5331 u22 22) u86 86) u90 90) u102 102),Z7070⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z7358 u98 98) u110 110),(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1736 u36 36),Z3488,(R (R (R Z5835 u103 103) u120 120) u124 124)⟩,⟨⟨Z579,(R (R (R Z7763 u98 98) u110 110) u116 116),Z579,Z579⟩,Z2366,Z3848,(R Z6663 u116 116)⟩,⟨Z961,Z2750,(R (R Z4966 u76 76) u90 90),(R Z6913 u110 110)⟩,⟨Z1394,(R u127 Z3166 127),(R (R Z5362 u22 22) u86 86),Z7117⟩⟩,⟨⟨⟨(R Z272 u22 22),Z7580,(R Z272 u22 22),(R Z272 u22 22)⟩,Z1930,Z3617,Z6031⟩,⟨Z688,(R u113 Z2525 113),Z3882,(R Z6736 u68 68)⟩,⟨(R u88 Z1158 88),Z2860,(R (R (R Z5022 u76 76) u102 102) u106 106),Z6990⟩,⟨Z1480,(R (R Z3224 u110 110) u128 128),(R (R (R (R Z5397 u22 22) u86 86) u106 106) u107 107),Z7150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7227,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1536,(R u63 Z3273 63),(R (R Z5540 u90 90) u124 124)⟩,⟨⟨(R u1 Z415 1),(R (R Z7648 u98 98) u110 110),(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z2135 u107 107),Z3699,Z6211⟩,⟨(R u79 Z749 79),(R u49 Z2550 49),(R (R (R (R Z4797 u22 22) u72 72) u86 86) u124 124),(R (R Z6826 u68 68) u116 116)⟩,⟨Z1293,Z2981,(R (R Z5175 u106 106) u120 120),(R Z7043 u98 98)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7264 u99 99),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1630 u24 24),Z3413,(R Z5737 u106 106)⟩,⟨⟨Z484,Z7710,Z484,Z484⟩,Z2318,Z3763,(R (R Z6559 u98 98) u116 116)⟩,⟨Z864,(R u49 Z2707 49),(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),Z6890⟩,⟨Z1341,(R Z3094 u44 44),(R (R (R Z5335 u22 22) u86 86) u90 90),(R Z7098 u99 99)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7384 u110 110),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1788 u36 36),Z3498,(R (R Z5851 u106 106) u120 120)⟩,⟨⟨(R u15 Z622 15),(R (R Z7767 u98 98) u116 116),(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z2370 u48 48),Z3860,(R Z6699 u110 110)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z2778 u22 22),(R (R (R Z4977 u76 76) u90 90) u124 124),Z6924⟩,⟨Z1400,Z3196,(R (R (R Z5370 u22 22) u86 86) u120 120),(R Z7124 u110 110)⟩⟩,⟨⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z7589 u98 98),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,Z1934,Z3632,(R Z6067 u99 99)⟩,⟨Z703,(R u113 Z2529 113),(R (R (R Z4278 u22 22) u86 86) u102 102),(R Z6747 u68 68)⟩,⟨(R u88 Z1165 88),(R u49 Z2920 49),(R (R Z5076 u22 22) u86 86),(R (R Z6997 u98 98) u110 110)⟩,⟨Z1496,(R (R Z3229 u110 110) u128 128),(R (R (R Z5402 u22 22) u86 86) u106 106),(R Z7168 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7237,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1552 u86 86) u90 90),Z3326,(R (R (R Z5556 u90 90) u102 102) u120 120)⟩,⟨⟨(R u65 Z440 65),Z7665,(R u65 Z440 65),(R u65 Z440 65)⟩,Z2144,Z3718,(R Z6411 u98 98)⟩,⟨(R u15 Z761 15),(R u113 Z2576 113),(R (R (R Z4819 u72 72) u90 90) u106 106),(R (R Z6842 u68 68) u98 98)⟩,⟨Z1297,(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z5318 u22 22) u86 86) u102 102),Z7051⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z7282,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,(R u49 (R u1 Z1669 1) 49),Z3437,(R (R Z5797 u102 102) u106 106)⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z7729 u110 110),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,(R (R Z2345 u110 110) u111 111),Z3794,(R (R Z6587 u99 99) u110 110)⟩,⟨(R (R Z915 u86 86) u90 90),(R u113 Z2731 113),(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),(R Z6898 u116 116)⟩,⟨Z1377,(R u63 Z3128 63),(R (R Z5341 u22 22) u86 86),Z7106⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7467,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1892,Z3517,(R Z5981 u68 68)⟩,⟨⟨(R u79 Z647 79),(R Z7839 u110 110),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u63 (R u15 Z2420 15) 63),Z3866,(R Z6713 u68 68)⟩,⟨(R Z1070 u86 86),(R (R Z2804 u86 86) u102 102),(R (R Z5004 u76 76) u103 103),Z6970⟩,⟨Z1407,Z3200,(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),(R Z7129 u98 98)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z7611,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1944,Z3639,(R Z6091 u116 116)⟩,⟨(R (R Z720 u80 80) u110 110),(R u113 Z2535 113),(R (R (R Z4737 u72 72) u76 76) u90 90),(R Z6762 u68 68)⟩,⟨Z1248,(R u113 Z2943 113),(R (R (R Z5082 u22 22) u86 86) u107 107),(R Z7012 u110 110)⟩,⟨Z1501,(R u63 Z3242 63),(R (R (R Z5410 u22 22) u86 86) u124 124),Z7172⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z7216,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1510,(R u127 Z3257 127),(R (R Z5492 u106 106) u124 124)⟩,⟨⟨Z354,Z7635,Z354,Z354⟩,Z2105,Z3649,(R Z6135 u99 99)⟩,⟨(R u15 Z731 15),(R u49 Z2543 49),(R (R (R Z4787 u22 22) u72 72) u86 86),(R Z6816 u68 68)⟩,⟨(R Z1285 u90 90),(R u113 Z2955 113),(R Z5104 u90 90),(R (R Z7031 u110 110) u116 116)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7247,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u127 (R u79 Z1589 79) 127),Z3380,(R Z5606 u124 124)⟩,⟨⟨(R u65 Z450 65),Z7687,(R u65 Z450 65),(R u65 Z450 65)⟩,Z2155,Z3735,(R Z6499 u99 99)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u113 Z2633 113),(R (R Z4888 u72 72) u106 106),(R Z6873 u68 68)⟩,⟨Z1302,(R u63 Z3025 63),(R (R (R Z5327 u22 22) u86 86) u90 90),Z7060⟩⟩,⟨⟨⟨Z152,Z7292,Z152,Z152⟩,(R u113 (R u65 Z1705 65) 113),Z3463,(R (R Z5818 u103 103) u106 106)⟩,⟨⟨(R u79 Z555 79),(R Z7747 u98 98),(R u79 Z555 79),(R u79 Z555 79)⟩,Z2357,Z3829,(R Z6615 u110 110)⟩,⟨(R u84 Z948 84),(R u113 Z2743 113),(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),(R Z6907 u98 98)⟩,⟨Z1389,(R u127 Z3153 127),(R (R (R Z5356 u22 22) u86 86) u106 106),(R Z7114 u110 110)⟩⟩,⟨⟨⟨Z262,(R Z7575 u116 116),Z262,Z262⟩,(R (R Z1920 u102 102) u103 103),Z3613,(R (R Z6019 u68 68) u116 116)⟩,⟨Z671,(R u49 Z2514 49),Z3878,(R Z6730 u68 68)⟩,⟨(R Z1153 u24 24),(R u127 Z2847 127),(R (R Z5010 u76 76) u124 124),Z6981⟩,⟨Z1447,Z3210,(R (R (R (R Z5390 u22 22) u86 86) u103 103) u106 106),(R Z7136 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7224 u116 116),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1519,(R u63 Z3268 63),(R (R Z5534 u90 90) u103 103)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z7642,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,(R (R Z2131 u106 106) u107 107),Z3680,Z6163⟩,⟨(R u15 Z741 15),(R u49 Z2547 49),(R (R (R (R Z4793 u22 22) u72 72) u86 86) u107 107),(R Z6821 u68 68)⟩,⟨Z1290,Z2965,(R (R Z5158 u102 102) u106 106),Z7040⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7254 u98 98) u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1627 u24 24),Z3395,(R Z5733 u106 106)⟩,⟨⟨Z472,(R Z7695 u98 98),Z472,Z472⟩,Z2300,Z3746,(R Z6539 u98 98)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z2670 u20 20) u36 36),(R (R Z4912 u76 76) u102 102),Z6885⟩,⟨Z1306,(R (R Z3068 u107 107) u124 124),(R (R (R (R Z5332 u22 22) u86 86) u90 90) u103 103),Z7095⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7361 u98 98),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1737,Z3489,(R (R Z5844 u106 106) u120 120)⟩,⟨⟨(R Z588 u44 44),(R (R Z7764 u98 98) u110 110),(R Z588 u44 44),(R Z588 u44 44)⟩,Z2367,Z3854,Z6667⟩,⟨(R u88 (R u84 Z997 84) 88),Z2753,(R (R Z4968 u76 76) u90 90),(R Z6914 u116 116)⟩,⟨Z1395,Z3177,(R (R (R Z5364 u22 22) u86 86) u102 102),(R Z7118 u98 98)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R Z7584 u110 110),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,Z1931,Z3618,Z6035⟩,⟨Z689,(R u113 Z2526 113),Z3883,(R Z6737 u68 68)⟩,⟨(R u88 Z1159 88),Z2870,(R (R (R Z5030 u76 76) u103 103) u107 107),Z6991⟩,⟨Z1481,(R Z3225 u128 128),(R (R (R Z5398 u22 22) u86 86) u106 106),Z7151⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7228 u98 98),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1542,Z3318,(R (R (R Z5551 u90 90) u102 102) u103 103)⟩,⟨⟨(R u1 Z426 1),(R Z7650 u98 98),(R u1 Z426 1),(R u1 Z426 1)⟩,Z2141,Z3701,(R Z6219 u110 110)⟩,⟨(R u79 Z751 79),(R u49 Z2551 49),(R (R (R Z4798 u22 22) u72 72) u86 86),(R Z6827 u68 68)⟩,⟨Z1294,Z2984,(R Z5177 u106 106),(R Z7044 u99 99)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7268 u110 110),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1631 u24 24),Z3420,(R (R (R Z5789 u102 102) u103 103) u106 106)⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z7711,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,Z2319,Z3765,(R Z6563 u98 98)⟩,⟨(R (R Z887 u20 20) u22 22),(R u49 Z2717 49),(R (R (R Z4939 u22 22) u76 76) u86 86),(R Z6891 u98 98)⟩,⟨Z1343,(R Z3096 u44 44),(R (R (R (R Z5337 u22 22) u86 86) u90 90) u120 120),Z7099⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7394 u110 110),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1789 u36 36),Z3500,(R Z5955 u68 68)⟩,⟨⟨(R u15 Z634 15),(R Z7768 u98 98),(R u15 Z634 15),(R u15 Z634 15)⟩,(R Z2371 u48 48),Z3861,(R Z6703 u116 116)⟩,⟨Z1023,(R (R Z2801 u86 86) u120 120),(R Z4980 u76 76),Z6960⟩,⟨Z1401,Z3197,(R (R (R Z5371 u22 22) u86 86) u124 124),(R Z7125 u116 116)⟩⟩,⟨⟨⟨Z300,(R (R Z7593 u98 98) u110 110),Z300,Z300⟩,Z1941,Z3633,Z6071⟩,⟨Z705,(R u113 Z2530 113),(R (R (R Z4280 u22 22) u86 86) u102 102),(R Z6751 u68 68)⟩,⟨Z1181,(R u49 Z2921 49),(R (R Z5077 u22 22) u86 86),(R (R Z6998 u98 98) u116 116)⟩,⟨Z1497,(R u63 Z3232 63),(R (R (R (R Z5405 u22 22) u86 86) u107 107) u120 120),(R Z7169 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7238 u98 98),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u63 (R u15 Z1563 15) 63),Z3328,(R (R (R Z5559 u90 90) u103 103) u106 106)⟩,⟨⟨(R u65 Z441 65),(R Z7674 u110 110),(R u65 Z441 65),(R u65 Z441 65)⟩,Z2145,Z3719,(R Z6435 u110 110)⟩,⟨(R u15 Z763 15),(R (R Z2593 u98 98) u116 116),(R (R (R Z4820 u72 72) u90 90) u107 107),(R (R (R Z6844 u68 68) u98 98) u110 110)⟩,⟨Z1298,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z5320 u22 22) u86 86) u106 106),Z7052⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7288 u110 110),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u49 (R u1 Z1675 1) 49),Z3439,(R (R (R Z5799 u102 102) u106 106) u120 120)⟩,⟨⟨(R u15 Z518 15),(R (R Z7740 u98 98) u99 99),(R u15 Z518 15),(R u15 Z518 15)⟩,Z2353,Z3813,(R (R Z6591 u99 99) u116 116)⟩,⟨Z917,(R u113 Z2732 113),(R (R (R (R Z4944 u22 22) u76 76) u86 86) u103 103),Z6900⟩,⟨Z1382,(R u63 Z3136 63),(R (R (R Z5343 u22 22) u86 86) u102 102),Z7107⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7485 u110 110),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1893,Z3519,(R (R Z5991 u68 68) u98 98)⟩,⟨⟨(R u79 Z648 79),Z7842,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u63 (R u15 Z2421 15) 63),Z3868,(R Z6714 u68 68)⟩,⟨(R Z1071 u86 86),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R Z5005 u76 76) u106 106),(R Z6972 u98 98)⟩,⟨Z1410,Z3201,(R (R (R (R Z5384 u22 22) u86 86) u102 102) u107 107),(R Z7131 u98 98)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z7629 u110 110),(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z2001 u40 40),Z3641,Z6095⟩,⟨(R (R Z721 u80 80) u110 110),(R u113 Z2536 113),(R (R Z4740 u72 72) u76 76),(R Z6763 u68 68)⟩,⟨Z1259,(R u113 Z2946 113),(R (R Z5083 u22 22) u86 86),(R Z7013 u116 116)⟩,⟨Z1503,(R u63 Z3247 63),(R (R (R (R Z5415 u22 22) u86 86) u120 120) u124 124),Z7177⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7217 u98 98),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1512,(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z5510 u90 90)⟩,⟨⟨Z364,Z7637,Z364,Z364⟩,Z2108,Z3651,Z6147⟩,⟨(R u15 Z732 15),(R u49 Z2544 49),(R (R (R Z4788 u22 22) u72 72) u86 86),(R Z6817 u68 68)⟩,⟨(R Z1286 u90 90),(R u113 Z2956 113),(R (R Z5108 u90 90) u106 106),(R Z7032 u110 110)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7249 u98 98),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u127 (R u79 Z1595 79) 127),Z3392,(R (R Z5718 u102 102) u106 106)⟩,⟨⟨(R u65 Z452 65),(R Z7689 u98 98),(R u65 Z452 65),(R u65 Z452 65)⟩,Z2156,Z3739,(R Z6519 u110 110)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u113 Z2635 113),(R (R (R Z4905 u22 22) u76 76) u86 86),(R (R Z6880 u68 68) u110 110)⟩,⟨Z1303,(R u63 Z3037 63),(R (R (R Z5328 u22 22) u86 86) u90 90),Z7066⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z7331,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R Z1734 u36 36),Z3464,(R (R (R Z5821 u103 103) u106 106) u124 124)⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z7755 u98 98) u110 110),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,Z2358,Z3830,Z6623⟩,⟨(R u84 Z951 84),(R u113 Z2744 113),(R (R (R Z4951 u22 22) u76 76) u86 86),Z6909⟩,⟨Z1390,(R u127 Z3154 127),(R (R (R Z5360 u22 22) u86 86) u120 120),(R Z7115 u116 116)⟩⟩,⟨⟨⟨Z269,Z7577,Z269,Z269⟩,(R Z1922 u102 102),Z3615,(R Z6023 u68 68)⟩,⟨Z682,(R u49 Z2515 49),Z3880,(R Z6731 u68 68)⟩,⟨(R Z1154 u24 24),(R u127 Z2850 127),(R Z5011 u76 76),(R Z6982 u98 98)⟩,⟨Z1478,Z3212,(R (R (R (R Z5391 u22 22) u86 86) u103 103) u107 107),(R Z7144 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7225,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1529,(R u63 Z3269 63),(R (R Z5535 u90 90) u106 106)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z7644 u98 98),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,(R (R Z2133 u106 106) u107 107),Z3686,(R Z6195 u98 98)⟩,⟨(R u79 Z747 79),(R u49 Z2548 49),(R (R (R Z4794 u22 22) u72 72) u86 86),(R Z6823 u68 68)⟩,⟨Z1291,Z2977,(R (R Z5165 u103 103) u106 106),Z7041⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7255 u98 98),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1628 u24 24),Z3397,(R (R Z5735 u106 106) u120 120)⟩,⟨⟨Z475,(R Z7696 u98 98),Z475,Z475⟩,Z2303,Z3749,(R Z6547 u98 98)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z2671 u20 20) u36 36),(R Z4920 u76 76),Z6888⟩,⟨Z1307,Z3086,(R (R (R (R Z5333 u22 22) u86 86) u90 90) u106 106),Z7096⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z7366 u99 99) u110 110),(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1786 u36 36),Z3495,(R (R Z5845 u106 106) u124 124)⟩,⟨⟨(R Z590 u44 44),(R (R Z7765 u98 98) u110 110),(R Z590 u44 44),(R Z590 u44 44)⟩,Z2368,Z3858,(R (R Z6691 u110 110) u116 116)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z2767,(R (R (R Z4970 u76 76) u90 90) u102 102),(R Z6922 u98 98)⟩,⟨Z1397,Z3194,(R (R (R Z5365 u22 22) u86 86) u103 103),(R Z7119 u99 99)⟩⟩,⟨⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z7587,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,Z1932,Z3619,Z6055⟩,⟨Z694,(R u113 Z2527 113),Z3884,(R (R Z6738 u68 68) u98 98)⟩,⟨(R u88 Z1161 88),(R (R Z2883 u24 24) u40 40),(R (R (R Z5034 u76 76) u103 103) u124 124),(R Z6993 u98 98)⟩,⟨Z1494,(R (R Z3226 u110 110) u128 128),(R (R (R (R Z5400 u22 22) u86 86) u106 106) u120 120),(R Z7159 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7235 u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1547 u86 86) u90 90),Z3320,(R (R (R Z5552 u90 90) u102 102) u106 106)⟩,⟨⟨(R u65 Z434 65),(R Z7651 u98 98),(R u65 Z434 65),(R u65 Z434 65)⟩,Z2142,Z3703,Z6231⟩,⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R u113 Z2572 113),(R (R Z4815 u72 72) u90 90),(R Z6828 u68 68)⟩,⟨Z1295,Z2990,Z5186,Z7047⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7270,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u88 Z1643 88),Z3434,(R (R (R Z5790 u102 102) u103 103) u107 107)⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z7722,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,(R (R Z2342 u110 110) u111 111),Z3773,(R Z6567 u98 98)⟩,⟨(R Z888 u20 20),(R u49 Z2719 49),(R (R (R Z4940 u22 22) u76 76) u86 86),Z6895⟩,⟨Z1370,Z3124,(R (R (R (R Z5338 u22 22) u86 86) u90 90) u124 124),(R Z7104 u116 116)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7419 u110 110),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1791,Z3505,(R Z5959 u68 68)⟩,⟨⟨(R u79 Z645 79),(R (R Z7812 u110 110) u116 116),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2373,Z3863,(R Z6707 u116 116)⟩,⟨(R Z1046 u22 22),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R Z4989 u76 76) u124 124),(R Z6961 u98 98)⟩,⟨Z1404,Z3198,(R (R Z5372 u22 22) u86 86),Z7126⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z7596 u98 98),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1942,Z3635,Z6079⟩,⟨Z714,(R u113 Z2531 113),(R (R Z4733 u72 72) u76 76),(R Z6752 u68 68)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R u49 Z2932 49),(R (R (R Z5079 u22 22) u86 86) u102 102),(R Z6999 u98 98)⟩,⟨Z1499,(R u63 Z3235 63),(R (R (R Z5407 u22 22) u86 86) u107 107),(R Z7170 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7240,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u63 (R u15 Z1569 15) 63),Z3352,(R (R (R Z5563 u90 90) u103 103) u120 120)⟩,⟨⟨(R u65 Z446 65),Z7677,(R u65 Z446 65),(R u65 Z446 65)⟩,Z2146,Z3722,(R Z6455 u98 98)⟩,⟨(R u15 Z764 15),(R u49 Z2597 49),(R (R Z4852 u72 72) u106 106),(R (R Z6846 u68 68) u98 98)⟩,⟨Z1299,(R (R Z3016 u90 90) u106 106),(R (R (R Z5321 u22 22) u86 86) u107 107),Z7056⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7289 u110 110),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u49 (R u1 Z1678 1) 49),Z3451,(R (R (R Z5800 u102 102) u106 106) u124 124)⟩,⟨⟨(R u15 Z519 15),(R (R Z7744 u98 98) u110 110),(R u15 Z519 15),(R u15 Z519 15)⟩,Z2354,Z3823,(R Z6595 u99 99)⟩,⟨(R Z938 u20 20),(R u113 Z2733 113),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),Z6901⟩,⟨Z1383,(R u63 Z3140 63),(R (R Z5352 u22 22) u86 86),(R Z7108 u98 98)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z7567,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1896,Z3540,(R (R Z5995 u68 68) u99 99)⟩,⟨⟨(R u79 Z657 79),(R Z7851 u110 110),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u49 Z2509 49),Z3874,(R Z6718 u68 68)⟩,⟨(R Z1072 u86 86),(R u63 Z2814 63),(R (R Z5006 u76 76) u107 107),Z6974⟩,⟨Z1413,Z3202,(R (R (R Z5385 u22 22) u86 86) u102 102),(R (R Z7133 u98 98) u110 110)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z7631 u116 116),(R u79 Z340 79),(R u79 Z340 79)⟩,Z2083,Z3642,Z6099⟩,⟨(R (R Z723 u80 80) u110 110),(R u113 Z2540 113),(R (R (R Z4752 u22 22) u72 72) u86 86),(R Z6767 u68 68)⟩,⟨Z1273,(R u113 Z2947 113),(R (R (R Z5085 u22 22) u86 86) u120 120),Z7014⟩,⟨Z1504,(R u127 Z3253 127),(R (R (R Z5416 u22 22) u86 86) u120 120),Z7180⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7218 u99 99),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1513,(R u63 Z3265 63),(R (R Z5519 u90 90) u124 124)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z7639 u110 110),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z2109,Z3661,(R Z6155 u110 110)⟩,⟨(R u15 Z733 15),(R u49 Z2545 49),(R (R (R (R Z4790 u22 22) u72 72) u86 86) u102 102),(R (R Z6819 u68 68) u98 98)⟩,⟨Z1287,(R u113 Z2958 113),(R (R Z5109 u90 90) u107 107),(R Z7033 u110 110)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7251 u98 98),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u127 (R u79 Z1598 79) 127),Z3393,(R (R Z5725 u103 103) u106 106)⟩,⟨⟨Z459,(R Z7691 u98 98),Z459,Z459⟩,(R Z2212 u44 44),Z3742,Z6527⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z2645 u99 99) u116 116),(R (R Z4907 u76 76) u90 90),(R Z6883 u68 68)⟩,⟨Z1304,(R u127 Z3057 127),(R (R (R Z5329 u22 22) u86 86) u90 90),Z7067⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z7354 u98 98),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,(R Z1735 u36 36),Z3465,(R (R (R Z5825 u103 103) u107 107) u120 120)⟩,⟨⟨Z576,(R Z7758 u98 98),Z576,Z576⟩,Z2365,Z3832,Z6627⟩,⟨(R u84 Z952 84),(R u113 Z2745 113),(R Z4965 u76 76),Z6911⟩,⟨Z1393,(R u127 Z3165 127),(R (R (R Z5361 u22 22) u86 86) u124 124),Z7116⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z7578 u98 98),(R Z270 u22 22),(R Z270 u22 22)⟩,Z1929,Z3616,(R Z6027 u68 68)⟩,⟨Z686,(R u49 Z2524 49),Z3881,(R Z6735 u68 68)⟩,⟨(R u88 Z1156 88),(R (R Z2855 u103 103) u120 120),(R (R (R Z5021 u76 76) u102 102) u103 103),(R Z6988 u110 110)⟩,⟨Z1479,Z3221,(R (R (R Z5396 u22 22) u86 86) u103 103),(R Z7148 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7226,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1530,(R u63 Z3271 63),(R (R Z5539 u90 90) u120 120)⟩,⟨⟨(R u1 Z414 1),(R Z7646 u98 98),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z2134 u106 106),Z3697,(R Z6199 u99 99)⟩,⟨(R u79 Z748 79),(R u49 Z2549 49),(R (R (R (R Z4796 u22 22) u72 72) u86 86) u120 120),(R (R Z6825 u68 68) u110 110)⟩,⟨Z1292,Z2978,(R Z5173 u106 106),Z7042⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7256 u98 98),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1629,Z3399,(R (R Z5736 u106 106) u124 124)⟩,⟨⟨Z478,(R Z7708 u110 110),Z478,Z478⟩,Z2304,Z3756,(R (R Z6555 u98 98) u110 110)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u49 Z2706 49),(R (R (R Z4937 u22 22) u76 76) u86 86),Z6889⟩,⟨Z1308,(R Z3092 u44 44),(R (R (R (R Z5334 u22 22) u86 86) u90 90) u107 107),(R Z7097 u98 98)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7373 u110 110),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1787 u36 36),Z3496,(R Z5846 u106 106)⟩,⟨⟨Z618,(R (R Z7766 u98 98) u116 116),Z618,Z618⟩,(R Z2369 u48 48),Z3859,(R Z6695 u110 110)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z2776 u22 22),(R (R (R Z4972 u76 76) u90 90) u106 106),(R Z6923 u99 99)⟩,⟨Z1398,Z3195,(R (R (R Z5366 u22 22) u86 86) u106 106),Z7120⟩⟩,⟨⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R (R Z7588 u98 98) u99 99),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,Z1933,Z3620,(R Z6063 u98 98)⟩,⟨Z695,(R u113 Z2528 113),Z3885,(R Z6746 u68 68)⟩,⟨(R u88 Z1162 88),Z2912,(R (R (R Z5074 u22 22) u86 86) u90 90),(R Z6995 u98 98)⟩,⟨Z1495,(R (R Z3227 u110 110) u128 128),(R (R (R (R Z5401 u22 22) u86 86) u106 106) u124 124),Z7162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7236,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1548 u86 86) u90 90),Z3324,(R (R (R Z5553 u90 90) u102 102) u107 107)⟩,⟨⟨(R u65 Z437 65),(R Z7663 u110 110),(R u65 Z437 65),(R u65 Z437 65)⟩,Z2143,Z3716,(R Z6255 u98 98)⟩,⟨(R u15 Z760 15),(R u113 Z2574 113),(R (R (R Z4817 u72 72) u90 90) u102 102),(R (R Z6840 u68 68) u98 98)⟩,⟨Z1296,(R (R Z3013 u90 90) u124 124),(R (R Z5315 u22 22) u86 86),(R Z7050 u116 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7279 u110 110),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1655 u80 80) u128 128),Z3436,(R (R (R Z5796 u102 102) u106 106) u107 107)⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z7728 u110 110),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,(R (R Z2344 u110 110) u111 111),Z3793,(R Z6579 u99 99)⟩,⟨(R Z889 u22 22),(R u113 Z2727 113),(R (R (R Z4941 u22 22) u76 76) u86 86),(R Z6897 u110 110)⟩,⟨Z1371,(R u63 Z3127 63),(R (R (R Z5339 u22 22) u86 86) u90 90),Z7105⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7452 u98 98),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1873,Z3506,(R Z5963 u68 68)⟩,⟨⟨(R u79 Z646 79),(R Z7813 u110 110),(R u79 Z646 79),(R u79 Z646 79)⟩,(R u63 (R u15 Z2417 15) 63),Z3864,Z6711⟩,⟨(R Z1048 u22 22),(R (R (R Z2803 u86 86) u102 102) u120 120),(R Z4991 u76 76),(R Z6967 u110 110)⟩,⟨Z1406,Z3199,(R (R (R (R Z5382 u22 22) u86 86) u102 102) u103 103),Z7127⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z7604 u99 99),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1943,Z3637,(R Z6087 u110 110)⟩,⟨(R (R Z719 u80 80) u110 110),(R u113 Z2534 113),(R (R (R (R Z4735 u22 22) u72 72) u76 76) u86 86),(R (R Z6754 u68 68) u98 98)⟩,⟨(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120),(R u113 Z2940 113),(R (R (R Z5081 u22 22) u86 86) u106 106),(R Z7000 u98 98)⟩,⟨Z1500,(R u63 Z3238 63),(R (R (R Z5409 u22 22) u86 86) u120 120),(R Z7171 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7244 u110 110),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u63 (R u15 Z1572 15) 63),Z3357,(R (R Z5567 u90 90) u106 106)⟩,⟨⟨(R u65 Z447 65),(R Z7683 u110 110),(R u65 Z447 65),(R u65 Z447 65)⟩,Z2153,Z3724,Z6491⟩,⟨(R u15 Z766 15),(R u49 Z2598 49),(R (R (R Z4869 u72 72) u102 102) u106 106),(R (R Z6847 u68 68) u98 98)⟩,⟨Z1300,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z5325 u22 22) u86 86) u124 124),Z7057⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7290 u116 116),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u49 (R u1 Z1679 1) 49),Z3452,(R (R Z5801 u102 102) u106 106)⟩,⟨⟨(R u15 Z531 15),(R (R Z7745 u98 98) u116 116),(R u15 Z531 15),(R u15 Z531 15)⟩,Z2355,Z3826,(R Z6599 u99 99)⟩,⟨(R Z940 u20 20),(R u113 Z2738 113),(R (R (R Z4947 u22 22) u76 76) u86 86),Z6902⟩,⟨Z1387,(R u127 Z3151 127),(R (R (R Z5354 u22 22) u86 86) u102 102),Z7110⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7568 u98 98),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1918 u102 102) u103 103),Z3542,(R Z6007 u68 68)⟩,⟨⟨(R u79 Z659 79),(R Z7852 u116 116),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u49 Z2510 49),Z3875,(R Z6719 u68 68)⟩,⟨(R Z1074 u86 86),(R u63 Z2815 63),(R Z5007 u76 76),(R Z6978 u110 110)⟩,⟨(R u84 Z1425 84),Z3203,(R (R (R (R Z5387 u22 22) u86 86) u102 102) u120 120),(R (R Z7134 u98 98) u116 116)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z7632,(R u79 Z343 79),(R u79 Z343 79)⟩,Z2084,Z3644,Z6121⟩,⟨(R u15 Z728 15),Z2541,(R (R Z4761 u72 72) u106 106),(R Z6781 u68 68)⟩,⟨(R Z1282 u90 90),(R u113 Z2952 113),(R (R (R Z5086 u22 22) u86 86) u124 124),Z7015⟩,⟨Z1506,(R u127 Z3254 127),(R (R (R Z5417 u22 22) u86 86) u124 124),Z7194⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13058 ok13058)
